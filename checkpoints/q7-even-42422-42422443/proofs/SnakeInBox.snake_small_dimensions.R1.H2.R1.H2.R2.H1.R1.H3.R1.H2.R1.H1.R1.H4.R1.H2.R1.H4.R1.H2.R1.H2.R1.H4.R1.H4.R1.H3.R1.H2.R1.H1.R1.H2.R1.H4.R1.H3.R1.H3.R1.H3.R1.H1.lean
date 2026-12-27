import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s31691 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 7453376395475658784780) (lf 57349)) (node (lf 127555698237606) (lf 819734301314039824) (lf 127555698237606) (lf 127555698237606)) (node (lf 990909030104334484) (lf 136350717116492) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986667575) (lf 1062972116733624328) (lf 7986667575) (lf 7986667575))) (node (node (lf 11342520455) (lf 11275624476) (lf 127554758180906) (lf 11342520455)) (node (lf 30239992635415) (lf 131948911755288) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709890978005) (lf 9150539919346505515054) (lf 123709890978005) (lf 123709890978005)) (node (lf 2105591) (lf 14966882372) (lf 2105591) (lf 2105591))) (node (node (lf 1204243) (lf 107214598144054) (lf 1062947375842476080) (lf 1204243)) (node (lf 1026937276495052932) (lf 113258019799064) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577798375) (lf 119852807848000) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 1004418178778546244) (lf 3490077) (lf 3490077))) (node (node (lf 85837127537679366701088780) (lf 1117010368419266646) (lf 9002956971651933814852) (lf 85837127537679366701088780)) (node (lf 8781650092016033906830) (lf 131948912148508) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449927727) (lf 1080977168588996686) (lf 7449927727) (lf 7449927727)) (node (lf 3490125) (lf 97865662087176) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335431) (lf 107212047613968) (lf 101165002326036) (lf 1335431)) (node (lf 1941645) (lf 963849490866372624) (lf 1941645) (lf 1941645)) (node (lf 5839167513) (lf 1117010366607327318) (lf 5839167513) (lf 5839167513)) (node (lf 8121131113) (lf 909832137485139980) (lf 8121131113) (lf 8121131113))) (node (node (lf 13624270987) (lf 123156241842204) (lf 111062620389426) (lf 13624270987)) (node (lf 9076653868811560468630) (lf 819750793317302296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 981884780365168694) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 15838576735) (lf 8658067569) (lf 8658067569))) (node (node (lf 1220629) (lf 5100822592) (lf 945866977925742640) (lf 1220629)) (node (lf 1908935) (lf 1117024657037197336) (lf 1908935) (lf 1908935)) (node (lf 1621361844068098148) (lf 1080981565829988416) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359023) (lf 1099000917913403462) (lf 3359023) (lf 3359023))) (node (node (lf 1269903) (lf 783705503086870544) (lf 9003074085033454960744) (lf 1269903)) (node (lf 102158438020456222141603906) (lf 117656066375708) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577312605488510992432) (lf 8265123247394833252438) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3342681) (lf 7748434226463977652232) (lf 3342681) (lf 3342681)))) (node (node (node (lf 10000343173) (lf 1008895936393117712) (lf 7231925398996240449556) (lf 10000343173)) (node (lf 1071961176664227982) (lf 8265069165716397735952) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104576584825608357357895706) (lf 8855256906177794457646) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410315186360) (lf 801722103908155412) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1140973575) (lf 123156577935456) (lf 115461874925636) (lf 1140973575)) (node (lf 11585104751532957843482) (lf 1008906378532012056) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876131) (lf 8265096208204882935862) (lf 1876131) (lf 1876131)) (node (lf 3219847) (lf 945860936517435434) (lf 3219847) (lf 3219847))) (node (node (lf 5838675991) (lf 116559171977292) (lf 9002902918560800620594) (lf 5838675991)) (node (lf 99740291233316286277107722) (lf 95661404307484) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16712016041) (lf 1080977167783411788) (lf 16712016041) (lf 16712016041)) (node (lf 3391803) (lf 1044950569250971730) (lf 3391803) (lf 3391803))) (node (node (lf 6509830161) (lf 79169132396560) (lf 6509830161) (lf 6509830161)) (node (lf 8929206034056095482002) (lf 95668786921518) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846332147) (lf 630578720997998600) (lf 16846332147) (lf 16846332147)) (node (lf 3539297) (lf 9002677717688710758412) (lf 3539297) (lf 3539297)))) (node (node (node (lf 11208302727) (lf 4295254040) (lf 9002956945263654748180) (lf 11208302727)) (node (lf 1089971177395601554) (lf 9150593946049359642640) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398294605) (lf 927837185985052718) (lf 51133398294605) (lf 51133398294605)) (node (lf 14020102025499227619436) (lf 1062930883168428052) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1187857) (lf 954870335063883822) (lf 129757136912476) (lf 1187857)) (node (lf 581699) (lf 123151745286168) (lf 581699) (lf 581699)) (node (lf 7315693637) (lf 116553870311482) (lf 7315693637) (lf 7315693637)) (node (lf 3326221) (lf 1004423675128807474) (lf 3326221) (lf 3326221))) (node (node (lf 3825475609) (lf 1008919579315667022) (lf 9002956965054864048184) (lf 3825475609)) (node (lf 59929625468997) (lf 4295442460) (lf 59929625468997) (lf 59929625468997)) (node (lf 15772246187) (lf 1080987063388209228) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 1099008066416705644) (lf 3293509) (lf 3293509))) (node (node (lf 96218610196615) (lf 1008898685172187152) (lf 96218610196615) (lf 96218610196615)) (node (lf 7852433429) (lf 136350717116474) (lf 7852433429) (lf 7852433429)) (node (lf 13724936103172250566740) (lf 882780300131205128) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3457393) (lf 945832893065068556) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 548869) (lf 3359103) (lf 8560199054298754662412) (lf 548869)) (node (lf 127555698237576) (lf 8264961079325340647440) (lf 127555698237576) (lf 127555698237576)) (node (lf 1761367) (lf 1008919577503727694) (lf 1761367) (lf 1761367)) (node (lf 16712130743) (lf 666609717040283660) (lf 16712130743) (lf 16712130743))) (node (node (lf 11342585993) (lf 10939269148) (lf 12348489776) (lf 11342585993)) (node (lf 93696104730989123407757334) (lf 100066832859160) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14832845012) (lf 8855401021365870575662) (lf 14832845012) (lf 14832845012)) (node (lf 2056439) (lf 13557555274) (lf 2056439) (lf 2056439))) (node (node (lf 5570207763) (lf 1080971125167358006) (lf 990893079265738800) (lf 5570207763)) (node (lf 12027664488512300269574) (lf 1117009263874179096) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911015) (lf 8322121792) (lf 16040911015) (lf 16040911015)) (node (lf 3440927) (lf 1044957722250641476) (lf 3440927) (lf 3440927))) (node (node (lf 10478164982626875768844) (lf 1117012567442522202) (lf 8707908145663846449220) (lf 10478164982626875768844)) (node (lf 16175079631) (lf 963883575726948380) (lf 16175079631) (lf 16175079631)) (node (lf 16175194319) (lf 8855401042256591503444) (lf 16175194319) (lf 16175194319)) (node (lf 3457359) (lf 120955406614536) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597579) (lf 819744752043212816) (lf 115458653700116) (lf 1597579)) (node (lf 26941189349391) (lf 1116971880478670864) (lf 26941189349391) (lf 26941189349391)) (node (lf 8120967253) (lf 1117012565630582874) (lf 8120967253) (lf 8120967253)) (node (lf 8121032761) (lf 1004423672578670604) (lf 8121032761) (lf 8121032761))) (node (node (lf 1155085) (lf 136352529055772) (lf 129754318340146) (lf 1155085)) (node (lf 66524279136281) (lf 927837185984806936) (lf 66524279136281) (lf 66524279136281)) (node (lf 843877) (lf 954863182198341686) (lf 843877) (lf 843877)) (node (lf 8658034785) (lf 16376389748) (lf 8658034785) (lf 8658034785))) (node (node (lf 83418980732527781374738436) (lf 119859854393408) (lf 1098989367538040880) (lf 83418980732527781374738436)) (node (lf 1613961) (lf 100066832859164) (lf 1613961) (lf 1613961)) (node (lf 16712016103) (lf 1117012562409111616) (lf 16712016103) (lf 16712016103)) (node (lf 3309873) (lf 990902975072010314) (lf 3309873) (lf 3309873))) (node (node (lf 1564815) (lf 79169937670160) (lf 1564815) (lf 1564815)) (node (lf 102158438020456222074355730) (lf 1117015860944044060) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16175194349) (lf 9150593984532266614870) (lf 16175194349) (lf 16175194349)) (node (lf 3473755) (lf 8707745983091911983112) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221666949) (lf 1116982327450206224) (lf 8117396136133673811988) (lf 13221666949)) (node (lf 62126769446929) (lf 7896161305839299887120) (lf 62126769446929) (lf 62126769446929)) (node (lf 138003542139083) (lf 954858784151781422) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615723) (lf 891794096455729172) (lf 8389615723) (lf 8389615723))) (node (node (lf 5301723147) (lf 819750800632234030) (lf 134153572876356) (lf 5301723147)) (node (lf 516151) (lf 4295442456) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 9150593966940080570422) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 122607894986800) (lf 3293443) (lf 3293443))) (node (node (lf 12282159251) (lf 123156241842252) (lf 8117513246216660074546) (lf 12282159251)) (node (lf 129207314768011) (lf 954858784151683100) (lf 129207314768011) (lf 129207314768011)) (node (lf 7315742763) (lf 1008922871206674508) (lf 7315742763) (lf 7315742763)) (node (lf 3350935) (lf 1098993770618060882) (lf 3350935) (lf 3350935))) (node (node (lf 1335331) (lf 1080943082922541072) (lf 1335331) (lf 1335331)) (node (lf 7852433491) (lf 927841590071377974) (lf 7852433491) (lf 7852433491)) (node (lf 16577880243) (lf 12818907144) (lf 16577880243) (lf 16577880243)) (node (lf 3309923) (lf 107761535320076) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11208417415) (lf 10939367448) (lf 11140464678) (lf 11208417415)) (node (lf 1466517) (lf 1116971880747565072) (lf 1466517) (lf 1466517)) (node (lf 53332555767885) (lf 1008901980485681198) (lf 53332555767885) (lf 53332555767885)) (node (lf 14020102025498824900700) (lf 12819152934) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 26939175837705) (lf 1008901984982138926) (lf 134156257230956) (lf 26939175837705)) (node (lf 1630403) (lf 113254932774936) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 136347495530554) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 909828286174543928) (lf 3490065) (lf 3490065))) (node (node (lf 3959660571) (lf 113260637421646) (lf 8707908139066776682552) (lf 3959660571)) (node (lf 12249052438445024641036) (lf 116553870213148) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68727060930661) (lf 131949717749836) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227975) (lf 6789032397843495747592) (lf 3227975) (lf 3227975))) (node (node (lf 100617059360903) (lf 6715398548333900709904) (lf 100617059360903) (lf 100617059360903)) (node (lf 64327135043605) (lf 116559507521600) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905641205973) (lf 909801897895477256) (lf 136905641205973) (lf 136905641205973)) (node (lf 3178869) (lf 1098955282677366796) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 8560280119092047478796) (lf 77978150488493595035746308)) (node (lf 10994736881380117200906) (lf 79169132642320) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 118211661586583) (lf 963886879764824148) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781943) (lf 14966423564) (lf 16577781943) (lf 16577781943))) (node (node (lf 5033271307) (lf 5100822556) (lf 14093533232) (lf 5033271307)) (node (lf 135802102669479) (lf 113260972589080) (lf 135802102669479) (lf 135802102669479)) (node (lf 778331) (lf 9150593962542034059310) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 14093639762) (lf 2023663) (lf 2023663))) (node (node (lf 12013707411) (lf 13086752826) (lf 909834881834975280) (lf 12013707411)) (node (lf 14430101703) (lf 1117010363385823256) (lf 14430101703) (lf 14430101703)) (node (lf 9076870068535266164902) (lf 113258019799104) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3162407) (lf 909835982755938374) (lf 3162407) (lf 3162407))) (node (node (lf 221199) (lf 1117015865977405536) (lf 8707809069770579001418) (lf 221199)) (node (lf 1843345) (lf 113258019799068) (lf 1843345) (lf 1843345)) (node (lf 16040911055) (lf 8855419056655101018196) (lf 16040911055) (lf 16040911055)) (node (lf 3195219) (lf 828737101985349640) (lf 3195219) (lf 3195219)))) (node (node (node (lf 1089541) (lf 107212047908880) (lf 134150351650836) (lf 1089541)) (node (lf 91277957943850287122169870) (lf 963849490866470928) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1549304248956272724) (lf 123156577615968) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 136905775456441) (lf 1062926485121916940) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 42333143965709) (lf 100066833752118) (lf 111063023042616) (lf 42333143965709)) (node (lf 136901614297257) (lf 1080959575597105176) (lf 136901614297257) (lf 136901614297257)) (node (lf 942183) (lf 100063880151094) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 945847187588923430) (lf 8657838145) (lf 8657838145))) (node (node (lf 10182981046451145187332) (lf 131954482479168) (lf 1098999263142838320) (lf 10182981046451145187332)) (node (lf 50033081294923) (lf 113260972589084) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175145189) (lf 123153624596544) (lf 16175145189) (lf 16175145189)) (node (lf 3309875) (lf 1062960575552520266) (lf 3309875) (lf 3309875))) (node (node (lf 2214830105) (lf 981863889643962384) (lf 2214830105) (lf 2214830105)) (node (lf 133605361361107) (lf 95668786380846) (lf 133605361361107) (lf 133605361361107)) (node (lf 17248952557) (lf 9150593986731289870426) (lf 17248952557) (lf 17248952557)) (node (lf 3244381) (lf 8707908112678497615880) (lf 3244381) (lf 3244381)))) (node (node (node (lf 1543577607) (lf 13086457880) (lf 8117450179329202356244) (lf 1543577607)) (node (lf 1466419) (lf 9150539902853831098384) (lf 1466419) (lf 1466419)) (node (lf 8191345281055680184474) (lf 95665833590830) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 945837291984273428) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956871) (lf 95668450885678) (lf 129755660517446) (lf 9731956871)) (node (lf 70922862534705) (lf 131948912001048) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990851) (lf 5100798010) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 122609640030256) (lf 3211529) (lf 3211529))) (node (node (lf 14429905047) (lf 136347495530531) (lf 9003001997752602951730) (lf 14429905047)) (node (lf 1053962173196812426) (lf 1116988373152940060) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040960235) (lf 981902372551442508) (lf 16040960235) (lf 16040960235)) (node (lf 3473729) (lf 1044957723861254236) (lf 3473729) (lf 3473729))) (node (node (lf 1368227) (lf 819747500822282256) (lf 1368227) (lf 1368227)) (node (lf 64327135158341) (lf 1116992774421282870) (lf 64327135158341) (lf 64327135158341)) (node (lf 9224480056519836713138) (lf 1004396184519131144) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3228009) (lf 127552744914956) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13745036271623) (lf 116561319460888) (lf 134151559610406) (lf 13745036271623)) (node (lf 2007225) (lf 3892543512) (lf 2007225) (lf 2007225)) (node (lf 53332555702301) (lf 7822347324439237607470) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007735) (lf 1564720) (lf 1007735) (lf 1007735))) (node (node (lf 10035244966473436872712) (lf 1080959575597277230) (lf 8560172046994641551398) (lf 10035244966473436872712)) (node (lf 11953940565911115702338) (lf 123151745384472) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1099008067021611204) (lf 1080980466318344250) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293461) (lf 1044957721445335096) (lf 3293461) (lf 3293461))) (node (node (lf 6107389979) (lf 1008922877850550356) (lf 9002902928456405270596) (lf 6107389979)) (node (lf 12322920488879339946054) (lf 131948912050204) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13429788191944845590604) (lf 9150539936938691559502) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3162443) (lf 8707493781512778776584) (lf 3162443) (lf 3162443))) (node (node (lf 8486285992611741450374) (lf 7600842263873569800208) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 134704470319301) (lf 136350717116480) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117027414004498644) (lf 1004418174752014344) (lf 1117027414004498644) (lf 1117027414004498644)) (node (lf 3342709) (lf 8707691942095406694412) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1335429) (lf 10939293760) (lf 91269397528596) (lf 1335429)) (node (lf 1053937981793255562) (lf 1116971880478621712) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1108007568553853078) (lf 116559507849300) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 66528440393833) (lf 1004410478438940684) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10403029131) (lf 116561319460892) (lf 16375513136) (lf 10403029131)) (node (lf 7010591510958326464662) (lf 123156577386520) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 1116988373421981742) (lf 1827035) (lf 1827035)) (node (lf 1958079) (lf 14967079004) (lf 1958079) (lf 1958079))) (node (node (lf 12013756563) (lf 123158389325882) (lf 1098986069003108400) (lf 12013756563)) (node (lf 8486466157489704943750) (lf 119855089664024) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282196226605860044900) (lf 1080980466318344256) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195179) (lf 1004423676470984774) (lf 3195179) (lf 3195179))) (node (node (lf 1319063) (lf 131952335093872) (lf 9003074068540780544074) (lf 1319063)) (node (lf 1728595) (lf 1117009263874179100) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 9150593983432754987092) (lf 1974385) (lf 1974385)) (node (lf 3178841) (lf 1044909887320358920) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1409392645) (lf 927848735286345744) (lf 990873288056373268) (lf 1409392645)) (node (lf 131403384971431) (lf 1116971880478769168) (lf 131403384971431) (lf 131403384971431)) (node (lf 1794139) (lf 819750793988456494) (lf 1794139) (lf 1794139)) (node (lf 1153058410315284712) (lf 9932890132) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 9731940485) (lf 11274911811) (lf 129754720993336) (lf 9731940485)) (node (lf 67623924949035) (lf 100059853537304) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 1080963973643862070) (lf 1892581) (lf 1892581)) (node (lf 141303889133792) (lf 1004400584847409194) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 1237015) (lf 10939760704) (lf 9002893911361545863218) (lf 1237015)) (node (lf 58829979639883) (lf 123156577386524) (lf 58829979639883) (lf 58829979639883)) (node (lf 15638241449) (lf 954876376337989708) (lf 15638241449) (lf 15638241449)) (node (lf 3424567) (lf 990907379560972370) (lf 3424567) (lf 3424567))) (node (node (lf 2214797329) (lf 79173158895632) (lf 2214797329) (lf 2214797329)) (node (lf 8929206034056162730178) (lf 963865989043896366) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7852679251) (lf 1117024657305698416) (lf 7852679251) (lf 7852679251)) (node (lf 3408225) (lf 6789068428839538032652) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764852231) (lf 95662008287256) (lf 8707773011286746021908) (lf 4764852231)) (node (lf 11289920815357025861650) (lf 9150548910053085855760) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1810525) (lf 1008901980485582894) (lf 1810525) (lf 1810525)) (node (lf 68727732084845) (lf 1004423673115541524) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11745222791) (lf 95668450983982) (lf 129755928952906) (lf 11745222791)) (node (lf 11806492703664705503264) (lf 113254932676632) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7315726437) (lf 123151745286202) (lf 7315726437) (lf 7315726437)) (node (lf 3178765) (lf 882803389875388466) (lf 3178765) (lf 3178765))) (node (node (lf 31337759285257) (lf 13087244364) (lf 8707746009480191049784) (lf 31337759285257)) (node (lf 42336231399437) (lf 954863182198259740) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943819) (lf 1008926169741606988) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 1099000919389798492) (lf 3178821) (lf 3178821))) (node (node (lf 56628540137479) (lf 927833891879370768) (lf 56628540137479) (lf 56628540137479)) (node (lf 7852499029) (lf 116559507521594) (lf 7852499029) (lf 7852499029)) (node (lf 68727597867093) (lf 860285394489851912) (lf 68727597867093) (lf 68727597867093)) (node (lf 3244397) (lf 828739301008605196) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1188963496839159814) (lf 123158389325848) (lf 108863060230186) (lf 1188963496839159814)) (node (lf 1499191) (lf 116553869918232) (lf 1499191) (lf 1499191)) (node (lf 68725718556701) (lf 9150512897748741242926) (lf 68725718556701) (lf 68725718556701)) (node (lf 974943) (lf 12819300408) (lf 974943) (lf 974943))) (node (node (lf 9731940489) (lf 1116988373153112110) (lf 9002893906963499352106) (lf 9731940489)) (node (lf 97926681115943859833552900) (lf 954876376337989656) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927751) (lf 136347764326458) (lf 7449927751) (lf 7449927751)) (node (lf 3375389) (lf 1004411581708681284) (lf 3375389) (lf 3375389))) (node (node (lf 15944730714125) (lf 116561319788628) (lf 8707773037675025088580) (lf 15944730714125)) (node (lf 16040714443) (lf 116553870311452) (lf 16040714443) (lf 16040714443)) (node (lf 1957999) (lf 8265123242996786741326) (lf 1957999) (lf 1957999)) (node (lf 3293515) (lf 9002677715489687502856) (lf 3293515) (lf 3293515))) (node (node (lf 128105521160359) (lf 8264925050528321617936) (lf 128105521160359) (lf 128105521160359)) (node (lf 121510330671253) (lf 117659019165772) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 1044940126038065160) (lf 8121147447) (lf 8121147447)) (node (lf 3187075) (lf 8117450174931155845132) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3473789) (lf 8707754992490189996044) (lf 90117)) (node (lf 127554691580040) (lf 819734302119346192) (lf 127554691580040) (lf 127554691580040)) (node (lf 1098999269653364884) (lf 11275305036) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130803) (lf 1098983321566609416) (lf 16712130803) (lf 16712130803))) (node (node (lf 92918464454789) (lf 95668450738204) (lf 129753781469226) (lf 92918464454789)) (node (lf 65424633258023) (lf 136347495137304) (lf 65424633258023) (lf 65424633258023)) (node (lf 123160135155924) (lf 954858786836348974) (lf 123160135155924) (lf 123160135155924)) (node (lf 2105583) (lf 13289119814) (lf 2105583) (lf 2105583))) (node (node (lf 1543675923) (lf 1008906383028650038) (lf 882806686598234160) (lf 1543675923)) (node (lf 1630279) (lf 963886874261880856) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 123151745384512) (lf 15638257863) (lf 15638257863)) (node (lf 3522845) (lf 990899676537126980) (lf 3522845) (lf 3522845))) (node (node (lf 10478164982626875818004) (lf 117660831416406) (lf 8560280149878373056580) (lf 10478164982626875818004)) (node (lf 1843407) (lf 136347495530524) (lf 1843407) (lf 1843407)) (node (lf 7449731119) (lf 1117005965608026190) (lf 7449731119) (lf 7449731119)) (node (lf 3539277) (lf 101164197019656) (lf 3539277) (lf 3539277)))) (node (node (node (lf 1597575) (lf 92369916657680) (lf 107762072190996) (lf 1597575)) (node (lf 15839084684) (lf 981863889644290064) (lf 15839084684) (lf 15839084684)) (node (lf 8120967255) (lf 117659019477078) (lf 8120967255) (lf 8120967255)) (node (lf 66528306077753) (lf 1004413776973873164) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13624369291) (lf 123158389325852) (lf 115460666966066) (lf 13624369291)) (node (lf 1515577) (lf 95661404307480) (lf 1515577) (lf 1515577)) (node (lf 17248821469) (lf 1116992771199549494) (lf 17248821469) (lf 17248821469)) (node (lf 8658067553) (lf 15839518828) (lf 8658067553) (lf 8658067553))) (node (node (lf 15944596496403) (lf 13086851136) (lf 990902974870536240) (lf 15944596496403)) (node (lf 1630345) (lf 131949717749784) (lf 1630345) (lf 1630345)) (node (lf 136905372803303) (lf 1117010363385823296) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506479) (lf 945866985240674378) (lf 3506479) (lf 3506479))) (node (node (lf 1564827) (lf 819734300642705424) (lf 1564827) (lf 1564827)) (node (lf 102157552558725185994768402) (lf 1008926169741606940) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132323242032) (lf 9150566962934502342742) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3359067) (lf 8560090965708674318344) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221568645) (lf 1008913528579162128) (lf 7748434233061047418900) (lf 13221568645)) (node (lf 35737416622097) (lf 8855364976076177129488) (lf 35737416622097) (lf 35737416622097)) (node (lf 121510733439179) (lf 9150404811357684154414) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410180968632) (lf 860288693830090772) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 3154255887) (lf 131952670957680) (lf 120959433146436) (lf 3154255887)) (node (lf 1564735) (lf 1080963973643681816) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 8855392018564662329398) (lf 1925351) (lf 1925351)) (node (lf 3227907) (lf 1004418177033715754) (lf 3227907) (lf 3227907))) (node (node (lf 3691175955) (lf 116561319460940) (lf 7748542335944778924082) (lf 3691175955)) (node (lf 99740291233317385788735498) (lf 95661806960668) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9150666052579048063144) (lf 1117005965339246668) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440955) (lf 1044957723190165586) (lf 3440955) (lf 3440955))) (node (node (lf 6510092321) (lf 79169937702928) (lf 6510092321) (lf 6510092321)) (node (lf 1744981) (lf 100066832891958) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 1004379691844468744) (lf 16443662547) (lf 16443662547)) (node (lf 3162467) (lf 9395634188) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13355786375) (lf 4496818200) (lf 9003001981259928535060) (lf 13355786375)) (node (lf 1515699) (lf 1008885489690476560) (lf 1515699) (lf 1515699)) (node (lf 68725718605901) (lf 954858784151928878) (lf 68725718605901) (lf 68725718605901)) (node (lf 14020102025499227619420) (lf 1062972117538930708) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 9346855575561) (lf 963865988708352046) (lf 134155183489116) (lf 9346855575561)) (node (lf 614467) (lf 131948912050200) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 117653516156986) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 1062972119552196658) (lf 3375377) (lf 3375377))) (node (node (lf 3825410057) (lf 1080977171206242382) (lf 8560280143281303289912) (lf 3825410057)) (node (lf 51132458639373) (lf 136347495383068) (lf 51132458639373) (lf 51132458639373)) (node (lf 9224444023324234301610) (lf 1117015860944044108) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342661) (lf 5460866824533992112136) (lf 3342661) (lf 3342661))) (node (node (lf 127005338443943) (lf 1080956279210246160) (lf 127005338443943) (lf 127005338443943)) (node (lf 64327672045637) (lf 11275305018) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905641320661) (lf 891817738707189768) (lf 136905641320661) (lf 136905641320661)) (node (lf 3482023) (lf 990868890009862156) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 90119) (lf 3383707) (lf 8707773006888699510796) (lf 90119)) (node (lf 1400875) (lf 8855256889685120040976) (lf 1400875) (lf 1400875)) (node (lf 5839151175) (lf 1080977171541786702) (lf 5839151175) (lf 5839151175)) (node (lf 16577880279) (lf 1004384090159480844) (lf 16577880279) (lf 16577880279))) (node (node (lf 756683911430455428) (lf 13086752796) (lf 13153894448) (lf 756683911430455428)) (node (lf 93696104730988573316399126) (lf 11274764312) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15034196180) (lf 9150548926545760272430) (lf 15034196180) (lf 15034196180)) (node (lf 2056431) (lf 13556768842) (lf 2056431) (lf 2056431))) (node (node (lf 5570453523) (lf 1116999922186387510) (lf 1044936275599491120) (lf 5570453523)) (node (lf 12027736546106338197510) (lf 981902372551442456) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16577781959) (lf 1008919572671742016) (lf 16577781959) (lf 16577781959)) (node (lf 3473695) (lf 1062957271447494724) (lf 3473695) (lf 3473695))) (node (node (lf 270363) (lf 119859854671962) (lf 9003074065242245660740) (lf 270363)) (node (lf 15101190289) (lf 1008919572671741980) (lf 15101190289) (lf 15101190289)) (node (lf 16175194287) (lf 9150548947436481200212) (lf 16175194287) (lf 16175194287)) (node (lf 3490127) (lf 127552476479496) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1335443) (lf 878301992559493136) (lf 120956211920916) (lf 1335443)) (node (lf 61026184060971) (lf 79173159223312) (lf 61026184060971) (lf 61026184060971)) (node (lf 6510256153) (lf 119858042732634) (lf 6510256153) (lf 6510256153)) (node (lf 113643749955258445950943288) (lf 1044912086343999500) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 15944059559947) (lf 10939760668) (lf 134152364916786) (lf 15944059559947)) (node (lf 66524816023577) (lf 954858784151683096) (lf 66524816023577) (lf 66524816023577)) (node (lf 942181) (lf 1008906378532094006) (lf 942181) (lf 942181)) (node (lf 8658034753) (lf 1004410480183771174) (lf 8658034753) (lf 8658034753))) (node (node (lf 10182981046451145187346) (lf 123156241842240) (lf 1062964968028782640) (lf 10182981046451145187346)) (node (lf 1908873) (lf 11274764316) (lf 1908873) (lf 1908873)) (node (lf 136904835915945) (lf 119855089664064) (lf 136904835915945) (lf 136904835915945)) (node (lf 3162419) (lf 1004423676739420234) (lf 3162419) (lf 3162419))) (node (node (lf 1826959) (lf 927820693310210064) (lf 1826959) (lf 1826959)) (node (lf 120410953392339) (lf 123153624596508) (lf 120410953392339) (lf 120410953392339)) (node (lf 16175194345) (lf 1008923972597448790) (lf 16175194345) (lf 16175194345)) (node (lf 3490139) (lf 9002893888271801679880) (lf 3490139) (lf 3490139)))) (node (node (node (lf 882786900221427845) (lf 1116999919636250640) (lf 9002839851673342902292) (lf 882786900221427845)) (node (lf 1369129474381430800) (lf 8043735258429244735504) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 138003407855819) (lf 1008901980485533742) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 909808494965243924) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301723143) (lf 878301994572759086) (lf 111063962566726) (lf 5301723143)) (node (lf 516143) (lf 5100748824) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 9150666024534118629430) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 107758515421232) (lf 3318163) (lf 3318163))) (node (node (lf 14429642899) (lf 123158389325900) (lf 8560235103986494619698) (lf 14429642899)) (node (lf 1053962173398212802) (lf 963865983540641820) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7449960523) (lf 1080980466318344268) (lf 7449960523) (lf 7449960523)) (node (lf 3375425) (lf 1099000918718709842) (lf 3375425) (lf 3375425))) (node (node (lf 319523) (lf 1116971880478375952) (lf 319523) (lf 319523)) (node (lf 5704933397) (lf 954863187835650102) (lf 5704933397) (lf 5704933397)) (node (lf 16846315731) (lf 9127583752) (lf 16846315731) (lf 16846315731)) (node (lf 3342691) (lf 108861046964236) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13356032135) (lf 5100822552) (lf 101166210285606) (lf 13356032135)) (node (lf 2007219) (lf 11274518552) (lf 2007219) (lf 2007219)) (node (lf 68725987057749) (lf 1080959575597350958) (lf 68725987057749) (lf 68725987057749)) (node (lf 1056891) (lf 14966636582) (lf 1056891) (lf 1056891))) (node (node (lf 10035172900632860393480) (lf 1008913530592428078) (lf 7231889380094826070054) (lf 10035172900632860393480)) (node (lf 1663171) (lf 116553870311448) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 954876376337989690) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 945857083193573432) (lf 3522833) (lf 3522833))) (node (node (lf 6107144219) (lf 113262784905294) (lf 9003074058645175894072) (lf 6107144219)) (node (lf 12249124504285601153036) (lf 117653516058652) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727060930637) (lf 136347764326476) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260743) (lf 7231754255613330292744) (lf 3260743) (lf 3260743))) (node (node (lf 127005875364007) (lf 783705503892357136) (lf 127005875364007) (lf 127005875364007)) (node (lf 121510330785989) (lf 117659019165760) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114405) (lf 1004413776705437704) (lf 16712114405) (lf 16712114405)) (node (lf 3195253) (lf 7231952416195958210572) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 8707854071681992327180) (lf 1106053)) (node (lf 11745452171) (lf 79169937948688) (lf 11745452171) (lf 11745452171)) (node (lf 1108007568553951430) (lf 1008922876038611028) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577650871) (lf 1004400582834143244) (lf 16577650871) (lf 16577650871))) (node (node (lf 2885804043) (lf 13086851100) (lf 14764703792) (lf 2885804043)) (node (lf 100617327796375) (lf 116559507521560) (lf 100617327796375) (lf 100617327796375)) (node (lf 778327) (lf 1008901982364893230) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 14966997074) (lf 2023647) (lf 2023647))) (node (node (lf 14161191059) (lf 10939367482) (lf 990899676335603760) (lf 14161191059)) (node (lf 13893165191) (lf 117656066375704) (lf 13893165191) (lf 13893165191)) (node (lf 1908841) (lf 963886874261880896) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 1004413780866187334) (lf 3211559) (lf 3211559))) (node (node (lf 778255) (lf 123156242071648) (lf 8560280153176907939914) (lf 778255)) (node (lf 1974417) (lf 981901273039798300) (lf 1974417) (lf 1974417)) (node (lf 16040911023) (lf 9150566961834990714964) (lf 16040911023) (lf 16040911023)) (node (lf 3277139) (lf 882780298319101960) (lf 3277139) (lf 3277139)))) (node (node (node (lf 872488965) (lf 89619861962768) (lf 828743699055116308) (lf 872488965)) (node (lf 91277957943850287122137102) (lf 981863889644388368) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1549291054145634328) (lf 1117024660258488432) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 141303956283625) (lf 1062972117002059788) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 9887797105876965343236) (lf 11275624512) (lf 115461069619256) (lf 9887797105876965343236)) (node (lf 16711622825) (lf 1116988373152940056) (lf 16711622825) (lf 16711622825)) (node (lf 942187) (lf 954863182198439990) (lf 942187) (lf 942187)) (node (lf 17249018097) (lf 990883183862710310) (lf 17249018097) (lf 17249018097))) (node (node (lf 14295408787) (lf 136347495432227) (lf 1062977062656868400) (lf 14295408787)) (node (lf 58829174317131) (lf 116559507521564) (lf 58829174317131) (lf 58829174317131)) (node (lf 132506789388457) (lf 1117024657037197376) (lf 132506789388457) (lf 132506789388457)) (node (lf 3326259) (lf 1062960569982378058) (lf 3326259) (lf 3326259))) (node (node (lf 2214830097) (lf 1008885487810838544) (lf 2214830097) (lf 2214830097)) (node (lf 120410819158163) (lf 95668786429998) (lf 120410819158163) (lf 120410819158163)) (node (lf 17248952553) (lf 1008926171620704346) (lf 17248952553) (lf 17248952553)) (node (lf 3277149) (lf 9003056017858387312648) (lf 3277149) (lf 3277149)))) (node (node (node (lf 2617319431) (lf 11275624472) (lf 8707745989688981749780) (lf 2617319431)) (node (lf 32439284424723) (lf 954842294161932304) (lf 32439284424723) (lf 32439284424723)) (node (lf 9224371956933029675162) (lf 95662612414510) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846315739) (lf 1004418175557320724) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745239183) (lf 95662008434734) (lf 134153707094086) (lf 11745239183)) (node (lf 11806208975238511067168) (lf 136347495383064) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 1990819) (lf 113254932676666) (lf 1990819) (lf 1990819)) (node (lf 3260681) (lf 120952655151152) (lf 3260681) (lf 3260681))) (node (node (lf 963870385950048390) (lf 136347495530563) (lf 7453367412465659838520) (lf 963870385950048390)) (node (lf 8634058124478159274122) (lf 95665833492508) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846266603) (lf 1008923970718318668) (lf 16846266603) (lf 16846266603)) (node (lf 3506497) (lf 1062970465587003455) (lf 3506497) (lf 3506497))) (node (node (lf 1400995) (lf 92368640884752) (lf 1400995) (lf 1400995)) (node (lf 46734814781461) (lf 100066833432630) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 105012487651336) (lf 2007157) (lf 2007157)) (node (lf 3260777) (lf 129751768203276) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9739988966106397196292) (lf 117658683621400) (lf 11408900138) (lf 9739988966106397196292)) (node (lf 16443187349) (lf 4295196696) (lf 16443187349) (lf 16443187349)) (node (lf 68725987057693) (lf 8043708253324154880046) (lf 68725987057693) (lf 68725987057693)) (node (lf 1007727) (lf 778288) (lf 1007727) (lf 1007727))) (node (node (lf 10035244966473436856328) (lf 1080971124630487086) (lf 9002893904764476096550) (lf 10035244966473436856328)) (node (lf 11953868503918561476612) (lf 131948912148504) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1892455) (lf 1080983764853276730) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 1098983324787834936) (lf 3326229) (lf 3326229))) (node (node (lf 14698111123) (lf 1080980469741125716) (lf 7748542345840383574084) (lf 14698111123)) (node (lf 12322920488879339945998) (lf 136347495432220) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175177963) (lf 954876379022393422) (lf 16175177963) (lf 16175177963)) (node (lf 3195211) (lf 81372987424776) (lf 3195211) (lf 3195211))) (node (node (lf 8486322021408760414342) (lf 7822203192758487072784) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 117112149942421) (lf 11275305024) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 990896930509520904) (lf 2023543) (lf 2023543)) (node (lf 3252619) (lf 7305793435686459179020) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 89619861536784) (lf 93468420816916) (lf 1597573)) (node (lf 1400973) (lf 79169937997840) (lf 1400973) (lf 1400973)) (node (lf 9076798001593970114710) (lf 981902377785966678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147497) (lf 891817738975625228) (lf 8121147497) (lf 8121147497))) (node (node (lf 11476770955) (lf 117660831105052) (lf 101167015591986) (lf 11476770955)) (node (lf 9076653869361651925158) (lf 131952670539800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 100059853570102) (lf 1827031) (lf 1827031)) (node (lf 9445859000902036996286) (lf 15570821224) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14161240211) (lf 131952334995514) (lf 909835981346619440) (lf 14161240211)) (node (lf 1630405) (lf 1080987063388209176) (lf 1630405) (lf 1630405)) (node (lf 1621357445551800420) (lf 1117009263874179136) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3260715) (lf 1044943972181205062) (lf 3260715) (lf 3260715))) (node (node (lf 1319055) (lf 136352529088632) (lf 9003002015344788996178) (lf 1319055)) (node (lf 50033618231379) (lf 116556554731548) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129722695729) (lf 1008922873085821012) (lf 62129722695729) (lf 62129722695729)) (node (lf 3211609) (lf 1062924286098276360) (lf 3211609) (lf 3211609)))) (node (node (node (lf 4630618117) (lf 954870333050617872) (lf 1044916484390125588) (lf 4630618117)) (node (lf 855780147877691534) (lf 79173159321616) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51133398278219) (lf 819750794793762862) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445854497302812360888) (lf 14966489108) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 79174300680324) (lf 116559507521571) (lf 134152767569976) (lf 79174300680324)) (node (lf 11584834533905444192282) (lf 100060658843672) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1925349) (lf 1116992771199696950) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 882798991828877354) (lf 3162371) (lf 3162371))) (node (node (lf 1677910035) (lf 13087244352) (lf 7748524321546269409330) (lf 1677910035)) (node (lf 99740291233317385855918146) (lf 131952670539804) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16712081641) (lf 963883575726948428) (lf 16712081641) (lf 16712081641)) (node (lf 3506487) (lf 990907373118521426) (lf 3506487) (lf 3506487))) (node (node (lf 4362346521) (lf 92368640638992) (lf 4362346521) (lf 4362346521)) (node (lf 8043744303020015894674) (lf 1008901985317683246) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679219) (lf 1564767) (lf 7852679219) (lf 7852679219)) (node (lf 3473761) (lf 7231790286609372577804) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4765048839) (lf 107214061027352) (lf 9002920916466635718676) (lf 4765048839)) (node (lf 12282388627) (lf 8265123208911926280208) (lf 12282388627) (lf 12282388627)) (node (lf 53332555817037) (lf 1080959575597252654) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727732019293) (lf 1044940126843371540) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 13892706439) (lf 95662612439086) (lf 134153975529546) (lf 13892706439)) (node (lf 96718788228421268019740704) (lf 116553870213144) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7852597349) (lf 131948912050234) (lf 7852597349) (lf 7852597349)) (node (lf 3195149) (lf 1004410480989077554) (lf 3195149) (lf 3195149))) (node (node (lf 1677893641) (lf 954876383787122766) (lf 9002893914660080746552) (lf 1677893641)) (node (lf 59929625469003) (lf 963870381587218460) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943787) (lf 1080983764853276748) (lf 16040943787) (lf 16040943787)) (node (lf 3195205) (lf 1062977062656868447) (lf 3195205) (lf 3195205))) (node (node (lf 10846928735012479320070) (lf 954855489643642896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6241820693) (lf 119858042454074) (lf 6241820693) (lf 6241820693)) (node (lf 112434676557187077582389332) (lf 1004400582565707784) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3285391) (lf 882782497342357516) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188963496839159812) (lf 131954482479128) (lf 111062083518506) (lf 1188963496839159812)) (node (lf 31339772796967) (lf 117653515763736) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718491165) (lf 927837189072076846) (lf 68725718491165) (lf 68725718491165)) (node (lf 909407) (lf 12348809272) (lf 909407) (lf 909407))) (node (node (lf 10805715085) (lf 1116999921649516590) (lf 909824986230177840) (lf 10805715085)) (node (lf 15369674949) (lf 963883575726948376) (lf 15369674949) (lf 15369674949)) (node (lf 7986798663) (lf 113254932774976) (lf 7986798663) (lf 7986798663)) (node (lf 3391773) (lf 909834883244310596) (lf 3391773) (lf 3391773))) (node (node (lf 18143888187405) (lf 981902379597906006) (lf 9002920942854914785348) (lf 18143888187405)) (node (lf 13893197967) (lf 117653516156956) (lf 13893197967) (lf 13893197967)) (node (lf 7584211051) (lf 9150566958536455831630) (lf 7584211051) (lf 7584211051)) (node (lf 3375437) (lf 91268592222216) (lf 3375437) (lf 3375437))) (node (node (lf 128104447402121) (lf 8855220860888101011472) (lf 128104447402121) (lf 128104447402121)) (node (lf 134705007206549) (lf 119858042454092) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986896983) (lf 1044909887320743944) (lf 7986896983) (lf 7986896983)) (node (lf 3219847) (lf 8560172032700990390284) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3506557) (lf 7748542315054057996300) (lf 155653)) (node (lf 1044936279962468488) (lf 7822239221555506102288) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1098995421161226388) (lf 954876381975183438) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130791) (lf 1099000913752653832) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731907717) (lf 107214597963804) (lf 134151828045866) (lf 9731907717)) (node (lf 65424633159703) (lf 8321728536) (lf 65424633159703) (lf 65424633159703)) (node (lf 123160135155924) (lf 8043744282121173909550) (lf 123160135155924) (lf 123160135155924)) (node (lf 2105567) (lf 13288333382) (lf 2105567) (lf 2105567))) (node (node (lf 1812111379) (lf 1008913531129298998) (lf 891813885987192880) (lf 1812111379)) (node (lf 47834057990151) (lf 1008922871206674456) (lf 47834057990151) (lf 47834057990151)) (node (lf 15638257831) (lf 131948912148544) (lf 15638257831) (lf 15638257831)) (node (lf 3359007) (lf 1004423676336767044) (lf 3359007) (lf 3359007))) (node (node (lf 10478164982626875817996) (lf 1008926176385433690) (lf 8707854102468317904964) (lf 10478164982626875817996)) (node (lf 1974479) (lf 8322121756) (lf 1974479) (lf 1974479)) (node (lf 16175194347) (lf 8043744303011894837332) (lf 16175194347) (lf 16175194347)) (node (lf 3359055) (lf 107761266884616) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1204363) (lf 783715955024183312) (lf 108861583835156) (lf 1204363)) (node (lf 1433647) (lf 1008885487811166224) (lf 1433647) (lf 1433647)) (node (lf 6510272537) (lf 1008926174573494362) (lf 6510272537) (lf 6510272537)) (node (lf 8121131065) (lf 945860934504169484) (lf 8121131065) (lf 8121131065))) (node (node (lf 13624500363) (lf 131952334995484) (lf 120958225186866) (lf 13624500363)) (node (lf 35737953558553) (lf 95661806960664) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101304993) (lf 100060658925622) (lf 15101304993) (lf 15101304993)) (node (lf 8658067521) (lf 16376127604) (lf 8658067521) (lf 8658067521))) (node (node (lf 15944596496389) (lf 113260637044800) (lf 1044946171204288560) (lf 15944596496389)) (node (lf 15637995657) (lf 136347764326424) (lf 15637995657) (lf 15637995657)) (node (lf 16175145191) (lf 117656066375744) (lf 16175145191) (lf 16175145191)) (node (lf 3522863) (lf 945866978798223434) (lf 3522863) (lf 3522863))) (node (node (lf 1237135) (lf 79168729710608) (lf 1237135) (lf 1237135)) (node (lf 102158438002440724053245970) (lf 119855089664028) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323209264) (lf 981902374833176662) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3391835) (lf 9002812823478508863496) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10000375941) (lf 1080953530431176720) (lf 7231952420594004721684) (lf 10000375941)) (node (lf 62126769446959) (lf 9150512881256066826256) (lf 62126769446959) (lf 62126769446959)) (node (lf 138003542139091) (lf 95661807058990) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056315) (lf 828743701672427540) (lf 2056315) (lf 2056315))) (node (node (lf 5301739535) (lf 136350717468792) (lf 127556503011396) (lf 5301739535)) (node (lf 532543) (lf 1116992771199516696) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 9150539923744552026166) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 1004423674591936554) (lf 3260675) (lf 3260675))) (node (node (lf 3691175943) (lf 117660831105100) (lf 8560199075189475590194) (lf 3691175943)) (node (lf 129207314800843) (lf 95662612267036) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 963886874261880908) (lf 1925227) (lf 1925227)) (node (lf 3506491) (lf 1062964968028889170) (lf 3506491) (lf 3506491))) (node (node (lf 15100813457) (lf 954842291477118992) (lf 15100813457) (lf 15100813457)) (node (lf 6241820755) (lf 100066832941110) (lf 6241820755) (lf 6241820755)) (node (lf 16443662515) (lf 860268901815189512) (lf 16443662515) (lf 16443662515)) (node (lf 3195235) (lf 97865930522636) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11208351879) (lf 13086752792) (lf 8707908119275567382548) (lf 11208351879)) (node (lf 12416606357) (lf 9150666003643397701648) (lf 12416606357) (lf 12416606357)) (node (lf 51133398229021) (lf 963865983540887598) (lf 51133398229021) (lf 51133398229021)) (node (lf 14020102025499227553884) (lf 1098983322371915796) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 26939175854093) (lf 963877534318641198) (lf 129757942218856) (lf 26939175854093)) (node (lf 680003) (lf 136347495432216) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 123151745384506) (lf 15906709733) (lf 15906709733)) (node (lf 3408145) (lf 1098983324385181746) (lf 3408145) (lf 3408145))) (node (node (lf 84626873552489231146975240) (lf 1080977173353726030) (lf 8707854095871248138296) (lf 84626873552489231146975240)) (node (lf 59928551661581) (lf 5100797980) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 123153624596556) (lf 1941613) (lf 1941613)) (node (lf 3162439) (lf 76974940848136) (lf 3162439) (lf 3162439))) (node (node (lf 100616656707719) (lf 1116985076229275664) (lf 100616656707719) (lf 100616656707719)) (node (lf 51132995510293) (lf 11274911808) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712114419) (lf 891787499385962504) (lf 16712114419) (lf 16712114419)) (node (lf 3506545) (lf 1044912086343614476) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 155655) (lf 3408255) (lf 9002920912068589207564) (lf 155655)) (node (lf 10994736881380318601250) (lf 9150404794865009737744) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7986667603) (lf 1117005968560816206) (lf 7986667603) (lf 7986667603)) (node (lf 16577880247) (lf 12818939916) (lf 16577880247) (lf 16577880247))) (node (node (lf 1138699) (lf 5100560412) (lf 13288128560) (lf 1138699)) (node (lf 101717107957927) (lf 11274813464) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 8855419035764380090414) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 14966931530) (lf 2056415) (lf 2056415))) (node (node (lf 10134659219) (lf 107214598537270) (lf 1062950674377408560) (lf 10134659219)) (node (lf 12027736550504384708614) (lf 1008923970718318616) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16577781927) (lf 1080977167783411776) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 1062972120760156228) (lf 3490079) (lf 3490079))) (node (node (lf 270351) (lf 1080987066810892384) (lf 8707773038774536716358) (lf 270351)) (node (lf 16174932113) (lf 1080977167783411740) (lf 16174932113) (lf 16174932113)) (node (lf 16040943823) (lf 963886876812034132) (lf 16040943823) (lf 16040943823)) (node (lf 3539279) (lf 129751499767816) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1597587) (lf 89619861815312) (lf 127553281785876) (lf 1597587)) (node (lf 26941189316623) (lf 927820693310636048) (lf 26941189316623) (lf 26941189316623)) (node (lf 8120868889) (lf 1080987067146436704) (lf 8120868889) (lf 8120868889)) (node (lf 136905775554793) (lf 1044957718492545036) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 42332338626571) (lf 13087244316) (lf 107764488110136) (lf 42332338626571)) (node (lf 12416639145) (lf 963865983540641816) (lf 12416639145) (lf 12416639145)) (node (lf 827459) (lf 1080963973643763766) (lf 827459) (lf 827459)) (node (lf 8657969249) (lf 909818390569893926) (lf 8657969249) (lf 8657969249))) (node (node (lf 10182981044251920580612) (lf 123158389325888) (lf 1044956066809086000) (lf 10182981044251920580612)) (node (lf 127556637982856) (lf 11274813468) (lf 127556637982856) (lf 127556637982856)) (node (lf 15638257833) (lf 1080987063388209216) (lf 15638257833) (lf 15638257833)) (node (lf 3195187) (lf 1044946171204460618) (lf 3195187) (lf 3195187))) (node (node (lf 8191210140627507527822) (lf 954842291477086224) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 133605092925651) (lf 1117024657037197340) (lf 133605092925651) (lf 133605092925651)) (node (lf 141303419347177) (lf 9150666042126304673878) (lf 141303419347177) (lf 141303419347177)) (node (lf 3539291) (lf 8560199052099731406856) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1105927) (lf 89619862355984) (lf 7453367392674450538516) (lf 1105927)) (node (lf 1369155863667154990) (lf 8265096187314162008080) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 120410684874907) (lf 1080959575597203502) (lf 120410684874907) (lf 120410684874907)) (node (lf 8389615675) (lf 1004413777510744084) (lf 8389615675) (lf 8389615675))) (node (node (lf 5301985295) (lf 95668450836526) (lf 120959567364166) (lf 5301985295)) (node (lf 1564855) (lf 113254932627480) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 1080963974449463350) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 108864469516336) (lf 3326211) (lf 3326211))) (node (node (lf 12282159239) (lf 131952334995532) (lf 9002956961756329164850) (lf 12282159239)) (node (lf 981897982089117834) (lf 1008901980485435420) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255266891) (lf 1117009263874179148) (lf 8255266891) (lf 8255266891)) (node (lf 3408193) (lf 1044956072647655516) (lf 3408193) (lf 3408193))) (node (node (lf 352291) (lf 79173158928400) (lf 352291) (lf 352291)) (node (lf 51132995625029) (lf 1008906383364194358) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315699) (lf 747672311309844488) (lf 16846315699) (lf 16846315699)) (node (lf 3178857) (lf 111060070252556) (lf 3178857) (lf 3178857)))) (node (node (node (lf 7305658333200028598407) (lf 13086851096) (lf 107763280150566) (lf 7305658333200028598407)) (node (lf 16443138197) (lf 95660598853656) (lf 16443138197) (lf 16443138197)) (node (lf 53332555767837) (lf 1116988373153185838) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056879) (lf 12819185706) (lf 1056879) (lf 1056879))) (node (node (lf 10035244958226898321416) (lf 1080959575597105187) (lf 828753594659766310) (lf 10035244958226898321416)) (node (lf 1728707) (lf 117653516156952) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 1117005965339246650) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 990893079467360312) (lf 3178773) (lf 3178773))) (node (node (lf 3959644179) (lf 963886881576763476) (lf 7453376426261984362564) (lf 3959644179)) (node (lf 12249124504285601103884) (lf 119852807749660) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 13429788193594314408036) (lf 8043735292514105196622) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293511) (lf 7453115184498247565320) (lf 3293511) (lf 3293511))) (node (node (lf 6715398561535624495238) (lf 783705504295010320) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 134705007206611) (lf 123156577386560) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114389) (lf 945860934235734024) (lf 16712114389) (lf 16712114389)) (node (lf 3277173) (lf 7453313345080875483148) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 8707908114877520871436) (lf 1138821)) (node (lf 15772016811) (lf 1008885487811117072) (lf 15772016811) (lf 15772016811)) (node (lf 999917328870719638) (lf 1080980470076670036) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9150697582724241866934) (lf 828739303625916428) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5033517067) (lf 113260637044764) (lf 15570108464) (lf 5033517067)) (node (lf 135801968418983) (lf 117659019165720) (lf 135801968418983) (lf 135801968418983)) (node (lf 778319) (lf 9150666020136072118318) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 14765514844) (lf 2023615) (lf 2023615))) (node (node (lf 12013723795) (lf 116561319460922) (lf 1044942872669356080) (lf 12013723795)) (node (lf 15503909063) (lf 1008926169741606936) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642343) (lf 981901273039798336) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309863) (lf 945864779774967878) (lf 3309863) (lf 3309863))) (node (node (lf 86441664369572614215221262) (lf 123158389555296) (lf 8707854105766852788298) (lf 86441664369572614215221262)) (node (lf 16175079569) (lf 1008922871206674460) (lf 16175079569) (lf 16175079569)) (node (lf 16040714415) (lf 981901275321548884) (lf 16040714415) (lf 16040714415)) (node (lf 3293523) (lf 909801896485978120) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1409359877) (lf 107212048007184) (lf 882786895388868628) (lf 1409359877)) (node (lf 91277957943849737030778894) (lf 1008885487811264528) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1549304248285167640) (lf 131952670638192) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 141303956283577) (lf 1099000914021089292) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 9887797112474035109892) (lf 11274911779) (lf 120958627840056) (lf 9887797112474035109892)) (node (lf 136351858475176) (lf 95665833492504) (lf 136351858475176) (lf 136351858475176)) (node (lf 942115) (lf 963870381587398710) (lf 942115) (lf 942115)) (node (lf 17249018081) (lf 1062972118746890278) (lf 17249018081) (lf 17249018081))) (node (node (lf 14295408773) (lf 136347495456832) (lf 1099005860212703280) (lf 14295408773)) (node (lf 43435877294091) (lf 117659019165724) (lf 43435877294091) (lf 43435877294091)) (node (lf 16712016101) (lf 131949717749824) (lf 16712016101) (lf 16712016101)) (node (lf 3359031) (lf 1062972121162809418) (lf 3359031) (lf 3359031))) (node (node (lf 4362346525) (lf 1080943082922508304) (lf 4362346525) (lf 4362346525)) (node (lf 120410953375891) (lf 95668786528302) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153054011731837160) (lf 9150666047623862812768) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3318163) (lf 81373255860236) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 95660598911000) (lf 9002893894868871446548) (lf 4764803079)) (node (lf 63225878470707) (lf 8265105194513416765456) (lf 63225878470707) (lf 63225878470707)) (node (lf 9224371956933029609626) (lf 954858784151830574) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250203) (lf 990896931314827284) (lf 16846250203) (lf 16846250203))) (node (node (lf 11745222795) (lf 107214061174830) (lf 120959835799626) (lf 11745222795)) (node (lf 11806492703664705568816) (lf 8321974296) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8929278100447367282850) (lf 116553870213178) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293449) (lf 127556167467056) (lf 3293449) (lf 3293449))) (node (node (lf 13745439023113) (lf 136352529055820) (lf 7748515317645549535288) (lf 13745439023113)) (node (lf 51132458688581) (lf 100059853537308) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906726091) (lf 1080981565829988428) (lf 15906726091) (lf 15906726091)) (node (lf 3522881) (lf 1062970465587028060) (lf 3522881) (lf 3522881))) (node (node (lf 1466531) (lf 92368640933904) (lf 1466531) (lf 1466531)) (node (lf 64327135158293) (lf 11274813498) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867123) (lf 74773166424072) (lf 68727597867123) (lf 68727597867123)) (node (lf 3309929) (lf 134149814779916) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1188959098322862084) (lf 117660831105048) (lf 101166478721066) (lf 1188959098322862084)) (node (lf 2007189) (lf 5100503064) (lf 2007189) (lf 2007189)) (node (lf 68725718556749) (lf 8265069182209072152622) (lf 68725718556749) (lf 68725718556749)) (node (lf 1007711) (lf 12819251250) (lf 1007711) (lf 1007711))) (node (node (lf 9731956877) (lf 1116988373152940067) (lf 7305793452179133595690) (lf 9731956877)) (node (lf 11953940561512599404548) (lf 136347495530520) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 1117012562409111610) (lf 7047274567) (lf 7047274567)) (node (lf 3375385) (lf 1099000916973879352) (lf 3375385) (lf 3375385))) (node (node (lf 14698111115) (lf 1080980471888609364) (lf 8117477227315245695044) (lf 14698111115)) (node (lf 12322920488879339913230) (lf 8322023452) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175177957) (lf 8265105228598277226574) (lf 16175177957) (lf 16175177957)) (node (lf 3244363) (lf 666607514862911496) (lf 3244363) (lf 3244363))) (node (node (lf 8486322024707295297670) (lf 7895990169053459496976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 134704470319253) (lf 113260972589132) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147507) (lf 990866691188293640) (lf 8121147507) (lf 8121147507)) (node (lf 3424633) (lf 7453367388276404027404) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138823) (lf 107212047581200) (lf 9932505108) (lf 1138823)) (node (lf 1941675) (lf 927820693310537744) (lf 1941675) (lf 1941675)) (node (lf 6510272597) (lf 1008923975550238806) (lf 6510272597) (lf 6510272597)) (node (lf 8121147449) (lf 891789698409218060) (lf 8121147449) (lf 8121147449))) (node (node (lf 13624254603) (lf 119859854393372) (lf 107764085456946) (lf 13624254603)) (node (lf 9076653869361651925142) (lf 136350717116440) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 100060658876470) (lf 1827023) (lf 1827023)) (node (lf 2105473) (lf 15570108511) (lf 2105473) (lf 2105473))) (node (node (lf 14161436819) (lf 5100797987) (lf 990900775847247920) (lf 14161436819)) (node (lf 15637995717) (lf 1117015860944044056) (lf 15637995717) (lf 15637995717)) (node (lf 1621361843598311524) (lf 116556554731584) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3309867) (lf 1062958370959122502) (lf 3309867) (lf 3309867))) (node (node (lf 1564833) (lf 79166716444688) (lf 8707908153360427843666) (lf 1564833)) (node (lf 63228026216531) (lf 981902372551442460) (lf 63228026216531) (lf 63228026216531)) (node (lf 13577380161132323242088) (lf 9150666041026793046100) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3227993) (lf 1098953083654111240) (lf 3227993) (lf 3227993)))) (node (node (node (lf 4630683653) (lf 963877532305375248) (lf 1062930883168043028) (lf 4630683653)) (node (lf 1071961176664260774) (lf 7822347307946563190800) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 104575551798932480008470554) (lf 7822239238048180518958) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410315284664) (lf 81370236190740) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1171471) (lf 116559507521603) (lf 108864805060676) (lf 1171471)) (node (lf 11585104751532957909034) (lf 927841584031383576) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1990885) (lf 100063880249398) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 1004410480452206634) (lf 3187075) (lf 3187075))) (node (node (lf 1677910023) (lf 113262784528460) (lf 8117459203021131530290) (lf 1677910023)) (node (lf 99739700883462732043010058) (lf 136350717116444) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803241) (lf 981897974504865868) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522871) (lf 1004423677276291154) (lf 3522871) (lf 3522871))) (node (node (lf 6509830169) (lf 783705503086903312) (lf 6509830169) (lf 6509830169)) (node (lf 8929188018558074372242) (lf 1080959579355742254) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7718199347) (lf 134155384815679) (lf 7718199347) (lf 7718199347)) (node (lf 3490145) (lf 7453151215494289850380) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9597689991) (lf 107214597963800) (lf 8117513229723985657876) (lf 9597689991)) (node (lf 16308953267) (lf 8855419019271705673744) (lf 16308953267) (lf 16308953267)) (node (lf 68725987057755) (lf 1116988373153087534) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366109) (lf 1044916484390510612) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892968591) (lf 107214061273134) (lf 127557442535506) (lf 13892968591)) (node (lf 1597507) (lf 117653516058648) (lf 1597507) (lf 1597507)) (node (lf 7047258181) (lf 136347495432250) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 1004413779524010034) (lf 3244301) (lf 3244301))) (node (node (lf 3825410069) (lf 963883583041880142) (lf 8117477220718175928376) (lf 3825410069)) (node (lf 51132458688525) (lf 1080963973643681820) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250187) (lf 1117012562409111628) (lf 16846250187) (lf 16846250187)) (node (lf 3227973) (lf 1062977070374420584) (lf 3227973) (lf 3227973))) (node (node (lf 10847144907794593103878) (lf 963862688898400272) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7852433477) (lf 123156577386554) (lf 7852433477) (lf 7852433477)) (node (lf 13724918087124272316500) (lf 860288693024784392) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3375473) (lf 891789696731316236) (lf 3375473) (lf 3375473)))) (node (node (node (lf 92918464454791) (lf 136352529055768) (lf 115460130095146) (lf 92918464454791)) (node (lf 31339772796951) (lf 119852807454744) (lf 31339772796951) (lf 31339772796951)) (node (lf 105181121531399715726983244) (lf 8265096203806836424750) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 115457138689183988937637950) (lf 13154902084) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805715081) (lf 95668451377198) (lf 945853783786012720) (lf 10805715081)) (node (lf 14295801989) (lf 1008919572671741976) (lf 14295801989) (lf 14295801989)) (node (lf 6912794663) (lf 116553870311488) (lf 6912794663) (lf 6912794663)) (node (lf 3440925) (lf 1004413780731969604) (lf 3440925) (lf 3440925))) (node (node (lf 51129237020685) (lf 1008923977362178134) (lf 8117513256112264724548) (lf 51129237020685)) (node (lf 16040714439) (lf 119852807847964) (lf 16040714439) (lf 16040714439)) (node (lf 7584211023) (lf 9150593980134220103758) (lf 7584211023) (lf 7584211023)) (node (lf 3391821) (lf 93467615510536) (lf 3391821) (lf 3391821))) (node (node (lf 128105521160329) (lf 9150368766067990708240) (lf 128105521160329) (lf 128105521160329)) (node (lf 134704470204565) (lf 123156577386572) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986896951) (lf 1044957718224109576) (lf 7986896951) (lf 7986896951)) (node (lf 3375485) (lf 8707745985290935238668) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 286725) (lf 3539325) (lf 8117477196528920117260) (lf 286725)) (node (lf 1044936279962468488) (lf 7896026197850478526480) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1098999269653250196) (lf 963883581229940814) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130775) (lf 860268902083624972) (lf 16712130775) (lf 16712130775))) (node (node (lf 11342520453) (lf 10939219996) (lf 11945787440) (lf 11342520453)) (node (lf 93696104730989123407855638) (lf 95668786282520) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15034196186) (lf 8265105211006091182126) (lf 15034196186) (lf 15034196186)) (node (lf 2105535) (lf 14966898758) (lf 2105535) (lf 2105535))) (node (node (lf 3422724115) (lf 1080963977066709046) (lf 909828284765110320) (lf 3422724115)) (node (lf 12027736550504854511682) (lf 1080980466318344216) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040911047) (lf 136347495530560) (lf 16040911047) (lf 16040911047)) (node (lf 3408159) (lf 1044942872669577284) (lf 3408159) (lf 3408159))) (node (node (lf 10478164980977407000588) (lf 1080983770423492698) (lf 9003002007648207601732) (lf 10478164980977407000588)) (node (lf 1695889) (lf 954876376337989660) (lf 1695889) (lf 1695889)) (node (lf 16175194343) (lf 8265105231896812109908) (lf 16175194343) (lf 16175194343)) (node (lf 3408207) (lf 111059801817096) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1335435) (lf 878297594512916496) (lf 111060607123476) (lf 1335435)) (node (lf 26941189349415) (lf 1080943082922835984) (lf 26941189349415) (lf 26941189349415)) (node (lf 8120885273) (lf 1080983768611553370) (lf 8120885273) (lf 8120885273)) (node (lf 8658034793) (lf 1004418175020449804) (lf 8658034793) (lf 8658034793))) (node (node (lf 7453250302387237781643) (lf 131954482479132) (lf 127555295051826) (lf 7453250302387237781643)) (node (lf 66524816023607) (lf 95662612267032) (lf 66524816023607) (lf 66524816023607)) (node (lf 1153045214564941984) (lf 927841584031465526) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034801) (lf 16375513183) (lf 8658034801) (lf 8658034801))) (node (node (lf 46731190542357) (lf 113262784528448) (lf 1062960569982206000) (lf 46731190542357)) (node (lf 1908933) (lf 95668786282524) (lf 1908933) (lf 1908933)) (node (lf 132506789404841) (lf 1080983764853276736) (lf 132506789404841) (lf 132506789404841)) (node (lf 3211569) (lf 1004418179181199434) (lf 3211569) (lf 3211569))) (node (node (lf 1564823) (lf 79169132363792) (lf 1564823) (lf 1564823)) (node (lf 102158438020455122562727954) (lf 1080987063388209180) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132188991536) (lf 8855446079352376918102) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3440987) (lf 7453367386077380771848) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221601413) (lf 1080971122617221136) (lf 7748461254658811691028) (lf 13221601413)) (node (lf 62125695688721) (lf 927820696397660176) (lf 62125695688721) (lf 62125695688721)) (node (lf 121510733439131) (lf 95662612365358) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615731) (lf 882786897200971796) (lf 8389615731) (lf 8389615731))) (node (node (lf 3154239499) (lf 11275624572) (lf 129755526299716) (lf 3154239499)) (node (lf 516155) (lf 100063880069144) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 8855446061760190873654) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 105015708942384) (lf 3285391) (lf 3285391))) (node (node (lf 5838921751) (lf 119859854393420) (lf 9002920932959310135346) (lf 5838921751)) (node (lf 120410416439435) (lf 927837185984806940) (lf 120410416439435) (lf 120410416439435)) (node (lf 7315742795) (lf 981901273039798348) (lf 7315742795) (lf 7315742795)) (node (lf 3522875) (lf 1062972121699680338) (lf 3522875) (lf 3522875))) (node (node (lf 15033704592) (lf 1008885487810871312) (lf 15033704592) (lf 15033704592)) (node (lf 5704933445) (lf 100066833039414) (lf 5704933445) (lf 5704933445)) (node (lf 16577880275) (lf 666607518017028104) (lf 16577880275) (lf 16577880275)) (node (lf 3260771) (lf 101164465455116) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13355835527) (lf 5100560408) (lf 9003074038853966594068) (lf 13355835527)) (node (lf 16443187379) (lf 1080943083728535568) (lf 16443187379) (lf 16443187379)) (node (lf 68725718605853) (lf 981880382318805038) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020088513050675347548) (lf 1099000914557960212) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 26939175854089) (lf 981891932828155950) (lf 134155988795496) (lf 26939175854089)) (node (lf 1614019) (lf 8322023448) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 131948912148538) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 1099000916571226162) (lf 3457297) (lf 3457297))) (node (node (lf 1269787) (lf 1117005970372755534) (lf 9003002001051137835064) (lf 1269787)) (node (lf 59929625468941) (lf 113254932676636) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930667) (lf 1117024657037197388) (lf 68727060930667) (lf 68727060930667)) (node (lf 3211591) (lf 630578717843881992) (lf 3211591) (lf 3211591))) (node (node (lf 127005875314855) (lf 92368641425424) (lf 127005875314855) (lf 127005875314855)) (node (lf 64327672045589) (lf 113260972589120) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662549) (lf 909832137216704520) (lf 16443662549) (lf 16443662549)) (node (lf 3539313) (lf 1062926485121531916) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 286739) (lf 3441023) (lf 8707809035685718540300) (lf 286739)) (node (lf 10994736874783047434250) (lf 819734305340571664) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 135804116164807) (lf 113260972965966) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781975) (lf 9396019212) (lf 16577781975) (lf 16577781975))) (node (node (lf 2885787659) (lf 10939367452) (lf 13556596784) (lf 2885787659)) (node (lf 101717107859607) (lf 11274911768) (lf 101717107859607) (lf 101717107859607)) (node (lf 794719) (lf 8855446057362144362542) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 14094426194) (lf 2056383) (lf 2056383))) (node (node (lf 10403094675) (lf 10939269178) (lf 1098979471933243440) (lf 10403094675)) (node (lf 98531217821735768159698950) (lf 1080981565829988376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15503777959) (lf 1117005965339246656) (lf 15503777959) (lf 15503777959)) (node (lf 3522847) (lf 1099000917779185732) (lf 3522847) (lf 3522847))) (node (node (lf 778273) (lf 1080987068958376032) (lf 8707908146763358076998) (lf 778273)) (node (lf 1974497) (lf 1117005965339246620) (lf 1974497) (lf 1974497)) (node (lf 16040943791) (lf 8265123246295321624660) (lf 16040943791) (lf 16040943791)) (node (lf 3162451) (lf 134149546344456) (lf 3162451) (lf 3162451)))) (node (node (node (lf 7158066364012550996100) (lf 89619861864464) (lf 129752305074196) (lf 7158066364012550996100)) (node (lf 91277957943850287122169894) (lf 954842291477512208) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8120967193) (lf 1117015864165466208) (lf 8120967193) (lf 8120967193)) (node (lf 136905775554745) (lf 1062954524816015372) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 15944059559941) (lf 95668787241006) (lf 108863999754296) (lf 15944059559941)) (node (lf 16711622839) (lf 1008901980485435416) (lf 16711622839) (lf 16711622839)) (node (lf 876647) (lf 1116992771199598646) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 1004413778718703654) (lf 8657969217) (lf 8657969217))) (node (node (lf 10182981046450943836164) (lf 131952334995520) (lf 1062970465587003440) (lf 10182981046450943836164)) (node (lf 1663051) (lf 11274911772) (lf 1663051) (lf 1663051)) (node (lf 136905372803301) (lf 1117015860944044096) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277107) (lf 1044957722653294666) (lf 3277107) (lf 3277107))) (node (node (lf 1318945) (lf 963849490866044944) (lf 1318945) (lf 1318945)) (node (lf 118211795902611) (lf 136347764326428) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175177961) (lf 1117010363654537302) (lf 16175177961) (lf 16175177961)) (node (lf 3178845) (lf 8707773004689676255240) (lf 3178845) (lf 3178845)))) (node (node (node (lf 1006706695) (lf 107212048400400) (lf 7748515297854340235284) (lf 1006706695)) (node (lf 1369155862660497424) (lf 8855391997673941401616) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 9224371956933029675210) (lf 1116988373153038382) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255332443) (lf 945860935041040404) (lf 8255332443) (lf 8255332443))) (node (node (lf 9731956875) (lf 95661806960675) (lf 127556637229126) (lf 9731956875)) (node (lf 1564847) (lf 123151745237016) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 1116992771468492854) (lf 1925283) (lf 1925283)) (node (lf 3178761) (lf 115461539381296) (lf 3178761) (lf 3178761))) (node (node (lf 14429642887) (lf 131954482479180) (lf 8560280139982768406578) (lf 14429642887)) (node (lf 1053955576127045770) (lf 1080959575597105180) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7181262891) (lf 116556554731596) (lf 7181262891) (lf 7181262891)) (node (lf 3440961) (lf 1044956066809110620) (lf 3440961) (lf 3440961))) (node (node (lf 417827) (lf 783718703803252752) (lf 417827) (lf 417827)) (node (lf 51132995624981) (lf 1080963977402253366) (lf 51132995624981) (lf 51132995624981)) (node (lf 16309182643) (lf 860280996443275272) (lf 16309182643) (lf 16309182643)) (node (lf 3211625) (lf 120955675049996) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1122313) (lf 113262784528408) (lf 111061815083046) (lf 1122313)) (node (lf 1515669) (lf 100059182235672) (lf 1515669) (lf 1515669)) (node (lf 68725987057741) (lf 95665833738286) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056863) (lf 516144) (lf 1056863) (lf 1056863))) (node (node (lf 10035244966473436872716) (lf 1080959579020197934) (lf 891803990382477350) (lf 10035244966473436872716)) (node (lf 1613893) (lf 119852807847960) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 1008922871206674490) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 1044940129259290680) (lf 3277077) (lf 3277077))) (node (node (lf 3959644171) (lf 981901280086278228) (lf 8707755023276515573828) (lf 3959644171)) (node (lf 1695823) (lf 123151745286172) (lf 1695823) (lf 1695823)) (node (lf 13429734148749317144652) (lf 8265096221399022469198) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3342663) (lf 8559919828922833928200) (lf 3342663) (lf 3342663))) (node (node (lf 8486322024707362447522) (lf 783705505100316688) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 121510330785941) (lf 131952670539840) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443547861) (lf 945830694914506760) (lf 16443547861) (lf 16443547861)) (node (lf 3309941) (lf 8117396131735627300876) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204357) (lf 95668450910254) (lf 9003074034455920082956) (lf 1204357)) (node (lf 15771984011) (lf 1080943082922786832) (lf 15771984011) (lf 15771984011)) (node (lf 1108007568553951382) (lf 1117009267095699540) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2039929) (lf 882782499154460684) (lf 2039929) (lf 2039929))) (node (node (lf 9597722763) (lf 113262784528412) (lf 15838576688) (lf 9597722763)) (node (lf 135801968320663) (lf 119858042454040) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843423) (lf 1080959576402952238) (lf 1843423) (lf 1843423)) (node (lf 1958111) (lf 14764728412) (lf 1958111) (lf 1958111))) (node (node (lf 14161207443) (lf 123156241842234) (lf 1062957271447273520) (lf 14161207443)) (node (lf 14430036103) (lf 1117012562409111576) (lf 14430036103) (lf 14430036103)) (node (lf 66528037642341) (lf 1008922871206674496) (lf 66528037642341) (lf 66528037642341)) (node (lf 3162411) (lf 990900776048754758) (lf 3162411) (lf 3162411))) (node (node (lf 1319067) (lf 1117024662070427760) (lf 8707908148962381332554) (lf 1319067)) (node (lf 131956429406352) (lf 1080980466318344220) (lf 131956429406352) (lf 131956429406352)) (node (lf 8855513644349823500462) (lf 8855446078252865290324) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3342675) (lf 990866690986606600) (lf 3342675) (lf 3342675)))) (node (node (node (lf 4630585349) (lf 927831143100301328) (lf 909808493555744788) (lf 4630585349)) (node (lf 96218744414351) (lf 1080943082922934288) (lf 96218744414351) (lf 96218744414351)) (node (lf 1549304248956272664) (lf 136350717149304) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 141303956185273) (lf 12819005460) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9731940491) (lf 11275624524) (lf 127555697705016) (lf 9731940491)) (node (lf 32439015923739) (lf 100059450884120) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 1008906378532192310) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952545) (lf 1099000915765919782) (lf 17248952545) (lf 17248952545))) (node (node (lf 116558232961156) (lf 136352529055808) (lf 7748515314347014651954) (lf 116558232961156)) (node (lf 58829979623499) (lf 119858042454044) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835899561) (lf 136347764326464) (lf 136904835899561) (lf 136904835899561)) (node (lf 3408183) (lf 1099000918181838922) (lf 3408183) (lf 3408183))) (node (node (lf 6509830173) (lf 1116971880478343184) (lf 6509830173) (lf 6509830173)) (node (lf 133605092909203) (lf 954858789789138990) (lf 133605092909203) (lf 133605092909203)) (node (lf 1990771) (lf 1117015861212676192) (lf 1990771) (lf 1990771)) (node (lf 3375457) (lf 666609713886167052) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2617368583) (lf 95668450738200) (lf 7748542319452104507412) (lf 2617368583)) (node (lf 11289920813158002606098) (lf 8855401004873196158992) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956382669815962) (lf 963865983540789294) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 138004951548122) (lf 990873288258060308) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 13892706443) (lf 95662612267043) (lf 127556905664586) (lf 13892706443)) (node (lf 11806492703664705568800) (lf 5100797976) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1876069) (lf 119852807749690) (lf 1876069) (lf 1876069)) (node (lf 3326217) (lf 134153237332016) (lf 3326217) (lf 3326217))) (node (node (lf 1677910025) (lf 10939760716) (lf 8117450199120411656248) (lf 1677910025)) (node (lf 59928551710789) (lf 100060658843676) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726059) (lf 1117010363385823308) (lf 15906726059) (lf 15906726059)) (node (lf 3547567) (lf 1062972122370768988) (lf 3547567) (lf 3547567))) (node (node (lf 1368103) (lf 92368641032208) (lf 1368103) (lf 1368103)) (node (lf 6241820741) (lf 11274911802) (lf 6241820741) (lf 6241820741)) (node (lf 68727329415253) (lf 122604673695752) (lf 68727329415253) (lf 68727329415253)) (node (lf 3178861) (lf 801717702841729036) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1188963496369373188) (lf 119859854393368) (lf 107763548586026) (lf 1188963496369373188)) (node (lf 134152768077972) (lf 113254932381720) (lf 134152768077972) (lf 134152768077972)) (node (lf 51132995575837) (lf 8855364992568851546158) (lf 51132995575837) (lf 51132995575837)) (node (lf 974959) (lf 14966734898) (lf 974959) (lf 974959))) (node (node (lf 9731956873) (lf 1116988376039227438) (lf 8560172049193664806954) (lf 9731956873)) (node (lf 11953940565910645915652) (lf 8322121752) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 1117024657037197370) (lf 7047274535) (lf 7047274535)) (node (lf 3424537) (lf 891820484734795844) (lf 3424537) (lf 3424537))) (node (node (lf 119857170497674) (lf 1117009268907638868) (lf 8560199085085080240196) (lf 119857170497674)) (node (lf 13893198023) (lf 113254932774940) (lf 13893198023) (lf 13893198023)) (node (lf 131957302051044) (lf 9150548944137946316878) (lf 131957302051044) (lf 131957302051044)) (node (lf 3260747) (lf 6789068426640514777096) (lf 3260747) (lf 3260747))) (node (node (lf 101716168335497) (lf 8043564121643404345360) (lf 101716168335497) (lf 101716168335497)) (node (lf 134705007206597) (lf 116559507521612) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147479) (lf 1004423672310235144) (lf 8121147479) (lf 8121147479)) (node (lf 3449251) (lf 7748515293456293724172) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 89619861569552) (lf 97866467393556) (lf 1204359)) (node (lf 15906201741) (lf 954842291477413904) (lf 15906201741) (lf 15906201741)) (node (lf 8120885333) (lf 1080981569588297814) (lf 8120885333) (lf 8120885333)) (node (lf 8658034805) (lf 1004411577950584844) (lf 8658034805) (lf 8658034805))) (node (node (lf 11476787339) (lf 123151745048604) (lf 108863597101106) (lf 11476787339)) (node (lf 9076653869361651826838) (lf 11275304984) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 954863182198292534) (lf 1843297) (lf 1843297)) (node (lf 8658067577) (lf 15839256684) (lf 8658067577) (lf 8658067577))) (node (node (lf 7748434236364146507923) (lf 10939367488) (lf 1062958370958917680) (lf 7748434236364146507923)) (node (lf 13356277897) (lf 123153624596504) (lf 13356277897) (lf 13356277897)) (node (lf 1621361844068098150) (lf 1008923970718318656) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3326251) (lf 1062972120894373958) (lf 3326251) (lf 3326251))) (node (node (lf 1269911) (lf 92368640606224) (lf 8707908158857985982556) (lf 1269911)) (node (lf 50033618214931) (lf 1008923970718318620) (lf 50033618214931) (lf 50033618214931)) (node (lf 111225898279995991999184944) (lf 1080980467123880020) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3277145) (lf 7305712368694143107080) (lf 3277145) (lf 3277145)))) (node (node (node (lf 9463472261) (lf 981891930814890000) (lf 1098959680723877908) (lf 9463472261)) (node (lf 1071961176664260750) (lf 7896134284241535614992) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104576584825608357357961242) (lf 8264961095818015064110) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1121531563521933496) (lf 860285395295158292) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1140973579) (lf 117660831776854) (lf 111063828348996) (lf 1140973579)) (node (lf 11585104751532957909018) (lf 954863182198259736) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1876163) (lf 9150512902146787754038) (lf 1876163) (lf 1876163)) (node (lf 3195139) (lf 1004413778987139114) (lf 3195139) (lf 3195139))) (node (node (lf 3691192343) (lf 116553870311459) (lf 8560181060790966075442) (lf 3691192343)) (node (lf 99740291179273090748661770) (lf 11275304988) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175145129) (lf 1008919572671742028) (lf 16175145129) (lf 16175145129)) (node (lf 3359035) (lf 1044950575089516626) (lf 3359035) (lf 3359035))) (node (node (lf 4362346513) (lf 819734300642738192) (lf 4362346513) (lf 4362346513)) (node (lf 8929206032956583854226) (lf 1116988376374771758) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577896691) (lf 860264503768612872) (lf 16577896691) (lf 16577896691)) (node (lf 3514795) (lf 8707529812508821061644) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 13086703640) (lf 8707809040083765051412) (lf 10134560903)) (node (lf 16308920467) (lf 8855446040869469945872) (lf 16308920467) (lf 16308920467)) (node (lf 53332555816989) (lf 95665833639982) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419804) (lf 1044957719029415956) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 7600842263877932630150) (lf 927848737299611694) (lf 127558113624156) (lf 7600842263877932630150)) (node (lf 565315) (lf 119852807749656) (lf 565315) (lf 565315)) (node (lf 7852630117) (lf 8322023482) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 1004418177570586674) (lf 3293453) (lf 3293453))) (node (node (lf 2214797321) (lf 1008919577168183374) (lf 8707773031077955321912) (lf 2214797321)) (node (lf 59928551710733) (lf 1116992771199516700) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846250155) (lf 119855089664076) (lf 16846250155) (lf 16846250155)) (node (lf 3260741) (lf 1099005865245966440) (lf 3260741) (lf 3260741))) (node (node (lf 100617059377319) (lf 981877087407915024) (lf 100617059377319) (lf 100617059377319)) (node (lf 5704818709) (lf 131952670539834) (lf 5704818709) (lf 5704818709)) (node (lf 13724936101522781798484) (lf 828737104602660872) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3408241) (lf 909804095509233676) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9731907719) (lf 13087244312) (lf 120957688315946) (lf 9731907719)) (node (lf 65424767508531) (lf 123151744991256) (lf 65424767508531) (lf 65424767508531)) (node (lf 105180088500219139439820828) (lf 8855392014166615818286) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2105595) (lf 13154115652) (lf 2105595) (lf 2105595))) (node (node (lf 720655664502898824) (lf 107214598045750) (lf 990889780730806320) (lf 720655664502898824)) (node (lf 15369543813) (lf 1117005965339246616) (lf 15369543813) (lf 15369543813)) (node (lf 16040927463) (lf 117653516156992) (lf 16040927463) (lf 16040927463)) (node (lf 3473693) (lf 945863680263340100) (lf 3473693) (lf 3473693))) (node (node (lf 10477894764999764770828) (lf 1080981571400237142) (lf 8707809066472044118084) (lf 10477894764999764770828)) (node (lf 16040714383) (lf 123151745384476) (lf 16040714383) (lf 16040714383)) (node (lf 7584210991) (lf 1008919574550937678) (lf 7584210991) (lf 7584210991)) (node (lf 3457357) (lf 9127198728) (lf 3457357) (lf 3457357))) (node (node (lf 101166412513416) (lf 783705508321542160) (lf 101166412513416) (lf 101166412513416)) (node (lf 1098999269653364932) (lf 131952670539852) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986798647) (lf 1062924286098661384) (lf 7986798647) (lf 7986798647)) (node (lf 3391869) (lf 9002893890470824935436) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p31691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xee20f9c1d103e507be0e881ee83eb07440fa43c185da0f021ddc2ed077507b60e881ec8837126c20d44198936106220bc49b082d0a661668298853b0b3414e51b981aa46e2130c1d504c108660e9821886330ba418c434f85d60d3a1a8c2eb06a10efe17683be8827126c209441589361052253c497094d115e24c845688a7126422944518932114222ac49908a94a561749294a4bb0bb492e51f1893647c28fac2cd23e947460e891d0a3c701248f152afa03a4ab60ad8f7e8fef1fa42ee46f78fee1bda11fc1ed03e6142411f52ab84760364069808a8e0f1c1c0ca52a9807a0bda39cc7f70e711d963b28256a54f4a7c2ee52a58b1616d2951c5dd25430bdc94fc7610fdd4a760839278a5371bc43f7529989da0c0294bc06100d60cb294ac06b0a1e0c62949c0d901aa00ba17bc2df05ed4a461e483e107ba413a1dec2ed07794a3e16780d323a94a360da928b82d2060a944c1b70f824a1e0c187038eae1c0a942c42d0852107c58652838b0e161426a47f58fee1fd2940d281151a0a9c544528185560aa45e2527f8a0a150a93ec0610082022a93dc35706ca40328c0d0550796460293cc2df007a04b492082f6877b173c1de4bd197a22a7293bc2ed05ce101293ac49b0c1e0c5420c5273893646ec92f860f08310ef608e83bca4e30cb41bb8318a4df2bd405889b6a4db0bac2b084d4a4d7152404784b7041e1f2c38fc7490e3d2f465f882a517a149a608983bea4cf006c011808aa4cb496c92f5263808204dc930c01f0115497e03081f2a4bb126424d83b8a4b71434284869a84af073c12b4c5d848e317292cc2ed02260ef292bc2ed0779495627a80550a3a01dc929c7d50dab1ed436a51e583a214140f74721a3ca1c82928c0c3046509061678240a027137428e5007847a3ff62c9858f09a90bce16f82f29ff30734047821086fb0cb41be83189f73058c0ad8fb89feb3fd47fe8ff906ae404a7fecff5200e0d547fe524f89ba0bda803c35b1feb402c80383611fe940ce819815b1f214936344867f0c81492e3508662a30b0d741ac9184a49300ec9225247839a0254108524589c20be23b0c7b50ec11bc63da86f0a4870b7c1b1817d23e64804920c7630de71d2437951bb8a1e46ea91fc57f0596091c0618230a47b1ffc40087dea4771a9416b5239891e1ab425052378b760f84083812d04ae48d639586eca4670ba424e849b063148c631886370d3548be0ad83e1025948b604a820e8e571fe4395522b82b640d2914d0c709be4322913c11d07810a1e1648286a44b1b443ad5223883a10945755203858a480a910c03705e9019e174806701ba0c6290fc28d2375487604e834ca4371d2c90cc80b0e41060624784a10302485e3dc86fb90021bea90ad1e50f0907c60e881f0a42702741a751bb83a246ea908c55d069e0d2c013865309a9483e0c880eea41b05ac220520b813a0d42904c6530762114a903c48f0386480c25092058ea61ef63df87bca407070c16d520187d2041c09751ff89fa016c18646d18ff61b42321c0f9017518fe32186810c7d15c632e83670ae147f635e8758a3f719741f385dea3f3151c2b751f78eba1f663f987d8a3eb184c0a8829c8ee31dc43fc8758a3e7138c01e83e905f147c63098151082d1b9607887ff10021b92377c7db0ddd47be0ca87a510021c1a36cc7710ff21b628f6c62d0c661a6a8f3c19b03320904348829ea3ab162c120479385d61e4a8e8c50503f20a3c03481f2a397151c1ad85708f271584052834e800f001c00291ca8d83043c08681ac8013031407380090d82088484b47658e561fe43f446c1806e00cc01a803123a23ed47e491e306363f547e584db0ec9002607380c3018a038401a8009203a479c8ea80310176026c36084d9063642343b2c4f523c21e4c3b251eb859e08fa8f4c49d0b2a0e028f3d1db23a9472e2dd82568edb1ed43b64009818a00dc019803500623ed47e482e70012472c7ea4009801247428f2c80b0fb9434e3fc87708d7b1af43b247938d7a1f348eb477f8eca1fe43e647678fc61dfa360c03123c642143c987190d821d9c8f0831b21a5478e17391caa39315242a3907a8e2f1fe438b46cb8eda147436587d48013136401980371f920024000831b1f9613d418586210eca1fe43e6851d09ea47223c9c0070006152410746c78d8e1e4a8f0c0090002477e27a830aa3bb14743e7c6c10f9d476e19390948e5f1b1c39751d98d821d9a8ebc6210a39475601b908aa3a71de438e51d1806e00cc7e483271fa1473e2b887710ff21f5a8e6c6a10b49472e27783fd060108ee167823aa3930c6c7e547798d961de2389c7130ff61c628e3d02304de42b2388c7f90e21471627b851ca3871eec373c7e30dcd47060a5814f005d46fe0a68149005d46f6061824301e146ee03581f285b31cfc40587fc81070b1416c407d80fa020c01751b98d0e1a0c109823e962310ac214841d1621454e8a9915706b245728a9c35d06c6454a8dbcaf51ac610946ab5159a2b2457c1b29152a2b30d7c1ac9158a367074401184c703e923ce47989311062091c46a48f3a36623cc1218846a36b091412489eaa36709141248826a363019403481aca35f091412489fca35b011c18051ab878e0f5c82e51a985be0f7c17951a7a34a469c0198fb4a34f3dcc8d2c03500723d928d1c1c305ad) (ReplayFast.packedGroup 6 0x2ea423d8d62a6eb11cc2378b82a6e7052414c53718f121eea9b7c15108314db639e880c98f303140618c78a56b1a8c95a536ba52609029b4c2ed05d611429b3c5790b4d4d9606e8240a6c71c243c6536180de03c267ac64d0c9633d29afc6810d064d429aed2f103094d6e3808744a5e705a432692f3030948be3dd8673245d4d669788662a6af084c8f55355858e1cfc36682bf0272094414e53538f9e1f129a7c1df047a08ec348934ea6a3077c120934f834a0a7a9a6c3ab23e14b0e06e92c2a69702cc3708762a6931b2438e53478f9e1d6a9a2c04725314d0e37d8184a5a7070c96953418f4a1ee299fc083030a4cb638087528e5f0314077413d8ad64cb209dc13d0276095c39786c48f0f1e943c3533d8d4a4bf299dcfe31fb60d547ef533986b2445a99bc60b0d354cd619893338b060dca2e4c5c90d3508c62c18230a6634cc41b1835d22214cc6889835922454cbe1d584530d12105a996c0c30afe49aa995c16903094ca63528082a64f06cc2c0932588e64c8e35184a0a64305a432682c0a63f1a9498ec0832637199498cc7ed0e9947560ef829f034a475236dc0b50a3a1f3c36d45a7817a06442d3531783ae080a98ac19125f94c4e90c86e2a62319441988440a61f46fc14f530d819a0dd2985c1d705114c262ba84d4a60f02e405b802ea60b115c22a83ab091516063268169058e11cc35181b7091e1edc3dc873f0df61fb416082bf0306061433286632422023c2a485bb020e02c42b787d70e2e1cac3e1820f04ae17fc2c087c6a607092496952d18afa4b42980c24301864bf297fc04501754bf604192d901dd4bee2bf824525be4be63f385a2a5ef15ac350847b02d6192c198866525c6110297ac6fb0e0d4bce33292f18e06201a977c20b04454bb603081f0a56b4ad4250520fa41e0612975c50503e14ba62be8372a5cf05ac23392e58c961102971c74910094b8609381828cdb1a4420c45a78582082c8f545a18b4e19b42d052df836a4b763578082a5b7199433985a2a5b31ba43a952d781a647aa96ac6b101054b4e3588083240b481425052d1818a0dca967c7e10b494b360c2921709411f9e3aa87e6a597071425352c989424b1e3de87e4a58b162c8f552c38b2a47aa960c58304654afe07592bb0309499607892650b494af607992bb8dce1bfa95cc6c70ebd4ade325843ea56b1994951c7ed0f714a063b0870ca4e71c7c387405d80ba017c0d65271832a1f2a935c0ef0b46499637587e6a4a30074045524f89c64a8a924c3110831491632587faa4870314078523ba116138c84c523781aa08ea917c7e10b4548b62c5823ca443082c16052118cc6137c332520d85d649c2903c1cd24d508fe0e8823ea00f0b3c803520183a249928fdc1cf246d06060db8180a3cf07449395181a52246028efc035245d46f626f91fa8ae3137c2b851a9858a481a8c2c35f2309468e1b2924897a300dc927481585964942409d28117a12046162923a901f0b7c922480b85be4882400c03d24851ffe2a7922c8ff7124490647f9833a479a3f9c2e123bd1f8e17592108f7f00f490042db858a0b6a118c2cb046108360e6820c84230734108420f839a083a1a1c2e306851ed60df91bc8943123c250430785c20c1a186c2e106190a26164828883bb072c0ee41db8396076a119c2cb04650cfe171833e85170b2414542bd858e0af211ac2cb046908be165822e84b3073c12c47ab858a468a16bc2c505ad0b5616282d485a70b1416942f585be0bd23abc03d23510bc616f82f085f30b7c17c43a585ca0e92184c2e106110c2e170830a861f0b8418743a185ca0e821d4c2e507510e8e17283a2887b124421e4441892211021b9c49506e51c263ab87088eab1d5c3aa47478eae1d1a39ec7570e791c963ab87248dd71d5c37541958f7e0652380c7bf0e011e063df87808f171efc3c547498f7e1eaa374c7bf0dd100463a480108dc31d2437046d78e921b5a399c7490e651b263da86c88dbf1ed436f47958f6a1e523f0c7e30fc11e263f187888fdb20043ff47a590021e923bec8010ef91d0640087408f8f202c3e346cd90161b323d1c80b0f451e1640587848e7f202c39f473590161cd23edc7db0fd91ece3ed87b28f3f1f6c3cf47b18fe61ec23bac7f30ee91b763f986dc8f371fec3cd47278ff61c9a3e1c7f90f851aee3fc86ba8f1f1fe43c7467d902219f2406c8150cf92026406867c8f97204c33e47c9901e19f23e3c8090cf912de3e384b68f8b1f1425b47c38f8612da387c7cb096d1c363e484b6832b1c340ca470b8e160652384c70f03291c1638481948d9b1c140ca40118d9a0042364c6c900211b1636280108d871b0c00846bf8d7e004235dc6bb00214ace02483f906010aee16382ba857f0b1c15f42c1858e0b0221fc491087d0dc624a837086eb12541ba433d85c60cf21a0c2e306810cee171833a874f0b941d351ab87be46aa94cc2e72531497e0e8925ea35b0b9c8d6526d83a649b2934c2ed24d1487e287921ea563070491c52038d62480a923c54f248d4876175921ca44f173c913520b85d6482a8f9c2df23e5484e1759212a3ff0b848ff5209893248228eac2cf23a908f6167823c870312741c0444f8932113a180c2e706010d4e1758352869b0bac1a6434b85d60d2a14dc2cd05350a7e166829e85430b3415043b985da)) (q (ReplayFast.packedGroup 6 0x37cc0f64e078d2a39a47af81a7083236fc57687231bce37ce1598d569bcf0b3434a8e691ebe069c20c8cb519fe1aac6ecd1a10e6a1d2c16b4dbf8d0e1a543208e431aae478c77747d3820e36c4365d29b23bd08d67348dbf065208d419386951ebe069c20c83c30d0e06747668ecf0d9637146fc87d31c060fc41fb941d1bda129c2f68dc50212102c6f984f504d637642de83a50f224764183836f2832379c21d8b0b1b46373e2178da08fa713d426d86210a3a1f343e9878f0fb636c46ec93fd1bda102c08485b9074936c626d8dce8d970b846df83271d9a0f0c3478687033a068c02a8e251e461b2c72d8e071cca13d426d86210a3a1f3435e87f3061a0dbc2058e4f27fa0fac71f84a71caa073c2dd8db10f8611542a292128d970f0c74d803500aa056c03b86d30dde0a2c36593fd1dca041c0964f23864e38941e18687033a0fc41fb941d094e38dc01a805502b601dc36786bd0f1e3c8c79f840b02123ce618684b107493c8e27a87f3061a0dbc20594191e723c8c58b833108462c52712c6870d2a38927a4c6c70ed52c5e58b845b16393b3ea128e689d9b36fc1948f5f23c64acc1f98ecf1d9a50926d8c4db0a3a1f4c3ed85db08de118c6d84ecd833a1a1c25381a30d1e114c34a86391ebe069c20c8f491e9a3cfc20593331d993d2602a86870d2a18e475284f509b6188428e87cd0d7a1fcc186836f0816506479183311daf2c5c76ac4251b613b3e0ce8687094e068c34784530d2a18e40d384191d9d1b2e02a80770d9e1af427a828b061a102c7a442359cd208d419491e31b7e0c9c1f992b30d0e1a5431c819d094e068c34784531ebe069c20c86cb1d9f378c6fc8e031be637b4310840b1d9b36a422d8da28d9702a47af81a9033a03fca1080e91d9a3b547678ed700aa13d420584db0c421b2c18654218d0e1a5431c819d094e3d7c0d384191d824cce1378eeea48f109c2178a549d8329644db842514c108d67348dbf064e08d471b47238d0e0b3434a8ec08517136c3109254846b0ca46e480391cd20f0c0ad942500aa01dc36786d30e2e1af43779421284e0414081813101520b0c0bd80b1285250b411a87f31d3508d624a80cd0b0650ac38587230e761d143c4823505164ccc33882bf248d50b60d4819d059a03fc4d1542b892a03340ca54298352067416780ff1341509e01c812ca84300e4a1054259ebe3a0aa10c10700ee1b4c377812ca80b268c15389a69d830ad4712c5ed0c71386e0ad80769b9f16eca024dbf9ebe069c1668695059e0c040098015002e00c40248043008e07d426184c5043250941a783870832495c6e78e071c4a386c6df815b08160f2c5814dcf8d2a069c20c8e831c6e0b846e7808f284237226e7c2e124ae373c760942108160f2c0568a48a84b383474482e3012238dc6e494211d05508e2de87c2a843015416682611cda39d40e681070d76056c3678076a83f098413b541d8d1e068c1f883f708a53d7e16682cf1de7143c03581f49ddf3bbc31486251ebd3bbe77786211de5506e29d8638a8330b34167834b069a130c00e81f4a82f15549055415803a02eaa09d32d030550460b18076a81f0ddc3c9540d89ea0c1aa05c4432415502604a854f0681501e0ae812ca80b18841f085dca80313bca0054038b8617c2a00c3f723594ffe21383a4a7fb0b349fdc11d0b9e09829fcc5550aed4fde27491aca7eb02a497753f38c4a17729f8cd33055232b2117c57f045e4fbe392880ca7db0a9c15293eb825a4a6c2ee53e9811e02d27fcc5491ff14f9e27a805506194f9634386950c814f8e27a9012a7c316f408583a4a7bf16ec2ee53dd8b8649a29edc6870d2a18e29ecc2cd059e4f5e03081eca6f315fc9bc53d5858e19343e353d38d5e06fc12492fca7a31d5440653cf83a6074411e53cd876e106a9e5c6b30a7a16d22e4c5cd0b914f263268664a78f097c08f85c304ed4d5e017929326ad4f1605881b303094f0e8f58241042a078c26a53c1819a4cca25bc6c7096d4efe34086910b694ef635a863c81a3033c068802ea7774b6416d53b982d2193415f53b78d46117425053b58c02051c14453b388e606129d8c7390e854ebe23d92f2a75b15ac54752a3a54619a26d7c42f084a36ba9d5d1bf005e096c14e53a9a38210629d3c5f9055218aa6d5c4271b554686154813f0bf20a228b5c3ed08ad45a68b591690c4a46828b5c6210c5245aa6c3c427085a361a992c1690c9a4c929d2c2c70c9a15f43e353a382a2106a542c45d1509465632592b4a2eb3fd48c2917506ca46529d0c42f236d4e7e08d811703594e761d98486a7372f7c61a932116754e66237847108b62e929cbc3ab08254e569ca846f08e629d29cacaf708e22a129c9c3ab08094e466018bd726422cba9c7c46f08e211a45cd538d827e050465a538b9ac62bc42168d4899e719343258cf2a7131a94325846326390c7e18f831d04054e1e3a0874ca5ab070c96a53258e7e0b02917c47b0ad61a840db9325245e4ad209ec1b30d4202c409e520f83661ba4380920ea70702c49c15385818a4e0e0d993252703470c077537f81b207a412052bd8756105a37ec1b3257a05fa073c169058e06cc073817f01ca03a438286f702c9039e37e86f90dee1b340738164a6cb16549b2537d836e4c929bdc64b0cc94de612385a2a6ef4d6c0c15375a6ea) (ReplayFast.packedGroup 6 0x13405d91d701c21c5439481db27da092a8ebc3d30f2a1d841d391f308720d5c9058e88895b12b42718e7c895b4ff41668e7d1d4a1714130826d02023a3c71b83d3007a137427084ab095a057c0e582671d36383474f8e7923ae39b4a0386ed0f1e0e9c21c94171d12025435d805300b637241928e82a7cb0f2ca0353a1802e009405d535385f247dc2b74ecd859e3b32999c56b24d54a6e31185dca5030f7c17b51d7859e155c76651cb88760d028d9c0b508ce472a7afc07524a6146a734c4f50a351b7e38e86df27d1381e123824915491a3e2e1925682bf39a40af868f23ae381c8d98e7d059a0b3c8f281fb1ebe3a0c6e48e37006e05643f986d30dde47e41ef812ca3f3041c0848e7527fa3a3a8ebd1b3059a0b3c8f281fb1ebe475c73e84e31d06372471b803702b20fa43f9922505ed475e73e84e3059a0b3c28281f5003e0074026801323ca07ec8eb91f9017603846e491e1806e47828fcc4e31ce23724706803701d2478617b922500e9475e1e18136a3670b3416791e503f239e27a6c6d700ed1a3e0af868f1d36137473e468f82be1a3c7344f3f8026007c09b4f2389ea475a701c4eb0be2132c2bb470d89721c326f3c2cd02220982390c24726f21c8440a4dbf8492091c62a470d898615da347c70d1cfa36fc74d8de70d1e3d7c74184f51e463a9427585f10996380a791c70d1cfa36fc74d8de70d1e3d7c741862127c5381e13a8ea48fa31554909468f9d361f543b08f231c6e1f343478ea509d63cfa347c6bd1ebe3a0c27a82df0d1e068c16682cf07ba2f4417b82f11b92000401d91e100c21f441868e0d03ea39e420484c51c0e188c92c8e8908ae0cc46c94f3f859a0b3c13985f1098a07bc0fa806104113c8e01e82f707a60fa47478ea50b8613ac2f84de79ebe3a0c27a82df059a0b3c1e18de71b9201840fa84b909863c8c3e687d50d7a1d8417b82f1000200ec7068e071d120d5474a8f3f007a38da79fc2cd059e01840fa84c5236607440208133005e098473a81cf013639b42a787c30b760fec7524f2389ea380e28d85990aed379e27a805507860b7c5e887590d7a0c343ad87cf0ec61b5c01b8e0327c536fe7af8e831d360b34167861727ca1f441598dc903da07bc6df80370026007400f84c3098a39d46f383c30bda0bdc7528ee58ebe16ec3ed85dc9bcf0b3c10c8e6d039e015427a82df1bce1d6435e830b061a0dbc204834f24ae3a24747854f2845379e16f8bd11bce3a941398ded87be38da6f3c3e9026e38da6e2c3e925391fce02a80768fa307dc9ec470d9cfa1f447af87f31d063a7c74d85bb1dca372427a81cf05be37147448de71cda15246f6870c9dcb174c34c86870d2a0b3c9ec81f70b6a39c473c863b0b36188c64a8d330112090c53247f38fa23a6c7af8e831cea3a7c9fe84f505be0b341678e8f0b720f443f981f50986131413080250222086471b8e6d007a07342a4928105ed1fce16f82cd059e013400e801f00c209846e484cb17a208643ac8e6d039a1fca6dfc2cd059e07b40f7801f1b7d1f4616687d11d3639d4772801f04c217147524ee59cea39f474f82cd059e07d42628261022213cc9fe8e8f1c6e0f4c01e82f70eb61f3c28d859b1ce13b3e3b082f68fa31f4474d4ecd81360862703c4c309e6484c1b7830a9bf300fc04e86428fa3381c7af82cd059e39f46e48e831d4a3a7c03084f51ce207d42cd84c50a361f343e887d91bf23a241ab91f89bf30b7c0e78de71cda15243e1856f0b7a37e47474e079ebe3a947418e7d1d3e37147038e889b8b00dc27a805506ae0bd43ac87630eb61af436b8dc49c0f00dc27a805505c2073c6f38e6d0a9237b43ea870d0a3a16dc2de8e8f1bf20bd43ac87630d7a1b5c1868e03884e01da6fcc2cd059e0d841b28e951c1a0fb4221809d077e0d4400f84c303e937b601b84f500aa1db436a8761061a01dc21082f69bcf0b3c6f1c561014a08626e9c59b0a3537163e7830d00ee109c28e415f9cd23d7c16682cf02be12e426b84bb097a13a427784ed03ea013400e801f1d4a0b341308e75039e16ec74d8e830c420b3c10c84f50a3a39b43e687f389ea0b8435e87c30fe6153c2a4836f069e3cc211ad3530a39057e734823502be374c34a8f5f034e106416682cf0602004c00b8049008607d46e28de3098a495c6f6840b079635126e9ce69059a0b3c6fc81ed064e057c11a8dd30652379a6eece071aa64e845764dd386521a547af81a7083237746e982b31d9937e60af8e6900c237226f3c23502be0c9c7348ddd054637e47af8de30d2a069c20c86211c06379c1f88aed081637b26f3c6951cd23d7c0d38419084e33fc0dd8de69d9b0b3c8db8d0718da0e441218a389bbb37e434382cd0d2a19046ee86291ca939967038aed1c9f10bc6a9415f846a39a4727815e9cb709241238c529cab2bd46f9cdf31975393e1938687033a1a5472791e3256618e42538e069c9f393c01a8e369c9f3d7c1938e830816102471b815b1d360a2c7528e8f0b860fc492b8e43802e0c0271fc2b30c81389650d89ef048a28da703c409236e108c2138af09be70a941548d0682bf08d47348f5f034e0b3434a82cf083233fc65a815f23ca2bb40dd82a50a82379c6ab4dbf898a09820afc2cd046a1a547348f5f034e10641678aed02be056c0b18dbf1c0e0c046a28013085a))) (q (q (ReplayFast.packedGroup 6 0x3b7408585bd074a00443e1840b009a13cc9198f128eef153c7278f0108761dda727c54f06ba137401d82f90eb2434c7478e9283b73af475f8ec31d8a137401d843b287a1d643c781db04da3ae2370c3f507fa0f0c10e8e4f0dc23c0477e8f050876151c3bbce8f0eee1b1c0ed826d1db51b8674c82df23461d743ec87630dc21d64869836500762c6426c8e8d0122151c1a080912365393e58c8f351eae3d1c78683590876137401d82f90eb21e3c0ed826d1dc538b621d87590f1e076c1368e769bfb126424e921c8f931fd43e44dcf8d7a1e3c1d283a309620cc41834b199bfa2c6472f815d1de209c46e74dfd84ea373a6c3c42f1b0d0c2e02d84fd0615373e6e78f091c9e50847978355286e3d426e7ce4f093212747a18e2d243a3cbc6e78f5d06b63d4499d944b065237f26e7c49d1c9e12647a18e2d243a3cbc9a283291bfa373ca258f509e872c647a18f2f06be0d747ae8f51287e397c194815b1bf93d0ea1a933f1eba0d9c1948f51289637f2362c6c70d89373e58c8dcf02b610ec72f943b1e85512e58c83f902b6397a8dbc775067d393e76a8b19092e126c7274ed58d0a125c24d86930c7246da727c4271c9d373e58c8685092e126c34984990c72373c76a8da29b9f125c24d8499084e373aa24c4bd1c85511e1f893e8a88b138c93c5443825a1bbc3af82f2a883125c24c83fb090550fe27692b2a87b0d6417c543b87e64e8aa1cc49b093212741a6834b004a132c1e0435389321274052856106a51d5e3af875696332c64a1bc4970932121aa18c497093a50c2a1ac499093a0d341a5801509760c02a19c7db0bb550c657e842315fd50be2be80c524e15076124941c96333d4424b8499163150b624d849926a550a61b182f8a84f079c26a4b19950a509c58a84731631509e22f8467163d08c606682308dbb1b742505425a48204a2a11c4330f361d6aa10c499093a487499f8e2d06ca3d72a0ec6af0afa06fca0cd2cf05b51b7696385a48d871b74361540784922faa9ffc7e70b394b3e9678750a7fb2ab41228adca7e74c6433153ed82260f02709c49b0932040408481071c4e384c2e783c0a747126c24c93a2a7d3170c92e53a382260eea9a9c2ed244d4cfe24c849d267b15541a5533b892e1264241531588f602c40d986a104924c5499f533189520bda003c4e30fd21fbc3958761000e0bda98ec6a50c964c72950c54709c24d4a91ad3312675482e7db903706b240d2542ca7d150a29fa8fcc6b30c81475e08385bb025a48d412c51cf85e2472e9a3851aa37b1374314851c9d9f491c7604ecd80b60772146c50505193a3e048835d23953a0e7a483a09c1b0e6422c8e0c9cdb0e3c2454e2f8c4210c2706c44f08760d746a34ded8aaa0d3a6f3caeb085e35226e4c5db0ad614626ddc4c303e1310e2b083508433086411140b381220d7c059433f8122151c19f4a8989ea0154185428d851a07ca3f8c4f50a390cfe1af833e8f2b4c84352938705ad1cce1b282f48e63184c9d147298122151c1af91cf067d1c7e22192688e1f1f6c6d846fd86ae38ba256c1b5267d0b0e0c2932d1021076e08585bd074d05be25582f682c31aac16d405783b639f40b08e7905be38346dd8e7502be12b41618e8f0b7a09bc1388e371d4a00f4271822104363a7c7368e710a92089c0b791bd00ae1d8c17b42c3895a09bc1388e371d4a16ec271803d05be38346dd815f0396088410d8e9f1cda39c42a4822702de46f474a80570ec61c3c17c84fd06ae3a0c744820d86ee0274221834c80af041c0af82c30de61c7c3998057025e04b4106825702d206c409f86fc82df152401e810705be057c16187e90fde1fc438b872b0de21d8402b820f041a095c097812d05f205bc09f81b106c21bf636680938df2061202bc1cb0126015c00844ad84de09c4125ce3707d23a920b0c161049609d46f6425f8976132c2f8424b87ba3a920b0ce0d02c2138412541619cea057c13d8e0d059a097c71b84ad02c232a415582751cea057c13d80451d4a16ec2ee87e9026e1cac080825682c339d412f8e37095a057c13d82a30d0e067416686950dfa3a943948e8f07de18f4253862502c605846578cc91b921ac41668caf059e310c70680f926022832394c5bb02be09ec0858de68dfb057c13d83f51d1e16f4085816304ae37243988795074a102c1918e82895b38dc0af827b05461a1c1668695095a042c74787291d4a18f43128ac4895b38dc0af827b1c1a2a247668ecf1d1e00dc2de82570e621e541d382cd095a2adc4d18a6f02e21bf2544c2a302be075c16680f903fe2a22767c15f04f63b3474785bd04ae3b3c3984ecd82be09ec3948ea50b76379e12b872b0fd24fca550c1bf26791ca616683f5157d097e73a8e0d04be057c13d8e7102ba12b616682cf15722a8412189a284bf39d40af827b0546075c16680f91b9207fc0ac8a8883b7076c1358ea483b74ff42568e0d1cfa076c6f38e37059a09840808e8f07a216e412f85dd007a1ca43af82f68e5300f437786c727fe04b212fc03d07a24a820edc1db0497088474f41db83b647e412541db83b6092e1348e3683b7132c7668e6d04be13449fe8e8f03aa057c0eb82cf04c639e473882270496076c01f8dc903fe0564543424b9d9a39b42a485b9011a083c8eb871c83b7057c7668e6d044e00f41e885b9005e) (ReplayFast.packedGroup 6 0x368a735c60b2799399e0da93289ccb0b7c8d14bd185be2f423ffc1cd0ffd1eae35887aa9cbf0fd49ee4e59818a06fc40892d901d5394e838901907d241b2727c4dd101539360478549041d390e27182f69c5b110c1a84e298c264dba706c4ff0a021a6a143c5f9050d37f604d809723d537de250937106e937ae356856b25464df26dec025002e03ec05d4da98aa2139426a4da383ca0a7a43ac24305a6486c40a41dd89ee0772439c87310ea13526c9c1b5037e06ec4ce4d8f8c2e3992588cb11163a2c442108da89b0b163426a4d47848e030c9c092b0973b1ac48d44a7b818a15f41ba46278bda18fa25bc1b52655123615382a516390f3ea2483ba873b16ec12b430b879e511c313839d06163cf21cec627091a12dc1e784b30816126c18591e31c762e741ce83291bee056c53d4b9d9c76126c1948df702b62bb21cece29007202c41ce805502b60c343708072961b056c5864627891a125c24d84990c4e102c5428afb1aa611946d04afb89361264238845f1aa12a1624b849b09322dec5ce845b173d189e25b83cf288e144c71381db02fa125c24c8329150a37c225bc3cf091a511c74994472802478c25b8e3b1bfa102c1948497093612643138deb02b62bb4585845b1619189e24b849b093210ec6d08d5108de369225bce3b1bfa126c24c849d1e7a3cac20583291bee056c5768b0b06622bea1e7c513079e076c7088d470a260f3c71d8627091a0f3474084dd096637f41708e771d263a8c74681cf081616f408583c70a8e12da6bbc78f0749351e1e7826d1c750f3e7408d471aee50b41e781091d250f3e1e784dd24f135de6a38e81079e137493c81011aee04240838ede9aef126c24c85c30781351e7358d471d020f3c26e803d05ee1d6c3e7815d09ba12cc809851b085e109c24b849b183a07dc0448ec9248e092468f4d47891a0c0c289832c962b000417b44b7896e0e92542c15b15091d9608385bb0eca36c21e7c3cf162a0f7c1f08f0e962b0f2c1e783c327d20f7c78043cf962a0f0c25e925d09de4cec1e74b158786126c24c8b151c860eea58ac3cb1d250f3e1e78f5907aa3cf21e7c3e7079e3d2a246c49b093a123249fc4ef23591fde08493e48eef07dc92f44b38936127425943cd9c76076c58c84990c4e3a4c708941723c651047468e811d3213741aa83cd1c5a0bc2370c6d70edd1a362058da28c4f0fd49d145199e6a10ec7a343538ace14620edc1db267e076c1a985e18152088a2a6d34705ed152e24d849d00aa014c78f92951d6912ce27b84f5091b39ac94a8e8689070d6417a430b892e12641fb848283b750dc0ed830b1cb239341ae8e6716321a1424b86930c7218842a58b8308be358a185c1db1d320c2c24684b306ba3b522a5c4991ab912ce74c81db061612341ae943b1632188424b84991e9610ec6ac849b0932108c6a8448d96323cdc2598621091912ce34286930c711236a1d8f27092e126c24c831b1e26102c6d18da908b6355a1cfd36306e50c2e74c81db16321a14349863906163bf4787862109663aac1cf84f7039618841ec84db05c610ec78085e10dc216dc24644b39e1e18841ec84db05c6126c24c849d252a3be427a839f08763c0417692270bc23b6c37085b7039e12363e187f6873f125c24d84991dae368a19cd29506590c2e34981db0d0a18e474c8b19061618843bb839e86172c6418584f709ea1a32185cb19007613741eb94290eb2434c79b84b30eb61f3c3b186d70d7a0b7c34986850c721a5c24d8499073e189c30d86291dea24fc08985e1098a1234176922709a60c0c77381cf0f860c2c75b9297065a01040fb935725d90c2e24b849923fe0c2c211842706722c52246cdbd0e222c64246868d1e42072c3e1854f0a961534406872524660c8c0268e050a3601d491f81dc927f125c24d849907fe3d2c21d8d8f084636123bbc03b09ba125c24c84b109ee13d4346877707c60ffca148d931b321d7c22e94328eef00ec9d183c3254e50a2346c49b093a3adc94a8f20873f0d8c01d84dd05be126c24c839f1e6e0f5ca14875921a612cc34682ed244e3b9c0e787c31aba1b8624b849b093a0ce46be8d77084a50c2346c49907fe3d2c21d8d928bc3126c24c93ec8967126c24c84b30b6e3a3c9f68f4a873f00ec26e849709320f8ca14875f0fb60e7c1ff8d931b3211742f0439f87c6137424d849902260f042db85dc873b0ca46fb430580924a620edc1db0dc2478c729868d1e0a0d6401d8b1909ba4fa479e809105c6126c24c849d0eee35146a38d39127e0be41ce839f06721d6435d87c3009a0c147274777a7d20f1c79e468d9ca61a341eb835d0eed1a361ae93e90d1a125c24c8f01087638346ac846b1abd394e9f48f271e563bf41e683630eef125c24c8d471a9211746a746e1a7d2126472c8e4d1ca610ec37083c517251b867268e5927d2394c21d835d0d1a383424b849908da35620edce3b16320f0c1fe83f50dc2076c04781cd0eee3cf47958f0505ca153c26e803b06b20be43ac87630f1e09b4770810b0b7a0e9400887c308160134727c4f324663c623bbcb1907860ff41fa86e103b6023c0e687771e4e3bf426e803b06c60be43ac87630f1e393c2598e5f04da3b7272fc3f51e4e0b941e1849b093a042c1d2801108163c4c94a8eaf00a60c8c6f54e4f8f1e0b9404781cd04da)) (q (ReplayFast.packedGroup 6 0x9144d054b9848e3162a52cae3136a090c558549d93f20914512544da35e28a26c2c691289a3612645c425191551ce2179472a92f006401380baa927529ca0ac013282952265308a6908e6272aa3ac691082650f4a3a53c3892a4f0a537ca73054e29ba55bcac9054e2adaa43c8ff054e2172a34c69f1a6124de49b82a5121501ae044806aa8c30d541b19008a7fb13ac2bb5325a64a1d2a92ec6af05ad38369aa874a9b4f1aac16b406b80d616a46d34dad822604da6d3c06b0aa20e1ca498596961f49746d38b0f163501ae1c9839100d6321a6d3c42f084e369a035c387291e5184a3486990d161a5c34186911b5a080c0e8925b09aa156c11180b9016e4ea48e0806a9b5b0e1ca3086990d161a5c34186911c1a0c84a4b8597083202e405b84cf2381321e9fe8dad190e5274587c423161d36b69fe94891b5a52929fed487190e527421193fc990f10bc2138c86a90f5224a528425290d52de1228c6ca96b0d6482945078a0e115aa59c56b256952c635486ab1a5952be12281bb036a29b2a56c1691591141e22a83b3091501ae03581d10a0e0ba434c86970d220e1c2cb92950ab6105c11180f501f64e7c9834dd389ea374a9f8cac3054e2b8a665cccb27e152ae0e181b7037a29ca6d1cda32755518e24994629e5f066479754a5a94a2c82a47c4b9291d52a6010801d002607948df806ca94f080c10482ad28f9529657282451565528e0da81bb1502091453654a1848a313aa4fc245154d527658d8ae1048a2aba9d4d43d2751526e57081b116dd51ee2e2947aa933074c1115487991609146914c87a90e321aa4bc6990d161a5c3418e0d292b165c2ad822286fb0df4283832ca92713fc2848202a92306dc90b548f8976165aa46c47b08ce3562784c4e11e1151862639460a8fb1a6434586970d0651f2a45c559069d52266da8d2f048a3242a43cda7048a347aa42c6990d2e520e04c8097035952067c786211f1551fe2388bf6a8fb496c0fa4b0388462c0aa3dd4330809486e176921aa8f3009409b4d17885e345aa3bc2d9279151d61d69282a8e7109c6434d17885a345aa38c4671a01288e2408a2325ee286aa37c49527a923fe43282a911fd51b641582a9103938fe29e86830d2238faa35c6830d22506aa34c4c50996165aa2ac49502e21944a2a5467892a04fc073414d853a0a6c0a681f0a5434a843825465875a105aa31c5f727a951862668596a8bf0c44209545d8112081aa2dc1d103aa0a6aa2cc2ef0659515e9ea864d0ffa198aa2ac7a51011514e27f8542a8a311e4a27d3b902d24ddaa26c31127c936162c88d84a0bf417c1e3905284bb0ab40ef825ca8970ec42e854498762113aa20c045026d097612e829aa87b0bb41748412a867075417685cf09a950c6341869128571504320542984ba0a72a10c6830d221794157863c9e6f3cdc3ac541783a60744782501982b640629f6d02327d3409c1ab902ea7cb0eb420953dd89aa0eb48f853cd802607d29e1c331073d4bf620c92fd08254ed6618842f186d4ece0b893a38f0e3a3a9b8c64b02d6198c978d2f103054dbe32682bca6db10bc60053639c522faa9abc42d143d1b0e0588e58816b1b0c05a5347804a007c06f533b82a20a82944d28909414cd60ef8200a6531aa46194c21884a3082988c05527ce1b8403a47158e2a3b32981c2c90c024db49da5301832e114a665c2ab054a332a97ec14b077d48160ef82ad04010a1e09f82868d7f1b4435f47ab8d6248143d552fb829e07d2795cf2b1cd1456617d8fb18bde13c27d6d1591fe23fac1ab8fec9edf3ec47d6835f1edd1c4e1138ecd0e261ffa96cc4fd061d203e1ab880ea387054414f5189a38603aa766c4fd1d9940568cb901506b24622953c1b51021062e3d2874c831305ac9ae937a830f061c0c58188a54719348ca52a18e720a1a90bc47326fa485c0c44067a52a019c11d529b80020bd292ecdb5164236b62128dac979f2a6c5f782a5179d3f4e8638fd306b24362923ca9b1866109c60f5227953630542158c2ca4370ebc01751a9a3522c846ce842b1b69484e5728d2f0856346a900cf0f21b2431c1aa90e0a36701ac0f84dd98d5606ec6ec51a9a3522c6c2148b06a35310bc2168d96a0170cc480551a38d061a443205199864610628cac5f9027e49c202fc06100be0a82838c2710c71405e94b81f28edb0d5c40547158e2a1db48ff501386ae3e1a7aec35f06e53d6685e835721953d5e02a91e09ea318948734f4b8eb21af41864f3d9e7a40b27a1c0351f093cf60ad8f8a9de30de43c98ef08c9f193c1a04f378e2e1ffa797c1a501fd3cae92980749e4f16541cb4f21a73e0f0278cc6830d2218e2789c3790f253c3e78790c306b642fa787c35706c24352784c03700ea48944054f0581a608ea780cf01217e0d7c7e44f0186ca0d5c7e64ef9832e068407f4ef5a31646641ac90169de3165c91b834e9dc70de49094ee1807a0fa42dd924e9dbf472c17a4edd820e0e7276dd3cf26ad3b5e7fe93c29dab06fc97e4ec989b64a6a43ac1bf10e9120e01d84829d8b0d5c9504dd389b2374a75fc45d23291c862bf87209d7b06dc9d94eb98d5e4bea75bc1bf26013ad69ec92009d5f0f747214da989fe36a2588d2851621351e0e08d469d5713749544ea3859650aa747c0cd266905c60b893109cef07049814da3829a) (q (ReplayFast.packedGroup 6 0x46be0358e070f2a530c03592bf18ba533415691af144e27244fd8a17055620449c39492a35f01ac15692bf18ba533496c944d280a0aac4f694930e7e1ff4a4e93c90ad646baa26cc571381501603582ad25b24afc62e94cd02d250144f6944d29261d14380949d0305524e0b4864d058e15e434893b92642094411491f5053a52e409c84930bee49c2a26c06b012631741569405299a4afc96c88f30242049c50f85ef0e7e1ff4a2682230aca52749e4544d80d63174a66820b294917be34882ad28b64ee4990825104160a6c13b822303ce17bc2f3855109a9501696c92bf10221d2c39f93b904a247d421394b8a5b346d45084a578ad64f223cac79500d631747038a0114ae4ffc96c94d119b6316c0b4944d0df2501468252d984862d3ca5780b118d5295e0dc82490d4e091ca6894c714ae4b62a26c7350e7e468411393208f2b01ac70392bf18ba533450082a90126530ca498d21289a088c10594a5144e27243ca8a16a94b46bc2b594a513822844a4e9477a8ee4c82a52c245102246d499289bca927381c2178c5ca90b06642534a578162314a500ca57140151f655a824315cd51c64dc89a1135626a44d889a508c64eca504d469144a29045318a09142a06ec24a85f927aa1d2c6d354698d5651a250ec0c5018631d240dccab048630fa385d4a514c11b0e01f80ba89ff340c23d8d30812701aca498a1d0b12206c27f80a90d22534c36182a328fa1c2c1c78ae11a16340c6988b6f19b206e424a80c508f605a4326935501251c2e12182ab071e2aba361d415294e01bc2c4870b071e1b0c570470ba82a529c01f80bb00de16240dc838f0e153656a388d0898b311ec23284771b291c2e05481c7290a04e43618d0b18b22dbc66c8495018a0b2c0b4870b0dce03aa361c243169a324c63486c318e9534e50e949310360e3ca5254c984120a3c101549d943611ec4e05493a9260e3c50e5493903601ac5128a611366298c6c982ab1b4e1d4c38089c7015228d450a847b096d46be8d789eea6af36fc9ab8d18a57f06ec0d889c0943b01ac62e84ff257e28729ffd4c70486325a95fd2bf1c0d4d5e1218c7ea57f06e40549415294e01bca5794c729a21a7c96c8cdb1a0a316c0b4847b01864afa6c2c47b14692976a648a1e943b01ac27f881b18ba34847038a1d041251f4213949d14470c8c7144a1da986381c47994cd01520a8c1568a01059217e42168427293a524c9ab9497044209bc13891591b0a52742bc869106460ca49cb840708b228745218a37142e515452e4a1d88b24ffc4e08a2314394ffe6c993ff048a46d42cd92f313794d5e9ab94c9949e09144f9544d98f20e0ca474c798aa215da554c64b19ad206e63c842f1036513427f806b0382162435480a9282a529c0378aa90dce1eec95dd39509412aa60e080eb085e03140618aa8903751342c48c790d5213fc0358579295610bc21184291356268440d899d135e26b406689a908e237dc18192bb28e9530ea618a2aa8fb0824100806128f952f63f6865e94af295c12494c8a89b01aca5e8c78a313341c1218c6c9b472dcc1218b5098f301ac63c944d136d31e66d1806b18ba3964351858918f206f424f84ff015250549ba94a700de3b068c484a09cb332641218d369b4701ac62e8587093e13fc34c86970d22212c4248e590412080401f806103ea368c04c8097038e06b40a88ec09cb328a405489cb037a127ca448e58a57715d48ac4cf3a57603aa62bc245137930e61888e2894af30e465644ff94ae144c054806b0d2214fc62e8e0709fe33cc0dc94af298e1a7ca6892d918b6336c68280c30c9a05a423d81850df21cfc9aa93b9092609448fa8c56a9a32dc4a51c24716854b6612392d92946314aa57c1b90492090c1558c97169e31ac626847b096e4cb46d34cf39c0e317405494cd19e652bc5134cf39c0e317415581bb299a530c213842d293a4ffc52791f1269a272451b839914ba11ec679816b087e062c6d344ff80d6295c27f941503ea0cac0ff54c79a6a091c62f540588f64f1296cc2472981016e02d92d894032804a638a0a941b2834a0282ab05522802506ca29136e0a945064c39848e30e2a67c6a31bed533635586a7144d532e4228245105d53261218c40a98f09144f454c598d6090c68254c393fe09145334a578a7e295a72cc2a314d220443a98701096e286252bc0a914ae01ac62e88f3054615e41568e07085a109c0dc8c570a72530c72c8cad1a322dc449785f91b0a341469a8d0d0d3e11ec24a8cdb02d24f540494e598372090c4778b4f18fe36146358c9718ee204472c847b0ea6056c3808186a987092435382471686314c62f856b294711ec9798c4494af01ac62e80a911e60a8c2bc82ad1c0e10b421385392986289c5058845149e295ca5186ab0bf236145338a43102212543a593d5142d530e70385130d4e4ffca57c9c10362286c515847b0ad64bcc50853ff8af252bc12289ef13fe20442b593fea983314c2b58c5ea97f317469094bd885e381aa5ccc57293b52f44fa51af848a286a690d1af2939315e62b8247048634828d7d1af049252e262bcc5704923222a4ed49d14bd52f6510824514ad52ee5708243155d529664882431a5d51365728243156546be6968243191d3176a268c5d1a66090c64a4c5da35e3172a26d44d14c9381ea528e07134e) (ReplayFast.packedGroup 6 0x3640f954ef8f2653a41a745c78b96171c34d441b8c161a6c2e5841aa9db0f8c1f4902aa9d737b43c994e981aa47aaa73c23d23d60194a72c50503e5538e0d881b31351538634f864d26420b6433145c18b8216fc34d52c1819a4b02a6fc6050c061352a6ec54105660822a6dc57d0b454eee0df93baa4cb06fc06286af0afa4992a6cc6070c711b6629d91f8816702cc36c833ea7774eec07854d7849237daa6ac347070101ee303841880f301ec0008078977b53545de89e304862fba9abd13107ae446252ed35714b904c62be8130a9ab53541248245139d53565d9824713a9534e35a84a6a9a34f3c017929300c20902a66cbf113ca092461954c7837e4b3aa5dc1bf01054fbe24a82cb0b064fbc11953c7a77603ba269c4d109a64f1c0175463a8c6444c89883e9207152c6345867f0b694be633f86890c710c2e1858b1882631abc97c82d4825704c4002812aa95f139426185532462150a795c0550b36136479554a7a94e1abc12489e72792274aa53cbf317aa1a849e446dd8d5a06dc36e54a583220dcaa4ecb2716760914596549b89da15da8bac23922e9449635686a31a69445688a8fe506b24492940c0352501120e26e8482827b091c09e4a7f8aca29faa34c6a928d14afe0dc92bea8cb182ca3254298d4e52c29f2c60d28510976306825c850f0aa4143530d8c164f928e1c58326193abe01b8eaea367184c8e14ee38a1e46ca735c5591dc531d60a58e6a873f12541cf422f859608ba09dc13f02750df663a837ca92709145da548fa21a440c1b28fd8a90f521c6b35489a46a3772a43cd61085e2bca89ac6250c5244d2667cccf1b313fd67fa83dd07be40fa948c559069546066178c1d084e2a62830d18125220f7c1e39060a1ff44b489890ff0eca40e28bac06122e951f60cf8452a8eb1ec43ae5471814611340bb5463a8c640fc1f19034a8c70f9c1f29118a89f06d46d1544d81a603fa284c50903dd509e56b842519fd49ce2a792730ffd347e68f8d2ea5931ab496485a29c1b38345f6540595364ffe5468245150d30866108a9d08462a52610c42f1841368e6d18df6a5e3109460f52e3826a012a970c42118394b665478be5054a2f1a967d2dd1b471f9c6d1519b87960f6c8cd505d87c20f641e4905ca59b436c3ff9084a58f2edc5f4824518294a165fc8425151d484e5478c0105562f928d7d04520960f44823471b8fb61c6a8c4c035230b056c145517989c2137487251758a1207c28b0d17507d20f4c8b05175a2b60f548aa4ff5a2320f8481a4e59808a0fbc6d64d1784c6345a706cc2d048a2eea68bc2a105692af61538abc9a17138493c4a7f89c248a2499ca7f1265329e35792cf25bd2b060b484ac948b0aa465348ff91fe2912537d2131a2e342a499d4ab293523fe1558a6e891b123449982ab158123d647f88f49bef1abc16d4d1f9a3e109c5704d0b9a162b826dfc2a705562aea47fd487055623fa650c16b02d232826d1c6af0b45362e96385a0998f331c1528b1a9b0f044409b4d0b88522b6a66cc70102fd333e6c58425161133263f392dc9607361c9428b031609328e156945b02a2470ca14942698eb0ba4173832c989f084c05b822294ff52ac0dd81b514fd312e08e840482e3118c0b84c3f8c9a05a45af4b6f8c9605ac233843e96bf4bc43324a4596be0a945414a1d837606d45414a1583be0ab404481fe941308e40ff4937a57a121a499c48d199123e656982a51945141e0b9850691eb24dc43e4863964a21861528cce90b3523c63c48558762122a424d1891471206e23784a08f2b15641bc834a8e174ffc12494c68b134c843a287bd26f913fe0e084fe8b033fd48ba918506ce0d8c8bc41718d4a05c497193c889ff02c423892cc81cf02c4979409381624eba035c093071e01ac2c094bb00d6160438580930b12287407394690af21a440dc879519b22dbc68582c702d2193424a919510360ab49aa86f909fe4f1468147958372287416282ab04862d346258c7502d2193424a88110ea61d2c0ca813f187e0ab49aa45818126039c03585990d5252ac3ca947d0b02090c5398ac910c62184993458194da215442c8aa308e616042504795885e039a385cd310486324a035c0e70126162403585790d221c2c51289b313f2298c4e38a151482364c1558a0902d2193424a80cd10220ab4706470b81ce024c2c4806b0af21a44a55842f133a26844dc89ab08e603342118429135e26b4a3894cf06064e5a2f7cde30445039e049859900d61c2c0738da31cb24df42f7824311f223d42c08c4e8bdf24cc49a858119b9039e035870b2956024c2c48579145226dc42489fd14d2522452286b1019a2864326842b14a23b3c29f8df7256a0c0c2b2915928e9024e0358e07235e1e540358c5d01260ab46df93ff01ce53442f78cda91e711e497045ef80d631740dc869f18b6524c3a287010bde11ec68245ef82d24f1468240e7855a06e447986910556090c5a78c4d085a31fc408874b0e7e4ee42f782510242039a6dfc2ad037201ac62e857904921a9c12394c729a2311496c8dbf08f2049ca2652d980d6317435381b9055a09241238c450af24b64a02944d82d2513c0c182510df247d4a3194b8a5b3311403588f3012604842f78745280a1c040b492d881cf47d414e94b90272124c073540588f6314a96cd3c518a5))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c111452f87da55fa25ac35106f636ea224c55d08920d421d3c52f29bd0dee05292c306990dbea7e876a86a702841bd834c85cb0f2489c412983e6479403291ea82270d7c8508129203e0c9c172835f06ce478c024835322a2453c26f800f22920fcc0898301097a3d221a9d1e3064e4acc1fc84d7097a1c7c85382e5214642ac007c40b09ea0b8431083c90b7212d4007800d061a1dac35e91d90fb61f343e283530bb50b9618d909e825304a41728327063644fa172c36706de04a417283c300721364194831b1f3e3e0489e42e585ca0fac8a242e5863644ea094c36f078600e48a383eb05ca0e9c6e4832902523e826e4c109096b16e427a84df081618841d287910f1e1f3c3f48dc8874f0e9c039832706523e8a1d3c32722950b961b7914707d60fdc1e1914d00e60ca47d241299e5643f2039c15b02120b9401c805508160e9c25a84b1061a1dbc37986d7002204a40558072a27b44f41fb9140874f056c084803900aa102c1d283a70f2d3e06310815b27d50dbe1af836706de005c012830109763e048528e2d21413e061b780171f020c04274831b2a360f2c851436fa2860dbc7c083270636546e853803902b6427c851805508164f9c084876f074f1bcc36b8129016201ca1b7d14706de0d7c1d3514786ce42928a2c31b2279450e1b7835f06ce0f2c8518f49a14a0e9eabc90a086df0d7c1b384bd060200541b783e107960e9c8a185c3228d0e9e26583512146170c221915086df12f41808015099616dc7c0835f06ce3d24193831b229e451489f8e2d069e0d4402a914b06de10e4084840b2a360e9a7a4cf81097a0c0400a84cb0b6e0d7c1b390a521420d4418d8439213e3d2471690a29e9304241d38f492a853e061948f80aaff170cabcc443077d55d60ef8240a6830a941228da28313119c0c45337836e117c91c9341087d4cce4f3824917e53af627285af0aed0e7639581cb0b76041c3e186bb03b20e7250ec3f928f10b6624d9336831b2c9416c8b1d15ca2874541847326fa1ee437d926f031928765418b2505b22c7450e80d32af247aa569c5c904c10b6616c89b71d7a0e3c59042d9872a2c8450e80d323d6082c57a8ad3164a2a0caba932105b2559a562c6a1266528765728b25153a2a0c50e858b16422bd423d856b158a2b4aabec4bd0aed2b162ca8aff0b162c8435784950af24f243fe8803100e1cfc9ea87e10eaa4ee42ce925d04fe144c1519335158955ee12492ce9d7b092457245fd8e7e11cc326816926424f549e492111d7a17f42ff9206aaf3082c2c48ad2aaef101c7168404a7d716e408493eaaaeb2c9423d8a8282e705cc1d98450aae70fdcab8c4ef060155be1ac82f2831b12dc56940f399962c82076c0ed031a03caab6c2c9027e1c22ab5c3db07b240fa256c6a502d6119c2565569818a4f4aab3c6a114ad559602984dd23c1362e6c592b0aac74ec414455618c1219028d7d161235d21b6491891f005d14de4368869005d095e08582568a5714ac29b84d4a9272f94a498bfeaabf1304a4c555d8c42435aa96c4e50a8615da6abd55b2a5a355c2108af4aa5b107ca96555b95d635142138d4c8a87130c25d85428983133c2608576aab3133425f8576aaaf47c48dd55559c523b8c8d95553859e1adc2c5869aaaa314f435982b10c81553e304829caa9b096c14c554ba50616d2aa4c1ff0656080282fd05f07be0f2c8bf5547837606fc4d9529f96f2353c2398d489d930bc494f8ec8839b073404786ba9e5703a47955545892e127407c8396aa87102c9f35541807a407aa9fc4ed27f154f602380baaa7705cc08f55398c0e104aa9bc5e90bc61352a9ac26b23e954960ba95248cbb00fc32e553382b637faa98c6532a1a11529aed35d0cc554be05884acaa5b10b4576552b9e8a0f4c78552498c0e4922663ccc71a594d6623c935911e554a627385f0aa1b0bac275950c8b7f17042e185bf034e105aa93c3e11cb954960b9802e86930eac9869397082a1a24307819f238213541a48456a6374c6c16b5523a65a0b5aa90c3dd1e0d547e0d08456aa3b396479246538ca6195426a54b7a96e359aa8dcf4906110f4627183d08147028c1a85479802a51e2a8cc56b1e15545e280860b09a954562ec8d7eaa27011c04e80ba800712542488002aa230f64781550fa81a3792a80c19f082d0cf6a0695010679113e2a98555089d540ea819506aa1b155426a479b807653ec3b882f48a9f17743cd87ea812b125424880950a9e0d0aa85c4950922124c2478da1062235e23d7c33b0f5e11f2a6cc6b329b138be7a28e591cc10cf6249848f1c5d000e3b486bd0eea1d6419e800305e953ee24a849129f554263af879f29fd49a61f7926888fb1244247847c87a30f44a8452b9a5720bdaa84c2f72572541e24884930b720e8232ec09d005d11f632e847caa0b124c247815b079610cca7b95038f1e1e62a80c79f0ed50cee24a84910a8e0ceaa7fc15b0865503624a8493281953f63cf8432a9f7024419e54f9807a0f4c17992b929ef1244249810907451ebe86987aea543015418442578b7a095a1a0c547068139de2398e76a4e7073493947ab83861eaa082c1050206041c9505309859a182434d4c438ae64c22052c0a5188546c68d881f4a9eb183c20c54f385da0ebc949535b82d24c849ad93c4a6ef05a49bb9320a9e3) (ReplayFast.packedGroup 6 0x10f4339810b27c20e7c3cb80c901960042354c1cf05ba0b9c175887910fa21dc43795b90d5206dc0b583311f3e565c3db87a30d9a10f406480cb02161b149f0483d871e20f2451c42910f920f6428883d085e228a41ed5b31151062644d818912fa0e3c4bf8391107a251445f838312b922fe47281b3016222fa472c249048e239245fc57d018a2b144c14189831225b426884bf099a131c482418989a212fc26684c7117e260448689830d3e116417382eb05da120444d894512f6192c0b58d77107a06cc058818926ba15942e98625080a09bc7d64d77928a260c1c7897f25ee0e2c4ae48bf85ce0bb42f6840504de18fc2a088be9a8f06d43558459085e0aac4be92a709021d4c3a6894512f61c043a487ed02d60614922835f26f5252e01680230052006c4a584250a6d33ce93988a292f30ba417582ed12f12d7e210889892f34644205918c92ef109c43c490d92fa10bc43948e58bae2392484c90912e2242ead78870921310742108878920b10ac4394901a2e6102c8b6485b90de56d442d48cba82652ea3d2c0b11a8d103624881950e0e1f2c3d2840c910b369c2eb485d86624912415c2e905da56cc398885d121610bc482838f0722242441588851202243498a813d0bae232a47ac0c5073d060e0da816b03051fde32586a50cc50b963fb897704d242ac4bb82e5203e09bc47a812112f2133426384bf09a221cc44d8b5f04d20b9c84e84e319e616e42ee924f0fd200146bb4b5f8362116417382eb085e25f4240894512f6260c0b5864b0d3e2d7c9b885650c4a3eb247ac97704de09a4ad982e905da1cc447a909aa03f09a480f50418c124ef280fc2e919e6102c84f4979805a006c09b49778fee0b9493b897704ee0a8c44c8979122a0e340da8811270e4ee24bbd27705ca21c417284d1005a0ba4176901f12ee109c4b6873104c1407ead7897104c6134401693bd0c1209823fbc2e504ea09c413582e7213a33ccaa0901f05d6426c7e290a10fee4904ab74cf385da428a172c2ed05ca0f1c1ef8cf304ea09ac8214cf385ca0f741e382e705da4184134914c85cb0b9c1768cf320c209a417382ed05ca44da679c2e705da09d41359041079644da49dc60905350ea62498491075124c60c381b319e524b630495508edb13843b648dd8bae2372493c4e323c1248e2bf857d11ba56d449e4911a3fa0bda46ac4e10ade47dc405488b8d1219fc31e443f891616021c6c93b071a222a206c40d087d20c60e092c8871b570441888d52b860e3449848d5925a06dc351892308f6175c46a892709421edc3dc87850df61fb49e0891126560d7c9e44831ab8224b40db86a3124611ec41884a10f721bec4948910ab87248c2eb88d5027a0e1c41855c1924657041c78930ab83175c46a813d072220c22ebc5d7111624ecae0893112221934491856b2b360e4449655c18726175aadfc6e70f761282adec29103e556ee054932aab73125443755b785ce0bb42f683fea4e7109442848658c9a566a3c3d2e90f0e1fea2ebc5d7125a0e3c432492981624caa2ebc5d70d4624ea2ebc8310bae11640e0892909421ee437d891108b24cac44549299062248c058888a8baf248c43295b5124e0bac2eb892908b60cc486a45d7a6d2244444581a1258a24ec105858889f705a432682c70d4215f4062849508f24cac979935d0df215a439f87850f8e175c99092e914f613ec939486590622194491893112761a842b589231062222c23d80b125e62442432c1b910c956d62ca82e905d603741c055b38c0e50f2ad8c2e905d615e42be838112b5238617482eb0186031447055af885e1094ad789770c0e25b2ad7c425287a25b28f4c0dd23d123864ad91e911c156b625c84c50a46552aa6cc53b29b13f4e2b592c89e033c047e955ab88f22dfaad4d321270e4a9aad3d0e90b36439aac6d58d17fd56964f095a384922fb249bc9370915568627595889d8b17ac31f4e899d8a3a22ac7d58f13ad567e5dd824317d9567698284869e630d941ac8f30ab3711cc0db92b4ab331ad432055979f9a00ec85f5595888a195a457c8c3115e09144595593897215daac8c5510aa61a6aac7cbe504862ed2ac6cbe50492275aac5c99f084e2772ac4cffd09aa155c8f555838852560aac3c5510aae4b5aac2ca99185e10b46095583952610bc60b5581885e2dcaabfc5eb09e1555e11c8222a98b4d94a4594c4aa3727241218b4ea9fb52e462e84271c0d53163c9823c9b13109c6c45411933e2a341248a9aa7bb170c1df5179a2f2431c26c90c4a73b3174703842d14b94db69b28792a69709245f4518196722cf42178a6a984330848c0533b97fa4db45475337a0aa0f64828506787be0f7483352b3a98a28da8e5c2f109ee472a91ec50b0c0e0c628a8ce6500764d2a8a7c443090d43ce31090f2a297122c2439149888610128a3d39d0915451628384869b8b138c6e24f2b89963caa8a1c5e72aed4506174831527b944fe12d91f4876f0ba418a814b082e0edc26a513d93c210bc4cf513b97fa10bc5475139a16e188485d50fd8b1601aa7fcc6b51f4b181c3204fa381a609027d0c16b266d3e7e0db845f09413e063d18191087d167e32f923d0b3d3d26309933a8dbf1b7c7fc4f2b842a401a089c11306ca4272741c05328213726aab92949b773a0c9f34073879601ca38fc3850bb7)) (q (ReplayFast.packedGroup 6 0x5a4326884b26ba02a4aaf47f788ce1fda42dc0a92931214623892d2909f0a1c9d893b8909711ec46c4847836e11cc3e093228cd319a41e383cb208919a682383df22a9199e334866b0ccd210e2ca948a907f27944ee842313c120f628281fb24bd001e2dd80070bb920ee04e92fe907316a42d885c0906b0f2c848482b89ba425240ec03d1039209eab59038904322dc461856b118d2076a1282f685ab1a949f982d48ff706d40d9882e8feb06dc23880b11d811e9e24584508f2f3f7c8888365224d1d2660a934b13b51cc635794188d7f13942bb45e38022178c2f48ed68c93150415980890411175e35992a48a6f1acca0d44d18d6614f431d44858afe1212266c7b526262052263c5130c4d12fe35a942a890b075c119440d8c120a7a1e2c6490c8e1f121cdd1531fdd0e368c18ffb06ba45da176cef524f645ec1af8ffe85d71afc03b42e9855606eca6b42e78f1e4f82172d0fd0b690b76105825126dd06263c587490662529497240c983ae4b02011c2ab254d006ea5e87b880230b9c17680110192006c011890a8037032400d95b30819032600882ed05ce006c1748415033250f434084a710f256cc4c8842d00460322065d1ab20a20f2c8be402d8afa55ea00dc01105ce0bb400d802387fe09d4200401b8196008c44d84cd098e12fc2688873002200b4173801b05da25b409b812723564144014c3c5209d008e008802d00360624adb8909026e1ad41c8838f07060e342538d93058a065c0cd9369004610840a0889912ea25bc41d895b2b6223844a1816b2785008e01680230052006c43b887110de0b9429b418985ba0e340c48427133622a41c78391132e212c98a895483130e3401680230052006c43f8851071e0e4443d881d262a14da065c0110312032cadb839a819700440c484d1097e13342638873085e56dc4c0401185d61cc41c685d70196109443d8459038648e43dc86fb090a00440548cf3096e217a398c48505d6263c39887970ad626523cbc48510f2175c065801119e606c405484591232265435092f28e6312142eb894b01950bae24285d701960bac16e839b8846109443e42eb802200a4173801b05d214ec321832c85cb0bac176839b06620b941ef90568d531fd49d345d7802200a400d80bb072250f434482eb05da0ba420a819f08ae121a065c38d1306226c06584cd098e12fc26888730376004405482e705da12144be81890bda10140909216890b0044014801b072202ea065c4cd098e12fc2688873130210b44b680cb1305103621588a28313127c26884bf099a131c484890512d9032e26884bf099a131c439889b1a8e2602008c0110196242420680110196062416ec97713210626173848500220b740c482e92ab214ec196863f07260acc9334485881a00440658879084e17b44c8443d8d4a4eea206c01105ba062425f84cd0aee004421282dd08b210341c9843d05d20b9c196806f103a0e3405881b70d623b0406280c310b510f69398010881b004416e85af03110e7e35782450b490b76065894b0021062617382e905da062416e82e506be0e7c7fb418985d20bb40c4897906b2403c20590028197032c008439f88163fca172c2e705d20bac176890085bb0d941ab82e483130b9c17482ed22fe102c8b740cb871e11641c88383019605040c484812ab20b744ac8893129e20d4a718947127a1a84325816b1246031420682c50596237216ec2dd112e25941cf896a85bb0b7441f8847109e0cc42b5897885bb0b74198897905ca02c4453856b11590b9617482eb05da4004205900485bb22744c58485130d06260a08421092611644a18b5f1076256c0d980c5122a0b1c0b492f51251032e1c88383103a21bc06588710046006c01680290a6e21ec17382ed10fe55642b5813720bd032e011801b005a00a429b887b05d61204428887f2ab221dc058856b201500460c4801111260ba4a1e82eb05da10540cf868908ae121c01680230052006c29b882b03620ba4a1e869105d60bb420a81a50702067c3448457059256cc4aa8947127a2564248816b0d3e192c1c78391129e20d449180c523290326ad7897080230ba40c4943d05d60bb420a819f0d12115c24380c903120044a1e82e905da105434882eb034a0e040cf868908ae20ac16485f30722227444b88a7115a208424883310d4215f432580c50f961e2c974401183120b9406480cb05ba50f417482ed082a067c175868908ae04e441595b30e62116421e80111316261c1c8883f090b04f498a85d711cd10f6174943d0d220bac1768415034a0e044b2896b07220e7e41c813d262a175c46f401183620b241c8801085bb0ba41768415033e0baca1e868908ae0f0c24440cb85d250f434882eb05da10540d28381033e1a2422b882b059217ccad9845910fa21dc437887b0d4e15f4a2a885e81930e3c064401185ce0bac198959702d6124416e80110f521eb43c487550e124f040628827109651b444240c985ca062441e82e9287a1a4417582ed082a06941c0819f0d12115c41582c9027256cc22c82dd05ce12141e186a9036203244c8898912ce0cc4acb80110f521e8c3c487b72782128447d86b10bad032609c82e705d610bc4c289610662565c0b5849103620b2416e80110f4e1ea43d687390f121c248d093c1018a075c475928f108500460b581cf0ff6) (ReplayFast.packedGroup 6 0x137c193800f1631076e22084591c660c9c0ed812108050dce22083fd06e6398c7a38e331e3e102c0be8a8486e7125c24d83671c3e382c71383290816370c1b98b0c8883110478683671c3111061b083631c650dce57d8a8486d31814301869111e64f2a198c16b06620da43bd87850f460dcc33984408b231a4434185910b1a20b63d2863c905305ac24880c523de2172411c2712a691f7e23787aa8f4b17ac2f284d48cb7196c555842f1901196e214842b15651696ac29583182e10ac54e43d39dc638a21d2c40b02b6042421987990d7a1e3c79c430582120f4c1d241c987e60c12010c021109a008449c88ab0b4a07244cc45a58f4a255a010c02110ae07261c281c884671d443f086a10afe39dc9bc82330b4900860e4838507061f7c01088230cb62632411c1d90d46070423784a10f761f843da8822804300ac0108027003225344a4888f1cee21b240fc6a51d6d1f7e0ec8833105221142bf86a10ad6168c3ef87ed105a559c23d881e905320cc0e48389108211bc969882e9047246c452481986ce445a3fdc46f25a51ed6350856b26f11e9635781d901623ada36dc64b08ce0b52364c1c101dd196e0ec857f132615aca63892a857f119c4a542b9836611ec494428588e21e92141c3ab082908ce2b482470afe070449e80c30d5a123c16587530e961ef43749219094203c4077923f0466196c019808f09ee1f1c30d86da83930764141881f03b207242cc857f057220dc416884d0d42215c0b481d9019a12540ea81d10ff620bc04187530e963a8c90c93d5027208cc2f98285054220a215cc1d905070724123802b0042009c00c86c910da07240ec8247018615fca6382b927a5072648381c90506245c443890f03b2090c969847112250a0e41681c9920e0a0c0e4881f108220bc9698473109907263da81c103b2030c14181c925aa20643a986e901e201bc45b88808393072415f888890330764358885b1d6d1ed64838993120e231c141895f114224ac0b481d90b06125442387b50d4a1d2c42593d48507241c0ec82830486222449581d90506090c0e482bf90324c9c49c4283920e076441b8841092a0334411884d105e207c0b481b703b20b2c0ea81d126fa0a0c3db8829055a0afc36647b583b224ac35294bb0ea61ba43da81d1120601bc460853f055a081248dc47325a624ba483c38f118f258c42b8999114a246c3268169125e211445281b303b2160c24a82cb03aa074435288470ea61d2c75187c7027217cc42582a1120d22de26781d11d7a080a440c1d90186231c44088b3154202c445b495da74621724adcb031622333a4acc5350a5213524aac0b1241d253e06d802e8f5b05ac95b894b0f5a0574943494b82d64adc0c592a680030004006812c928f194c0bb49458d221a0c31d49438902129c0cc92bc927b11bc7e945218a0a0744273863323da17042af84d48a3f1484254851e927700d470d401180225622492c0112b41248e00895ac923300449b543a780220e9a48ac0111e5514ae008852a921b0044a9b490b802254c232ec0110cb9194e0088652869300441a449098022545a482c0112a952406008952491fb0044a6848fb8022537a47bc011261d23ce0088c4291df004465148eb802252a2474c0111b51239e0088eda81a3004406848e580223b5a471c011275523860088ffc91bf004498348dd80224a0a46cc011200d234600891be919b00448e0407d802201f2017c011005d135600884d48cbf4a9c98c86668313118c2be856b0d42192c0c488050cbd23263c9837b252253a2461c5cb088a0f0245fc58310e922b601d82f2915314ec30391f890f312f443c48a78d4a52ea42ec46310b9228e35293c8873f15fc1cf4643807e190a3cdc3590f3516fe24d85be913b0924932489b8b1655d244cc11904c1225e0e19546912b06fca6b4893892e554a442c1492a99220e358912490ff004411281d9252521f6164919490f706dc9444879898a51ea09dc1cf027521de0d888f290e7124c981487188de37aa437c3e12335217e1528dd880cf4b0c033485783b2215c1218247125d215ea6581d890971d2c90c87530596030c0df8815050a0652423c6a52976399c40f48258a7e080a40bc1c1270212822ffc38f090d0afe09c8298857302a42ff42838c9a070c164848f02d24df423987b70f561cfc366827d057d0a0615c8281050649c23c3c0c527751b263648895115622242b5802d837e00b2364c0b103661b242be80c52ad22b1449c46c992d24c5449244fb836613ea0ecc1d9072b505c0e881d3245a525caaf425586621e1a0ecc8d903b21b2412a839511d1095647e825511062344466864d102e02a425b8703108d205e44194990aca566a364c25511a2220c0da8825292e02c447e86a5119a4bcc2ffc56529310956441847b11f9094e326931e83b323f4441886f10be23bc466887310ae07540e881d911923d2415788e3084e23da0ecc8d1036a20443a5873f26424ee432681690e9a1fb43a987010e9e1ce435788170392094c12a813f10e2049442581850cca48440478e4d240e1c742ff86c903b20a22438c8d1036a20443a9870110e121ce46881b510221d4c38081d504ee0484438c84b251921be46881d503a20a8c42b82ab054a21bc47b485f90be220a437c93b1191217e46881b511de23f42e986af119a))) (q (q (ReplayFast.packedGroup 6 0x16143d248c391861012280c5010c29369629f82089b434efc8fc4d7b807a4072089cfd7022644026bbce55109636fc56b484b909637ca4bfc15d02c63dd24bbc97f12ed357e1908e289a8f18441504d458ac61352698c3af08293246546842517d5215642a8486955f2abca398c909a5f2f743268c309a4b196c63e4a7f89c629fc8744cf3813a0e0266bc65b18fa2abc2168c90999f14143bd4ccb8b82171c2024cbf8d6a4b2a655c26304de047a651c6910d0618f2642c695034e1062484c5631211310e099802e982323ec31c4bd398224dec5e98c5e982334ac9e48cd697a73a3c9bd8d108c0b18140fa4bb991f614da486c585121a51aa4b2c01d12c92d7e94b81f49633171c92b4b17833a06a407f4b0d8d261dea585c20304122c0e156892895f703ec07a81ac95a7184428149979e320196167823d23d601944cb4ac580ca07ca377c01d0ddd2a860ed8d48953b0a7c13182a0952b1e9478c4a89a3760cb2542d145005d27464e8899e94172cbc2c48bd693a30a944e8499b854a2f4a4ccd3b5153d265e34981f2932b071c15a828f0359264e8dd8823252926461f283e921c50cc62328330931f287c4d682a51409262e4c58d308ddf004c37742d985b2183c26a498d86b2435a4c5cae7084a34924c4d3c926f6335a49cc9391a6d144618a8510930f17641764985947226a450d885f1405255e65589571a5d260e1968385252926060de89a692ff3ee40ae8f6292fb3fc47f6835b1fdd25de7dc8f689097212c4bb497ba96a41624bccfbb1f7e0d5c7de4977855232924bacd19160e0a9466143e792ea0f941f3915a92eb455c1f4916687c70f8c824497187be0f841ed91868c23184430684d486e73b3c1b9496f8ca625b648084548b2708940ec85930b1e243478c496b8aba140a4b4c2750c7d18d6310815b031918be31786350a05259e2ab84d492cb00940a94963a1921884862496186220e5a4abc2a915c1252e34386990b6924f650582a5144d24e665882a915cd24be28695bc9257075c0af85c9052a20bc26a49299de60cb240ec1d702be06b4468877a8ddf007c47e46d38da61bbc095443b87be056c940881d0ec6003421d491ba5860e5a48bc1530359241e27a890690af3abc31088570eb5244e1c08396921f07dc976490789ba3b7a482c2ad1de5240e02984f71ebd231e3d28944916f47e431f84eb11f522ae088802e914b240422948a1822a054a079cccb27e203ca444cd0f054a32fa443c8cd082922063cf84308933243424c486d84862ee242dc65308a9215e3e7851e909b13949fc484b854a0aac65d472b8d6614f4952465585624d3a12cc3450caa547c1c041cd8bb211e4333417980d201940d6405989c600ec2dd82e1020e0fa48f98dc50f7e1d643af81b1249e05e439587db1dba09642ef813f0c9a1a7c33294770fda073402c8706908f136c8e2484589c64aa23dfc3e90f7e490472148418bce249241cc2b30c7d0d361a7834d0aba114a290c521106f058c0ad90208a433e0c0ae8f72835706ac2904833835620e2417c1ab2b211fae0d58ad2883706ac20d47e98356520a2e3c1ab0b8d17060d585c08ef706ac8d846c1835652ba34dc1ab261117260d585c88d2f06ac9cf405d83560172349c1ab24b51a360d58eb48d0b06ac918454b835647b228cc1ab0d81140e0d5869a835b06ac0d644cf82d219349ae44b3836a548c946449d8356171c790449b8936127460984251821127621592e089372a4c54a841d1531126647d863c8883136c22085dc83974e640e544978076493a22ec15b1b8906ae0d594371d3111068ee87ea88771b5c49d428d83f20a321e6d22512750dce4d989af084626da19bc15d007a510a199c15d24f10c2e2818318843f117459b41dd80a20baa0edd22315da10ac6a241ab8356125c24c81cb1aca35642338b7e839707245c2845d16f9072622f84731abd06ae0ed8e8d06aa3a0419381db1d1a0d5474081ab06363a1a0d5c37303b63a341ae86970356126c24c81c90652370c6eb81cb0616511c0eb8df1048210ec205821f190a089c6e841cb85c62c6425986850d26126424e8e050c72136c31081cb1be250eca168e3b1bb6073c2dd8db10fd21f0c19983371af5072e24d84990a3107261b981db1d1a0d7458c844103920c2c1e69447006a072c02a82e3092e12741cb80e100ea1b3c35e87111512077419a86bb1c26042410f8ed1044e3b0a0e4c37303b63a3458c86850d26133c71d81c90c72126c24c8ea91d26188428cc43b0d19133e0ed8e8d006a048458c805505c61164342849709361a4c24c815b0c72256c58b84030c4250b449d8ee70d9e073c08386bd0d760cd4544437383b63a341aa835b163211041b98f0d2a8a0c6c7008f1f0a96133c7b0877b09b618847a387f128761f5471d86d51275133e700849b0932478ca238e3b1e8e14640ad840b1615076e24c849d267e076c1a54441899e110424e849906963a32267c4cf06aa0d6c34b86851e1a0c9c2da44cf86ba088470844418986132c26788f308810e9602a83a48ef7125c24d84990876102c6d2846f1b41110634281db08821dec79a83551e191dee1b0835b1df9110625d84cf09960c9c482437386e638cc1ae8f3486e70d9c1ad8e2283b7130c24c849d287248741a68441003a50d4919837303b60d9c70f8e351c4e) (ReplayFast.packedGroup 6 0x42247f78e2909353fbe2918bcd08562a3a7b1c32b01fa422490986270c7e03f4844926304d60cde8458fef203a421c08383369dcb484c84440fd84e209bc19480fc9ccb0f0c24d40fd865603f25e4d411078610ac47ed5a5244d03f677e88fd1792018c11194930426085416788af064613c447d958d010a4ea407e4d5ba1160be484c8ee5210d2f2603188fd0c2e09c4194923b04c609bc7fa908b1f86425c84c90871dca39924cacd5b1701017e02f8bbc81fb5634a49807f01fa03dc1c88213005e1a5c20290611541251e15a82cf2aae07ac11b8503128e265247ec2b5064638a46eb405f9ee23b4404588fd0d22017a5e3ca9117920a945f34991976a2f945ff8a8f12322f1a031cff300c6264477e832b1d8a3d8c77e958d1fe522be1ca88ae9fe7018c7f983911ff53fce4c880631ee23fcc2f285ed1ffa1ad41958fa524ae09d441a8bf69ffb018c7fdcff30bda2f945fe846925a53fde8f483969fe72644031832b0c7d3fc67f89356932309c47f98063055e3bf44c8832b01ee3c64a4982412b0e564c92f49919fe63bf4ac6497192e253b44c890309fe709c419183290aca3c36131826f1e193fc61ee83d92225125e7e19099092e422a41ac83520393fbe1ef901c904f55ac41383e122613f7e6318d4b19fa32cc48c8aea9fa71dfc9f14fcd885e2dfa7dfd135221618848874fbb9c52497a7d7cb3d185e30dc2c48be080733ebc7ed803920693ebe01d8fc29ec7524c6ecd5870aed370e1558c32953b0a4c13b423fa6fe239a030d3d900c24f5c069823e80c7018c1c8933a8a1707ac26a438b9842169498688e11bb1018e0318efd2426563484440639b860ad477e827104de3dd47d78329059a018c7148d571ec6101408d81491c25018e1c5806314460c647b192950a16052454e4faf86523eba7dcc9a91472109c5184faf9ee23bf47ba826f04e2370c15a83231c523d8a7bac4cb2af93dc600b92609ec7355c7afc407080a12041e04d5d9ad6341c15f8d5c9ab735a468282bf1ab53d1e771850f00cd38161e18e049dfb0e1477e879306520cac7a3846d1ebe3d8c7d6838f06463da675e88129ec73d1c195846d071e3d861918ebd0569044e90591150eca044a236c393004211b27afcefd04160e3c2d64dc38646370c15a4f47843a3bf26e7cdcf0dd93ce686b83591fa13cd688c912906b23fa277ec2231dfa1acc1c9832b004215cc2ba88b704e23042795c7ff23a65022790c3591f853c7e78f8f2121860d747e44f2186aa0d647e74f1f9f9a42fc1b190d49e1b3f0c739908b1cde421c846901d00b2426277ecefd06560e3c19182230b5230841c980210ae615d46ec85a49dfb0e3c19193d900c23af411f81a523ce308277ad0b11f8e0d648564edba20e3f641ac91029187230c4ad4233849208ca2f1c3950bc500461ca8010924b0e54492491983763b6a346c6810d1924362c3890c8f7f00f43df41c988e2072248ad3cf123123be25d891491cb11ec9ad46138c2623ba43cc4cb10f123661ca88e48b1b0e5446c42598b1a0962773c44307d612ec1a88025097a0efa76fc08701020224010802e8d27075c34948cb8366232a2cfc6a10b3d3b760d893589d93138c76443d587aa4faa76dc57f2681003e26d800e820b0b2408244cd8486133236ec4710db91b062a886c091c7516c4714e8f9a0e34242ec8cfc972b11ac7478b949daf11c42378b3e9da30054928497192e24cda6a2c39300423512708cbe913b6090c5db4899913209da2d6c5ad17f917162e28e109d9f0abcaa74ec39a1211cc5b24c1788ae11541f5848a8433130c10c4a93982e2fa41558a929d8356045394ebd9c52308275bcbed185e0aac54c4d2f9a5e3a1a47bd45b11ed3ad622b83eb10b52b1e1558957854e2b1a246c48d12ad3aa61b491f897973a3c5d584751729282e6f5915722ca0d5c8ae4317984216949d48417062e486a416d14309a9046608c81ac8b5b282c601452397962a4a1d3c5230b5a15cc1d3882c9bd7072c6f54ea38d6618ea74cc573116d3a4e1af915c9337266c54f4e8f88ee11ec6cd4e8d836a3a1a567cb1f15c22b3c3268e878d4a4c6a740c48707de398e32985d09cab14042814e3b919a105a6a2c8dd1a8938d65738ac90d464f22719c9172b3a101a713c1bd15ad388e7118f6d06ae3dc2711c36506b23eba1dbc02b076d11ae24f938f08d5230e4618406952b122c222840488db1acc54a446ba53e11ac2368b849c3f11bc2388b74952b2a542da401b8d46006c2504e1b88b251240e546d98c121b6270cc2512771384e07e80f703590b6616c850292471acc4914e118b86047a284c58b0a111a360e886890c221a32484c68912112a562c285871529231e2c28587118d1a4e0af869287a70f4c7a44e0b833e029c4684de788de379a702c3bd20c1028e48080a29c0303349f74bcd95322fb41528bcc97972fa41528bca992332445f64df398462a7c2128c30922f101c2028447090d017602e891688d337c45978469166537c6236947e9bd730942328b3897b719345ed4de788f62ce26edc41b29ea1352698c14b1a61376698684d50a23183c2884c07952230342138c069baf3004547842717f137465358a9f151a12b454b4dc59bce35326e1ce291bb936c625c84c50be120060ad91d680b3200402c4da98d66248c9df85b50c76)) (q (ReplayFast.packedGroup 6 0x4d1c24e4efd8abe195a772ca8f180210b45fb4ee186420e026edc321122525fe6ed89828a9b43b47c8910b220613dc2d284dd006e146c1e1854c881f1014203840f126d230e4bf903282531414094437d91864a5c1be85029da301fc6ee4177803a05dc0bc455b8ab61352732c14d23c938d601b803d1eed38b64ac855b0abe152a6edc32d23ea46ea440c75f0c4222026d5cd9b085a36da6c4cdab1b6d356e28c94409a2706ec6fb492780aa249a663c763001a3d32621c13518851b762bf86dc92f305e497541edaaaa07b477181ef029e53d2065c2ed07c225e2014d1ab01960f6c0144a49949226b42138a50990b36246ce4c4b842a184260dc82f0d7d30466088cfe95bb2b7460d841f084e2b6a60dcae50842346a56ecd2315ba10b46894c1195ae109c6834c079a8634ec2138ae8954315fc2be8b4683b72a840ed8d5308422bc25e9cadd08462b92569c40715a610125e4c5ed080d022e166811926e5009e01380f90115046608a811892f7194c281408b804e00fca0a808a887f1ad4ab0439ba2a60e6c21f83551fd925e64bc897b06be0d948264b599c5a132cabc4ad3888e0f0247ecf350c4244521a8c8fd06a120665798d550f2f109c6b346858d0a3f6c40c91128d0b1a141b083631fcd1a1689783651fc501fe03f87968a8715642ae86850a85266e96c908892d7452420348fd8ab225aa457c2a30c7d04460888c4a9107101c416c85508091a369428bfc8cdb0b34304882e8a4748ec6ad40278652009a234c66d1bb510fe8a98fea86f72f541228bb0812719cc98f408589164e4c2434063905e15da030cc8505b1017e1668ad2804f017c0318efd004e0184042832b0c4e024c1c8838704461e4c21f40939d8a22bc5de87490446085447d86410d6a2f22042c02700c601fc3cb808500c2009c031832b00be18fc313807f0f2e523c77e802104461e4c6f1838326ca3994245852301262f34234850b0ad644ba049ccc7271e10ac9698ae280c3009c02f806300c20e441c382230f2616047d6848b090e204c9a68c2080c30184191802700be018c77e8ed1299a2ef4a088223042a0cac04994c506f61e4c1c19411299a0c8c2178c2111fa4564346939681273eb440982ab084e4d8a030c02700c601fc3cb8061010b0e1c2ed40619da2008401380630646017ca4788131c5201fc3cb832b04461e4c2b08de3070653144ad927d03d64564416402780be3bf4049802706560e440308ec50c4e15dcac380f680c3024c1c883231ed2024c013821d1dfa018c1c8808500c23834a4e888308e2174c3d5899910e22fba030c32325563af403048838126009c77e806307220cac02f8e0d293a11c43d5913917e1009e049856500be018c77e88e30aaa0cac1c883871bda009c3868f750aee54344998ec51f7e422407e8eb71dae4b24969857d1a1d024e77e8ed111062ef4049899b1bd9024e77e8883177a0c8c195805f23d20e5c04991a3249a1ad410e869b00c9044e21687488127220c77e94cd00c62ef419191e9072e5044195856500be1c347ba80932272174c275826b1c06249463c819b034a044c14e8e29084e1a042538481248e308c60381891835220e77e806300be0cac471855500421c347ba85772a1a3b147df88831865238e7e1908b06b2423a049d411257e533407e86a705564ccc4ea8bd501262cb2441cc37167a279498a8bf084cb4bf44ad407f91c64ce47f3405f84de017c03f8efd00c62d64195957f04e2088c1328387128d099645783231da22ef410a8c110d6a0e5c8f4957717921d2203fc26f00fd03de9638e0d08564ffc913407f9dfa018c02f82710aca2d6445782af05461c3492f832b25f23c64132808500fe0e4407b83871f46383410e88831266527423887ab09421edc3dc87850fda2f4c71a842b150a452c20392c6950b240422a80a71509099677e82651779238e1ab88e29c271ad41cb4b5984de017c13886171b852d265ac8b6914f22e5c48c8b489b87098c3b2d08b203a421c770909884cb3c64089c70d043a497c11e405f86460ad4714805f0722308202fcefd022622bc19182b500c63b447b88bbd0656017c3b28223042a09c4278861104ca0e0c4a3c7931e0109965de88af072e1ae44a3936480bf0104132805e8ecb2ef47148765072e266e10e92c28ecb09c47ba8f5f0e92495c83041138eca0ad413c80631336098c111832b070e09c413787930225266e3b2899b0569288e099895a933702141668efd04e209bc10e955f072203dc511895b080e245c8a58e0b1c251d9676882b504f2018c3b2826304460cac191827104de38a408987930ac20e0cabb895a8227044c79a4765856a09e47b08ed100c63bf4138826304de54b41c18ded222a3cd4905876521163c8487d48e386be3f6a285c99b17e512e610a850a8717182447140638652018a07eca9b1b862fba031cefd01fa12e41958ee51ec6468c77e88af0646018c11194930ab645d41c54f63872256321c5c5a522b20e2a772d1a31dc9399610a81eb0f4912e607e832b09723b143138efd1ec622bc03182232926085410988fb0c821ad4191958d010a4ea47328aa089733bf47b180630446524c10a8213064656347f783911f4612e47dd8ddc9fdf1bbc45783232b1a02141c88fa3005e3774346814b08313d8e07e832b06463d8c1c88ee50c4e) (q (ReplayFast.packedGroup 6 0x2c45cc41af8aca05d451e80b111fa3fac2bc94ea82eb33f4575885f1965028e10e81df03c2088407b82a3056609bc131901f0976012c96181df03c2075c0af8f75098215941968339060606bc4c2882902ea0cbc6f694eb01461e5401286910af21a2c20b957912e20dc2414c405080e0ebc1d58399082253cc25288e7132a06b42bc824902ce2b5c6838cfb1a12334465292bf0d4e125406282c7254505d60eb817520c20dc66b08cfd15d6217c6a641af86724b0c0ef8565035e101420383ab08b24cf44c6818d20864afc67a8e87145233746578d0f1a522dcc163813f1051095632880c504a906be19683030672012c96181df03c2075c7ba84c10aca40441978ded29d6028c3ca802523721a442bc868b082e55e425381af06e2358452988f5206604fc42f8ceb08f62da247acb07135a092456d4371a06a0634821847506e228a466e8caf1a1e2dcc1638169027e23d21b8c8111d0e1d4c326878b06e233b2821cdb91a6e0924534503588a611d42ec90e288a710b45254417a0c2114c20b8d6114a6116409c8ceb2067294468d82491b3933ae34f85f905121cec39b878b0fda0dc49e48ceaa0230ce402581752022052ca9d84891e3d404601788e710fe029c348950082eb012c808802f10fe0efc0ba80a6a03f0884137804b1eea1c3407b82a327f231e400888e70342069465590118732075c19c83af076a122478f8985132a25c4807c24919f9402e0e2944ca00f0e4497f49978d6a0abc97c899680c7128c0314ec3a1f2188487b4e1f807a0bdc3af879f086610c40ad94809be31e4c91b4d91806e00f47b94d6d920a0cb268acd151f1135866548a050492330a20dc1d702be131497d841a81ef087407b43819eea1c34275950d18f20e0207bc22101ed24164828ee29a2b433498890de99af387c7614b0398d209146b04a8983be080a525cb0113722b9c0168b2286fb35b45258d15005a3642147ca6f2352091466b40f795120a3c151827105663c6407b82b306f903de11e80f71be12a26147826f0aca0a8c70188a3891624cc53791a924ba1d343f68971172a1eac6cd88a319dd0a3e137828f04061304581804b040607841388407080a121c8a3914b152a21fc542428f8aca0a8c137828f1512401c13882af179224cc97c84591322452c7198c911be634be3ef8d2e95130ad41318f4918410a3e147837d855e2a22147c26f04e2101420387230d720ad41478291228e24dc1be50078b2608f26f8c48b1fe237c2802c593200721fc8f540a1814237b248dd44d123526368018fd1131a4312801c62120032984864433987060ce27ffcaa11ff523fe4a78380854323fc150494f81ae253a7feca3714363ae44f74ffb9b26368a7f9c8bf082d3f2e8658fcb06b242f2602c5cb2b291ed660a8bb713b6306460291c3242a1ed27f7c0b1135a287c5278a05123227ca51eca1f149e04c451e4fed97d230544ed931516653fae5cb8b69037e368a7f3c0a7119935ce38693f91d3129865308fd4970f43cc87849c5972e2da44e2802d170d294e68e8d9f1ae600b45294a79972e29e45b48aa1257e368a7edcbe9182a2ccc4ed931517ed3eee68e8d9f026235ca5d2cba508f211dc6014ba5967e11d4597446188ea11dc2308ba485b31a0416c4fb1a3e2256a5d4d18320220d648c94b95972a4a7a16cc6890d220b6208dc11b28e103b605880ec89f702c427d4a6186b2436a360c6c10d7d22fe34486910d2a0b6245eca6101622ea22b7cd0318d228d445f8d3e85eb0bd42b748bb8726166459988bd13b622ec6098c19264e2f6274cc65308ad3a0659680b113a9382e23595ab1ac937161548c9a874f0e3c1d34cf38726563a662ccc5054a346a58fc2a9055632a24e8c9d113a923fe0d292e31c15182e04b8cf287cf44f44f243e387ce41141f1904a8b7f23fc5aa8a7305522dca17ad1f705e914661a380a6875b0694705421f88e6087a1d3c393004214641d68e99072600841d343ad8a320e4c0108b1f040e0cb42d885a9184216942b985750a2246cc479860b0b7e0eb4a3283b7080a0ffc0d387eb1d012c7e2d785198a3214fc1034b1380a60f324bfcb13163e108c59249039b8a4e2c215842915e916ae683854d9a0610bc56b45198a9a14641c7832d070a260c94b897f1dc646ec2878dc91152173c2c5913f11ce00542d294b1072600849a68fb1096a12e46a2454d871e14649df91f90a9a30848d98812881f1014208840e8a9b14649df91f918424cec2d285990a9a0e4c8bc8fb1120604d40998f711332379c71a85ab0ac610bcacf4e3593aa1eac4f04903865a0c541c980210b32242426a88ef215a38d429090b720d63e0c2d589029be32ccc5f48c131be22e727bbc1c717d71fa405d497b8c0e01ec97e81a712f521b64368bea8a330e3c28c4dd194d602c46e84d5fab162792505c58b047d085e10b80ba8a3314ec28c45ab951a090c543456397e2090c5df4217813a085c2b145198a32204c6af8c208a3316941c980210a620c8461085ab26760c9c1c28f77026a0d247dd852507260084298930d09aa20ec97f82170a320fbc5054fbb8bb63eb27bbc32118424c346988e29064e0f0ca0f826b215a42e429090212136138494e4f718b162452484c5e7075a101228cc9090825037e06f85189ec3007c0bb4f4d89d20c02790c4051ebe) (ReplayFast.packedGroup 6 0x75c009826f05460ab438681f504c600c20e6d56b039904c6229891308f224c2018d34509da15dc2ab870d1eea00440d281a125860894a9f8301008600c400b80210aca0c6c1be83bf24ae216c20c84590be626340e68fbb138a197c6ce8d1b026235c232fc05902ea1a7c51e81b301623f5c7db8fe925e620020e6c91313be073432f864d1d1a341c6998a291a1e24d427d49df949610b46c18d37026236e24c6c93111ea358452992bf027e0a2439d87350e021d2c4088a1f19aa2da415c8cfc9263114c48981cd031a4afc093865f0c9a30fc74686a11a65197e6768cdd19ee00b450c41cd885a17640e6865f100a2b5c4d38ac90e020ae2489c90f085a29cc4ce8a77005a2a02229c4532085243e4e58b73175a00b45c7437d804215946b984150912243c4138d5715ba3eec1be8d932711243e2448d5714f21184437905d20c523fe1248b6491c7008418d88ff072d228e5d68aa11ff62dca421c1e111cd20a62058dba8e231884849835d1472341c6b3802d1a851c3e18d89128e17239c0fa45cb864e00e202ccf9d0c423e6201cc059065600e22cbce9502fa38da21eca7714e229cc0b88a7c86e302c449840398e1a016421e890f00720dc4151802710b215449fe870d0af202242b28f191de20e0c0358597044248d22cbd48719d616aa21ec03906e20164044802703ee16543418397094e066c10e823a86e300e42a893fd1e32016401381f7007215443868ef10442159402c870b0072154438693fd043a10f40138087010207dc22c8089054609bc13185cb070612042cb8b031a621c3c1b888191f720924608470f931a238c821818d19ea4afc7438d331a1e2dcc97b8d288b971a2c0108397090e0dfc542443d804e021c0fb86910112008403782a304de172c1c18597044a08ec06a8843017a4ea41518d5715ba1c3c52988a3087a2922387caaf218a1c44387904d07c245ea388c7cd1ca6400431088468e1f1c5c38887ff21ea3b3487545cb8af20e5c2ca806b13bd089e2e5841280730164530827100b2009c156826f03ee1c2c04485650546088410e8263047a322c1cc88290786089c91d90950072422c17b875f203a421c3879098844f101c7ba856518ba381c2178d210706128c2528481267a06bc5cc8e7d1e4210247618b87044e431438a862122e120a69ce8ff51f8620a45a44c8b880a41845a48a5d10523f0a642c9011d312c0e0438edf11fb084c47e48439be2210a291c6811fe50dc67fa803921320dc42914a7991462b72530c2b3004d277e8d48ceb14dd197601093a10cb9022604480268e170c8c02c46c19606340a318cb5716ca29d45c08919168910a624a93a48257241410140a38e16530a02cc059072210a202cc271014601642a0812b0d822ef4738412b8146150431840598442028ca9681f9004213942b286bf27f223bc02c826f080e0c844b88a5d246a3c3202cc4290946028c214952d03f2008435f88ef190a0e0c19084a514f2120413784050732028c214952d004213949fc81f90d7e23bc63c8f75093e144c2b282a3191639c479084090256277c02c922b1f2504ae7e1920b14c210cc6b687a101621bcc0954a61a41629840ad8f929adb26844da899d1d72269a645c4e527f215947038c5d035e109c53091c702b63e12530d1a714c23f2c72187590d7a47fc80c8f7a94f315941518a5d1f8629e41568828990b09bc7fa8e07085a317260dcbbd176e305459989db17d215fc0d98da2955f0f741ef905b06b23f02451ca4911ea0924642441f883e26ba214c221085118de6b284651b650ce6557863706722aca31bcaaf28e6322a280cf750a02306a214c0a3085218dc58b86c08c6f028c21486371ce21b0231bc0a3177a18c616786c0885309c40518429162e228c31b86311835228e0518429043a07e47828565054609bc1568d6d114510a60518541014607e413782ad0042139435f93f911de35b421489029adb1afc2a984e527f23dd435c8e330a0220bc6438e708853122c21492349a2f321ca444ceb912e368a657d36d1bc5277e57489a915ae507457944299a4231742148a5c8da71b4c03b49d9937627644f389e313ae4bdc4ef41ef8e1a246c0f74aad892a50ba497c673259123f643f823a8f6b07840174339884610bc5564113a13242547bf828b211903de59e80b113c9028e13880a280b309bc13190991f8639bc7399087203a016484640a381ee0e447ba821d044203dc2b280a304de469c131820306722ef47fa832d1f860c0c1c184bb0c2e1ad431c8523247a181c08987b489772ef415182b51e92375c6af92471d0202c47ff4339847608f44cb81a50d22345a089c01f1ebd028e6b680f70146098c137821d0442044c961849f05460cb419c89972376102447e934d267a12ea47ecff50aca3eec7f68ee48227028ca08821d044203dc137958d2586075c0af849f065a4a5c19c8997237624bc20494cd02260f0c203934d00c64cf426b88fc973329843108f3891fb23f4862862120aa056c7d548fd9c3e3ed41ac902690533fbc7ef479598c200b462944bb9fea12ea051c0a31ad906be4ca8e5b1ffa270a051c21d044203dc15181df25860acc13782630146469c0eb849f06723fd42048fc3035e10141d5933d097748ec8d384170a46482c70f908a882f42641b8c621212906be0d7852314a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18441388263054213141c788548543008401c85750ae60ad43088263004e088410e88f3071e2e1c8a78aa105412e1e138826f08092db69e683009693082410080810d2607d21d6c60907592c662968adf83c60802557cad715e609244d4418995be2b64571818915cd259e1e3902881d706e407543819eea1c344b3802100ce4b0c21f839686270c9c55740db81b60c4c1c046138c2631d40fa858b0e152abe194820890670e9c0eb815f154220cc4794aa18a4a143e287832c930714fc4c18202950f090c19c4a7d9a6e10bc57347e39bce1f8c59f41cb9b62500c74c41c98392072c5bf8bab08c62e8a0f3d3fb03ce50ca532c51112b520b6416848a948b30842d291411c5116e62dc8fe8919b3fcc61048298806256a2dccf671fca3f747f085b9105105c66148bf1186e3034600817117c11f7e9ba8baf08e236da332c36d0cca1d9c401442388e2335c21187df1741017e0f3805e8fc711c4618405f8b6216a41c2805f12561f8c4664855890e21547314a3d8aea15cc5dc4a338aea15cc29d88fb1d4528a635386a1175d27661f6848704b20c8c189804b190906be45181af13b202c44bb8dd0927b23ec3208529093124c61908ff691c7238c20a48898a8218fa06fd47901be04da3d6c93d136919764988888874b0f2c1d2460f88ce1eb22a2d4150cb907260e4854487170abc1c543158c1e0c52491c55318091326264892291df0e5447748ab855a009a0eac1d51155259e0e98966929b00841c9894c92e700841c989728bfb1a8c2fe4281858e0a024efce1b08d5265e3298eb4903b074440e492b83aa24aa420c39510810cce1ef83328f5b06ec3d6400789c6001a485c4eb1215263629684d492f74664104893586421062036c32100d924c61558a4491c7067c0d28fe6919b18441d6c3ad053922fe01088e91bb5228e5f28bf517fe00b44eb487f83be46ca306c4c50c1a053241ac87f11c247aa400d37f03d21a4447b47b5848e284239bc681117d1c865d28b948aaf2a1c5df82ab17650a7e14f934f266a4d7c34486910aae14e402f45239c762334291471184261ed2369c681290918de1968383063112ee1c184bb0c6e243a14cc3ad0531197e50680b10b7d18de05881cc84ab33746998d291a1e0954514459d8d4e16722e5c1e704010a7e9a781df042607fc14f808711a11516a468636862b0c5420944bb939629944fe8eb914510a460d980b124d50a166ca8b6483df28ec4e18467146504be097880116e905ce51d8d09049235a2080c249294501662e580590062298415782b304de008401c84ed0aca0a8c78c953f0e1a019c11081011322209c60d8021212605cc1c186b5094e065c42d81af08f61194615417385fa238c0b98dea82033dd4386953f09da15944c892f91e320c6c0f782fd02020e0c24081af13b202c46e882851f6d07be9ed8f1900420c042458c1b002e1ad44bd8b19106906be4ec8b3b165a00b45984101a28a238a02cc031056601645de40678aee1c347ba88ef29e2004202cc2af0566008401c84ed0442087463c94e714c20abc159803909da15dc3868f750aae23bc0088997033607ba026c329064e080a018c5cb007213b42bb804d056a009c13780210aca0c6c080822104c6469c0338383006223bc25d8f671fba3edc7f291851fd100c62b28039009a0ad402180270202019c1c1826f04f2098c11081cd00620bf427685770e1a31e4a9f82cd0546075c148882f00c61a7487f8711035e016423d817d14960a160ad8f6680b3228c02c815b1ada29b43908a80835f00849bf896f035d07367dc8819182200b460341af9bae357c9568dd080cf010c27685770aae159415183972586019a080c039009a0ad401884ed0aee155c2a2870d18f254fc013826f00422ef48f5937f04420402097c46508f634aa089d411299a109c4ec9407248d019e6ee8b0f06e60ce42bf8ffb1a3e0a14760404d809a044c01c404d855a088409781f70062019c779838300720bf40eb83c304de13b42b282a3234e54fc38681f5009a197c2018399035e073438886d302fa3f0a369c90f00b2056c36947119f6e40ec81f8711206d06be01080a318ba381c500869f2342217c39b87ed084e52e41a481af131211ec400c46316d9197e00f81d702be12042528176825f0ab4018803900ce0bf4276870d18f254fc0fa801f11c5019e01c806702270ca41014067844204bc0f081e303ee00c41378021043a00e42768f75002203540d281a105fa00bc65594f300ce4abc8d38112839b44c48918fe30e2244b2097c1e103c607dc110803104de008401c84ed043a3dd42bb8c792a7e00442a28101834a06848d383c305fa239c0808cab07d653cc03381cd0cbe2004498871d0e321bc43e7893502b604bc0be8f64926b40c481690250c42136c3f84931844a083c3ff808f201240347de86351ed9200680d815b1ef9197e8d38225031a197c400812d0dda1c5c96687ff2ab920068188f73205a0a2c812465fa036421484086351ef907368158f8921be18d48714031806200e42768301002e004c137856505460ad43868f7504c607340f88f491836495c5de8834839b00c401c826f054607321bed3331869073627685770aae4b0c112856506fa07347ed8fba86fb13b42bb855725861594098874880870c6c7144031807213b418080430406) (ReplayFast.packedGroup 6 0x75c0af8313043a00847ba870d072e4b0c4a7805f07fe018c1bc811b0ef620748fa83470939018e10e83972586088445f8d1718722d7a02fc021072e253c03383132a92088410e848700be082494b8edf1202146202fcf75109a22fa02cc059007100c602680d51c0603542758067009a00c4aa481d70626088410e85650042179c06d838327f2018c190832b0096017c411834911c60ebc1cc83ed106a037c6bb8631130a42d44ca82851d721e5206fc39b246a197c4bb8e0680bf0884033804d00620c4c06a80db09d64fe4031832b0706174c2b281cd01be230c91a920b1f86292c22c8481087a06240bd80b100bd037e2b28067009a00c406d838304420c4c06a84eb27f2018c19581cd0e1a174caa481d702be0084a7e829f108214040d084a310b60e6c32f8a0d01e625dc124818880c7013406a84eb01b64fe463c870d0706179c03380312a92075c0af8313044208740108209252e021c19180631046238c1d7870a80c74fe43868565039a018c90590951f863b6c0ae862924de243a031d4fd240a18540318f1e81b703542758067009a00c4189954904420874010870d072e4ff406d93f9258627640fa88231a2d0356033804d00620c4c1108565004209dc06a80df07063dd408983210656012c0884113870609dc0108209010e0c8c088c1111c0a556c52489c5016229e47e1411184ee38a49fd941f004a221a06fc0d500ce01340189549043a3dd438683972586075c0af81c712b630e444c877a81ab0134018827700ce55240eb815f0626101420388790222248c9fd8295052625ec7af8ad30d72071c1cb850306fe06b2018c2710061028668f846f1315017e4dc825313490136033853f009a08041048087010215cc2ba821d00420e3c2d4832300be4b1458c90030342069406a88f30c26288c269405f80ce14fc0268209071e071c01085750402021c10e85730442017c19185b106260e140eb815f010207d45a484c50a1a195c48080a10be2122c06f8277283e079c012834d0f4d02860e3815f0aca4e5c0898ddd1e3e02841a7802500b9044e322893308b20ce41b98113022a090c969848c809b09c4033826f0ae615d410e8021071e0e142d885a9009a0b3c91692c529d6078c0d081a511e6171c7f98e99090e20a2026c5a90b620e3c03382ad0a7e15cc2ba8021023e23cc02680f704060c8c4ad80618e6e089c03040f796da2d7a026c021023e23cc2d485b1070a0e3c138826f00ce159407b804d110503de0e38933055a0a8c0eb890503ea106c0af81790b8e059c2018459067237741b981150cd619cc43a898b1a3e193407b411f8b5216c41c2838f04e2019c137853f0442159408f8a6512660a8c0eb81f70d2619140d78b9507b20f6c2b78fc11ef203a4ab541af94de1eac7438dab159d047e033838f0b5216c41c2827104de0a8c29f8573044208742b28021023e01341018511080e10140378081010e11642ff914b12462a1405e83391bba0dcc0d782430f563f0c20b88bc835f24cc4c58d1f0226193435187f516c1047e26289330546075c48286930a1a191432b93971bba0ce41b980c3022a108c3ef8d1f28d2090c43a8ed50b0602c45c541158226090c3d58875263e160c6bf411393164ad468f40fd891e124c24a8d7481ef1eac27f8b6080cf019c07b83270b5e139408f8221043a159435f93f918f203f42a986b5070619b40328bbd11463b6c4e88bc70a162f3c062802d0afa1a841488b2c81fb03dc03385af09ca047c2b28f7527f224c41cb88bf177a06840cd81a5035242244bc9249081a142c4c88bcd0ff6324207bc0670b5e54b2033c02701ee09d4275811f022a019c1c08bbd11862a345478a9f133e29ac98a8a9a80cf03dc13a826b09d6047c08a8221043a1594010857727f20f9c1c188a300ce0cb402580fd13260a644094067843a088408f83e7070613ac2bb8e0304ea15941fb83f100ce113c0d740fd865a3b6c4c988ef177903de08f863f022a15942e683831146044c07e87811f7e2cf45f08c3717e203dc23d86a115811e06a6694110c5218940b18fb28227047c2b281150b9a0e0c451863f04421e0489c94cc80cf13b45de870d043a008463c93f900ce47ac0d08043132e044a3c0c63f1f7e03dc7ec45cd823e18fc08a8221043a0f9e6109181038e0e5c99d891b18720f9c5de881301623f6208ac11f004e04542e985730aea1594010838f126620cc45b82ef13324cec6f38667119a201440388130f021d541b688111d01158e9ba87df1ad50456010811f14660454090811f0ae615d4110821d0b520e3c4cc933b07ce233440985a5230204d409980b120063f64a48959e822b047c13b8021146615cc2ba821d0b6216a41c789992676379c4668813022a38d42e685c900ca3bbc2b18ec6919b0084522411584ee0084a0f93fb022a2332211c4230fbd15be15089cd0ade11ec53149cdab36273251dc473139b11c451d4059a3c6016208fc11f04e2016208fc021023e09c451e42a1938e270c23789cc823f0e3c15a811f008630820f5d1f11841047e01c802704420874010826f04c609c402582a10b164b1480181a1034a047c51e821d007248b42c582cf056a07ac47985b10b8d0a86150827104de00e4736838f12e22e547089092854309c401c8021147a09c41378407004200e42ba8573056a)) (q (ReplayFast.packedGroup 6 0x9a1bcc6970a5d0dc624083ab1286129c3449300869b0e4c0184347968a270c1218b64850b031443e412f825e0a1217fca0f145629a442f89b885c3101c491840485a32f746048bbb27663092132d4b71a0d028613782b3055a02840fc85390a5a0b441c8832707261ae4aaf8039044632bc170840704ca20b42ad42e18916160448142d1814207e4070822105a2094c1708ff51efe41a402991e121150b8605082d103f2086c78282b3055a01ac1c883930d72099414742d1864e0282132c407080a332c24384450756395210cc46318b22e4a0d7c4ed007105de1f58300814302841108393007205dc2768ef90406469c1c880e1055a0acc3868f750aee241435c953f0aa620bc60b8615090e07242048d1482ef13b41c98dd880e74674039906481430e4405082b301f603d410181d102ee078446f86970232086c10c92d70d2239ac2e8850711c24564278831b04c905de1018905014202e415982ad01f603d40e881af003e05dc1689095203a3dfc84c918921190b461c9828f190e45641a441af83a2237c0fa8697062a0d1c6ee81af212908be007909084331a2c10d92d681430284101822304720854a2681c503c60acc8d38ef903a20e1ca77822f065a08641b89159132e0b840e482d0845f08540f181e103a20c6c18c804b09e21cdc1db8710843351340e282b307261ae41018223047208540f181e11e5e3be40e8832d0432456417e84d50e22171c6554219865a0e4c24591a912b61064234868905fe25b40e490df019f166c87040a184060ab477c82230416378c05081c501fe1dec06782188143080c48282b303ae0744151834d1266469c77c8393070e0cb41b8915905fa0b841688563039250a460b83490c8a03f46ee8b0f06720284117857f0c361cc2170c2fd0786121c1f58439069216e41708ddc86e3122c168882717290d3610189050566469c0e8839301c20cb41478c8722b20bf42048349090e072468a43478726321a1a0c5c91dfa140a173c96b01490b86170835f1f2a448481b807322350b86895911f207a01cc7cd42d19f2e44b48989039230a447208fce23023d0a7e1bd8bde85332ea4a30838c852302441a04255877a09da129ca7f2451089e2708f5683df404c7c64187830e4b4c5968bb317de1b745f241e78072088a0e6c4db09b243a20d7d09721324244007908c830f2ce45dd8bed030e30b20d6c8df1e5d062697c8454830f15fc653417b91be03fa06dc89701b606e45124175985a2ff42b58c3082cf275c4f1856b13cd04c623384731849036e44b80db15c101761378131071e10142038917090e0eac02e809f8a7e14ec610405d838e451c01893bf129614dc0b388ab004e3b7c04f805c82cf260c61041318062059c1c78407080a088c0548057090e0eac09893bf0a6e50549d0838f02ea0ab44c18153007e3dda0bac38f184104c629285310261059e4b583850f2648741114131905a121c54a8d44823f3ea47d3835f1ed5046e415908a822b188484c4111804a0ebc71d40e783be4d9206fc16919a9036e0e0898080cf0d34228405fa58a2b1411e403180be00c403382b30625017e03380310a82036c01c82090646017c2758201010e020403793f90e1a3dd42e98221043a1594010862704ea09ac1d681f5044a4b0c4928397017a066c35a84bf1ff2129c2f98459091210e406f80e70222057480d8f2b204d04465748af315ae00b44d440e782220454073908e822b0b7c170916c82230b8c073920b02ba292c3338805100e1ba43aa811112aa03c4089cd9314e504463d6899d25be269a073c1110226045412481bf05a2046c5258ad101ce2a0208dc15d08420a941b88b5a822b04545258ae314e62b6427d8ac8822b0574210837116d5044e47a89c502ba0dc2088c98f02220b443d68113149626ac4d284950afa515a089c421054a281a088c9a70842288206fd0751dea3cac85840db80ce00c401085730a8222dc03382b3006103566818a35048631a202fc0670062017c01c888880bf00c40108a3c80b32af456c404d810e4ea2018c03104ea0134386803104d2087403380592a92017c0eb8313024208842b2802128f203541c18ded01b60a7c06f8913022235dc32f8477030e1bfc3808767100a0db41ee8f350cce114a088c1312111037e52989c501be35dc50680f30cbe11ec0d993150d424bcc66a40df9f8e422447a90331ac2217c0ba80b1143d036e79f81f523ea355ca7e8fc31e6a3b6c31284ba81ab3cfc1cb92c303ea018e8fa895a80bf019c026803100b20c4c1108565004204d4134813300be0e0c386806307fe03542aa933d0d7e0eac0e680db01be3f0c7df865f053e12ea06fc067009a00c402c8221004253f414f85bf141a03cc32f82491f9e11ec49c40dba11244e485a904308f6243a06ac0d51e3e036a06ac3ff0732422485a839b039a0eac14281ef04922652031c3830786019c02c954903ae057c18981210442159422c83ef094a120499e817700c6035406dcd7723ea073206ac383267a019c18995490442159401080d51f863cd432f8625053e47d425d40d580ce159401080d5053e47d4a7e40d58e1616fc50680f30cbe15e4124818704aa1bfc31487e10b39018e2b290ad1dea426c85990bb09c60bc40e6875908120b9a02fc031038e013435c813304d204d403380592a92) (ReplayFast.packedGroup 6 0x4c9a132cc0104ca0e441328a8f17fa0bcc153842b17ed0bce06a92d7041616b2153c59301a90996ac680d50d66162c20140d5854e03542d5826501ab03541c8831684cb035436082a704ca10bca4f948681ab0e3c06a82a70b550b365b78d0081ab0e4c16682f3088a0d1c153834d05ca10bc06a44458a7e0b321a3c2a710910bce553824313510b3e1c9853f00624efa153c2cd059e0b34153891f0b610a9e1538243059a09144a682b305e6389429e8ea885e7192416642a7859a0a9c167c649062d0b366799492854f07642d8427b85663fe2125c3dd07be40c2113c64d0d4a087c1518e86843f4f2461f87fd02421cfc70c8276840f092473341e791d225120e5d02f203a166c81641a7825a4392036c32b00d9068e0d18b1f157e0a9c56d41a3998a2c220afc58b1e4d016632e805915fd015e02b815f03ae068c0d38329064e080c39141a79ce2015c0af81d7034e1a1c34a82cf064e552418d8641083230840d4c391071e2ef2089c55b257e044a0d1c1a3035239c402b815f03ae069c34a82cf0396080c18f80890832381c52e84212971072e0d18e7100ae0b3c5de8027162e0e440239571044d068e0d181a9864e015a0cec1070665015e73881a903960224167819d1bc639f4018821f0062015c28982cf0d321a1c2da83168397015c289815f03ae0b3c58b81cb04062ef20cec1e7054606720f3ce7903ce072e02b851303471a6434382f2833b015c289815f03ae111402b851302be075c1678207074e2c5c5de40579d360674738827b059e015c054860d03460d3418b41a380ae02a430682cf062e0b3c02b80a90c1a563c2cc82cf00ae02a41118de30c1a008473e803b034614cc29e82cd068e0f0c12581cb09110d1e7448e9e859b015c1678597068d09ee02b80a90c1a00c473e82cf0bde087a0cece9b1ce209bc134819d0c1a184c73e815f059a0b3c02b8e751cf20d9413d8e9f0b5e2802309c26f04ea09a40af8687059a1a547528e751cf209ec31e8625197518360448b168bfb1414732450983a223742c5860d0a11177e0ac94448bbb014c49d862124a6211a2a7c39315350e061c089e289fb01741cb44f9aac64c8221ec4dd239510d61a6953e877b0d3401c43358b36215a130cf91220644148858e4f00aa13d47a541cf9dce0fac1808015002e2d6209bc10f288104b686b835b21be435c1ab90c5025a0ca47c5412da1ae0d7c7e88047025a0fe40ce810f026d04b686b812d205905de986841323e2221c20a8d310d021a2404c809b03321814586412d825a0c6c867412d86be3f44a00817721ce12f426b812d21ba0fac0e785bb04c2429a0e7c06f1e7a439c1f0843d0546015401a854705c610d430f8261214e073c08391fb23be1bb437886bd0f861aec3f784fd09f20cd42ef83090cb221ca130c11d077a010c130443587c217741de84090a9e10d22eec3e1214e177408386ca887b18fc2118b08825b439c1f0812c82ef0d7c7e88047060205dc18d83c321ba433c096c109006a056c2058dcf0259043e087843d274115d601b8e828223005c08840d781ae53520d7c575035d0ade24785fc85030adc1404605872a20d225cc1d3097117ce1c880308b531a242d445f1838a1204a6945cd8d6a190421f86048b9311cc2e3d37d10ca16243dc856504161becadd82228b7314f415988c68b630da42d4c53d056647e22c2c2c90d3e17e433e45778f9218aa2b9c04517d515be29c898c8ab706c40d981b5134d146669a847316e114460d785768a1b17a429a863e8a03140435786a51ad1140668286a11a1113eea05844309960d4c1df8dbd0d2d0b9635b82e4894f39a4857429d834a0a74562435596e204044e043179c4a396c95941a98152015a0cec0a900ae06741aa8275008a06a4113c1a7059a1a5419393db056a3bbc05b88c5062d06a60ce82270d3206a4a89870e833b1a1c0ce84a7143a401a1aac329064e4c5c0af42278d321a1c11382f3869a16d2113c0a9064e015a03ac327215a02240708321078601d47c190af124e42ea03ac08906420e1c070807507860c8404480e11f0642bc11390b880eb1f441e18f83215e42c401b805523c201d425486cf0dae1af43b1830d05e6102c1aa90b307da42d226dcf83216e42b4ab2906a89a7028410444bf8412308223ac4752acd12ee1c885aa89471abc16282a70bf24f4444a449d870633ea16cc2d9082511de1f4884488d30d94784445f83f6009a17ac4e105e9029622180a488a70ddc19644519dbe009a06dc0ef0d92036a032c21500c9113e858835721710a1624a857d05090be6a3a82f8888b0804013443d821a2bea211d1390c523d4220ec4a5080d106e20d83df12cd106e86083cb204501761c9805c882f566476288fa881b0a240eb9364880700c42da43ff8c1212fa1f3c6a10ad6536a1dbcda30ea61ba43c58f5d01dd0eb61d686ad26510eb661686a7185d0e7e2158c1487370914664839e871b09141cf87e725a9070e0e18d0303762bc20e1c1c31c4d087e79886fd1c4104c610f8b39186230741d58130843f087c239845f18460eac615421f966a2cfc1d5821e87030e4c1c6838113c90e361c9838f22790e061c9838113ba008435984c90b6a16143d294d887030e041c986b30b6a00841c789e1121a10744ed4381872610241c7883e86ff07f4013437b83ee))) (q (q (ReplayFast.packedGroup 6 0x19c06a80b703be3e8c3488f05041606841c9808b01ca05cc13f816905760944156829a84ff140405b80d517022d945c28b5717062dec0dd80e70556369c24985f716ee4e943a541a182e60394674842719c505ce0458173016e03542d38c9c82e70a1407281730116019c1c98501016e03540d08b6503760b5c5ab874b03be3d2439f82dd1e09068614280e502e6022c03381a104fd0a1604580b701aa169c65e427f811602dc06a85a71949068605b80d5254e1d2c39f932104163c140ef8cbb085e0e4465b4173816e0354151887f1095039604580670726140405b80d514ea2bcc56b8abb15ee0b1407381df064a2ba4782818d092a15f41058acb0c9a4c8439f87410e96202495385f7054621fc576408b80ce022c53a840d15ee2b5c1c98501016e035456580e50c920632072c39315e609e42fc8dbf01ca1d2c92e40e58e7e0354990820b25864b5c574857928dd022e033808b097603660338649016d022e05b80670c920a940dd80670726140406a82d70e961cfc0458f05041603642178391088903665c18d6b264233a2045c2a500ce04fc1c9850103760b5c3a787390e9a1fb43a987010e96075c42f8289170635ac33b895301aa089467482b70722358a033c0d900ce14040b9859701ca02dc06a82b3155e022c5018a391436008c42f874b03ae4d94153408b80ce02dc0728aaf02260acc0d080d90b2e03541ca827f050a34146b3808b085a075c40c834711de080c0438b030062456401283af0a450a1605b80e5155e04fc16482b30a0205cc15180d50492341c2fc8cd102d219345568cfb25864d9410581d709f1068606c80670a0205cc2cb80e5016e03540fc93650566044c55781a1059e33446838d05143633ec65281690c9a0a12167c0e505464a9c3a582a7049209fc6a0946719cd0a9e5018a13147228dc51685f90851068603380b701ca03540fc88ef072a09c42b78597016e03945578127068e048415980d503f24d9428981730546068418f930d1032056c6038fb9113a30420d0c909080a0e641d88d5d084e30443078d5081b3019c07282ad016d019e05b80d5072a162c167845900ce077c44d88ef245a32bc0d081a5240a015c29385330b66216c30883411a8d019e1c785951aee0b3c22c811301aa162c2cc80b7072a0a9ca3482f303920b5c018853f070a1d2c95294b10e7e46e448191590b62068406c85af00ce482462183b3283e0bd417e805c8b6302dc06a92c511b2082c3c989df088916be0d080d900ce1154a01834f07660eac1f884c31dbe4832167c38f059d169e156887e859f16542cc82a70b2a02dc06a83950b56377448180310a7e0b3c952811123723b7c104820315120a8c0eb87ab15e2217c65b4595816e0354244c2b300ae0e541b4853d0e561acc2c5863b0b822b7c479440d836a2b5a192c0b701aa0ac40ef86090ff2475403e80e4811732e442f8d6680fb034c1ca934f03be022c1098fa300fa2822132c5ed194509062a0848881cb2abc05b80d5072a0394120920503be21fc12e88ef146214ac2138a388483165c0728a1302d228dc50d86af155e044c50182a505ae1d4c3808241016e03541ca898503ae3ee40ff88ef04020c945818c750add039655782651a0a103413f82a501c9103605b80d5072a48140ef887f04ba23bc6aa852b0f2d099605b80d504ca077c4428b0303fd09962cb824919a205a4557827f01ca09944258701048109fe6528249197109962cb8169058e2abc3a280e501aa0a9468282650a0205cc32693212772082c13f92c30f9615f467d40e58b2e03946828cb9081a1d4c9538d68881b2abc6828597016e03543808ce702d209046b3885f085a20640eb834703fe080458183251a61090655780b70a82189c0b98877068d03962cb8aaf037202dc1248ca501ca01bc07481ff03ae53746838cd1234205a439d815b19b103961248f83155e04fc164859703720354120816519a205a42ca820b04261b0c07285a70e861d1439c840d0329169e9908d0881cb03947e3440d81aa125433c840d19f516560b481b901aa4b0c67d8495018a1b3437187fd01d602a40be82230aca14049e4817284832abc09f82c90b2e06e406a86f50dee1cd439f8595027e0b2406a8cd102d2099438280bd0b4e0904338930a84cb035424a867504ca33ea2cac59519f6125406287050b5b05a46684597970223fc4e1455b85fa012a244c5e30c7d0a9e1538a38888b33945bf93211ac9100e01288fc868f352c8078a2e85eb210c48a4265a4424b0a05bc0b70c2e484c1328bfd05ea2cba18bc42714e90bd660180b90b5509967b1838f227602da0e1c54705e902e623987aa816f3004132853b2b1a0e4418b84590726070c05b80b918062cbc2808c0117fa0d1c20143178726070c05b80b918062cbc2808c01088a12245fe8317068f06d406a839526fa1eac3db87c125b21cfc3aa88d1068d122665f8c00888b300465f8403872603545978ad7036234146018501044a2ff418b840283870e4c601808901aa2cbc2808c01044a402c79781c317fa0c5c25087b70f821cfc3aa83471a0a2b5c201c4a10f721fb437d87b70e7e3344326816910ca16249dc932b2422492c43b8e4d0e364f7a1a3c2d705464b64aa7825127722f5a18bcbfd165e11cc60142f399ae340a153cd63170633a46b5895312a2) (ReplayFast.packedGroup 6 0x16e3098ea70576016c6f485b11c950aee01b803d1b8d016e1c98ea707ba124c24783bd07a2390c3af879f0862189402d85b10c1e3944722940b01420aea106c5e30ae6184c1068de91076016e6e38ea707ba00f41de8dfb0926123c23b83d10eb21d7c6f786bd0f3e110ca058431243a18941bb8ddf1bca016c6e681f9070a0aea106cea7006e3abc2d8875907a21af42b785ef0c2a392c1068e508c2b20eca8e46139d4e0f741418613006e16c42cb83d11c5d184e1418dff06ae008c6ea45ef9e2220ec72445e39d4e0f7419583231d0a0cf474e45b187d2124c24795091d5d165e19d8771101d15ce0598e0e8ae3123c30683831a9112be24a848f01fa0eac6b744378922124c2478d530756356202dc4950926016a059c0b3067f0a0c75040b39d4e1254249848f095e0c6c193832901660f642b8862108621e643ce86bd21a61ec4a06833f086e16c22b8c49509263c6c6fd805506121dac3b487b30eea0cfc2b8843786ce11f21ecc49509260f643b584370b2e3c6a21bc493091e1884a0684312a063c521ecc493091e1b1c3cf9507086218847a040b387923a4424a83d9086e15c4059833f0eea1e7221bc4951bca37ec6fa940d039e1da48db8de881670f641f084df092a124c24780330ae20cfc39480b30ee617648ec843700e20c2472480490ae516c678881cf1e2d15ce1e18dac8ae33a5c0e78e8a895f39fc2d883211d4e137c248848f0076178c1b285730f361d7c3d984af1e220f74306847d07063c5c2218d58895f00ec2b9875d0fb21d6435e8ea709be1e6c1b285e30b620cac24a8493060e15bc2578de90ae20f746fa860d0706453a2d8cea709be12542488493091e16c4783803b0bc617bc1b285730f363c6c3ac875d1e5a1af43ec8307095e15c47a79521088618341c18d588b633a9c73f803b0b61183e249848f1cba549ca7f460d892a12442498d3b1a7a0eac69c45ef8bc63a9c271879b00760a0c24a84910642183c721860d0ebe3d6c79687b306ca11f41bb85ef1e9d183e1ee8ea68c1b3a9c01d83bc8bdf110c69e45e39d4e00ec1e882831e8a15cc3ac86bd0b963c5419085b11e81172ea06856f0b733d041958dee8b630f741de4597861201546fd441980463b2a1dec493091e165a141c22105060ef42aa831b09da0ca424a848f00620e1c1c88f2f12be03f439b8418877b0a0c753822109da0ca424a8491091e00c41c3831b07223cbc77c895f1af203f493a899700f635bca8a8d7c8697138c721924f0eb612c48ee4283877a39ec1418e9d1cfe16e4739802306b20d8c14183bd0b5e3a9c24a848f0c4616c47458e971d0a15541bb834b0c7e35c42408d7c850708842d782828b7316bc11082830b71170639b939685071254248848f006202241c3832107223cbc07e8d6f050635e22dcc221077a38547538495091e38ac3118031070e0e4431f8d7c8b633f4ca0645af9d4e0f7473f45a7a3fa50322cbc8811c851656a7b81090d8915ce27087328adf125424992a086770d5c19d454b870e00c22a1d3bf126d14f63268aa88a67076c45489028a4f0a8c291d2130db24b62287c32706420f3e1e7908888d33f1c856836521710f3e7e38f8301d242b485790b900aa11a21dcc3cf077113ee0df93c689f3143c31b4403a58e1d2411284d286d3100c70884f903b2100c2698a5d06d213ec8fc82b309f113ee20184d309f21346708853d14b9100e64184fb0a26134463f84d313e6315445387510fc2100c2d044fb98aa320c2688c7f0d5e134c4f98c49114e19343a687ed09f6174c201866089f713e445784fa89a313e427d8aab18aa0a9461e8609176e0a8c0ec853d09a216e42f293cb0b9623ca27dcc550a460e0c1c78c7109f631fa291cc7d19061fec63144fb89a613ec4f94503a35a0cb227cc4f90cb60e3c63e44fb81aa318a27ccd2509f231fc62a84d313e6318c06a838318e113e662a8c8105562aaa269c1a309a60e4460944d397ee2ccc1c98c15183215ac4328bd8876b00bc1da88a48977046413b44298b02008a1dbcb051982217c6cc41a388520edc1c88649142a0e4c8d481a312662e5448186af24ba1d4c3a687bd0fda48e46cd8a5719dd10a6324865b0851111635093ae876f0edc68d864917d110a61c88c7c880715ac63143b78c2e0e4453743b39666304c5f480b918310ebe437905d20610de610189050411015e02b84fa82ef015c0bb410f80ae043a1a8c0570ae50d1e02b84d285b3015c16c40a180ae02821a0c05706f10c9602b8d5a863f015c5f542dd80ae3d82167c05706a1046602b81188577015c2a142b780ae333a153c05715f50a6e02b862e82f3015c0bc428580ae1faa13fc0570fd108e602b85c083a7015c3bd41bd80ae1a5a0d5c0570a95068602b850282e7022493e4137a57a0eaca3e40e580ae08e40d540d980ae074c71640d5837e09242be80c5076e225205bc8e125ad022e02b813680fb06f40d88b7e804b005401282f480cf0054201402381b2039404580670726140406a817303420b1c13f81b102d201f46528cbd19764e3465a864d0046124c2fb87530e9606549ea873f26cd01f607280670726022c0b981a104fe06c428080b701aa039c0ef8fa30af20a1439f87410e960a6c68382d705461fe403e429b858e0a246848cfb19fe193424a85f710110a261558da6850b)) (q (ReplayFast.packedGroup 6 0xe8c1d0800d09620c3c3b5879f00b6124c247843102fa09647238e41064e397431484d684b3016c1fe826d1db105f602d80b301f309b48f18ed8816702b402d893f1c8d001624a849109260f1c05983a3074200141a040b3892a124c3c886c723b21d7c183830909522c52056c0ad04b20cf405980f9007612542488493078e05f41d183a1068300342558911061105f607c8259067a02b41e380b30076125424987910d8e47643af9331060d02b612c833d00b605f41a280ad094a0d041d480f91ca20f7c17c82830b71096602d817d068a02b42528341075203e4059849506ee0c8c1c8803104b239446f78f4502b60d945744259815a05f41bb8345072200c41d480f9016612541e383531cc20d9412c84811a710d4e056839100620c8c07c80b329f254141b28dfe867b016c0be8345015a12941a083a9016603e401d8e4906b23c541ef833d1e350d06221835306810d6607c83a91c920f7c05680b307060e4419580311bca3c74a8283650c1a3c521a2c34502fa02b424a849307060e4401883c91a7218341b88d3a868b0ea416c80f882fb0ea407c834502fa0b661ef83d71cad05f605983450a8a05f4a7d90d30eb222b407c417d868a15141d480f9016612442478f291c960b640be847f0f661d5a1a2c0ad06c6120422c83a901f202cc1a2835929f6008c869875909060f641ef8e3c87b302cc07c8359004602b401d805b0ba619ec33a84950b2e34e46a7859f0712352a1a2c0ad06c6120407c80b3092a0b641a28f3306ca0e0c69c4363816603e412c835906ca3ccc1a2c5f30159096605684950922096216cc3a901f20f7c7254259870634f2056c491091e02b45d184951af202cc1c382d91ab102b61b180f905de016c056825907da122a12cc493091e354c24a8d3f06222bc4a9c84131ac61a4421680d71a92124c2478d53092a34fc18882591292016c69885c109ce114419640ad816602b405880f906ca0d8c1d482ef00b6124c24783d90042100452a80310622138c7308f1d08860d14a958283149a3d6c27385c087b302cc07c836507521254247838715fa02242b983d92a6639821ecc3d900b515ce05980f906b23a2a056c495091e2e2c0568387138d02b605980f9091e2dfc1b284951716227c2498b9f06c60ea401d82ef05be038405684e300620c442218e611e8a3c74a958595050601547ad832b1bfd100624a848f171634fc0588a4086c715cc1c383a901f202cc24a848f171634fc57e840106c6049c72b45738b4e123c01883c90ae62dfa2d3c0b301f2123c1b2802316fe169c0be8ed28b4f008c1d48e3c88030ea407c82ef092a123c25784011add15ce1d480b31cc205f47aa454581f202cc1ac83631e51138e07c80b306b20d940188f32882b0f5c7764371892a124420a83771a7a063e1b88681031d105620986d308290f2607c80b306ca0d8c7aa42d98162296a0c9c35d0045063e33f813681f302cc1e480f905b2391c24a8491031e0e0c1c8838f03262ddc69e817d1e06120469c812715d1064e24a8193171a00c4785856b1721064e24a80b1148600c4a8c8a46831f1254248848f031e35e45c5817d1e0634fc24580b10756290477f80892a0a37820c7c05b0ba619d40c781930cde123c1c383111dee138c51a802316fe05f4781848b1aca0f0c33182f90dc9138e1c2848f09c62e9c2a58f0b0ad62eaa271c385070e123c0588a5f0a96546453142d98166124c24782d9173e03f41c38d530162295216cc49509260e441c18b891a7602c451f40f9879203e212fc2d92a72097a26fd5051e29135e1338e4481f30ca48d38e3909ae0c6c74280f90add0f6e1ed82f889af0ca46e5447d8636392221bc31b1cfd0f66275834d27f10f462b783d0879339fc8f1805a877b50342b78dfa816702cc70483a984ea016a085c5bd02160ea21b7c4370706183219fc4dd05ed0cf626e92b929ed02ce0598e1706520c9c18d8dc1234a38ac70e940d01f3056c37087f281670f7c0598e1701f237041918e1d065638ac141c5a71d5503e60598e170926123c17c8e1d02b610cc3cf875f17a20c8471540b386520c6c6e082f91c39016e02d80b301f20a0c1948dc0850702cc07c805b064e38ac75382831c62137c18d86211c3a1fc43bf856e81f33a9c07c833d07c238e219ec0f900b60c9c753832906360dbc19f8dfb067a37921b7ce5d067a392219fce8505f3124c247815b06de15ba07cc05b064e0ca407c8ea705f20e641e483d885f30c6c02d40f980b60ca419380f90d7a0c6c17c950f1bf50be602d80f90d7a0c6c193856f1e36503474240f99d221f3402d804707e60c0426b831b064e3a9c74e8f231d09016e753805b01f20cfca8840f980b639fc07c803705063a9c74b82f91d4103e607c805b01660a0c753833f1c2e3c2c7818de10b5e0ef42a28efa877b0d6c3d7433f9d4e0f7402d8e9705063a8475384e306c211f43d9875f05e103e602d833f0ae60ef414180f8877b02cc0448dc0867f016c73f83bd067d0be627182f8877b3a9c1ee80371d4e3abc1de87590ebe1af43d9856f0b623c5c1908f4e8b630d8423e40f981f237542d8802285f30d8417c847c8b6337d41b08dfe8ae702cc70b80f91bc1016e02d8e7e87a30cac6f0420d9b8e3984725856f06ae000a02dc5e30ae63a9c106805b1cb2372c01b83d11d21) (q (ReplayFast.packedGroup 6 0x42221d0c4872962305a01dc067298900de01d80371ec90de6121828086ef2adc1558dc486e323e466e43178a0a139449543159872363a17dc393006214ec2eb4259a686042a03ec07d04b20c5c5bd425994ea01f47e6838f00462d9417d8d9300fa1aac53a82ab05b61d443f087530f16270c1c18b77018a1024446889117020ddc2be94db25d2507453d84fb0a8e145428b830327ce0244714876923b22d5c3ba87c50c9e096217dca7500fa0e447e6407d97060dc424f837900fa29d42128b7b08562de417d888f0c0e0a8c0118315173a2d9217dc5350bd20bec01c84f080fb2d9453a837917020dc401183a116ae0a9468987530f7a127c03e86ad1706223c212842b16f62de4303850d09420c5622c81c9026e0eac18a865287430dc424f8a7500fa0de45c0842508562dec5bc8e2923e24d3461c830307322df45bb8b850392192c2be93b7299e3e043db4379965e2e0c3598371111e29d4212842b16f62de4303890d0b5206821bbc9c317021abc011878716ed0dc65c18b7f06e20acc597437197062cbc2a08a750d6a3e945bd84210c4e2de21b7c57d23990d8eacf89e086b3087496b43539a22291c1248d80868b2a2c1528bc28683555c035433f8726237ca269494867b54e42e192fc86770cb42778502861f47ac97543098a7609ce1a6846c83db07a41c5409b872607b404d838f070a0c6c1908323061209cc245827109f909ce10d827306f20c3a198c02321250c3e151827100ba25c41d94273872600c4151858b047a47ac0eb9295034a150c138805d12e22e541d98a8914de1eac1db41ed870a0c6c19183a7252a2a8404d838f06420c24104901723ea1694135840e81370e1418d832106460e4c13983a725fe4a5404b809b258a08240f64273863609cc02e808a86130d34190846c859f068432982ce860f3ed4817835f204d0be6062833085e3113c856406189960182150c2a11476361453142d9808a07940a891f504fe075215dc023211104060808c56854f55c400b868e850708940ec88e08503347c5e98425085e348a001c0030b09099e001857684b3000c251420d80060a020d5c00324e10656001956c820b000c082417d800621f20bcc00327a905be00193548217000c38340fd8006065207dc0030d9903e6001870881eb000c33e40b380062032056c0031011025600187c680b735ec84540578c420d2a006c4f521dd0016273823909a9000e0018094800310cc3d086f30dae000449d4003801a0014001815b1b95000e002800307be00f4249848f28460cfa001c005000602b402d84371dee011c19495711bca0fc426f4005800600141d4847d1c8d00160028057015a016c1fa80451b59015e0028003015a016c724805701f603d40de839101660f0c16c868f27ba111c20882a681670e1c257950a80af001402d80f91b8e00c473080fd08b20fb4059805681fb03f40188e610706001416c8e5706c2183207ec0fd0062398207ec0031c92542c0028495091e042c07e84af07560f5c02b83571a7d042e0018e490926123c1bb83111c960d5c6a940b38eda1dc419d4005800600147248323016503e600183231c9102ce00280031c9202cc1908e5c816700146e382bb1ca20f1c05980f902c6391207cc05b17a21d643c7810b04ce3902059c493091e0f1c0598432800b001404ac0951d3902ce24884930f321e7c3c7875f02de0e8204ac00306423a12002c005001b000c1918e84800b372c26e8493091e00dc00282f70ebe1e7c219816300b609cc73d4005815a0f0c045400380063a74006940d0d7a1f3427a8095000a016c0598e51237a05f2059c00d281a1af43e6876b0f3e13d404a80b301f246f472240f9815a124c2478e7b1cb218a474b83d7086102ce02d82731c710256006800307be0a0c74e400d801a39fa001c0031d42088405640038656000a02bc0ad1c96015c72b4003801a001402d80030786025477f8de107ea0be4723409587860014270809506c20bc43ac86bd06de172a04ac3c3000a016c04a82bb05ee1d6435e856f1bde0fb46fa409580b60fec1fa8f3a8007016c273800d000a02b40018eff1bc2170c2b787690eea02cc78180571df6025475d80d9280502ce00680ad000a3bfc20c83db06b6391c77d8e6b00b6139c72f844b0356500a001c005000603e46f780b307ae0d842b840f9800613842b28005060602b402d80370ade1af43ac880b05ee0d8407c81d102f23c9479d9281013a39ac2248e5125fe06ac0228391110e2c420bcc0f90a0a07442b786bd0eb2016c27380ad0b861354940817900ae3964106417980b6170c0e880ad1e52395c04e855d008a496472f92ff076a113407d817881f300dc2b786bd0eb20bdc3b786d7015a016c12c9281060e015c07c43078ade1af43ac92810ede1b5c02d820d1d5a09cc2ba8ee884b315bc35e87590ede1b5c002805b1d624a042ba8e5102fb09cc77540f99cae3acc1398575082902ce0568def1bea015c6f44003892a124c27083570676000c86983090eb24a6a006c32900b613bc00280ad23c646b41e183f11ca20be46f74005800a016c00683c3079602cc0be810b01f10036002800d0f2247640be82591c8e0be46f0940d06563c1a12cc00d0f2247641938329077905f63c891d9000a016c8f1940d07a23c1a006c005092a124424994f70216) (ReplayFast.packedGroup 6 0x2de00f850503ea00bc27381d1021a170c10d80b6821b19a41e180171e9900be00f8505005e07d2034d161023a09da017c3c32042005c01781c51e9a45848a383e2805f034c0de8327235d00160e8819f03324744034802f000a04340a494e5107a0adc11281190532068c1938117235d04660cc8005005e47440d284bb0292067c0cc82b7021a0464030800523a200bc0eb815302e6144c13b825104364b0c84481a1206607cc42f81f1198507ce6548cd516d2213c68e41f190be092450241a1935a2c1c56d941d15f105ce810832704ee507c2e7916082a7052441e91d1052905261498005005e474413b406180d2018208cc005005e01a48e885050a820462086c005005e01a48e88505021a046654e81f2821b0014017806923a206940cc810d03be09dc08c88a1283e4fec202831d2619043600291d1005e06640cf8505153a074a002c32709ce174c8e8802f00d206940cc819f03ae0744289800502a2052ca72883d056e14fc46c82990b860a542a090890226179c10d91eb0af219a40868d19160e367442f8cc2821b043492e82490d5e1d3c50289ad0d522942086c3ab1952346c66a8d1d0bf21a9c3268266800b01a400294e509ce06940cf8199056e23642f391d1033201a4002819f056e054c08b8225107a00bc33484d300624e84287400589ce067c28281d10292001408691d1033201a422f814909ce00bc28281d1034219a40b985910f4a163c2a8833f09a242220b9c4e703421a0c8e8850503a205cc24c41a1852647440d0850924fd06860ef806b211105ce03491d10a0a163c0f8908904ca01aa086c5c30d1e0fb41e084d50ab2216a002c14900d2074400281a102e6237c282863300d247440d291eb03e214fc08641a1843605ce22f829e81ff017c9754005852e068428281d1000a157c27385530472052403491d1034a03fc46c822311be14fc2a0810da9fa422207fc1d10a0a0a5c0d080050abe01a40d2830e80c314fc97591d100bd00be03481fb25d6474402f91d100d204340fd829b02e606940cc802f008a03fc018908902e6088c0118fad281e0f3a017c1d1021a01a401791d103f60a6c28281f302a24bac10988e71e8e018427284e70446328c62782bf2111018697581d100c10a6e97581d109d20124030c02f042601820fdc32703f6150414d853f021a01a48e881a503320c8415f807506490afe0e88045005e027415f85f305e2008a15fc1d1008a00bc04e839723d252fa0fdc1fb053f47440d2819901fe0a5214dd1d121110a6646f944c852b00c42874283850647aa110c2ab160d087e0969064843b2b5c57989a92ad22ba20f5c03d1e8506be0118ad715ee1b6c57741ad95ae2bdc15f8aee831f12040c74193818a03ea0c3c6ab0d4a36e20b8c27f29922592036c12d233d00e62f9803100720344324818700da13b4193831b0c7e49343138301002e126c03d9539033e305c9ee406d807203440c3806d0442064c018808904423cbc17d803901a2061c324806d0be605c45e48f1f00464b6446181db15d6208c7f841878aaa4fe435f8ec482e324cc38684c10aca09a413a954f0c7e4b645e6850b09ca3b5c75f92b527f2216c5ed40d1807200c438684c11eea0874044854b00da17cc2b282fb030e13ac48580b701a20724104817126760a5421782d0830f00c404482211e5e0bec01c870d0a9601b42f980d1068e061ca9f8ded267a0cb400e8319265e16920c3c089068e17cc99d89991bce0eb449984c11eea15940d68295030e44240b18f96835b08742b28359016e1a2c2768455053242d43148170830f0a7c10f949c81a300c404482fb044217cc03684e5064e1afc9fc855308aa072478f8330807300c428885f301a206bc63c83590aa600e419393f9011201b417d8455039209c405082b504de098c13c8043190e43fa068c031035e31e41ac85110aa600e418d93f90546022403685f30536028411082fb1e5e115403d81c9212638343d58c90814f05240d6406d80620dc4044806d0be6122c1f7943f090e1c341e183fb0982029c272884d06a1029e31f80e101120cb41c382091b92136c0f5881280db17cc110955f1eea1c34036950d086a452a036c031011208842f9848b0ab6557c24382e1228a087417d80d1014e00bc22b83ed260a3dd4797838706e211642b28277283e200442c83b30a260c8403688eb062e1a744998187293a0a7c10f8df28767022431f84be85c3154c9fe949b05c10dc601880890be606bc01c848b07d6121c260870d27f20d4674c82fb84423be214ac3930a9e2a7c5359405151e48bc54c428586ee0dc2030d4e525d608fc50586052842514a02fc5b300be0d342c583930042149414a8215000a017c142834d05f6162c1c98021064214c42928327070a0e3c14a8213042a1e4c26a806106a24bfc29885250726008426a834d0a7e204c293861110aa16021a8c3850f260e3c193834d04363eb46ee429587264b14111819b034a0d4202fc28504ee0cac193839305f6139c29f838f0b1608e401083a70a0a135410a828500be47d461042858a7e162c14a832b050a007ca728327074d0a56195858b05f60e4c01083210a621494193838f1c520e9c14a81a104d209ac3299353080a3ec2160c16901fa1d1416043ab85920b141638c9a87532a7c9d68a9a832742d47e390b10326))))) (q (q (q (ReplayFast.packedGroup 6 0x239208bc2d513c62ffc61a816b022e4f1437c873f0f46217460592c304164e6a085c18f183e0b544f18bff17de0b140d9821b17be05a415c81170df64b0c60580c50216050454d42d597de0e44616854f085e00b41c88c2d05aa2ffc06a87aa85ab153c1518c35073e189c1908b3b01722f3c71492f083d303545ff418b8316399a08bc0e1177a2fbc5ff86a501aa54ba00ec247018606cc7338753022e1ba49b04013802600740f488f682030d54080951a85a346d46268243142d0b3e9a88c4b269d0b0e504934e813f14ec29f82b5064238a41c7809e84ab1a3c12a41ab82d219340d542bfa2d218fc01642b184e202820c1cc5903050a9e23d895481db56fc076429985620ffa0dec46b179606f214bc16904b1057e0d980eb81620522035c15f00d503563f180d5057e0a6459f8a9f08ca30ac075829685331f8c06a82bf08c611ec59b829914d603ae2f882a681ab0afc3f180eb167e118c06a8b3681d70afc23d846501d630aa15fcba5166611ec60c40eb8fc603ac06acb2d14d60afc06a82a505122ca206ac9bb071e2cec06a82b6857f10e41538298856f0e0c59840eb88f6279c05887e317e6279c21c8297153e0adc075816917c50ade4f380c5055f0e0c60742a7884e00b2075c141058a06cc07d86e30df205fc0ad80ea853f0aac06a429b831e2fe214ccb35031e2cda14bcc2b031e308a14ac2070317062c97342898c1217b415793bc84cf10bc016418d831a2aca132c47b058508e6314802c815b1fb405641878d5e061a10ec3f1054d06c60d8840c822306ec144402b8056044210cc4d306d10816262885483f713748e7413182621c820f9c50d127907c605082b4836f267c0588a6a805b30040f989e517e206dc61781f1186630dc2b5802d070630320f9c1b7072230ba049c093259d07c60db838f185d06de59e8c3717c207cc619864d036e07c20f9cb3d17c205a461b86a30726279427f8c0083e330040d7c46f296506b6351881a832f15fc26641898bca17ac46c418388c208645cd41799cce4cb443b40e781ce2bc4011939525a62b5a073c02315ee01f456b8e670e9a1fb43a9878b0dd20e44a7189a901ce060c0f88af30d42219c435838315d208742be802d248629ec65380af0ad21fcc27a92550da2188c1e286628193486406440e781ce0e440c489a881cf008c57b807d08f22bac56b8e670e96119c577818f15da060c0f88af30d422bd49098d770bee2b2c0bc857d0afe2ba40738aa68313008c57b807d08b211e45758ad71cce1d4c3c5846715de060c15181f115e621a435a850d0706534c49e8ae9032e130c968832f10b5060e03e8af703e6185c1c889a903122bbc2338182831307cc0fd8aeb0bda008c57b807d15ae399c3a9878b072226a40f88af30902534c1c1819715d250749688513065e06220c1c02315ee2b5c733874d0fda1d4c38081f115e61a8457781ad035e192c2568183242202bc1ea41fb95ee01f423c802315ae07c457986a11596193425983e105a907ce57a807d15ee07c4579886710d6008c1c8838313522ba456b80c50afa1a841628e670f0e5074a2784fb0ea61d2c28b85150ace02bc3c583750fe61b3c36887c3078a17d404a41f180462b5c0f8838f15e21ac40f982a303f6149c1028af51aee377430e8315269a21fc8d98ae915de2b2c55381d70ca23802102c2a30c4d07ee0f982a3071e14ca0f9c38f15e22b5c01192030ea61ef456b838f15e21ac41c989a9037e4aea0f8c38f0a762b5c578853f0046484c9ca8b9c83a30c9c0b1c329038a008c0b191e31f7e082460041638652058a0e2c329064e18fc8f18163804608240b141bd9c162e520b1c8c3151d05262b58444826b0f7c8104117818606fc35794bb07361d2c2899219090a081207fcbad05562a02031c1950f81012607f83a6807325840ed401f826a047413780490032011400f848b0d0a0104134803929ba2ff42358330807342240318d76803f0114111801900920e0c3c9807f00320104137826904ea422400f921320824b6200fc2090a8235dc8fa8d56803301040248045003200540098c4304de09d400f81ff041215046d281170a1e088c01c814900460e0c3c9811f05da058c312818d1c0d0526104852d022e15041a082230a72369435c848b08521584167873712b500e61c883870916018200fc04504ea09bc0098019002a310c02080490242007c1c98391070e122c01c80618292088a00fc0310446082c0d183a7003e36a41c783851f5e22ec0118793130e266200fd4e50a62018400f92ea8347044c201837d02e606845968b3b049226ea0d0c47926ed05ce4e98bd504922f7a0a9c34517a905263c98428823b00c408cc3930071045e2a08068821b419c82983e12315034e3598e12806f00dc7c280331f9103468dd823f1dc502de29f82e480d30d34068402f81360cb200fd3e5097100460088b07048a2b6a002c01f29ca00141938541107a14fc1908521215a3e0c81081eb215e1fcc36b876305ee138406890b88023134c47a400587860014008802f00d204748d691ae80d3001413b402f800a40842748068802300141e1883d002e143c13b811d253246ba002c011107a0a5400f94e5078600142a09528800b004400280170b8a065c18f4011805e02dc2738505003e07d4069883d000a3be42e280110a1d) (ReplayFast.packedGroup 6 0x2a7a002c07b002601a4026808905620824289838d014e32645928a1510c20012053c08905620824289807b00260e44499804d072610bc0ed8a1512ae0012050c0a7014233e42178ad4814f099c54540a181422d8c05c8473050a4b4c50a94a0814310bc53880b908e60ddc9698a15048a2a8a03dc391002624cc026806900f62d8466f8bd519ba33449be87bb0fc202242b58871035e174c33983470a26167203dc013009a29f41c88933009a012c034401380260e44499804d0c922fcc5ea85c91659012e32681af0b9201f2009c649009a03fc087847325a60e4449985c700d209140ec80b9054601ec0448bb102a6182400980a71d9e4f9412d826b04d2237c02580a1047e079c627410f81fe0e44499804d00d21924595864d029503fe07f8649167d03fe32480ff009a01a435683910a162f8c0b48a9f02ba37cc21291f1026221ea07fc04d0f5611c460182b3057501a6026839300620464324839112660e4c03480ff029e17241c98ad1085e33da034c0690f5610bc0874119809a0e4c1c889331a6a2dc428c85c719b5043e1c8856280d30e4c5408b2301722b8a026c39100d201345f6406987220134618804d07222ce403492a70e961cfc08c8933023a2f74990820b044602a40a48bfc80d301341c88b3911822a64034811900f602241c982a3179a18240878e0d048a004c0538ecf27ca2f74128825b02d24ee446f874501421c0400a821310ee181428684d2821f01341c882a3167201a408c89330726399c3a887e102ea0e4404985a1098e1c8203ac56b01cd01a6026839117da013403483911d6e24cc1c9817506024cea034c39118610136044864900d201340ff82090a0a01d40fa8513072224cc1c983211c520a0a03ac391011207fc0f2848d07220e4c03a828f211101a61c88089142a12341588005942a0e54044820903fe078403488df021e0012034c089041201a42874119862e0e4c1c88d2d163602243248db5085a0aac04182b100eb0464044820900ea143a0a7c3931b7210bc591414b835e01f2050c38b03aa012a03dc2fb00f60284176831b02320c9c1c88ebd011207c415f407b86360c3c03d8199034a053c0a58319011222cc0bd431981420c3c021831b00f6066418b814b029e0694044817b03b222c448c8852862f0e4c01843158fa643a2187c32705da028431f82a307221a341c88df319220e44499830181aa34ba050c39101420bec016839302ea10bc1d442fb81120c9c176834681430bb41938391072618fc050803105f61a342b58df285f70bb4193863f01420c6c044839300f606640d2814f029620840bd42f992fe36bc6c442ed84e213bc18d839101120c4c17691ad1e5e126c03d85a485db0744189832701aa0e4c018831b02320e441fb82e50bda3da2172d1632212166c8b242e1825a405216dc56b01250a76104802c85072c3c140839b0671039631685e501ca0a74141424b811e4d2472641d5803e0752000c15b0001032e12580cb20450b4629f8b0a81970f8486440a580460474168822304e241844b880a50195028604480a085a30b44011811d0546088c1388de30f2632bc173822509a60b6c0fb81f908a50b6e5998be918322f644ed81b505ab05a406b42d180460b0608e8f00852735dc844428786be436a130d0d521c20d7c7e7425d84ee0a4ca0f423386ca4542118c2d1188a1ed41688cda8443107c4db420d8ad611bc6c541e9884210b452c41db96460e6c55a41c5837e06d44e441b783d6408a0bfc023014611ec08040498726505402441298d3604a20bcc60923c9038607081b714d62a5c17c8a90819b038c0bf40c98f9e1c62041cd19019a05e4583897501060322066c179149e2e5c0d98d9f019a035c01c417982f2346458382ab006219246ce41799a320e446cb8b970172367a0b7c16905824fd412c4161823a088a06bc0b104c903360b48cf08193293c68c8a5d1b3e06fc06686a519e20b6c3a9870101922e5a066ca4f0432030c52e81bf054603345cb8d9f1cce25d43a5860919e219340b4816e819b08846ce40c9857200e2041c97305460aac0188d9d240a4d3c12e82150a5500e667e80390546008c04181bf17ee0acc6a681610e9e1ce43a587530d560ab465980e7019a240a041ca2f00722fdc026c089056100e60738cfd004606ec0648d490d6200e406b92190e96020a01ccbf70432134c0648d491282008c0ed85332446240c303887f286215040e28cb3004a0a9401c804d04c1035e67e80c917ee008c0bc81d7258234e40ed89031112181c18894310a820714924833d065a052c06b8ede82f333f40bc8cb3019246cc0ed41798192352401182a5240603246a48bf70a66240c6a585411a9e08cca2e8a2e8193008c0648cb3054a4222066d2190f160e3c6a58d4d084e0a1c8d083831a7215f406684d30e2a29ec51740cd80460334118820d19c103260dd8bf700460ffc6a68d57055605841c1887f23661d2c69c80c9043105062e98838822f39dc03e410b848e34344ae8d26806330d416a89e3153606e40188c1517de2cec5ef86a5024e11e421681690c9a068494584b3005a05e410586f905462f3c5de92c30c12302c062816e806330d416a89e3006230b40e08bff035a1ee437d8b3b05722f7a018c1e916760b540188c35022e309c0858bff05aa278c61a8bdf25de)) (q (ReplayFast.packedGroup 6 0x8ec1c9403b823a0b7c01e82f706ae1d6486d90a1073a000483781f703dd00d68638079210642a487482250452103c3df80a30462063c0b782270a79003e0ea806b0622182a002c32700760b3c04680470782008c005826f04360474027822525860094033857903ee001402881a7023a003c7c6908321b2056c01a87ff0e3a1b543f9831b21a1003e01182a32392015c1ad80c9041e41fc18d957307d641e4966800f20f9032626c859b0e3a1c6438b87790f9e1c9c3eb824d049e15b40e288110ea61e2c06480c51ba60dd2064c1c5171a0d0c0b580d680af3e1c83d815b006a083c38e86d50fe60c6c86540518782047410f902f09b2166c8e4901b041e1c643e7831b1cd24092002c2cf009e089404683c1004609bc10d811d127e001410f9031205e166c8e4901b0c42083c064851e800b0f04011811d034e04741c8826f0016008c1e082cf013200ec02791b9004a1a2c49f91ad097a015c22c821b0d22014403381df03ae4b0c17780a90546044c06780df000a04340938ad116460b54571410d96ba2dc4540885f1759037e089859b06da1e0c3b387030eaa200c92e80df16ea2dcc2ec866681bf049ca568184819f020c2cd836d07da1e0c3818755030a497406f405788aa060c1df806d075e033c0414051808e401449f8638809f002c159803b0202008c00580a90546013c22c80a3055a08c41cd811307660eac0a48169027e099412c8c5b01860bea027c03b07260f040548023023a028c0bf806d0d3e040411881130c42133a01dc2cf01320f04011800b023a14fc13994b1016e305c24381c900da09c408e81cd06360b3c04c83c1023a002c29f94b1182e0724243821b012e4b142cc8329104a0ab40e381d302e213cc204851b0f9a1af47c493e72199002e01d83270436002c02b83b5258608941be811d04e2008c0bd826f00a20754201848111924fb40278079a1d2431c84190d91e6e11da02bc17b071e09c402e848a80a30474086804f8ad600c201dc00b004e09bc1cf804f04e2026c018811d0636072c01881eb2b4e032c01d90e500ae431a01dc0cb0062008c2cd81670ad6069c1238bc11832027401d896b0969013e005817b004e013c018802308b202a41be81730ad61a8432694590cc9013e08e8385071e0cb4167809907820e840ea400b804e09bc1cf8f7f203a002c1389099064e422c0279069051a1174843404fa1163dfc029827121320f3423b400b804e3dfc137901d006a086c839817b0152425400580472ae642640ad85dd0fa60a2c8349087243e4232005cf7f21160f7c845811d212e425426c85491cde11645e887630dae1d6438b815b087624ec03c800b009e01440d98297042105ee0bd802704de0c0406a8f7f036a4072180d09302f70474011817b04e20c041e0832700da033c0188273005a1884871430184e2008c137840712e22ccc18081b305462f645f482d518310cd687090df21c63e2419a90c282f703540114005800a05ea0e2c005038908c60028230881f00149ce42cf800a54f20bfc00502fd01ae002806a804300841674173800a05ca0d1c0050345034e00280d286a700141a94363800a0d8a12fc02104bd044e0028112870300141c0440d800a13f20bbc02102ed0406002810086fb00141be40db800a036a200c021082d0bfe00282fe82cf00140b343fd800a52fa102c02104090a8600282a083e700840f943ef800a53f218fc005063d0fb600289c48147001405143e3800a197a1f0c0052085085e002821687b700144e84189800a06221b9c00506e50f66010896e87af008448643d5804225621e8c00510750f3e00292fe87930014a6643c5800a50421e0c0052a250d260108348877b008447d43b7800a529a1dac00517790ece0028a00875b001452e43a7800a28321cfc00528290e6e0028e06872f0014690439580424ea21c9c00518b90e4600293a08177001405d41c7800a071a1c6c00513590e2e00289b4870f00144f54377800a27721b8c005139d0da600289d686cb00144dd4359800a27521aac005142d0d460028a18869b00145084347800a274a1a2c00513490d0600289f6867f00144de433d800a27a2197c00513fd0c9600289ee864300144f6431d800a27e218cc00513e10c5e00289aa861f00144dc4301800a276a17dc005144d0bb600289e0857f00144cf42bb800a27d2158c00513410a3e00289fc850700144d94267800a26ba12dc0051345091600289b6847f00144f34221800a27220fac005133907c600289be83d300144e541e7800a299a0f2c00513f5078600289a683b7001450d41d9800a26c20eac005072d00860028020836b056c0734013802600e20ccd4c118b5012e163804a831329240f48188831725f41b38e92831308844d6417b936a049c4e44179a2d611520a9c6070a820acc41c897b034a06220a7c11d279503960a7850501c9053e0bc85fc8263016c845843d120e43ba08dc11d277d04660da84ad03160d7c98e410f8b161bbc013808711cd03fe08e8da081fb144c151862923f200b2075c42d01cd029e058872e8143046c84a851b0faa1d8417b908a811305a4132407b81d6008a034c2a3023a088c92e820b2649013615c8022809705a407e401b925e006a009c0e7024e01f2002c391126600140268069002601ec02580a0800b004c026800504ce) (q (ReplayFast.packedGroup 6 0x32940a382c90a82076c011832d070601bc67d80e7018a06e407886e301f616b403e400381ce000c01c808f0169000e001805323e20e647148303070633ec03e81db031e34046848b6f0f521e2453d8032811f000c029808f051200e2047c00301ce01f40d88151024e3b3c668825128a23422001c053000600ce1c78d04800701f45f2805301b6014c68380ab194a17e42cc85011a12023c629857f0592014c325800301661b9c019849c815734040c780eb0071023e029838f011e341465281db01ca03d4680838319f64b443c6807d0067076c06282c9123a248401181b102d6490c07780f9032a00cc055814501bd03d60738053031e00e45f2842d01b6341a072cbe5044a03946808f2b00a6063c03e80391a1211e40a98cd11a0e3a3ca7040e580c601f40ed81b119f6031408e8ca5059210e4684812f0c96039c668813f02dd036e2a0827a816b10b4683408f81ce01f40d886e3194a0b2402981db027e0e0c67d80c50b5a03ea031c38300a7014c681854d1a0e039c21580670071014e2d58be50a82039c0298c531a06509c2158607007200ac2c982f503aa4b0c2f682fd003e0c4417391e880a7076c68181c100460b2c06180e700c61bac02980f102ae03e2031cd0303b634143e082f32561014e681802303b6248448e8d050afe030c35681c10e4a1bac91f881501b603c404780530066342403187b70fba4df49bc86df02da02d2031cd0301ce076c682842b0072509c2d5860700c61e143d18a7b19f60c44a2f939707320b3403e406380fa039c18181db0186340c68286ad038216aca13842b0c0e38a401c9397194a34047cf816b00c5037e0a182ea807711cc95887b90fda1bec3db873f0f821a8c16393c9277205a4995864d0b1202ac33185bb027600ec07d80c1049503662328118814f06cc05340b7823a02da06bc0190791034e08e90a8819f0474a5840c9823a132204ec4bd0409023616c91b281130fa42ef408589160fec1fc805c80f706040c8881680d33efc01640678d66047429d83d70b69019632680f480a33dbc19482e0809b0064032806902d201341b881b31766019c011855701ad01360328069009a01ec1218bf2809b05a4326807b03660064016869f048e00c40618243151a10bc1b1838917ce160c0be8bc500a21be40264051803200b434f873f00f24ee42fb825107a6014203dc019005a06a4176842f057d01e632682cb0e7e0254115932080d32c9c596824306c9019e5f98bc1048608fa032cbd51762090c1a3405190da0dda00cc30900320ed2027c11d0bb5006600c830906fa00c40b9800102260144034807b06b1006600c91a300ce013c35a843f00ca1002027c04f0bda0c2420183c50856015c616406780324932027c63f0033013c10d801904d64b0c069888b194604a411e4057ab460bb2027c11306120df400c803100a2013c1058160809f0c240b981690c9a0f1412882bd0e8a1cfc380874b0b1221dc201804f06b20bb4408828907b5013e184817300f600c200cc01904ee139c2f280e501b2163200cc275009e086c1c880191946400a027c11d04ea088c105801902420c2402781a30266328c48a404f84ea088c109801903da013a028c36504922cb2027d4e50446085479f804f038e1ad40f9404fa9ca0b7444583d50c06512a01dc2cb018603e201ac3610071005611b88d8801736440db40018002002c137801503fa07e401a8271203a422c84c8f7f20d22c4c23b4035864e0056000826f04c609c400a9095022a1d9200ac329001f407484a8f7f210e1f4c84c400586364232000c035001e000401f8015000a002c137821b073e098c138803b09f2080a01dc11d056602dc1f792c3044a008c0fc830b298a00ec863807927d100ee01d90bf1eb241dc389906c807704741ab81ef023a4fa486d845d214100d6000803f000a002c137821b04c609c401d400f800200fc0028023001609bc10d80a9023a0a8c089826304e20acc156803b016e00d410181d7001e0cb4181804f021a28a4028805716e609240f440578756015c5b08b7516aa2d9c32685f9234215f439e80b280af217c12481f080a329dc539956903e9013e028804f00ae019c0a48ae705fe55a4580406795920d14ab48acc80af2b445718089164501461f080511a66022467b405182923374676956906a1013e027805100ae326c0a48cac80af099421681691942063c64f4051999a32c417f956906a5013e8d0885f0e761c043c5842d009e05a40c2845908f6101c68e404f869a336c53d8cd2801f003c1014035823a02dc0fc83830226008c151804f073605fc08080a3072608c401a869f085a05a497983ad04ca063c0cc810b05f5013e11d823d034a1a4449a403b856600ec29f83fd2586075201dc2ad0406003c206848b037a40ac7c490e321861174852400fa58624a2000c0bb013a025c002800b04de0e441cf811d056600041388263055a259413f81c7016e0fbc03381f9023a13c4012800f03c61a4434585d1094a0f6420e83ba806b040405181490461003e08e806711b207e4278400180160acc05d809d000a008c137811d2402000405b82710109000601180bb013a0474002920108b209bc9f6840900160acc04b808d0436098c13882ad04a6044c1d5800f093e1294065827f027200d48e4803b00023e141bf837b12c6) (ReplayFast.packedGroup 6 0x42e2015c06f00ca0f1c01583c3008236b485940db89c2067206bc00502c5033600280e680971c040b480cd00950036006810c81a3003411840cf801a103a018c00d006103260068186817700341d44011801a004205bc00d020102d60068174815700340b340a9801a0fba051c00d0145028600680f2813f003406b409b801a0f1204cc00d0765023e00683ac811b00341cd408b801a0e5a042c00d0725020e006838a80e700341aa406d801a316a035c00d156101a60068c7680cf00345904063801a3222030c00d05f5017e006822080bb0034561405b801a325202ac00d03cd014e00681e480a30034626404f801a323a024c00d169d011e0068c40808b00344784043801a23b201fc00d18d500de0068c96802f0034646400580aa00fc19380371f860d7c00b803f23b6010c84c822f0009010e0e7908e802f478c80e803f2ae6005c193803700863f0c1af90910a5e423a021c00d09de00fc1fb83cb010615ac18d908d07960e64205825f1b1900dea008036807f0c9c84a831b211a00fc01b8047065255c41f883c323c63dfc849901d21220424aa183a508161dac22d86c7074500fe7e18367212500de00083290c7e3efc14e4035801a0752014ca610c7d0096052807e801b00a404f8029023600343599070801b0094014800d056a010c1c7800d1841009601b8035004a0b0201bc033004600a41518025001a039c0dd816104160b4c3a5873f272100a601b81d1004600a401a800d0a4604742cc8f83220e440c886854711a900de01a8037007e009408e8fad064e003408d80cf00e60134449801900c6308201fc11d004a01840c59164806f00dc28980ff001a08e401bc037006a0094006811d0b3200fc193812d1fa244cc0748380807f0094006811d05c201b403f4037806a04740128029023e0c9c08d8025006a00a408e811f064e3dbc00680fc806b0e14012804e805f11c4076402b826a0192012c02500530034013402580020c240068025009200bc012c025001a011c014804d0b16017c1c78dfd02363084015839501a23dc2014c025064e033c167809907820744177800d023a166401683811f7e05e48f188c3070a0382012c00d004a00a402393f72ae201a2014ce6d01160e44012800d023a00d44098a930052518c4118254806b440c886902122120f9401a4025801a0134012805f01360cea012c00d009a017c006804d0b1637f405d838f0e42011c08e848b06690036012800d071e122c0de8037023a36941898df924020cc201bc00100490036006803704de369201bc02500020e3c012830901520e44087803705020dcc17c881f067100de0128309001a0ca41c7811d008a071c01b853f22b237e4100809b261a0d240bb9269240100de0118293011a3772006c037007e0f0c01280510a7e16641c2838f01360ca402d800d004a0c240548051211240740ae8629164a2c7457f8a83270a0912006c0a103ee003201fc0250002047429f80370652008c0128309016e00fc0678201038e190c6fc8391063e026402985ff2401014e22b83b102f2097201bc02500023692012c38500d6019c02e803700a6162c08e8599004a088c10a834f00fe425c84581c3211d01ae02e811d0446008c1c2894680cf021c1c2805d0a7e014c2c5838f019e047411182f50f26141c8a281c90852424a02ec31306360172031c487126e067c60b405d8652047402e8223070a1e4c011826f04e2018c08e805100a6122418380670c6a0a1c7ea40679eca0d7c7c3406380a61224028811d1f1a40bc31a90e880bb014402a8053044a16641c2908d1f86136473487cd0e2e13d472680630f2641ca02ac11d212d014e08e8053212e01ac029805d00aa014427a908d0a7e04aa02ac05109b20214033805300ba0e3c29f811b0b32146c18d87cd0faa1af436a80631ece3f74aa18055061a3f8449d8409043a3edc29b83f312b5018e26c851b0faa1b543e690d30d7a423c8468f7f00c601541869543087224ec2049091203a0fcc1dc400d89ee0032042c11d0e3d01ce8868fd906be441a035c05d1b49014e029806780ba0b42030c459031625f41ae915e80a70e1408e82230f26018429f805300460c6c1c7811b00d6047413040618a7e014c1c7811b019e11640e481bd054204dc1bc833880a724b4029405d823a0e3c0338223029e01841c2832306521e4c03f8ddd1c520a4c0fb805c80c304741c78067029e14fc08d838506460ca4030806b8916121c9cb8281150e0dca033c323071e0474111806706523c4c714892d21fa3b42033c6830a7e033c5a485870eee0c8c1c7832900ce38fc0354067871e04741118f130d0614fc0678b4900fe38fc02ec53f023601442cc89031bba0f0c02e841307ea04c2029c0c900ce12240a7853f06523c6441284ef01ed01461c280ab009e036c05a80230a7e04740558fd106360e3c0478053025a01448c7848b010a0fac03940db811e000429f811d016a008c1c2804f05c102d629f909481570004047cda50a7e023c08e8385034e37e42ed408f8a7e008c84a406d80be0132032d0ad06523e0a031c35f0521014e0968fd100da0d748cb403397ca000e0198003182100ce029838f1a0a000c67f8299194a180416481db00660c0c668806319f615f453d87891a12140403240338a8200cc15981628067014c0018cff0532)))) (q (q (ReplayFast.packedGroup 6 0x6c004802d015a0aac0dd80311bee1d343f6823f06d20354ab38346803700240568017005a00c400d8c03053e0aba00dc009015a005c016802f00620ba43a887e104921abc98a842d007200dc5fa857d06de006c5fd8427053500de1c18016805f00c403e829f056d006e3a687ed0e960b1432580c50fed005e0568031002e006c1b481171805006e00b8009015a035400d82ab013e4b4a00dc0d50f5602b200bc11d006202d402b9096801302b404d8075037e2a7c01880bb01ce0354049400380120104001832100da317c5a1815f005d0026004804300e900260048c6f001200dc19780170036326414f809c806f002400d80448013006c004803b18d2006c004803b063a00dc00b403b8376005c35782c5007609240238049040e4c54233816b052a12b43a9874b11960b8c04880af0dd2235c07180728093006c5a8803b002e01f414f80b2808f011c01d804b009201340c784271695013600b838318ce0a7c639404b802e00ec98a8c67008e063c01d8017262a012c2138c648097006c6364047802e00ec00d8219008e4c542168c6c808f011c10c404980362d42023c01b085a2d4201dc01b051e00ec21682188077006c147804700760cfc06c8324808f02dc00b80230ad6006c14782ab08f63a34325803b884e00ea022c0091925010e04b8016807f01c4653403b8576063c1a0401b8082150400b86af0086086400d832f02820cfc01781690c9a3b7403a401b802e1abc12494bb0e9e1bdc0df80430082150400d8299007e30ec04b8013054a04fc0b282b3107209d441b401b803600ec63440438036005c3578043064a008c63494bb00820a6461d88db11ae0c946378617002e025c1c182a501d63182021c017008200ec14c803f065e0cfc19e847b008a0d042408042808b005c97b83830631010e2a0811d00ea0a9415982e4807f005c357824929761d443f0803f16a60f9c059403f802e1abc12494bb0ea61ba498a80a7013900ee00b8c93063a00de98a8b4c802f00dc024806b0076011c15280170172013a00bc03f00d600ec02382a5254e1d2c09f8053037e0b1402082b300b610b410c8017084e018a00bc053031e0e0c00b806902d6064a01fc06b0076011c15292a70ea604fc02981bf01be014c0ad804b00a100ee0358053008200ec03794dd00b604443a98701005e0ae401f403b8036013c0358041055a010406f82ab07fe016a00dc01b0146317c5a9885118dd006e017801b00a6010c022804c803752ac017801b00ee233c4698b4300762a9203bc64d1cee052a00dd4ab005e19340d783248013006c004404da64e0122017cc51168231140288387262a311a004c0091931006e0268009801203bc147400980122d442178a6c8013002401f8009008239dc00140098012006c1248085085e2a92004c0090037016c217806a80131a8c01793830012030405f80b1270a11cc03d81c1035a1ee43be856b041a20c400d836d06d619cc2bd847707d21d643b1834b21a61e3c36b85d5068601dc21383051f4103be217807481670e0c5a3409d870631ea04bcab5016629b2039d24307063182026c42f15690106026811d212e00c45e0856b176900d6195807301de09d465193bd008216dc13a85410032185c1938269013a3fc424b83d1079e00d404b8ee0808301cc0778541003214a429a811d07aa03c4111804104d208540a6899a80e7150400c811d00e6425a078c5410032047484b80f100e701cc05d40f187aa047400f82751116328c10b40ef803e150400c85290a6a047434486910c0618241de899b042e0106111926d008101ce2a0801911850086161802080c3049c0d0405f844a378a02ac05f00e60154ad4806081db03a403a405d80ea2ae4124805c81d701c4a0e40e58156425a041c6a10ad611ec041402f838200ba071c0e301f6055408181dc815b00c45f9835917aa2f940af8b2c807705a4350847300750256138826f04c6439c816845d214d020e15387e5100a4b6a03ac30f01ce020c2b5809500ea07640fa81e101b24bdc04680eb062d025603a81d903ea119c187407581060c3c04a82b103ea078403a8eb8812b0c3c07380e50506047404a818f015a0d1204ac0e701ca0a0c04a8481068a0474056c1f5071a020c23a88050e021a842b5847b28ee082c0f085e1096d0256133811d03ea039c23d80830ad6039414186a107063d4c18b857d015a0e341a2864d08ea51dc3fe8803041602543f085f70c02168c122825b0caa0062056c08301ca0a0c073856b03ea11ec1c183170afa04747a981e102264b3c04d80ad048a534c0cd82b3048102b60fa80e708f6020c35085f7068a1934056956681d7020c35081f52586082ca3b834481cb52ac0fa85c90689031630c809481674c540734071818a15f43578249037e0b143a9874b0ea21ba43c587e124860dd4a6d807109ea15a42b382350a3a191c3e680950d7a17ec186403b8076048c43d403ba5621ee437d81c100760494945407f8c9a0b1c059807f0e8e09f49dc40df80563e0a03fc1b3035501962be8bf48083001403f4033827a00ca01ec939158e218a015c06f00ca0104810803d0056047485c84e105ee1d6c3e79089065642dc191859b094d01060378065008200ac08e8323065642bc85b84f501c2037c0fd40e185de11a41e882f081bf166c8444041823a) (ReplayFast.packedGroup 5 0x36002832704e20024131800703f200060278001004a008a003d08b21324074843845d1efd0016002800f000a004c313800d000e047401091792afe0024a6e80290bca09ac01f8015002e00646fc848b1e1e008a00cc005001253740438081005a003200bd01d004e421a00ac113023a088c105801500be3c0419b804900ae014c03180610095004e003800514c209c415980190026005a003c005000e003e1378968800f001400386270c7e0024a6e80872ae1001e53082710566098c00c800e800b0014151802b0062001c02480450552108c026826d003747d402a4007800a4254018862900560a8c00681d700120824037801f000e36b46c39091210e006c13c91f504ae062456e872d0f9e065c28f401b85460072003c005054600c484a86290786035c845827504d2426484385bb000e3b2413c801a8063001401582a3001208240378031009201140ae8629205900c6151800d03ae425480e862902ba2b940338197048900ae002800900a200ba013c1070666422a002c11d000a0082006c201001100161378271000a003400080a4801b0004194811d04c6001401b802b001a00e47c6401780764312006c005001a0474111820b1faa439c2cd8017065203a47c7400d823a088c10580050046009c19482ad04c6080c01b81d70056166c00b80b1001900ae7c58f3d01d9009e013809f0136188479e4005a11209bc002909504e2004e84c86211b850016015800504de004c80e402ba11209bc84a83c3203a00c41bd906909ee00ac13890988057188422085bb005500c608e9097212a13647bf83c302b603348459279020e00ae1319086804300ac84490b9216e0824018401d844a0072001c0210005005600a800280c70894068405b844a033a02bc225016d015611280a880a708940514051a40a000a027d365000501361128098809708940474049844a0232023c22501150116112808480872364001404181ba000a019c1df00050076015800301420e9c2df803d003a00ca01fc0d3218e0674817403b812a3e2a01bc0371ec900e60698315205d00de7da8fd51f8a1f4c7e840318b3600c2017c01b1aed009608e82230f260092016c11d0802468c92685cd042a085c111401b82260f8c01e85bf050a0524050401785460152004c02d0036006400480ad037600c496e8753002e2cfc01b8c02802f02b400481bb00360064016803900fa005c30b81bb007222d4018838300ca00ba01cc03101aa0b6a01bc0d512a900be0188083117206ec96e8383007e2fd2016c01b023a0064072401b803608fc00480ad005a0aac0dd802f10221d343f6803106d202ac06a83b6805f)) (q (ReplayFast.packedGroup 3 0x4741e185e7008602f4020800d0b7e028401e828500b21a842be807e801b408485c90ad020a342a005c00500020c9c00581ff04ee148406580110092101401993fa8017148404d400780020014193811d000e09ac8439089212e422c06d901c800f0014193800b000242247bf908b213240740ac8089198e11da000c005065609bc0028271064e00242a081f904c6001c006805b0001003608e8005064e09c40048263000e0ab41d58113019615040fc82a3080e1164006804500a60124026805700c604fc2fc800f0d3e1934217807902de011c37c87fd045a031c061848126562624119906c801f032416b80790e95) (q (ReplayFast.packedGroup 2 0x9a400080350036000a006c001000e002c0028327023a42b407080228017001c13a8007000a0004193811d04a642247bf908b2132189475783dd0ebe1f6c9ef8269210d001e0028001006a0c9c003800b09ce148404d8049031a07fc019805d001a500c20d8010801b17e403a8113000a139c0008035064e) (ReplayFast.packedGroup 0 0x14195800d000a000401a802f001600140048539000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31691 : (runProg 6 (evenMask 217) (s31691,get4 s31691 0) p31691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h44 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31691 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,Z7001,(R u1 Z3 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4827 u96 96),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2184 u108 108),(R (R Z5283 u20 20) u102 102),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3037 63),Z6024,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u100 Z177 100),(R (R Z4122 u20 20) u78 78),(R (R Z7199 u18 18) u82 82),(R u100 Z177 100)⟩,⟨Z1355,(R (R Z4918 u76 76) u78 78),Z1355,Z1355⟩,⟨Z2375,Z5492,Z2375,Z2375⟩,⟨(R u127 Z3249 127),(R (R Z6196 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z406,(R Z4436 u102 102),(R Z7499 u88 88),Z406⟩,⟨(R Z1763 u102 102),(R (R Z5035 u76 76) u126 126),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2622 113),(R (R Z5720 u96 96) u102 102),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3456,Z6548,Z3456,Z3456⟩⟩,⟨⟨Z693,Z4688,Z7758,Z693⟩,⟨Z2029,(R (R Z5162 u78 78) u102 102),Z2029,Z2029⟩,⟨(R u63 Z2824 63),(R Z5836 u126 126),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3677,(R (R Z6751 u18 18) u82 82),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3980 u78 78),(R (R Z7041 u18 18) u82 82),(R u65 Z26 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z4853 u96 96),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R u44 Z2246 44),(R Z5301 u20 20),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u44 Z3085 44),Z6070,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4174 u78 78),(R (R Z7219 u18 18) u82 82),(R u65 Z233 65)⟩,⟨Z1393,(R Z4953 u76 76),Z1393,Z1393⟩,⟨(R Z2478 u40 40),(R Z5593 u93 93),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3266 63),(R (R Z6227 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z459,(R (R Z4519 u96 96) u102 102),(R Z7540 u88 88),Z459⟩,⟨(R u104 (R u100 Z1850 100) 104),(R Z5054 u76 76),(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z5740 u96 96),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3536,Z6600,Z3536,Z3536⟩⟩,⟨⟨(R u79 Z748 79),(R Z4736 u76 76),Z7852,(R u79 Z748 79)⟩,⟨Z2104,(R (R Z5182 u78 78) u126 126),Z2104,Z2104⟩,⟨(R Z2882 u40 40),Z5853,(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3732,Z6812,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4034,Z7097,(R u65 Z63 65)⟩,⟨(R Z1180 u88 88),Z4879,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2319,Z5440,Z2319,Z2319⟩,⟨(R Z3122 u108 108),Z6119,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4238 u20 20),(R (R Z7251 u18 18) u82 82),(R u15 Z305 15)⟩,⟨(R Z1471 u30 30),(R Z4987 u76 76),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2529 113),Z5634,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3320,Z6326,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z519 15),(R Z4594 u102 102),Z7604,(R u15 Z519 15)⟩,⟨Z1896,(R (R Z5090 u78 78) u93 93),Z1896,Z1896⟩,⟨(R u100 Z2693 100),(R Z5793 u102 102),(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3591,Z6663,Z3591,Z3591⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4757 u78 78) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2135,(R (R Z5221 u20 20) u126 126),Z2135,Z2135⟩,⟨(R u113 Z2943 113),Z5955,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3764,Z6900,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4077 u76 76) u96 96),Z7162,(R u65 Z117 65)⟩,⟨(R Z1287 u93 93),Z4899,(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨Z2353,(R Z5473 u102 102),Z2353,Z2353⟩,⟨(R Z3199 u30 30),Z6163,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z353,Z4344,(R (R Z7288 u18 18) u82 82),Z353⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5008 u76 76) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),(R (R Z5673 u93 93) u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3380,Z6436,Z3380,Z3380⟩⟩,⟨⟨(R u44 Z584 44),Z4636,Z7677,(R u44 Z584 44)⟩,⟨Z1941,(R (R (R Z5127 u78 78) u93 93) u96 96),Z1941,Z1941⟩,⟨(R u113 Z2745 113),(R Z5811 u102 102),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3639,Z6712,Z3639,Z3639⟩⟩,⟨⟨Z949,(R Z4780 u20 20),Z949,Z949⟩,⟨(R u44 Z2152 44),(R (R Z5256 u20 20) u93 93),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R Z2991 u26 26),Z5991,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3829,(R Z6953 u88 88),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3880,Z7013,(R u1 Z7 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z4834,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2189,(R Z5288 u20 20),Z2189,Z2189⟩,⟨(R u127 Z3051 127),Z6031,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z4146 u78 78) u96 96),(R (R (R Z7203 u18 18) u82 82) u88 88),(R u100 Z186 100)⟩,⟨Z1366,(R (R Z4924 u20 20) u76 76),Z1366,Z1366⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z5496,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u127 Z3253 127),(R (R Z6202 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4460,(R Z7508 u88 88),(R u1 Z415 1)⟩,⟨(R Z1787 u36 36),(R Z5040 u76 76),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2633 113),(R (R (R Z5724 u96 96) u102 102) u126 126),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3463,Z6560,Z3463,Z3463⟩⟩,⟨⟨(R Z697 u30 30),Z4704,Z7766,(R Z697 u30 30)⟩,⟨(R u104 Z2064 104),(R Z5166 u78 78),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z2840 127),Z5840,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3684,(R (R Z6760 u18 18) u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3998,(R (R Z7047 u18 18) u82 82),(R u65 Z30 65)⟩,⟨Z1132,(R Z4857 u96 96),Z1132,Z1132⟩,⟨(R u44 Z2254 44),(R Z5305 u20 20),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u44 Z3091 44),Z6088,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z247,(R Z4184 u78 78),(R (R Z7225 u18 18) u82 82),Z247⟩,⟨Z1404,(R Z4958 u76 76),Z1404,Z1404⟩,⟨(R u49 Z2509 49),(R Z5601 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3270 63),(R (R Z6232 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z481,(R Z4536 u96 96),(R Z7545 u88 88),Z481⟩,⟨(R u104 (R u100 Z1857 100) 104),(R (R Z5060 u20 20) u78 78),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u100 Z2681 100),(R Z5745 u96 96),(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3550,Z6615,Z3550,Z3550⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4742 u76 76) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2109,(R Z5188 u78 78),Z2109,Z2109⟩,⟨(R u104 Z2888 104),Z5858,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3738,Z6846,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4042,Z7114,(R u65 Z70 65)⟩,⟨Z1202,Z4883,Z1202,Z1202⟩,⟨Z2329,(R Z5447 u93 93),Z2329,Z2329⟩,⟨(R u63 Z3126 63),Z6135,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4318,(R (R Z7256 u18 18) u82 82),(R u15 Z315 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z4991 u76 76) u93 93) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),Z5648,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,(R Z6356 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z550 79),(R Z4606 u102 102),Z7619,(R u79 Z550 79)⟩,⟨Z1917,(R Z5095 u78 78),Z1917,Z1917⟩,⟨(R u49 Z2707 49),(R Z5798 u102 102),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3613,Z6670,Z3613,Z3613⟩⟩,⟨⟨Z811,(R Z4765 u78 78),Z811,Z811⟩,⟨(R u44 Z2139 44),(R Z5239 u20 20),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u113 Z2953 113),(R (R Z5962 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3773,(R (R Z6907 u18 18) u82 82),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4086 u76 76) u102 102),(R (R (R Z7174 u18 18) u82 82) u88 88),(R u65 Z128 65)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z4903 u126 126),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2359,(R Z5477 u102 102),Z2359,Z2359⟩,⟨(R Z3203 u30 30),(R (R Z6170 u18 18) u82 82),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z365,Z4354,(R (R Z7292 u18 18) u82 82),Z365⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5021 u76 76) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2570 113),(R (R Z5678 u93 93) u102 102),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,Z6463,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z621 15),(R Z4646 u126 126),Z7685,(R u15 Z621 15)⟩,⟨(R Z1946 u40 40),(R (R Z5141 u78 78) u96 96),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2764,(R (R Z5815 u102 102) u126 126),Z2764,Z2764⟩,⟨Z3645,Z6719,Z3645,Z3645⟩⟩,⟨⟨Z960,Z4800,Z960,Z960⟩,⟨Z2156,(R (R Z5261 u20 20) u96 96),Z2156,Z2156⟩,⟨Z3005,Z5999,Z3005,Z3005⟩,⟨Z3842,(R Z6958 u88 88),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,Z7031,(R u1 Z18 1)⟩,⟨(R Z1048 u22 22),(R (R Z4838 u93 93) u96 96),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2230,(R Z5292 u20 20),Z2230,Z2230⟩,⟨(R u127 Z3062 127),(R (R Z6036 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4155 u78 78) u102 102),(R (R (R Z7209 u18 18) u82 82) u88 88),(R u1 Z201 1)⟩,⟨Z1376,(R (R Z4929 u20 20) u76 76),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5504,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z6211 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4472 u93 93) u96 96),(R Z7523 u88 88),(R u65 Z440 65)⟩,⟨(R u100 Z1796 100),(R Z5045 u76 76),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2645,(R (R Z5731 u96 96) u126 126),Z2645,Z2645⟩,⟨Z3498,Z6571,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z732 15),Z4716,Z7806,(R u15 Z732 15)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R (R Z5171 u78 78) u126 126),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u127 Z2849 127),Z5844,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3699,(R Z6794 u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z35,(R Z4008 u96 96),(R (R Z7052 u18 18) u82 82),Z35⟩,⟨Z1153,(R Z4870 u102 102),Z1153,Z1153⟩,⟨(R u44 (R Z2263 u36 36) 44),(R (R Z5309 u20 20) u126 126),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨Z3106,Z6095,Z3106,Z3106⟩⟩,⟨⟨Z262,(R Z4202 u20 20),(R (R Z7230 u18 18) u82 82),Z262⟩,⟨Z1429,(R Z4963 u76 76),Z1429,Z1429⟩,⟨(R u49 Z2515 49),(R (R Z5607 u96 96) u126 126),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3274 63),Z6271,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4544 u96 96),(R Z7563 u88 88),(R Z485 u26 26)⟩,⟨Z1873,(R (R Z5065 u20 20) u78 78),Z1873,Z1873⟩,⟨(R u100 Z2685 100),(R (R Z5749 u96 96) u126 126),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3560,Z6622,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z759 15),(R Z4746 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2115,(R (R Z5210 u20 20) u93 93),Z2115,Z2115⟩,⟨(R u104 Z2899 104),Z5864,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3745,Z6881,Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4052 u76 76) u78 78),Z7133,(R u1 Z90 1)⟩,⟨Z1235,Z4887,Z1235,Z1235⟩,⟨Z2343,(R (R Z5453 u93 93) u126 126),Z2343,Z2343⟩,⟨(R u63 Z3140 63),Z6147,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4326 u96 96),(R (R Z7263 u18 18) u82 82),(R u79 Z331 79)⟩,⟨Z1624,(R (R Z4999 u76 76) u93 93),Z1624,Z1624⟩,⟨(R u113 Z2537 113),(R (R (R Z5654 u93 93) u96 96) u102 102),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,(R Z6380 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z557 79),(R Z4613 u102 102),Z7629,(R u79 Z557 79)⟩,⟨(R Z1922 u102 102),(R Z5100 u78 78),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2727 113),(R Z5802 u102 102),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3617,Z6692,Z3617,Z3617⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4771 u20 20),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2144,(R Z5245 u20 20),Z2144,Z2144⟩,⟨Z2961,Z5972,Z2961,Z2961⟩,⟨Z3795,(R (R Z6914 u18 18) u82 82),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z146,(R Z4096 u76 76),(R (R Z7187 u18 18) u82 82),Z146⟩,⟨(R u94 (R u90 Z1327 90) 94),(R (R (R Z4909 u76 76) u78 78) u93 93),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨Z2363,Z5481,Z2363,Z2363⟩,⟨(R u63 Z3237 63),(R (R (R Z6178 u18 18) u82 82) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z378 u40 40),Z4359,Z7359,(R Z378 u40 40)⟩,⟨(R Z1733 u36 36),(R (R Z5025 u76 76) u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2593 u82 82),(R Z5690 u93 93),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3418,Z6484,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z634 15),Z4660,Z7740,(R u15 Z634 15)⟩,⟨(R Z1998 u40 40),(R (R Z5145 u78 78) u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2778 u22 22),Z5821,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3661,Z6729,Z3661,Z3661⟩⟩,⟨⟨Z966,Z4805,Z966,Z966⟩,⟨Z2170,(R (R Z5266 u20 20) u96 96),Z2170,Z2170⟩,⟨(R Z3012 u126 126),Z6008,(R Z3012 u126 126),(R Z3012 u126 126)⟩,⟨Z3849,Z6980,Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3931 u96 96),(R (R Z7037 u18 18) u82 82),(R u65 Z22 65)⟩,⟨(R Z1075 u93 93),(R Z4847 u93 93),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2240 u108 108),(R (R Z5297 u20 20) u126 126),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3073,Z6064,Z3073,Z3073⟩⟩,⟨⟨(R u65 Z225 65),(R Z4164 u78 78),(R (R (R Z7214 u18 18) u82 82) u88 88),(R u65 Z225 65)⟩,⟨Z1388,(R (R Z4933 u20 20) u76 76),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5508 u126 126),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3261 127),(R (R Z6220 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4500 u93 93),(R Z7530 u88 88),(R u65 Z449 65)⟩,⟨Z1817,(R (R Z5050 u76 76) u126 126),Z1817,Z1817⟩,⟨(R Z2668 u36 36),(R Z5735 u96 96),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3519,Z6588,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z743 79),(R Z4726 u126 126),Z7817,(R u79 Z743 79)⟩,⟨Z2083,(R Z5176 u78 78),Z2083,Z2083⟩,⟨Z2859,Z5848,Z2859,Z2859⟩,⟨Z3725,(R Z6803 u88 88),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4020,(R Z7091 u88 88),(R u1 Z40 1)⟩,⟨Z1168,(R Z4874 u102 102),Z1168,Z1168⟩,⟨Z2295,(R Z5432 u96 96),Z2295,Z2295⟩,⟨(R Z3118 u108 108),(R (R Z6103 u18 18) u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4219 u20 20) u102 102),(R (R Z7236 u18 18) u82 82),(R u86 Z285 86)⟩,⟨Z1465,(R (R Z4980 u76 76) u96 96),Z1465,Z1465⟩,⟨(R u113 Z2525 113),(R Z5622 u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R (R Z3316 u96 96) u126 126),Z6300,(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨Z512,(R (R Z4550 u96 96) u126 126),Z7596,Z512⟩,⟨Z1885,(R (R Z5069 u20 20) u78 78),Z1885,Z1885⟩,⟨(R u100 Z2689 100),(R Z5789 u102 102),(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3575,Z6658,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4750 u76 76) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2130,(R Z5216 u20 20),Z2130,Z2130⟩,⟨(R u49 Z2920 49),(R Z5872 u126 126),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3759,Z6889,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4063 u76 76),Z7150,(R u1 Z101 1)⟩,⟨(R Z1260 u26 26),Z4892,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2348,(R Z5460 u96 96),Z2348,Z2348⟩,⟨Z3182,Z6156,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z343 79),(R Z4334 u102 102),(R (R Z7270 u18 18) u82 82),(R u79 Z343 79)⟩,⟨(R Z1630 u30 30),(R (R Z5004 u76 76) u96 96),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2542 49),(R (R Z5659 u93 93) u96 96),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3372,Z6411,Z3372,Z3372⟩⟩,⟨⟨Z579,(R (R Z4620 u102 102) u126 126),Z7650,Z579⟩,⟨Z1931,(R Z5120 u78 78),Z1931,Z1931⟩,⟨(R u113 Z2738 113),(R Z5807 u102 102),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3632,Z6700,Z3632,Z3632⟩⟩,⟨⟨Z937,(R Z4776 u20 20),Z937,Z937⟩,⟨(R u44 Z2148 44),(R (R Z5251 u20 20) u93 93),(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z2977,Z5978,Z2977,Z2977⟩,⟨Z3813,(R Z6947 u88 88),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4108 u76 76),(R (R Z7193 u18 18) u82 82),(R (R Z166 u20 20) u36 36)⟩,⟨Z1341,(R (R Z4914 u76 76) u78 78),Z1341,Z1341⟩,⟨Z2367,Z5486,Z2367,Z2367⟩,⟨(R u63 Z3242 63),(R (R Z6186 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u104 Z392 104),Z4363,Z7452,(R u104 Z392 104)⟩,⟨Z1737,(R Z5029 u76 76),Z1737,Z1737⟩,⟨(R u49 Z2606 49),(R (R Z5707 u93 93) u126 126),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3451,Z6536,Z3451,Z3451⟩⟩,⟨⟨Z676,(R Z4672 u126 126),Z7746,Z676⟩,⟨(R u104 Z2006 104),(R (R Z5158 u78 78) u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2806,Z5828,Z2806,Z2806⟩,⟨Z3668,Z6747,Z3668,Z3668⟩⟩,⟨⟨Z1005,Z4809,Z1005,Z1005⟩,⟨Z2180,(R (R Z5279 u20 20) u102 102),Z2180,Z2180⟩,⟨(R u63 Z3025 63),Z6018,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3866,Z6997,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3877,Z7007,(R u1 Z4 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4829 u102 102),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2185 u108 108),(R (R (R Z5284 u20 20) u102 102) u126 126),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3045 127),Z6026,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z179,(R Z4130 u78 78),(R (R Z7200 u18 18) u82 82),Z179⟩,⟨Z1356,(R (R Z4919 u76 76) u78 78),Z1356,Z1356⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z5493 u126 126),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u127 Z3250 127),(R (R Z6198 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u1 Z408 1),Z4454,(R Z7502 u88 88),(R u1 Z408 1)⟩,⟨Z1765,(R Z5036 u76 76),Z1765,Z1765⟩,⟨(R u113 Z2623 113),(R (R Z5721 u96 96) u102 102),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3458,Z6555,Z3458,Z3458⟩⟩,⟨⟨(R Z694 u30 30),(R Z4692 u126 126),Z7763,(R Z694 u30 30)⟩,⟨(R u104 (R u100 Z2061 100) 104),(R (R Z5163 u78 78) u102 102),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u63 Z2826 63),(R Z5837 u126 126),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3679,(R (R Z6752 u18 18) u82 82),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3982 u20 20),(R (R Z7043 u18 18) u82 82),(R u65 Z27 65)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4854 u96 96),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R u44 Z2248 44),(R (R Z5302 u20 20) u126 126),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3086,Z6072,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z238 65),(R Z4176 u78 78),(R (R Z7221 u18 18) u82 82),(R u65 Z238 65)⟩,⟨Z1394,(R (R Z4954 u76 76) u93 93),Z1394,Z1394⟩,⟨(R u104 Z2494 104),(R Z5596 u93 93),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3267 63),(R (R Z6228 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z460,(R (R Z4520 u96 96) u102 102),(R Z7542 u88 88),Z460⟩,⟨(R u104 (R u100 Z1851 100) 104),(R (R Z5055 u76 76) u126 126),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2678,(R Z5741 u96 96),Z2678,Z2678⟩,⟨Z3542,Z6606,Z3542,Z3542⟩⟩,⟨⟨(R u79 Z749 79),(R Z4738 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2105,(R Z5183 u78 78),Z2105,Z2105⟩,⟨(R Z2883 u40 40),Z5855,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3733,Z6815,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4036,Z7101,(R u65 Z65 65)⟩,⟨Z1190,Z4880,Z1190,Z1190⟩,⟨Z2326,Z5441,Z2326,Z2326⟩,⟨(R Z3123 u108 108),Z6122,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4242 u20 20),(R (R Z7253 u18 18) u82 82),(R u15 Z308 15)⟩,⟨Z1553,(R Z4988 u76 76),Z1553,Z1553⟩,⟨(R u113 Z2530 113),Z5635,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3321,Z6328,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z524 15),(R Z4596 u102 102),Z7606,(R u15 Z524 15)⟩,⟨Z1897,(R (R Z5091 u78 78) u96 96),Z1897,Z1897⟩,⟨Z2695,(R Z5794 u102 102),Z2695,Z2695⟩,⟨Z3593,Z6664,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4759 u78 78) u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2136,(R (R Z5235 u20 20) u93 93),Z2136,Z2136⟩,⟨(R u113 Z2946 113),Z5956,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3765,(R (R (R Z6903 u18 18) u82 82) u88 88),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4079 u76 76) u96 96),Z7169,(R u65 Z118 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R Z4900 u126 126),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2356,(R Z5474 u102 102),Z2356,Z2356⟩,⟨(R Z3200 u30 30),Z6164,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z354,Z4346,(R (R Z7289 u18 18) u82 82),Z354⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5009 u76 76) u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z5674 u93 93) u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,Z6444,Z3392,Z3392⟩⟩,⟨⟨(R u44 Z585 44),Z4638,Z7682,(R u44 Z585 44)⟩,⟨Z1942,(R (R Z5136 u78 78) u93 93),Z1942,Z1942⟩,⟨Z2750,(R Z5812 u102 102),Z2750,Z2750⟩,⟨Z3641,Z6713,Z3641,Z3641⟩⟩,⟨⟨Z950,(R Z4781 u20 20),Z950,Z950⟩,⟨Z2153,(R (R (R Z5257 u20 20) u93 93) u126 126),Z2153,Z2153⟩,⟨Z2994,Z5994,Z2994,Z2994⟩,⟨Z3830,(R Z6955 u88 88),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3881,Z7014,(R u1 Z8 1)⟩,⟨Z1023,Z4835,Z1023,Z1023⟩,⟨(R u44 Z2191 44),(R Z5289 u20 20),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3056 127),Z6032,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4148 u78 78) u96 96),(R (R (R Z7205 u18 18) u82 82) u88 88),(R Z188 u76 76)⟩,⟨Z1367,(R (R (R Z4925 u20 20) u76 76) u93 93),Z1367,Z1367⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z5497,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u127 Z3254 127),(R (R Z6203 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4464,(R Z7509 u88 88),(R u1 Z426 1)⟩,⟨(R Z1788 u36 36),(R Z5042 u76 76),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2634 113),(R Z5728 u96 96),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3464,Z6563,Z3464,Z3464⟩⟩,⟨⟨(R u15 Z726 15),(R Z4708 u126 126),Z7768,(R u15 Z726 15)⟩,⟨(R u104 Z2065 104),(R Z5168 u78 78),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u127 Z2841 127),Z5841,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3686,(R (R Z6761 u18 18) u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4000,(R (R Z7049 u18 18) u82 82),(R u65 Z31 65)⟩,⟨Z1133,(R (R Z4858 u96 96) u126 126),Z1133,Z1133⟩,⟨(R u44 Z2255 44),(R (R Z5306 u20 20) u126 126),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3093,Z6091,Z3093,Z3093⟩⟩,⟨⟨Z249,(R (R Z4186 u78 78) u126 126),(R (R Z7226 u18 18) u82 82),Z249⟩,⟨Z1413,(R Z4959 u76 76),Z1413,Z1413⟩,⟨(R u49 Z2511 49),(R Z5604 u96 96),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3271 63),Z6256,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4538 u96 96),(R Z7555 u88 88),(R Z482 u26 26)⟩,⟨(R u104 (R u100 Z1863 100) 104),(R (R (R Z5061 u20 20) u78 78) u93 93),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2682,(R (R Z5746 u96 96) u126 126),Z2682,Z2682⟩,⟨Z3553,Z6616,Z3553,Z3553⟩⟩,⟨⟨(R u79 Z755 79),(R Z4743 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2110,(R (R Z5189 u78 78) u126 126),Z2110,Z2110⟩,⟨(R u104 Z2891 104),(R Z5859 u126 126),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3739,Z6847,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4044,Z7117,(R Z87 u82 82)⟩,⟨(R (R Z1203 u20 20) u22 22),Z4884,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨Z2338,(R Z5450 u93 93),Z2338,Z2338⟩,⟨(R u63 Z3127 63),Z6139,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4320,(R (R Z7257 u18 18) u82 82),(R u15 Z318 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z4993 u76 76) u93 93) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),Z5650,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,(R Z6363 u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z551 79),(R Z4608 u102 102),Z7620,(R u79 Z551 79)⟩,⟨(R Z1918 u102 102),(R Z5096 u78 78),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2712 49),(R Z5799 u102 102),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3614,Z6672,Z3614,Z3614⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4766 u78 78),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 Z2140 44),(R Z5240 u20 20),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u113 Z2955 113),(R (R Z5963 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3774,(R (R Z6908 u18 18) u82 82),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4087 u76 76) u102 102),(R (R Z7176 u18 18) u82 82),(R u65 Z130 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R (R (R Z4904 u20 20) u76 76) u78 78),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2360,(R Z5478 u102 102),Z2360,Z2360⟩,⟨(R u63 Z3232 63),(R (R Z6172 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z375 u40 40),Z4356,Z7297,(R Z375 u40 40)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5022 u76 76) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2572 113),(R Z5680 u93 93),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,Z6471,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z622 15),(R Z4648 u126 126),Z7687,(R u15 Z622 15)⟩,⟨(R Z1948 u40 40),(R (R Z5142 u78 78) u96 96),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2767,(R (R Z5816 u102 102) u126 126),Z2767,Z2767⟩,⟨Z3647,Z6721,Z3647,Z3647⟩⟩,⟨⟨Z961,(R Z4801 u93 93),Z961,Z961⟩,⟨Z2167,(R (R Z5262 u20 20) u96 96),Z2167,Z2167⟩,⟨(R u90 Z3006 90),Z6000,(R u90 Z3006 90),(R u90 Z3006 90)⟩,⟨Z3843,Z6972,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,Z7032,(R u65 Z19 65)⟩,⟨(R u86 Z1052 86),(R (R Z4840 u93 93) u102 102),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2236 u108 108),(R Z5294 u20 20),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3063 127),Z6052,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4156 u78 78) u102 102),(R (R (R Z7211 u18 18) u82 82) u88 88),(R u1 Z206 1)⟩,⟨Z1381,(R (R Z4930 u20 20) u76 76),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5505 u126 126),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),(R (R Z6212 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4478 u93 93) u102 102),(R Z7527 u88 88),(R u65 Z441 65)⟩,⟨(R u100 Z1798 100),(R (R Z5046 u76 76) u126 126),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2647,(R Z5732 u96 96),Z2647,Z2647⟩,⟨Z3500,Z6572,Z3500,Z3500⟩⟩,⟨⟨(R u15 Z739 15),(R Z4718 u126 126),Z7812,(R u15 Z739 15)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z5173 u78 78),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u127 Z2850 127),Z5845,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3703,(R Z6796 u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4014 u102 102),(R Z7083 u88 88),(R u1 Z36 1)⟩,⟨Z1154,(R Z4871 u102 102),Z1154,Z1154⟩,⟨(R u44 (R Z2264 u36 36) 44),(R Z5310 u20 20),(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3108,Z6096,Z3108,Z3108⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4210 u20 20) u96 96),(R (R Z7232 u18 18) u82 82),(R Z270 u22 22)⟩,⟨(R u90 Z1435 90),(R Z4964 u76 76),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2518 49),(R Z5618 u102 102),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3295 127),Z6279,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4545 u96 96),(R Z7564 u88 88),(R u90 Z495 90)⟩,⟨Z1874,(R (R Z5066 u20 20) u78 78),Z1874,Z1874⟩,⟨Z2686,(R Z5750 u96 96),Z2686,Z2686⟩,⟨Z3561,Z6623,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z760 15),(R Z4747 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2116,(R (R Z5211 u20 20) u96 96),Z2116,Z2116⟩,⟨(R u104 Z2902 104),(R Z5865 u126 126),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3746,Z6882,Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4054 u20 20) u76 76),Z7135,(R u1 Z91 1)⟩,⟨Z1247,(R Z4888 u126 126),Z1247,Z1247⟩,⟨Z2344,(R (R Z5455 u96 96) u102 102),Z2344,Z2344⟩,⟨(R u127 Z3162 127),Z6148,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4327 u96 96),(R (R Z7264 u18 18) u82 82),(R u79 Z334 79)⟩,⟨(R Z1627 u30 30),(R (R Z5000 u76 76) u93 93),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2538 113),(R (R Z5655 u93 93) u96 96),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3355,(R Z6387 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R Z562 u76 76),(R Z4615 u102 102),Z7644,(R Z562 u76 76)⟩,⟨Z1923,(R (R Z5101 u78 78) u126 126),Z1923,Z1923⟩,⟨(R u113 Z2731 113),(R Z5803 u102 102),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3618,Z6693,Z3618,Z3618⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4772 u20 20) u93 93),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2145,(R (R Z5246 u20 20) u126 126),Z2145,Z2145⟩,⟨Z2965,(R Z5974 u88 88),Z2965,Z2965⟩,⟨Z3797,(R (R Z6915 u18 18) u82 82),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4098 u76 76),(R (R (R Z7188 u18 18) u82 82) u88 88),(R Z163 u36 36)⟩,⟨(R u90 Z1330 90),(R (R (R Z4910 u76 76) u78 78) u96 96),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2364,Z5483,Z2364,Z2364⟩,⟨(R u63 Z3238 63),(R (R (R Z6179 u18 18) u82 82) u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z379 u40 40),Z4360,Z7361,(R Z379 u40 40)⟩,⟨(R Z1734 u36 36),(R (R Z5026 u76 76) u102 102),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2594,(R Z5699 u93 93),Z2594,Z2594⟩,⟨Z3420,Z6490,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z657 79),Z4662,Z7742,(R u79 Z657 79)⟩,⟨(R Z2001 u40 40),(R (R Z5146 u78 78) u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u86 Z2783 86),(R Z5822 u126 126),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3663,(R (R Z6731 u18 18) u82 82),Z3663,Z3663⟩⟩,⟨⟨Z967,Z4806,Z967,Z967⟩,⟨Z2171,(R (R (R Z5267 u20 20) u96 96) u126 126),Z2171,Z2171⟩,⟨Z3018,Z6014,Z3018,Z3018⟩,⟨Z3854,Z6992,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3974 u76 76),(R (R Z7038 u18 18) u82 82),(R u65 Z23 65)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R (R Z4850 u96 96) u102 102),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2241,(R Z5298 u20 20),Z2241,Z2241⟩,⟨(R u44 Z3079 44),Z6066,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4168 u78 78),(R (R Z7215 u18 18) u82 82),(R u65 Z226 65)⟩,⟨Z1389,(R (R Z4934 u20 20) u76 76),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5587 u93 93) u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z6222 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4502 u93 93),(R Z7531 u88 88),(R u65 Z450 65)⟩,⟨(R u104 (R u100 Z1845 100) 104),(R Z5051 u76 76),(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z5736 u96 96),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3522,Z6591,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z744 79),(R Z4732 u126 126),Z7839,(R u79 Z744 79)⟩,⟨Z2084,(R (R Z5177 u78 78) u126 126),Z2084,Z2084⟩,⟨Z2872,(R Z5849 u126 126),Z2872,Z2872⟩,⟨Z3726,(R Z6804 u88 88),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4024,(R Z7092 u88 88),(R u1 Z42 1)⟩,⟨(R Z1176 u88 88),(R (R Z4875 u102 102) u126 126),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2300,(R Z5434 u102 102),Z2300,Z2300⟩,⟨Z3119,(R (R Z6104 u18 18) u82 82),Z3119,Z3119⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4225 u20 20),(R (R Z7237 u18 18) u82 82),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1468 u30 30),(R (R Z4982 u76 76) u102 102),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2526 113),(R Z5623 u102 102),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,Z6311,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4552 u96 96) u126 126),Z7599,(R u15 Z513 15)⟩,⟨Z1892,(R (R Z5070 u20 20) u78 78),Z1892,Z1892⟩,⟨(R u100 Z2690 100),(R Z5790 u102 102),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3578,Z6659,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4751 u20 20) u78 78),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2131,(R Z5218 u20 20),Z2131,Z2131⟩,⟨(R u49 Z2921 49),(R (R Z5887 u18 18) u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3761,Z6891,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4064 u76 76),Z7151,(R u1 Z104 1)⟩,⟨(R u90 Z1264 90),Z4894,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2350,(R Z5461 u96 96),Z2350,Z2350⟩,⟨Z3185,Z6158,Z3185,Z3185⟩⟩,⟨⟨(R u79 Z344 79),(R Z4335 u102 102),(R (R Z7271 u18 18) u82 82),(R u79 Z344 79)⟩,⟨Z1631,(R (R Z5005 u76 76) u96 96),Z1631,Z1631⟩,⟨(R u49 Z2543 49),(R (R Z5660 u93 93) u96 96),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3373,Z6412,Z3373,Z3373⟩⟩,⟨⟨(R u44 Z580 44),Z4624,Z7651,(R u44 Z580 44)⟩,⟨Z1932,(R Z5121 u78 78),Z1932,Z1932⟩,⟨(R u113 Z2739 113),(R Z5808 u102 102),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3633,Z6703,Z3633,Z3633⟩⟩,⟨⟨(R Z938 u20 20),(R Z4777 u20 20),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u44 Z2149 44),(R (R Z5253 u20 20) u93 93),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2986,Z5980,Z2986,Z2986⟩,⟨Z3823,(R Z6949 u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4112 u76 76),(R (R Z7194 u18 18) u82 82),(R (R Z167 u20 20) u36 36)⟩,⟨Z1343,(R (R Z4915 u76 76) u78 78),Z1343,Z1343⟩,⟨Z2368,(R Z5487 u126 126),Z2368,Z2368⟩,⟨(R u63 Z3244 63),(R (R Z6187 u18 18) u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u104 Z394 104),Z4364,(R Z7493 u88 88),(R u104 Z394 104)⟩,⟨(R u100 Z1752 100),(R Z5030 u76 76),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2608 49),(R (R Z5717 u96 96) u102 102),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3452,Z6539,Z3452,Z3452⟩⟩,⟨⟨Z682,Z4676,Z7747,Z682⟩,⟨(R u104 Z2007 104),(R (R Z5159 u78 78) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2808 63),Z5830,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3671,(R (R Z6748 u18 18) u82 82),Z3671,Z3671⟩⟩,⟨⟨Z1006,Z4810,Z1006,Z1006⟩,⟨Z2181,(R (R Z5280 u20 20) u102 102),Z2181,Z2181⟩,⟨(R u63 Z3030 63),Z6019,(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3868,Z6998,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3878,Z7010,(R u1 Z5 1)⟩,⟨(R Z1020 u82 82),Z4831,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R Z2186 u108 108),(R Z5285 u20 20),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3049 127),Z6028,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u100 Z180 100),(R Z4140 u78 78),(R (R Z7201 u18 18) u82 82),(R u100 Z180 100)⟩,⟨Z1361,(R (R (R Z4920 u76 76) u78 78) u126 126),Z1361,Z1361⟩,⟨(R (R Z2396 u78 78) u102 102),Z5494,(R (R Z2396 u78 78) u102 102),(R (R Z2396 u78 78) u102 102)⟩,⟨(R u127 Z3251 127),(R (R Z6199 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4456,(R Z7503 u88 88),(R u1 Z411 1)⟩,⟨Z1783,(R Z5038 u76 76),Z1783,Z1783⟩,⟨(R u113 Z2624 113),(R (R Z5722 u96 96) u102 102),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3460,Z6556,Z3460,Z3460⟩⟩,⟨⟨(R Z695 u30 30),Z4696,Z7764,(R Z695 u30 30)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R (R Z5164 u78 78) u102 102) u126 126),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u127 Z2834 127),Z5838,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3680,(R (R Z6754 u18 18) u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3990,(R (R Z7044 u18 18) u82 82),(R u65 Z28 65)⟩,⟨Z1129,(R Z4855 u96 96),Z1129,Z1129⟩,⟨(R u44 Z2249 44),(R Z5303 u20 20),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u44 Z3087 44),Z6078,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4178 u78 78),(R (R Z7223 u18 18) u82 82),(R u65 Z239 65)⟩,⟨Z1400,(R (R Z4955 u76 76) u96 96),Z1400,Z1400⟩,⟨(R u104 Z2495 104),(R (R Z5599 u96 96) u102 102),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3268 63),(R (R Z6230 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z470,(R Z4522 u96 96),(R Z7543 u88 88),Z470⟩,⟨(R u100 Z1854 100),(R (R Z5056 u76 76) u126 126),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u100 Z2679 100),(R (R Z5742 u96 96) u126 126),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3543,Z6607,Z3543,Z3543⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4739 u76 76) u93 93),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2107,(R (R Z5186 u78 78) u126 126),Z2107,Z2107⟩,⟨(R Z2884 u40 40),(R Z5856 u126 126),(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3735,Z6817,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4038,Z7108,(R u65 Z66 65)⟩,⟨Z1191,Z4881,Z1191,Z1191⟩,⟨Z2327,(R (R Z5443 u93 93) u96 96),Z2327,Z2327⟩,⟨Z3124,Z6123,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z309 15),(R Z4246 u20 20),(R (R Z7254 u18 18) u82 82),(R u15 Z309 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4989 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),Z5636,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3323,Z6336,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z529 15),(R Z4600 u102 102),Z7609,(R u15 Z529 15)⟩,⟨Z1911,(R (R Z5093 u78 78) u102 102),Z1911,Z1911⟩,⟨Z2700,(R Z5796 u102 102),Z2700,Z2700⟩,⟨Z3595,Z6667,Z3595,Z3595⟩⟩,⟨⟨(R u79 Z793 79),(R Z4761 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u44 Z2137 44),(R (R Z5236 u20 20) u96 96),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u113 Z2947 113),Z5958,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3767,(R (R Z6904 u18 18) u82 82),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4080 u76 76) u96 96),Z7170,(R u65 Z126 65)⟩,⟨(R u90 Z1317 90),Z4901,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2357,(R Z5475 u102 102),Z2357,Z2357⟩,⟨(R Z3201 u30 30),Z6166,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨Z356,Z4348,(R (R Z7290 u18 18) u82 82),Z356⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5010 u76 76) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2568 113),(R (R Z5676 u93 93) u102 102),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3393,Z6446,Z3393,Z3393⟩⟩,⟨⟨Z586,Z4640,Z7683,Z586⟩,⟨Z1943,(R (R (R Z5139 u78 78) u96 96) u102 102),Z1943,Z1943⟩,⟨Z2753,(R (R Z5813 u102 102) u126 126),Z2753,Z2753⟩,⟨Z3642,(R (R Z6714 u18 18) u82 82),Z3642,Z3642⟩⟩,⟨⟨Z951,(R Z4782 u20 20),Z951,Z951⟩,⟨Z2154,(R (R (R Z5259 u20 20) u96 96) u102 102),Z2154,Z2154⟩,⟨(R u90 Z2995 90),Z5995,(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3831,(R Z6956 u88 88),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3882,Z7015,(R u1 Z9 1)⟩,⟨(R Z1045 u22 22),Z4836,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 Z2192 44),(R Z5290 u20 20),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨(R u127 Z3057 127),(R (R Z6034 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z194,(R (R Z4153 u78 78) u102 102),(R (R (R Z7206 u18 18) u82 82) u88 88),Z194⟩,⟨Z1369,(R (R (R Z4926 u20 20) u76 76) u96 96),Z1369,Z1369⟩,⟨Z2401,Z5500,Z2401,Z2401⟩,⟨(R u127 Z3255 127),(R (R Z6204 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4468 u126 126),(R Z7510 u88 88),(R u65 Z434 65)⟩,⟨(R Z1789 u36 36),(R Z5043 u76 76),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2635 113),(R Z5729 u96 96),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3465,Z6564,Z3465,Z3465⟩⟩,⟨⟨(R u15 Z728 15),Z4710,Z7774,(R u15 Z728 15)⟩,⟨(R u104 Z2066 104),(R Z5169 u78 78),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2846 127),(R Z5842 u126 126),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3688,(R (R Z6762 u18 18) u82 82),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4002 u93 93),(R (R Z7050 u18 18) u82 82),(R u65 Z32 65)⟩,⟨Z1135,(R Z4868 u102 102),Z1135,Z1135⟩,⟨(R u44 Z2258 44),(R Z5307 u20 20),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3099,Z6092,Z3099,Z3099⟩⟩,⟨⟨Z251,(R (R Z4188 u78 78) u126 126),(R (R Z7228 u18 18) u82 82),Z251⟩,⟨(R u90 Z1422 90),(R Z4960 u76 76),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2512 49),(R Z5605 u96 96),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u63 Z3272 63),Z6263,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4540 u96 96),(R Z7561 u88 88),(R Z483 u26 26)⟩,⟨(R (R u100 Z1868 100) u108 108),(R (R (R Z5062 u20 20) u78 78) u96 96),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u100 Z2683 100),(R Z5747 u96 96),(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3555,Z6619,Z3555,Z3555⟩⟩,⟨⟨(R u79 Z757 79),(R Z4744 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2112,(R Z5190 u78 78),Z2112,Z2112⟩,⟨Z2896,Z5860,Z2896,Z2896⟩,⟨Z3741,Z6860,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z88,(R Z4046 u126 126),Z7129,Z88⟩,⟨(R (R Z1204 u20 20) u22 22),Z4885,(R (R Z1204 u20 20) u22 22),(R (R Z1204 u20 20) u22 22)⟩,⟨Z2339,(R Z5451 u93 93),Z2339,Z2339⟩,⟨(R u63 Z3128 63),Z6140,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4322 u93 93),(R (R Z7261 u18 18) u82 82),(R u15 Z320 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z4994 u76 76) u93 93),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),(R Z5651 u126 126),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3327,(R Z6366 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z555 79),(R Z4610 u102 102),Z7622,(R u79 Z555 79)⟩,⟨(R Z1919 u102 102),(R Z5098 u78 78),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2717 49),(R Z5800 u102 102),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3615,Z6690,Z3615,Z3615⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4767 u78 78) u126 126),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2141,(R Z5243 u20 20),Z2141,Z2141⟩,⟨(R u113 Z2956 113),Z5967,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3793,(R (R Z6909 u18 18) u82 82),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4088 u76 76) u102 102),(R (R Z7178 u18 18) u82 82),Z139⟩,⟨(R u90 Z1324 90),(R (R Z4906 u76 76) u78 78),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2361,(R Z5479 u102 102),Z2361,Z2361⟩,⟨(R u63 Z3234 63),(R (R Z6174 u18 18) u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z376 u40 40),Z4357,(R Z7308 u88 88),(R Z376 u40 40)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5023 u76 76) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2573 113),(R Z5685 u93 93),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,Z6479,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z630 15),Z4652,Z7733,(R u15 Z630 15)⟩,⟨(R Z1950 u40 40),(R (R Z5143 u78 78) u96 96),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2775 u22 22),Z5818,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3649,Z6723,Z3649,Z3649⟩⟩,⟨⟨Z964,(R Z4802 u96 96),Z964,Z964⟩,⟨Z2168,(R (R Z5264 u20 20) u96 96),Z2168,Z2168⟩,⟨(R u90 Z3007 90),Z6006,(R u90 Z3007 90),(R u90 Z3007 90)⟩,⟨Z3847,Z6974,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,Z7034,(R u65 Z20 65)⟩,⟨(R u86 Z1053 86),(R Z4845 u93 93),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2237 u108 108),(R Z5295 u20 20),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3068,Z6055,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z213 1),(R Z4158 u78 78),(R (R (R Z7212 u18 18) u82 82) u88 88),(R u1 Z213 1)⟩,⟨Z1382,(R (R Z4931 u20 20) u76 76),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5506,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),(R (R Z6218 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4488 u93 93),(R Z7528 u88 88),(R u65 Z446 65)⟩,⟨(R u100 Z1799 100),(R Z5047 u76 76),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2652,(R Z5733 u96 96),Z2652,Z2652⟩,⟨Z3505,Z6579,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z741 15),(R Z4720 u126 126),Z7813,(R u15 Z741 15)⟩,⟨(R u104 Z2076 104),(R Z5174 u78 78),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u127 Z2852 127),(R Z5846 u126 126),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3704,(R Z6798 u88 88),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4016 u102 102),(R Z7085 u88 88),(R u1 Z37 1)⟩,⟨Z1155,(R Z4872 u102 102),Z1155,Z1155⟩,⟨(R u44 (R Z2266 u36 36) 44),(R (R Z5311 u20 20) u126 126),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3110,Z6100,Z3110,Z3110⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4217 u20 20) u102 102),(R (R Z7234 u18 18) u82 82),(R Z272 u22 22)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z4965 u76 76) u126 126),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2522 49),(R Z5619 u102 102),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3296 127),Z6288,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4547 u96 96),(R Z7565 u88 88),(R u90 Z505 90)⟩,⟨Z1875,(R (R Z5067 u20 20) u78 78),Z1875,Z1875⟩,⟨(R u100 Z2687 100),(R (R Z5751 u96 96) u126 126),(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3572,Z6624,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z761 15),(R Z4748 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2122,(R (R Z5213 u20 20) u102 102),Z2122,Z2122⟩,⟨(R Z2907 u88 88),Z5869,(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3756,(R (R Z6884 u18 18) u82 82),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4061 u76 76),Z7136,(R u1 Z92 1)⟩,⟨Z1248,Z4890,Z1248,Z1248⟩,⟨Z2345,(R Z5457 u96 96),Z2345,Z2345⟩,⟨(R u127 Z3164 127),Z6154,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4328 u96 96),(R (R Z7268 u18 18) u82 82),(R u79 Z340 79)⟩,⟨(R Z1628 u30 30),(R (R (R Z5001 u76 76) u93 93) u126 126),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u113 Z2540 113),(R (R Z5656 u93 93) u96 96),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3357,(R Z6390 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z567,(R Z4616 u102 102),Z7646,Z567⟩,⟨Z1929,(R (R Z5116 u78 78) u96 96),Z1929,Z1929⟩,⟨(R u113 Z2732 113),(R Z5804 u102 102),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3619,Z6695,Z3619,Z3619⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4773 u20 20) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2146,(R (R (R Z5247 u20 20) u93 93) u96 96),Z2146,Z2146⟩,⟨Z2966,(R Z5975 u88 88),Z2966,Z2966⟩,⟨Z3799,(R (R Z6916 u18 18) u82 82),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4100 u76 76),(R (R Z7190 u18 18) u82 82),(R (R Z164 u20 20) u36 36)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R (R (R Z4912 u76 76) u78 78) u102 102),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2365,Z5484,Z2365,Z2365⟩,⟨(R u63 Z3239 63),(R (R Z6182 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u104 Z383 104),Z4361,Z7444,(R u104 Z383 104)⟩,⟨(R Z1735 u36 36),(R (R Z5027 u76 76) u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2597 49),(R Z5700 u93 93),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3432,Z6492,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z659 79),Z4664,Z7744,(R u79 Z659 79)⟩,⟨(R Z2002 u40 40),(R (R (R Z5147 u78 78) u96 96) u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u86 Z2792 86),Z5824,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3665,(R Z6734 u88 88),Z3665,Z3665⟩⟩,⟨⟨Z969,Z4807,Z969,Z969⟩,⟨Z2172,(R (R Z5277 u20 20) u102 102),Z2172,Z2172⟩,⟨(R u63 Z3019 63),Z6015,(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3860,Z6993,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3976 u76 76),(R (R (R Z7039 u18 18) u82 82) u88 88),(R u65 Z24 65)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R Z4851 u96 96),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨(R u44 Z2243 44),(R Z5299 u20 20),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u44 Z3081 44),Z6067,(R u44 Z3081 44),(R u44 Z3081 44)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4172 u78 78),(R (R Z7217 u18 18) u82 82),(R u65 Z227 65)⟩,⟨Z1390,(R (R Z4935 u20 20) u76 76),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5589 u93 93) u102 102),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3264,(R (R Z6223 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4517 u96 96) u102 102),(R Z7535 u88 88),(R u65 Z452 65)⟩,⟨(R u100 Z1847 100),(R Z5052 u76 76),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z5737 u96 96) u126 126),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3524,Z6595,Z3524,Z3524⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4733 u76 76) u78 78),Z7840,(R u79 Z745 79)⟩,⟨Z2095,(R Z5178 u78 78),Z2095,Z2095⟩,⟨(R Z2880 u40 40),Z5850,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3727,(R Z6805 u88 88),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4028,(R Z7093 u88 88),(R u1 Z44 1)⟩,⟨(R Z1177 u88 88),Z4876,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2317,Z5436,Z2317,Z2317⟩,⟨(R Z3120 u108 108),(R Z6115 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z300,(R Z4227 u20 20),(R (R Z7248 u18 18) u82 82),Z300⟩,⟨(R Z1469 u30 30),(R Z4983 u76 76),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2527 113),(R (R Z5624 u102 102) u126 126),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,Z6312,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z517 15),(R Z4592 u102 102),Z7601,(R u15 Z517 15)⟩,⟨Z1893,(R (R Z5071 u20 20) u78 78),Z1893,Z1893⟩,⟨Z2691,(R Z5791 u102 102),Z2691,Z2691⟩,⟨Z3579,Z6660,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z765 15),(R Z4753 u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2133,(R Z5219 u20 20),Z2133,Z2133⟩,⟨(R u49 Z2932 49),Z5950,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3762,Z6893,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4072 u76 76),Z7159,(R u65 Z115 65)⟩,⟨(R u90 Z1265 90),Z4895,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2351,(R Z5462 u96 96),Z2351,Z2351⟩,⟨Z3194,Z6159,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z346 79),(R Z4336 u102 102),(R (R Z7280 u18 18) u82 82),(R u79 Z346 79)⟩,⟨Z1659,(R (R Z5006 u76 76) u96 96),Z1659,Z1659⟩,⟨(R u49 Z2544 49),(R (R Z5661 u93 93) u96 96),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,Z6420,Z3375,Z3375⟩⟩,⟨⟨(R u44 Z581 44),Z4628,Z7663,(R u44 Z581 44)⟩,⟨Z1933,(R Z5124 u78 78),Z1933,Z1933⟩,⟨(R u113 Z2743 113),(R Z5809 u102 102),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3635,Z6704,Z3635,Z3635⟩⟩,⟨⟨(R Z940 u20 20),(R Z4778 u20 20),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u44 Z2150 44),(R (R Z5254 u20 20) u93 93),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R Z2989 u26 26),Z5982,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3826,(R Z6950 u88 88),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z173,(R Z4116 u76 76),(R (R Z7196 u18 18) u82 82),Z173⟩,⟨Z1344,(R (R Z4916 u76 76) u78 78),Z1344,Z1344⟩,⟨Z2369,Z5490,Z2369,Z2369⟩,⟨(R u63 Z3247 63),(R (R Z6194 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4366 u126 126),(R Z7495 u88 88),(R u104 Z397 104)⟩,⟨(R u100 Z1753 100),(R Z5032 u76 76),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2610 49),(R (R Z5718 u96 96) u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3454,Z6540,Z3454,Z3454⟩⟩,⟨⟨Z689,Z4680,Z7755,Z689⟩,⟨(R u104 Z2009 104),(R (R Z5160 u78 78) u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2814 63),Z5833,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3672,(R (R Z6749 u18 18) u82 82),Z3672,Z3672⟩⟩,⟨⟨Z1016,Z4811,Z1016,Z1016⟩,⟨Z2182,(R (R Z5281 u20 20) u102 102),Z2182,Z2182⟩,⟨(R u63 Z3031 63),Z6020,(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3873,Z6999,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3879,Z7012,(R u1 Z6 1)⟩,⟨(R Z1021 u88 88),Z4832,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2188 u108 108),(R Z5286 u20 20),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3050 127),Z6030,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z4142 u78 78) u93 93),(R (R (R Z7202 u18 18) u82 82) u88 88),(R u100 Z183 100)⟩,⟨Z1364,(R (R Z4922 u20 20) u76 76),Z1364,Z1364⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z5495,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u127 Z3252 127),(R (R Z6200 u18 18) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4458,(R Z7504 u88 88),(R u1 Z414 1)⟩,⟨(R Z1786 u36 36),(R Z5039 u76 76),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2632 113),(R (R Z5723 u96 96) u102 102),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3462,Z6559,Z3462,Z3462⟩⟩,⟨⟨(R Z696 u30 30),Z4700,Z7765,(R Z696 u30 30)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5165 u78 78),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u127 Z2837 127),Z5839,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3682,(R (R Z6756 u18 18) u82 82),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3992,(R (R Z7045 u18 18) u82 82),(R u65 Z29 65)⟩,⟨Z1130,(R Z4856 u96 96),Z1130,Z1130⟩,⟨(R u44 Z2252 44),(R Z5304 u20 20),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u44 Z3088 44),Z6080,(R u44 Z3088 44),(R u44 Z3088 44)⟩⟩,⟨⟨Z244,(R Z4180 u78 78),(R (R Z7224 u18 18) u82 82),Z244⟩,⟨Z1401,(R (R Z4957 u76 76) u102 102),Z1401,Z1401⟩,⟨(R Z2503 u108 108),(R Z5600 u96 96),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3269 63),(R (R Z6231 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z472,(R Z4524 u96 96),(R Z7544 u88 88),Z472⟩,⟨(R u104 (R u100 Z1856 100) 104),(R (R Z5058 u20 20) u78 78),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨Z2680,(R Z5744 u96 96),Z2680,Z2680⟩,⟨Z3546,Z6608,Z3546,Z3546⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4740 u76 76) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2108,(R Z5187 u78 78),Z2108,Z2108⟩,⟨(R Z2885 u40 40),Z5857,(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3737,Z6840,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4040,Z7112,(R u65 Z68 65)⟩,⟨Z1192,(R Z4882 u126 126),Z1192,Z1192⟩,⟨Z2328,(R (R Z5445 u93 93) u102 102),Z2328,Z2328⟩,⟨(R u63 Z3125 63),Z6131,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4250 u20 20) u126 126),(R (R Z7255 u18 18) u82 82),(R u15 Z314 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z4990 u76 76) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),Z5647,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,(R Z6354 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z531 15),(R Z4604 u102 102),Z7611,(R u15 Z531 15)⟩,⟨Z1912,(R Z5094 u78 78),Z1912,Z1912⟩,⟨(R u49 Z2706 49),(R Z5797 u102 102),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3596,Z6668,Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),(R Z4764 u78 78),(R (R (R Z810 u76 76) u78 78) u96 96),(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨(R u44 Z2138 44),(R (R Z5238 u20 20) u102 102),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u113 Z2952 113),Z5959,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3771,(R (R Z6905 u18 18) u82 82),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4085 u76 76) u102 102),Z7172,(R u65 Z127 65)⟩,⟨(R u90 Z1318 90),(R Z4902 u126 126),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2358,(R Z5476 u102 102),Z2358,Z2358⟩,⟨(R Z3202 u30 30),Z6168,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨Z359,Z4352,(R (R Z7291 u18 18) u82 82),Z359⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5011 u76 76) u96 96) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2569 113),(R (R Z5677 u93 93) u102 102),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,Z6448,Z3395,Z3395⟩⟩,⟨⟨Z618,Z4644,Z7684,Z618⟩,⟨Z1944,(R (R Z5140 u78 78) u96 96),Z1944,Z1944⟩,⟨Z2755,(R Z5814 u102 102),Z2755,Z2755⟩,⟨Z3644,(R Z6717 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z952,(R (R Z4783 u20 20) u126 126),Z952,Z952⟩,⟨Z2155,(R (R Z5260 u20 20) u96 96),Z2155,Z2155⟩,⟨(R u90 Z3001 90),Z5998,(R u90 Z3001 90),(R u90 Z3001 90)⟩,⟨Z3832,(R Z6957 u88 88),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,Z7025,(R u1 Z15 1)⟩,⟨(R Z1046 u22 22),(R Z4837 u126 126),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2229,(R (R Z5291 u20 20) u126 126),Z2229,Z2229⟩,⟨(R u127 Z3061 127),(R (R Z6035 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4154 u78 78) u102 102),(R (R (R Z7207 u18 18) u82 82) u88 88),(R u1 Z200 1)⟩,⟨Z1375,(R (R (R Z4928 u20 20) u76 76) u102 102),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5503,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),(R (R Z6210 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4470 u93 93) u96 96),(R Z7511 u88 88),(R u65 Z437 65)⟩,⟨Z1791,(R Z5044 u76 76),Z1791,Z1791⟩,⟨(R u113 Z2636 113),(R Z5730 u96 96),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3467,Z6568,Z3467,Z3467⟩⟩,⟨⟨(R u15 Z730 15),Z4712,Z7794,(R u15 Z730 15)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z5170 u78 78),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u127 Z2847 127),Z5843,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3697,(R (R Z6763 u18 18) u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4006 u96 96),(R (R Z7051 u18 18) u82 82),(R u65 Z34 65)⟩,⟨Z1151,(R Z4869 u102 102),Z1151,Z1151⟩,⟨(R u44 Z2261 44),(R Z5308 u20 20),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3101,Z6094,Z3101,Z3101⟩⟩,⟨⟨Z258,(R Z4194 u20 20),(R (R Z7229 u18 18) u82 82),Z258⟩,⟨(R u90 Z1424 90),(R Z4962 u76 76),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2514 49),(R Z5606 u96 96),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),Z6264,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4542 u96 96),(R Z7562 u88 88),(R Z484 u26 26)⟩,⟨Z1871,(R (R (R Z5064 u20 20) u78 78) u102 102),Z1871,Z1871⟩,⟨Z2684,(R Z5748 u96 96),Z2684,Z2684⟩,⟨Z3559,Z6620,Z3559,Z3559⟩⟩,⟨⟨Z758,(R Z4745 u76 76),Z758,Z758⟩,⟨Z2113,(R (R Z5192 u78 78) u126 126),Z2113,Z2113⟩,⟨(R u104 Z2897 104),(R Z5862 u126 126),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3742,Z6861,Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4048 u126 126),Z7131,(R u1 Z89 1)⟩,⟨(R (R Z1205 u20 20) u22 22),Z4886,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨Z2342,(R Z5452 u93 93),Z2342,Z2342⟩,⟨(R u63 Z3136 63),Z6146,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4325 u96 96),(R (R Z7262 u18 18) u82 82),(R u79 Z328 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z4998 u76 76) u93 93),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),(R Z5652 u126 126),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3351,(R Z6378 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z556 79),(R Z4612 u102 102),Z7627,(R u79 Z556 79)⟩,⟨(R Z1920 u102 102),(R Z5099 u78 78),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2719 49),(R (R Z5801 u102 102) u126 126),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3616,Z6691,Z3616,Z3616⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4769 u20 20),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2143,(R Z5244 u20 20),Z2143,Z2143⟩,⟨(R u113 Z2958 113),Z5970,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3794,(R (R Z6913 u18 18) u82 82),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z141,(R Z4092 u76 76),(R (R Z7180 u18 18) u82 82),Z141⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R Z4908 u76 76) u78 78),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2362,(R (R Z5480 u102 102) u126 126),Z2362,Z2362⟩,⟨(R u63 Z3235 63),(R (R (R Z6177 u18 18) u82 82) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z377 u40 40),Z4358,(R Z7311 u88 88),(R Z377 u40 40)⟩,⟨Z1712,(R (R Z5024 u76 76) u102 102),Z1712,Z1712⟩,⟨(R u113 Z2575 113),(R Z5689 u93 93),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,Z6482,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z632 15),Z4656,Z7739,(R u15 Z632 15)⟩,⟨Z1977,(R (R Z5144 u78 78) u96 96),Z1977,Z1977⟩,⟨(R Z2776 u22 22),Z5819,(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3651,Z6728,Z3651,Z3651⟩⟩,⟨⟨Z965,(R Z4804 u102 102),Z965,Z965⟩,⟨Z2169,(R (R Z5265 u20 20) u96 96),Z2169,Z2169⟩,⟨(R u90 Z3011 90),Z6007,(R u90 Z3011 90),(R u90 Z3011 90)⟩,⟨Z3848,Z6978,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3915,Z7036,(R u65 Z21 65)⟩,⟨(R u86 Z1059 86),(R Z4846 u93 93),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2238 u108 108),(R Z5296 u20 20),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3071,Z6063,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z221 65),(R Z4160 u78 78),(R (R (R Z7213 u18 18) u82 82) u88 88),(R u65 Z221 65)⟩,⟨Z1387,(R (R Z4932 u20 20) u76 76),Z1387,Z1387⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5507 u126 126),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z6219 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4498 u93 93),(R Z7529 u88 88),(R u65 Z447 65)⟩,⟨(R u100 Z1800 100),(R Z5049 u76 76),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨Z2658,(R Z5734 u96 96),Z2658,Z2658⟩,⟨Z3517,Z6587,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z742 79),Z4724,Z7815,(R u79 Z742 79)⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5175 u78 78),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨Z2855,Z5847,Z2855,Z2855⟩,⟨Z3706,(R Z6802 u88 88),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4018,(R Z7087 u88 88),(R u1 Z39 1)⟩,⟨Z1167,(R Z4873 u102 102),Z1167,Z1167⟩,⟨(R u44 (R Z2267 u36 36) 44),(R (R Z5312 u20 20) u126 126),(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3115,(R (R Z6102 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z4218 u20 20) u102 102),(R (R Z7235 u18 18) u82 82),(R u86 Z276 86)⟩,⟨Z1464,(R (R Z4979 u76 76) u93 93),Z1464,Z1464⟩,⟨(R u49 Z2524 49),(R Z5621 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3298 127),Z6292,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4548 u96 96),Z7591,(R (R Z507 u76 76) u78 78)⟩,⟨Z1879,(R (R Z5068 u20 20) u78 78),Z1879,Z1879⟩,⟨Z2688,(R (R Z5752 u96 96) u126 126),Z2688,Z2688⟩,⟨Z3574,Z6628,Z3574,Z3574⟩⟩,⟨⟨(R u15 Z762 15),(R Z4749 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2125,(R Z5215 u20 20),Z2125,Z2125⟩,⟨Z2912,(R Z5871 u126 126),Z2912,Z2912⟩,⟨Z3758,(R Z6887 u88 88),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4062 u76 76),Z7146,(R u1 Z100 1)⟩,⟨(R Z1259 u26 26),Z4891,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2347,(R Z5458 u96 96),Z2347,Z2347⟩,⟨(R (R Z3175 u93 93) u126 126),Z6155,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4333 u102 102),(R (R Z7269 u18 18) u82 82),(R u79 Z341 79)⟩,⟨(R Z1629 u30 30),(R (R (R Z5003 u76 76) u96 96) u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2541,(R (R Z5658 u93 93) u96 96),Z2541,Z2541⟩,⟨Z3359,(R Z6398 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4618 u102 102) u126 126),Z7648,(R u44 Z574 44)⟩,⟨Z1930,(R (R Z5118 u78 78) u102 102),Z1930,Z1930⟩,⟨(R u113 Z2733 113),(R Z5805 u102 102),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3620,Z6696,Z3620,Z3620⟩⟩,⟨⟨Z917,(R (R Z4775 u20 20) u102 102),Z917,Z917⟩,⟨(R u44 Z2147 44),(R (R (R Z5249 u20 20) u93 93) u102 102),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z2971,(R Z5976 u88 88),Z2971,Z2971⟩,⟨Z3810,(R Z6946 u88 88),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4104 u76 76),(R (R Z7192 u18 18) u82 82),(R (R Z165 u20 20) u36 36)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R (R Z4913 u76 76) u78 78),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2366,Z5485,Z2366,Z2366⟩,⟨(R u63 Z3241 63),(R (R Z6184 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u104 Z386 104),Z4362,Z7450,(R u104 Z386 104)⟩,⟨(R Z1736 u36 36),(R (R (R Z5028 u76 76) u102 102) u126 126),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2598 49),(R Z5705 u93 93),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3434,Z6535,Z3434,Z3434⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),Z4668,Z7745,(R (R Z669 u78 78) u93 93)⟩,⟨(R u104 Z2004 104),(R (R Z5157 u78 78) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2800 u102 102) u126 126),Z5826,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3666,Z6736,Z3666,Z3666⟩⟩,⟨⟨Z1004,Z4808,Z1004,Z1004⟩,⟨Z2179,(R (R Z5278 u20 20) u102 102),Z2179,Z2179⟩,⟨(R u63 Z3024 63),Z6016,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3861,Z6995,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3978 u78 78),(R (R Z7040 u18 18) u82 82),(R u65 Z25 65)⟩,⟨(R u86 Z1112 86),(R Z4852 u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u44 Z2245 44),(R Z5300 u20 20),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u44 Z3083 44),Z6068,(R u44 Z3083 44),(R u44 Z3083 44)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4173 u78 78),(R (R Z7218 u18 18) u82 82),(R u65 Z232 65)⟩,⟨Z1392,(R (R (R Z4936 u20 20) u76 76) u126 126),Z1392,Z1392⟩,⟨Z2454,(R Z5591 u93 93),Z2454,Z2454⟩,⟨(R u63 Z3265 63),(R (R Z6226 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z455,(R (R Z4518 u96 96) u102 102),(R Z7537 u88 88),Z455⟩,⟨(R u100 Z1848 100),(R (R Z5053 u76 76) u126 126),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z5739 u96 96),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3525,Z6596,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4734 u20 20) u76 76),Z7849,(R u79 Z747 79)⟩,⟨Z2096,(R Z5179 u78 78),Z2096,Z2096⟩,⟨Z2881,(R Z5851 u126 126),Z2881,Z2881⟩,⟨Z3729,Z6809,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4032,(R Z7094 u88 88),(R u65 Z62 65)⟩,⟨(R Z1179 u88 88),Z4877,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2318,Z5439,Z2318,Z2318⟩,⟨(R Z3121 u108 108),Z6118,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4232 u20 20),(R (R Z7249 u18 18) u82 82),(R u15 Z302 15)⟩,⟨(R Z1470 u30 30),(R Z4984 u76 76),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2528 113),Z5630,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3319,Z6320,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z518 15),(R Z4593 u102 102),Z7602,(R u15 Z518 15)⟩,⟨Z1894,(R (R (R Z5072 u20 20) u78 78) u126 126),Z1894,Z1894⟩,⟨(R u100 Z2692 100),(R Z5792 u102 102),(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3589,Z6662,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z766 15),(R Z4755 u78 78),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2134,(R Z5220 u20 20),Z2134,Z2134⟩,⟨(R u113 Z2940 113),Z5954,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3763,Z6899,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4076 u76 76) u93 93),Z7161,(R u65 Z116 65)⟩,⟨(R u90 Z1271 90),Z4898,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2352,(R (R Z5463 u96 96) u126 126),Z2352,Z2352⟩,⟨Z3198,Z6160,Z3198,Z3198⟩⟩,⟨⟨Z349,Z4340,(R (R Z7287 u18 18) u82 82),Z349⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5007 u76 76) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),(R (R (R Z5662 u93 93) u96 96) u126 126),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3378,Z6428,Z3378,Z3378⟩⟩,⟨⟨(R u44 Z583 44),Z4634,Z7665,(R u44 Z583 44)⟩,⟨Z1934,(R Z5125 u78 78),Z1934,Z1934⟩,⟨(R u113 Z2744 113),(R (R Z5810 u102 102) u126 126),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3637,Z6706,Z3637,Z3637⟩⟩,⟨⟨Z948,(R Z4779 u20 20),Z948,Z948⟩,⟨(R u44 Z2151 44),(R (R Z5255 u20 20) u93 93),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R Z2990 u26 26),Z5983,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3827,(R Z6951 u88 88),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4120 u76 76) u126 126),(R (R Z7198 u18 18) u82 82),(R u100 Z174 100)⟩,⟨Z1345,(R (R Z4917 u76 76) u78 78),Z1345,Z1345⟩,⟨Z2370,Z5491,Z2370,Z2370⟩,⟨(R u127 Z3248 127),(R (R Z6195 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4428 u96 96),(R Z7497 u88 88),(R Z400 u88 88)⟩,⟨(R u100 Z1754 100),(R Z5034 u76 76),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2621 113),(R (R Z5719 u96 96) u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3455,Z6547,Z3455,Z3455⟩⟩,⟨⟨(R Z692 u30 30),Z4684,Z7757,(R Z692 u30 30)⟩,⟨(R u104 Z2013 104),(R (R Z5161 u78 78) u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z2815 63),(R Z5834 u126 126),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3675,(R (R (R Z6750 u18 18) u82 82) u88 88),Z3675,Z3675⟩⟩,⟨⟨(R (R Z1017 u82 82) u88 88),(R Z4812 u126 126),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R Z2183 u108 108),(R (R Z5282 u20 20) u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3036 63),Z6023,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨Z3874,Z7000,Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31691 ok31691)
