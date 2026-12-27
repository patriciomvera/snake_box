import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s29617 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3318163) (lf 8560280139982768406578) (lf 155655)) (node (lf 1269911) (lf 9297933711458680799248) (lf 1269911) (lf 1269911)) (node (lf 57729259986953) (lf 9150512897748741242926) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 828737103596027912) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84122371432581) (lf 1008895936393117712) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339370061861) (lf 9297942723055982067736) (lf 31339370061861) (lf 31339370061861)) (node (lf 6510223377) (lf 630578720997998600) (lf 6510223377) (lf 6510223377)) (node (lf 991347) (lf 8560172032700990390284) (lf 991347) (lf 991347))) (node (node (lf 79724190736521) (lf 783720904101576748) (lf 79724190736521) (lf 79724190736521)) (node (lf 130853629149326) (lf 837764092583575592) (lf 130853629149326) (lf 130853629149326)) (node (lf 1117015867253227672) (lf 1044957720103157796) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 974959) (lf 7231871364596804927524) (lf 974959) (lf 974959))) (node (node (lf 10268893333) (lf 119859854393416) (lf 10268893333) (lf 10268893333)) (node (lf 11584834533905444192282) (lf 7895990184446622285868) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1843423) (lf 6272523563778688778248) (lf 1843423) (lf 1843423)) (node (lf 3408175) (lf 7453286337776762372134) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597587) (lf 3309929) (lf 8707773037675025088580) (lf 1597587)) (node (lf 15100813469) (lf 7896161305839299887120) (lf 15100813469) (lf 15100813469)) (node (lf 981897982089117834) (lf 1008906378532159542) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16040960235) (lf 8707908112678497615880) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 927848735823216664) (lf 13624270987) (lf 13624270987)) (node (lf 58827831894059) (lf 8265123213309972791320) (lf 58827831894059) (lf 58827831894059)) (node (lf 8043744303020015894674) (lf 738667311078342668) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7986667575) (lf 738671705970737172) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 1008913530458210348) (lf 12013723795) (lf 12013723795)) (node (lf 837769598262853778) (lf 1116988373152940072) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003407855819) (lf 1044936275599810616) (lf 138003407855819) (lf 138003407855819)) (node (lf 3293443) (lf 8707628904894762926116) (lf 3293443) (lf 3293443))) (node (node (lf 6107144219) (lf 1008923975214694486) (lf 6107144219) (lf 6107144219)) (node (lf 16980074653) (lf 8264979109117012951084) (lf 16980074653) (lf 16980074653)) (node (lf 1892581) (lf 7305577260705321746440) (lf 1892581) (lf 1892581)) (node (lf 3440955) (lf 1062940778772955174) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 7822122132363240767512) (lf 1351717) (lf 1351717)) (node (lf 5436383245) (lf 1135023662652096584) (lf 5436383245) (lf 5436383245)) (node (lf 16980484325) (lf 8560027917512914272268) (lf 16980484325) (lf 16980484325))) (node (node (lf 6346382602072256233604) (lf 878304192388087836) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 59926403964941) (lf 774704902646890524) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916693) (lf 1004392886789505044) (lf 14295916693) (lf 14295916693)) (node (lf 16712130745) (lf 801722100888240148) (lf 16712130745) (lf 16712130745))) (node (node (lf 117108525670533) (lf 1008913530592428078) (lf 117108525670533) (lf 117108525670533)) (node (lf 93696104730989123407855654) (lf 1135009369000722472) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321749) (lf 990900776048754758) (lf 6510321749) (lf 6510321749)) (node (lf 3424537) (lf 828752496758816804) (lf 3424537) (lf 3424537))) (node (node (lf 85837127537679366701088780) (lf 6420151563962208682000) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1663171) (lf 8265096202707324796972) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 8117306057544056471560) (lf 1876069) (lf 1876069)) (node (lf 3375433) (lf 1062942977796210730) (lf 3375433) (lf 3375433)))) (node (node (node (lf 13355835527) (lf 107212047712272) (lf 13355835527) (lf 13355835527)) (node (lf 100617059360903) (lf 774702703623634968) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 9150548944137946316878) (lf 131405532717255) (lf 131405532717255)) (node (lf 15973843176) (lf 801717702841729036) (lf 15973843176) (lf 15973843176))) (node (node (lf 11745222791) (lf 100059182333987) (lf 11745222791) (lf 11745222791)) (node (lf 15906218125) (lf 9297942725255005323292) (lf 15906218125) (lf 15906218125)) (node (lf 16577650887) (lf 1062930883168428052) (lf 16577650887) (lf 16577650887)) (node (lf 16846250171) (lf 8560117993903508357140) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429659287) (lf 954865386523361338) (lf 14429659287) (lf 14429659287)) (node (lf 3825655849) (lf 1135023662652096552) (lf 3825655849) (lf 3825655849)) (node (lf 139103053766813) (lf 127550328922192) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260709) (lf 8707773020082839044132) (lf 3260709) (lf 3260709))) (node (node (lf 14832345229) (lf 79169669365776) (lf 14832345229) (lf 14832345229)) (node (lf 98531217821735768226848834) (lf 9150404811357684154414) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15369543845) (lf 828737101985349640) (lf 15369543845) (lf 15369543845)) (node (lf 3260753) (lf 1044943972181000240) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138821) (lf 3473761) (lf 8707746009480191049784) (lf 1138821)) (node (lf 1826959) (lf 8264925050528321617936) (lf 1826959) (lf 1826959)) (node (lf 57729796874249) (lf 8265096203806836424750) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282196222757368004648) (lf 882780299124572168) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 83572078723204) (lf 1135014318145765392) (lf 83572078723204) (lf 83572078723204)) (node (lf 57728185999397) (lf 7822257240352062128152) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033618214931) (lf 738665112055087112) (lf 50033618214931) (lf 50033618214931)) (node (lf 991333) (lf 909804095912099852) (lf 991333) (lf 991333))) (node (node (lf 87970662170764) (lf 837764099630121004) (lf 87970662170764) (lf 87970662170764)) (node (lf 26941189333009) (lf 963864884028997672) (lf 26941189333009) (lf 26941189333009)) (node (lf 1794139) (lf 1004423674323501094) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 8117315080136474017828) (lf 2056431) (lf 2056431))) (node (node (lf 101715631349909) (lf 138551552344136) (lf 101715631349909) (lf 101715631349909)) (node (lf 94905178124557991190806554) (lf 9297942734051098345516) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843297) (lf 7453115184498247565320) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 8560118003799113007142) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3178869) (lf 1062957271447371844) (lf 2483101701)) (node (lf 1319057) (lf 9298113855443775946768) (lf 1319057) (lf 1319057)) (node (lf 5436432453) (lf 9298140897932261146678) (lf 5436432453) (lf 5436432453)) (node (lf 16040943819) (lf 666609716033650700) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 963877532842246168) (lf 1155085) (lf 1155085)) (node (lf 96218878664843) (lf 837755296490520604) (lf 96218878664843) (lf 96218878664843)) (node (lf 1744981) (lf 909804096918732812) (lf 1744981) (lf 1744981)) (node (lf 16712130743) (lf 7305649324896429572116) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161436819) (lf 1116999921515298860) (lf 14161436819) (lf 14161436819)) (node (lf 8929061901273685835922) (lf 927841584031383592) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 107758515519556) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3211529) (lf 891802890870849572) (lf 3211529) (lf 3211529))) (node (node (lf 6107389979) (lf 1008926174237950042) (lf 6107389979) (lf 6107389979)) (node (lf 138550948757660) (lf 954857684640268332) (lf 138550948757660) (lf 138550948757660)) (node (lf 1876131) (lf 8117233999950018412552) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 1044928579018031146) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3506559) (lf 13221798021) (lf 13221798021)) (node (lf 94569074278532) (lf 837753097467265048) (lf 94569074278532) (lf 94569074278532)) (node (lf 7315628101) (lf 1135024762163740744) (lf 7315628101) (lf 7315628101)) (node (lf 1957999) (lf 7231871351402665394188) (lf 1957999) (lf 1957999))) (node (node (lf 774704907278172292) (lf 963877533110681628) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 59926403915789) (lf 8043555121041219354652) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832803989) (lf 882786897200971796) (lf 14832803989) (lf 14832803989)) (node (lf 8389615707) (lf 909808493555744788) (lf 8389615707) (lf 8389615707))) (node (node (lf 954846693886673028) (lf 1135014320159031342) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 101717107957911) (lf 119852807815208) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321693) (lf 111057050402890) (lf 6510321693) (lf 6510321693)) (node (lf 3391773) (lf 7453367401470543560740) (lf 3391773) (lf 3391773))) (node (node (lf 10478164982626875768844) (lf 7822104113566684741648) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 97926681115941660810297348) (lf 9150548925446248644652) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 6567788562548890320904) (lf 7047258149) (lf 7047258149)) (node (lf 3342667) (lf 882806686598234160) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7305658333200028598407) (lf 878301992559493136) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981061849222) (lf 8043555118842196099096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 999912930287337614) (lf 9298140911126400680014) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1933544) (lf 76971183046668) (lf 1933544) (lf 1933544))) (node (node (lf 1187857) (lf 107214866432040) (lf 1187857) (lf 1187857)) (node (lf 61026184060971) (lf 1008892084880998428) (lf 61026184060971) (lf 61026184060971)) (node (lf 15101255893) (lf 882795693293994020) (lf 15101255893) (lf 15101255893)) (node (lf 8389501021) (lf 891794095449096212) (lf 8389501021) (lf 8389501021))) (node (node (lf 14429642887) (lf 981891933633462330) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136297) (lf 1135024762163740712) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053717661) (lf 1004423677276291154) (lf 139103053717661) (lf 139103053717661)) (node (lf 3211559) (lf 1062939679261327396) (lf 3211559) (lf 3211559))) (node (node (lf 270351) (lf 1116971880478474256) (lf 270351) (lf 270351)) (node (lf 127008023109831) (lf 8264979110216524578862) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 74772159791112) (lf 7047274535) (lf 7047274535)) (node (lf 3195219) (lf 115454224498736) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1138823) (lf 3162467) (lf 990893079265935416) (lf 1138823)) (node (lf 2214830097) (lf 927820693310603280) (lf 2214830097) (lf 2214830097)) (node (lf 12101532530700077006856) (lf 9298122879135705120814) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16712016103) (lf 8560181037701221892104) (lf 16712016103) (lf 16712016103))) (node (node (lf 2885787659) (lf 774708756306296856) (lf 2885787659) (lf 2885787659)) (node (lf 57727649128457) (lf 1008889885857742872) (lf 57727649128457) (lf 57727649128457)) (node (lf 102158438020456222074355730) (lf 891787499385962504) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936103172049240148) (lf 945832893065330700) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 3422724115) (lf 927836092177694764) (lf 3422724115) (lf 3422724115)) (node (lf 1369121227708629008) (lf 1135001672419213352) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 104576584825608357357961242) (lf 107758515421232) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 137455464202462) (lf 6789167521225479897124) (lf 137455464202462) (lf 137455464202462))) (node (node (lf 12416393365) (lf 1117005970372755534) (lf 12416393365) (lf 12416393365)) (node (lf 12550758555) (lf 7822239236948668891180) (lf 12550758555) (lf 12550758555)) (node (lf 106390194929471084095471648) (lf 8707493781512778776584) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3424565) (lf 8560172046994641551398) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 1044943972181082182) (lf 2483200005)) (node (lf 303139) (lf 9298122862643030704144) (lf 303139) (lf 303139)) (node (lf 6241738821) (lf 954876376337989704) (lf 6241738821) (lf 6241738821)) (node (lf 15772246187) (lf 6272631652368769122316) (lf 15772246187) (lf 15772246187))) (node (node (lf 1946296333) (lf 89620666974236) (lf 1946296333) (lf 1946296333)) (node (lf 8633913990596238000266) (lf 963856087935942684) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5704933445) (lf 945832893937762316) (lf 5704933445) (lf 5704933445)) (node (lf 16577781943) (lf 8117306064141126238228) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 878301994572759086) (lf 46731190542357) (lf 46731190542357)) (node (lf 417813) (lf 1135007169977434152) (lf 417813) (lf 417813)) (node (lf 1810525) (lf 1004423676336767044) (lf 1810525) (lf 1810525)) (node (lf 3408145) (lf 1062939679261065252) (lf 3408145) (lf 3408145))) (node (node (lf 14698127515) (lf 1135026965952036954) (lf 14698127515) (lf 14698127515)) (node (lf 1515681) (lf 1116987273641525292) (lf 1515681) (lf 1515681)) (node (lf 1892515) (lf 6272631650169745866760) (lf 1892515) (lf 1892515)) (node (lf 3260741) (lf 7748434245155675324458) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4764803079) (lf 95668450910254) (lf 4764803079) (lf 4764803079)) (node (lf 1368103) (lf 963853888912687128) (lf 1368103) (lf 1368103)) (node (lf 12249124504285802479684) (lf 1135043453861691464) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1958119) (lf 765688905688498188) (lf 1958119) (lf 1958119))) (node (node (lf 5301739535) (lf 1008913529384468508) (lf 5301739535) (lf 5301739535)) (node (lf 95119232770189) (lf 6715398554930970476572) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 1004413777510744084) (lf 1761367) (lf 1761367)) (node (lf 8255135803) (lf 1062930883168043028) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 927848737836482614) (lf 3691192343) (lf 3691192343)) (node (lf 100617327796375) (lf 954876376337989672) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718556701) (lf 1004423676739420234) (lf 68725718556701) (lf 68725718556701)) (node (lf 3522845) (lf 8560172045895129923620) (lf 3522845) (lf 3522845))) (node (node (lf 14832345243) (lf 6420169578360718196752) (lf 14832345243) (lf 14832345243)) (node (lf 1026937276495052932) (lf 9298140892434703007788) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 827461) (lf 7453232278088559411208) (lf 827461) (lf 827461)) (node (lf 3359055) (lf 891820483057057840) (lf 3359055) (lf 3359055)))) (node (node (node (lf 40133852274697) (lf 107212047974416) (lf 40133852274697) (lf 40133852274697)) (node (lf 22542605918217) (lf 6862972505321892069400) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465225) (lf 8265105231896812109908) (lf 5436465225) (lf 5436465225)) (node (lf 7718199347) (lf 801717704855011340) (lf 7718199347) (lf 7718199347))) (node (node (lf 44531361882121) (lf 116561319460904) (lf 44531361882121) (lf 44531361882121)) (node (lf 91277957943850287122169870) (lf 9298113862040845713436) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101255833) (lf 909817291058266148) (lf 15101255833) (lf 15101255833)) (node (lf 16980599005) (lf 1044916484390387732) (lf 16980599005) (lf 16980599005))) (node (node (lf 31337759285257) (lf 1116999922454822970) (lf 31337759285257) (lf 31337759285257)) (node (lf 8120639513) (lf 1117015860944044072) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520860) (lf 1044957723861254236) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3162411) (lf 765703199339659302) (lf 3162411) (lf 3162411))) (node (node (lf 778267) (lf 6862963493724590800912) (lf 778267) (lf 778267)) (node (lf 1035941177349128326) (lf 954858784151896110) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577798375) (lf 6789203534629336137736) (lf 16577798375) (lf 16577798375)) (node (lf 3342675) (lf 1062970465587003440) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 8560181070686570725444) (lf 1204363)) (node (lf 6509830161) (lf 1134986279256653840) (lf 6509830161) (lf 6509830161)) (node (lf 99740291233317385788735498) (lf 9150593962542034059310) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742795) (lf 990866690986868744) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403029131) (lf 878301993096364056) (lf 10403029131) (lf 10403029131)) (node (lf 32438747504683) (lf 8043735262827291246616) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410819158163) (lf 1004423672310235144) (lf 120410819158163) (lf 120410819158163)) (node (lf 8121147479) (lf 8117513225325939146764) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 963864889196724268) (lf 10134659219) (lf 10134659219)) (node (lf 7718002739) (lf 927837185984806952) (lf 7718002739) (lf 7718002739)) (node (lf 138003542139091) (lf 882803389875388466) (lf 138003542139091) (lf 138003542139091)) (node (lf 3187075) (lf 765702101975515172) (lf 3187075) (lf 3187075))) (node (node (lf 12416393353) (lf 1008922877850550356) (lf 12416393353) (lf 12416393353)) (node (lf 1532077) (lf 9150404810258172526636) (lf 1532077) (lf 1532077)) (node (lf 876647) (lf 666607514862911496) (lf 876647) (lf 876647)) (node (lf 3506487) (lf 8560199068592405823526) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10000343173) (lf 3187075) (lf 8707854105766852788298) (lf 10000343173)) (node (lf 1351843) (lf 702645107438092312) (lf 1351843) (lf 1351843)) (node (lf 6241738765) (lf 963886874261880904) (lf 6241738765) (lf 6241738765)) (node (lf 68726792429613) (lf 7231862344203410636812) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 95117487743115) (lf 783715955829489692) (lf 95117487743115) (lf 95117487743115)) (node (lf 26941055131661) (lf 1134992876326158364) (lf 26941055131661) (lf 26941055131661)) (node (lf 6241820693) (lf 1044957718492545036) (lf 6241820693) (lf 6241820693)) (node (lf 8121032761) (lf 6567788569145960087572) (lf 8121032761) (lf 8121032761))) (node (node (lf 5704491029) (lf 954858789453594670) (lf 5704491029) (lf 5704491029)) (node (lf 303125) (lf 963872580610506792) (lf 303125) (lf 303125)) (node (lf 6241869909) (lf 1062972120760156228) (lf 6241869909) (lf 6241869909)) (node (lf 3522833) (lf 801730898994544676) (lf 3522833) (lf 3522833))) (node (node (lf 14698373275) (lf 1135030264486920288) (lf 14698373275) (lf 14698373275)) (node (lf 614467) (lf 9150512896649229615148) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 7231862342004387381256) (lf 1990851) (lf 1990851)) (node (lf 3211591) (lf 891806190077001770) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10134560903) (lf 878285499884830736) (lf 10134560903) (lf 10134560903)) (node (lf 56627600613383) (lf 1134990677302902808) (lf 56627600613383) (lf 56627600613383)) (node (lf 61028197556295) (lf 9150539936938691559502) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 7305676342096147333132) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745239183) (lf 94568939094056) (lf 11745239183) (lf 11745239183)) (node (lf 130303739125901) (lf 7822203199355556839452) (lf 130303739125901) (lf 130303739125901)) (node (lf 12618104422856248573974) (lf 990873288258060308) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980598971) (lf 801722102901522452) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838921751) (lf 1116999922186387510) (lf 5838921751) (lf 5838921751)) (node (lf 1107986675685277846) (lf 1135020364117164072) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 139103322218715) (lf 1062972121162809418) (lf 139103322218715) (lf 139103322218715)) (node (lf 3522847) (lf 8707755005684329529380) (lf 3522847) (lf 3522847))) (node (node (lf 14832378013) (lf 774698303698042896) (lf 14832378013) (lf 14832378013)) (node (lf 56630151028807) (lf 6863008546213539004462) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638241477) (lf 8707610875103090622472) (lf 15638241477) (lf 15638241477)) (node (lf 3539279) (lf 990899676335603760) (lf 3539279) (lf 3539279)))) (node (node (node (lf 79791760605864921497911300) (lf 954870333050617872) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 7895990173451506008088) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535523123217) (lf 8265123247394833252438) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846315699) (lf 8707691942095406694412) (lf 16846315699) (lf 16846315699))) (node (node (lf 82209907429028706310520840) (lf 123158389325864) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 131403384971431) (lf 9150593952646429409308) (lf 131403384971431) (lf 131403384971431)) (node (lf 16711852185) (lf 1004418176631062564) (lf 16711852185) (lf 16711852185)) (node (lf 1056887) (lf 6272640672762163413028) (lf 1056887) (lf 1056887))) (node (node (lf 10330428896601853558792) (lf 113262784528456) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 136901614297241) (lf 6862972516317008347180) (lf 136901614297241) (lf 136901614297241)) (node (lf 794719) (lf 1062977070374420584) (lf 794719) (lf 794719)) (node (lf 3326251) (lf 91264834207782) (lf 3326251) (lf 3326251))) (node (node (lf 1319067) (lf 7895981161854204739600) (lf 1319067) (lf 1319067)) (node (lf 57729259987013) (lf 1116988373153153070) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 8560090965708674318344) (lf 16040911015) (lf 16040911015)) (node (lf 3490135) (lf 8117450195821876772914) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 155659) (lf 3375457) (lf 7453367412465659838520) (lf 155659)) (node (lf 1269903) (lf 783705504831881232) (lf 1269903) (lf 1269903)) (node (lf 57729796874309) (lf 9298086850338686091310) (lf 57729796874309) (lf 57729796874309)) (node (lf 1908841) (lf 8560117987306438590472) (lf 1908841) (lf 1908841))) (node (node (lf 684626317392527492) (lf 1008913528579162128) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786647049) (lf 819738699897421848) (lf 26940786647049) (lf 26940786647049)) (node (lf 53331750363153) (lf 666607515869544456) (lf 53331750363153) (lf 53331750363153)) (node (lf 1024115) (lf 8707745985290935238668) (lf 1024115) (lf 1024115))) (node (node (lf 88520417976457) (lf 878297596391964716) (lf 88520417976457) (lf 88520417976457)) (node (lf 130853629116558) (lf 94562832187432) (lf 130853629116558) (lf 130853629116558)) (node (lf 136353804877976) (lf 1062939679261450276) (lf 136353804877976) (lf 136353804877976)) (node (lf 974943) (lf 7305658340891777351716) (lf 974943) (lf 974943))) (node (node (lf 101715094462601) (lf 123156241842248) (lf 101715094462601) (lf 101715094462601)) (node (lf 11585104751532957909034) (lf 8043564137036567134252) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1827035) (lf 630578717843881992) (lf 1827035) (lf 1827035)) (node (lf 3440943) (lf 801731998506172454) (lf 3440943) (lf 3440943)))) (node (node (node (lf 7158066364012550996100) (lf 3342697) (lf 945863679390908484) (lf 7158066364012550996100)) (node (lf 10805780625) (lf 8043735258429244735504) (lf 10805780625) (lf 10805780625)) (node (lf 1053955576127045770) (lf 8265069186607118663734) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846266603) (lf 6051198665889813790732) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 954846689523687448) (lf 11476885643) (lf 11476885643)) (node (lf 90067113590792198824411146) (lf 774704900767809564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8929188018558074372242) (lf 882782499154460684) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130803) (lf 6567779561946705330196) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 1116987273641295907) (lf 14161207443) (lf 14161207443)) (node (lf 1089973376620322978) (lf 1135002771930857512) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003407855771) (lf 891820484734795844) (lf 138003407855771) (lf 138003407855771)) (node (lf 3326211) (lf 801730896981262372) (lf 3326211) (lf 3326211))) (node (node (lf 3959644179) (lf 1008923977362178134) (lf 3959644179) (lf 3959644179)) (node (lf 1417373) (lf 9150422824656682041388) (lf 1417373) (lf 1417373)) (node (lf 1925349) (lf 7453151213295266594824) (lf 1925349) (lf 1925349)) (node (lf 3473723) (lf 8707908129171172032550) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 3020234789) (lf 774702701744554008) (lf 3020234789) (lf 3020234789)) (node (lf 7315628113) (lf 981902372551442504) (lf 7315628113) (lf 7315628113)) (node (lf 15906676909) (lf 8707601870102859120652) (lf 15906676909) (lf 15906676909))) (node (node (lf 702640716170477700) (lf 927831143905607708) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 26941055082509) (lf 7600833263271384809500) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330785989) (lf 81370236190740) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712016057) (lf 828743699055116308) (lf 16712016057) (lf 16712016057))) (node (node (lf 702645114753925252) (lf 1116988376039227438) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 93696104730989123407855638) (lf 113254932742184) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057749) (lf 1004423676470984774) (lf 68725987057749) (lf 68725987057749)) (node (lf 3473689) (lf 8117396144929766834212) (lf 3473689) (lf 3473689))) (node (node (lf 10478164982626875818004) (lf 6715299469142098378768) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1728707) (lf 9150539918246993887276) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 8560027915313891016712) (lf 7315726437) (lf 7315726437)) (node (lf 3424585) (lf 828760191729549360) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11208417415) (lf 774708755769425936) (lf 11208417415) (lf 11208417415)) (node (lf 819750800901554310) (lf 7600833261072361553944) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113813078204559) (lf 9298122896727891165262) (lf 113813078204559) (lf 113813078204559)) (node (lf 15973843176) (lf 828739301008605196) (lf 15973843176) (lf 15973843176))) (node (node (lf 13892706439) (lf 100060054863912) (lf 13892706439) (lf 13892706439)) (node (lf 1062944631225090188) (lf 8264961085922410414108) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430036119) (lf 1062972117538930708) (lf 14430036119) (lf 14430036119)) (node (lf 16846119099) (lf 882786896194338836) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 954870335869190202) (lf 12282159251) (lf 12282159251)) (node (lf 3825655833) (lf 981902372551442472) (lf 3825655833) (lf 3825655833)) (node (lf 139103322218709) (lf 127558314950736) (lf 139103322218709) (lf 139103322218709)) (node (lf 3309861) (lf 945846087204864036) (lf 3309861) (lf 3309861))) (node (node (lf 8117288054694580748428) (lf 927820693310341136) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 98530627489893313900199942) (lf 9297978763947629002798) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062977070777794724) (lf 882780298319101960) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3293521) (lf 111056043720752) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 891813886658396216) (lf 1204357)) (node (lf 999887088542466190) (lf 9150368766067990708240) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 12101532530700077023300) (lf 9150539919346505515054) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 13282128667113555558440) (lf 8560172030501967134728) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 83572548509830) (lf 878287699444989976) (lf 83572548509830) (lf 83572548509830)) (node (lf 57727112224777) (lf 8264979098121896673304) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438020456222141603906) (lf 1004392885984198664) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 991317) (lf 8117477196528920117260) (lf 991317) (lf 991317))) (node (node (lf 87970662170760) (lf 878304193461829676) (lf 87970662170760) (lf 87970662170760)) (node (lf 26941055115281) (lf 981879282806915112) (lf 26941055115281) (lf 26941055115281)) (node (lf 51133398278219) (lf 93464864358442) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023663) (lf 8560036937906308562980) (lf 2023663) (lf 2023663))) (node (node (lf 10805780629) (lf 963883583041880142) (lf 10805780629) (lf 10805780629)) (node (lf 12550824107) (lf 6863008545114027376684) (lf 12550824107) (lf 12550824107)) (node (lf 12987084341976450695248) (lf 630578719991365640) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3211569) (lf 8707691956389057855526) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3277173) (lf 8707854102468317904964) (lf 4630585349)) (node (lf 15100813457) (lf 8043744265628499492880) (lf 15100813457) (lf 15100813457)) (node (lf 6241787979) (lf 1008908577555415098) (lf 6241787979) (lf 6241787979)) (node (lf 16040943787) (lf 8559955859918876213260) (lf 16040943787) (lf 16040943787))) (node (node (lf 15944059559947) (lf 1008913529116033048) (lf 15944059559947) (lf 15944059559947)) (node (lf 6862972516324592599178) (lf 85766739132444) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132995625029) (lf 1004413776973873164) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 7453223277486374420500) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 1135001675037114412) (lf 1220629) (lf 1220629)) (node (lf 466995) (lf 954863182198259752) (lf 466995) (lf 466995)) (node (lf 9224371956933029675162) (lf 122608700489796) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293449) (lf 90165322580004) (lf 3293449) (lf 3293449))) (node (node (lf 10537361555) (lf 1008926176385433690) (lf 10537361555) (lf 10537361555)) (node (lf 516155) (lf 963864884029227052) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 8559955857719852957704) (lf 1925351) (lf 1925351)) (node (lf 3547567) (lf 1062942977795948586) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7231862348606289805445) (lf 3539327) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125355869642914) (lf 83567715876888) (lf 125355869642914) (lf 125355869642914)) (node (lf 6241689613) (lf 1008926169741606984) (lf 6241689613) (lf 6241689613)) (node (lf 7449960495) (lf 747674509326467084) (lf 7449960495) (lf 7449960495))) (node (node (lf 774704907479523460) (lf 981874339434151964) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11068532859376786292772) (lf 8264916049926136627228) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14295802005) (lf 1004410478975811604) (lf 14295802005) (lf 14295802005)) (node (lf 8389615675) (lf 81369229557780) (lf 8389615675) (lf 8389615675))) (node (node (lf 954848892909928580) (lf 837769597188259894) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669491) (lf 123151745351720) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057693) (lf 122609103142986) (lf 68725987057693) (lf 68725987057693)) (node (lf 3440925) (lf 882795692287361060) (lf 3440925) (lf 3440925))) (node (node (lf 10537361557) (lf 9150269686876188377104) (lf 10537361557) (lf 10537361557)) (node (lf 125358554259650) (lf 9298122878036193493036) (lf 125358554259650) (lf 125358554259650)) (node (lf 893029) (lf 6789149491433807593480) (lf 893029) (lf 893029)) (node (lf 3391821) (lf 101160438923312) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1122313) (lf 837759150552727568) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 8264916047727113371672) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998050958) (lf 9150593980134220103758) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1990771) (lf 990868890009862156) (lf 1990771) (lf 1990771))) (node (node (lf 26939175854093) (lf 10939334696) (lf 26939175854093) (lf 26939175854093)) (node (lf 25841409253391) (lf 8265069172313467502620) (lf 25841409253391) (lf 25841409253391)) (node (lf 16711868629) (lf 1004410480049553444) (lf 16711868629) (lf 16711868629)) (node (lf 14020102025499227553884) (lf 909808493958610964) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 14429905047) (lf 1008908582051905594) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136281) (lf 1008926169741606952) (lf 66524279136281) (lf 66524279136281)) (node (lf 1135030266232520916) (lf 1044950569250971730) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3309863) (lf 8117513238520078680100) (lf 3309863) (lf 3309863))) (node (node (lf 778273) (lf 1134986279256391696) (lf 778273) (lf 778273)) (node (lf 118211393151111) (lf 9150422825756193669166) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986798663) (lf 990866690986606600) (lf 7986798663) (lf 7986798663)) (node (lf 3227987) (lf 120952453726256) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1204359) (lf 3195235) (lf 1044936275599687736) (lf 1204359)) (node (lf 6509830173) (lf 954842291477479440) (lf 6509830173) (lf 6509830173)) (node (lf 1663051) (lf 8265123225404600696878) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 909801896888844296) (lf 16712016101) (lf 16712016101))) (node (node (lf 5033271307) (lf 878296495538143256) (lf 5033271307) (lf 5033271307)) (node (lf 57728185999369) (lf 1116976278525247512) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410953392339) (lf 74773166686216) (lf 120410953392339) (lf 120410953392339)) (node (lf 2023543) (lf 990868890010124300) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 927848737165393964) (lf 5570207763) (lf 5570207763)) (node (lf 1466419) (lf 819750793317302312) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 6375997488) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067553) (lf 7231889378995314442276) (lf 8658067553) (lf 8658067553))) (node (node (lf 101715631349897) (lf 1135020366734786638) (lf 101715631349897) (lf 101715631349897)) (node (lf 16845856939) (lf 7896026213243641315372) (lf 16845856939) (lf 16845856939)) (node (lf 12987084341976450596896) (lf 6051198663690790535176) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3359031) (lf 8707745999584586399782) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 990902974870585418) (lf 4630683653)) (node (lf 319523) (lf 8265123208911926280208) (lf 319523) (lf 319523)) (node (lf 7315480645) (lf 963883575726948424) (lf 7315480645) (lf 7315480645)) (node (lf 1941613) (lf 738667307924226060) (lf 1941613) (lf 1941613))) (node (node (lf 3020038157) (lf 107212853018652) (lf 3020038157) (lf 3020038157)) (node (lf 8633913991695749628042) (lf 981870486713860124) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 46734814781461) (lf 990868890211549196) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 8560027921910960783380) (lf 16577650871) (lf 16577650871))) (node (node (lf 1677893637) (lf 837765199141748782) (lf 1677893637) (lf 1677893637)) (node (lf 3825508373) (lf 102259413696552) (lf 3825508373) (lf 3825508373)) (node (lf 6510321755) (lf 1044942872669577284) (lf 6510321755) (lf 6510321755)) (node (lf 3440913) (lf 6789203550022498926628) (lf 3440913) (lf 3440913))) (node (node (lf 14698111123) (lf 1117015863829921888) (lf 14698111123) (lf 14698111123)) (node (lf 1507488) (lf 1135001672419442732) (lf 1507488) (lf 1507488)) (node (lf 1990891) (lf 738665108900970504) (lf 1990891) (lf 1990891)) (node (lf 3293509) (lf 8117369126630537445418) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2617434119) (lf 107214597963811) (lf 2617434119) (lf 2617434119)) (node (lf 30239724216359) (lf 981868287690604568) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124504285802430476) (lf 7896161339924160348238) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1958095) (lf 6567806579146423091212) (lf 1958095) (lf 1958095))) (node (node (lf 5301985295) (lf 1116999920441557020) (lf 5301985295) (lf 5301985295)) (node (lf 130303739125925) (lf 6862972507520915324956) (lf 130303739125925) (lf 130303739125925)) (node (lf 47834326425623) (lf 81370236452884) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980599027) (lf 6789203541226405904404) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 963877534855512118) (lf 5838675991) (lf 5838675991)) (node (lf 135801968418983) (lf 963883575726948392) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369885) (lf 1044946171204460618) (lf 8389369885) (lf 8389369885)) (node (lf 3359007) (lf 8707745998485074772004) (lf 3359007) (lf 3359007))) (node (node (lf 10805813397) (lf 702640711539064848) (lf 10805813397) (lf 10805813397)) (node (lf 1026937276495052932) (lf 9150593961442522431532) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 827429) (lf 747672310303211528) (lf 827429) (lf 827429)) (node (lf 3408207) (lf 909834881834975280) (lf 3408207) (lf 3408207)))) (node (node (node (lf 40134926016521) (lf 927831143100301328) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241189) (lf 783709902878392344) (lf 57727112241189) (lf 57727112241189)) (node (lf 6510223439) (lf 8265123246295321624660) (lf 6510223439) (lf 6510223439)) (node (lf 16577880275) (lf 8560090967907697573900) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398541) (lf 117660831105064) (lf 44533509398541) (lf 44533509398541)) (node (lf 91277957943850287122137102) (lf 8265105201110486532124) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16711868569) (lf 90166329475108) (lf 16711868569) (lf 16711868569)) (node (lf 16980484317) (lf 1062930883168305172) (lf 16980484317) (lf 16980484317))) (node (node (lf 84626873552489231146975240) (lf 1135009371618508858) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524279021593) (lf 1135030259721961512) (lf 66524279021593) (lf 66524279021593)) (node (lf 1135028616763703452) (lf 1062970465587028060) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3195179) (lf 828753594659766310) (lf 3195179) (lf 3195179))) (node (node (lf 188431) (lf 774698305577123856) (lf 188431) (lf 188431)) (node (lf 1035945575395639430) (lf 963865983540854830) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257863) (lf 7305712368694143107080) (lf 15638257863) (lf 15638257863)) (node (lf 3359063) (lf 1062977062656868400) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335435) (lf 3342691) (lf 909834882237677636) (lf 1335435)) (node (lf 10805813401) (lf 7896134284241535614992) (lf 10805813401) (lf 10805813401)) (node (lf 129207314800843) (lf 9298167915131978907694) (lf 129207314800843) (lf 129207314800843)) (node (lf 7315742763) (lf 1044909887320621064) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476770955) (lf 878304192119652376) (lf 11476770955) (lf 11476770955)) (node (lf 32438613270539) (lf 8265096191712208519192) (lf 32438613270539) (lf 32438613270539)) (node (lf 133605361377491) (lf 1044909887320743944) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147447) (lf 8707854071681992327180) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 981879287706239020) (lf 10403094675) (lf 10403094675)) (node (lf 102816619585683) (lf 954858784151683112) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139083) (lf 1004423675128807474) (lf 138003542139083) (lf 138003542139083)) (node (lf 3219847) (lf 7748398213060121411620) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 1117009268907638868) (lf 1269787) (lf 1269787)) (node (lf 1532061) (lf 9297978762848117375020) (lf 1532061) (lf 1532061)) (node (lf 942183) (lf 6567707497755597504520) (lf 942183) (lf 942183)) (node (lf 3522871) (lf 8707773021182350671910) (lf 3522871) (lf 3522871)))) (node (node (node (lf 11074084997) (lf 3219847) (lf 1044956066809086032) (lf 11074084997)) (node (lf 1368227) (lf 6346382606463792283672) (lf 1368227) (lf 1368227)) (node (lf 7315480589) (lf 981901273039798344) (lf 7315480589) (lf 7315480589)) (node (lf 8389500973) (lf 7305649320498383061004) (lf 8389500973) (lf 8389500973))) (node (node (lf 86321394720901) (lf 878297595318222876) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926672416811) (lf 6420241642551826022428) (lf 59926672416811) (lf 59926672416811)) (node (lf 5704818709) (lf 1062926485121916940) (lf 5704818709) (lf 5704818709)) (node (lf 13872528070710259417144) (lf 7305658332095684329492) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 117108525670547) (lf 963877534318641198) (lf 117108525670547) (lf 117108525670547)) (node (lf 1387139474911428628) (lf 981886979388424232) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 8389369947) (lf 909835982755938374) (lf 8389369947) (lf 8389369947)) (node (lf 3211543) (lf 8560090981101837107236) (lf 3211543) (lf 3211543))) (node (node (lf 8043618171440365453450) (lf 1135043458626453624) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 680003) (lf 9298086849239174463532) (lf 680003) (lf 680003)) (node (lf 1990819) (lf 7305649318299359805448) (lf 1990819) (lf 1990819)) (node (lf 3227975) (lf 8117477213021594533930) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11208302727) (lf 734172510832263184) (lf 11208302727) (lf 11208302727)) (node (lf 88858040197222780681601030) (lf 6420241640352802766872) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100949364644900102929465358) (lf 9298113889528636407886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911023) (lf 765688907835981836) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 107213926793256) (lf 13892722831) (lf 13892722831)) (node (lf 11611185293) (lf 7895990175650529263644) (lf 11611185293) (lf 11611185293)) (node (lf 14430134471) (lf 1004423673115541524) (lf 14430134471) (lf 14430134471)) (node (lf 16846315739) (lf 8560090972305744085012) (lf 16846315739) (lf 16846315739))) (node (node (lf 84023517546404981246148614) (lf 1135014320695902262) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1107986675685179542) (lf 963886874261880872) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 123709890977949) (lf 115455096930384) (lf 123709890977949) (lf 123709890977949)) (node (lf 3178789) (lf 909817290051633188) (lf 3178789) (lf 3178789))) (node (node (lf 10537312397) (lf 783705503087001616) (lf 10537312397) (lf 10537312397)) (node (lf 56630687948871) (lf 819750794525327406) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638241445) (lf 765686708812726280) (lf 15638241445) (lf 15638241445)) (node (lf 3178833) (lf 1044942872669356080) (lf 3178833) (lf 3178833)))) (node (node (node (lf 79791760605869319544422404) (lf 963877532305375248) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833174537) (lf 8043564126041450856472) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750412305) (lf 9150593986731289870426) (lf 53331750412305) (lf 53331750412305)) (node (lf 16309182643) (lf 7453367388276404027404) (lf 16309182643) (lf 16309182643))) (node (node (lf 82209907429036952849072140) (lf 136352529055784) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 131403384938639) (lf 9298167905236374257692) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711950489) (lf 990882084351082532) (lf 16711950489) (lf 16711950489)) (node (lf 1056863) (lf 747687701318516772) (lf 1056863) (lf 1056863))) (node (node (lf 10330428900450345598984) (lf 116559171977288) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16711622809) (lf 783720897994670124) (lf 16711622809) (lf 16711622809)) (node (lf 778331) (lf 5460866824533992112136) (lf 778331) (lf 778331)) (node (lf 3391789) (lf 990883183661023270) (lf 3391789) (lf 3391789))) (node (node (lf 1319063) (lf 8043555114444149587984) (lf 1319063) (lf 1319063)) (node (lf 40136939708425) (lf 1135002771931070510) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781959) (lf 7231952413996934955016) (lf 16577781959) (lf 16577781959)) (node (lf 3359067) (lf 8117459203021131530290) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 882806687403638840) (lf 77978150488493595035746308)) (node (lf 1826971) (lf 7600842263873569800208) (lf 1826971) (lf 1826971)) (node (lf 44535120437257) (lf 7896161322331974303790) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500509225) (lf 7305793433487435923464) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 684626317392527492) (lf 1116999919636250640) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57727649128485) (lf 7822239225953552613400) (lf 57727649128485) (lf 57727649128485)) (node (lf 12396644407632502259728) (lf 666607518017028104) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389599317) (lf 891789697402585100) (lf 8389599317) (lf 8389599317))) (node (node (lf 720655664502898824) (lf 819749701120606252) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 26941189365801) (lf 927836086473162792) (lf 26941189365801) (lf 26941189365801)) (node (lf 136354475983000) (lf 882796792805621798) (lf 136354475983000) (lf 136354475983000)) (node (lf 115457138689183988937637950) (lf 7453232293481722200100) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10268893321) (lf 123158389325896) (lf 10268893321) (lf 10268893321)) (node (lf 11585104751532957909018) (lf 8264925065921484406828) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1827031) (lf 6567671468958578475016) (lf 1827031) (lf 1827031)) (node (lf 3457327) (lf 8560090982201348735014) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1089541) (lf 3285391) (lf 990899676335702084) (lf 1089541)) (node (lf 1319065) (lf 8265096187314162008080) (lf 1319065) (lf 1319065)) (node (lf 1053962173196812426) (lf 9298086854736732602422) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15906726091) (lf 6272559594774731063308) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624369291) (lf 954846689523949592) (lf 13624369291) (lf 13624369291)) (node (lf 90068884478223274941366282) (lf 783712100156768284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929206032956583854226) (lf 1004410478438940684) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130791) (lf 6789140490831622602772) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 1116987276527599660) (lf 12013756563) (lf 12013756563)) (node (lf 1089971177395601554) (lf 837769590141796392) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407790235) (lf 909834883244310596) (lf 138003407790235) (lf 138003407790235)) (node (lf 3350935) (lf 828752495148138532) (lf 3350935) (lf 3350935))) (node (node (lf 3959644171) (lf 1117010368419266646) (lf 3959644171) (lf 3959644171)) (node (lf 2072749) (lf 9297996777246626889772) (lf 2072749) (lf 2072749)) (node (lf 1990885) (lf 666607517010395144) (lf 1990885) (lf 1990885)) (node (lf 3506491) (lf 828755793683021866) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 88255274378863047984037892) (lf 783709901133512728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6241787917) (lf 1008923970718318664) (lf 6241787917) (lf 6241787917)) (node (lf 16980484269) (lf 747674507178983436) (lf 16980484269) (lf 16980484269))) (node (node (lf 774698310208405636) (lf 927848736091652124) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926672416805) (lf 7822194192156302082076) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510330785941) (lf 122605479002132) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905708339384) (lf 882786895388868628) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 7822122132367603810436) (lf 1116999921649516590) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 93696104730989123407757334) (lf 116553870278696) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555767837) (lf 1044943972181205062) (lf 53332555767837) (lf 53332555767837)) (node (lf 3490073) (lf 8560118002699601379364) (lf 3490073) (lf 3490073))) (node (node (lf 10478164982626875817996) (lf 6862873421732043227152) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1613893) (lf 9298113870836938735660) (lf 1613893) (lf 1613893)) (node (lf 860261) (lf 8707601867903835865096) (lf 860261) (lf 860261)) (node (lf 3457353) (lf 97861903990832) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355901063) (lf 878296495001272336) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981531652258) (lf 7822194189957278826520) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 131405532717199) (lf 8265123242996786741326) (lf 131405532717199) (lf 131405532717199)) (node (lf 1949932) (lf 882782497342357516) (lf 1949932) (lf 1949932))) (node (node (lf 13892968591) (lf 107214597963816) (lf 13892968591) (lf 13892968591)) (node (lf 1433647) (lf 8264979100320919928860) (lf 1433647) (lf 1433647)) (node (lf 16577650839) (lf 90166329212964) (lf 16577650839) (lf 16577650839)) (node (lf 9298289549712696230074) (lf 8117450179329202356244) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642899) (lf 963872585778118714) (lf 14429642899) (lf 14429642899)) (node (lf 8120639543) (lf 1008923970718318632) (lf 8120639543) (lf 8120639543)) (node (lf 123709890928797) (lf 129749620613200) (lf 123709890928797) (lf 123709890928797)) (node (lf 3326245) (lf 990882084149657636) (lf 3326245) (lf 3326245))) (node (node (lf 270363) (lf 954842291477217296) (lf 270363) (lf 270363)) (node (lf 98531217785703672605851654) (lf 837765193034842158) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 891787497708060680) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 990902974870536240) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 909828285167910968) (lf 1335429)) (node (lf 1318945) (lf 9297942718657935556624) (lf 1318945) (lf 1318945)) (node (lf 12101424440460528091144) (lf 9298113871936450363438) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 108807751456828358694338600) (lf 8707745983091911983112) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 83572548509828) (lf 89620398538776) (lf 83572548509828) (lf 83572548509828)) (node (lf 31339370061833) (lf 927825091357114392) (lf 31339370061833) (lf 31339370061833)) (node (lf 102158438002440724053245970) (lf 882780300131205128) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1024101) (lf 8560199054298754662412) (lf 1024101) (lf 1024101))) (node (node (lf 87970662154376) (lf 94568939323436) (lf 87970662154376) (lf 87970662154376)) (node (lf 1369121227842879528) (lf 1008900880973791272) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 51133398212635) (lf 990885382885965866) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023647) (lf 765702099828031524) (lf 2023647) (lf 2023647))) (node (node (lf 101715094446217) (lf 1008919577168183374) (lf 101715094446217) (lf 101715094446217)) (node (lf 12550824091) (lf 819749695013699628) (lf 12550824091) (lf 12550824091)) (node (lf 12986944728738600452128) (lf 8117197971152999383048) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3244337) (lf 7453367402570055188518) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3309941) (lf 909835981749305414) (lf 2483134469)) (node (lf 1843361) (lf 8265105194513416765456) (lf 1843361) (lf 1843361)) (node (lf 7315529803) (lf 8265069188806141919290) (lf 7315529803) (lf 7315529803)) (node (lf 16846250187) (lf 8707529812508821061644) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559941) (lf 1116999920173121560) (lf 15944059559941) (lf 15944059559941)) (node (lf 8633913991695816810658) (lf 927827290380107804) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 6241820755) (lf 76972189941772) (lf 6241820755) (lf 6241820755)) (node (lf 16577880247) (lf 738671708118220820) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946329107) (lf 1135014320024813612) (lf 1946329107) (lf 1946329107)) (node (lf 3422855189) (lf 1008906378532012072) (lf 3422855189) (lf 3422855189)) (node (lf 9224371956933029609626) (lf 945863680263340100) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326217) (lf 990882084149395492) (lf 3326217) (lf 3326217))) (node (node (lf 10537361547) (lf 1117012567442522202) (lf 10537361547) (lf 10537361547)) (node (lf 516151) (lf 981879282807144492) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 8707529810309797806088) (lf 1990887) (lf 1990887)) (node (lf 3178821) (lf 7453286339975785627690) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1105927) (lf 89619861889040) (lf 1105927) (lf 1105927)) (node (lf 125355399856260) (lf 927825091356852248) (lf 125355399856260) (lf 125355399856260)) (node (lf 7315431437) (lf 1117015860944044104) (lf 7315431437) (lf 7315431437)) (node (lf 7449731119) (lf 8560036924712169029644) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 981891931620196380) (lf 1171471) (lf 1171471)) (node (lf 11068532859376786243596) (lf 9150359765465805717532) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510330671253) (lf 1004411578487455764) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255332411) (lf 945837291111579668) (lf 8255332411) (lf 8255332411))) (node (node (lf 954848893111279748) (lf 878304194132918326) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 101717107859607) (lf 136347495497768) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369941) (lf 945866978798223434) (lf 8389369941) (lf 8389369941)) (node (lf 3473693) (lf 7748515306650433257508) (lf 3473693) (lf 3473693))) (node (node (lf 10537361549) (lf 702640709391581200) (lf 10537361549) (lf 10537361549)) (node (lf 116561454579844) (lf 8265123224305089069100) (lf 116561454579844) (lf 116561454579844)) (node (lf 7315693637) (lf 7231871349203642138632) (lf 7315693637) (lf 7315693637)) (node (lf 3457357) (lf 1044936275599491120) (lf 3457357) (lf 3457357)))) (node (node (node (lf 22541666164743) (lf 878304191582781456) (lf 22541666164743) (lf 22541666164743)) (node (lf 26940786663461) (lf 9150359763266782461976) (lf 26940786663461) (lf 26940786663461)) (node (lf 1071978770998018190) (lf 9298167932724164952142) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 942163) (lf 1044912086343614476) (lf 942163) (lf 942163))) (node (node (lf 26939175854089) (lf 13086818344) (lf 26939175854089) (lf 26939175854089)) (node (lf 91276186993368266130636814) (lf 8043735265026314502172) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14430150809) (lf 891802892548751396) (lf 14430150809) (lf 14430150809)) (node (lf 139105067180253) (lf 945837291111841812) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7896026202252887867526) (lf 1008913531397734458) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825541145) (lf 1117012562409111592) (lf 3825541145) (lf 3825541145)) (node (lf 1008927827197329564) (lf 1062964968028889170) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326247) (lf 8560280132286187012132) (lf 3326247) (lf 3326247))) (node (node (lf 221207) (lf 6420241635954756255760) (lf 221207) (lf 221207)) (node (lf 1035945575865442498) (lf 9297996778346138517550) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 6912794663) (lf 1044909887320358920) (lf 6912794663) (lf 6912794663)) (node (lf 3277139) (lf 127550328799280) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335431) (lf 3228003) (lf 1062950674377605176) (lf 1335431)) (node (lf 2214797329) (lf 1008885487811231760) (lf 2214797329) (lf 2214797329)) (node (lf 6107553867) (lf 9150566940944269787182) (lf 6107553867) (lf 6107553867)) (node (lf 136355080093924) (lf 8707773004689676255240) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5033517067) (lf 783715955561054232) (lf 5033517067) (lf 5033517067)) (node (lf 89464347826477860678565896) (lf 7822347312344609701912) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 133605092925651) (lf 945830694914506760) (lf 133605092925651) (lf 133605092925651)) (node (lf 8121147507) (lf 1044912086343876620) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570224147) (lf 954857689941966892) (lf 5570224147) (lf 5570224147)) (node (lf 3959873587) (lf 837765192095219752) (lf 3959873587) (lf 3959873587)) (node (lf 104576584825607806998102042) (lf 120952655151152) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8658034785) (lf 7305676355290286866468) (lf 8658034785) (lf 8658034785))) (node (node (lf 10805780617) (lf 1135020368882270286) (lf 10805780617) (lf 10805780617)) (node (lf 16845856923) (lf 8043600165833586163756) (lf 16845856923) (lf 16845856923)) (node (lf 15101304993) (lf 6124985639985762959368) (lf 15101304993) (lf 15101304993)) (node (lf 3408183) (lf 8560181054193896308774) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 1044946171204337738) (lf 4630814725)) (node (lf 352291) (lf 9298140877041540218896) (lf 352291) (lf 352291)) (node (lf 5033730061) (lf 1008919572671742024) (lf 5033730061) (lf 5033730061)) (node (lf 8389501035) (lf 6567779557548658819084) (lf 8389501035) (lf 8389501035))) (node (node (lf 3020136461) (lf 774708756574732316) (lf 3020136461) (lf 3020136461)) (node (lf 1417261) (lf 1008892084880736284) (lf 1417261) (lf 1417261)) (node (lf 5704933397) (lf 1004423672578670604) (lf 5704933397) (lf 5704933397)) (node (lf 2039929) (lf 8707601874500905631764) (lf 2039929) (lf 2039929))) (node (node (lf 5704458261) (lf 878304193596047406) (lf 5704458261) (lf 5704458261)) (node (lf 466981) (lf 927843783054671912) (lf 466981) (lf 466981)) (node (lf 68725987057755) (lf 1044957722250641476) (lf 68725987057755) (lf 68725987057755)) (node (lf 3457297) (lf 7231925407792333471780) (lf 3457297) (lf 3457297))) (node (node (lf 12550627467) (lf 1117015865977405536) (lf 12550627467) (lf 12550627467)) (node (lf 565315) (lf 7822347323339725979692) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 6567779555349635563528) (lf 1925315) (lf 1925315)) (node (lf 3342661) (lf 8707664936990316838954) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4765048839) (lf 102265520676922) (lf 4765048839) (lf 4765048839)) (node (lf 30239321546759) (lf 1008889885857480728) (lf 30239321546759) (lf 30239321546759)) (node (lf 1695823) (lf 8043735292514105196622) (lf 1695823) (lf 1695823)) (node (lf 1958063) (lf 6789167508031340363788) (lf 1958063) (lf 1958063))) (node (node (lf 9731956875) (lf 1134996726765027356) (lf 9731956875) (lf 9731956875)) (node (lf 11611234445) (lf 783712101901647900) (lf 11611234445) (lf 11611234445)) (node (lf 12617996332616565440534) (lf 945837291984273428) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16980599019) (lf 7231925398996240449556) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691175955) (lf 1008906383028650038) (lf 3691175955) (lf 3691175955)) (node (lf 828762948696850582) (lf 1008919572671741992) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 105181121531399715726983196) (lf 1044957722653294666) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3440927) (lf 891802891542118436) (lf 3440927) (lf 3440927))) (node (node (lf 121506840682645) (lf 9150287701274697891856) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 9298167914032467279916) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 8117315064743311228936) (lf 6778560549) (lf 6778560549)) (node (lf 3440975) (lf 107757508788272) (lf 3440975) (lf 3440975)))) (node (node (node (lf 40134926082057) (lf 927848735286345744) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061863) (lf 7600842268271616311320) (lf 31339370061863) (lf 31339370061863)) (node (lf 5436465169) (lf 9150593983432754987092) (lf 5436465169) (lf 5436465169)) (node (lf 16577880243) (lf 7231952416195958210572) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398537) (lf 119859854393384) (lf 44533509398537) (lf 44533509398537)) (node (lf 91277957943849737030778894) (lf 8265123215508996046876) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16711950549) (lf 122606553006116) (lf 16711950549) (lf 16711950549)) (node (lf 139105000063196) (lf 8560280123490093989908) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 10330320810210796666888) (lf 1135014320964337722) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12416639129) (lf 1135043453861691432) (lf 12416639129) (lf 12416639129)) (node (lf 1135030266232471708) (lf 1062972122370768988) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3244331) (lf 882796790993518630) (lf 3244331) (lf 3244331))) (node (node (lf 778263) (lf 7600833256674315042832) (lf 778263) (lf 778263)) (node (lf 8486466157489704943750) (lf 981880382318772270) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15638257831) (lf 801715505831755784) (lf 15638257831) (lf 15638257831)) (node (lf 3424599) (lf 8560118010396182773810) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597579) (lf 3178857) (lf 8117477227315245695044) (lf 1597579)) (node (lf 10805813393) (lf 8265069165716397735952) (lf 10805813393) (lf 10805813393)) (node (lf 120410416439435) (lf 9298276001523035996206) (lf 120410416439435) (lf 120410416439435)) (node (lf 8255266859) (lf 1062924286098538504) (lf 8255266859) (lf 8255266859))) (node (node (lf 13624254603) (lf 89620398800920) (lf 13624254603) (lf 13624254603)) (node (lf 58827831877675) (lf 9150539907251877609496) (lf 58827831877675) (lf 58827831877675)) (node (lf 133605092909203) (lf 1062924286098661384) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986896951) (lf 6125057704176870785044) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013707411) (lf 981891932693938220) (lf 12013707411) (lf 12013707411)) (node (lf 133603213631667) (lf 981880382318559272) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733373595) (lf 882806688410271800) (lf 121510733373595) (lf 121510733373595)) (node (lf 3260675) (lf 8117333094534983532580) (lf 3260675) (lf 3260675))) (node (node (lf 1946378259) (lf 1135023667417153620) (lf 1946378259) (lf 1946378259)) (node (lf 2072763) (lf 837764093523214380) (lf 2072763) (lf 2072763)) (node (lf 942187) (lf 6789068426640514777096) (lf 942187) (lf 942187)) (node (lf 3359035) (lf 990883183661285414) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 1062970465587003472) (lf 13221568645)) (node (lf 1400995) (lf 6420169582758764707864) (lf 1400995) (lf 1400995)) (node (lf 6241787973) (lf 1008922871206674504) (lf 6241787973) (lf 6241787973)) (node (lf 16980484331) (lf 7453223273088327909388) (lf 16980484331) (lf 16980484331))) (node (node (lf 95117487743109) (lf 878301993364799516) (lf 95117487743109) (lf 95117487743109)) (node (lf 24741897609229) (lf 6715389547731715719196) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832804051) (lf 1062972117002059788) (lf 14832804051) (lf 14832804051)) (node (lf 16712130793) (lf 8560036929110215540756) (lf 16712130793) (lf 16712130793))) (node (node (lf 117108525703317) (lf 981891932828155950) (lf 117108525703317) (lf 117108525703317)) (node (lf 1499191) (lf 1008908577555300392) (lf 1499191) (lf 1499191)) (node (lf 6241869853) (lf 108858027147334) (lf 6241869853) (lf 6241869853)) (node (lf 3375385) (lf 8707664933691781955620) (lf 3375385) (lf 3375385))) (node (node (lf 1286173) (lf 684626310882066448) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 7896161321232462676012) (lf 1614019) (lf 1614019)) (node (lf 1597603) (lf 7453223270889304653832) (lf 1597603) (lf 1597603)) (node (lf 3260743) (lf 990885382684540970) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13355786375) (lf 878287698908119056) (lf 13355786375) (lf 13355786375)) (node (lf 88859811084653856798556166) (lf 6715389545532692463640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644900102929432590) (lf 8043744299713359953998) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040714415) (lf 8560054939110678544396) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 95668450738216) (lf 11745222795) (lf 11745222795)) (node (lf 15906218149) (lf 8264925057125391384604) (lf 15906218149) (lf 15906218149)) (node (lf 16577650899) (lf 1044916484390510612) (lf 16577650899) (lf 16577650899)) (node (lf 16846315707) (lf 8707664924895688933396) (lf 16846315707) (lf 16846315707))) (node (node (lf 10268893319) (lf 107214866546746) (lf 10268893319) (lf 10268893319)) (node (lf 1107986125593821334) (lf 1008922871206674472) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 139103053766869) (lf 120952655151184) (lf 139103053766869) (lf 139103053766869)) (node (lf 3195173) (lf 8117477209723059650596) (lf 3195173) (lf 3195173))) (node (node (lf 121506572181645) (lf 819734300642836496) (lf 121506572181645) (lf 121506572181645)) (node (lf 47834057990151) (lf 7600878309163263246382) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906676933) (lf 8707628889501600137224) (lf 15906676933) (lf 15906676933)) (node (lf 3211601) (lf 1062957271447273520) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605869320014209028) (lf 981874338628845584) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57728185999399) (lf 8264925054926368129048) (lf 57728185999399) (lf 57728185999399)) (node (lf 6510223433) (lf 9298167939321234718810) (lf 6510223433) (lf 6510223433)) (node (lf 1126035163082014898) (lf 882782498147827724) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 82209907429036952849072136) (lf 138549404860456) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 96218677297294) (lf 783720896249823272) (lf 96218677297294) (lf 96218677297294)) (node (lf 136354475983060) (lf 1004423674189283364) (lf 136354475983060) (lf 136354475983060)) (node (lf 1007735) (lf 6567788577942053109796) (lf 1007735) (lf 1007735))) (node (node (lf 10330428900450345582600) (lf 116561319460936) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 136351858475160) (lf 7600842279266732589100) (lf 136351858475160) (lf 136351858475160)) (node (lf 778327) (lf 6051162634893771505672) (lf 778327) (lf 778327)) (node (lf 3457325) (lf 1044926379994775590) (lf 3457325) (lf 3457325))) (node (node (lf 1319055) (lf 8264916043329066860560) (lf 1319055) (lf 1319055)) (node (lf 57729796874311) (lf 7822347324439237607470) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 7305739390291907379208) (lf 16577781927) (lf 16577781927)) (node (lf 3391835) (lf 8117477217419641045042) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 1106053) (lf 3440993) (lf 8560172056890246201400) (lf 1106053)) (node (lf 1237135) (lf 7822203192758487072784) (lf 1237135) (lf 1237135)) (node (lf 57729259970569) (lf 8043735274921919152174) (lf 57729259970569) (lf 57729259970569)) (node (lf 13282196222757368004680) (lf 7453367386077380771848) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 79174032212100) (lf 1134996725959720976) (lf 79174032212100) (lf 79174032212100)) (node (lf 31338833158153) (lf 9150404799263056248856) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 1004384089891045384) (lf 1728595) (lf 1728595)) (node (lf 1024121) (lf 8117459182130410602508) (lf 1024121) (lf 1024121))) (node (node (lf 720655664502898824) (lf 878301994438541356) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 26941189365777) (lf 954857684640038952) (lf 26941189365777) (lf 26941189365777)) (node (lf 136354475966616) (lf 91265841102886) (lf 136354475966616) (lf 136354475966616)) (node (lf 2056439) (lf 747687703466000420) (lf 2056439) (lf 2056439))) (node (node (lf 12416393367) (lf 136352529055816) (lf 12416393367) (lf 12416393367)) (node (lf 11585104751532957843482) (lf 9150368781461153497132) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827023) (lf 6789032397843495747592) (lf 1827023) (lf 1827023)) (node (lf 3506479) (lf 7231952430489609371686) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1044942872669454404) (lf 1409359877)) (node (lf 15100813465) (lf 9150539902853831098384) (lf 15100813465) (lf 15100813465)) (node (lf 8634058124478159274122) (lf 8265105215404137693238) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 666609713886167052) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 963859940656201752) (lf 13624500363) (lf 13624500363)) (node (lf 90068884532266470469812234) (lf 819740897712603164) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206034056095482002) (lf 891789698409218060) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 7231862348601457147924) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 1116987273641484332) (lf 14161240211) (lf 14161240211)) (node (lf 1089973376418857106) (lf 100060390408232) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675210) (lf 1004413780731969604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178761) (lf 882795691481890852) (lf 3178761) (lf 3178761))) (node (node (lf 6107127819) (lf 1135024766928781398) (lf 6107127819) (lf 6107127819)) (node (lf 2072733) (lf 927836086473392172) (lf 2072733) (lf 2072733)) (node (lf 1876163) (lf 7748299118475156291592) (lf 1876163) (lf 1876163)) (node (lf 3522875) (lf 93463857463338) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 125905692565637) (lf 819738698689347608) (lf 125905692565637) (lf 125905692565637)) (node (lf 7315529741) (lf 1117010363385823304) (lf 7315529741) (lf 7315529741)) (node (lf 1135037413930598572) (lf 6789149493632830849036) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 774704907479523466) (lf 954870333855924252) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 59926672416781) (lf 7895981168451274506268) (lf 59926672416781) (lf 59926672416781)) (node (lf 14832804037) (lf 1004400583371014164) (lf 14832804037) (lf 14832804037)) (node (lf 2056315) (lf 891794094777827348) (lf 2056315) (lf 2056315))) (node (node (lf 954848893111279762) (lf 1135002774548742190) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 101717107957927) (lf 117653516124200) (lf 101717107957927) (lf 101717107957927)) (node (lf 8389402717) (lf 1062958370959122502) (lf 8389402717) (lf 8389402717)) (node (lf 3375389) (lf 7305793448880598712356) (lf 3375389) (lf 3375389))) (node (node (lf 10478164980977407000588) (lf 684626313029550096) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5704851525) (lf 8265105209906579554348) (lf 5704851525) (lf 5704851525)) (node (lf 7047258181) (lf 747672308155727880) (lf 7047258181) (lf 7047258181)) (node (lf 3244363) (lf 1044932977064558640) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13356032135) (lf 878297594512916496) (lf 13356032135) (lf 13356032135)) (node (lf 1035923583015338118) (lf 7895981166252251250712) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998051014) (lf 9150566958536455831630) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1949928) (lf 909804095509233676) (lf 1949928) (lf 1949928))) (node (node (lf 7600842263877932630150) (lf 102265520603176) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 26941189349415) (lf 981870486714122268) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798001593970114710) (lf 1004400584444756004) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072701) (lf 8560172037099036901396) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 981886984287633466) (lf 12282159239) (lf 12282159239)) (node (lf 31339772715033) (lf 1117010363385823272) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218653) (lf 990907373118521426) (lf 139103322218653) (lf 139103322218653)) (node (lf 3162407) (lf 1044925280483409956) (lf 3162407) (lf 3162407))) (node (node (lf 270359) (lf 1008885487810969616) (lf 270359) (lf 270359)) (node (lf 98531217821732469624815622) (lf 7822257252446690033710) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 909801896485978120) (lf 7047274567) (lf 7047274567)) (node (lf 3162451) (lf 1062960569982206000) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 8707773031077955321912) (lf 1597573)) (node (lf 2214830105) (lf 9150422809263519252496) (lf 2214830105) (lf 2214830105)) (node (lf 12101532530700077023240) (lf 9150548926545760272430) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 13282196222757233557544) (lf 891787498379329544) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1138699) (lf 107212584583192) (lf 1138699) (lf 1138699)) (node (lf 57728186064937) (lf 954846689523990552) (lf 57728186064937) (lf 57728186064937)) (node (lf 102158438020455122562727954) (lf 1004410478170505224) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1024085) (lf 8707773006888699510796) (lf 1024085) (lf 1024085))) (node (node (lf 1204243) (lf 107213927022636) (lf 1204243) (lf 1204243)) (node (lf 1369121227842846736) (lf 1116987273641295912) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 50033349713947) (lf 1004423674591936554) (lf 50033349713947) (lf 50033349713947)) (node (lf 1958111) (lf 6567806592340562624548) (lf 1958111) (lf 1958111))) (node (node (lf 10268876937) (lf 1008919579315667022) (lf 10268876937) (lf 10268876937)) (node (lf 16845856947) (lf 7600878308063751618604) (lf 16845856947) (lf 16845856947)) (node (lf 12987084341976450695200) (lf 8559919828922833928200) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3391797) (lf 882796791798988838) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3252619) (lf 990900775847329862) (lf 4630618117)) (node (lf 1335331) (lf 9150548910053085855760) (lf 1335331) (lf 1335331)) (node (lf 5436432397) (lf 8265123232001670463546) (lf 5436432397) (lf 5436432397)) (node (lf 16846250155) (lf 6125057699778824273932) (lf 16846250155) (lf 16846250155))) (node (node (lf 24740957921293) (lf 1135014318682636312) (lf 24740957921293) (lf 24740957921293)) (node (lf 8633859947400709554314) (lf 954848888546983964) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 51132995624981) (lf 122604942393356) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 7748371182666264117268) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946361877) (lf 819750800632234030) (lf 1946361877) (lf 1946361877)) (node (lf 417829) (lf 1116992771199516712) (lf 417829) (lf 417829)) (node (lf 9224371956382669815962) (lf 990899676537126980) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3375377) (lf 1044925280483147812) (lf 3375377) (lf 3375377))) (node (node (lf 12550643867) (lf 1135026963804553306) (lf 12550643867) (lf 12550643867)) (node (lf 516143) (lf 1008900880974020652) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 6125057697579801018376) (lf 1892547) (lf 1892547)) (node (lf 3195205) (lf 801734197529428010) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2617319431) (lf 94568939282476) (lf 2617319431) (lf 2617319431)) (node (lf 1026915284114751620) (lf 954846689523728408) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7315628045) (lf 1135030259721961544) (lf 7315628045) (lf 7315628045)) (node (lf 1958123) (lf 8707610877302113878028) (lf 1958123) (lf 1958123))) (node (node (lf 3154255887) (lf 1008895937198424092) (lf 3154255887) (lf 3154255887)) (node (lf 11611234469) (lf 9297933718055750565916) (lf 11611234469) (lf 11611234469)) (node (lf 990909030104334484) (lf 909808494965243924) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8255266875) (lf 1044916484390125588) (lf 8255266875) (lf 8255266875))) (node (node (lf 1237015) (lf 107214598111286) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 138546787188776) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820701) (lf 990902975072010314) (lf 6241820701) (lf 6241820701)) (node (lf 3490077) (lf 8117450188125295378468) (lf 3490077) (lf 3490077))) (node (node (lf 121506572230797) (lf 6346382602065745772560) (lf 121506572230797) (lf 121506572230797)) (node (lf 125357547602052) (lf 9150566939844758159404) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315693605) (lf 7305658325498614562824) (lf 7315693605) (lf 7315693605)) (node (lf 3539277) (lf 1062950674377408560) (lf 3539277) (lf 3539277)))) (node (node (node (lf 22541666230281) (lf 89619861930000) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174565) (lf 9297933715856727310360) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092016033906830) (lf 9298276019115222040654) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 942131) (lf 1062926485121531916) (lf 942131) (lf 942131))) (node (node (lf 26939175837705) (lf 113262784528424) (lf 26939175837705) (lf 26939175837705)) (node (lf 91277957943850287122169894) (lf 8265096193911231774748) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16711950551) (lf 1004411579561197604) (lf 16711950551) (lf 16711950551)) (node (lf 16980599021) (lf 990873288056635412) (lf 16980599021) (lf 16980599021))) (node (node (lf 1253401) (lf 1116994973108994106) (lf 1253401) (lf 1253401)) (node (lf 8120639529) (lf 1135026961187029032) (lf 8120639529) (lf 8120639529)) (node (lf 9298167940976811344028) (lf 1044956066809110620) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3424553) (lf 8707854084876131860516) (lf 3424553) (lf 3424553))) (node (node (lf 221199) (lf 6715389541134645952528) (lf 221199) (lf 221199)) (node (lf 963883583311200390) (lf 927837185985019950) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040927463) (lf 1062924286098276360) (lf 16040927463) (lf 16040927463)) (node (lf 3293523) (lf 129749620490288) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1597575) (lf 3260771) (lf 891820483728162884) (lf 1597575)) (node (lf 6509830169) (lf 1116971880478736400) (lf 6509830169) (lf 6509830169)) (node (lf 50033081278475) (lf 9298140893534214635566) (lf 50033081278475) (lf 50033081278475)) (node (lf 1925227) (lf 945830694042075144) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 878297595049787416) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 8265069170114444247064) (lf 1400875) (lf 1400875)) (node (lf 133605361361107) (lf 990866691188293640) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121147495) (lf 1062926485121794060) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570453523) (lf 954870334929666092) (lf 5570453523) (lf 5570453523)) (node (lf 3959840787) (lf 95662343831592) (lf 3959840787) (lf 3959840787)) (node (lf 121510733439179) (lf 122610311200816) (lf 121510733439179) (lf 121510733439179)) (node (lf 3162371) (lf 7453250307880231714852) (lf 3162371) (lf 3162371))) (node (node (lf 12416458905) (lf 1008922875703066708) (lf 12416458905) (lf 12416458905)) (node (lf 1126002723126591642) (lf 8264961094718503436332) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709958095008) (lf 6272559592575707807752) (lf 123709958095008) (lf 123709958095008)) (node (lf 3424567) (lf 909818389563260966) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 1062960569982255178) (lf 9463472261)) (node (lf 417827) (lf 9298275985030361579536) (lf 417827) (lf 417827)) (node (lf 7315628107) (lf 1135020364117164104) (lf 7315628107) (lf 7315628107)) (node (lf 68726792478765) (lf 6789140486433576091660) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 86321394720907) (lf 878296495806578716) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941055131685) (lf 1116978477548240924) (lf 26941055131685) (lf 26941055131685)) (node (lf 6241820741) (lf 1044912086343999500) (lf 6241820741) (lf 6241820741)) (node (lf 8658034793) (lf 747678905225494548) (lf 8658034793) (lf 8658034793))) (node (node (lf 1946329093) (lf 107214061240366) (lf 1946329093) (lf 1946329093)) (node (lf 466965) (lf 954865381221548072) (lf 466965) (lf 466965)) (node (lf 53332555816989) (lf 1062957271447494724) (lf 53332555816989) (lf 53332555816989)) (node (lf 3490065) (lf 7305712384087305895972) (lf 3490065) (lf 3490065))) (node (node (lf 14698111115) (lf 1135030262339436640) (lf 14698111115) (lf 14698111115)) (node (lf 581699) (lf 8265069181109560524844) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 6789140484234552836104) (lf 1925283) (lf 1925283)) (node (lf 3162439) (lf 882798990822244394) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9597689991) (lf 734170311808974864) (lf 9597689991) (lf 9597689991)) (node (lf 56628540153895) (lf 1116976278524985368) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535523139655) (lf 8265096221399022469198) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943823) (lf 7231889365801174908940) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956871) (lf 1135014318951071772) (lf 9731956871) (lf 9731956871)) (node (lf 15906218155) (lf 7600842270470639566876) (lf 15906218155) (lf 15906218155)) (node (lf 12618104422856248672278) (lf 1004418175557320724) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980599003) (lf 7305712375291212873748) (lf 16980599003) (lf 16980599003))) (node (node (lf 3691175943) (lf 1008913531129298998) (lf 3691175943) (lf 3691175943)) (node (lf 1107986675685277862) (lf 1117005965339246632) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123709890978005) (lf 1062960569982378058) (lf 123709890978005) (lf 123709890978005)) (node (lf 3490079) (lf 8560181053094384680996) (lf 3490079) (lf 3490079))) (node (node (lf 10805813389) (lf 9297861653864642740240) (lf 10805813389) (lf 10805813389)) (node (lf 47834058006599) (lf 9298276000423524368428) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709733) (lf 8560036922513145774088) (lf 15906709733) (lf 15906709733)) (node (lf 3457359) (lf 945863679390810160) (lf 3457359) (lf 3457359)))) (node (node (node (lf 79791760533807327459983364) (lf 954852740864573456) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663433) (lf 7822203197156533583896) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750412361) (lf 9298167936022699835476) (lf 53331750412361) (lf 53331750412361)) (node (lf 16846315731) (lf 828739302619283468) (lf 16846315731) (lf 16846315731))) (node (node (lf 82209907356971112272592904) (lf 123156241842216) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 96218744414351) (lf 9298140883638609985564) (lf 96218744414351) (lf 96218744414351)) (node (lf 15101239449) (lf 945846088077295652) (lf 15101239449) (lf 15101239449)) (node (lf 1056891) (lf 8707854076080038838292) (lf 1056891) (lf 1056891))) (node (node (lf 10330428900450345598996) (lf 113260637044808) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622839) (lf 6715398563727063498796) (lf 16711622839) (lf 16711622839)) (node (lf 1826911) (lf 1062977062656868447) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 891803990382477350) (lf 3309867) (lf 3309867))) (node (node (lf 86441664369572614215221262) (lf 7822194185559232315408) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 44535120453701) (lf 1008901980485648430) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040911047) (lf 8117369107938839773192) (lf 16040911047) (lf 16040911047)) (node (lf 3473751) (lf 882803388868755506) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1335443) (lf 3211625) (lf 8560199085085080240196) (lf 1335443)) (node (lf 1319069) (lf 9298086833846011674640) (lf 1319069) (lf 1319069)) (node (lf 1053962173398212802) (lf 8264979114614571089974) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7181262891) (lf 8707854069482969071624) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 107212584845336) (lf 11476787339) (lf 11476787339)) (node (lf 32438747488267) (lf 9298113859841822457880) (lf 32438747488267) (lf 32438747488267)) (node (lf 8929206034056162730178) (lf 666609717040283660) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986798647) (lf 6272631656766815633428) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 1008900885470511148) (lf 14161191059) (lf 14161191059)) (node (lf 133602945163411) (lf 1008901980485435432) (lf 133602945163411) (lf 133602945163411)) (node (lf 138003542139035) (lf 101161445752888) (lf 138003542139035) (lf 138003542139035)) (node (lf 3285391) (lf 8560054952304818077732) (lf 3285391) (lf 3285391))) (node (node (lf 3959660571) (lf 981902379597906006) (lf 3959660571) (lf 3959660571)) (node (lf 12550774941) (lf 7822257251347178405932) (lf 12550774941) (lf 12550774941)) (node (lf 106994141370981130044981282) (lf 7231790284410349322248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391803) (lf 1044926379995037734) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 10000375941) (lf 10000375941)) (node (lf 1466531) (lf 702645109585575960) (lf 1466531) (lf 1466531)) (node (lf 7315529797) (lf 1117009263874179144) (lf 7315529797) (lf 7315529797)) (node (lf 15906726061) (lf 738667310071709708) (lf 15906726061) (lf 15906726061))) (node (node (lf 95118293082253) (lf 837759151358033948) (lf 95118293082253) (lf 95118293082253)) (node (lf 59926403964965) (lf 6862963500321660567580) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916741) (lf 738671709124853780) (lf 14295916741) (lf 14295916741)) (node (lf 136905775456441) (lf 6567806583544469602324) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 117108257235077) (lf 1008901984982138926) (lf 117108257235077) (lf 117108257235077)) (node (lf 93694038668630720082395158) (lf 1116994970222805032) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 68725718605853) (lf 945864779774967878) (lf 68725718605853) (lf 68725718605853)) (node (lf 3408153) (lf 7305739405685070168100) (lf 3408153) (lf 3408153))) (node (node (lf 10477894764999764770828) (lf 6346364587667236257808) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1630403) (lf 8043735273822407524396) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 738665111048454152) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3342663) (lf 1044928579018293290) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208351879) (lf 89619861667856) (lf 11208351879) (lf 11208351879)) (node (lf 88859811120682653817520134) (lf 6862963498122637312024) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364644899552838074382) (lf 8265105228598277226574) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040960233) (lf 8707628891700623392780) (lf 16040960233) (lf 16040960233))) (node (node (lf 13892706443) (lf 107214061027368) (lf 13892706443) (lf 13892706443)) (node (lf 130303739076749) (lf 9150368772665060474908) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430134423) (lf 1044957719029415956) (lf 14430134423) (lf 14430134423)) (node (lf 16846250203) (lf 828743700665794580) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282175639) (lf 927843788759089210) (lf 12282175639) (lf 12282175639)) (node (lf 1515577) (lf 1117009263874179112) (lf 1515577) (lf 1515577)) (node (lf 121510733455517) (lf 122610311200848) (lf 121510733455517) (lf 121510733455517)) (node (lf 3227941) (lf 8560199067492894195748) (lf 3227941) (lf 3227941))) (node (node (lf 14832345237) (lf 837748699420753936) (lf 14832345237) (lf 14832345237)) (node (lf 56630687883271) (lf 7822239238048180518958) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906676901) (lf 801715503818473480) (lf 15906676901) (lf 15906676901)) (node (lf 3244369) (lf 108857020432432) (lf 3244369) (lf 3244369)))) (node (node (node (lf 84122371432583) (lf 981891930814890000) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727112241161) (lf 9150368770466037219352) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436416017) (lf 9298276025712291807322) (lf 5436416017) (lf 5436416017)) (node (lf 8121114709) (lf 8117450174931155845132) (lf 8121114709) (lf 8121114709))) (node (node (lf 82209907429036952849055752) (lf 138551552344104) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 130853629149350) (lf 819749693805658152) (lf 130853629149350) (lf 130853629149350)) (node (lf 123159665344664) (lf 1044925280483532836) (lf 123159665344664) (lf 123159665344664)) (node (lf 1007711) (lf 6789149506826970382372) (lf 1007711) (lf 1007711))) (node (node (lf 101715094462613) (lf 117660831105096) (lf 101715094462613) (lf 101715094462613)) (node (lf 1531963) (lf 7822203208151649861676) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 6124949611188743929864) (lf 778319) (lf 778319)) (node (lf 3359023) (lf 1062940778772693030) (lf 3359023) (lf 3359023))) (node (node (lf 1826977) (lf 9150359758868735950864) (lf 1826977) (lf 1826977)) (node (lf 44535120453641) (lf 8265069182209072152622) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 7453313342881852227592) (lf 15503777959) (lf 15503777959)) (node (lf 3277149) (lf 990889780731052082) (lf 3277149) (lf 3277149)))))))
set_option maxRecDepth 524288 in
private def p29617 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x92611c8248a1ef187c87b50cd87824332253c67b094d42be1e090aea0ef08fc83b50a5875642920a6c239029942f61e090bca12f0edc84b43cf877a0f3a856c583215945860219056a0bb176482e504d8ac241328a0c045103d41860239060849b08e4126424b8472092a237c58708dd0abe11e82ae855b08f415645278b06149a1e6c3bd07990f2e1de83ca884f0f0421344218782108220fc3c1083d11a62c3846888cf161c233446d8b0e11b224fc3c3093d09a611d826884cb08ec132426b847609aa158c23d05610aae04f82aa864308fc1904325847e0c92250c3c30941098e11d826287e70efc1f944e78b0a139a194c23f06510c8e11f8322864f08fc19342b3847a0aca1fac3bf07e90fc61df83f087db0efc1f643ef877e0fba211c3c1084510961e08424894b0f0c252452f8b0614ba295c5830a5514a62c185288a5b160c29645978b02165a890c3bf2281447e2ef9120a20f08f488345bd8b7a447a87ac23921e9426e11f909aa2bf010c3b95069847641a28aec6550ccd456e085805f04cd45660bb9157900e1d0641a8740a2ab098c13485f90601454e32a8300a2a300cc1e4476f906a1dba3fcc80d0ff11e5e41a8796a29f017c105514d8caa198a8a5c223021545261318265000e1684126482d8f6620b28a3c4c9028d0f4e2ee83d2a28b18f432085bea0df06dc83751438e220bec105514180ce17fc1fa513f81c2037401143c9876a0f2289ec00f0b4e415289dc5af002e099a251c3c3094544e606c9070a26f06dc06a820aa26b175c30a51338e2a151489291318426203c0e187518f561d422c9c5790b250f4601e83d0a25f16142c084fca25b17d430a512b8ca2193c2df512982be0d52893c807106720d441951258af2084c2a2858ea1e7178487944a38cf604a4251512391f622b40378884a243010416f9054a23f16bc00b8268a23b186c048859f054a206c3bcc7a90ef1446e08f84a4a233003c00b8082a22f016c13451158bfa17e438851138786047c25151118786128a395c8010e55443e01c818f011144361df85f307e1442e11d85f504c9442606782f2a20f18c405382b0a2070bfc32d86590b7d0a9e11a8091054d440688091031cfe10cc74d5103a202440c2188e82a20b101c2e383c8a20710dc880ce8f1d16112473d50ff888a1104217901ca1fb43f46f080f11cc543f607980f51b0d43ee14882771c9937666ec8def04f238827bacf7504fe3f6a87cc439086a40aa87bc235012a0a9a127c23905b6093a3d9c8010f6543d62f08049049909260208248849f010412750f380924152878c5ab0b5a1b92877c5a30b4a1b92824c5ff209143b609c81c2a1d7175c2fa90c288d7160406d846aa1d3036408450e78bb6175c7a950e5a1861c4285fc22b217d438e35f8710a1c3025415250df8472011412650dd81b6041a86dc5d30b963d4a86cc28304ee3c0286bcf2704e23dd286ac5cb0ba240a2253c129094d0d0e1d683428e531ca43d750d38bb64152868c3472091433e0209054a19b027421050cb8b0a05a401181ab04151dfe422877ea1933a841388eb6838315e42c881c1218f2014862c8410e91430e36a86d30b7d430611490bf81b2042a065cf2b1ef209c46f440c7818e002406542678476099a85ec09d0845412611d9048a1773fbc2198fe2a1630ddc1d95037a06e40a4858901aa06f40dc21a84331d2d40de81b844d1d1142e61388f68a16f382470e84331c2542d61df82290216018406d83f4821b08a408650b38342144a858c43b086639f23dbc58701ca1eda857c09d084942b636d84970a5542ae7048e1d089a362a854d0a92052112c74b50a98892113c73e50a79d2640f422690249017203440550a58da206a41c250a38dc242863278710a13f160c3718710879f011c1e7509d845a0eca84dc67b02520c9284cc0d90452041284bc5ed00aa0f9a84ac2712127091403c90918eba1ca641d8728a11f1954332508d8db21c42845c1e1019142263f988450e79421e1458244a10b1c643d65083850a0adc12250818722082a83fc1d70206030283ec6b302d60d6283dc01d00120f3a83cc65f0e2141de33c86e3064d41d610981f70b1e1d4c42288028e8b05ec35d8745101a20da839c6530cc941c632a8302a0df1b5c295414d8bb6092a0a3c14d0016051a836d06d058a0b0c6c8506d9afa0b1c6e2408d81360302045c08d000e022a835c6bd0e2141961e09064a0d317d41a6806304d1419e83381890285419e08d820b02fe050a832c631014e108a08dc11b0232082a40fc23904911d9e40f87668f6f1974235476d8b0e11aa392c7250ed91c6638c87b6a0c71edc40fc83910391f3641387cc8ee320e43b847ed82c2082a38fc71f0fd90f962f383e48e371c6c40f459b8c1a166c34847b98e361ee2830c3bd09960f323b9c3bd0bb20f3a3b4c76910761dca82fc19102854176265905b877a0f4282cc8390ecd415e1de83ce8eeb20bc3ba50558472093a829c5e90c19414608f84c10295413e4048735904e1cd20b4c16502d2008a0b1c16702c6008a826c6d7036214aa825c6650bae199a824c06704d1411e3ce884510793eae72f8e5105923eaa72fc2c505860adc72f50459c663cc41608f0c855708ec17b82aaa087112470c42458462091250ec47d08fe11c450e504180860f4a81fc03f0295) (ReplayFast.packedGroup 6 0x44de10c91e901f903b62bc8153226e164a075c19f0756084407681bf01d603bc934c73b0e8205ca076c74b0e8e1d0439180ed02e5495e92b81b30641499e027825ea48f1974923526580e205ea92bd09b24ae0c8a931c62f056149860f68386a4bf04bc10781c2a4bb1b24375525b8d96067c1c2874f03851d263898748a4b30c9c83b867b0a55495e33c852aa4ab116c929c7d71011494618a90a4a49b0564926524f823a0c82926c57d07561a8418a924b86861c163cd8704a2f31c4c8bc513fa27e0c0a924c3c3078214a2923c0e5060549163508342a487004c0a15193a32606fa8fdd1fb0fa949063a987d8a47f06cc105474f8e9e1e9291ec7410e7548ee0c88146a47300fc06047498a961d2291bc3ab0f3a1c8c1c2814f06260d6291ac32306420494856518b81ca462a0cec12d033948ce16c908ea46308842cb522f80860f4a916c0392212008a8bbd17722c548ae101810aa45300f41e652278c8a1992912c0d5021142ee85d8fd4a44700ec910c5df20a9487e3fe8804a197034407d41ad8bb6185205dc0bb219506ae0d581ad004548760a8817a8f9f1ce43e7521b8ffa1f4a90cc59322ae05f290bc4351fb948563558710a4271054908c64d08b5483e33a871085e31934178520d808a4152905c71b0eb9482631782b2a40f1cd4404858ca40b152c3898590a407067c3658386a403189c15651ff8586396a3f6c5850fd91f163e28808a3fb0a641c351fb8fea13628fcc07101f947de10c807123eb164c8ab817aa3e7010c1e6465985fa0c0c32c82b0a3e3067c8f7c1c523db4314402858ca3d71d943da51e9a09e164a8f3c77f0e5d479636884150a25478e069845ca3c31b8c297419d833a070a8efc66923bb0b8408651db817a02e401151d98a5e14b42498574a3af0f5c35091d582b213628e9ce3f1cb60adc73451d1807e030a8e7c0d7021547363a5874102ed472e3fd8746a39306a428951c782be0d6a8e2c05b04cd470e38985470c7645e68bc8590a38317d413351bf8bba0f2a8dec1990115159e11085670b2d46ee32980db0cce412c8c2846ca373177c12551b7836214b28dac4b5204546ce2ff83f2820f080c083421b843604f40f151b18262070a8d7c387052e0c028d6c0d9060146ae01d824ca353431c0e251a781b2454a8d2c6f70b21468e39a80fca343067c0e2519f9fb21104735519d806e466e04e80c8a33310fc7325197838a431c2c85195807645b28c9d0c50e7d4646238902d882a0f5c816518f87ae103a8c6d109010d462e32e830085e7193417951898fa211728c3c5f5222d46162f98614a3070b6c12451818bb20f2a8bfc7350e9945f638f87b08a231b24288517b886a3d2a8bcc6eb22ef20944025175815e031c719517384fe3cba3aac7b30ea945c63bc8756a2df01148b6c5db049945ae7e78fc922d311347315155902a200a89bc7231005447610f83b2a213015c02c820aa20b1c843aa50f9844a0eca875c77b05994386329846ca1b3004404150d78d922002859c0d101f942a63298666a14f00ec40f50a18e26152c8b1509589623b12841c65505fd41fe1c387a7101d41d63ce8384909704a433d83269093172c3754847846a4472422c57920e9166e2e2859a908708ec8aa41c184260702420c029212920fe86c90d68b1f1c542c7483ba152429a41cc583226d20d621d90f8905f00ac88246d58daa4282415c3af2211209e11d90ea901b187c87048018af642ca1f2c3b707c91eae01b907e8f53172484142f1875e0bc2152c235054910661dc84188b2315e42c843e1876e0f821f3c3b707cd0d161d6834484bf08cc12f425d8466097212dc23304b50bce1d782f285db0ebc1764341875a0d0219fc3ad067d0e0e1d5838285eb0ebc17a42ef875e0bba151c235054512361dd848c87c70edc1f1448b8776122a248c3bb0921144e2bd851288b715fc22d47538f561d4a3d3c7ab0f4d1e6e3d5879a8e731eac39c41f7901a07da3a7c80d0e9d1cde4068736800b1ea400247658f521d92396c7a90e591c8640087208fc720043f147ef90021fba3ebc8270fad1f1641387c48f0b209c3c2477d904e1df23c8c8350f211fd641a87f48f8720d43e14825908220fa3fec8410ff91f2e42087ca8f3f21043cf478f90821e3a3bdc8410ef5205642288148e47211439147fb908a1fea3f9c8450fe51f4642287d08f3b21143ce4793908a1e4a40dc82510551ffe41287fe8fbf20bc3ef47c7905e1f1a3c6c82f0f19056e41d815a8fbb20ec3ee478b90761e2a3acc8390eb11c5e41c87168fcf20e43f3470590961c1240cc8470e09205e4248704902b210c382459f902e167a409c8150b3d2046409859e8eb320442cf47579036167a3aac8190b3d07de3ab81f68ea71d640fb473b8eaa07da391c75303ed056e39d815a800b1c8c00247218e42001238ec71d00091c5e38b80048e93084c2bc8591100a21043a4819f03861b2c4019167908a1e741988384a2cb011c266905a87130eac1c4438187560e021c2c3ab07090e1e1d583868a2b15ec28a45118af6144226bc57d09ad13562be84d489b315f426c445f8afe117a22ec57f08b9123e1dd848ea2c715e42c7458b8af2162a2c6c5790b190f4e1de83d2a0df160c83743d1877a0f4288bc23b222d41061de9040a2370f0c88d50e78bb2439a868c5ff21a1)) (q (ReplayFast.packedGroup 6 0x160c2c081df0ad9320e2c18587219a187465c844d1af1204e368929b24a11fbe0f385928eeb16142c1811f0941129e1e184a68ee3177c8d546b785ba46e2325c2dd0bbe483230ec5830b0e1826312841e8b3316042c186f30ad50f7e02e83ee854f0b8406342a3844a0dec1d9425980ce46ca083c1f9020d000e01e80492646000c2638dc1088a36fa001c339007a0124023930b007a011c00183351b39000e0048047007a09643f780030ba619b499184a9004a002c00382a3048a1d6c3f3848f0a1210946d1850b07bd0a8e153930905450a9e2d68325068e0a8e1538d948007174c11882590cda4c6401e8047004a002c00480070776121c08b81131b361fbc001875b048a0cd46ce85990846109483b8609054636b430e85ad0bca4c3419387750716204c30d8d968c3b321c30e8dab04e64c246ca461d8c2a194c8714609a55e0c9c19085ad068e36541398dab0d8618522ccc7ef0ba60cd46ce82451b4610ec6d682a3087236a2151d3251b2e36643d4826d1b56365408ac5f52611000e023803d02264c8c0018dad007a011c263844f1b51000e0898047007a4c8c12c83350012045c6cd87ef190e045400080030016121c15186f31b5210e46d18423084a4abc1938653241d0a8e023803d1b3a41643b88c83190a321c6cd85d3046219b498c80250016002400383bb090e191c98f82a31b2e36642d686750cf241e46d587a9050a1d7438d85990eb2182430f861d0d6e368c3258425098e36549578347246916662cc85e9054a3654172834704d51fbe15a82bd264e365a151c2b5263e0c9c1928d971b320dfc1a382a305ce3652325c25d04be192c34d924a84b34c8c01e80470fde09640898da308720f7e2638da8854f09b46cc4259a6461fbc2d986170cda12a401e8049008e0094005800707764cb46c98da30462174c04983df0eb64c2c19a8327064a36741bf838b068e365c6ca82bd054e0914976877704b21c821efc5ab0c2e0eec3f387590e2e123426883df26514cb69918339009200f43f78dbd08724cb2997c79f07091fbe003800b004a011c024803d263212a43f7532d898e37023f7c7ef26174c2c19783311b254c2e6cd83391b691fbe31886250b6616ac33683bb064e0c941bf932d1b2637146d88113066e08d4048930b1b6e1ddc1a387ef0e4236bc246805509a20fcc6dd532d8c6218b431486250b56185c11883390ba60cd46438dad1b2e367498583470eea365440985e91b56438c30a532b8c4e4c9a994c3f31b414c9e1c582b0a64b1bcc98f5323a6320f2a990c6d70a4d4c7e31382d70c8d4c7635785bea637189421153198bba17643344197832e061c10553178ad606c42ba5315836214ba989c7112623141c35384fe9dbb0cbc76e530f865e3b62986c32706fe0e2c9858d969e7b0cc479e530b8c360b041535309868e09a2933c5e924cd18362f384010c194c1e1a38324a5171acc9455305807e052c981c01901910a7613682448537145c88d42578032031212ac29d053608cc12a825722094c063128646a5ff132491d47258e4a1ed297ec01101894b7e01b92dea5f7002c00c80c2a5f31bcc323430d85ce0c3297bc5e707fa182a97ac5e70c154bce0ed80c8a5e303a406147298e520f22977c02b07921ca403c52ed8c3e45c487b52eb8b56191a974c62521794b9e003801302914b9619183210b5a004c13550918bce100484852e38c62029c1595091a416182a61ac7f909b1285684882449423284450e8c3508ea2852970c625215d4b7e04292dd8022030a96dc6b50a0d0f862f383e0a5b3145c85752d789b64b5602e83f2a5a7131c1e952d18bb24b0282ec04720b94b3e02485e120b540fe0ee903ea59b10042f392cb80a20f9a964c4db22254b1e26d92c58be60fca338c671022e1232961c11f02914b0601e9056a57f413c95152bd80b6098a8f5d1eb048912762d683f1093a139a907c679241d4aee34d831506ca0d0295cc6cb0dd53b7e76f83391e814ade058821103894ad61158596a423034c90852b38e16198a958c69902a6136292ac21901a249542c952af83721b8c29552ad842e01c42419218a557035406b80228103020403f8022a553067c3658384a54f08b42cb52a58d620d72865c21908f6432a951c2190906164a950c6a102b20d1294fc69909ad4a763cb87a0a5371e7c40c52999fc20fec7ed5297850e3cba94ac5d507914a4e94992951e8a0a0c7e6529585220a2c79252939bc2380c1428db68f37164c947879b101d4a4610981a10a6e46a68d491628e9f084c3a7503986d640e2947c36b02a21a6c1a2528da51a2f4429b8acea51b14d42a58ac8a51705ac27352898d9245e2943c21702f54a160a88153172540e60a8927a824f440441a901d089a40e2091c1270246082a941c4930a092bde2a385490a662bda940c03902892bc62a385490a822bc293fca39016a290a93ec0090022022293dc71523eb085c8fa5279800e004406441af835e082a90ec071243949de32e80e508d920b64168690a48b0564922527583a6046a939c09b24e3189c157526f855e027c04d8108942311cc240847d142149b618580af1c651d3e0cf86d10a6e0e1c3a781c4a3d302c4108848123d149ae068821108f647a6902904f01f51c760ac86a103ee1e641a1426181c20984181431986320c5c38e871f091d) (ReplayFast.packedGroup 6 0x19c32e9368a83f141c28284bd09cd507614782751e15506ea0d8e0304f2372aa0dc29104ee3e22790c28d04ea36ba718ce311e4138d671183311c69503626383cc9e6f0cc474f4ea99d520cc479b4f53a81a3d4a15dcf1505763d629efc09927bd5066425835ca82f292ca0ac12f1555504e04493cf2211504601b93cea81f3da41638e3ea81b0aec7894dc5a1ce37142028f68a817100471d540983720e5aa03c06704cd50166d782791b854f5e03193d6a8074f7c1054f219e420ae472153599ed24ff416393591c7d1d9e2f48d790ece182aa00d33727ff371415d8db09c630b1c15d8e30a7fb3da415d8f189eab36fc7aa8f4aa7671c249d946598406196417e53fb8fe64ef29fcc1b903620ea29fbc06509c60fca9fac38d064d4fce10b81510e2a164c40387410f2e4fca393c0270e4d4fce9bc833102ed4fc618a9378a7df41a4105405980b601641ae53ed8e2a4fae10b8592a7d301d43028dc2a7cf0ecc9d8822501154f961988efca7c71c949a453e183b6031a9efc1cd01814f7657f8b0d27b705448fa53d988663d6a12ec76904b94f5e1a68268a7ab01c403a89d8a7a710ec22d53d1898e47ca9e7c099039a03229e6c7972541436600490d89eab0fec7aa518f87ae463c26c87f30f814f2658293c916051f163e285928cb30e440518658a7970e4415853c987ae2c229e3c715224d4f160ef8146a787084c89353c189d227e29dfd1590b254ef61eb84d8a7770e7419353b986623e12739ce2b066239ca9dbc3a7018d4ed608d8142a767158c37a53b184520eca9d7c3b303ae031a9d6cbc50d0e2f0a9d5c01901814ea60f080c69bb30a446ec5127a24e164a9d3c13515894e8e9d18592a74b1a6c35d53a3900e1a6c91a53a180ba44329cfc0d905f94e7610e810aa737026c062530583ba4c12393c04f1af21c9c03c53998d1e2c1a9cbc15323e9486602e83f0a10f16942d083472612004c194471d8afa1c72423c217243103b610b80ec85830b0442345cb8b96421a2e6c5cd21214a2629a9288a4ab11ec92a521d842a48728fbc48323ed4e2e9c6938aa6d717bc9b548a9842622a29a7c537269d4d262e39348a427034c90951e5835247928a4c2392291163e2bc858ea7070b049c14d638052358a933c27f24cd4b2626092c8a40b084c902482f876a20ba406c23510194e5601d90d2a4e70b64939539381b64382826c58320994e460fc820302114e3e1fe84031e8d4e36184830711b14e2e42f830510c54e2674e84bb1e014e1e021919aa70b4a4c140828f1b854e0e048861b05494e0628b8424a6ff01140ef814aa6fb00e40c78148a6f717bc2f88710a6e7157c9b953798d360d0a9bbc55b24614dd604d80970601494e2c8925308b94dce2499371836214aa9b7c07506ce4a1a9b6c70b0e1219f4895449d80ca0fba0b2c01302ca12729b5c6210bae16fa9b4c5f707e14d9e030820aa52f4a4c80cc28d05264a5a22fc0d30c9a117a707c21d01ae082a702ce051c1e40c420090189c1f38147078e0907fa382a702ce0520624d9c80c4e059c1e38129b3d0310812405a80cd019204d40c62029030a6cb17a412e530f86724c3a76bc32f06723b5a76dc32f06723b6a818c40707f640c280cc40907fe4062707d3651c360fe4707536588060fdc708514fa22a09a40ae914ea6c7483c19353618b0e036c10548a98a6e458a453c8a7115216fa9afceef06723d929aec59703f207f429687090ed94d6e052851d08494d6604d82b0a6af1c2437a5355844620e491f8080a6a7067c38a82130a6e458c40188050f3a43148528331038548fe2c1923ea6a308ac08451af8336080c8d7534f83424d2a9a6c21303854d2e10981c499cf0ce41988ce6a6930fe48a8534785b203129a2c71525214d0e2d2824ca68304740a5533f83b648e299ec19901111c9e82c8726a67700fc0ed8142a67316cc2d28646a0bf00fc08e81db20bd4cde04d82aea66b1cb43df532d868e0c8a94dc5c9050a182a925c70f0ccd49061928396a10f1ba43484841809e21022ccc5990c3a1c3c3314dad823a050a69ac02d0b920b0c14282448b33421c2cc8dad1a69421e69a84c90b3135e62f4804f04fe09726b1c5c9210d35562e4824499c7189c1584775898a1dd2668c3bb096220ba2cccd3519a2355426385990876338a6aac435199534d669a8d550996358a6aacd55089635e2897c73d02f51226920845a87bb12241ee8716a24311ec06891369af310e46934d7180b602226aacd511ae2132c6aa4d719aa235c46aa83d3808e0f4a6b8c43b1ae9358e386912f2669342668491211a85355621a8d309a6b334421c8cda99bf04741934cb98b06161c8664c839ac634d4641924b1aaa35e42188d710b32358c69a8c831aaa10d465c924b1af2337c6b18d351906355421884c91ae1358e6b1932d197210bc223929aa65b160c2c390cd1aaa10ac6b884c726594cd62c0858509fd449e89386baa5374a6c6aa533382a6085c3899331a2b2458a2b5c3a70ad54cb62c0858303c215b2897c1910d8a44ba680c5850b0e0f7a66fcd0119bd4bae2d092ea9a030ce468053298bba4582993c5dd261b131c1e552ed8b06161c0538631084d4a6e30e8d78a497320c2198d54a46b20cc35d520d8b0a160c25351b3808e132c0a4507783fe0eca680d11f1a010bc606982f09b5b))) (q (q (ReplayFast.packedGroup 6 0x17642ed847109122f0ca52c3c71e9609b47c744898afe13a42ab856517922f3c5668153082a06841078488a91b194c5dc8b0f290711c48e2c6690bbe19542d08f9f238a52329e4c6870392194c32a85a10452456c9e48a4314c629b45358a610c2611dc33485df1f3d4f262d08655039208a48ad93b10d0e194ca4186130cd2177ca098f9f2791520e1af86530caa19243858b0f170e2ee45e98bb100ea034c389821708ee164c8fa8803029e05440a987d117322f2422e835d07aa4a2ca41884b07362b32a51d337055e027c08254a182a25262a4fc285293b09b46eb549ba79e0412a4cc71323e94f263249499279213ac9cc53c995fa2c1458693c901a61c4c10b9252a933151c586549794c62994274855714ce107c8168a68a92b11c45315413a82611f42388bb6a92712fc2735413975e11cc5d354018e1e01d481b90b7006e504a7cfd4011f3d52462388bb4a747084c9d1548f960a11dc581548b8c0a1042a32c49325153e7e7b3826d1f3d456e8e2915aa8030a1413c8f069e170a4413b82831e154f06a00906c9cbf51949e04e319cbe38c2229c54d078e114aa44c561236d4ab638a92aca90b27d423989fca8c71bdc1c34fb585323ed2a16c12f13a5364605a85491b21509634d8812a7ff04bca1253dd8e2a164a7dfc7931f7d4f4e5e18ba30a8a51fa8b3c0190026039a7dfc79d067e0b9c1c14e1f8a624d5a6eed1590b19376e0978215284a03bca414d91825e0dc438a9463277d2746501830513c1072670f808b0ca619542d181c90616090c18289c11406281403a847113a20e6c1d382ad141a18eca4693ff1bba460c15c8d9093a32744063812f016a35f48a08d7a8393387c04586530caa168c58e89db13c627840e4839b074e0ab44ef947d053211c431d8ddb1f82175c2ee8fbf080e3eda3e6c16b06b9072632a8e1f163a276c32989e301a627844de808b0c922734097820f018e11c405a87cd28fa07246c547cd93b6168c320839d055a277c72f82991c62450471241c9816a11c42a9863b03921d1c3a687d10f9a11741fd8452963b195432987090c920c1c5228b1716320854038847901a2459c552839b074e087c58a947d07660d7c9e98b1f016603dc39787d108b6104c20a948916394f4e3658071042a1c4c8fa92a303da200c404879d0e6a0e1c15c80f6a2cf034410a87090c9202bc09780f70e5e1cc43e890c508b607240df84130a62066c0d0852d1639387e04586530caa1c24a42839b074e087c1d9835f27ba51e4a398e1f13ea27b44f989f108e24f548b3947b27a61f543fa942d0d1e27daa16c4f509d251dca2c89f8a7a7484c908948b13f5459e36582170e26211c2c991f5100607b48b34e1f8ca61954324830900de08545be8b7b08fe4f4ca3d942d1c3e52362eb85df1c3550b60be817b026a054c5bf84e91701387e068873d0e861f4439a845b01ee105421c843b1706156c70f53dd86be194c32a870914862c0c4ec8afd160a2c449ea8479042a033c9ee948d0faa1d040be817b026a054ca168b06a91b484c9088b0b2917104ca44c55b28694f7652189d9042a2c14581847927aa0d7c04586490e162c34389854723ea4f7470c9253029e0ddc1ea941ea90b19540458653018e521ca3c9475025e52144fa89f308e24f546d291411c36176432f90aaa90b1954184806f16f611fca425487818e022c3298a43160627645828aa327aa11e4a42c0b11b1550c623b9430a90704bc902854b100e20143a090c502ea07b49a653d38e26085c184806f16fa2de406885470d9616448bc880310121f4439a93d2a9030a0c759547f833e47b68f6934ca8fb2c8c18389eaa8f727f41848b84a8f326fc1848a5aa8ef2c3c4ff8309170d51d64e78309157551ce5008309171151c637992a6a74f04bc9d3533580de40e2393c727277d4c3e10b8593100a431409793bf108e07b407781be90270eb44095131a262164279dc3770d893b5e79d8ed69e734c3c75683311e713c4602892cd266a01e272ac24327d138de7888e37056e3952788c2c305723c42a37c0b5232551b615c8e38a8af02d40cf9456a7eb4fd4105546b9b163a542038e7ca8d304bc0bb4f3b86620ce479d54678d0e2f526fccdc3065e37e29fdc7130a86458a8fdd28723ea1cf437c93fa8fef47ec22e47d787ae5164a3287f703d21f5c22e546582a65164844d08902f551660a99458a8c707b40e054619ea20a0c7054e1b9c360a441428dbea8bf05449bc545d8426468270dcf670506386aa2dc151232704bc8c9545987ae1a6426c4edb842e1e6a76bcedb1d653aa676b8ea8a327083c8c98176a8af084c8cbc549232d3b961e3854f02623b92a2ac5590a59514e20384011e8d51466df8f4b080e3d9aa27c12f038d513634d836b0d75512e097819f247b48f40bb5449824a082a941d2830a0d4f4e9e980f6a88f05ac1ad54459b0239642008e5ca88713249e254418432164c827d04f01ed402e8028e0107f6402a7dccfb71f720fec6ed543fa6de47d4a1ec73d0df250ee3c98344a87304949fa54378f161d741225435a7f214b2a19c7470ff647920e3c1c703ca0722a18c715108d1c1638292ba82fb05f40f38178a85f04e4899542d89d22c22a15c1ed038550a69568b029f6b0c547da54278f2e4de2a12c54b240a431c0e4542387e2038417e5421a80e) (ReplayFast.packedGroup 6 0x1f5c33485d90bb6456c53c8b5109d2155c1f6841f184a0c145ac8b6923222dba612cbbb162211c4a004b5196a22eec5888bc508e252925b6cc510d1631023ebc5dd0bbe175c32a86530392122415d8bd127620d7c2d185a10c9229e461b830516ea2d642388c2516da13a41f68b6920621f5a61bc6531776520c5884c25891247145a88b1097a30aec0e493b106be122432986550b4619245e8861306ee19a42ef85dd0c8231fc8e28b1116e62cc45b68151184a2d8427587f6984b085c2a084bb1bb92f460e482290ca619542d285a117a2456c93d850497a312243298bd1184a313c2388c6c984b11f42398c3697a30aec329848914f2141c5e8830516e6168c32a865309120aec0e493b114f2141c5e88305045216942d08c2498ff31bc1828b7308e62d62637cbd508e62eea5a8c30516c21a2c5ba47f794f21fdc1828b6916b22d4459847f797764a145cd8bcb01a61fda5e6cbb717422f34614d1e52436484a528ca51025e2b349f98abc984b14141af8709042e36441cd9373055a107c7a98c290a66163440187d1242631bc9f98c24985331fc9f98c289ea71414385816b16b22d045b793c9283e0a6420a85331f75364610b8b751b222ae25e8c7090c921c2c5eb8bd517761c5410b8593100e200c3fa87d128b2484c8f1921117962f441ea8413092614bc10084e6982304d45574a51842e37742c681ed02a220145288abc94f32ecc1828b4e85771224329865514f2180c32f861305763d4c27493b31822300c5fd8c1d1646054c34c847100ea463a7a9c1c90b4219541148a7922b6184c24486530b4a140c7a9927b84524ec4385839d06fa05ac9e4941909cd3d4e5958c1c857729e42ed865f0bb2122432986550b4649ec6e2839d282652d415682431ea62fbc03a83f727824e8415d4bef97ee11cc5f7527b8b4619542448a790cbe176c93d839d26b249727e0c2c51f8149ee2d08655039208a453c85db0c2617649d8835f0912194c2d285a30c921c2c5c48c0317f630745918c1b16da1c5403a82170b2640e4a18927b10062f8c09581f3029e1f449e4941f08b610c49af4dc598062fec23b8c1a94f312240e486530caa168c2d08dc50cd219046018a79256a13a42ab83ed1822107c60b919117f529e632986550cd219046018c1b08e629e29a6c15126dd4cde5fb8bfb17f2085c1d38d9115a949765c28b89042e0e9c1ce8abb16f21524097947e9b8b122432986550b4619a42ef85dd0c822e246068c0317f611c41e38b6c96571a2c6064a798cd2190432a91c516452946862934c8913294453c8b2b0912371427a94a6a1cf034c7acc1590fed37162448a79060a2cac3478a4e94f32cac32a8a790c2652b253cc1c91656194c32a8a7514a24ad424485a30b4219a42ef85dd14e611c45b683c714ee13a42ab83ed14f2107c8168a7a96db3d2c15b82c31f6e4cdc73e4b5b8d0e51ba595c1c914a21224329864927622db430984f506ee13bc6e283050d1e2caa5a8c0d302a21fda595cb5b16a22d14595815301a611c43fb4dc58cd217742ef85a10ca60fb432a8dc5238a1a3c1218c0517fa2fc49c783d71ead37163478b1a96db072452893b1256a1224329865524ba197c343863b06be37141828b6c9b8b176c2d08b2117f2090c6e28f6921ce48641fb8f589f833f0415b8f68a4bb497424486530caa1a1ca5c830516ae11c45a654b9980211c45fc54b7965211c459354b5963211c458b54b18d1e2d7aa37c68f181549760e48a5127620d7c95a8489238a1a1c5b6c68f16be13a42ab856516ce2db455b8153034251ba5a9c47314e929465a98489039219549d894b106ee52cc309865324ba0c14526847314a12a36239847d151952ce52a830514f952c65a984890caa529ca56c68714fd529e182868714ad49763298655148a497453a5491800e004410e80c8a8cb1b2c1c14b538912072432993b1294e0ddc5a99465060a2d5459680d3292211c45a5549182a21924a4884eb16961fdc5b254918d1e2d72a32c6130ca619545ff8b1f238a11c45fb525d88e647125a9c2170e26184c334863327620ddc1af865329220c142a39163100a209495c925d16a611cc23e8b4296a72d4ca3254918ca61954a48847308fa2fbaa48c6130caa4714a4854a78912529ca568305295f1a1c5b854ad8caa1a1c60c54a78912529c18294aaa2ef45dc95c54ab8ca64ffe343821716ae11cc8e186cb167e0e6c9ff8ab6a94f12243298655289f085c3438c0108e6470c3658beb07364ffc56f5359855a4d6415b82c51f812d8e05a944e94a3292c5268a55148e1c4c2a3858b100e1fd48eb8a510d1e13ac52747f787ae1a843fb4b538e26085c2c988030fa2201c3cb86e70d1e529c2758b6316a62ca4999833124892d8e384864901a6484422e841307ae2ce45b181b9286a52a625e852ea94f085c5958b3702a20e6c9df812f155d524658f8b130c76151c389821702a245e42c893bf0dfa201c1988797068551965a5821723861b2c599839b15564ffe05a93fea7eb1414a328506a7931c3c385940707e20d74009806127e94e665a6830517f1122634384890ca6290c5368613238a52545304489a792194c244861309ea4e64a46868f292152363478ba8a73347149cc448983924f2495a85a10caa08ac8ad86870ca619245878b8717720ebc0698bb1291a)) (q (ReplayFast.packedGroup 6 0x8941d985a506ea20e41ce83230caa168c15683a70c821ff4151865300a6056c1828be118022fe456f8beb08ee084c0cf8315016a1524a2e8747218a1e7440291a50709056e5908b2f058e2cfa029c7fd061e0c1438a81c9044a0ecc2d2837510720e7419186550b460ab41d3864102de194c2e086490f12014c1638b35039208941d983750ffa20e4320839d0caa168c15685a506460c3c3c484770c921704329816f074e1c5418280531552084c2c988070fea475c59c868b09da2cda029c3af0af22a9c5928b2911c623841098299033e034c23b859310061dfc3ce87d10e460bd41c3838123c6014c36786cd062e0f641eb815b10211e261828b2716660b1e14c83151f6a0b141638f0f0492394a187c7fd0c92195432981c9044a0ecc1af837510720e9c1ce830f0e2a15e432087890c0a29f49d288371062202c3c98a8b1c3e458a545c1e704264de418a8ad294fb2f745688bd908ee515a3c4c64917b62f9434d881317ea1c2434586f50aba2fc2187c71516322c545898aa5062a1a6c1098a7d061e1e2458b905908ee449c2c988070f2e4aec1a1815726c929f6109871501a211ec0578b172546449ca2088030802462241cc7fd0caa0724151883914fa2a2c1828b7116ea13dca584a8b9832307427b8b5a94fb19540e488390ffa29f41828687183613dc5954a7d839220e43438b7309ee29ea53cc3d702b230d241cc7fd039208941d983750546194c32a883914f20c145f08c1d18022fe438984770c7629f42a38adf07362fac36583152572470c41e81e520e929f623b9205100e1fd48eb8c0f09da2d6a53cc65503920a8c3fe8839044a0ecc1ba86530b4a168c5ab8b2116ea2cbc5a680d308ee29e455b839b055a0c8c59f8299062a3eba53cc71308ee19242a5821324a60f5c5b384ed296120e63fe8839060a1c542c481c9044a0ecc1ba835f0ca6195453c839b0d0e2fec6e28be317da181434d93a5062a449c41881e70f264de253cc7fd10720c1438a8589039208941d9837506be194c32a868717f637145f18a8b15c120e63fe81c9044a0ecc1ba87150af2194c2d187090c922d4453d8a7907361a1c5988b410d36204c5b781870abe20e4211943494f329ec0e48a7d0e2a162432986490d0e29e463f8b591572034c109854924a60f5c2768b6896a31954343947c94fb19543438b22941729f41858305141529f6590830713d129ee345868716c11ff632a85a1039208941d9837504ca0a8c32985a50ffa29ec32083a7073a0c8c5a88a7d170e2c3c5cc8acd17462f0c1298139062a064475c4a7d8caa194c3fe8a7b0c820e7453e8b518e124ecc5c294130dea387c2ae8bcc94fb072411283b306ea1ff453d839d0caa2d442d283230b4209943298b8317161a2c5da8b91173e094c2388a7c97171a2c5d44b838d162dfa5a8cb0d09ee1a2c5834b0ba8f62c3253dc7fd03920a8c53d8bd317ae13dc3478bc294f707243fe8a7b09ee519a53dc1c9054629c634593ac8ffb19542d081c9044a0ecc1ba826506be0a8c32985a50b461c2432487fd14e219041d3839d06461bd4298855d083e29ec5c38b0f17322ee45d18bcf04a60c5420a8f80951718149d14a7b8e2a1624a09857914f62a2c2c58807100620cc3e887fb161618149d28b8b171e47945ca4b0b960a484c5854a918cd2176c546c1911e712a2e5c68b9d284a2eb253dcabb16f24d4c5c14a718ffa16240e4822507660dd41af82a30ca61954324941314f629c45d88bd717322ee43898a8d159a0e6c5d186cb249a2a2a546c0d30a8e1c4c324821324a60f5c545c4ed179129c632a81c9054608941d9835f0ca61624a098a7b0b420dd413285a514e20e6c191868716222e6c5d2825314fb0c547c14a718d0e29e4588860514e129ee5c38687171129d65c68477171d29c638a8b9b27462b3a3fec589039208941d9837506be0a8c3298a71074e0e74a098a750d162ec45dc8ba30ffa2b3253acba9160e2e445e18ac50c0a1a6c38a93c294e34eb43458a538d1e2f5a51ecac308ee2b02400d47515451f4e4fa847713e51d3e4fb8309160d1226a398b1085771204a4241c98912072440087090dea157429893b30576194c32a8649073a1d3c5488a9714fa2a8454580d3082a11c48f2921b08b51d3e24488010e1207241ce86f50ad2157429887d30576194c32a8a3d060a28e45248a5324fe0a643a74a3d94ea28f453d8a71016a06848f291cb2695072624481c91002194c32a85a50b422a3411586690c262d42546c7d305761954a598489073a0e9c3e982bb0ca619545468305149628e45268a4f0ffa2922546ca7514e629dc51e8a710ffb04e40cf8bd089131f4c15d84890caa1ff2400c7d30576122432a86410ffb2a041828a588fa70aec24486530caa1c245378a5b14c6190461b93b314d62a3437a85310aba15a45348a3b2426105410987d30fa21ff440191a5100130de15d81c9091229bc53086530b4630965328a63074e0e7451d814714be04e40cf8bd114d64ad42ac9495083e29a420a8eea97a311dc109854523d91fde05a92908faf027c15742bb89120724329864927620aec5e887d70c260ddc27786690c8229e43fb8c3708e20c145ac47d783922f4495a82290ca619542d285a10fae158c5a8c50322b649ea3ebc6550ca6072424482bb17a24ad411485a30b42) (ReplayFast.packedGroup 6 0x14c328864f122a0d7c562821317221a6c32a8b7f075e1c542bc87090c921c2c3438bc5073a2e7c0cf8813062a2fd438e8bbf22c62ef4298849b24ae19f2076c0ed08be18d425486530ca2193c32a8a6109d20fb461a92b5292a525a31ac45f14ca1a2c536445f81da18d45388655170e194c5dc8709213a2ec42748bc908be2b342b292b528ed117e1eb815306be083c22f873d28d1117e069857f075e1f443f9872308be13540cd81a10826121c5534a718c6a2f0c5388b9d874e294a538c63517862b3410780ed0ca62ee432a9477256a14c43478bd7073a15645d18bcf28662f92367c6470ca21b3a31ac0ed0c6a249c2a1c563254d0c5e029864f0ca20c5c32a8dc50a85249e328864f00a6249a534c9f916120c245c049278c8e1b3a31ac0ed14e2195432880530c6a249695a89238de61b3e30a86688c6b1a2c3a745438ca2193c32a8053062e364489543db882a06a436890a50a2a121c189936c841b157485641a3a19e415401d810c82cf0d641ab816704cd03b632a80530e1203b452d8891112629b4535865322561c5453181a3074e0e7451d8a5f0426067ca178a650a9211cc2c888030fa2484c9088a69034b104c2ae8b14834703b4537868714d903b610693b106be19543678b8717a60ebc3298579042e2ee406980ed173205440d18bd7074e0e74566944b1745068e367820d27620d7c5e980ed173205440998bc30e26085c32a8b870e1219244908acd07362e8c18a86cb249a3efc5e4880326e6458c29a8bce82671c4c2a140ed8caa1b3c5c386531772034c5e982170af2014c328864f075e083411493b106be1c2c07683a7073a2b345d1812f033e456c5ce8b9b179103b6367820d276219545c386531772034c0298929124a44ac3358bd3042e194432783af1246249c114835f0c921c2c5eb871312422b341cd8ba30d96456c5ce8bc90a8e11cc0a980ed266645e492991f503460694099868d0c6a01441ed910492431c4c0978be08d9f08349d8835f0caa1b3c5c28653075e2edc2bf80d312422e5c0a89467074e0e745658ba1041e067c18a94270e752946103810a924319543678b850ca62edc069857f00a6248448f912b075e1944327820d27620d7c114870b24de456c5dd8ba114a20e9c565820f025e067c5ce8bc71737054c91e4a518d9e519a51ec16b092a0d74a03928a8d9f1b3c32994128d9f083436793b106be28f41d38b9a947b4fcc528854915791b3e10693b106be1b3c51e83a70ca61a1c6374bcb840e042251ec78914792eee384870b063a2f8c1ae4b9d82d60d74589928b07e24864030810a97134fe48564a3d8ca628f24fdcbd927611e2638a8bd08d9f08349d8835f0ca2194c327821727ba201486288030fa2014c38a86550c9227ec3c483a70a0e1a1c5c48bbb16222a448f188e107aa1b3c5e54a91925624b42df4789841a4ec41af8653042e4f7440187d10e2a1954029864915462aec56188b7116a2384069845d22562b1c1ea8789251527ee9d8835f0a922e72106c65528ee19545858507186e27ec4df865314c611ec32a8a5b019e194432783b3043e28ec0fd81f9041a1c542bc80530e12192438592550b261a1c209880314de0e7452f819f17ea29741ac923716261b4454849fb8766087c0fc871500a60dc432786511882273c18b812f13f62e92620c3b3041a07e410f86510ca6193c1b881fb0e2a014c38486490e161a1c6288c41073a2b0c55f847b24aa4f749f9841310062af43ce835906262c4c852852f159131465678bbb08f64c3a4fdc5310a6e27ea61bcc51074e1a1c61b4c5198a231fa6e2c9030612236a6c8d38d120131fe32a8c3498a319544008bd98e2a2f62620c15b261d30de32a84888e9f1d3c5bf4c35a8f2290a5fac315100e200c3cb879d25760b9c1c04be5833e43b22a1c217026a150c9984be384020e5a5cdd3f30d0e2e6a5f0c54b17492f7601f814297b30d7c5e8c12f179b15245d2c20f22c6201c4028741218a50ac0bb4b9d842e04bc0e181ed1bb92e56955820a97070fc49454b6796220e9c55149fba15a27ea5adc59307b2201a59cc35f21392cde2a281310b1a455c0ba4b2582d62c949454b35801e00740644b2b892e4dc2594c15927792c9633d835c9633125c33e4b15892e149a393c72727492c4e11f83c30cf616fa569c3210cf92a9e2978bce952314bc5344a8b924a24a42df4a7d923e24842df4915922a245c2df48e3806e02221ecc6a102b21c2438587f50f2e0f62470c69902a6085c2c991f5100e0a4491a4839842e04c48ac91248ffb3d5c1fd8f508f13125428346cf892a4a2a366c15106be1c2438584ef02fa2eac39e86a10f261fcc1ecc4d7248a121c189867c862f219443185be861f4e141469292858f3f049fe42bb8b12504a0e4c11d09924dfa0adc5890575014e0e486530caa16942d182a3044a0ecc1ba87fd107219041d3839d055a0c8c02982c702b60c1460c8be115be2fac27b8315181652e40c881391db10b1e02981c91072195432087fd0ca61c241638305061e1a2c18b86f517fa158c5ff4317844a0ecc2d28375073a0c8c32081910cd211c42ed8f38861f2fdc27b868b17e10b1e11283b30b4a0dd41ce83230b460ab4320830f062e0b1c59e84f70d162cda18bc5a506ea0e741918641296e2a42187cb1f09ee1a2c58d40538392)))) (q (q (q (ReplayFast.packedGroup 6 0x195418b870527620cec1be8715042e0e749d8835f0ca60e9c076830500a61c243c48aad155222c4459829922561e3c09a8aaf08e6164c401879d0fa21fec1ed9211034a2aca3c7c7150f1e1a2c557478f8ca62ab410b86510e1611cc2c993bf100607b40a9879d15620e041898a3c8e0b0cec382831706760e9c0768307060a0dc438a8bd113990c5e19d831701da0c143438b728e0b03b4183830513cd0c5e32a833b062e1c141d4854501da0c14029824b29562d0414c8a7b00a6194432788fd11fe16fc3298b5901da1c241b38647083e2dbc71884150a6607847dd470581da0c141cd865327fe2ae2244c21f07510c5e19d89fb06e203b41838053062e1c540978687174a28a444388890a6214dc8958b8914690cee32a87050ca62ffc24483a715ba04bc0768371041e014c4a086510c9e24fc2df87090e160e7458f8be90486067c3c780b5037e1d2c3a387910f3a1fec19d83db06262c64609478f8d163022382c489074e1954382865306e22b5c3c78ad108e64fca3c7c489074e1954382865315ae0dc402988bb0ca2193c45c85bf0e2a1b9c076824b154a1d3c23988e115b6125494593370c2a486472a474f8d162b6239dc4230a4d1c161b887888913014c32a84890c9e1c144a08651127e16fc3298bff15ba306c076870904962c7c121850706ce191c20f8c130c7610547b047058caa122432886530c9e03b402987090496141c3828949128e300c5708b230b7e0e6c12183670c8e107c2a28c171c6214cc20a81e11eb91c16329944e89131c149d881bd06be195402983a909121a1c60d4727a2b60d72244c715062e1b343438949128e44ac0978ba50a6214dc2448c168e0b1954076868716460c2c50646cd8d0e303218bc715062d151631582ac8a1b04bc55b44d5862a04bc0a8820f02ee516c39f82c30f1e0cea244c497255d0f6610b93dd100e20cc38a81510f361c9c81c4317907207b418b43678abe2caa18bc131226505e629884ce82eb11e410a807102e9056e9b48b1309cd03b607682a30ca603b432a815b062e05e427a93b106ee0d7c5db8b85161a2ebc5cb84eb04a62f1c95086a114f21e620bcc15b0ca6193c1b3815b27620c5c0ad86510ca603b432a805306ee092c13283d909121354286807506ee0d7c329864f02f24ad43618a7082f31c243248bb7170a2e5c069813502a2094c0bc873d0e7e1dfc3c990c505ea0cfc14b8313062a2e841cd8397073a2b2c0cd8bd5041e15440e1450d96fe2ed45e08b91256a094c9e284ef07da2ef41eb8ebb06723c0a26ac0ed175e2ea45c681350d863c2c366448981da056c18b8b0d160e4ad436186690d1e1bcc58843d981da19443278053122a29f495a86c30cd21a3c3798a90862f056c32980ed0caa192418b83d914b6298c53084eb27620ddc5338ba314b90f669d8835f01da0ddc2c4865301da195402994130b1212242a28151075a085c2bc86510ca6193c32484d504a61d3c5d3870501a613ac5d583d90faa201c39d845b0b1a066c298850d215a2eb23a7c15100ea50fa382c90f121a16fa26ac58909122dec03a84d48a8b194c53a8b8d171e01d4275928523f62e4a244c6530c922c0c57f8bc309d62c2218bc15b0ca6193c18b836794ca2984612868f14dd0c5e0ad93b100a603b412586550ca20c5c132835f0ca61b0c1b384890b12504c7cf44d58b122ddca50925c8913085ca478aff026a05446ee81330a8a2d9a1b3cb0716fe2ed45d48b9104a601d423b815123ea50f4943431786ee03b20adc65301da19540ad8b0b091213d461a93d5213a0ddc529835f0e9e04d40be873d0fe613bc53486a116522e74582830916f9056e32a8c350ca603b4324858902b6294c0a883170e9e12242758a6917861a849b783670e7a1e4c3f9834523ae094c5be43178caa294c0a882170ca612249ea87d3062e2cdc1af911d100112265538b7a862f085c9ea87d329322cdc24483a71001056e32a8c35042e0c5c32886530c9e03b4029870b21620ddc0b381fb043e2c4c18e835b10020ea43629407025e197c945935714d214c40a9815b290e0db46ee445f9ba60a0c783417587ae054c8f187d50e821f0c3fa8175081a12cc26a40ed8e0a03b422f84ed1792194c5dc8655170e08941d9835f06ea2c3c5cc82530d42056495087990ff24ef45d847d389061f4a5dfc10d22c238125d1c0d308ee3d62382c45f01da13dc3824aa793e60c2458147058caa03b411283b306ea1944132865300a6092c22f864909da066430a83ed154e2e8c5df870517872c3457e8b05291e439a5dfcb0917023c2c30282531bad2e8e5c78aff17260f5c78586051c212a9e5c68b7b1606094c7858dd7050a36ba382cf0b0c0a52746e1445f8e0a117c0768bb10ca21954029909d28ee185433484f1033242d45534b9f9e724c2c1ff8ea8973b27d459489f8954f04349178e0494e34be433447058caa03b422f909d0ca2014c30a837504ca092c345870494a72ddc57f830913dd1c165bf8b0717522e441298f0b0c0a06646eb4635843211ec2c9445f8ca6117c5e98bb9178618d45ce8acc8c6b2f0c10981390c6a0e749e98477176118d65298bc288bf03b4345822507660dd432a864917822dfc5838b910af21c541d782530d36117c1d3839b178a2e7c365870488bf19545bf822507660dd43298bb501a6) (ReplayFast.packedGroup 6 0x2e4e28394930a092e46006801b01912e3e84a8ecc971b0ff42018fd0945306cc5144b89892e15d25c3c4f702951f16387862b05661f1404f820a96c7157437a483584322d8a093d101024e20d4227844b20412d9e239887496c702c48cb4b0b864200645854b5b862a07dc3d292a896a739dc0778e0096a310547444b3790964a2a12fc05504bd2cae8aa86348f2b01c40be45518aa246c237fc12f02a20dac18a819f01d6517c37f932f0f292c2e190801316152ca601b80c296470b843344b1f84324f7258ec549256d2c6653180229627413c2c84b0b81ce298a579d2fb17b92b9609484a495c70cd47aa4ae1806e021256fc71324a52b6e10c8ada95bb202c31a4adb8e2a120c8934ad38e2a11dc9e14ad183f2165a553c3152551285650a807a9523003400d80c294f30ecc0fd835a94eb001c96e474f8e9e140a491c92308e611f44bc4a7187f23aa2537c35f276129a6267850694cf152c8bb4a638e1e0484a244a5b8456294e06d81088f8b028c506440f8f8a103a528c11f028928a6514852e947b3cf475a4a3581b611a2514c52d093215d2034c0d700d128760149092941b18ac1594a058a9247ba501c5f707d927ee4c88471130d0c7e11f85bf063e476a4e8c1fb14a1249e097925a924b08f411c82e29247263c23889848fdf18a4211445d87ae11743ea87d10fea200c3f793bc82b7026404b820a826b04d4112815b0e7706641d946cf890211cc4f1415b8caa1cec09a815b044a03b4328865300a61c3c18b861522c21b3c70248018e1e15143eb90808e7704d40ad805301da194c328864f0e7613b42788615062e092c40083f1000e416c50e946b0586514239dc6150cd20c5c11283b307da1cec702491593ce11dc4f148e1824a0e34190406180c20fc2400c3cb1c091cee18b824b06ea06445cf864720ae0e7400583208d9f0fb41f88161000e00440309402862f0c5c18389d082b7056c02986510c9e4ad430a8a7087b718ac15742c7862a49120b2c1912615056e02986510c2a195409a80ed02b64ec49cc81990ca2194c02983db02ca0fb20add3b103320b1c328865527620dd413280530496193c329822301da1c24a51816507b62384334810b021a080c0ad80a9121a0ea436786f3268a42f448a852d1f3e2d220b2c6510ca6088c1df83f1000e004400a80d729360592163d3b10332194c32883ed0caa4ec41ba826506be014c125864f044603b438483db058e1cec47086690216043410180a9121a1b3c9a28801122b191c5f790bd0de60c142968b4890033e7c40088eb11da16fa486c3a70c8d23865a5830517ed200638a821316b51cee593830517b51b3e555830515a90f6e0298bbe858f2d1c1828bf2834b026404b81950415068e23b8a04826b04d40d2865501da014c328864f04524ec416392b522b649bc1be83db0d9e44ac5dd892303460ea2367c895060a22321edc897060a223a163c0ed0caa04d40d280532966092c1ed839d0a8a0e741d386530d9e08a432887090e1e1c2c8ad82c70e7641e47cf8a45147229242a482991f790f6e0768655026a194ca5986cf00a6092c327864707b60e6c2a282c68d9f2d4c182847314990f6e0d280ed026a19549d883db06fa193c328822922b649bc076805307522eec3678305112a225c2df46cf8d0e29621edca7f060a295a0e0c1f9245504d607683db060a069432a80530ca6193c09a81c1074e0e6c5ba854503464ffc5b841c1826a194c07683db060a06940298801156e2d5c09786cf0e0a0e745b88b3f016a15245b184730532067c3a381c10f3a518a41cc64f0c8d20064008147026a194407683db060a014c55b8b5f0c2a2d3433486f307963b92400c13501da0f6c18287f9a9622dd20adc64f0ca2194c384870b0406081c06b815b072d1e6e01f80c90f1f00640a2473b8de60b1a09ac9270ca20694029892502690596329870f0e1644ac0b481651729150e25e936c83474ad40f081a30c8e38c21edc1a50caa03b402987090ca6193c39d8945128630048958927074e0e7456f8beb041e04bc0cf80b5037e1d1c862879d0ff620143c78c0b07b630542ae85428f1f083c2a791e5182a1e3c60c87918ab24ad23c7c4730b191d3e2b292b48d9f193c367473b834a195409a92b50a62249c1d3839d0e0a15643a7865301da1a2c5fe8c0717ce50cc5b147058ac64ad22a1c49720de1cea19dc1fb1795069619d81a501da0c1c18289bc867719540d280ed13820c2c52241a58caa03b40d2833b1415135682392b8834b19540d28a0b01d9069609a80ed0a86069418383050d16279219dc0ed034a0c145a8431794060c2c58b41a58caa03b432880530496185404581a50616090c9f48a02834b03b458e89da826b04d418b8705073a4ec41af8653074e0cec07680530e121c2c0d284d515c6233c4688aeb15d22b9434d83152256517c3cc87950ff21e7c594925115e62bd40b2849b15a51356097878f033e141c26a812f041e194c324870b12aa255c6118c21225602d423881bf23261d1c0a781530fa2309c8f1849507aa139a3c7c20f0ca60ebc60f896b12da30b40a8912b0afe034c0bb873d0e46066c0d08c2f041a141a0d2c39d0ca60e9c0768305075e19243858b55156a2cf42bf80d3041e04bc14c819f016a06fc3a3877f0f3a0bd41c083130e4609440a7835c826b)) (q (ReplayFast.packedGroup 6 0x413c2eb8cb71ade354c96c8d6aa09f35cc65d8d5725b235b267fc57b0afa19b42454c75806a31d42eb85db1a0531d601a8cff0bbe10fc6bb41ab8b46168482781ab080a100c1fb8c9b1a8a48649fb805d1a4231d4220843d085232dc6b78d5321ba14748574d21831e066466e83371a4131d65708441196d06ae82785a11a660ff42048d23191a017496a84db1a5a31d40d590ed010906ae8278d3307fa348c2048c8d0176328c2d092d509b634b463a866d243201749fb80db0356344488087f10eca34d467484470bbe34da880c57b0afa1244245810f022612a49408cc8835716a42d38577043a082c0d590ed807200ec66481a5867233a205dc5a125aa136c6968c75243201742d485a7034a2b8406d80b7043a02ea63ac579031e066427984ed09e2332468e84b50d7231d20d2c0370b42486402e93f70b52169c2d1857721da34bc0d2810321ba056c01181b3085642bc69250ed8b4248649fb85a30aee42540d290e981b6439e329876c834b00dc06181a525bd43760819360a12b00dc8578463013a147410581030185413e2eb904f1a6e111c221842d194634bc69281e1013a168c85e90af0a3a176c674909521730ce48a38cc8a12b425485280c3216b088c9b050a5807e41d284ac18120e9057633685a90b4e15ec2be84910916043c08984a9199200fc0ee8023018605140ae818b26c1424e08e9081865e346283ac3391991413e2eb840507ee413a528c1d514a1413e2d485a70b461684220843f085232ec6a38c9d1aae42f4231803700ba4fdc857809d004648fc0ca81030109411e04b809d0ed90f862bf857d07c10f4e26583d2a08b076c8cd5037890a1f7c3af429d8baa0a7279bc0290192030c15a80e921252f8611a8be09d6b1aa43884dd3a34e3ad479b908f209642fc9ba8dd30c4e191a818c16126aa452a801c06720053f8630986110b7d3b56329859703fa11b2029c0532095095e00582569d4f003400d80c48e9b16d42d3864682e73a9c19c832f1da903de10a812f0162071c3a5874d0e821cd40b981f301ed1ff67f094530ff94086907932ca00717fc1f84fe19b8636e41fc8dba9faf2ecc3438bb09e6b0e4c9314ea79d4e0cc479a4f7d8caa41c47be82fe9fa316ac2d18614987f483c1914b6d96da1a3c3438c3e947f2aac0378a3e9f833efc4ce868b13753efe347868713353ed69f790709f5f004406e8fab84d241c27c0d0651f02108a7cfc06f261519ce33b86730e213e6e35587110cee139a7a6c4ad1e993dae2588f6a9f130b849d44f838bba415a7c0c0dd06013df606e82b09ec30b3c0a64f5da21a17cc030806720e13d662fa82689eaf4dec30a4f3d9e7a423a7a9c6c323093cf632a8667213a19542eb92a70d8644b499282fe838b084405781c485e7034c1794f37a34e48cc75a4f0f8c9a094c4154f0b8c8a19a2351c6a50d4616fa783c2d5234d0de61bc91c69e07081c2364ee7842a499276cc21d01b63b640844ee59e6e3c3a76cced901b64e4c329876d0cca199c97085f325ae413276cc0db27393b3636a87110dae42ba75dc65301b6412c33293010ed93ad606c93509baf176482d427384e6375c144827d1df53a3e1f68a0314f717ec38847f994f61fe2744c259060619745014e7b84da0a047c44e79801a00540434e758b5a0182139cfcd04e63c9272ac05d010d394e38486629c7b1c243324e1f8c2618448614c519c6231425e7c1dd179d385636b9454964b1acc5924e118c9a478a1b3c6db06cd379636b94889bbb1acca2343bb8bfe501a18cc3bb06310f761db83dc9ba700dc6e94dd79efa09bc79745f98bf25082139c2731ee5374e2b380c8986f40dc61b843f088e10b473d4dc59b8a374c21f84471ce9374e73b844d2009371680a9009088239e26c8c42d200531fe0058013011131be21e842b1fa5314682282bf1f560af47374c418c52107a61bcc37085e11048104c379d0610a47474c159f3e305261ac00d002a0222617c05d26d130b60c1820a984f00f49694c258bba4b02611c05b17a9307e29e854918e5306e71f84291c792f268748bd4971f2f245c74c17888a112c7ea4c159e563fb41398f78982708ac86e4b3b8342067c59d4c078bf20992601c0d324792f8630f917110192f0e5f08bc2980337847e6827f1ee50afe82282bf1f552ffe57f8b0d148640e45874bf79bde0a2c7984bf59f4242e470e4bf39f9a3f242038de097df01d40bd4be9a0de4c6a5f1c05522092f86785949f28092f6e1438dc697b342dc214843f1c292f5e2148f9a97ab17e41334bd3a7b23da25e8c4bb1da12f3e01f84c514a12f0e5e78ded178636ca5e7cbcf22e63bea5e7c28b04e23df25e5cded051236ca5e4c4b509763f5a5e2c00b26052f0e14582731b8d2e965d28fd51786378a5d2cba517860fdc6f24ba5974a37a25e1c3ff080a3f425e0c21323dd2efe9458504977b2ef46f48fed080e3f525decbbd080610246f14bbd9bda10147ed4bbb93a20704085936100c12ee65dc8ded1bca0fe46f14bb9a53210042038fd0976b141c27e816109cd2eae8028e01080e404a5d4cee7080a36aa58cc23f16312b9633d8ae480fb00a403e4ba587f63f7a162d40f058a3a5c161940e85933cac1648e68974338c40764b9d885a10fc7e94b958c5649ba5c6cb95171a3f6c1fb8fe0972b3f547ef83f91fd9) (ReplayFast.packedGroup 6 0x3d5c699423798ce1a14634415d8c5202ee31286648003180c000843f02ba02ec2168447046e328a1e8c47f146508de6928633046e42f42308660846f18a433041a589b612f428b93810b66127a05dc0bb000201f40d28001087e1efa0aec001087e05743df815d000201f40d2c443088e415c0218cb282bb000421f807d02ba0ff42048d231922131c1e8415d800210fc03e81a51a46131c223815c834b0004216843f0b8a01f42bf8579076e179c1f087bd0f761c643dc871f0fbe20742428607088e03a40d28237098e057211bcd2d1a4a328c04e860e834b171425e815d1a4a328c28b92d915ca449430b8d190cfe08dc408415da2ca41049678418800300040d2815c8833327c1f1c3391941069603e81a520ae011c02491bf098e33640d5c33919f5069603e90570092011c02181a5088a327a0d2c339088a32820aec00100fa415c1e7804919c20ce468140bb80fa4c32000c0bb00020574301866882bb0574220843d05c210a40d286250b8a15fc2bc8cb3035632c42588d5319fe009401580330fd2320464f87b90fba0f84653848500ba063c07480848357145c9c08009003202840528577097a449425084bb09be327c105818b14a1069617084411951057603e8441087a10a40d581a51a9e4be40ae857f0af23e24074848482bb17143ed87dd0e321f9c3d783e107c633fc1e4803302b90f8e25d84b102b906962e285770782189497090bd0c8e194c0d2800d004a010401f8d531d9a045c20c92d90ce633ec2df85fb07c510662be85791ace33542ac855d097631c20d5cca91966189497c41a5a336027485e8ed9018905762d986251a9a34ec9648cce812b15fc2bd80950c3e106205bc65308d5000669b80bb000202dc88f8ca2822f191c32986d70e221aac98e40b780fa15ec2bc82dd016e045c625842f016a11146928ae91a5e18942b08646822f045c312842f1a49045e05b86470ace15ec05a844515ce156469740b78af615e45d68baf085e11146928d2f0c4a15643234001817615dc67480b7191a00046b1832f066a0ad419c8d191a3a332411f811d191200fc0ed93cf166a419c95580c6800333a414580290b8a1d6c3ae87190e360f8469180011a5a136c12c8d0500f317a430540018ec61cac3ad87e70af615f4336849100021f9403c40b799d202ec05b8d2d20ea13043f18c74816f15ec2be866d0672332405b8d2307c21ef438f8cff092212a43f040b780ba19b42bd857d031e00e404281170922043c05b411781d215fc2bc87e90fba121205bc03900ba063c04283bf022e346411f80232556050c05b821d021102ee03e840307fa10240ae8d371a4632340d281ab19d21f8c69680bb095a12d46978cc9031e00e484981df02891f8e26d84a321011f86087937c835701740d58d1d066e192c66441ab8332178a0d2c40307fa01f4204815d1a46323402e81ab1a5a130466481a5066e34720d2c199034a178e01d8088835712a402e90ed017633a43258cc9066e4cf468e40bb99fe1fc43b287e319460cd405d8d1c82bb415c8b092c10796320400184bf192901f698c807c823304740a4407d8b4615fc2bc81ab023201f43ff8d37088e10b46518d25013a4b6485e90af1a5a14740ae87e90fba178c69985db19d21f8424245e3823201f43ff8d37088e328c2d1842d1a4a4b64696809d217a42bc28e815d03c21fa43ee81ab0afe15e430185e3090a010497847ff8356175c69985df19d21ffc644cca31a2215fc2bc8d3501e640da3ffc2e100a634423f2c0f51a211f8e69a8d108c1f078467f80c3096a183a3f0c0e9013a078485280c280fb046403e8d330bae34dc3dfc4431a5d183e01f8cc880fb04646978443088a34dc2ef8ce900fa34422aac4ad09721efc69641f1807e411205dc339065e332482f8d1880fb328c0d585c10afe15ec0f881f50af20a143f1860f25ee1ae469180bb191a03d424287e50fc21cb43ff807d0d161a1c8c985548fc706ac2bf8579103a208438c87e307c2121469180f50176323263acd230bce0f8438c881d253634423dfd2c91991046663a81190f7e10fc21e8d728f7f06ac2d285a30b82177c220843d085233ec6a78cb3006a42f46a98d6707c64b2419c8cd887c700d46a0927707c249cc3df8d0d0eca1ea468a41198882330c63a81ab0b52169c2d185c10aee44cc82784b11aa633fc012802b00661fa43dc83e1087e10a464485df19c2351c64e8d5703ba0f8c08c4c898b52169c2d18577191232fc6768cf100ba077408cc09d217a008c08c9094a09f330c89985a3209e177c67b92d9085233c2827c5310b4610fc214904ea26732842ef843f1975330e63a8603035616942e08241006a178c6a984410852330c19c82e1228d330e21485c1006a354c2d18cc32266031c0ee833922a944ce2e080351aa616942d18cb119524e0428b8019097a1292661c5c1006a354c2d2857f0af203a424287db0fba1f8c38c87af10420f841e484a9097644cc34593050c1e0a1466151479962451c64f5155999e4b6466a5147853632a2899ccb1193e4b246534c75835631d2892c57b18751316262911aa20b12c467f429b898a0a6a880c33919850f8e2bf857d009a01741f18d469aa712c48804c7598ea12dc258843f088210a46a94c758b82110421e843f085231d46a99101879245f467f4d538b46))) (q (q (ReplayFast.packedGroup 6 0x13841f48a2310ee07c638881ab8db61b7c2df41178afe15ec62a85590d0e316a05dcc5908fe02dc513404981764a9c05d8001009235bc08b843d1a65045e024800100fa12e405d8001009211146b74049843a02ec03e8577035610f422184450092457c69b92e1083a027498d92e10c4a0f042bb85791a5a12b408b84cf05c207c2024cca320ba415c64f804907c506ae05d807d0832417482b8cd9009206aa20cc0bb043a0f0403e85771a5e174421f84411ae632cc31292e1217a118420c84ed223e33ec01a8d5307ee10146a08c9709c2138c1f58ae121ba149483c4461a5c202ec10e85771ace107626e852120f110662bb85790962045e4cb8116843b11942bc857d090a31c420c857b18f2106c4d080bb078201f42bb84fd188a08741e586a3078e1184697841d0aa9121620c857b0af215f42328c790836268405d83c1000201f4622821d08fe28b424285bf0be635bc21e84451a6612e68b08cb6890b16b485692d50381119605d92a6883b1b6c3884227844e165a20cc0bb07fb15fc2be8c330afa15e42bf8c5f08fe4ad450d41eb8afe15e40f58c5682c301d40b041eb9ade12dc25c8d3319ba011c82d416186e607aa0aec5d11aa502ee0ae857f0af615f405d821d02c23174621847f272628aa10ec57f0afa15e462f8c4508fe4e4c51641618a3a145c05d815d00fa15fc2bb857d0aae16541e5816118a630cc1e38d231a5a0ffc25a8c8d19924424887416182ba02ec28b855700fa0f2c0b0851b0ab2194c2bb857d08da036c38886bd02d2075423f8c490d0a311a0eaca310d0a28ba0b4cc3908fe28820b0c0010afa35ac6a28d3309620fdc61c40bb82ba0f0403e857f0aee15f42bc80bb0a3614740b0816918be2684622846308c211fc51683fd0afa15e44d0807d0aee087400084fd0a0a131c6998d2103a90ff62f993f70416088c282821d8d461c420eac5790afa311423f8a2d0aee10fc2028c9d193641e48a586bd0a0905a628e851b02ba15dc2ca816908c611840ea93f7041507562bb8a7a82d315dc74741618b56106c1f640bb82ba15fc2bd857d18ba310c230847f145602ec2be857b0afe3174231857918f242bc9a8415d8782000403e857b0aee15e40ae816102d20754857841f084a002400d80a120ae34cc651849f0ca611b41fe8595189611fc2238a331a6e087483c86ed0ae107560b0815d03e905a60b0815d03aa05a40fac0a5084907560b083c100fa15fc2bd85770af207ec0fe85951352319420c841d08da13841f481f518e612ec2588cd503aa11920fac57902c216542bd8c4b080a000427684eb154231ec1b881eb8e0607ac0fa86fb0e891196872856e883b1c2c23084e6883305842bf857b0af2165463281fd09b643820b4c16909be05742bb820b01424e020b4c16102ba15ec2bb8169099242bc20f867f0962110461d83f7194e0ff62718463041505a60b0815d215e1094050867f088217442bb8c9f0066082c6a984e307ee329a0b0c15d000215dc28b851b0a3a0ff42e88419083a058427485950ab213c42ad84851ad61a440008d6b078201f42bb856109ca05a4105846308ca139c7cd931c89cb174400080250072354c2028c9a890b0f0403e85770bf617441e0807d0aee10fc22084850c1e12ec01983c908fe194c38884e5093e4d8443b44858f5a1f9c242910519a912163d687e7097633fc6b68cb10c8e0b7c19c8cf682c3106403e815d07fa146c1e081610992157c3c784850c1f15dc21f844119c2327c83c84e1093e4e4c548448587fa10640b084ed0c1e157c2e8851b0066354c22083f7080a12149c98ca725be3242242c4e109091e3e0b0860f0abe132420c800102ba0ff42e885770d2333740198d5308820fdc2028cb71a8a326c27190948c1f10641fe851b0a2e0574000807d1ad60f04242857909c2127c69f83f7130505861fe851702c212ec2588cd50c1e10fc6b6460f8c1e19fe2208cb08c1f077401f85750c8a466a0b0c41900fa00040ae83fd078215dc2bc8997087e11040b08cb7022e35da0b0c07d078205742bc899707fa110421f84190a2e15dc0b08d6d1962045e170811682c301f41e0815d0af2265c24f83fd088210fc20c851b0c1e32ec0b081e10ae90586220843f197633fc3f388290cda174428b85770dce413434886b50cfe10142838bb5193a058484a467f8af230f2307c07d0af2265c24f857720f1106603e800102ba0ff428d83c10aee108c85e801b087e110465d8cb7093e41e21fec51b0a2e05741e0800100fa15dc1fe84a9261a34cc69684b519921064278855b0922108c2fdc6530e22127c2b0c00d003e0512248c0090f1d10661fe84a90a3a146c28b815d000201f41e58d331a5a12d46648419078215dc2bc8653262613cc0c5818f0fda32342318bb51a46127c1ff898288330f042bf85770af215821fec51d0a3605741e0800100fa15fc2bb857907fa10642638d330922158685e898d1946127c22390791a6d124603e83c102ba000428d851d07fa10642638d330af212444c1849f090b15dc242449f8be21aac2df449188fe146c28e83fd0832131c0008d3302ba0f0403e86530aee15e49bd87110d5613842df9393110110662bf85770af2315c20c86a7090b194c38844198af215fc62b8507187a058423f90b514490ff628d800100fa15dc27484ef0796) (ReplayFast.packedGroup 6 0x18f41568f0c85eb198c0a68f0d1fa20ab2177c2cb14822a141778a9f27620e741af8a89033e0c5417a838088c30b2c2a98a408707171c20392ee85df11845328a4f0486293c2308a6507062a1411482ef14ee094c2728f711df62e5435b866489cb301c885866689c702d431d90ea88c34ec41af8a85059629041cc8a8924060c5417ac7a10f461e5c3c28a4f05ea0bbc53b42f584a60cfc1a081f30e020bd21c1c2ed05df195406c83030cce461c86042ed94ee0c1452742cb843e0e9c54f84e3153a0e8c1d990b10736293c532835f150a2a2418a86cb05da29dc165830b13923cf48d38a9b052e18ec2a3871308c10b2e1d38a9f09c62a7410f8a4f074629941d9835f21622a141cd8a89062a0bb453b824305960a5c17792511532160c32a830105fe038413490210b42092c79142ef85960a5c2718a9d07362a2410f90b1150a0c541d9835f0f4a202c1d38a9f149e0e8c53282ed14ee462c54a8f3d234e2a6c4e487130c690b2e1d38a9f09c62a7410f8a4f074629948588a8507362a2418a86cb04860e0c3d1877d0c760b2a176c6cb060a094c14c82ed07061c043d1878505dd138e1d383458d0e2a7a176c6cb05320bb40f781f3070e4a741a242ed85321b2c17687830f021e5c3cf9261068909be13782711bc113865ed8f7289ab4bac30a44b995ca4a2a256c1df254d126e22284431d051216242917b1eb5121621784411e9111ae312842488cb16dc2d4864686d310fc1b4446189aa0e0a20ec6550e211066354835887fb17648c243e9a256198a1f1c0190012050a1b4c3c51076110421e8e9a82231c54302836904a64e94893883103ce50ea049c23501221c5a016c1111a6200b467e80931aa20f8c6ba911f086a32d21f1c0931aa204442198d30812704446988cb90c3a024c65a42df84662f8a088c02d21ea33f2087c5850b0e06da016c02d021e34c4021811105bd0f4601482448223043c698915f0059043e2c3802d0b06043c8668d50821f10a46af4093889a35d2016ccb5005a32640498d3106724b442cc4093996a10d46a8844d07f900b665a802d07a208c42c2858307d2174c0498d5125da343c0488111048a1d6c3b187b3083234c41da83e307921c5c25484b1021e12846b444198b06161c20f84210b4641ea1fec61d1ae9024e2e98cb5012604461418d168127024c1dc83e9005a0f441188245086a1d6c69887170222336c82e859887d316142c3804f00a234221f1c5850b0e101c1fd8c83036e350a1e8c3d11a1e0adc68b43d186720ad466d8d17058632d404d803f25e5044608981111a3648346b442df8e1e3e0c33142a593860c544e2425d822612d4336848e846f0974152421d8cb61c420f8cd85065e35f20f5d12b0ccd075610991a8836f17cc1f640b7836e02da0b0c16108d906ce0d587110eda1aac20d85be816f06cc0114049a5820432000c049016e15fc2bd85790002319462581d50eda036c1e841d58af2000405b857b0afe194c632416988ce11a43858161840e139a08bc2030a5d000608b800081771b5c29740018af215fc05b80bb00021a3c636407d83724782000c57f0af202dc4c7898d0afa317c05d8049000201f46f286d702c205a4297930d040606cc0ea9031142107562bc857f15d612a454b823702623494664842f028a00fc65141698afe15e405b807d0dae15f462f84dd093615fc2bc898f131a15dc895871082c31b5c29384a90afa15e42bf8c5f0936137436b898f131a15dc0f586f526d61c4205dc0b7009215fc2be857902d2058405d8c5f18ae31b4249855d264102ee05d8161016e012403e857903e213b427581d483e3265c4cc86530439075603e8049016e05840b485790a0e4a0c329876d08ce080c1df8529043a15744db4161816e00042bd857d0af231e463984ed09d6312c5508c7b02c22daa0b4c0b70af615e405d816918e613ac3438c7a82d302dc05d857f0af2045c62b84eb0d0e31aa08bc07d009202dc05d85790ca61db423380db077e08744c1847f110102ee2be8579016e01242bf8c5f188a02ec3b680db08fe28b205dc57d0af215fc3298c5e816f01242bf857d0176045c27a81d5016e1a3c0b440b785be15fc2be8c4918c611fc05b8a3083ab02ec02481f0822f02ec024857f0afa045c0f885590aae07540b4cc53016e05a20eac3e30d0a07521f1c57f0afa3184623865308fe11ac51741d58afe15f46248c6308fe194c23581d483e315ec2be8c430afa15ec2bf8c5d08fe02dc5154117817615ec2be8117188611fc95a8a2a822f01249ae83fd017702ec27884e900fa0f2c08b856703e10b7e2ac8ad11c2907c60248001046e34cc69281f10cbe10b469b4237887a12c422084290976353c6548ccf179e35320f8c049000215dc6998d25085a10bc2158d37194634bc37681f126f61c445c88b350d56451210ec4670eda136c1f48203035614ba08bc11700fa13a41e580bb09de0124000857f0af60f1c6998d25085a10bc2158d37194634bc32f821d0ae6077466484b51a5a136c2338236843b13a41e584f10aee4ddc0f886470f361b7c6648711096a137469641f185be42e4674411789de13a45b640bb89d2012403e857f0af615dc05d8c31187625ec4be865308ce13841f481f0817713a4953857f009213bc05d811700fa11fc32984e90af615dc233846b077e)) (q (ReplayFast.packedGroup 6 0x21b2454c65d16cd204e104801d0b6a003c43280c110260ac445486f3075122a68a6814d18a1204e4098805041221741e183c100fa21fc1ce88890e2622a2409c20910ba21941e183c100fa21fc0d0881292fb067c92f4875874a2222409d0c50a6202d49a5420984121e862da85bd08b30e8c1cd8f7c8413087c10490b1110908261d38687111107fe3d081ff04121fa41df83c325163cf4282420990d208240ff88850d363cf444187150cba21d42bf85b900420efc1e083a710ee217443f853727760e74436831510263fec22c8ffc841322240ff8687110907fe32a85b90b4e00742da800f054607fc4be8861223216f4126907121062f0c10182090d7e4924871870307260e94372497d83fe005c2d783b303fa3eaa0ffc6550b7200842da83770d5242c40fc81fb03fa07fc924841922a61c449dd838b0dc920a615188588f4320a43d0497ba27a16e42d385b5077a16bc1df8a8b11f6261c3fec2430ff920a61d183a70b4e00742da800f018a191c41447a1803a003c06187a0924f23d429b88f88f4320a43d088770c8a1bbc1ce88a38042005c00e85b50b5e3df415881bb04d2454c0fe8209040e0ecc1a7914290ef0f041e193208f4318cc32e85a70b6a191c1cc86551e7a21dc16b87a122a6235c101924911451e86108865d10ee1e844ba896d2512249c4b4819b249121de2408475131d1e8632e8877131e265436587a090ef067c05882110782249c4dc855310ee1b2c7458747082a1e744d591af2491249e058821114092296121926c914723444668219251121de05891a09093076c267483d8ab620c232ec65d077e0f04072846e88d30efc1e08468906b194c23344af8e0e2ed2255c4af0956367a418c1b1249120a61de83c1024d204686591e705e11ffe1bb86a906b207ec85847e9844a0dd41d947e58dda1c423f1c229216106ce0d983810115129633984a4872b4fe41ca90f08fc3199433387df8be644d23eec37d27611f6e1ba912882231a6c08841d5833e152405a81d48f9b2aac3a48b328f7f1a1c5a747bd87320aca3ddc2130a6e44c23dcc1990b3106ce3be81b30ccd103e302840e8f4714cc2a4854115d906ce0d985f30efa412c30a47a18a96084c8bc460f96e62cf455a8315041e154c49345998b325074307479b8a321b9232dc79b04da196a3cdce4d050a38ba3c7c5470a822d82206c3c7081906ce68083bf0efa199c82586650be64e8496a80db21d213cc312927d186a06cc21247858a42133a3bec653185d188631086230e211bae2ea86ea8eaf188431391ac8e8b10fc2168f488e073cd438847018d42054c84491d48df710cc80646eb806a47ac1e446dba48e419206ec0dd014a082a34fc2e71cb51a7651485708b2b189c2ca469185ae49c2342c6851e0209e47a84685850a09b47c8467f8cfe0a141368f988cff3d7c13c8f048cb709e4720463588ea2d5230ec0db01aa108a307c5991dfe09e47a245fb826a199a2ccc2851cf5165e38586668b2b338c156809f060516460a99089256115de07686628adf15bc2bb89d900ea26fa2bbc07300e2290a2b7cb0313e601bc53045618d661f322aac31524a24a7492245298c5a146c21245258c261a8a28ec2692216017c1804513898e4c8a271c5d92619118628b84a486f31aa41bc4385966e41f21c0c2250e750d062c2921485eb16b42d286148597151c37541e98a9e2f9207fc38d065103e607c81e901fd055e2c8921f0a2500160ab80051392293c17a8a6506160b2c52080af06822a6c54f854b018e15d47354157870200144e48a4f05ea299418582cb148202bc0ab8a9d028e11841c284e30492092c40f85a50c82002c9dd8e73052609fc7318e45229a0ddc8a444e3800a272452782f514ca090c18582cb22ea2902230c2f514ca293c121800513920b2c52090a708c2020c00880c124d9118600289c90596290417a8a65149e00dc936438585ea29945278243059600144e4830b148202bc1c282491b050e1600289c9149e0bd4532830b1b650e0600289c9149e0bd4532830b151e022c039814d068b090c6d942f586822a6c00289c909020bd21a0ca4f000a272479e8a77151e0b2c52080730612022c1a08a65015e031c6c14341800a055c54e822d0116272479e8a7706122a3c0398581213a42c41cc8a851512094c18a8dc71bbe301c810433f8dfa0e1217ac2cb14820e941cc8a9f0e922a220abca4f000a27241658a4102ae299405792db1e7a29dc18380c713922a3c04580731b050bbe18380cf01f50bb613d827f0d750a8623d920482ab120441a4005800a2a740aa8a6502af0e941a2415585de0a5c8d382ef14ee0a64544839d153e00143438a9c800b001454f83a514ca0bbc14b91a7073a29dc14c8a88800b293c177829704520b2c52088a5114611841768a65073242c41d98a89150a0d7c0cf86cb062a0e143d0879d0f2e20f48d38a77053e094c1508341067e1be434e869f03ce055c0aa88490eae496c09b800485db0b2c52086e7149e0bbc14b8229056a090c8d382ed216229dc54282531d762a5417984e30f010b3605a863b05990bbe11482ef21622a741a282ef05ea08a48588f3d0a0d0bd617782292162293c54e82f50c0a2a3a17aca4f074a299417a824314ee0c141ce85451e1a05347d442f5949e0e945328a77060a0e7412182f50d6e) (ReplayFast.packedGroup 6 0x13b44d38699077a0f0c27b89b913121c5444982e911121aec46b813d106d0ba630288fe82f322b4276817905d2269435087e912b10ba627686990d361fa44a941798d0e05e445684ed09ee232438989a5130e226c174864d01a61172174c74d02f222b427b88c9130e226c41889ad0b16202439a88db0e2615e41d7899111d222141a28469040623c440a82e912e20e7c18488fa873f47a41cf88d285d3151c10c87fb0f3a06a41c391c922f20ba421d80fa90630f041e1807d106225c43a488d291e30f041e186c70d9214bc4d648e9877e4e4a44dc3bf0782120c44d458b8e260efc1e0858a913711dc44d888491b722b427b88c90e260efc1e088030d0e261c2c5d2a3110a162c23b889b946a26422c5c713077a0f0c2c592050a62226c46948c98d0e26d2456c687002e169c1de85af001e0efc4c38615011238120bcc687115104f6405813d02f2162a454c15912891d362dc85a70b6a16bc45485a7001e1d3482a801d0b6a056415785a7001e191c0648c5090933e9479282bd1cc51d362d3800f20aa00742da8159055e16e42d788490e9a3144454c687151521261de83c303c22122450c5a70b5e185244dc13d099d224e23b81f71329222634c83bf07822b4c56d8995146a2222445c3bf078240b2418c55f10610d164428991019e0d123a9c0d1019e1d4a43ac5a70b6a0ef41e08647166a30da407c5890a090cb61df83c302a6054419647bd81b611ba3d3c26d1b9d1e961d7815912811e861eb8e108f331ef41714753931e19744a0475182b224ea353c41521ad16f60ac89308b1f083c92d4205840a1c421abc6a906ad156647983d711dd11662ea8244868b19744a2425f8bda097a196c95b2516269a15fc633057d09ce2cc8272841314cc61440bb87820f0c05d41f7877e0f0441a415982b207dc10442a18caa374a104c00f0542005c10480892131082678382088543082400b85af0fd209a49cf93b105aa066484c42098caa036418180170b5e09a43f480d90caa0c0c0078d71166a42620ffc55910ed07de0ac83a3003a16d41cd82b1234d05660ff815903ee0cf410487a11165082600b85b50b5e09a422c85a7001e09342dc8021064a0824150888b2232050c7cf42a18546234c34388d7074a21d20fbc15903fe169c00e85b5001e07dc19682a1223a07841cd83a3056241541a2858e8b230d3c134458f920e0dd4449432d83ee0e9c150c88b0fd222f20fbc20902de07dc19691190b1e16441bb82a08b23169c007824d02de00841d38143116601bc1b68d9d067236da2c7c3a711a50cb60fb8209042a14c41df83c305424a2c1d388c911660dc40a9806f02f61d04403858f1e7a2342150c3a7117907de10485a7001e07dc82a82a10d0e0cb21a2c64718a10cb61b8821502de19741df83c107862654496895b01a24a2c4d3911911fe054c0378243061605ec2c88dbd0e86115c8d142a183ee05bc1049119054201bc891832d11650a8615088b311f60cb6472821f21610a862d3800f20aa0db4150830b06890a862d3800f20aa16e401088b7120e24a41bb8db703be0e6c6ce8327065a37c20fbc5b900420e6419381f70ffe0a841d188d285431a1c1d188d683ef0e8c45e415983fe0824298865d0b72008400783bf078606f410888a90b7a0e640ac816f03ee0c9c0a182a10ea225444a6857f01a204bc1d5819f03861d1c391814f02a61a1c4a989590d4e139a3a8c5b900420c9c0b782110cba0efc1e1928b0ffe44643a8806f224623bc47488f306e215fc06883ab033e04bc5cd47518b4e003c12681bd02de00840a185b9064e4c2a150c16f0b4e003c88c88ff049a3e7a0fbc159041205441088531025e0d8c8e680b1038d0566104865d02b203444ca88a105461a1c4c841598b7a0e64104853102b207dc44c88af0b72008419387ff0ea507de15187e912b21a1c4ad41598cba07dc1cc8159033e25d444d82a3115907de2bc857d0afe263c45084f11315056619e83990422197400b85af0ea2203c0ac82a303ee0a84134898285430a8c47a8687136a0a844c841f7875a07dc3cc87a50f4e25d4456c68712e11e9e55389bb06ca4fc20acc3ad042222bc44d8b5b0b72169c2da85af077e0f0c0a78159114e139c35387538d0e22b23a8c3ad067a0e6410885b9002e169c2da85af077e0f0c3a887a70ea6053c0ac82691306236c44d88a72406139c14b870b05fd236e00b833d0b5e09a415188db0b4e003c12680170b5e021c30a84ed178623c45f288e89307005c2d385af001e23fc45782a3049a021c30a8bc291eb0a8c0ac84f111b71a1c4d248a587820f0c0d0819f123a01f448545bd841222940de801d001e030429880b111b644f432e891301a224b410885b90b4e16d42d788f51e7a29f423d8713162601bc13b8283112638bc3f485bc91eb1974489892d0b72169c2da85af24d63cf453e48a5837a007400780c10412197479e913d11ea229447c48f5a27a06f400e800f018214c447a88a511dd23d605782110b4e16d41de83c108f623d41858e671cca191c2198e6e91eb0f041e188ff240a201486291a1269e23a403e88f492bb0f041e1895d00fa2602454c1ff074a06f443a48a3a2fe4d3a43ac01d0b6a0f041e1839d0de20ac4451811722a5204e1de83c1186d08261048f3d11050826104885d102621d445483990e92))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21d205dc63308a101f617680cd0176267403e839d12c502ee0668fbe80fb03347e0813d07864134174807d027a02ec10181f903fe0334082873b0a0d01f609e83c3209a01f406681d50d16231a0eac2ed027a02ec0cd81ff00fa03344cc887902d31c540aa413d827a4a9c09e8567077a0f0417486f3186d051673e84b11d2104f603e8145135604f438a81d5074e23320a2c14500fa033438a816905db1a2c03e42098902086458f80b310121cd41774169874a245c0ea83a7118d051606689990a720dfc2dc85a7003a16d42d783c102b20acc4a081f7131e10541d283a714fa15b414c8fba827b0e9448e411188e6082203ec145077e01f41e18111135a0f0498a8707019a2ed2088c14500fa0334284856b077e0cb49c9813d132101f61968145019a266c1df807d0ada26b49c989910222261a03ec3c1078601f44b88169028a26d44698213065a03344cd8541077e4e4c4c8847323e105a617688d30b72169c2da85af016a05a2176c145136a234c109832d019a266c2a083bf078626ec9fd880327261fec4c886a7135a12bc176432d828a26d4066899b0a8200741de800f078622141a2832d11a6030c2ba80b11cfe12c474c432d910a0cb42da85a70b7216bc1d18a8a868b221419685b50b4e16e42d78168865b05144da8481019a266c2a082190b1a202439a80b305de22a2176c3c1078614bc98b852682f3418c306417789623b8a0a2c0cd133605dc0fb8991019a266c01083bd001e0efc1e18179135a20f44c389fb2046405c25a83d71dc62694278814482f307dc4c883bd078210544fd901a82ef0f1c4c3413d930e03344cd8111877a0f0429c8415078e4072066c0cd027a16e42d385b50b5e04440b4c3a51515044615a80cd0222005c2d385af001e1854044897a8223033409e8345135a13dc4da8987113605644a283a5074e24a41ce88d312e2084c0d085370da20a6483f858c819b03343f48168819b03340bc817702d213b44bf82ed12a623cc088875085db0f04241847710f643a44c541a9929e01c443441698b4e16bc30a8179077e06a41e083c302d204f4491928b02ee1c540668345002e0ef400782ed010a0cb470288071006227c4388981129e25e441987d1266a3b6ca269039242617143b342ed877a0efc0748f0b0bf62e3444f93ed10061f4440388330e2a227c4a7897902a20dac34d8edb289a40e417582ed004e0f647888e10865b4fb458f885885d7085c9df42e9874a2cd210dc5c72692179c3aa41a98a0a05e6066813d068a16e400b85a70b6a16bc00783c109ee13a44cf897f114e1c140fb887b010a262c23c8071082a384a0bbc0cd027a0efc1e189a3251613b44ab88ab043605dc10782e882ef0f04874898f06d605441a289ab0af61e940bb8793251e094489c894101a61c8c0d081a902f223420bbc73d02ee04bc174c3a711a1086e27688ab077e0f0c945895706d605441a289ab1106085410d873d243a261210dc8830ea615ec3d287230a1e06a40bcc3a112d9033609e82e9019a13dc2dc85a70b6a16bc0bc83a514f905e615a82e909ee03344c282eb002e169c1de800f077e415445080870ffa23e2066c38708fa1c541c381792546202439a80cd027a0d1419683a704350cb610c80af05de05643fb893c84371c541c381792546202439a8219019a02cc0ac82ef117505e6175813d068a21fc196885d26a60e7443640cd85d603340bc8864819b0bac09e801d001e03342b480c30de6204a066c715070e0bac09e82e9068a00740078179123a222c29989130cba11a448180cd04060ebc06283bf0786086c45b80b1114a211474c84d31d0d0e1e175813d070e21c458f88090e6a08641a28981003a003c1e083a5121e031405982ef126e19745a88978870f120443842eb85d213dc1c38985070e0ba409e83450b7200842d3801d0b6a16bc0078159074a228427b905514fa0abc1ce89ab12820c9c4b6829908ba1324175445d9dae181447c4387827a0d140ac83a5073a0e9c22e87150d3215f42c588cd116e230445d81a90da20a641c3879f1032192432685631189162e38a858b26a6075448e458b92d21fdc4854563877e0f043de450f91a21e9444181a10ea61c8a22ec3ab075e24d21a2c55d10ed0ba6174832d874e04f2174c2e900420ef400783c30286133a174c4d1027a158c2824179874a04f60bc89bb027a22bc196837105d224b40ac8949075e11744d3857d0a1e162c1a289b90aca155c46b89b1025e07dc0d08c031329162e0bc89bb027a22bc22e880e8a1f00841de800f0786133c1d1814288bb0dc41df83c3251613a44ad89891372224c9f9439f9d3e0cbc75f42eb87820f0c175845d0a1e142c1cf450f865e3ec222ec32f1f590e7e1978fb285d70f041e18f1b1e2e13241cf42e985d20ad400e85b502b20abc0bc89490b4e003c82a89bb027a22bc1b888ff06fa0c1412182eb1e190e7e2858f1c85d70ad40ac89490b4e003c82a88af00420a644ba82eb0736050a175c3c3078205644a4829912ea01f44d883bf2516269c2be88ff048644ec19683bd099e0d14175812f0736235a175c3af07820f0c7558e9d1d5e143c175923c868b085c10789b90aca235a174c2b5003a16d40ac82af0b4e003c82a8179137604f4457837107664ec410f80c11c6e212209ec179137604f41b788fe827b) (ReplayFast.packedGroup 6 0x2da0f5c00f03d51a960078e1e8d47003c3514689801e3f82340c00f16310c7e007831e8a87003c2a1465d801e4aaa315c00f2459183600791da8c03003c8a245bf801e44aa2dec00f220516e600788268b6b003c87245af801e430a0b1c00f02c5008e00780228b4f003c2df458b829a1adc331457b8af60adc8ff457b9e320ae471f456d867238922b5c2f905c62e822b4c3311e45159e11f823904760ce49f245638e12199a2acc5a90b6218522a8c6c327610f0610983c084df09b4137453f8dae2d8a14ec035053914d61848f0e892b01ac94b43a1892a0e8222cc03508b103fe09280fe883b160420e450fa71602020ffc09b03fd00060008cd28a17000468944e1800234a2269c001192512be0008d60895700046ae44778002341a239c0011a3d11a60008d0a88bb00046794457800232b2228c0011ac910560008d4887b300046ad43c3800234f21e0c71314cd0efe1e28bd8877b083c2a843ad8c5620021d0c5ad17050e7e1d6871c870f153c60f436b86d6487213dc0cd1df63c9413d8db286ff007c0068b8702850dee2b0850486f30dec2a5837886f7232c29a88ce86f314fc4d44345847e08ec1bb8356867f08fc11d87da84ab21bc037889c83d31d2447e41c3847608f484141b980e601d442b4081847a08ec8418080831b04bc0a5c06f02f902060a588b9031a251c3438943037202041d189008373052c88e88b8810323741218081126608fc00a8239047600341bb837b125e0c5477e8f2304ee02246da418d82960e9c45c414b829622540dc8947037a08fc00f8239047a00340978143073e06341d289011d420ae45c88e22831b08f411f8239073e0cbc1d28901056e3b020a5c2250766052c0dc8947010224cc1ba892f11ba0c540c68243074a24020c6c23f047208ec7518efd1e46063413b8db48297052c4a181b9128e1a2434080811266214411f8239047608f4095812d067204dc19883371dca3bf479983a506ea2404497825511b9052e11f823902960ce4198812f066e3ccc1bd8894829706f40408933047e007c11c823b001a070c0a581e906f60de449783151d460cd476941e9838624e40408933112a0cfc10781e8838713d449f854909ea24fc10980811266067c0e184f9067f1d1c3ce874b0f2e0204499819f037a007c006889502860dfc1af8377125e054418a833f068506e60de801f001a06e41a2889502860204499823f047208ec1bf8377125e237418a812f1d463ae41368ec086ff08fc11d8357125e0d8c18a812f1da50d1615181b98d0e250a040c39b073a0e644808239047a2e442328c5080fb06e403e407f801e088c1a2807f0102476c9124345801e04348a580d723b50886110856503c50cb626d825881b7036c085432983ba02748e84319989e2ba429f8c4a85d317542e38f2e853f3b2c0fbc3391e55075635286008353194c0acc6c30ccd04160828c6f1fca10a47ec41059fc63fac2188fd4810b003c36e86e11fc101f611f823d0dc60e5a036c16b0d66507a010ce671fa611347f3401d8ba20f2200bc17314e23b5a007c08500da06a401080170b5e09a400e807d001e0754434808702b2041443386c304a6372a0eac0170b5e09a403e80170b4e003c15193b101120ba2082c07d0b4e003c1519119053d008607481a900da005c042807d077a003c1df80870042253c08281d50d862ee20eac01d1bc1041618485bc804306a40368085020a003c00b80e9010e16bc13485b90042169c0ac893704a60c941268daf065e3722082c06d001e005c0748087003a01f41de83bf1c0a1b0c6fd81051bf906a60368017010a16bc13488e503aa218447681a908f207dc47741a991da007403e81a9111e054477382150e82201c18c88f909de07dc47985590e010c6600e85892932163447f8531074e21dc49388b283ab44e446f83bf272623bc03e8017077a003c47683190112381436181d486330efc9c988ef0c9a01f427984fb11e62e8c47c42ed8c9a2e8a036c1a900d90ba6361829f849a2f0a135c37b276101b613593b104d6005c04285af04d201f41df86c3053e23b444f894f227201b449b825305d23e541488f7685d344e449b83bf272625e4042894f04a60ef41768f910b8a0ba2176c085129e094c2dc8021078217441748f99082a257418a83251f090ba6129801d00fa1ad42f386070522207417987190f064f341f3429f80d601f436183bd077e3812135c29f111e09ac44f429f853e21c403788ec853f01d4038886084d701cc42c41ff85aa3cd20eac01d077e0f046fe8dff08ae3802082c3f71c01007603e801d06be4ec4414807d0546056489d800f06be4ec400b81d5010e007444b888f00e601f40ff801d06be0ecc6e381fb04a6041444c41ff803a0d7c03e815927620a8c42c88970612223a0eac01d113e06a6151807c803b29bc00e413d815e0a6472840cd84de138200ec159003a0216066807d0b72008419387fe803b03341af8363002e16bc13580210b720ca400e85b50566003c0b78085129a06a4434894f1262447409e8731218a22f40cf821510a605bc01083bd001e0efc1e083c3028604bc6cb925f1b2a368c6d38da11b3606fc14f84ab0a1601540568318827b033c10a816f00420ef400783bf117a050c0978d971b2a367c6d082e707ee03f2082c6a906b503361ce839b0732)) (q (ReplayFast.packedGroup 6 0xb490744b3805a49d20d7c02d035d048e0168122894f00b4315448d805a442221bc02d0da910c60169114885700b487143e9805a16d21cfc02d20f10cfe01690a2823700b408d42f3805a1c42105c02d04150bc61af9019061e2f2a088cb43162e2d2c599811116910bae016806507e1090e26592ce83d3016c8e0402d805a1adc3878664821f0b3c1c59087049500b683b81e9005a0d1483b810f0d86492a0d3c1a7073d08e69f1825e821f08e41218cc1096a043c1ea83e920ee07a401685810b0a1c345da8505098e05bc0cc833f19d6322c2e8805107f60f243da872d00ee03a41754243821e08e483b83390ba6492c121843708620cfc215805107f612c41e487b50e5a0bc40b782f300f510de0f4802d098e16042c286c309f9043e246810f086d1236677810f821e492a21bc339199910c619c8c8688570ce466543e983d200b4243877504710dfe1c583a886f3001c921434583be4bfa19fc33f006600ac643433f9996009c64741438072050a179c2831989090e0cc82f08473160c2c28239094e090c66b42f18b021614361850485d716042c38a1119e90b7e01b82cb818a0afe008808684ab054c1754243867233e211ccce719820cbc66341e9a49608e42c3858303d2107c121915f1a4e10f46a54243995611146a54239885610e4218870f047107a638781e9085610e421882399a5608e465741e983d218946a58445195610f4693870f0473457c333422f800e4bf20f4c1e9045e08e41218d59086234e2121c449086e349a11cc5a30b6e16cc8af83e8845f08bc65e84391ab108be2278437195507a62d185830b0e4334210907b03d234e42278ca483d311242258cbc83cb146c3c241c58e2647da0dcca3d06723b72041c0090022028c0418193185906868ad949104cd023616a81d70119067608e933a82f34b341498178825b044c259848c803f12fc8c04015802a194c00f85590ccd007e1518e79003e04b40dc8254825b217c47580711119007e11f801f04720034985812d0e9a050a0abc3391da504f67e2832f1e5504de719832f1cc104b611f8239018102b6792832f1f8501f610c80fa802b0054056807c818336cc1978dde815b11d423f8976815704bc713407d90e60054238886e80373b041978ea0802b0dfc0f28015026e006c03e839912d501f615a8081019e086403e83a50732257c4b9864d0a96481456f8803100a1dfc3e890c524220674473830924d60bcc05580ad10aa020411780550e421ddc87b82f10612239a03ec399117d006e09b801503ca0dfc040801b123e25ac46780af00fa0e7410882ef135226dc39881a106f243140e2401b8036079400680c1010204dc00a8239047a086409688b5117e0c1c03e839d1196235415f9288825b0864040812d027a02bc177872f0e621cd43e890c5101248140ab895f12e6259c90884130a921b5c9a581c7033604e4296855d12c1055e03e839d135d04f6484807d123504b610c85790102033c1d781a10a6e04f44848911109e0e74326892b240a1c4c94486c915be200c0ab87bb0c322054346812c827b086404080af11460bba09bc01503ca0dfc04083af10b621cc426888110d6084c2bf80d30c9a01f443e81a10a6e0e64431839d110e481438992890d922b7c40181570f7618e431b8815025b1a0c2b38417026e04b42f582de802b07941bf8015027a07a400a81e50036003412183a50e7618cc19f8731218a20941a288d50d961c4c1654345833e2c7219fc2190102033c07e80fb067e02c4458433f80d61c72121c1e9002a07941bf88cf074a1d1c4db41e983ca0dfc0408243061222c447b808104860c2400a83a503d1090e00a81e506fe04f642d8881074a1d2444340158a1e00540f2837f0102216c439888110c6084c0cf829905e21e1c3c0880b0f3e47f437b8592802b07941bf8081002a263448f88cf0532084405782f123ce0bba00ac01b03ca00340608015010208f4461813d122100560068081003e005412188b5068a1e1c17988d904a6241419f81431122020c097806f1b310d1639b80b12195090e121808083cb0dfc040874d07460e6c1d381e5110e24ac4b98993136e090e14c80b3102107961cd83a30e9a0dfc04081e50486263448f896b05320bc43c0879f28ca0c544aa83450d0e26ca121c39b0746020411f8239047614d448485a912ca15844a588e704a6090c77d45a987360e8c29a895f0b76007c00d85b709a216c42d486c70d92259c21191b7262a157c88845b18d321a844b78345129516a6040864d0e2615e41d78b2a8a6b086436585352386244229ac6cb0e2615e404083af047e08ec32687510f0e205c17882990b5224642b089050a6a23622d4c5bb0b5216dc2d886990d422a2c1a289048ea31c4c56e41e5810221cc440886310d61c4c365829905e21e1c3c0880b0f3e47f40f285928e9b0e8c28747478162084404080cf01f61cc4862855323411cee06189248e3b08e411d80ca86ff1c7411f823906fe3ce238ec3a3003616dc2118ea70b5200341d3846520ae30da032c06526cd029e0538631055d1c06071802282af068410981568dc3026c9a346d18c4a17742f99057000e00241f98425093e06ac83c46bb8e161b12353c62f0b4d17de2fb8a7a801f003c89f4525801e14920d5c00f0355127e007849e87d3003c1f440b7801e) (ReplayFast.packedGroup 6 0x24341534303840e41a418141358ea204d2051c0a32795003e2dd8009002200647ac800e826b423c09a42c585623df42fa8fae826b04d415c804d056a0234183808b104e0ae415a804d062e0e4c0a6906d00ea1b0c2db909d0ca61c441624307856a04d40268827009a0ae415a808b1416023409a814d20da3f4418b82ad00e201d41ce868713d5023615c830706160c144e0406583fa005430986110caa454c8388065011a001c7ac4135826a0134361886290cb27a40388b4c826b0ad409a43078572291418389bc90c70ad415c93ae907310ac0ff82fe90531ac41ae4827829a38c2410c2b510330a8c29b47f7973e1efe3df8b4c8ea30ad41518135826a199230bc28304ee3c221cbcb890ae10ae69d882b5009a185c2eb865f0ea21afc15c842a85972064165834b072d1d4602686170dbb0ad429b46a1a25a4a9230bd3b1056a013433286c30269160ea0881c08a6f175c7e886150c2e191a259c5db219d0fd686381c687cf3aa40b983fb26150ade7aa82b71f710cfe2ed824e85970bcc19f86dc85731864350404d856a0fd4026803705720b2a161c2250b050ae615c82b5009a0fd4041c03711c6040c9e7848c809b0fd40d9915d056a01340458317044a0a8c1d98135214e198c0418536809b19a402682b987020fd2035d27107220354105404da2ba0fd40d982b5244649f43489393009a00f401c87f70cce02a422084b30fde306a026d15d07ea06cc15a922324fa1a4429b93b106be08a49c982c30ea2179c61a8c7f00d635c4044865d057201342469351162e2d0c525819b169630941d780d30afe085c3fb85c725ea207441087190f660f9c268815309fe49a425493488cb700dc32d46018c020bca3d5c4291d1514de71883f5184a14da1c9c62f0725196e9ef90d915c21eac24645f78dc6502229bc7510fee0fe4161c829056e0b0c72c4083a4e2189c3eb808285731d4432d828504f20ae477c43f58cd214dc00a915d056a218c1d386f30dde190431e839d0496031c1568317104e17dc1fa87750ca64a9c50880a8906327741b189bc8d5713ac1f945fb89d6051a1fac2b50bf500b601683f48c0317dc1f986ab0c01096683e82588fef20c415b82c31cad0e4e1c982ac8ea31fdc15b82c31cb914de3348537056a0e9c41c45378cd2043415a918310c61bcc377839d17222f1495a822901b64ba48ae82b503821d44333810b034214b432e8bc3008614dc0884863856a20e633380531071218601683f290bf001c9ef806290bb018c131485b8e0e0e3c1ae4859897e4b3a378c6f105e5209e41382c305721fdc41484011b61020632a82e5010218f432086ef10af1ac417948558e0e0e3c1ac485385fe0c0402f883690a33ccc1988ea4909f0ec43414845908a0bca3cfc81f0496001c3cf484d978a2f72424c2e501020bcc18186b10bfa09a2422c6b30a0920f632a82e501021a8c1794837886209a2419c2130422279a418d46d1e2520a671d82b91e29209ea2282b70fee502c6be482581e603d46be82b71b01206631186dd8dba169a40bd11722711abe1a086af0b4d205676b817308063ce2409c687189920462c384ce82f31ae40bc480f80824e6a405c5f707e11ac635886ad0b4d201631682f28fb71bbc3ed480182e64c2c2038ed68ffb165417f47f79e3e0ae472044b3856e0b0c2b641d381e603d40f8416d8966074c0e5816c832f0c040cb83918722028c67147e58dde0bca3edc6c105e51f4e83e85048da7191c36985a68f7b1a8c36247bba0ca30da3d2c0a526351e7e2d082688b2317f42c8435389fa0d4c30c85a68f0f15c42ba81ab29511e1638386c48f0751443c18db908123d423c1c403080a370a3c0c3371d5905b60b6820a8e8f04743a347778bba191a3bac6a307d11d5602180c48ea70d2c3a347518b4216b40f541938326060c0ad4109844604220cad0d9030b06140ca820a8e9b04740114569867215a2199c3331e55123e247948485930b141648fee8c2f1bbc29a459d8e161992247c59d091e2e9a2cec7d308f22eda247c47b175d109e2ce8617091e142421341218242082a2bdd27107b6199215ec3391d9502a68e980a90af63cac15e8fa68e8f13f419245238a46081239dc1ab0a591cde36b81ba8e4314d430a471d810a0bca388c91508f2120c5aa4537821a274470281c105c24da429b92788e1f39947ea842f1fa51c365c68c2f17791c0e024866922be4b440864049a652177402446f7a1761b565ce8fe708523f72237cbbb1749103e38a821900e6103a20dc22301b2082a08bc41b0dbe045c23746d189da01b2031c06300be082a33dc1290cf64c1a096c66d02591b262e290528d8f17448a846a780320522346c65504524ec406c91390d1a082c2d493d70cc616842d584310d431bbc323468da34e4ec432a8391014616ec67182b1229a1afc7e84683869e0d342dd86738146082a31cc6a91e7501963ff858109fa1a9a016c02d00c917de01685f6810700b40414637805a1b42315c02d187d188601693b481bb00b406e4619805a1882252c02d094917ae01687e48b7700b438145b7805a41aa0cbc02d032d0876016821c8b6b00b47cd45b1805a4d8a2d4c02d1f69056e016815a8b0f00b43394585805a3a3a2c1c02d231916060168eb48acf00b48a74537805a383a29ac02d26f5143e016908c89fb))) (q (q (ReplayFast.packedGroup 6 0xa0c1408dca85770e3c19141a183424ec2124c2a3010506860cc80828307018c13340838106060c2c182bb13a2129c38586510caa068411587910e0a456c5dd850309720d720d0c083021a129c124806b01da195432885832376068416240838306160c15d808305421e44382831918461df428184b90ac10c6695a86670cca412c61a83190bd5020e0418392894f160c0ff439383060e7415d85830d1a0cec0ff870b18461df41ae884b177d07fe33385370cc9060e2c1806b09aa1944076818303fe08ac086839308de3f5a0ffc18309aa194c03580ed0caa1944086857b23060b120c1c4d50ca6193c38582bb24fa31fc61a93b10452060c25393510cba00f40ff865f07d107fe61a8c7f0576135438593b10452060c25393510cba00f432a8c23214e01ac076864f03fe3052253c2bb09aa1c2c9d88229094e060e08088e3030601640e6838d0751129e26a8229186a31fc93e90a70ca601ac0769391094e504c14f4757885a381a30bc6171baa09b46e044d58cca199c2c184d48ea319a488f810c8d230bcc317c38f0b61160e3f182ba858b504c06542bb8fba1544162806b0cd2199c32986b7182a0aec37992b528250aee33386530ca20b1433486b71786486460a806b01da44e415d858309ea13ac5cb8baf176e2e145e3825307ae3dda2c1c6670ca601ac272948d17650aee333865300d60aea272c06b0cd2199c0768582858b08ec27291a70caa423c3ab915d209618bc162458380921c3224fca532726127c06d44b38dae0bca0e7c5dd0c8e415c36b800908d500b695a85f3005a21840e784b28a5b0ffc7a3449d8a0a1acc5c94485893a0eec95283ec85974bac330406b856a0b2c8dc806a88cb409487f8e7e862f0c5c132430b8eea44d215cc5330a922aca083c547020d008e0b18023041604941ae42ad8ae213d42b94111890a160c71c410988523a32035c10905960ad423283a7172201ac0864109857208a485893b104d60c2c16582b50d2218f432086f30dde0e741d387db107a4ad43298c070212042c08681c1178618745e2884d0a5a0c8438188010221042615c82cb0d2218f43778641107a4ec43ed8653056a0e74156826b009a042461287508d230ad415c822921620c2c16593390d221db43c083a88f6f2aac5258b4f12422d2a3c0c22922ba199c2b1810b021a070432787d7178a49023b6c691056a0b2c99c92eb1d761db2099ca4b169e2c9c5a58b4502a204ca3b6c39b04520c2c165804d22ba199c2b1810b03d6456c08681c10c9e18742ee8bc303c214b45de92b502211a4615a82cb26720c2c0f585dd056a0b2c97582b9045242c440b826b24fa1a441858667056a0ae475d826b009a04243a8d27d0ea11d5627691be8dbb15242a08aae8d632dac29e8ab485e30bc494942b985960ae4035932902190ae6035822901b60c2c165804d056a1a345de8667021a1944974915b17860ae43df4307800e0c1a083c553156900b61158107182600b22c1c48518350f6e32a8c2280d701ac08082b50b0606140358109856a020a035c2cb009a0ad4358864f0caa0cec1ed822302121c0c035861d0db90f6e35886550ca6013415a870324fa0f6c3a8c7ef0db91cee76583311f891b760d180a884e7066413946b18616199a317c6a30e390c2e165862f0cbe175c15a830b0b6d13562eb84d48cb720fc6f1462f8dba0b2e16586688b772eac2dd8409080a401a2ddcdfb0806380a1c9c043281a4ad2036c06d0a090b2e16583928b6b2f5c7c945af877e383220dc41b22b516a67c784331f2d15ee114915a896749e41f94183891a082c0c188e2893f017447144898c5e0ab21f4c423186d0eb62d386b109fa059a1c9c2b5021a0cec9ca8c51211e19942bd83ad044649f2125c24b103e168c0048422872329641b88b7486b336cc2028f26868336cc79483fb1e4d0c6631e8705093e140a18bc63d0c8216bc42b430b8dde188c3234307a79e041a182caf706310b2e381804d20e6199432790bd0ded0ae6379810483ff4d4430e81a38e1e11042148e66826b00cc7504065866a1e02026c04d00ca0ae4045406580ca013609a88210099019603282b5009a04d4046c6c30a6d01960d1804d026a0ecc0fe9153011a07ec84e80650cbe175c15c8015056a053405488251c6e0db441881ff06e20adc505821d89fa1a220ffc6250eda28420d1c135009a175c15a821d03fe0e441d885a9013e068c671421d83fe04d4313804d0cbe175c15c8015076607ec0fe90710bea169c27e821d056f1ac41ac421d83fe013415a81350bae189c0d182c483ff04d415a804d0bae48040d1c39d263d065e2eb8646810346d47714065826a013432f85d705720ad40d193750eaa4cfc1838065010208943f483b3032e03847ac87fd07360a9a040c7b71eba3e24953821d0cbe175c00a81ff0726454c84183b30406081c070873b1eb2164404082cb073e186415b86e4843b17c42fa821c83ff189c0ff85a706822044280421d8b7608720d1c3050702068a182c2b50572196c0d142b7902216d428041a3856a013415c81350966175c1838f89254e49cc00a9329062e068c2f983e8834704d4026865f05720adc233871106160c140d18a0887d3197c2eb91350d861af41d983e90e3a12222ddc1ff2105019603283b3216220e442f8f588727087c15343078c4a) (ReplayFast.packedGroup 6 0x8ac4e885ef0b3a456c1ae8058807b040c95a800f0cca008c08680bf0456042c327861d1c7a070406b823f0c1a04a4297857309ee41cc38185ef0a620a84035915b00b218542ed85c1045600f418980e906361bdc0ea83110f161d7405c90b700d20f447aa40b980d211c45ab868716b101a65a78b331556292ca0b858e8047040c11582a103d2003c8ca835501aa040405c80bd0b3a1564011818680b301a484e402380b2008a06ac00f020619949a880d505420b8c1cc8a0c86ab465417a81030cca08ac00783550172040405e8681287212321aac1030cca193c150800f26a20354156410387ce003c1aa82e102050f6e2248fea84533fac70c82831ec9040e3348229001e061c1aa82d5234e02e405e81030ab2058c23785a10206061c2ce872686ab0f6c08642b7856e08ec1aa43db88ca040c0c3833b0b2e0d741ed866688df1a8430a4465821a119419d8103030e11bc0f492a5226911be232800f0c8644b489c446582060cec0c3859d06ba0f6c33243e78fc6061a156c2e305da0aca081c1870fc6061c3f4810283ab0ab40ea85b504ee16ba156d0b717ea09dc2d44103855a41cc08143ad875a39bc8cc8e68875b0eb47ea83df889a3fba1d6c44708823f721d0c43320790c7e70082831e8107563a2842d050609b46e84103801e0e6442583a1074a08a40ea80bf017a36b4081818701720ab411f8e3d0216199429a80d70cba193c3f7831f0d3a17645344103830e003c05c823f017a058c0818101094e082a1d0c2ad0cd10c66008826685db0e2c171421d847e197c10e42ad801e0b840ea42318cbe17d41d641d583aa08a452941d583aa1fa40c34223850a404a0ead3b1030e1f8c0ea407f982a01fc0d141ff98fe18ba0eac00f030e0d1c1cc810d030e31fc19385b1185e2c9428241b78a0a0e8428341b5840a2bec2a68aee830f01a49d84143803206d492040b7a8363002041cfcb1f9211047314069801e0e9400bc00f0732005c034911f0cca19a432886c3035901a6034822b256a003c00b80bf25fe0b84332866920e6194436180b706fa070427b82eb05ea0c8c5cf8b6c80ff305433f84290d0901a603f800f002e02fc0ea86c30732020c16d814320e63c1c11480b722be02f41be910b0322061c0ff82f50ab20bb419183e70be606dc17584ed00d20814252408381062be2102c54f0aa631da0ffd4af16e507563348143801e0b8400bc10d016e005c33440b78332106a00bc017256a0434613800f14b64d4406a931b05ba190c98f819901ae4e441be83a30d6a1b0c27a84ef055a199c2b18089186a443c1ef852f0b7e0094251866b102a3b5c75481731e720edc2f385d10882181c71a881d104608c42b687590eca187c3d48e66802f005c0cc810c81071a1c57d401786fa1b0c04180170219020e041800e802f0df436186690452127c1be807f03fe4af463f800f07320c8400b84eb07be050c61a927d0d821b0c3218c2505ba4c6c05b84eb0d8601fc1af939103d620548568c21185631142aa8c4a816f150c0ea80b6802f49f4361800f002e198c3279229084612e200bcc7f02861b0c61282dd044606cc00b40b78f0e02dc10242ed9026313a111cc4f0d1e30f206dc1ab0cf902de28f85708107469c16b914c80ff003c1d2807e80d315d42b884ed016e06dc034407f88ca003c23782d5234e442c18c855901060b848c182ed0446036c7e890bd017e0bd42c4807f007a38f434e8a2915ee12941cc832303221fda25cc575024d129630b8deb1ef609c4796446f85da0432232c66905da0e4e8ee800e86330a8c04142ed8332020e041837c84d71f14171412382461292041c083186a09aa041c08304d71b0c0d4d1df001d020e361927d18fe07fc0d48589001e19a42b186670092190c32885bf0fde46ac0a182e12722020c8ec878715ee09aa041c5890f0e13fc041826ba6be119487f87aa83ff0e8c00740838a622c5457b400f801e4ec201ed10d2742473a016c6af05e5003e0168229001e016c0e08062801f08a4016823b007a16448d3865501b24574341800e807b456c8e08563086100b6041806b227200f4237837515fa2bfc0358083074e2a8c1ce8b01033e09ac587822309722c1458181ff01da0bb458684f709e213941c09181005a0c62176d42f05da0e4a25cd0e914a6036c76c919c88df00f4041806b162201ac041826b08b10e4e58484ed160d00f601e913906be020c0358afd14860ebc20d846f0d860e4c11483a720e60e745518b051602083c097819f0afe034c91e815316121584425928b0be60bac253c2f5287111be035808316221b0c22cc687161d106e361837c807b08a401e866900d6199c32880ed021a020c0358b03265211ba01ec22900790e4e1af808300d6290c58783a70de62a8c95a812f161a1c545e6430794c60c82124c60b2416116201ec06b010619a401e86671606127c99480ed0e1900f62b1806b01064e44529848d0cce2c0c044880b01da00f45c6408381064ec20d0c0cd1e4a36dc13b8efe81070c1c0d08083049217d483482230382106a18ccba517162ec2124c307029a020c11181a101b60c1c1248fd1021a0c640358703217a199407686d501950c6618382490a6d0c1e04187e90d1a0c640418223034221741838262863306843a88bc2858b1adc5e1426f8caa301a066c0cd04de)) (q (ReplayFast.packedGroup 6 0x13565f48608894f00742e8882c89430024353447d8dda19dc3cd447b9e963e3c1388e08885f407c2178e80870f0e1c25b8f4c8877004c984440f8b0e444a1e0c54f0a9a2ae21c3cf6b1e9d0d963d1838686c72a3c5a2806f14250d5629c854f15e90cee05880f883eb18940fa42e984ca10c436c826504c62174218801100261cda041c08306c60dc45cc42d189ba0bca02cd0f900b1092604f86728413002c9d541c3838614b46dc41c387ee10146dd41a1823a16c205bc07f0cc902161fb8da080b342740d08085041201640e183b3043e0ba4026800f016e2bfc5868a4313b22a8c0a88579025e248407584a71621082602c81c3041206860d0864300b2003c00a80850c7e1ef2104c085034246e41d9821f04122ef41b0420985e2003c5f98249093e0a9c73141a1810a016495986c481732b2c4e7847b1585021602c81c300b2184c00783b3043e06841b082090cbe0b4402680b91062021431582e90c8a0b7426a807101ea0c42174c04d07cd02160078015010a0e6420742d18412197c02c81a106c20ecc10f8611001e00545d286bd0fca1c741d482dd05a2051c1bc86aa841301640d083610766087c309800f041202e4418800f0cca41cc03f83a50e220e641888071066a36fc86f83371b4902e606690df017108260d083610766087c3329073174a4da4003837922da02220d0c3b3043e003c104865f03420ba417083c085d301342b7814d0875068632f8059001e005417486bd0fca1c743db83a905ba0682104c209009a0ecc10f800f20e6148c1d2839906761edc25c8e01062201c44f589e71242273219dc1a123063712104cfc91f9e003c8398fcb097206848c1916881730a3405c40c5967606fa05cc275066e3652041ca5d06ca29b202cc0590a0a377419d4059810616ec02c8083016e02e4062864507461eda062c00f06a902e604180b7001e01345f98fc91bc23dcc7e689e116962d342e382090171020e02c80c501060f0625083c0810703142508603001e020c2828ddd05d201344ff89bf13fa27bc10b869b08fa4f1a174cfc90a5e3782041c0c50942003c4f9804d0105031602c82e100b20ba400780c5009a0d562828ddd06a90ba688f81a0818b016432f800f1f9237847e584051422411c06280410342126a124cfc91ee63f3479282e90bd209221e0c6450c66003c1d1839905ba06844f389cd13d60f044ef454383ba4742297c4051f95148e007866520e601fc2478fca86ab0d545818b0d0906276202cc66520e6193c6e290bd00b1147e05084248a3b11fc23e89e686ab15bc5ff420b8142082a14ccaa505322aa219dc355067513fe0ad80c289cb0ce46ce44d5866a0cac6da428185020a346df44b98d9e18d44f3405980b240246c890048377004c0dd44a7873a2c02143c1230415038e23680e3238109ee7958de9050e3f2a066c27b0342033479044a1a1fa2d4c7e5449f816a02cc4e6449b93c212045a5448d801e031a237c5f50a3906ee00881bb00c511960b3910a80ef00ac03b433b8676295c1b28a4686770dc419d443b9b6e0cbc19c8df10e8e36721c9c06323810d8621d836106da2a0a1b7c39306da0dbc549433386660db41b78a6c87270e4c5a6443b94960d8c593442d86563c8a207c58107cf0f9c1b6836114b90f9e521836315fd0f46090832686ab0db41b7835486d320ec1b4849b2056111c73f41d983b23d3a1c3c38715dd0e361978ff683b30cbc7fc41d786920e341054109888204220e8c1d903a2082a0e6c1d7039a082a1dcc0c307460312188ca55062228e21c9c37114950c46524874914b10b36188841e8247148c0914125859a3b1a090c12502410226168808886ab0d84543433b86da0d8c59741ff9d860cc47e1402183fe0082199cb0f06e2290a18dc0a707324b8a188c629100905f6097817c861b145c25042ed8b561e62168c337066a3a82166c3391e510afe14782811ecd0816813820520690aee1998eca84fb09f4797422384463d020e1c6a903850a861768326853b0db4002427d86723b3a00dc569003508ae13e829d045639ba14ec447085a399a13ece691fc610ec7f7422b885e3f9a102c4351d2907fe0ff92171cdd07fe21981fe80d701ac72584351f2d07fe21d8e6483ab075419b8ece83ab09f419b8eb680bb01742f141cf801e022a0e1c37714f105d632681748383013418641a98c4a073a0d1c483081d061e02685768253070c2de4117809a0c42085c6790575040e168880e8203084c85040ed8cae045a06bc03525290356026829c817f013416640bd87722f8205cc27f0ecd022676183391e4901fe02680ec80d73e3c7c6842f1c9101a6578820515dd01960d1870f1fc610d4734405980b210fc37d4059a01e10a480a40499e4e0ce4762403d80ca3b7a011c0370186005e00482be801f003c1d280230352003c011866905c2040c00b87e300b1005e1c081030456008c333935100ae2f2400786690c9e187419d8653185e01243218597256a14c403580e9186a02240f5802500764ec400b835d164a0c74189874f022201fc0348b8d0622174ca1b40238206008c361909c8047008c1c9800f004600f4170800f0c86185408182a103d20cec9528186807b003c01182e1001e008c32186150be2040c32f82a103d20cec1cf805906b606640ff40238206008c01e86650542) (ReplayFast.packedGroup 6 0x3c4e7847f058e2b1405e8a3b15820f1c128808100a60f2c1c08e08810302f451d82c7158a053c56584f1158e1a6411385311582094400789cf01720f1c05d8f3d15762a8c067948b01fa1f040f387f309ae121c9918e09031e020205dc3c70e661cc43e187cb081a10441ea860308ce198420980ba858f02f451d84f7029e2b2a129c4f1158d094600789cf0d362b020d1c4fb1599053e05e8a3b029e094c566414f887202f61288acb017a2b3c38980b9001e273c32c81a3159a1924551806f158207149ed814f157a16041bb821790aa0ea20f6c713038a07cc89b41a384a2196400789cf159602f456781a3158e054c551806f06e652620d1c2510cb2003c4e78aa304a22b2c05e8acf0e26085c2c988030ff601bc1b9933529322af40f68ac10d6a02f45678251159605bc0d183d52516121c9418ac9251a144205ec2511596085c0b780b915462b043478075001e273c1638acd0cba1c541b981a30c0a13649e393ed23ea211c1ea8ac70d261bf434b8695100e200c40481f303da4a2c259850f0f861e743fd873501fa121c5648abf29160c2428a83310ba202f41c442c788b60b1c2758ac6858f22d405c825115962a8c2c68abd0c922b0410b836b0e7a1e4c1ce82c7157d19261b68aa289b32a8c1b9825115961c5426c939700de1a322a0c16f039d116e55184d904a22b2c5628217017222d422d8acd1582163455e8541269916361bb85810d4a1e122a0c741100e15042c644d984a2196222dc373001e273c037825115961c549d38846863f054c77342519582003c4e78f3d063e3cf455d800f139e01c4067821504a22b1c0a98b391dce1d0c23f91a286d7054c5f742519582003c4e7807109d22b14128816f0172199411692a707664c9c8de93c51c1212ec6d24251801e11fc4e740b98c9201fc560845b159a1a2c00786530caa273c5618abb09b228ec05c8071042a42cc399872f0e821fd43bf836b28b220ac55e8ac704a237741af84e9274e1e5226cc6551576194c561800f139e1a2c22d8acd158201fc34e8acb09e22b1c34c83d70f421f543ec87f50e7213640f3869b21651a763298ac3001e273c22d8acd158201fc38a91210d3701cc551468b8d162b0222dcac108b61a2e2c486531585162623c868c88b7116c5658ac100fe003c3298655139e2b0c55d84fb147601c410a90b30e5e1f443d084ef158d116e2c480b908730a8c51d40b99596003c32980b902de273c56180d1043201fc3248ac100e242cc39787350fa2202422d858d018e10e40458d8a8173003c32980b88cb31a3c565425384a61a1c5674253801e273c3478b1f10061e744038797073a2afc87c87e915460d7c55e82c724a24aec5638ac90d16094412986d7158a2aec2ae84930cb214aa347c4810d1b003c4e7468589824b0a341cf2b0bdb0cd47e540558bda0152043c00f010d1a06233846d040e07d233fc2f3069618aa33ec029142919ce0058013010d19ae7e38ddf05163c8a32eca3b15962af45668071207109961a782648cb738cc6c1828b1cd9195e03185908c9b2f447ee46079bb2181a094c3bb0251165e265814686bb0e8c0a3423787a20d7202ac2e700aa08da22fc59708bd15665e98f4a86cb15641b241b987320c820b9c1731e7210fc0dc46358ba2436a317c0a50845181e7f98e2104ee3e8a144c3fb1dd1076630381d9080e0a2230fcdbf065e37d203bc07700561ca230ec3311fe9185e2f092c08c1b18346dd460fa55e441c15886df0a4d18361978df28c0f3db419790008bef076c57945e3887a3f722dec7571c1915ce32d883f1b7209b46e645598ab251822b8c5e31b3114f671f8397867238a2168c51905a10c7e0268abb06122a8a069c0cf01a627d2073c09701cd0afe6c1827f1c8908162fb834b213d04260848204851337041978df684f709ec140c281063d088e14482bf04450a267f68f2b05123f2a0a4c03f0291041e0838397157110be29e8af715f614ec57a43978a922dca06dc571072e036a1e0c573078216f2142c2850522364a084c109085d070e0e18f548a7b152429e447d8c4611f202ec19900b917be11f874c8bd7003c00a430b8cbe0c2a099c36102650c5e11d831686a708fc1a9421b876e086a2d6c7090c5d052e1b9814a85fb130417e43c181ea03cc6c6420b8db6029a0fac1f5041611aa0b3c5ad0d5a059a034c3c100d1048609083208a7b154c29e40039b16000c70b4401880240ba2f1c3391b650be617c91c08b8f50e40f145bd9bd603c473545b58016137e98385ad261113762608bbe850f137c26e82868b630d2c1c782f281bf037c236448582163ce21c6c38d1e950fbe0cc81ce8253158424240e5a31604a2070ce8901c203941f745af9dc63bc42038da4825304a480185a1284516a60778e7c8a7b14f463e459784ee09b46df45758aea3b8a2c7c00722d90d5679c935f24ae0d52183c01b01ea4c2a17dd2e50c560bec1834583969e1f345a5457b8c1e2cb22bbc4bb1fa915d671484351dd515ce7f58e9301de38622b6c009049915a63478b4e8ab30a441428db886cb3c9c7ed828b1bc50d563d1835506c90bf626d84a28253462c80181291cea0bf208cc191023115562aa919f1fd5155660b8e65087a39a229cc72524cd14be70d8f2b1fda0a2c6f440df81be1c02296c46d01be11aa291c2b90d61)))) (q (q (q (ReplayFast.packedGroup 6 0x9fc5e182c504f2460c6bf42c59786460c6c742bf84fe2f0c8c190fa84ff2f0c13f82bf230639b215fc27f057e2f0c87a8f750d6e11347f9427f857e2f0c13f82c523063912162c2bf178643d47ba827f089a1adc7bf42bf858a37bc6f68bc3069a010419282be869b2f0c40f834d05b6360a1a6cbc3049a177c6f78325a1ea11346f1432383221a120a7c14f0499038e329927701c50c360588aaa86173fb42f38fde860f173c2e48ff2800b001409c8a38841315a45a241e584124e0a07ac5f508c903c607a8e6f01e23fba0d6c6c30bb644b40d640f581de03d474b41ad867e0534361916d001643d48b782f51fa206b42d6807707320e941be86e50ac2140c0f28c36835b1b0c29a81ac834b136c0d242eb84fe1b220d2c4bd061a00640d2428993c211d45a1426f947e274a135c5af175216bc2048402810b02142028288810b02146d24231869a2172064c4831d5a009c6df409b8136078416a80c884131da412d418d8e161d4a0b2c00f0dc1050e1e286f6824708ec11840ff83f2048a05ec36d031902de50c830917f5028e1cc826a80ef028c33490f9032201dc1d2814d073a028c3f48225001e19948479073016e2c2c00d407787021fa4051866504de194483982a321f2089400782f50c2a17642ed8077017a2e94029819107320c8c5cf40bd94060bac27880ff017a12e454640bd817215cc202816480ef0a8c05186650ca218542ed85d905ea1fa41379073001e01dc50184f1017a1efa03bc2a30f7e1fa405190f902de0644332826f0ae602e43278e3d20e6003c03b801b06460c941c5839b0732050c10483e880ef1704029839906464c2c7548277050603d4028938900ed028e15187e921f2003c35b80a3060e0c2c7e885d7225a0c5c3f083810322042c37780b900364c2c5cf80f514321a1c50b430b89120c1e05190f90d6e0a8c3f4800f0cce3f4418b87e1070206440858b9f13c20c1c24240a38d6e0a8c3f4865f0ca2194c24480a306160e6432187bf06aa30941e790570eaa002c1f68321173d0d563f482a30cbe122405190f906160e643df83a30ca6194435b8225070206447028a0305d613c42768251262e0d52185c64f0cbe01fc32385dd08b61efa128c653044f003c50840a38d6e003c37986ef0c8a18f41d3839d054e028c900825100fe194c113830b097202a426b8e6884a319141ce86ef074e003c15390f90d6e19fc2448251026e136624f84d7810202c44ec44898d6e0c2e1c0830a81471fa4112865510a63df4051856686171fa45e1826f0ccd08f6313823d0bae191432f830b062e17d436c87fd09110ade2f982b6895b131c95344918bba4c02201cdab0806367a241c0290062369203ec483257e01f2233c5f5056d117e31292e10a360c5a22dc6670ca61c3221dc00f0c8a4eda21ccd8b1c1210d470944138a06155c28244118fca0ea21a9d07d06a63772206c65f081a1adc9af440d881a192c7b2832f066a3ffc808811d19be16c4192440d89fa3ffc198832f1dde192c7b243fda54e14121fbd1c100b10956389825487af1324248439583ba0e2626492fb207d0dee0ee803f20a10dae299853b16e50d3e0978c1084cb1c1c2188264869714b430443498c461b4a18bc5d7001e00541cf85350a4a18520c0c00f0316060427f430189761b1a17fd12d00b10bde2f480d50eba1c6c2ea826d080e182a02dc05b006e021a163c5c9051642446b142b78d8644d2158c58f238109c60078f8884af176c7a9419383264362052c0a50329074e030807f04ae074c1be842b0c46065a130cb7b061227ca0e9c81904ad02ee0318f5880c346e4007804d0fd20ddc0e7826100c22f0c1a3834f077618643bb83650ade37e430683f91fad01863f481cf06ee46e403f80bb068e01842d883a88177175c13083770fd2073c8dc80bb225a018205dc04d001e073c8dc80bb06f20f8c8e092390172074c500868713fd02ee0e7800f009a02ea130c07f0fd2073c8dc826104e22f0c17b884e84e3189c03f83770bd6175c1818857225a216c3fe426180fe098417f85910c32065c12bc07f0ccd094e1c081ce84a3094c1ce825084a7003c03f8253073a1652129c04d13b20e9c040807f05fe02c40638afd28e22c34240869f1c95094603f825104a60c0418b85fd0fc9094e320863d00fe48041588011109216e42b14251840607f432b87e4846f37741dd838484430adc134805883cf013c138867c83a3063c0e741af8b8e095c19341a38bb244b20b5c1cf05e1053e2d285a108764c1a07ec03b1ca9032e2b980b9080a0fdc0e187a7174902f605c9073142101861d180bd00c2003c05d804d003502ee2b7930a80c302ec05e80cd06fa0e6c1d183a717860d2c1a4884b00c20ff427380ca80c30e6c42580cd06fa0d241a58bc3074e02ec05e84cf0aca157c0e880fd05e614d428286d10ca6018207ed0ef21e21852065c5d90c2a141429a839522be088205dc0cd06fa0e6c10f8bc30a061acc0b5856110964a2c2f982f5226a02ec8398060817b0e6c25680cd06fa2f0c17a8cdf06f502ee0d782368173117c0654081829e2b2c05e8a3b034602f451d808115860b1c562814f15962b042c48251017202ec20640b9817a28ec0a78acb1582020456180b901770f5c12940b98f821f440408ac3029e2b2c56085891c223cf455d40819582) (ReplayFast.packedGroup 6 0x1cc15240db81b60c24a1689c682ff04d46c9826d1b29036e539812f15a9021e142808680a7014c06d86550cbe015c31c8c0681b7190c00780150c7e1a8c32283a30cce056417986110d12087484e81ab01b605fa029c00f0546073c026807f00a60564333909d07661af4308848f03f61864140821d21a643d40038220832f3fb41498de8832b151c5b54005869e00120c9c6c30cd1010601f804115e5063e224843f1ec906161d381848313134496241879c860ce4716415786723bda041c08306fe055a0bfca11085e10320b3c3591e5505760c083ac82b711fc0c987cf08a504d614182771d39040e21882668003000491e40eb800203aa01ac0010e4500c601881351e4d00c601a80311d89037e06f8fef0bc63fc206fc0df1faa110c7ec40df887e0f6a06ad1b9029a061a052c363031d026e04b809a812b127c04a409b8c4a194c3f78011217a4194007809b0c8e12442ef80a50cbe194c03f870d0ca2195400780d501be02a204dc6530fde00449b480090cbe194432a800f0c86415c04d81031c0a0e8c1cc826701be015c2c184f50411040e00780a48137194c3f780090c86415c32f809a81ab197c329870d26d2194432a800f01aa037e1338057051103567958fed1fbe0b1c6f4409b8ca600449b486510caa003c133801700ae38143df40998caa059c6038058812f189400780150c8a1904379809700fe194c2df841f0fde18bc85e820d0012416c2aa40978c821914312800f002a1f9435185370ccd0256058808080bb4ca402e866705c201fc85492e904e2041202ec65f0b6e003c00a86110bae0b841a44043812e02640ca4041818605fc0c4815a805b095c02c400180ba115c081802d00820f6406a84e109760dec000404189624f44270402d8206017422b802d09c2010c02083d919fe1fac3e391f3099a000404d81e108d2025420a938705b6037a020c10300ba115c01684e10086130c1e6402d820600b4228805d08ae010422e843306721054000809d001e150a020c05d08ae040c0168451008210cc20a809d05b6422a081c02d08a212ac06a844909c1035602e845720c200048b085e101bd01760168451089a13842278513095500be2648587081e0b44262402d83d200b406a8457082a10d4270402d80ba03542be85790c4a115c01784e10bba124461281a9237e43d482b84d308ba001c004800d062e11ac98d84af0aba194c1458601005a3b545b2402f832e12bc017844b0de612aa017c02f0c4a112c25586472672177c22e823d02060f0c285815d0ec234d211ec4bb0962000414d83d882bb1c7c67f815c832f18940cb8625089612ac376831680bb01740f4c5dd079e43d400080df8672117202ec05d01be11ca0aec1a507b1037e19a82dd08b9017606a805d08ae12ac22584e080bb18fc28581e901aa115c2708435005e105406f851b0a2e0f6467f815d0fe21d9402e8317095d01761fc84071a6a0f0c269805d08b9037e0078015083e109432980090032037c0ac87e083d313840f484b7095507a625d82dd08ba00041a2833508e5040e1fc801d210a0f8206ac10308d2142c026932909c2174414782e100fe08f43338415223e025422e87c9006a1de43b2880d01aa09141728477050607a4269428f8a16040c170804d001e15fc2bc8bb713fa462c5c28309161908f600792e126ee031a081c23d001e05940818ce5007e440211ec2d900fe189c939915d209608f43234279809a0a0c12240a5814202920f6c3f308c61fb20a5c42b1fa103e607c804d16fe003c0a583a315b209e40a38a77025e0e645f38a071636073c037829d190a3674075837702a22f7a07cc0f904f20a7458d417b86be447207cc00f140e03e4604848104f2003c0a58bf101f230245038a7700e207b4606817b01164fac37c821526220a3c5ef8151243a1cf43a187930e6a0d0c8598bfd0ca6143c18a8be6851f0ddc6f0417b80e2085440388090e821cd40bd81f3032503e613c8a77001e281c0a58bf100e211fc2778c05063e1d0c39a833b01f22b6405983a316fd09e6151814b98162fc403b8a77001e281c038827917fa034423c828f03261ccc3a0876f163618141b9814b06720a52147cc0b009a2dfc1d286cc84f309e403b850684f342743298bf1001e2c6c8de904b0cce41cc3f0912d07961adc065427580c620da0abc851065e055a139c0a926560b22124c249088211347d042499c9e10fc72541ff84f607568b690f5000e0fda0ccc2490565064e10a91f88203064c59440f3825e152c6ed810101e60fd20c7c18f1bd2003c50991bf08ea378c6188441085210f48548d831bce117c6f5418f9bde37a421f84471b0647cc6f14185874a031a043d4811b55015e13f81cf04e609fc0e7818f058a09fc01d81cf00ae09342d29439001e0b0a02bc05703aa07fa02bc27f039e066413f8599007609e40e791ab0b4a021c02b8275031e061477094390c3909d613c827f039e09d40c781851d7a50e49dc427984fe073c0cc827f039e1ee41928279051e391c00782db05bd0c9613f83250ee209fc3dc81ce864b09fc0e787b904f20a3c1628f8b064a11347c343258c2e09fa162c3ef04fd0afe03b837c84ff2f0c13f82bf058a1adc2268606858b09fc5e182c5052209dc87a8f90858b09fc5e182c504f243d46e642c5978643d470542bf857e)) (q (ReplayFast.packedGroup 6 0x4b3c01940dd9fd212d406d8fed259e023a033cfd501b63fb4047806681b70fbc0e880db1d95019e03381d101fd019e1e280ff04463cac2ea8de9177a019c06e8e69021a15540ef849f061a287206ec06704460f1407f8bbd1bd23cac2ea803f03b63cdc0c0809d07ae0412033cde9009e01447bc8fdf20920eec2ff806704760f1407f810b0226043c007818b02be0e54032862501ba4d6c0f6931a82271554082803f25d205948c5410fa88603fa085c3c50286037c1d684c9013a077401f83290bde058c0ae90bf20fa106428040ff85763f2a06ac5f31e56185436185ec811f37a47ea8603011e3b2c07f8fc502163f2c0cb882f0f5e1c6c3d8881b080e0352085c0451faa20bc3da872d080e180c015814f1ef2015c06c804f067a01ec927816f073636b207fc08f1bd20cac7e58ecb1faa20bc3258fef0cde01143d8881b0f5a1f9c0c88323068a3fa47f586710b96134435a83fc811f04ac39d8de901b63f5441787ad0fce1c642038603005603fc7ef830b00a24b2c1f2810b1fd20974336808f046608d47bc810f1f4d023e08984550fce0f7410d808f082e109c7f1410b8c06426c33d833d1ef2015c11c40ff905e1ed439687ad0fce41641af802b0c060ed418990d101fe3de402b8fe9046603640278d790226097409683830e2e01ec0678215034d03fe84d90d1067a499c7bc40ed85fa3f141958fca81ab011435c859b065603547e281c91fd5036629c882e81273fac734855521e60b7406c40339fd2036c0fb811301da37a47ea8033076a05342ed8257049e2e947ef8e69060201443d68093059e3e9a076c3ef01b70cdc7e540d9889e3fba06ac6e91fde0b7491040d3a1e214d2062c5b70e41030699180bb8176131c25f807f0ca63b542368203018a03b485680c1040614ac3838207001e005403f868900ee2e4a062c07f0ca611b441a851f0b56168c31680c501a316dc30a40c580fe20d4329834b0cd1030633485630a4e14ac10190e10f4902ee25682268087010c1dc40a583ae0f4204bd32922be19a204ace19080240ea044c36b032a2dba041c78f16e615345ae407f810601fc994866880ff144c03f85dd20ae001c04190a901064da433340838106460203fd3230996022487a81870112025487a8097088a01fa04bce43088a3da204ac08921ea3dbc99184cb02ad022699180830c6619a2043c51d0935020e2ec85f30ee6185400384eb258901fe99184cb00c30ce477940358546073a000c061213a00d403b837d009a00040308b031e7a2bf484e80771486003c4ec86c309ea13bc8548b07161205d45824061809a000403b8a43006a2bfc0a8800f13b22c340308b1100fe0d7c0e28b0280ff0004026806116222c3403b8a43001e276488e80f30101018602683a70102000403b8a43025e00d41f38aff02a2003c4ec839d01d62c0201ac04d000200d404083a7043e2c448588458806b013400080771486003c4ec821500fe06f401a8b11025e01841af839d160203ac0a98b090d6612cc58187950e7e431404a80c480c301340008077148600d4588812f001e27642f5807f213a2c342c68b0f06661c54a1440358dce06f403f8035216216041bb81fb042d00d602684590003000406a839b00ee073c029807f009a0e7401a837d044205ac7ac846f06f2020a01ac03500ee014c03f8061076607ec42a884480c301fc1ce81d30cc900d603b805300fe42741be839d006900060268001010201fc88e805300ee0df41d3803580c21992000c00f037a031c0078053009a01dc000803514da26fc52f8a6b033e05a201ac00f000201fc333804d00ee15bc029803501620ccc0298077039e361c0a6837d1afa09b46bf834703e100d6029804d13fe27f41b98788800301dc029804d1e7a021c0448001006a27fa044c04d28f1021e839853721510006107909d00fe162c1af8f3d045a01dc026803513da27c44fa80d3033e00042b78e5f03d1000602689ed075e083c1af81cf037a01fc4fb814702620004043817f02a647041c9910b04ca0eec4fc805f01fe4a2a01ac20f213a0d7c79e81bd00fe0134184806f16fa2de406883ab033e00d40a8815316ee2e0435983a9086e0bcc20884b309d21bc420f8e532302049a01ac035225d018e03182a3039e09fc36182a3039e0882031c2a300a61e7c031911d076607f404b808880c71e7c15180530762018c1cd80a50176080c04b801a81770ec40528063073a0e6c3cf9049017609d437180530546073c335801b028e0cbc2cb92ff09ea0d041828f2c814b042c470827480c70ec43cf805305f6006c1d88053054603640e5806304d209d438481df039e1e7c05d82fb0cd621740ed90990cb6412406081a9065e19bc79483b701b605b408d84eb050e46cc1c380a481b73cbc2e285e505ca0e9c0e782ab1e1a0b049758bf681b30bec3cf81cf07520ba400d80c106f2025c41b82ab01b21bbc9f08c510add025e1bc83e3106e3cd4421405380a642a406d81fd0aa2005402982a3039e1b0c329861320e6439c2368625012e18dc35e821d263e01648c580f481b71b0c1d9405380a619a415181cf0d8608340ea86c305464474106800f039e033480191c106f207fc11e8283051a3a9479f83ff01b508f611e833509c908f66db83371b25088602c90f301990836029908e83d3013413041a980ea) (ReplayFast.packedGroup 6 0x1524555800f01ba191426c80010a620ae42a486dd139a120427c80670e2a086403e859301b607cc403848709261fd494f8ab081bb14c415c86d70de9036e99084d5255e41bc322843b00021364040860f23160a64728405d80ba19a206ac18d0035033e0c8911c817f189c06a40b5801e0402057c201046100a601482788067003c01940a98246442a02ac04d00a9024e09a90c880cf02a458780cf156e02d45a6809316e2003c79e89e91642084423f82ef0e6243143bd806716ea154c05f8339038d019e05780a9161e033c55b800f13d2084405a8b4d08fe024c5b88f3d16420bbc39890c509ee2d7c033854f038d02be0548b0f019e2adc00780b5018e000405740cf969a02a4587800101262dc403b83a714ae2dd431d800f1e7a27a459080b3019e056c5af8565246102a605480e9074a0e8c55b807714ae2dd40498b71045a2d3443283b306be11fc2a980f680cf024c5b883a7156e04e403384f716bd02be52b808b10ca360a049c0af01262adc1cc8b3f033e036c5ba8713001e05544f440db874a02be00789e909022c3c0498ab70a9202bc000821301b6481c07d40db81262adc0f78bc081270e8c587839b074e2cfc5ba86cb012602a600789e88127086424091c280cf143452b404799be06ba022c33f0cd1008e007802280733e3c12f9016801b0e8c006923b099202a4023803f0aa9003601f800d0152011c049803922d60dbc09f83a516d900e602380a9008a019c01c8bf3066a043a049c067001a02a40228039008e00fc0498bb901b60e8c06e40db8012001c07082ed07e502b612c8356812700fc02380a9001a019c35d916b01260a8c1b04067807e011400682e30072011c003806705f20162033c03f008a0034054800b00ce0bd415080ac80cf02a4022800b0d7a019a006c039008e003402c40678d2202b2006d09d0216011c01c80db0cbe16dc2eb80a9001a002400385f51eb2003c0d5835308d64b14033801c8217011c01c80a9177a042a087cf271b66101c797410b8072011417880a9007200fc00e810d21520a22056c0ad066a10b2076c2a10b660ab2054c0ed0152000400680070216190c087837706ea0e8c0a381130cbe1f8426e41138cce07ac32981b6821f03b400083a325fe4a9a085c03f01da011c082c34506d103b600080450072011c01f83a3074a4274076830f021a03fc1cc85830b760cd43c140ffa15212e2076d09d015200040228039008e00fc0058007076607ec11280ed01260bd406d82a10fa503b638587090cbe0d6c2b5810281bb13cc2fd40db8bae0bfa06ac631186d02a60228039008e00fc00380a901aa01647ac82630ad6198a06ac0a9000200e402380070766016416b81fd108502a603b837d0d86011c00080a900ee0df402983a3028e003c322835f008a00e4005812b25fe13d427587b7010e0e64190831103b203542a4857a815300040228047007e0e8c17180a925fe049c8a6831a81ab2ad45588255157102a603b841a8133194c9b440938ffe16041c781a0811f1954328865306321fba033c835142100ce32a865322cd00be5228e11149900b6000801c803f0114191401d806600b400f8fd5003a00cc01684bb1d96019c01f8e69096e3fac017865f07bd019e00e8fd5006612ec7658067011e13cc342408f803a3f5401984a9005a023c25b8feb09763b2c17a8fd12236118428c83170285023e019801d095200b4005811f1d96375c2bb40678066007425484a300ce047c39d4067803a12a401984a3005a036c888867705ea16dc361801f0131004e2f984db258e0fb400991110cee0bd432985b6805b00b414f8ecb003a02a42bb402d805a3cac2f6801d011e011c7ea84b7068a3faa016c033008a0c8c7e5802d01da00ca016cfed01b617140228033003a12a46f48fdf02f213449a19112803b00cc00e8ecb005a019c42c8f2b0bda0074765802d00ce011c047c3230065019e7f680330982047c06d8fd5011e2ef40338f2b0a5e064437584a1029204f415a8272805b0074765802d22de1a0a016c0db003a3b2c82e803309821b0c0168ba50322051c1d38b6c805b0bd4964401d8066036c6f4801d02e23f2c01686c3012617cc26d83ed226a41ca049c0db1bd20074016816f006607dc87a80930bb6093c5d284bd021a0d8a016c0db02563fb414f90f5011d0076095829f0066036c054808f1fda00b406d8de9004e02a400e87ad0e32023c7f685db00662e947ef83311f8a03542518a8f09a213cc84b912d1ef1035606d80a9011e3fb401984bd01270cfc049401d8066036c7ea808f003a3fb45d2802d865a00b2054c859006702a40198f2b01aa132c15e40b981721b0c0d140d580663cac05482bd09923cac19a8fcb032204f40ce8554806702a425480db21ea023c7f680331d96036c047916f1fd902a606e8f2b057a036c6f480dd1e5600a40548fed0a5e03540c880ff065e35547e282b5023a12840a4827281ff02a47f68fe901b637a43b187b320c233447ea40d581ba1a0a054c0dd027a3fa406e80a90bea035411f905d075a01942eb86250b4e19d433c839e815341747ea84b10152035601f81190d0502a606d80b920ba3f547958e69089a3fbc2eb806501521bac06a8ba481530ad410580a881bb03fc06e863323060eb206ecfef01ba192c76540ff81ba090c76540dd81ba))) (q (q (ReplayFast.packedGroup 6 0x1c96883ef0445003605c827a800f0054016800701ca0aa4070803907d600347a58055211d00360168241071a00bc00685ee8073001c00a8f5d00e500be19c8ee2802b00bc00a83351e9500be802802f002a3d2c00e804b21aa001c0d98e0900521d7c3c683bb08f63e3c007802d0072278458b80ef05ce39f416a8fb6807301c408b402f802a3d2c00e804b00e6435400381b31c120eec7c7847b0c060f5402681e708161f043e8807720e600ba00ac073000e005412b9004802b02bc039401186360b5461b4007805a001400386c3057e405c00383ef1c1201440489029007600b400e833d00220ac402282cf1f1e39f47db827705ce0792008c02d000e1b0c1cc833d01220fbc70490d5003a3d2c14180290eb6416417a8039265a0e32003d005000e074404d400780b200ec8e08011000e02442ce80f5200a003c01680150b46176c04c82ac802b024402c803b2382017c00880070b3a03d488583510bea40140078015005a02542d3807d013305ec061407d856201f204ac0910076003c07b916d016607340614091807600b402580730bae18fc054803d84a6016201dc03b007a0fbc704403d805a0014048803b005a45bc771833f1cfa012c81483311fee033c167803d1f6d00ee048800f003a401404a8e7d0076382414680ef01324014057d16f01370cdc77140998106278201dc091005a00ec8b68004812b0b6c01640919e96023c19a9004811f012c8474073800a00b202ac2dd005900f67c7861b01220a5c00e800f01de09dc02a82e7202e03944ed400380e600f461280970bba46fc82b84bf000500f687a91bf007a023c1e9804b098e02547a18495008d025619b8eb31d620a4c023403d87a6012c8c090f5017600f2047cc25009609040478095230202ec13d40958096023c1208494811f46fc02384c70176012c19a9010811b00343104087a086387203ec0bf05c5019685b83bf0b79012e032804b0732191403b8005254e0adc3618087057d0196025800f0002023403292a7264e42a400e805708b60a22032c04b045a3cf4057808d0002003c9539327011e0e9c9bb807d03ea08bc032408f80964a9c379800f018e012c79e92a7264e099430c8001045a4bac0c1935b00c9021e2eb87210c2a034c23e928b0825012e043804b0059018e03182be810f012c04680dc80e7177405d83ca8097001403b806c8087003c0434037806e01d403989c8806f27940388a4e800b01dc00286690c86199c32a803700960e8c02140058cd2190c0029057000e02643334005800a17e4333400580ae073c02c86690c8a158c04790a90b0a202c27592e70009023e33481cf0c86199c1d1865326d2001c1bc824d011e01ae13583390f05012e591804b22ba0252025c1cf0cd2190c31f86450ac6003c82b800900d627ac3438067215220f498d804a80d7011c0354095839e19a402c80830096023c334809b02b1023e32287be80d31a1c033404b906a00dc0e786690c86003c034804b011e011c07f80c10129023e023800f13c201ae99383c080970034041804b05122c5c4f082d300ca01ac21c82e701de396a034d0570106093414489e100ca0424035811108720bdc2d440438ca6158c00783bb0206023c0038a7506f2415c0418289282e15d201bc1cf0cd2190c2b1800f00ae199c1d18103011e29d40039057049a0d9429784410852019408482911b1100860078037008500160348021000901a601980210d8601a41bb800f011604cc13580ff1dde3bd42048da880670084007808b0d8613d40028147006613641d282090cd246fc13540ffa64e19a2019c4f5028e0014007805d2152022c6bd8e2b1c5210241444021804200cc1d1911d0002003c0ac865f01fe0072019c19322390086953909d06ee13d41d1821f0ab60e6c9e281e10066003c0458001020215bc00d858b23720082080c0011b320cc46ef4033806618aa041ce0501064f9a06ec2510ccd020e1f78e0480db020c32a86c306063f4406e82271eba3e0400e8001244e0e8c1be849d27ea01b42179033204a10341d040dd8106491c233908e81071b0c0414033864200cc090408385ea003c1d880dd044e0074000808307320f448b3832681bb194c83987e101ba0e7c34088350a0a14840b04083801e00543618fd107460df41d283b10732020c32980fb0fc2412c781882881070bd47e8812927ea141437280830ac103ee1dd80e281ef16cc18e82b281d3003c00a86bf0e3903762f89134819f053c00385b48043000432a86531882151401090f518a102ce00e82e30001022657881b4810706ec081407d84ce2f54165404780fa0e9c2988047254e020a023c07d0a6248c403e80dd0a8e003c298808903620d9c10f80b30736078c1d191830002011c00d40b393ce033c0a0813b0bee06c41cd925907460004586881f016604da06ec07d0a6248c400789eb00fa0e8c0008b730902007206dc3a3000101f603e80db020d01f6298807d01ba036c291854f16ba003c4f380b101d201dc52a40e98dae03a429580f700ce0dc40cd812f1066279c0df874b0e821e545a540f783f214fc1d282a7000246e409b90b111c103a624b84990a7e0e9415393bb000246e409b40dd80fa2ad406dc531254d01f6298854905721b5c03e86f51472003c32289cd000213640638aab001e01c40458d8280fb) (ReplayFast.packedGroup 6 0x4c5d28023091a0ad40138041002e0ce401d401380461234013804105b602d400e82b50ba600c412287630f66004c06b8048802712a40098b8e8077012c7688ec508661bac7648b8f013a013200ec3391b323b14202801c804f008c05a8041091a0b6c01e8ea10076457c01380431df5009e7938db3009e059c01383010f6a1cb4a0a807a8077123416d80b500823a84011803b007a025c6d98f27021e12ec793804b1e623cbc2e1882f0f5e1c6c1988f2309be01e477d40238082123416d80231d4200ec01e804700ae0cc426f8f22808f123416d802322be011a026d2d90a5218a40a540479e4e012c798843f0039008e24682db008200f405a85710516008c13e8043822a006a01ac47108fe41cc01a4017802e1b0c02e4017802a005c0208097016a123416d803d00960e9484791c100ee0afc02184cf109615841fe40438ff212949538088802f0e64246400f801e005a008c00f002101060078040807f003c26c403d801e29d201dc00f25f500de00789cc806b003c4f1402f801e272a016c00f13d500ae0078a368053003c4ea4025801e275a010c0150006008471e86f480430e9400080210006138c1d640238ae20ce40494021801e061200bc553002e1a1c507401792fa1d2c3a0817c80230e943438a1e801b000c331400b844e001e0018025000e002c028800b00560034023800b005600bc003802526bd002e0038025000600b416a801d009a002c2ea801108923ef40108087045200a43af878d000a0fec81780e5077607047ce4011803a000c81e8047050609b470e805b1f41002e0268007004a000c0c78f68800f0054011800b22be001a005c003005a008c00e81e10022005c0058015056a003c1e285d5006a0a0c014875b0fce00dc77984331dd600ec53a85090a2e3bb40bb866d0dd6122c0c48084806f003c1c440358046078400b800b004a369401f84c92682187a011c011006a0052008c00b004a000c0168ead005e0f14011801f0022000c059402380160094756802f001e0ca41e28003005a30dc16d85588017002c00bc01703c2008a005c0150006002c01b80251ed200d60158034806f000c005802d05b60ce47b4400b805a002c16d82d503c20ce40078a75000604ac0648f19046a186c04b80070ab200ec28b80371ec500ee0019073219900de33684bb076a000c31a850904ba1c7c3d8859f079217940e1907307e1002e00a800b089a00d62718006805700ac001800b089a0182015c015078a005c001800f006a00ac85583c706d213240c88036805700ac2ea83c5002e000c00590ab089a00ec12480f1108100ee0018025003e03ec3dd80b2806b0f1400183351b89005e0e8802500063ce40598015006a3f440078673002e009400f800301da0aba015c02500060b22012c015232a007c0ea80030359007e001908e8017002c71f8335005639da005c01d001e0014005803b078a51ac07e80828017007c8b78e2922da002c0a68331037239c200fc5db007a46ac6c580431c96013c8b68025003e00ec19e8f61003a396c13b82e704b61dac395807b07f6095c7424043807a45bc71480cf066239c201ece7722de0cdc714401f80760f1402c801f009600f42648368807b010c0b7805906ba450200fc03d003d01667148043003e1ad40b7803b0a82362c0b88e7706fa0cf425d83311ce2033c72580d91d2a095c74283fb06021eb482c825f04ee0072021c01f005600f61b88e76803f15040b78d8b003e39dc0b88e29288600ec1e2800306d1007e00f802b8a7a012c01d83c50209007e01d8d8b00560f1401e804b1d2e010c74a946b00b238a400f8e91028a19b425386e9068a3a4a02cc03b06020cc43d78e710e360bac0678e4a808700f46c5916f0d8605347148067021a04bc03783a313a900f66c58e7702e238a4021816f1b1639dc0b88e29278a05c4714803b078a00f2021c03b078a132401ec64b06d100ee73e803b21ea38fa01dc02f072d00ce0018664802b19a4001c03b0066012c001801504a60164071909d044d005601d801501b900ee016803b000a007201dc00305ba094c025803315c6402a019c04b0066400c03f803c8067094c32990a90096175c06287df0c46087405690490006016200ac04b21390016007800100ee0e8c002801507320e94021803300f9005601d8001074a1a1c00a403b80a601c450b830917f1005603880b6800b0014038800100ee022c1d1909d074a0e6487a805900860eec8a4805300750016038800100ee022c1d18015213a0e941cc80050086014c0668505046e442a021c0430b0500560008005002a012c038800107320ec416a8073040e027c0cc80a32412052a039c01500020b541d883a5073201c41af807701160e8c046808f00a60df417a8fd1014a0664985906904de0a0c09a812f1c6a03bc4e3401580960d7c000807707460e641d283b100e6023433486650ca2023c029837d05ea00540528172811f00041d1807713c22d3c59994171556292c07581530d0e08245a384eb00cd01f600083a50f7d01ce000804b05c601c41d1907314ea039a038c08f00020ecc0fe915305ae423a02fc0b1037d015609780ea80a338fc7b4844f1ec9013604b8006808b107c21085a30ad900ee1c285048073025c5dc402fa0c2001a00ac5d90c29003600390f5000e0054006852e802b)) (q (ReplayFast.packedGroup 4 0x2e84e800a8023000c2ce400f800638f2002c0010746008401180050612003c0019073004e2b5a007c023000a0c2400e8001001e307403b839914fe2fac1b68055033e054c60780bd01e61cfc60c90c509d20ef407c400f800a08440118309000201dc1cc868715022fb4097819f017a1cfc862805e800b00740078025000641cc0008005000e11c40084025804200aa007c023004a0074000868700ee0e64017836d000a01d400740258042009400e86870051008e01180010746000c8398aad006e009e0028479000d008e00e80670002008c03b802107321a1c00e806714b200b41c88b410dfe01545988153046e2da2011c01d06be019c000807700420e640118a59005a2d0409780eb0ff2054c5b484e916e64ab4002402380d200760298007000600d40024017800641ca009c01701b6004a00bc013012e078402580de8027025c00e80170026123416d80b500961b0c00380051fa2070c01a82830196019407190bc803b005c01e804b20e6443200bc0b50082123416d8017012e01aa00bc005002702d4020848d05b60ad40258023004e004c18380970062091400b8039009215c413e81250dd61734326401780461234013801300820b6c04b8017003a02d45de401d856a012c02486eb0c9a2e3c21981a506723b22009c097016a) (ReplayFast.packedGroup 3 0x1500ee0074000801300060044007806d045610740024001802e002c000800320ca002400982e3003e00cc620800726ee504a000c01900ee000c832800900260b8c00f800d0fde02841f180010036018a000c0810002004c01f80ab1485006e010800100360ea41d881d6801b0084001801305c600341d480e9040a0afa00cc07700064194004801305c60004210801907c603541664009808a092c0118009048e1fbc21185ab0dbe03440064023a2da005200fc2b5003e053400a401f8026000c62882b5003e029a009c013003b42740038017044d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29617 : (runProg 6 (evenMask 217) (s29617,get4 s29617 0) p29617).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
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
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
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
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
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
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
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
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  intro h26 h38 h58 h84 h88 h90 h94 h96 h100 h102 h104 h108 h120
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u56 := (R u120 Z2859 120)
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u120 (R u96 Z3299 96) 120) 127)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s29617 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,Z7627,(R u1 Z9 1)⟩,⟨(R u79 Z747 79),Z4798,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1828,Z5486,Z1828,Z1828⟩,⟨Z2645,(R Z6822 u104 104),Z2645,Z2645⟩⟩,⟨⟨Z178,Z4034,Z178,Z178⟩,⟨Z981,Z4965,Z981,Z981⟩,⟨(R u38 Z2045 38),Z5955,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u58 (R u26 Z2969 26) 58),Z6998,(R u58 (R u26 Z2969 26) 58),(R u58 (R u26 Z2969 26) 58)⟩⟩,⟨⟨Z380,Z4254,Z380,Z380⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5196 u84 84),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u108 Z2291 108),Z6224,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u63 Z3241 63),Z7178,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4572 u100 100),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R Z1468 u30 30),Z5321,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6716,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3538,Z7324,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3799,Z7746,(R u65 Z32 65)⟩,⟨(R u79 Z788 79),Z4883,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1919 u102 102),(R Z5613 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2727 113),Z6881,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4092,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1038,Z5047,Z1038,Z1038⟩,⟨Z2131,Z6035,Z2131,Z2131⟩,⟨(R u63 Z3037 63),(R Z7039 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4300,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1282 u90 90),(R Z5220 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2338,Z6483,Z2338,Z2338⟩,⟨Z3325,Z7200,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z622 15),Z4678,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u94 Z1536 94),Z5359,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u113 Z2525 113),Z6739,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3593,(R Z7381 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,Z4914,Z864,Z864⟩,⟨(R u38 Z1937 38),(R Z5773 u100 100),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u120 Z2790 120),Z6914,(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z294,Z4144,Z294,Z294⟩,⟨Z1086,(R Z5078 u100 100),Z1086,Z1086⟩,⟨(R u108 Z2166 108),Z6104,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3107 108),(R Z7082 u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z503,Z4356,Z503,Z503⟩,⟨Z1363,(R Z5257 u84 84),Z1363,Z1363⟩,⟨(R u38 Z2359 38),Z6587,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3434,(R Z7231 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z693,Z4736,Z693,Z693⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5399,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2541,Z6760,Z2541,Z2541⟩,⟨Z3652,(R Z7472 u104 104),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3984 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z960,(R Z4942 u100 100),Z960,Z960⟩,⟨Z2015,Z5826,Z2015,Z2015⟩,⟨(R (R u120 (R Z2906 u104 104) 120) u128 128),(R Z6946 u88 88),(R (R u120 (R Z2906 u104 104) 120) u128 128),(R (R u120 (R Z2906 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4201 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u94 Z1122 94),Z5101,(R u94 Z1122 94),(R u94 Z1122 94)⟩,⟨(R u108 Z2223 108),Z6163,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3165 127),Z7115,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z545 79),Z4486,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u26 Z1396 26),(R Z5297 u84 84),(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2384,(R Z6643 u104 104),Z2384,Z2384⟩,⟨Z3493,Z7270,Z3493,Z3493⟩⟩,⟨⟨(R u94 Z717 94),(R (R Z4774 u84 84) u100 100),(R u94 Z717 94),(R u94 Z717 94)⟩,⟨Z1786,Z5441,Z1786,Z1786⟩,⟨(R u113 Z2577 113),(R Z6794 u88 88),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3692,(R Z7536 u88 88),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3761,Z7650,(R u65 Z20 65)⟩,⟨(R u79 Z755 79),Z4809,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1837,Z5490,Z1837,Z1837⟩,⟨(R Z2669 u56 56),(R Z6841 u104 104),(R Z2669 u56 56),(R Z2669 u56 56)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z4048,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z985,Z4995,Z985,Z985⟩,⟨Z2096,Z5963,Z2096,Z2096⟩,⟨(R u58 (R u26 Z2980 26) 58),(R Z7009 u104 104),(R u58 (R u26 Z2980 26) 58),(R u58 (R u26 Z2980 26) 58)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4266,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1188,(R Z5202 u84 84),Z1188,Z1188⟩,⟨Z2295,Z6280,Z2295,Z2295⟩,⟨(R u127 Z3254 127),Z7184,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z603,(R Z4588 u100 100),Z603,Z603⟩,⟨Z1473,Z5326,Z1473,Z1473⟩,⟨Z2454,Z6723,Z2454,Z2454⟩,⟨Z3545,Z7340,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3842,(R Z7752 u104 104),(R u1 Z38 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4888,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u38 Z1925 38),Z5646,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2738 113),(R Z6894 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z247,Z4100,Z247,Z247⟩,⟨Z1052,(R Z5061 u84 84),Z1052,Z1052⟩,⟨Z2136,Z6071,Z2136,Z2136⟩,⟨(R u127 Z3051 127),Z7044,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4308,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1287,(R Z5239 u84 84),Z1287,Z1287⟩,⟨Z2343,(R Z6543 u104 104),Z2343,Z2343⟩,⟨Z3352,(R Z7206 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z634 15),Z4694,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u94 (R Z1551 u90 90) 94),(R Z5375 u100 100),(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u113 Z2529 113),Z6744,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3613,(R Z7408 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3885,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4925 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1941 38),(R Z5778 u100 100),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2806,Z6922,Z2806,Z2806⟩⟩,⟨⟨(R Z298 u102 102),Z4168,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1095,Z5083,Z1095,Z1095⟩,⟨(R u108 Z2175 108),Z6131,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3127 63),(R Z7087 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z509 u90 90),Z4368,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1370,(R (R Z5272 u84 84) u100 100),Z1370,Z1370⟩,⟨(R u38 Z2363 38),(R Z6603 u104 104),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3452,Z7249,Z3452,Z3452⟩⟩,⟨⟨(R Z697 u30 30),Z4744,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1736,Z5406,Z1736,Z1736⟩,⟨(R u49 Z2545 49),Z6766,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3670,(R Z7502 u88 88),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z139,Z4000,Z139,Z139⟩,⟨(R Z967 u84 84),Z4947,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2025 u104 104),Z5831,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R u120 (R (R Z2911 u88 88) u104 104) 120) u128 128),(R (R Z6952 u88 88) u104 104),(R (R u120 (R (R Z2911 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2911 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z353,(R Z4208 u84 84),Z353,Z353⟩,⟨Z1133,(R Z5153 u100 100),Z1133,Z1133⟩,⟨(R u108 Z2269 108),Z6195,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u58 Z3194 58),(R Z7138 u104 104),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u79 Z556 79),Z4496,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1403,(R Z5302 u84 84),Z1403,Z1403⟩,⟨Z2393,Z6660,Z2393,Z2393⟩,⟨Z3500,(R Z7276 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z728 15),(R Z4782 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1808,Z5450,Z1808,Z1808⟩,⟨(R u49 Z2598 49),(R (R Z6799 u88 88) u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3699,(R (R Z7546 u88 88) u104 104),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R Z7669 u104 104),(R u65 Z24 65)⟩,⟨(R u15 Z760 15),(R Z4860 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1844 u44 44),Z5498,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u120 Z2678 120),Z6853,(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4058,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z989,(R Z5017 u100 100),Z989,Z989⟩,⟨Z2109,Z5995,Z2109,Z2109⟩,⟨(R u58 Z2986 58),(R Z7016 u104 104),(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R u1 Z414 1),Z4282,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5207 u84 84),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2318,(R Z6363 u88 88),Z2318,Z2318⟩,⟨(R (R u127 (R Z3263 u95 95) 127) u128 128),Z7190,(R (R u127 (R Z3263 u95 95) 127) u128 128),(R (R u127 (R Z3263 u95 95) 127) u128 128)⟩⟩,⟨⟨(R u108 Z607 108),Z4644,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 Z1481 94),Z5345,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2478,Z6729,Z2478,Z2478⟩,⟨Z3566,Z7359,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R Z7779 u104 104),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4893,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1929 38),(R Z5761 u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2745 113),Z6902,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4122 u84 84),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1074,(R Z5067 u84 84),Z1074,Z1074⟩,⟨(R u58 Z2144 58),Z6079,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u127 Z3062 127),Z7049,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z472,Z4320,Z472,Z472⟩,⟨(R u58 (R u26 Z1298 26) 58),(R Z5246 u84 84),(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨Z2348,Z6556,Z2348,Z2348⟩,⟨Z3393,(R Z7213 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z648 79),Z4708,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5380 u100 100),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u113 Z2533 113),Z6749,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3637,Z7417,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3915,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z917,(R Z4931 u84 84),Z917,Z917⟩,⟨(R u38 Z1945 38),(R Z5788 u100 100),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u127 (R u120 Z2837 120) 127),(R Z6932 u88 88),(R u127 (R u120 Z2837 120) 127),(R u127 (R u120 Z2837 120) 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4176,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1108,Z5089,Z1108,Z1108⟩,⟨Z2189,Z6140,Z2189,Z2189⟩,⟨(R u63 Z3140 63),(R Z7093 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4440,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1381,(R Z5285 u84 84),Z1381,Z1381⟩,⟨Z2367,Z6616,Z2367,Z2367⟩,⟨Z3458,Z7254,Z3458,Z3458⟩⟩,⟨⟨(R u94 Z707 94),Z4753,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R Z1762 u100 100),Z5411,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6771,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3680,(R Z7522 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z159,(R Z4012 u100 100),Z159,Z159⟩,⟨Z973,Z4954,Z973,Z973⟩,⟨(R u38 Z2031 38),Z5839,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u49 Z2932 49),(R Z6964 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z366,(R Z4228 u84 84),Z366,Z366⟩,⟨Z1153,Z5177,Z1153,Z1153⟩,⟨(R u108 Z2275 108),Z6203,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u94 Z3213 94),(R Z7155 u104 104),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z579,Z4508,Z579,Z579⟩,⟨(R u26 Z1410 26),(R Z5308 u84 84),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R Z2398 u102 102),Z6692,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3517,(R Z7293 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u15 Z734 15),Z4787,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1814 u100 100),(R Z5466 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2622 113),Z6806,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3706,(R Z7562 u88 88),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,Z7738,(R u65 Z28 65)⟩,⟨(R u15 Z767 15),(R Z4867 u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1897,Z5504,Z1897,Z1897⟩,⟨(R u49 Z2706 49),(R Z6865 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4072,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1025,Z5037,Z1025,Z1025⟩,⟨Z2116,Z6016,Z2116,Z2116⟩,⟨(R u63 Z3024 63),Z7023,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4290,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1242 26),(R Z5214 u84 84),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2327,Z6411,Z2327,Z2327⟩,⟨Z3318,(R Z7195 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u108 Z611 108),Z4660,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u96 (R u94 Z1528 94) 96),Z5350,(R u96 (R u94 Z1528 94) 96),(R u96 (R u94 Z1528 94) 96)⟩,⟨(R u49 Z2514 49),(R Z6734 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3578,Z7374,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3866,Z7813,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4904 u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u38 Z1933 38),(R Z5768 u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z2771,Z6907,Z2771,Z2771⟩⟩,⟨⟨Z276,Z4130,Z276,Z276⟩,⟨Z1079,(R Z5072 u84 84),Z1079,Z1079⟩,⟨(R u58 Z2155 58),Z6092,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u58 Z3086 58),Z7055,(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨(R u26 Z478 26),Z4342,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u58 (R u26 Z1308 26) 58),(R Z5252 u84 84),(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨(R u38 Z2353 38),Z6564,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3399,(R Z7220 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z660 79),Z4720,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5395,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2537 113),Z6754,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3644,(R Z7454 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3976,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z927,(R Z4936 u84 84),Z927,Z927⟩,⟨Z1989,Z5821,Z1989,Z1989⟩,⟨(R u127 Z2847 127),Z6937,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4190 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1112,Z5095,Z1112,Z1112⟩,⟨(R Z2214 u44 44),Z6155,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3154 127),(R Z7100 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4464,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1390 u95 95),(R Z5291 u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2377,Z6624,Z2377,Z2377⟩,⟨Z3467,Z7263,Z3467,Z3467⟩⟩,⟨⟨(R u94 Z713 94),(R Z4768 u84 84),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨Z1771,Z5431,Z1771,Z1771⟩,⟨(R u113 Z2570 113),Z6777,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3688,(R Z7527 u88 88),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z164,Z4024,Z164,Z164⟩,⟨Z977,Z4960,Z977,Z977⟩,⟨Z2037,Z5853,Z2037,Z2037⟩,⟨(R u113 Z2956 113),Z6980,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z376,(R Z4240 u84 84),Z376,Z376⟩,⟨Z1168,Z5188,Z1168,Z1168⟩,⟨(R u108 Z2284 108),Z6212,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u63 Z3233 63),Z7173,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4560 u100 100),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1430,Z5315,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6704,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3525,(R (R Z7313 u88 88) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z742 79),Z4793,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1821,(R Z5471 u100 100),Z1821,Z1821⟩,⟨(R u113 Z2633 113),Z6815,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3722,Z7593,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3758,Z7644,(R u1 Z12 1)⟩,⟨(R u79 Z748 79),(R Z4803 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1830,Z5487,Z1830,Z1830⟩,⟨Z2647,Z6826,Z2647,Z2647⟩⟩,⟨⟨(R Z188 u84 84),Z4036,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z982,(R Z4981 u100 100),Z982,Z982⟩,⟨Z2048,Z5957,Z2048,Z2048⟩,⟨(R u58 (R u26 Z2972 26) 58),Z6999,(R u58 (R u26 Z2972 26) 58),(R u58 (R u26 Z2972 26) 58)⟩⟩,⟨⟨Z390,Z4256,Z390,Z390⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R Z5198 u84 84) u100 100),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨(R u108 (R Z2292 u100 100) 108),Z6227,(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨(R u63 Z3242 63),Z7179,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z599,(R Z4574 u100 100),Z599,Z599⟩,⟨(R Z1469 u30 30),Z5322,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6717 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3539,(R Z7325 u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3800,(R Z7748 u104 104),(R u65 Z34 65)⟩,⟨(R u79 Z789 79),Z4884,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1920 u102 102),Z5628,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2731 113),Z6884,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4093,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1044,(R Z5057 u84 84),Z1044,Z1044⟩,⟨Z2133,Z6063,Z2133,Z2133⟩,⟨(R u127 Z3045 127),Z7040,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4305,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1283 u90 90),(R Z5221 u84 84),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2340,Z6535,Z2340,Z2340⟩,⟨Z3327,(R Z7202 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z630 15),Z4680,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u96 (R u94 Z1540 94) 96),Z5361,(R u96 (R u94 Z1540 94) 96),(R u96 (R u94 Z1540 94) 96)⟩,⟨(R u113 Z2526 113),Z6740,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3594,Z7395,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u26 Z875 26),(R Z4921 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u38 Z1938 38),(R Z5774 u100 100),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u120 Z2792 120),Z6915,(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R Z295 u102 102),Z4158,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1088,Z5080,Z1088,Z1088⟩,⟨Z2167,(R Z6115 u88 88),Z2167,Z2167⟩,⟨(R u108 Z3117 108),(R Z7083 u88 88),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z506 u90 90),Z4362,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1364,(R (R Z5269 u84 84) u100 100),Z1364,Z1364⟩,⟨Z2360,Z6588,Z2360,Z2360⟩,⟨Z3436,Z7234,Z3436,Z3436⟩⟩,⟨⟨(R Z694 u30 30),Z4738,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5401,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2542 49),Z6761,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3654,(R Z7489 u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3986,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z964 u84 84),Z4944,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2016,Z5827,Z2016,Z2016⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),(R Z6947 u88 88),(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4203 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1125 u88 88),Z5123,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u108 Z2224 108),Z6164,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3166 127),(R Z7130 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4488,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u26 Z1397 26),(R Z5298 u84 84),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2386,(R Z6644 u104 104),Z2386,Z2386⟩,⟨Z3495,(R Z7272 u104 104),Z3495,Z3495⟩⟩,⟨⟨Z719,(R Z4776 u84 84),Z719,Z719⟩,⟨Z1787,Z5442,Z1787,Z1787⟩,⟨(R Z2593 u122 122),(R Z6796 u88 88),(R Z2593 u122 122),(R Z2593 u122 122)⟩,⟨Z3694,(R (R Z7539 u88 88) u104 104),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7653 u104 104),(R u65 Z21 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4811,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R Z1839 u44 44),Z5492,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R Z2670 u56 56),Z6845,(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z4052,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z986,Z4998,Z986,Z986⟩,⟨Z2104,Z5964,Z2104,Z2104⟩,⟨(R u58 (R u26 Z2981 26) 58),Z7012,(R u58 (R u26 Z2981 26) 58),(R u58 (R u26 Z2981 26) 58)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4268,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1194,(R Z5203 u84 84),Z1194,Z1194⟩,⟨Z2300,(R Z6323 u104 104),Z2300,Z2300⟩,⟨(R u127 Z3257 127),Z7185,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4628,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u94 Z1478 94),Z5340,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2475 u44 44),(R Z6724 u104 104),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3546,Z7341,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3847,Z7764,(R u1 Z39 1)⟩,⟨(R u79 Z793 79),Z4889,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1926 38),(R Z5668 u100 100),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2739 113),Z6898,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z249,Z4108,Z249,Z249⟩,⟨Z1070,(R (R Z5063 u84 84) u100 100),Z1070,Z1070⟩,⟨Z2141,Z6072,Z2141,Z2141⟩,⟨(R u127 Z3056 127),Z7045,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,Z4310,Z459,Z459⟩,⟨(R u58 (R u26 Z1292 26) 58),(R Z5240 u84 84),(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨Z2344,(R Z6544 u104 104),Z2344,Z2344⟩,⟨Z3357,(R (R Z7208 u88 88) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z645 79),Z4696,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5376 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z6745,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3620,(R Z7409 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z87,Z3886,Z87,Z87⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4927 u84 84) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1942 38),(R Z5779 u100 100),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2821 63),(R Z6925 u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z299 u102 102),Z4170,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1098 u30 30),Z5084,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u108 Z2177 108),Z6132,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u63 Z3128 63),(R (R Z7088 u88 88) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4422,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1371,(R (R Z5273 u84 84) u100 100),Z1371,Z1371⟩,⟨Z2364,(R Z6604 u104 104),Z2364,Z2364⟩,⟨Z3454,(R Z7250 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u94 Z703 94),Z4749,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5407,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6767,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3672,(R (R Z7505 u88 88) u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z141,Z4002,Z141,Z141⟩,⟨Z969,Z4948,Z969,Z969⟩,⟨(R Z2027 u104 104),Z5833,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2912,(R Z6955 u88 88),Z2912,Z2912⟩⟩,⟨⟨Z356,(R (R Z4214 u84 84) u100 100),Z356,Z356⟩,⟨Z1141,Z5168,Z1141,Z1141⟩,⟨(R u108 Z2271 108),Z6196,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3201 u30 30),(R Z7145 u104 104),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z557 79),Z4498,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1404,(R Z5303 u84 84),Z1404,Z1404⟩,⟨(R Z2395 u102 102),Z6663,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3505,Z7279,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z730 15),(R Z4783 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1809,Z5452,Z1809,Z1809⟩,⟨(R u49 Z2608 49),(R Z6802 u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3701,(R (R Z7548 u88 88) u104 104),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3767,(R Z7670 u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z762 15),(R Z4861 u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1871,Z5499,Z1871,Z1871⟩,⟨(R u120 Z2684 120),(R Z6856 u104 104),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u1 Z201 1),Z4060,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z990,(R Z5019 u100 100),Z990,Z990⟩,⟨Z2110,(R Z6003 u104 104),Z2110,Z2110⟩,⟨Z3018,(R Z7018 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),Z4284,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1235,(R Z5209 u84 84),Z1235,Z1235⟩,⟨Z2319,(R (R Z6375 u88 88) u104 104),Z2319,Z2319⟩,⟨(R u63 Z3267 63),Z7192,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z608,Z4646,Z608,Z608⟩,⟨(R u94 Z1482 94),Z5346,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2479 u44 44),Z6731,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3572,Z7360,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R Z7799 u104 104),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4894,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1930 38),(R Z5762 u100 100),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2753,(R Z6903 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u38 Z263 38),(R Z4124 u84 84),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1075,(R Z5068 u84 84),Z1075,Z1075⟩,⟨Z2145,Z6087,Z2145,Z2145⟩,⟨(R u127 Z3063 127),Z7050,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u26 Z473 26),Z4322,(R u26 Z473 26),(R u26 Z473 26)⟩,⟨(R u26 Z1302 26),(R (R Z5248 u84 84) u100 100),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u38 Z2350 38),Z6559,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3394,Z7215,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z657 79),Z4714,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R Z5381 u100 100),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u88 88) u95 95) 96) u128 128)⟩,⟨(R u113 Z2534 113),(R Z6750 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3639,Z7419,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3922,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z922,(R Z4932 u84 84),Z922,Z922⟩,⟨(R u38 Z1950 38),Z5817,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u127 (R u120 Z2840 120) 127),Z6933,(R u127 (R u120 Z2840 120) 127),(R u127 (R u120 Z2840 120) 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4184,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1109,Z5090,Z1109,Z1109⟩,⟨Z2204,(R Z6143 u104 104),Z2204,Z2204⟩,⟨(R u127 Z3151 127),Z7095,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4448,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1382,(R Z5286 u84 84),Z1382,Z1382⟩,⟨(R u38 Z2368 38),Z6619,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3460,Z7255,Z3460,Z3460⟩⟩,⟨⟨(R u94 Z709 94),(R Z4758 u100 100),(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1763 u102 102),Z5413,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u58 (R u49 Z2550 49) 58),(R Z6772 u104 104),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3682,(R Z7523 u88 88),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z160,Z4018,Z160,Z160⟩,⟨Z974,(R Z4956 u100 100),Z974,Z974⟩,⟨(R u38 Z2032 38),Z5843,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u113 Z2952 113),Z6968,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z369,(R Z4232 u84 84),Z369,Z369⟩,⟨Z1154,Z5179,Z1154,Z1154⟩,⟨(R u108 Z2278 108),(R Z6207 u104 104),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u94 Z3223 94),(R Z7156 u104 104),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z586,Z4510,Z586,Z586⟩,⟨Z1414,(R Z5309 u84 84),Z1414,Z1414⟩,⟨(R Z2399 u102 102),Z6695,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3519,(R Z7308 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u15 Z735 15),(R Z4789 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1815 u100 100),(R Z5467 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2623 113),Z6809,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3716,(R Z7564 u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3774,(R Z7741 u104 104),(R u65 Z29 65)⟩,⟨(R u79 Z785 79),Z4877,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1911,Z5505,Z1911,Z1911⟩,⟨(R u49 Z2707 49),(R Z6866 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4076,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1031,Z5038,Z1031,Z1031⟩,⟨Z2121,Z6019,Z2121,Z2121⟩,⟨(R u63 Z3025 63),Z7032,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),Z4294,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1273,(R Z5215 u84 84),Z1273,Z1273⟩,⟨Z2329,Z6436,Z2329,Z2329⟩,⟨Z3320,Z7196,Z3320,Z3320⟩⟩,⟨⟨Z618,Z4668,Z618,Z618⟩,⟨(R u96 (R u94 Z1529 94) 96),Z5351,(R u96 (R u94 Z1529 94) 96),(R u96 (R u94 Z1529 94) 96)⟩,⟨(R u49 Z2515 49),Z6735,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3579,Z7375,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3868,(R Z7827 u104 104),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4905,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1934 38),(R Z5769 u100 100),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u38 Z2773 38),Z6908,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨Z284,Z4132,Z284,Z284⟩,⟨Z1080,Z5073,Z1080,Z1080⟩,⟨(R u58 Z2156 58),Z6095,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R Z3096 u44 44),Z7059,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z492,Z4348,Z492,Z492⟩,⟨(R (R u26 Z1309 26) u30 30),(R Z5253 u84 84),(R (R u26 Z1309 26) u30 30),(R (R u26 Z1309 26) u30 30)⟩,⟨(R u38 Z2356 38),Z6571,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3424,Z7224,Z3424,Z3424⟩⟩,⟨⟨Z669,Z4732,Z669,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5396,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2538 113),Z6755,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3645,Z7464,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3978,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z938,Z4937,Z938,Z938⟩,⟨Z2001,Z5822,Z2001,Z2001⟩,⟨(R u127 Z2850 127),(R Z6939 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4192 u84 84),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u94 Z1119 94),Z5096,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u108 Z2217 108),Z6156,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3162 127),Z7104,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z536,Z4468,Z536,Z536⟩,⟨(R Z1392 u95 95),(R Z5292 u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2378,(R Z6631 u104 104),Z2378,Z2378⟩,⟨Z3488,(R Z7265 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u94 Z714 94),(R Z4769 u84 84),(R u94 Z714 94),(R u94 Z714 94)⟩,⟨Z1782,(R Z5433 u100 100),Z1782,Z1782⟩,⟨(R u113 Z2571 113),(R Z6786 u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3689,(R Z7528 u88 88),Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z165,Z4028,Z165,Z165⟩,⟨Z978,Z4961,Z978,Z978⟩,⟨Z2039,Z5864,Z2039,Z2039⟩,⟨(R u113 Z2958 113),Z6993,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z377,(R Z4248 u84 84),Z377,Z377⟩,⟨Z1174,Z5189,Z1174,Z1174⟩,⟨(R u108 Z2287 108),Z6219,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3235 63),(R Z7174 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4562 u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u96 Z1439 96),(R Z5317 u100 100),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6713,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3528,(R Z7316 u88 88),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z743 79),Z4794,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1822,(R Z5472 u100 100),Z1822,Z1822⟩,⟨(R u113 Z2634 113),Z6819,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3733,Z7601,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R Z7645 u104 104),(R u1 Z18 1)⟩,⟨(R u79 Z750 79),Z4805,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1831,Z5488,Z1831,Z1831⟩,⟨Z2667,Z6839,Z2667,Z2667⟩⟩,⟨⟨(R Z189 u100 100),Z4044,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z983,Z4984,Z983,Z983⟩,⟨(R Z2055 u56 56),Z5959,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u58 Z2977 58),(R Z7002 u104 104),(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R Z400 u88 88),Z4262,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1183,(R Z5200 u84 84),Z1183,Z1183⟩,⟨(R u108 (R Z2293 u100 100) 108),Z6255,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3247 63),Z7180,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4576 u100 100),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1470 u30 30),Z5323,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6718,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3540,Z7329,Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R Z7750 u104 104),Z35⟩,⟨(R u96 (R u79 Z790 79) 96),Z4885,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z1922 u102 102),Z5631,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2732 113),Z6886,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4095,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1046,(R Z5058 u84 84),Z1046,Z1046⟩,⟨Z2134,Z6064,Z2134,Z2134⟩,⟨(R u127 Z3049 127),Z7041,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4306,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1285 u90 90),(R Z5235 u84 84),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2341,Z6539,Z2341,Z2341⟩,⟨Z3328,(R Z7203 u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z632 15),Z4688,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u96 (R u94 Z1541 94) 96),Z5362,(R u96 (R u94 Z1541 94) 96),(R u96 (R u94 Z1541 94) 96)⟩,⟨(R u113 Z2527 113),(R Z6741 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3595,(R Z7399 u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z887,(R Z4922 u84 84),Z887,Z887⟩,⟨(R u38 Z1939 38),(R Z5775 u100 100),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u120 Z2794 120),(R Z6918 u88 88),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R Z296 u102 102),Z4160,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1089,Z5081,Z1089,Z1089⟩,⟨Z2169,(R Z6116 u88 88),Z2169,Z2169⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7085 u88 88),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z507,Z4364,Z507,Z507⟩,⟨Z1366,(R (R Z5270 u84 84) u100 100),Z1366,Z1366⟩,⟨Z2361,Z6591,Z2361,Z2361⟩,⟨Z3437,Z7235,Z3437,Z3437⟩⟩,⟨⟨(R Z695 u30 30),Z4739,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1712,Z5402,Z1712,Z1712⟩,⟨(R u58 (R u49 Z2543 49) 58),Z6762,(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩,⟨Z3656,(R (R Z7494 u88 88) u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3988,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z965 u84 84),Z4945,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2019,Z5828,Z2019,Z2019⟩,⟨(R (R u120 (R (R Z2909 u88 88) u104 104) 120) u128 128),(R Z6949 u88 88),(R (R u120 (R (R Z2909 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2909 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4204 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1129,Z5134,Z1129,Z1129⟩,⟨(R u108 Z2225 108),(R Z6179 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3175,Z7133,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z551 79),Z4490,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u26 Z1398 26),(R Z5299 u84 84),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2387,(R Z6647 u104 104),Z2387,Z2387⟩,⟨Z3496,(R Z7274 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z726 15),(R Z4777 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1788,(R Z5444 u100 100),Z1788,Z1788⟩,⟨Z2594,(R Z6797 u88 88),Z2594,Z2594⟩,⟨Z3696,(R Z7542 u88 88),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,(R Z7660 u104 104),(R u65 Z22 65)⟩,⟨Z758,Z4812,Z758,Z758⟩,⟨(R Z1840 u44 44),Z5493,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2671,Z6846,Z2671,Z2671⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),(R Z4054 u84 84),(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z987,(R Z5013 u100 100),Z987,Z987⟩,⟨Z2107,Z5991,Z2107,Z2107⟩,⟨(R u58 (R u26 Z2983 26) 58),Z7013,(R u58 (R u26 Z2983 26) 58),(R u58 (R u26 Z2983 26) 58)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4274 u100 100),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R Z1204 u32 32) u56 56),(R Z5204 u84 84),(R (R Z1204 u32 32) u56 56),(R (R Z1204 u32 32) u56 56)⟩,⟨Z2304,Z6335,Z2304,Z2304⟩,⟨(R u127 Z3258 127),(R Z7188 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z605,Z4634,Z605,Z605⟩,⟨(R u94 Z1479 94),(R Z5342 u100 100),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2476 u44 44),Z6727,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3547,Z7354,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R Z7769 u104 104),(R u1 Z41 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4890,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u38 Z1927 38),Z5683,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2743 113),Z6899,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z258,Z4116,Z258,Z258⟩,⟨Z1071,(R Z5065 u84 84),Z1071,Z1071⟩,⟨(R u58 Z2142 58),(R Z6075 u104 104),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u127 Z3057 127),(R Z7046 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4312,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1296 26),(R Z5243 u84 84),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2345,Z6547,Z2345,Z2345⟩,⟨Z3359,(R Z7211 u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z646 79),Z4704,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5377 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z6746,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3632,Z7415,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z88,Z3895,Z88,Z88⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4929 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1943 38),(R Z5784 u100 100),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2826 63),Z6929,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z300,Z4172,Z300,Z300⟩,⟨(R Z1102 u30 30),Z5086,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2180,Z6136,Z2180,Z2180⟩,⟨(R u63 Z3137 63),(R Z7089 u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z511 u90 90),Z4424,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1375,(R (R Z5275 u84 84) u100 100),Z1375,Z1375⟩,⟨(R u38 Z2365 38),Z6607,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3455,Z7251,Z3455,Z3455⟩⟩,⟨⟨(R u94 Z705 94),(R Z4751 u84 84),(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5408,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u49 Z2547 49),Z6769,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3675,(R Z7509 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z149,Z4004,Z149,Z149⟩,⟨Z971,Z4950,Z971,Z971⟩,⟨(R Z2028 u104 104),Z5834,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z6956 u88 88),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨Z359,(R (R Z4216 u84 84) u100 100),Z359,Z359⟩,⟨Z1150,Z5173,Z1150,Z1150⟩,⟨(R u108 Z2272 108),Z6199,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3211,(R Z7152 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z562,Z4500,Z562,Z562⟩,⟨(R u26 Z1408 26),(R Z5305 u84 84),(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R Z2396 u102 102),Z6667,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3506,Z7287,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z731 15),Z4784,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1812 u100 100),Z5453,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2610 49),(R Z6803 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3703,(R (R Z7549 u88 88) u104 104),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3769,(R Z7671 u104 104),(R u65 Z26 65)⟩,⟨(R u15 Z763 15),(R Z4864 u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u38 Z1873 38),Z5501,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6861,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z213 1),Z4062,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z996,Z5029,Z996,Z996⟩,⟨Z2112,Z6007,Z2112,Z2112⟩,⟨(R u63 Z3019 63),(R Z7019 u104 104),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z421 1),Z4286,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1236 26),(R Z5210 u84 84),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2321,(R Z6387 u88 88),Z2321,Z2321⟩,⟨(R u63 Z3270 63),Z7193,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4648,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u94 Z1483 94),Z5347,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u108 Z2493 108),Z6732,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3574,Z7367,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R Z7800 u104 104),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4897,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1931 38),(R Z5764 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u38 Z2761 38),Z6904,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u38 Z267 38),Z4126,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1076,(R Z5069 u84 84),Z1076,Z1076⟩,⟨(R u58 Z2146 58),Z6088,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨Z3071,Z7051,Z3071,Z3071⟩⟩,⟨⟨(R u26 Z475 26),Z4324,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u58 (R u26 Z1303 26) 58),(R Z5250 u84 84),(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨Z2351,Z6560,Z2351,Z2351⟩,⟨Z3395,Z7217,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z658 79),Z4716,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5390,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2535 113),Z6751,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3641,Z7421,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3927,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z925,(R Z4933 u84 84),Z925,Z925⟩,⟨Z1977,Z5818,Z1977,Z1977⟩,⟨(R u127 (R u120 Z2841 120) 127),Z6934,(R u127 (R u120 Z2841 120) 127),(R u127 (R u120 Z2841 120) 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4186,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u94 Z1110 94),(R Z5092 u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2211 u44 44),Z6147,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3152 127),Z7097,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4454,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1388 u95 95),(R Z5288 u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2371,Z6620,Z2371,Z2371⟩,⟨Z3463,(R Z7258 u104 104),Z3463,Z3463⟩⟩,⟨⟨Z710,Z4766,Z710,Z710⟩,⟨Z1765,Z5414,Z1765,Z1765⟩,⟨(R u49 Z2551 49),Z6775,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3683,(R (R Z7524 u88 88) u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z161,Z4020,Z161,Z161⟩,⟨Z975,Z4958,Z975,Z975⟩,⟨(R u38 Z2034 38),Z5848,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u113 Z2953 113),Z6972,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z372,(R Z4236 u84 84),Z372,Z372⟩,⟨Z1155,Z5183,Z1155,Z1155⟩,⟨(R u108 Z2280 108),(R Z6208 u104 104),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R (R Z3224 u122 122) u128 128),Z7167,(R (R Z3224 u122 122) u128 128),(R (R Z3224 u122 122) u128 128)⟩⟩,⟨⟨(R Z587 u44 44),Z4512,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u96 Z1426 96),(R Z5312 u84 84),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2400 u102 102),Z6696,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3521,(R Z7310 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u15 Z737 15),Z4791,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1817,(R Z5468 u100 100),Z1817,Z1817⟩,⟨(R u113 Z2624 113),(R Z6811 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3719,Z7575,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3793,Z7744,(R u65 Z30 65)⟩,⟨(R u79 Z786 79),Z4879,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1912,Z5508,Z1912,Z1912⟩,⟨(R u49 Z2718 49),(R Z6867 u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4082 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1032,Z5040,Z1032,Z1032⟩,⟨Z2125,Z6023,Z2125,Z2125⟩,⟨(R u63 Z3031 63),Z7037,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4296,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1274,(R Z5217 u84 84),Z1274,Z1274⟩,⟨Z2330,Z6455,Z2330,Z2330⟩,⟨Z3323,Z7198,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z619 15),Z4672,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u96 (R u94 Z1530 94) 96),(R Z5353 u100 100),(R u96 (R u94 Z1530 94) 96),(R u96 (R u94 Z1530 94) 96)⟩,⟨(R u49 Z2518 49),Z6736,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3589,(R Z7379 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R Z7828 u104 104),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4906,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1935 38),(R Z5770 u100 100),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u120 Z2781 120),Z6909,(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨Z285,Z4140,Z285,Z285⟩,⟨Z1082,Z5075,Z1082,Z1082⟩,⟨(R u108 Z2163 108),Z6096,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3105 108),Z7065,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z498,Z4352,Z498,Z498⟩,⟨Z1341,(R Z5254 u84 84),Z1341,Z1341⟩,⟨(R u38 Z2357 38),(R Z6575 u104 104),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3432,Z7225,Z3432,Z3432⟩⟩,⟨⟨Z671,(R Z4734 u84 84),Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5397,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2539 113),Z6756,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3647,(R Z7470 u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3980,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z940,Z4939,Z940,Z940⟩,⟨Z2002,Z5823,Z2002,Z2002⟩,⟨(R u127 Z2852 127),Z6943,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4194 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u94 Z1120 94),Z5098,(R u94 Z1120 94),(R u94 Z1120 94)⟩,⟨(R u108 Z2218 108),Z6159,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u127 Z3163 127),Z7105,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z543 79),(R Z4476 u100 100),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1393 u95 95),(R Z5294 u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2380,(R Z6639 u104 104),Z2380,Z2380⟩,⟨Z3489,Z7268,Z3489,Z3489⟩⟩,⟨⟨Z715,(R Z4771 u84 84),Z715,Z715⟩,⟨Z1783,Z5435,Z1783,Z1783⟩,⟨(R u113 Z2573 113),Z6791,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3690,(R Z7529 u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z167,Z4030,Z167,Z167⟩,⟨Z979,Z4962,Z979,Z979⟩,⟨(R u38 Z2041 38),Z5865,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z2961 u122 122),(R Z6994 u104 104),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z378,(R Z4250 u84 84),Z378,Z378⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5193 u84 84),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6220,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3237 63),Z7175,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4564 u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5319,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6714,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3531,(R Z7317 u88 88),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z744 79),Z4795,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1824,Z5481,Z1824,Z1824⟩,⟨(R u113 Z2635 113),Z6820,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3735,Z7608,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3760,Z7649,(R u65 Z19 65)⟩,⟨(R u79 Z751 79),Z4806,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1834,Z5489,Z1834,Z1834⟩,⟨(R Z2668 u56 56),Z6840,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4046,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z984,Z4989,Z984,Z984⟩,⟨Z2083,Z5960,Z2083,Z2083⟩,⟨(R u58 (R u26 Z2978 26) 58),Z7005,(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩⟩,⟨⟨(R Z401 u104 104),Z4264,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1185,(R Z5201 u84 84),Z1185,Z1185⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z6267 u104 104),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨(R u127 Z3253 127),(R Z7181 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 Z601 108),(R Z4584 u100 100),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1471 u30 30),Z5325,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6719,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3542,Z7333,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R Z7751 u104 104),(R u1 Z37 1)⟩,⟨(R u79 Z791 79),Z4887,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1923,Z5639,Z1923,Z1923⟩,⟨(R u113 Z2733 113),(R Z6887 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4098,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1048,(R Z5060 u84 84),Z1048,Z1048⟩,⟨Z2135,Z6067,Z2135,Z2135⟩,⟨(R u127 Z3050 127),Z7043,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4307,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1286 u90 90),(R (R Z5237 u84 84) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2342,Z6540,Z2342,Z2342⟩,⟨Z3351,(R Z7205 u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z633 15),Z4692,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u96 (R u94 Z1542 94) 96),(R Z5374 u100 100),(R u96 (R u94 Z1542 94) 96),(R u96 (R u94 Z1542 94) 96)⟩,⟨(R u113 Z2528 113),Z6742,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3596,(R (R Z7404 u88 88) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z909,(R Z4924 u84 84),Z909,Z909⟩,⟨(R u38 Z1940 38),(R Z5777 u100 100),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2804 u102 102),Z6920,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z297 u102 102),Z4164,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1092,Z5082,Z1092,Z1092⟩,⟨(R u108 Z2173 108),Z6120,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3124,(R Z7086 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R Z508 u90 90),Z4366,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1369,(R (R Z5271 u84 84) u100 100),Z1369,Z1369⟩,⟨(R u38 Z2362 38),Z6595,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3451,Z7248,Z3451,Z3451⟩⟩,⟨⟨(R Z696 u30 30),(R Z4741 u100 100),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u38 Z1723 38),Z5404,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2544 49),(R Z6765 u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3665,(R Z7498 u88 88),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3992,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z966 u84 84),Z4946,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2024 u104 104),Z5830,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R u120 (R (R Z2910 u88 88) u104 104) 120) u128 128),(R Z6951 u88 88),(R (R u120 (R (R Z2910 u88 88) u104 104) 120) u128 128),(R (R u120 (R (R Z2910 u88 88) u104 104) 120) u128 128)⟩⟩,⟨⟨Z349,(R Z4206 u84 84),Z349,Z349⟩,⟨Z1130,(R Z5152 u100 100),Z1130,Z1130⟩,⟨Z2241,Z6184,Z2241,Z2241⟩,⟨Z3177,Z7134,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),Z4494,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1402,(R Z5301 u84 84),Z1402,Z1402⟩,⟨Z2390,Z6659,Z2390,Z2390⟩,⟨Z3498,(R Z7275 u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z727 15),(R Z4780 u84 84),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1789,Z5447,Z1789,Z1789⟩,⟨(R u49 Z2597 49),(R Z6798 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3697,(R Z7544 u88 88),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,Z7665,(R u65 Z23 65)⟩,⟨(R u15 Z759 15),Z4847,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1843 u44 44),Z5497,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R Z2673 u56 56),(R Z6849 u104 104),(R Z2673 u56 56),(R Z2673 u56 56)⟩⟩,⟨⟨Z194,(R Z4056 u84 84),Z194,Z194⟩,⟨Z988,(R Z5014 u100 100),Z988,Z988⟩,⟨Z2108,Z5992,Z2108,Z2108⟩,⟨(R u58 (R u26 Z2984 26) 58),Z7014,(R u58 (R u26 Z2984 26) 58),(R u58 (R u26 Z2984 26) 58)⟩⟩,⟨⟨Z406,(R Z4276 u100 100),Z406,Z406⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5206 u84 84),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2313,Z6336,Z2313,Z2313⟩,⟨(R u127 Z3260 127),Z7189,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4636,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u94 Z1480 94),Z5344,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R Z2477 u44 44),Z6728,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3564,(R Z7355 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R Z7778 u104 104),(R u1 Z42 1)⟩,⟨Z811,Z4892,Z811,Z811⟩,⟨(R u38 Z1928 38),Z5698,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2744 113),Z6901,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z261,Z4120,Z261,Z261⟩,⟨Z1072,(R Z5066 u84 84),Z1072,Z1072⟩,⟨Z2143,(R Z6076 u104 104),Z2143,Z2143⟩,⟨(R u127 Z3061 127),Z7047,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u26 Z471 26),Z4318,(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u58 (R u26 Z1297 26) 58),(R Z5245 u84 84),(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨Z2347,Z6555,Z2347,Z2347⟩,⟨Z3392,(R Z7212 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z647 79),Z4706,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5378 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z6748,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3633,(R Z7416 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3911,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z915 u90 90),(R Z4930 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1944 38),(R Z5785 u100 100),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 (R u120 Z2834 120) 127),Z6930,(R u127 (R u120 Z2834 120) 127),(R u127 (R u120 Z2834 120) 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4174,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u94 Z1107 94),Z5087,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R Z2187 u122 122),Z6139,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3139 63),(R Z7092 u88 88),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z512,(R Z4432 u100 100),Z512,Z512⟩,⟨Z1376,(R (R Z5276 u84 84) u100 100),Z1376,Z1376⟩,⟨(R u38 Z2366 38),Z6615,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3456,Z7253,Z3456,Z3456⟩⟩,⟨⟨Z706,Z4752,Z706,Z706⟩,⟨(R (R Z1761 u100 100) u102 102),Z5410,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u49 Z2548 49),Z6770,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3679,(R Z7510 u88 88),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z158,(R Z4010 u100 100),Z158,Z158⟩,⟨Z972,Z4951,Z972,Z972⟩,⟨Z2029,Z5837,Z2029,Z2029⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z6957 u88 88),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨Z365,(R Z4224 u84 84),Z365,Z365⟩,⟨Z1151,Z5174,Z1151,Z1151⟩,⟨(R u108 Z2274 108),Z6200,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u94 Z3212 94),(R Z7154 u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z565,Z4506,Z565,Z565⟩,⟨(R u26 Z1409 26),(R Z5306 u84 84),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2397,Z6691,Z2397,Z2397⟩,⟨Z3510,Z7288,Z3510,Z3510⟩⟩,⟨⟨(R u15 Z732 15),Z4786,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1813 u100 100),(R Z5465 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2621 113),(R Z6804 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3704,(R (R Z7550 u88 88) u104 104),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3771,(R Z7734 u104 104),(R u65 Z27 65)⟩,⟨(R u15 Z765 15),(R Z4866 u100 100),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1886,Z5502,Z1886,Z1886⟩,⟨Z2700,(R Z6863 u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z221 65),Z4064,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1023,Z5032,Z1023,Z1023⟩,⟨Z2115,Z6015,Z2115,Z2115⟩,⟨(R u63 Z3023 63),(R Z7020 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4288,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1241 26),(R (R Z5212 u84 84) u100 100),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2326,(R Z6388 u88 88),Z2326,Z2326⟩,⟨Z3317,Z7194,Z3317,Z3317⟩⟩,⟨⟨(R u108 Z610 108),Z4658,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1499 u95 95),Z5348,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6733,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3575,(R Z7370 u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R Z7801 u104 104),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4903,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1932 38),(R Z5767 u100 100),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2762,Z6905,Z2762,Z2762⟩⟩,⟨⟨Z275,Z4128,Z275,Z275⟩,⟨Z1077,(R Z5071 u84 84),Z1077,Z1077⟩,⟨(R u58 Z2153 58),Z6091,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u58 Z3082 58),(R Z7054 u88 88),(R u58 Z3082 58),(R u58 Z3082 58)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4332 u100 100),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R u58 (R u26 Z1304 26) 58),(R Z5251 u84 84),(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨Z2352,Z6563,Z2352,Z2352⟩,⟨Z3397,Z7218,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z659 79),Z4718,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5393,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2536 113),Z6752,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3642,(R Z7446 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3974,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z926,(R Z4935 u84 84),Z926,Z926⟩,⟨Z1978,Z5819,Z1978,Z1978⟩,⟨(R u127 Z2846 127),Z6936,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4188,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u94 Z1111 94),Z5094,(R u94 Z1111 94),(R u94 Z1111 94)⟩,⟨(R Z2212 u44 44),Z6148,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3153 127),Z7098,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4456,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R Z1389 u95 95),(R Z5290 u84 84),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2375,Z6623,Z2375,Z2375⟩,⟨Z3465,Z7262,Z3465,Z3465⟩⟩,⟨⟨(R u94 Z711 94),Z4767,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1770,Z5417,Z1770,Z1770⟩,⟨(R u113 Z2568 113),Z6776,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3684,(R Z7525 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z163,Z4022,Z163,Z163⟩,⟨Z976,Z4959,Z976,Z976⟩,⟨Z2035,Z5849,Z2035,Z2035⟩,⟨(R u113 Z2955 113),(R Z6975 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z375,(R Z4238 u84 84),Z375,Z375⟩,⟨Z1167,Z5186,Z1167,Z1167⟩,⟨(R u108 Z2281 108),Z6211,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u63 Z3232 63),Z7168,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4558 u100 100),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u96 Z1427 96),Z5314,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2401,Z6703,Z2401,Z2401⟩,⟨Z3524,(R Z7311 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z741 15),Z4792,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1819,(R Z5469 u100 100),Z1819,Z1819⟩,⟨(R u113 Z2632 113),Z6814,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3721,(R Z7590 u104 104),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3794,Z7745,(R u65 Z31 65)⟩,⟨(R u96 (R u79 Z787 79) 96),Z4882,(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z1918 u102 102),Z5594,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2719 49),Z6879,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4084 u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1037,Z5041,Z1037,Z1037⟩,⟨Z2130,Z6031,Z2130,Z2130⟩,⟨(R u63 Z3036 63),Z7038,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4298,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1277,(R Z5218 u84 84),Z1277,Z1277⟩,⟨Z2331,(R Z6467 u104 104),Z2331,Z2331⟩,⟨Z3324,Z7199,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z621 15),Z4676,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u94 Z1534 94),Z5356,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u49 Z2524 49),Z6738,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3591,(R Z7380 u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4911 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1936 38),(R Z5772 u100 100),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u120 Z2783 120),(R Z6910 u104 104),(R u120 Z2783 120),(R u120 Z2783 120)⟩⟩,⟨⟨Z287,Z4142,Z287,Z287⟩,⟨Z1083,Z5076,Z1083,Z1083⟩,⟨(R u108 Z2164 108),Z6103,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3106,Z7069,Z3106,Z3106⟩⟩,⟨⟨Z500,Z4354,Z500,Z500⟩,⟨Z1362,(R Z5256 u84 84),Z1362,Z1362⟩,⟨Z2358,Z6579,Z2358,Z2358⟩,⟨Z3433,Z7229,Z3433,Z3433⟩⟩,⟨⟨(R Z692 u30 30),Z4735,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5398,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6757 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3651,(R Z7471 u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3982 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z941,Z4940,Z941,Z941⟩,⟨Z2003,Z5824,Z2003,Z2003⟩,⟨(R u120 Z2886 120),Z6944,(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4196 u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1121,Z5100,Z1121,Z1121⟩,⟨(R u108 Z2219 108),Z6160,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u127 Z3164 127),(R Z7111 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4482,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1394,(R Z5296 u84 84),Z1394,Z1394⟩,⟨Z2381,(R Z6640 u104 104),Z2381,Z2381⟩,⟨Z3491,Z7269,Z3491,Z3491⟩⟩,⟨⟨(R u94 Z716 94),(R Z4772 u84 84),(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1785,Z5436,Z1785,Z1785⟩,⟨(R u113 Z2574 113),(R Z6793 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3691,(R (R Z7532 u88 88) u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z172,Z4032,Z172,Z172⟩,⟨Z980,Z4964,Z980,Z980⟩,⟨(R u38 Z2043 38),Z5868,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u58 Z2968 58),Z6997,(R u58 Z2968 58),(R u58 Z2968 58)⟩⟩,⟨⟨Z379,(R Z4252 u84 84),Z379,Z379⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5195 u84 84),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u108 (R Z2290 u100 100) 108),Z6223,(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,⟨(R u63 Z3239 63),Z7176,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z594,(R Z4568 u100 100),Z594,Z594⟩,⟨Z1447,Z5320,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6715,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3536,(R Z7318 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z746 79),Z4797,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1825,Z5484,Z1825,Z1825⟩,⟨(R u113 Z2636 113),Z6821,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3746,(R Z7614 u104 104),Z3746,Z3746⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29617 ok29617)
