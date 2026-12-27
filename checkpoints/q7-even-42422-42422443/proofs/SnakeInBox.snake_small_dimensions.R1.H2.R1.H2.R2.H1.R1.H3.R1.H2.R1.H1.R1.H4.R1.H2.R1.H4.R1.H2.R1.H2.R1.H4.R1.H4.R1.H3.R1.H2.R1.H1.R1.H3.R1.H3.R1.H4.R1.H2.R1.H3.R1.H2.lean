import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s38811 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326229) (lf 8707773006888699510796) (lf 57349)) (node (lf 11342749829) (lf 1135002774548742190) (lf 8707773033276978577468) (lf 11342749829)) (node (lf 127008023109831) (lf 8855256906177794457646) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803241) (lf 945860937054306354) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 11342520455) (lf 3547567) (lf 7748542319452104507412) (lf 11342520455)) (node (lf 58827831877675) (lf 9150341748868272947224) (lf 1062970465587003472) (lf 58827831877675)) (node (lf 131405532717199) (lf 963886874261880908) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695761) (lf 990902975072010314) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14161240211) (lf 3211625) (lf 8707773020082839044132) (lf 14161240211)) (node (lf 12282388627) (lf 1134992876326191132) (lf 12282388627) (lf 12282388627)) (node (lf 16711868629) (lf 860285394489851912) (lf 16711868629) (lf 16711868629)) (node (lf 16577880247) (lf 6936714436824497684488) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627467) (lf 837759151358033948) (lf 8560118010396182773810) (lf 12550627467)) (node (lf 12416639145) (lf 1080956277062467624) (lf 12416639145) (lf 12416639145)) (node (lf 1876163) (lf 1098983322371915796) (lf 1876163) (lf 1876163)) (node (lf 141304224719085) (lf 8707809033486695284744) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597575) (lf 3178789) (lf 9002749779680795328532) (lf 1597575)) (node (lf 127005338443943) (lf 113262784528460) (lf 945866977925742660) (lf 127005338443943)) (node (lf 1477237857751449668) (lf 9150539919346505515054) (lf 1477237857751449668) (lf 1477237857751449668)) (node (lf 15906726059) (lf 1044940129259290680) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 3260747) (lf 9003001981259928535060) (lf 13624254603)) (node (lf 3020251149) (lf 7895990173451506008088) (lf 3020251149) (lf 3020251149)) (node (lf 102158438020455122562727954) (lf 8043735292514105196622) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 1044950575089516626) (lf 7852679251) (lf 7852679251))) (node (node (lf 14295474325) (lf 3277173) (lf 8707691956389057855526) (lf 14295474325)) (node (lf 16443138213) (lf 7600896313666168111132) (lf 16443138213) (lf 16443138213)) (node (lf 121510733439131) (lf 1098983321566609416) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130805) (lf 765686708812726280) (lf 16712130805) (lf 16712130805))) (node (node (lf 86322065875085) (lf 954870334661230632) (lf 8707809056576439468082) (lf 86322065875085)) (node (lf 11585104750433446281242) (lf 1080959575597105196) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7047258149) (lf 945860936114782244) (lf 7047258149) (lf 7047258149)) (node (lf 1056863) (lf 6272631652368769122316) (lf 1056863) (lf 1056863)))) (node (node (node (lf 4630683653) (lf 3309867) (lf 801722102901522452) (lf 4630683653)) (node (lf 2751782921) (lf 1135020368882270286) (lf 1098999263142838340) (lf 2751782921)) (node (lf 1053955576127045770) (lf 1080963973643862070) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110016824881924623630630956) (lf 108858027065412) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 85771370446980) (lf 3195219) (lf 8707628904894762926116) (lf 85771370446980)) (node (lf 59927477723149) (lf 963853888912982040) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135158341) (lf 9150566961834990714964) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727597867123) (lf 1099008064269221996) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14429905047) (lf 3441021) (lf 1044926379995037734) (lf 14429905047)) (node (lf 1098981675118133396) (lf 9298113862040845713436) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 68725718605853) (lf 105012756348940) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615723) (lf 8560117987306438590472) (lf 8389615723) (lf 8389615723))) (node (node (lf 270351) (lf 113254932701228) (lf 1062950674377506872) (lf 270351)) (node (lf 8389107771) (lf 1080966172666970156) (lf 8389107771) (lf 8389107771)) (node (lf 7047274567) (lf 105014501179430) (lf 7047274567) (lf 7047274567)) (node (lf 8658067577) (lf 8707628891700623392780) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 9597689991) (lf 3326265) (lf 7305757411287486660628) (lf 9597689991)) (node (lf 101716168335497) (lf 1080983770423492698) (lf 8707854103567829532742) (lf 101716168335497)) (node (lf 51132727140365) (lf 1135009369000869946) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211023) (lf 909835982755938374) (lf 7584211023) (lf 7584211023))) (node (node (lf 9530605704) (lf 3539291) (lf 8707709969688055742500) (lf 9530605704)) (node (lf 385069) (lf 8855419023669752184856) (lf 385069) (lf 385069)) (node (lf 14832803989) (lf 105015306608690) (lf 14832803989) (lf 14832803989)) (node (lf 16712114389) (lf 9002641686692668473352) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268876937) (lf 107212584878104) (lf 9002857878166480322602) (lf 10268876937)) (node (lf 135801968320663) (lf 1080956277062205480) (lf 135801968320663) (lf 135801968320663)) (node (lf 778331) (lf 860288693830090772) (lf 778331) (lf 778331)) (node (lf 68727732084797) (lf 1044909887320522760) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270365) (lf 138551552344108) (lf 9003002001051137835064) (lf 270365)) (node (lf 1564847) (lf 981901273039798316) (lf 1564847) (lf 1564847)) (node (lf 1908841) (lf 93464864358442) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 8560136003903971360780) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 90119) (lf 3473689) (lf 1062926485121794060) (lf 90119)) (node (lf 1368103) (lf 954863187500105782) (lf 8707854098070271393852) (lf 1368103)) (node (lf 1035945575395639430) (lf 954858784151928878) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117020816129425576) (lf 1062954527366152242) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 756688309476966532) (lf 3260741) (lf 9002920916466635718676) (lf 756688309476966532)) (node (lf 90068884478223274941366282) (lf 83567984345112) (lf 1099008059235991632) (lf 90068884478223274941366282)) (node (lf 130855776862350) (lf 1135023662652096588) (lf 130855776862350) (lf 130855776862350)) (node (lf 7584161873) (lf 1098989372571549770) (lf 7584161873) (lf 7584161873))) (node (node (lf 46730922074131) (lf 3178861) (lf 1098968476817162276) (lf 46730922074131)) (node (lf 102816619585683) (lf 7822203199355556839452) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711868569) (lf 105012487815176) (lf 16711868569) (lf 16711868569)) (node (lf 9150697582724241866934) (lf 8560027915313891016712) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286173) (lf 963877533110681628) (lf 9002857882564526833714) (lf 1286173)) (node (lf 136901614297257) (lf 8855392010868080934952) (lf 136901614297257) (lf 136901614297257)) (node (lf 1892547) (lf 860285396368900132) (lf 1892547) (lf 1892547)) (node (lf 141304224522429) (lf 8707908112678497615880) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1335443) (lf 3309861) (lf 9002758786880050085908) (lf 1335443)) (node (lf 127005875364007) (lf 117660831105100) (lf 1098989367538040900) (lf 127005875364007)) (node (lf 50033081294923) (lf 9150548926545760272430) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250155) (lf 105015977476156) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624369291) (lf 3359055) (lf 6936723459416915230756) (lf 13624369291)) (node (lf 59926403964965) (lf 9297942723055982067736) (lf 59926403964965) (lf 59926403964965)) (node (lf 133605361377491) (lf 8043744299713359953998) (lf 133605361377491) (lf 133605361377491)) (node (lf 7718199347) (lf 1098993770618060882) (lf 7718199347) (lf 7718199347))) (node (node (lf 1677910023) (lf 3375481) (lf 846767994779959334) (lf 1677910023)) (node (lf 16443220153) (lf 9150422815860589019164) (lf 16443220153) (lf 16443220153)) (node (lf 120410684874907) (lf 738667311078342668) (lf 120410684874907) (lf 120410684874907)) (node (lf 141303956283625) (lf 6936777487219280986120) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121508719730843) (lf 1116999921246863400) (lf 9003074055346641010738) (lf 121508719730843)) (node (lf 103916399583387) (lf 100060658843692) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852564549) (lf 1062954526426628132) (lf 7852564549) (lf 7852564549)) (node (lf 14093889000144529899614) (lf 7305649320498383061004) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 11074084997) (lf 3211569) (lf 8707664924895688933396) (lf 11074084997)) (node (lf 57727112241161) (lf 1080980466318344259) (lf 909835981749305414) (lf 57727112241161)) (node (lf 51132727140427) (lf 8855392018564662329398) (lf 51132727140427) (lf 51132727140427)) (node (lf 110016824881924623227781164) (lf 6375997508) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 3154239495) (lf 3342675) (lf 828752495953510436) (lf 3154239495)) (node (lf 7449468967) (lf 1134990677303197720) (lf 7449468967) (lf 7449468967)) (node (lf 51132995510293) (lf 9150566962934502342742) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936103172250681428) (lf 6272523563778688778248) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 18143619751945) (lf 3383707) (lf 9002812842170206535722) (lf 18143619751945)) (node (lf 30239992635415) (lf 8855419025868775440412) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725718491165) (lf 990896930777956364) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599027) (lf 7305757404690416893960) (lf 16980599027) (lf 16980599027))) (node (node (lf 778267) (lf 117660831105068) (lf 8560181064089500958776) (lf 778267)) (node (lf 4094009373) (lf 116553870311468) (lf 4094009373) (lf 4094009373)) (node (lf 6912794663) (lf 1044940128051331110) (lf 6912794663) (lf 6912794663)) (node (lf 1056889) (lf 828739301813977100) (lf 1056889) (lf 1056889)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 909808493555908628) (lf 11208351879)) (node (lf 128105521160357) (lf 1135039055815114787) (lf 945866977925791818) (lf 128105521160357)) (node (lf 59928551661581) (lf 9298113878533520130106) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194343) (lf 945864779774967878) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 3293533) (lf 90165322743844) (lf 1204243)) (node (lf 368681) (lf 756690502258327580) (lf 368681) (lf 368681)) (node (lf 1761367) (lf 115461539487826) (lf 1761367) (lf 1761367)) (node (lf 16443547861) (lf 666607516205088776) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269787) (lf 963859940656201752) (lf 945849385739649066) (lf 1269787)) (node (lf 9076653869361651826838) (lf 6862972514117985091624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2097372) (lf 891817739512496148) (lf 2097372) (lf 2097372)) (node (lf 68727329366077) (lf 891787498379329544) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 352291) (lf 878304193596047406) (lf 891816085010546748) (lf 352291)) (node (lf 581699) (lf 981902372551442476) (lf 581699) (lf 581699)) (node (lf 8121032805) (lf 1044928579018416170) (lf 8121032805) (lf 8121032805)) (node (lf 3350935) (lf 909804095509397516) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3391773) (lf 9003074034455920082956) (lf 1106053)) (node (lf 30239724199943) (lf 1080971125167358006) (lf 909835981346619460) (lf 30239724199943)) (node (lf 4765294601) (lf 1135002771931103278) (lf 4765294601) (lf 4765294601)) (node (lf 7449976939) (lf 105015709040696) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033271307) (lf 3375433) (lf 1062930883168305172) (lf 5033271307)) (node (lf 129204361715851) (lf 981868287690637336) (lf 9003056058540317540434) (lf 129204361715851)) (node (lf 7583965263) (lf 1135024762163740748) (lf 7583965263) (lf 7583965263)) (node (lf 1153054011731837160) (lf 120952655151184) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10182981046450943836164) (lf 3342701) (lf 9003074047650059616292) (lf 10182981046450943836164)) (node (lf 12685090995) (lf 9297942725255005323292) (lf 12685090995) (lf 12685090995)) (node (lf 2039961) (lf 105012487913480) (lf 2039961) (lf 2039961)) (node (lf 70926621122617) (lf 6936723444023752441864) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 33537050976269) (lf 1135014318951071772) (lf 1062947375842623538) (lf 33537050976269)) (node (lf 16711622809) (lf 9298239969427482083368) (lf 16711622809) (lf 16711622809)) (node (lf 1925283) (lf 105014366863396) (lf 1925283) (lf 1925283)) (node (lf 139104127525053) (lf 6567707499954620760076) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 872488965) (lf 3227943) (lf 765693305882492948) (lf 872488965)) (node (lf 8486322021408760414342) (lf 136350381572172) (lf 129749620490308) (lf 8486322021408760414342)) (node (lf 99739700883462732043010058) (lf 9298239972726016966702) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129722712141) (lf 103360469008444) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42334217805837) (lf 3490127) (lf 8707610890496253411364) (lf 42334217805837)) (node (lf 3020201997) (lf 8043600154838469885976) (lf 3020201997) (lf 3020201997)) (node (lf 8043744303020015894674) (lf 9150566958536455831630) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16443662515) (lf 1062970471157170268) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893331) (lf 3473785) (lf 909818389160558630) (lf 10268893331)) (node (lf 12684927125) (lf 963856087936237596) (lf 12684927125) (lf 12684927125)) (node (lf 1126020867820175514) (lf 860288693293219852) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 16712114361) (lf 8707664918298619166728) (lf 16712114361) (lf 16712114361))) (node (node (lf 121508719730829) (lf 107214061027372) (lf 8560136028093227171896) (lf 121508719730829)) (node (lf 7010609527555859234970) (lf 981884780365135916) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16443580645) (lf 860280998456541222) (lf 16443580645) (lf 16443580645)) (node (lf 2105535) (lf 9002749775282748817420) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1105927) (lf 3227955) (lf 7305739396888977145876) (lf 1105927)) (node (lf 31338833158153) (lf 1135023667417153620) (lf 945864778902536262) (lf 31338833158153)) (node (lf 59928551710789) (lf 8855401025763917086774) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399416036) (lf 120952655151172) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171591) (lf 3424599) (lf 8560118002699601379364) (lf 1171591)) (node (lf 96218744414351) (lf 8855364980474223640600) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544308438262509764628) (lf 9150666044325327929434) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 139104933028083) (lf 630578719186059272) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10330428896601853558792) (lf 3539327) (lf 828755795293700138) (lf 10330428896601853558792)) (node (lf 11437512781245968695318) (lf 783718697226567720) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 16980353243) (lf 1062926485121916940) (lf 16980353243) (lf 16980353243)) (node (lf 16846315739) (lf 8560136001704948105224) (lf 16846315739) (lf 16846315739))) (node (node (lf 1269911) (lf 131952334995500) (lf 8117477220718175928376) (lf 1269911)) (node (lf 11658900734477227884572) (lf 138546787221548) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 15638257863) (lf 860285396771553322) (lf 15638257863) (lf 15638257863)) (node (lf 2105597) (lf 8560117989505461846028) (lf 2105597) (lf 2105597)))) (node (node (node (lf 13356032135) (lf 3277117) (lf 1044916484390289428) (lf 13356032135)) (node (lf 1044936279962468516) (lf 702645107706527768) (lf 1098989367538090058) (lf 1044936279962468516)) (node (lf 44535523139655) (lf 9298239979323086733370) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943791) (lf 1062958376529264710) (lf 16040943791) (lf 16040943791))) (node (node (lf 5570453523) (lf 3162467) (lf 1062939679261229092) (lf 5570453523)) (node (lf 1466419) (lf 837755296490553372) (lf 1466419) (lf 1466419)) (node (lf 14430134471) (lf 134153237332063) (lf 14430134471) (lf 14430134471)) (node (lf 8121147479) (lf 7748299118475156291592) (lf 8121147479) (lf 8121147479))) (node (node (lf 6107144219) (lf 1116999920173121560) (lf 891806190077001770) (lf 6107144219)) (node (lf 3825655833) (lf 7895990182247599030312) (lf 3825655833) (lf 3825655833)) (node (lf 827459) (lf 105013293219860) (lf 827459) (lf 827459)) (node (lf 114852675792889672658288700) (lf 9002902895471056437256) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1400995) (lf 954858784151855150) (lf 1062952873400762428) (lf 1400995)) (node (lf 1663171) (lf 1080983764853276716) (lf 1663171) (lf 1663171)) (node (lf 8121032745) (lf 860288695843356722) (lf 8121032745) (lf 8121032745)) (node (lf 3178765) (lf 1044912086343778316) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 7305649324896429572116) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 927848738104918074) (lf 1044943972181000260) (lf 88859811084653856798556166)) (node (lf 7047094341) (lf 9150512897748741242926) (lf 7047094341) (lf 7047094341)) (node (lf 7181262891) (lf 105015709139000) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033517067) (lf 3539273) (lf 8707809040083765051412) (lf 5033517067)) (node (lf 1053944578863022218) (lf 6715398552731947221016) (lf 9003074085033454960744) (lf 1053944578863022218)) (node (lf 50033618231379) (lf 1117024657037197388) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541480) (lf 129749620613200) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10537345173) (lf 3482023) (lf 828753595465138214) (lf 10537345173)) (node (lf 12685041829) (lf 7896026204447548293148) (lf 12685041829) (lf 12685041829)) (node (lf 104576584825608357357961242) (lf 990866691188293640) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872496543863466164280) (lf 6936741458422261956616) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 85837127663781805736280084) (lf 878301994170105896) (lf 9002902918560800620594) (lf 85837127663781805736280084)) (node (lf 67624059232307) (lf 927837185984806956) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876069) (lf 909832139095752740) (lf 1876069) (lf 1876069)) (node (lf 9445872513899808129212) (lf 666609716033650700) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 8707628896098669903892) (lf 1409392645)) (node (lf 31338833174565) (lf 963883583041880142) (lf 1062964968028782660) (lf 31338833174565)) (node (lf 129207314800843) (lf 9150422830154240180278) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930605) (lf 1044938474623066172) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 81000834017453136196747268) (lf 3260753) (lf 765702101170208804) (lf 81000834017453136196747268)) (node (lf 7315234829) (lf 8855274908481676066840) (lf 7315234829) (lf 7315234829)) (node (lf 1744981) (lf 9298276019115222040654) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 1062977068226936936) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282159251) (lf 3219847) (lf 1098969576328691750) (lf 12282159251)) (node (lf 846777896962130068) (lf 7822347314543632957468) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 68725718605909) (lf 891817738975625228) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712016057) (lf 7305739390291907379208) (lf 16712016057) (lf 16712016057))) (node (node (lf 990895282651873420) (lf 107214866432044) (lf 101160439021624) (lf 990895282651873420)) (node (lf 9224227823600260169882) (lf 102259682132012) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547813) (lf 105014501081126) (lf 16443547813) (lf 16443547813)) (node (lf 2023663) (lf 765688907030675468) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4764852231) (lf 3359031) (lf 8560117993903508357140) (lf 4764852231)) (node (lf 7046766601) (lf 1080981571400237142) (lf 8117513257211776352326) (lf 7046766601)) (node (lf 51132727140421) (lf 9298239977124063477814) (lf 51132727140421) (lf 51132727140421)) (node (lf 138554573168868) (lf 129749620613188) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 11745222791) (lf 3359067) (lf 7305757420083579682852) (lf 11745222791)) (node (lf 855780147877691534) (lf 8855392002071987912728) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134705007206611) (lf 105012756471820) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443662549) (lf 7748263089678137262088) (lf 16443662549) (lf 16443662549))) (node (node (lf 101715094462601) (lf 107212584615960) (lf 7305757423382114566186) (lf 101715094462601)) (node (lf 101717107957911) (lf 927833887449907240) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832803997) (lf 738671709124853780) (lf 14832803997) (lf 14832803997)) (node (lf 16846119099) (lf 909801896486141960) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564823) (lf 136350381572140) (lf 8117513249515194957880) (lf 1564823)) (node (lf 16980091037) (lf 1080977167783411756) (lf 16980091037) (lf 16980091037)) (node (lf 16577781959) (lf 93464864260138) (lf 16577781959) (lf 16577781959)) (node (lf 3162371) (lf 7453331359479384997900) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1677795333) (lf 3440961) (lf 7748524305053594992660) (lf 1677795333)) (node (lf 1044936279962452104) (lf 756688303235072024) (lf 8707908148962381332554) (lf 1044936279962452104)) (node (lf 100949364644900102929465358) (lf 981897974504865868) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8855513644349823500462) (lf 111063492853834) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161191059) (lf 3309923) (lf 8560181053094384680996) (lf 14161191059)) (node (lf 11289920815357227327522) (lf 963856087935975452) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14430036119) (lf 860277697908342792) (lf 14430036119) (lf 14430036119)) (node (lf 16712130803) (lf 9002677715489687502856) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550643867) (lf 107212853051420) (lf 1044928579018293290) (lf 12550643867)) (node (lf 8120639529) (lf 819747496258879528) (lf 8120639529) (lf 8120639529)) (node (lf 106994141370981130044981282) (lf 990896931314827284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245789) (lf 1044909887320621064) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10773348923201055662114) (lf 1080959579020197934) (lf 8707755018878469062716) (lf 10773348923201055662114)) (node (lf 5839118407) (lf 1135039055815114796) (lf 5839118407) (lf 5839118407)) (node (lf 136904835915945) (lf 891817741525762098) (lf 136904835915945) (lf 136904835915945)) (node (lf 3178773) (lf 8707754992490189996044) (lf 3178773) (lf 3178773)))))) (node (node (node (node (node (lf 90117) (lf 3375385) (lf 9002920912068589207564) (lf 90117)) (node (lf 15369314469) (lf 1135014320159031342) (lf 1044938474622943292) (lf 15369314469)) (node (lf 1035945575865442498) (lf 9150404811357684154414) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117024664621465828) (lf 990896933328093234) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10268778629) (lf 3178821) (lf 8117477200926966628372) (lf 10268778629)) (node (lf 32438747488267) (lf 783709901133545496) (lf 1098999263142838352) (lf 32438747488267)) (node (lf 130855776895174) (lf 981901273039798348) (lf 130855776895174) (lf 130855776895174)) (node (lf 7584194665) (lf 1044946171204460618) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161436819) (lf 3260777) (lf 990882084149657636) (lf 14161436819)) (node (lf 16308953267) (lf 6862972507520915324956) (lf 16308953267) (lf 16308953267)) (node (lf 14430150809) (lf 860288693024784392) (lf 14430150809) (lf 14430150809)) (node (lf 16577781975) (lf 738665110243147784) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698111115) (lf 107212853313564) (lf 9002839868166017318962) (lf 14698111115)) (node (lf 12416639129) (lf 1116985074618302504) (lf 12416639129) (lf 12416639129)) (node (lf 1876131) (lf 1098959680724262932) (lf 1876131) (lf 1876131)) (node (lf 141304224719069) (lf 9002956938666584981512) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1204363) (lf 3195173) (lf 6567788569145960087572) (lf 1204363)) (node (lf 100616656707719) (lf 116559171977292) (lf 990902974870536260) (lf 100616656707719)) (node (lf 1477224662940811272) (lf 9298113871936450363438) (lf 1477224662940811272) (lf 1477224662940811272)) (node (lf 16040943819) (lf 1062954527768805432) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476787339) (lf 3293515) (lf 8707908119275567382548) (lf 11476787339)) (node (lf 7315234859) (lf 8043564126041450856472) (lf 7315234859) (lf 7315234859)) (node (lf 102158438020456222074355730) (lf 8855392031758801862734) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679219) (lf 1044950569250971730) (lf 7852679219) (lf 7852679219))) (node (node (lf 14295408773) (lf 3309941) (lf 9002839861568947552294) (lf 14295408773)) (node (lf 16443138197) (lf 7822257242551085383708) (lf 16443138197) (lf 16443138197)) (node (lf 138003542139083) (lf 1098953083654496264) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130793) (lf 8560054936911655288840) (lf 16712130793) (lf 16712130793))) (node (node (lf 121506572230805) (lf 963877533915988008) (lf 9002956961756329164850) (lf 121506572230805)) (node (lf 11585104750433446215706) (lf 1116988373152940076) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7852630117) (lf 945846088077295652) (lf 7852630117) (lf 7852630117)) (node (lf 1007735) (lf 6789140486433576091660) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630814725) (lf 3326251) (lf 7748434233061047418900) (lf 4630814725)) (node (lf 7046766631) (lf 963886881576763476) (lf 1062977062656868420) (lf 7046766631)) (node (lf 1053962173196812426) (lf 1116992771199696950) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 110016382146554406048989228) (lf 111063492804676) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1171471) (lf 3227987) (lf 9002776810074652622884) (lf 1171471)) (node (lf 1433647) (lf 981868287690899480) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 9150666041026793046100) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867093) (lf 1099008059235991647) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7896026202252887867526) (lf 3506557) (lf 1062940778772955174) (lf 7896026202252887867526)) (node (lf 1098981675520786580) (lf 8043744272225569259548) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 68725718556749) (lf 76972189941772) (lf 68725718556749) (lf 68725718556749)) (node (lf 8389615707) (lf 8707691939896383438856) (lf 8389615707) (lf 8389615707))) (node (node (lf 778273) (lf 113262784528428) (lf 1098979471933341752) (lf 778273)) (node (lf 33539064438813) (lf 1116994970222805036) (lf 33539064438813) (lf 33539064438813)) (node (lf 7047274535) (lf 91265841102886) (lf 7047274535) (lf 7047274535)) (node (lf 8658067569) (lf 801717704049704972) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 8560136008302017871892) (lf 10134560903)) (node (lf 128105521160359) (lf 1117012567442522202) (lf 9003002008747719229510) (lf 128105521160359)) (node (lf 59928820162573) (lf 8855364999165921312826) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584210991) (lf 108864469598278) (lf 7584210991) (lf 7584210991))) (node (node (lf 1163404) (lf 3178845) (lf 9002857874867945439268) (lf 1163404)) (node (lf 7583686701) (lf 9298140881439586730008) (lf 7583686701) (lf 7583686701)) (node (lf 16443416725) (lf 105015709261880) (lf 16443416725) (lf 16443416725)) (node (lf 139104664461525) (lf 6567707497755597504520) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12416393365) (lf 927848735823216664) (lf 891806189405896746) (lf 12416393365)) (node (lf 7010591510958326464662) (lf 1116985074618040360) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778327) (lf 860290892853379092) (lf 778327) (lf 778327)) (node (lf 68727732019261) (lf 1062924286098440200) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270361) (lf 819750800632234030) (lf 8707908139066776682552) (lf 270361)) (node (lf 499769) (lf 1080980466318344236) (lf 499769) (lf 499769)) (node (lf 66528037642343) (lf 945860936517435434) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293443) (lf 8707709956493916209164) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155655) (lf 3490073) (lf 1098955282677628940) (lf 155655)) (node (lf 30239724216359) (lf 954870335600754742) (lf 8707908141265799938108) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 963865983540887598) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1117024664621465768) (lf 1098983324385181746) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 1138699) (lf 3293509) (lf 945837291111841812) (lf 1138699)) (node (lf 90068884532266470469812234) (lf 927825091356885016) (lf 8560280157574954451026) (lf 90068884532266470469812234)) (node (lf 1071970524325265550) (lf 981902372551442508) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 111225898279995991999184976) (lf 1098989367538212938) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 46731190542357) (lf 3244397) (lf 8707854084876131860516) (lf 46731190542357)) (node (lf 133603213631667) (lf 8043564128240474112028) (lf 133603213631667) (lf 133603213631667)) (node (lf 2040021) (lf 74773166587912) (lf 2040021) (lf 2040021)) (node (lf 2039929) (lf 8707601867903835865096) (lf 2039929) (lf 2039929))) (node (node (lf 15944730714125) (lf 981891931620196380) (lf 891810587452407858) (lf 15944730714125)) (node (lf 136901614297241) (lf 8855401018067335692328) (lf 136901614297241) (lf 136901614297241)) (node (lf 1892515) (lf 860288694903832612) (lf 1892515) (lf 1892515)) (node (lf 139104664527069) (lf 9003056017858387312648) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1597587) (lf 3326245) (lf 6567806583544469602324) (lf 1597587)) (node (lf 6715398561535624495238) (lf 119857706909772) (lf 115454224498756) (lf 6715398561535624495238)) (node (lf 58829174317131) (lf 9298122879135705120814) (lf 58829174317131) (lf 58829174317131)) (node (lf 15772246187) (lf 103360468910140) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624500363) (lf 3408207) (lf 747687702660694052) (lf 13624500363)) (node (lf 59927477723179) (lf 819738700165857304) (lf 59927477723179) (lf 59927477723179)) (node (lf 133605092909203) (lf 8855401038958056620110) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577896691) (lf 1098993765584724050) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691192343) (lf 3408249) (lf 8560136018197622521894) (lf 3691192343)) (node (lf 12416491669) (lf 9297996768450533867548) (lf 12416491669) (lf 12416491669)) (node (lf 1126020867820241098) (lf 860278797688422412) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17249018101) (lf 801715505026449416) (lf 17249018101) (lf 17249018101))) (node (node (lf 103914386137229) (lf 1135014319756378152) (lf 846777889579302968) (lf 103914386137229)) (node (lf 138001394393259) (lf 927841584031383596) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564517) (lf 1062939679261450276) (lf 7852564517) (lf 7852564517)) (node (lf 2105595) (lf 738667310071709708) (lf 2105595) (lf 2105595)))) (node (node (node (lf 10000375941) (lf 3244337) (lf 9002812830075578630164) (lf 10000375941)) (node (lf 3825541157) (lf 1080980471888609364) (lf 7748542346939895201862) (lf 3825541157)) (node (lf 59928820162635) (lf 9150539923744552026166) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091627) (lf 115461539381316) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301723143) (lf 3391829) (lf 7305739405685070168100) (lf 5301723143)) (node (lf 25841409253391) (lf 7822347312344609701912) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327672045589) (lf 9298140915524447191126) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724918087124272316500) (lf 6567671468958578475016) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 31337759285257) (lf 3408255) (lf 6936804527508742930474) (lf 31337759285257)) (node (lf 65424633258023) (lf 9150666010240467468316) (lf 65424633258023) (lf 65424633258023)) (node (lf 12839492372788973043788) (lf 1044940126306500620) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 16980599019) (lf 7453331357280361742344) (lf 16980599019) (lf 16980599019))) (node (node (lf 188431) (lf 119857706909740) (lf 8707755016679445807160) (lf 188431)) (node (lf 8389107757) (lf 117653516156972) (lf 8389107757) (lf 8389107757)) (node (lf 108203214782563847118569510) (lf 1062954526560845862) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 1056881) (lf 7305739392490930634764) (lf 1056881) (lf 1056881)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 81369229721620) (lf 13355835527)) (node (lf 128104447385737) (lf 1135039055815114819) (lf 990902974870585418) (lf 128104447385737)) (node (lf 100344827939109294114947084) (lf 8043744288718243676218) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194319) (lf 990900776048754758) (lf 16175194319) (lf 16175194319))) (node (node (lf 3422724115) (lf 3342685) (lf 945846087204765732) (lf 3422724115)) (node (lf 925741) (lf 8855193845887406506012) (lf 925741) (lf 925741)) (node (lf 12617996332616565440534) (lf 120959097626716) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9298276040563618513108) (lf 7305577260705321746440) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1946378259) (lf 963877532842246168) (lf 990885382684442666) (lf 1946378259)) (node (lf 9076653868811560468630) (lf 783718699239850024) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 843877) (lf 891794096455729172) (lf 843877) (lf 843877)) (node (lf 68727329235005) (lf 7748524298456525225992) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 417827) (lf 107214061273134) (lf 909830483788464188) (lf 417827)) (node (lf 614467) (lf 1080981565829988396) (lf 614467) (lf 614467)) (node (lf 8121098345) (lf 1062954526829281322) (lf 8121098345) (lf 8121098345)) (node (lf 3358983) (lf 76971183210508) (lf 3358983) (lf 3358983))))) (node (node (node (node (lf 1138821) (lf 3440925) (lf 6272631656766815633428) (lf 1138821)) (node (lf 56628540137479) (lf 1116999922186387510) (lf 108857020432452) (lf 56628540137479)) (node (lf 7047094343) (lf 7822347324439237607470) (lf 7047094343) (lf 7047094343)) (node (lf 8255283307) (lf 101161445654584) (lf 8255283307) (lf 8255283307))) (node (node (lf 2885804043) (lf 3424585) (lf 1098959680724140052) (lf 2885804043)) (node (lf 837765199679471754) (lf 1080947480969183256) (lf 8707908158857985982556) (lf 837765199679471754)) (node (lf 7583965261) (lf 1080983764853276748) (lf 7583965261) (lf 7583965261)) (node (lf 1153054011731837160) (lf 127556167467088) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10268876947) (lf 3285391) (lf 8707628905994274553894) (lf 10268876947)) (node (lf 12416606373) (lf 6863008536317934354460) (lf 12416606373) (lf 12416606373)) (node (lf 136353804877976) (lf 74773166686216) (lf 136353804877976) (lf 136353804877976)) (node (lf 66528306077753) (lf 8560036922513145774088) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 51129237020685) (lf 92369915838504) (lf 1098976173398458418) (lf 51129237020685)) (node (lf 1116994424628641944) (lf 819750793317302316) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1990851) (lf 90166329376804) (lf 1990851) (lf 1990851)) (node (lf 9445872513900345131228) (lf 6936642381429482881036) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409359877) (lf 3260711) (lf 7748398204264028389396) (lf 1409359877)) (node (lf 8486322024707295297670) (lf 136352529055820) (lf 134148203872324) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 9298276001523035996206) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792478797) (lf 945860937725395004) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9887652997285959254020) (lf 3539279) (lf 9002758795676143108132) (lf 9887652997285959254020)) (node (lf 7315234853) (lf 8855256894083166552088) (lf 7315234853) (lf 7315234853)) (node (lf 8929188018558074372242) (lf 9298140911126400680014) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880275) (lf 1062970465587028060) (lf 16577880275) (lf 16577880275))) (node (node (lf 10268893319) (lf 3506553) (lf 91264834371622) (lf 10268893319)) (node (lf 16443220133) (lf 1080949679992700956) (lf 16443220133) (lf 16443220133)) (node (lf 1126020317460381850) (lf 860290892316508172) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 17249018089) (lf 9002812823478508863496) (lf 17249018089) (lf 17249018089))) (node (node (lf 846763051944411276) (lf 100066497314860) (lf 8707709980683172020280) (lf 846763051944411276)) (node (lf 9224227824150620029098) (lf 1080963973643681836) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638241445) (lf 860285396503117862) (lf 15638241445) (lf 15638241445)) (node (lf 2056439) (lf 747674508521160716) (lf 2056439) (lf 2056439)))) (node (node (node (lf 2617319431) (lf 3277107) (lf 828743700665794580) (lf 2617319431)) (node (lf 57728185999397) (lf 981902379597906006) (lf 1044943972181082182) (lf 57728185999397)) (node (lf 42336231399437) (lf 9298122883533751631926) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957302051044) (lf 127556167467076) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1433743) (lf 3473751) (lf 8707691955289546227748) (lf 1433743)) (node (lf 131403384971431) (lf 9150512885654113337368) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832804051) (lf 9298239996915272777818) (lf 14832804051) (lf 14832804051)) (node (lf 16712114419) (lf 7305541231908302716936) (lf 16712114419) (lf 16712114419))) (node (node (lf 10330428900450345598984) (lf 878294296514854936) (lf 8560118005998136262698) (lf 10330428900450345598984)) (node (lf 11437512781245968597014) (lf 819747494782402600) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 14832853149) (lf 1098983321835044876) (lf 14832853149) (lf 14832853149)) (node (lf 16846315707) (lf 8707709954294892953608) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269903) (lf 131948912074796) (lf 8707773031077955321912) (lf 1269903)) (node (lf 12685107357) (lf 954876376337989676) (lf 12685107357) (lf 12685107357)) (node (lf 15638257831) (lf 860288695306485802) (lf 15638257831) (lf 15638257831)) (node (lf 17249018097) (lf 8707691942095406694412) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 1062930883168206868) (lf 7305658333200028598407)) (node (lf 1044928033423917192) (lf 702645109854011416) (lf 9002956974950468698186) (lf 1044928033423917192)) (node (lf 61028331806795) (lf 9298276008120105762874) (lf 61028331806795) (lf 61028331806795)) (node (lf 16040911055) (lf 1062958370959122502) (lf 16040911055) (lf 16040911055))) (node (node (lf 10134659219) (lf 3195235) (lf 1098968476817063972) (lf 10134659219)) (node (lf 32439284424723) (lf 85767007600668) (lf 32439284424723) (lf 32439284424723)) (node (lf 16577650899) (lf 860264503768612872) (lf 16577650899) (lf 16577650899)) (node (lf 8121147447) (lf 8117233999950018412552) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107389979) (lf 1135014318682636312) (lf 8560181056392919564330) (lf 6107389979)) (node (lf 8120639543) (lf 8855220874082240544808) (lf 8120639543) (lf 8120639543)) (node (lf 876647) (lf 81370236452884) (lf 876647) (lf 876647)) (node (lf 114852675792889672121417788) (lf 8560199052099731406856) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1466531) (lf 954870335063883822) (lf 1098981670956597308) (lf 1466531)) (node (lf 1728707) (lf 1117012562409111596) (lf 1728707) (lf 1728707)) (node (lf 108807751488355205487820840) (lf 860290894866645042) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3244301) (lf 1062926485121695756) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1138823) (lf 3440927) (lf 7748371182666264117268) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 981891933633462330) (lf 1062958370958917700) (lf 88859811120682653817520134)) (node (lf 5436383241) (lf 9298086850338686091310) (lf 5436383241) (lf 5436383241)) (node (lf 16040960235) (lf 101161445752888) (lf 16040960235) (lf 16040960235))) (node (node (lf 9597722763) (lf 3162443) (lf 9002956945263654748180) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 783709903146827800) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222141603906) (lf 1135039055815114828) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140753663525096) (lf 134153237332048) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 10268876933) (lf 3506545) (lf 7305739406784581795878) (lf 10268876933)) (node (lf 12685041813) (lf 8855256896282189807644) (lf 12685041813) (lf 12685041813)) (node (lf 104576584825608357357895706) (lf 1044940126038065160) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 13872528070710259417144) (lf 765686708007419912) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 85837127663781805736280076) (lf 878304193193394216) (lf 9002920932959310135346) (lf 85837127663781805736280076)) (node (lf 32439015923739) (lf 954858784151683116) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315726437) (lf 909817291058266148) (lf 7315726437) (lf 7315726437)) (node (lf 9335178535360133824700) (lf 7748299120674179547148) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 801722102096216084) (lf 2483134469)) (node (lf 22542605918217) (lf 981897981551394894) (lf 1098993765584617540) (lf 22542605918217)) (node (lf 120410416439435) (lf 9297996782744185028662) (lf 120410416439435) (lf 120410416439435)) (node (lf 62129722466349) (lf 1062954528037240892) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9887797121271134789636) (lf 3293521) (lf 7305676355290286866468) (lf 9887797121271134789636)) (node (lf 33538124849165) (lf 9150422813661565763608) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995625029) (lf 8043744303011894837332) (lf 51132995625029) (lf 51132995625029)) (node (lf 16309182643) (lf 1062977062656868447) (lf 16309182643) (lf 16309182643))) (node (node (lf 14429642899) (lf 3375485) (lf 909818389563260966) (lf 14429642899)) (node (lf 1098981675520901284) (lf 7896134290838605381660) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 51133398294557) (lf 891789698409218060) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445854497302812360888) (lf 7453313342881852227592) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 990895282651824268) (lf 10939367468) (lf 945857082321043512) (lf 990895282651824268)) (node (lf 1548349) (lf 927843783054671916) (lf 1548349) (lf 1548349)) (node (lf 1099008067021611172) (lf 91265841004582) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 2023615) (lf 7305676342096147333132) (lf 2023615) (lf 2023615)))) (node (node (node (lf 2617434119) (lf 3424567) (lf 8707691946493453205524) (lf 2617434119)) (node (lf 101716168335525) (lf 1117010368419266646) (lf 8560235114981610897478) (lf 101716168335525)) (node (lf 59928820162629) (lf 963872580610654266) (lf 59928820162629) (lf 59928820162629)) (node (lf 1957999) (lf 134153237332036) (lf 1957999) (lf 1957999))) (node (node (lf 13892968591) (lf 3391835) (lf 7453331372673524531236) (lf 13892968591)) (node (lf 1071961176664260774) (lf 9150539907251877609496) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121510330785941) (lf 105013293342740) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104933028069) (lf 8117197971152999383048) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10268893321) (lf 878297595049787416) (lf 846770193803214890) (lf 10268893321)) (node (lf 101717107859607) (lf 954855485616783400) (lf 101717107859607) (lf 101717107859607)) (node (lf 16980353181) (lf 860278798225293332) (lf 16980353181) (lf 16980353181)) (node (lf 9298289549712696230074) (lf 74772159954952) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1564815) (lf 136352529055788) (lf 8707809059874974351416) (lf 1564815)) (node (lf 138551150198940) (lf 1117005965339246636) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781927) (lf 891817740988891178) (lf 16577781927) (lf 16577781927)) (node (lf 3187075) (lf 846753701128798220) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2751668233) (lf 3473729) (lf 8117459186528457113620) (lf 2751668233)) (node (lf 1400875) (lf 6420223625954293252120) (lf 9003074068540780544074) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 1080977167783411788) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 111057050402890) (lf 1974385) (lf 1974385))) (node (node (lf 12013723795) (lf 3342691) (lf 8707755005684329529380) (lf 12013723795)) (node (lf 11289920813158002606098) (lf 981870486713892892) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 16577650839) (lf 738665112055087112) (lf 16577650839) (lf 16577650839)) (node (lf 16712130791) (lf 6125057697579801018376) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 783715955829489692) (lf 1062942977796210730) (lf 14698127515)) (node (lf 8120639513) (lf 8855256902879259574312) (lf 8120639513) (lf 8120639513)) (node (lf 1892581) (lf 1044940126843371540) (lf 1892581) (lf 1892581)) (node (lf 139105067180253) (lf 1062924286098538504) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88255274378863047984037892) (lf 1080971124630487086) (lf 909830484191166524) (lf 88255274378863047984037892)) (node (lf 6912860231) (lf 1135043453861691436) (lf 6912860231) (lf 6912860231)) (node (lf 136905372803301) (lf 909832140035276850) (lf 136905372803301) (lf 136905372803301)) (node (lf 3227925) (lf 9002902897670079692812) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 945832893065330700) (lf 155653)) (node (lf 15369281669) (lf 107214598144054) (lf 1062952873400860732) (lf 15369281669)) (node (lf 963883583311200390) (lf 7822257252446690033710) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9150666052579048063144) (lf 1044940128856637490) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11342520453) (lf 3195205) (lf 8560199058696801173524) (lf 11342520453)) (node (lf 90067113590792198824411146) (lf 819738698689380376) (lf 1062977062656868432) (lf 90067113590792198824411146)) (node (lf 113813011087502) (lf 1080980466318344268) (lf 113813011087502) (lf 113813011087502)) (node (lf 8657969261) (lf 1062960575552520266) (lf 8657969261) (lf 8657969261))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 1044925280483409956) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 783712102170083356) (lf 12550824083) (lf 12550824083)) (node (lf 2040023) (lf 860290892048072712) (lf 2040023) (lf 2040023)) (node (lf 16577781943) (lf 7305649318299359805448) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698373275) (lf 927848736091652124) (lf 846774591044419634) (lf 14698373275)) (node (lf 16711622839) (lf 1134999473396219944) (lf 16711622839) (lf 16711622839)) (node (lf 1925351) (lf 860278799299035172) (lf 1925351) (lf 1925351)) (node (lf 141304224653533) (lf 8707854069482969071624) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1335435) (lf 3227941) (lf 747678906567671828) (lf 1335435)) (node (lf 127005875314855) (lf 116561319460940) (lf 1044946171204288580) (lf 127005875314855)) (node (lf 1477237857751449608) (lf 8043744282121173909550) (lf 1477237857751449608) (lf 1477237857751449608)) (node (lf 16040943787) (lf 1098983324787834936) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624270987) (lf 3342667) (lf 9003056024455457079316) (lf 13624270987)) (node (lf 33538124898341) (lf 8855220865286147522584) (lf 33538124898341) (lf 33538124898341)) (node (lf 120410953392339) (lf 9150539936938691559502) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986896947) (lf 1062964973599031378) (lf 7986896947) (lf 7986896947))) (node (node (lf 7822122132367603810436) (lf 3342709) (lf 846767993974652966) (lf 7822122132367603810436)) (node (lf 12685090981) (lf 7896044218846057807900) (lf 12685090981) (lf 12685090981)) (node (lf 121510733373595) (lf 860268902083624972) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775456441) (lf 8707628889501600137224) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103914386186381) (lf 981891932425502760) (lf 8707908135768241799218) (lf 103914386186381)) (node (lf 103916399648939) (lf 1135002771930857516) (lf 103916399648939) (lf 103916399648939)) (node (lf 7315693637) (lf 990896932388569124) (lf 7315693637) (lf 7315693637)) (node (lf 1007711) (lf 6936714439023520940044) (lf 1007711) (lf 1007711)))) (node (node (node (lf 9463472261) (lf 3359023) (lf 8117369114535909539860) (lf 9463472261)) (node (lf 31338833174537) (lf 981901280086278228) (lf 1099005860212703300) (lf 31338833174537)) (node (lf 8634058124478159274122) (lf 1135007169977614390) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110016824881924623630434348) (lf 111057050353732) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 3154239499) (lf 3277139) (lf 8707664933691781955620) (lf 3154239499)) (node (lf 3154468903) (lf 1080947480969445400) (lf 3154468903) (lf 3154468903)) (node (lf 64327135158293) (lf 9298239993616737894484) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582389332) (lf 5460866824533992112136) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1253401) (lf 3539325) (lf 1098969576328790054) (lf 1253401)) (node (lf 1499191) (lf 8855401011470265925660) (lf 1499191) (lf 1499191)) (node (lf 51132995575837) (lf 945860934504169484) (lf 51132995575837) (lf 51132995575837)) (node (lf 8389615675) (lf 9002839845076273135624) (lf 8389615675) (lf 8389615675))) (node (node (lf 221207) (lf 116559171977260) (lf 891813886658396216) (lf 221207)) (node (lf 68723570860077) (lf 1135009369000722476) (lf 68723570860077) (lf 68723570860077)) (node (lf 7449927719) (lf 945860936248999974) (lf 7449927719) (lf 7449927719)) (node (lf 1056893) (lf 9002812825677532119052) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 9002857866071852417044) (lf 11208302727)) (node (lf 128104447402121) (lf 1135026965952036954) (lf 8707908146763358076998) (lf 128104447402121)) (node (lf 59929625468997) (lf 8043735281518988918842) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449731119) (lf 108858027147334) (lf 7449731119) (lf 7449731119))) (node (node (lf 1163400) (lf 3244381) (lf 891802890871013412) (lf 1163400)) (node (lf 385065) (lf 9150666008041444212760) (lf 385065) (lf 385065)) (node (lf 134705007206549) (lf 105015977697340) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980549861) (lf 6789068426640514777096) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416393353) (lf 954852741401444376) (lf 909820588183814186) (lf 12416393353)) (node (lf 9076653869361651925158) (lf 1134999473395957800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778319) (lf 105013293121556) (lf 778319) (lf 778319)) (node (lf 70926889558125) (lf 1098953083654275080) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 303139) (lf 878301994572759086) (lf 9003056044246666379320) (lf 303139)) (node (lf 1441222253529727008) (lf 1117009263874179116) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 62129454243881) (lf 990896932791222314) (lf 62129454243881) (lf 62129454243881)) (node (lf 3318163) (lf 9002857861673805905932) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 155659) (lf 3522841) (lf 9002956940865608237068) (lf 155659)) (node (lf 30239321546759) (lf 963877534855512118) (lf 9003056046445689634876) (lf 30239321546759)) (node (lf 5436399685) (lf 1080959575597350958) (lf 5436399685) (lf 5436399685)) (node (lf 1117024664621449384) (lf 1098976173398679602) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 1006739467) (lf 3342661) (lf 990873288056635412) (lf 1006739467)) (node (lf 102816082649227) (lf 954846689523761176) (lf 8707854110164899299410) (lf 102816082649227)) (node (lf 5436465229) (lf 1080981565829988428) (lf 5436465229) (lf 5436465229)) (node (lf 132507192107241) (lf 115461539381328) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182728842672787832836) (lf 3260781) (lf 8707908128071660404772) (lf 10182728842672787832836)) (node (lf 133602945163411) (lf 8855220867485170778140) (lf 133602945163411) (lf 133602945163411)) (node (lf 1745049) (lf 891817738707189768) (lf 1745049) (lf 1745049)) (node (lf 66528440393833) (lf 9002749773083725561864) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 33537051025429) (lf 1080971123422527516) (lf 97861904138290) (lf 33537051025429)) (node (lf 12416524441) (lf 8855419032465845207080) (lf 12416524441) (lf 12416524441)) (node (lf 1990891) (lf 828752497765449764) (lf 1990891) (lf 1990891)) (node (lf 139104664527037) (lf 9003074032256896827400) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 765693305077186580) (lf 7158066364012550996100)) (node (lf 8486322024707362447522) (lf 119859854393420) (lf 120952453726276) (lf 8486322024707362447522)) (node (lf 58829979623499) (lf 9150566940944269787182) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444023324234301610) (lf 891817742196850748) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155085) (lf 3440975) (lf 747687703466000420) (lf 1155085)) (node (lf 59926403964941) (lf 7600878297068635340824) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361344659) (lf 9150548944137946316878) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846332147) (lf 1044956072647655516) (lf 16846332147) (lf 16846332147))) (node (node (lf 5838675991) (lf 3424633) (lf 8707709970787567370278) (lf 5838675991)) (node (lf 16443187365) (lf 927827290380402716) (lf 16443187365) (lf 16443187365)) (node (lf 990912328639266970) (lf 860280996711710732) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 16712114409) (lf 801715505831755784) (lf 16712114409) (lf 16712114409))) (node (node (lf 121506572181645) (lf 95668450738220) (lf 7453331383668640809016) (lf 121506572181645)) (node (lf 138001260109995) (lf 954863182198259756) (lf 138001260109995) (lf 138001260109995)) (node (lf 6778560549) (lf 1098983323445657636) (lf 6778560549) (lf 6778560549)) (node (lf 2105591) (lf 8560027917512914272268) (lf 2105591) (lf 2105591)))) (node (node (node (lf 11074117765) (lf 3162419) (lf 6936804515414115024916) (lf 11074117765)) (node (lf 2751766537) (lf 1117009266760155220) (lf 8560199086184591867974) (lf 2751766537)) (node (lf 44535388921869) (lf 9298113876334496874550) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091621) (lf 115455096930372) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301985295) (lf 3359063) (lf 7453313358275015016484) (lf 5301985295)) (node (lf 61026049810471) (lf 7896134288639582126104) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 9150666042126304673878) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798484) (lf 6789032397843495747592) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10330320810210796666888) (lf 3441023) (lf 828755794488393770) (lf 10330320810210796666888)) (node (lf 11437233557518980268054) (lf 9298239962830412316700) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 12839352759550854397980) (lf 1044912086343999500) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 16980599003) (lf 846751502105542664) (lf 16980599003) (lf 16980599003))) (node (node (lf 778263) (lf 119859854393388) (lf 9002902921859335503928) (lf 778263)) (node (lf 8389107741) (lf 131948912148524) (lf 8389107741) (lf 8389107741)) (node (lf 16040927463) (lf 1098983323579875366) (lf 16040927463) (lf 16040927463)) (node (lf 17249050873) (lf 7453313345080875483148) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11208417415) (lf 3178813) (lf 945837291111743508) (lf 11208417415)) (node (lf 128105521160329) (lf 1135039060579942512) (lf 1044946171204337738) (lf 128105521160329)) (node (lf 100344827939109294114897932) (lf 9298122885732774887482) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194287) (lf 1044943978019749958) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570207763) (lf 3318163) (lf 990882084149559332) (lf 5570207763)) (node (lf 925737) (lf 783712100156801052) (lf 925737) (lf 925737)) (node (lf 12618104422856248672278) (lf 127556167467103) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023543) (lf 7453151213295266594824) (lf 2023543) (lf 2023543))) (node (node (lf 1946378251) (lf 1080953530968047640) (lf 1044928579018194986) (lf 1946378251)) (node (lf 1515577) (lf 7600842277067709333544) (lf 1515577) (lf 1515577)) (node (lf 876645) (lf 909832138022010900) (lf 876645) (lf 876645)) (node (lf 68726792364093) (lf 8560181037701221892104) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1351843) (lf 927848737299611694) (lf 103359462277180) (lf 1351843)) (node (lf 680003) (lf 1117010363385823276) (lf 680003) (lf 680003)) (node (lf 66528037642281) (lf 1098983323848310826) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178761) (lf 945832893065232396) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1204357) (lf 3490077) (lf 6789140490831622602772) (lf 1204357)) (node (lf 88858040197222780681601030) (lf 1135014320695902262) (lf 945864778902454340) (lf 88858040197222780681601030)) (node (lf 5436399625) (lf 8043708253324154880046) (lf 5436399625) (lf 5436399625)) (node (lf 7315742795) (lf 891817741928415288) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033287691) (lf 3457353) (lf 8117513229723985657876) (lf 5033287691)) (node (lf 1053944579064422562) (lf 1116976278525018136) (lf 9003056064037875679324) (lf 1053944579064422562)) (node (lf 1513271052884099148) (lf 1117012562409111628) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 132507124990184) (lf 127550328922192) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10537312403) (lf 3441009) (lf 9002812839971183280166) (lf 10537312403)) (node (lf 12416606357) (lf 819740899189112860) (lf 12416606357) (lf 12416606357)) (node (lf 1794139) (lf 945860934235734024) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515496) (lf 8707610875103090622472) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 51131384569877) (lf 107213658357800) (lf 891810588123512882) (lf 51131384569877)) (node (lf 1531963) (lf 837765192095219756) (lf 1531963) (lf 1531963)) (node (lf 1990819) (lf 891817740586237988) (lf 1990819) (lf 1990819)) (node (lf 9445872513900345131196) (lf 666609715228344332) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 2483101701) (lf 3309863) (lf 8117333085738890510356) (lf 2483101701)) (node (lf 1384489) (lf 138551552344140) (lf 990907372917112900) (lf 1384489)) (node (lf 99740291233316286277107722) (lf 837769591349788726) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 59930564993069) (lf 990896933999181884) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9887797121270128132100) (lf 3178833) (lf 6789167521225479897124) (lf 9887797121270128132100)) (node (lf 4094009357) (lf 9150404799263056248856) (lf 4094009357) (lf 4094009357)) (node (lf 8929206032956583854226) (lf 9150666037728258162766) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880243) (lf 1098999268176199772) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282175639) (lf 3539321) (lf 945847186716393510) (lf 12282175639)) (node (lf 16443220117) (lf 1116978477548535836) (lf 16443220117) (lf 16443220117)) (node (lf 1810525) (lf 105012756250636) (lf 1810525) (lf 1810525)) (node (lf 141303956185273) (lf 6936804508817045258248) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 990878240020267148) (lf 107214597963820) (lf 891813885987291192) (lf 990878240020267148)) (node (lf 9224227824150620029082) (lf 1116992771199516716) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16443613413) (lf 860288695038050342) (lf 16443613413) (lf 16443613413)) (node (lf 2056431) (lf 8707610877302113878028) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4764803079) (lf 3309875) (lf 7748461254658811691028) (lf 4764803079)) (node (lf 3825541129) (lf 1080981565829988387) (lf 1062958370958999622) (lf 3825541129)) (node (lf 59929625469003) (lf 8855419040162426601526) (lf 59929625469003) (lf 59929625469003)) (node (lf 138554573168874) (lf 127550328922180) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1695887) (lf 3490135) (lf 9002839860469435924516) (lf 1695887)) (node (lf 131403384971407) (lf 9298086838244058185752) (lf 131403384971407) (lf 131403384971407)) (node (lf 16443416787) (lf 9298276037806919712880) (lf 16443416787) (lf 16443416787)) (node (lf 139104664576213) (lf 7453115184498247565320) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10330428900450345582600) (lf 89620398571544) (lf 8707691958588081111082) (lf 10330428900450345582600)) (node (lf 11437512780695877238806) (lf 837761893560320040) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 139103053766813) (lf 1098955282677751820) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250203) (lf 9002857859474782650376) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564827) (lf 131954482479148) (lf 1044936275599687736) (lf 1564827)) (node (lf 16980091067) (lf 963883575726948396) (lf 16980091067) (lf 16980091067)) (node (lf 16040911047) (lf 860290894329774122) (lf 16040911047) (lf 16040911047)) (node (lf 2105593) (lf 846753700323491852) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1122313) (lf 3375425) (lf 1098959680724041748) (lf 1122313)) (node (lf 8560118005452542083208) (lf 8855139800492854706200) (lf 8707854105766852788298) (lf 8560118005452542083208)) (node (lf 61028331806791) (lf 954876376337989708) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911023) (lf 1098987173548294214) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403094675) (lf 3228003) (lf 891802891542118436) (lf 10403094675)) (node (lf 63225878470707) (lf 927827290380140572) (lf 63225878470707) (lf 63225878470707)) (node (lf 14430134423) (lf 860268901815189512) (lf 14430134423) (lf 14430134423)) (node (lf 7986798647) (lf 8559955857719852957704) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361555) (lf 878294296783290396) (lf 8707755008982864412714) (lf 10537361555)) (node (lf 66524279136281) (lf 9150368779262130241576) (lf 66524279136281) (lf 66524279136281)) (node (lf 942183) (lf 945860935041040404) (lf 942183) (lf 942183)) (node (lf 114852675792886373586534460) (lf 8707773004689676255240) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1351717) (lf 963877534318641198) (lf 891816085681651772) (lf 1351717)) (node (lf 5704884293) (lf 1135026961187029036) (lf 5704884293) (lf 5704884293)) (node (lf 136905372803303) (lf 105015306387506) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293453) (lf 1098955282677530636) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 8117306064141126238228) (lf 1204359)) (node (lf 100617059377319) (lf 1080971125435793466) (lf 1098987168514752580) (lf 100617059377319)) (node (lf 7046995977) (lf 8043735274921919152174) (lf 7046995977) (lf 7046995977)) (node (lf 16846266603) (lf 945860937456959544) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403029131) (lf 3195211) (lf 8560280123490093989908) (lf 10403029131)) (node (lf 3020251173) (lf 7600842268271616311320) (lf 3020251173) (lf 3020251173)) (node (lf 102157552558725185994768402) (lf 1135043453861691468) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1990771) (lf 134148203995216) (lf 1990771) (lf 1990771))) (node (node (lf 14295441557) (lf 3178869) (lf 828753596270444582) (lf 14295441557)) (node (lf 16443220147) (lf 9150404801462079504412) (lf 16443220147) (lf 16443220147)) (node (lf 121510733439179) (lf 1044909887320743944) (lf 121510733439179) (lf 121510733439179)) (node (lf 13872528070710125199416) (lf 7305676339897124077576) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 85837127663780156267462668) (lf 107213658619944) (lf 1044932977064804402) (lf 85837127663780156267462668)) (node (lf 67623924949035) (lf 963865983540641836) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852597349) (lf 105014366961700) (lf 7852597349) (lf 7852597349)) (node (lf 9445872510601273245884) (lf 8707529812508821061644) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 7305712375291212873748) (lf 4630618117)) (node (lf 57727112241189) (lf 1080977173353726030) (lf 1044956066809086020) (lf 57727112241189)) (node (lf 1053962173398212802) (lf 954863182198439990) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 68726792233005) (lf 1098983325056270396) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10537246859) (lf 3342673) (lf 765702101975515172) (lf 10537246859)) (node (lf 59927477723173) (lf 927825091357147160) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327672045651) (lf 8855401042256591503444) (lf 64327672045651) (lf 64327672045651)) (node (lf 9224480056519836713138) (lf 1099005865245966440) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 3391869) (lf 8560199068592405823526) (lf 12282159239)) (node (lf 1098981675520901268) (lf 8043708243428550230044) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 68725718605901) (lf 909832137485139980) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056315) (lf 828737103596027912) (lf 2056315) (lf 2056315))) (node (node (lf 270363) (lf 13086851116) (lf 990893079265837112) (lf 270363)) (node (lf 4094124077) (lf 954865381221548076) (lf 4094124077) (lf 4094124077)) (node (lf 1892455) (lf 891817740720455718) (lf 1892455) (lf 1892455)) (node (lf 1958079) (lf 765688907835981836) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4765048839) (lf 3506487) (lf 9002839851673342902292) (lf 4765048839)) (node (lf 92919941079177) (lf 1135024766928781398) (lf 9002956972751445442630) (lf 92919941079177)) (node (lf 44535388872717) (lf 1080966172667117626) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211051) (lf 134148203995204) (lf 7584211051) (lf 7584211051))) (node (node (lf 9597722761) (lf 3440987) (lf 846766895268331556) (lf 9597722761)) (node (lf 1071961176664260750) (lf 8043744270026546003992) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319253) (lf 105014367084580) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980582645) (lf 8559919828922833928200) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416393367) (lf 878301993096364056) (lf 8560136020396645777450) (lf 12416393367)) (node (lf 135802102669479) (lf 963862685005742120) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103053717661) (lf 860280997248581652) (lf 139103053717661) (lf 139103053717661)) (node (lf 2072701) (lf 945830694041976840) (lf 2072701) (lf 2072701))) (node (node (lf 104463940632718) (lf 138549404860460) (lf 9002956965054864048184) (lf 104463940632718)) (node (lf 1564859) (lf 1135020364117164076) (lf 1564859) (lf 1564859)) (node (lf 15503777959) (lf 909832139498405930) (lf 15503777959) (lf 15503777959)) (node (lf 3219847) (lf 7748479264659274694668) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740061028098481635332) (lf 3506497) (lf 8560181044298291658772) (lf 9740061028098481635332)) (node (lf 32438747504683) (lf 6715371531134182948888) (lf 1062964968028782672) (lf 32438747504683)) (node (lf 131405532717255) (lf 1117005965339246668) (lf 131405532717255) (lf 131405532717255)) (node (lf 7584211053) (lf 945866985240674378) (lf 7584211053) (lf 7584211053))) (node (node (lf 14161207443) (lf 3457383) (lf 9002902910864219226148) (lf 14161207443)) (node (lf 11289920815357025861650) (lf 1080949679992438812) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1108003719927611542) (lf 860278797419986952) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16712130743) (lf 6272631650169745866760) (lf 16712130743) (lf 16712130743))) (node (node (lf 12550627475) (lf 878297595318222876) (lf 1098971775352045610) (lf 12550627475)) (node (lf 66524279021593) (lf 9150404808059149271080) (lf 66524279021593) (lf 66524279021593)) (node (lf 1925349) (lf 1044916484390510612) (lf 1925349) (lf 1925349)) (node (lf 139105067180221) (lf 1098953083654373384) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10773348921001831055364) (lf 1116988376039227438) (lf 7748542341442337062972) (lf 10773348921001831055364)) (node (lf 5302181895) (lf 819750794793762862) (lf 5302181895) (lf 5302181895)) (node (lf 132506789388457) (lf 105015306485810) (lf 132506789388457) (lf 132506789388457)) (node (lf 3277077) (lf 909804095912099852) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 286725) (lf 3424537) (lf 1044912086343876620) (lf 286725)) (node (lf 1026913085091496068) (lf 927848737836482614) (lf 9002956967253887303740) (lf 1026913085091496068)) (node (lf 1035941177349128326) (lf 9150422825756193669166) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080992019110461608) (lf 1044932977064927282) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11342651529) (lf 3227973) (lf 8707773011286746021908) (lf 11342651529)) (node (lf 90068884532267570048622626) (lf 837753097467297816) (lf 1099005860212703312) (lf 90068884532267570048622626)) (node (lf 130855776895118) (lf 1117009263874179148) (lf 130855776895118) (lf 130855776895118)) (node (lf 7584194641) (lf 1062960569982378058) (lf 7584194641) (lf 7584194641))) (node (node (lf 1220629) (lf 3342697) (lf 1062939679261327396) (lf 1220629)) (node (lf 16308986035) (lf 7600842270470639566876) (lf 16308986035) (lf 16308986035)) (node (lf 1761433) (lf 846751503112175624) (lf 1761433) (lf 1761433)) (node (lf 16577650871) (lf 738665111048454152) (lf 16577650871) (lf 16577650871))) (node (node (lf 8043618171440365453450) (lf 954870333855924252) (lf 8560136024794692288562) (lf 8043618171440365453450)) (node (lf 101717107875993) (lf 8855364989270316662824) (lf 101717107875993) (lf 101717107875993)) (node (lf 1990887) (lf 860280998322323492) (lf 1990887) (lf 1990887)) (node (lf 141304224653501) (lf 9003001974662858768392) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1597579) (lf 3260709) (lf 7748380189865518874644) (lf 1597579)) (node (lf 100617059360903) (lf 117658683621452) (lf 1062960569982206020) (lf 100617059360903)) (node (lf 1477237857751433224) (lf 8855401021365870575662) (lf 1477237857751433224) (lf 1477237857751433224)) (node (lf 16846250187) (lf 1098979471933562936) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476885643) (lf 3490125) (lf 6789149506826970382372) (lf 11476885643)) (node (lf 24741897609229) (lf 9150368770466037219352) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605361361107) (lf 9298113889528636407886) (lf 133605361361107) (lf 133605361361107)) (node (lf 8255332403) (lf 1062964968028889170) (lf 8255332403) (lf 8255332403))) (node (node (lf 1237015) (lf 3252619) (lf 7305757421183091310630) (lf 1237015)) (node (lf 12685090965) (lf 8855274910680699322396) (lf 12685090965) (lf 12685090965)) (node (lf 138003542139035) (lf 860277698176778252) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130745) (lf 9002776794681489833992) (lf 16712130745) (lf 16712130745))) (node (node (lf 121506572230797) (lf 1080971124227833896) (lf 9003056040948131495986) (lf 121506572230797)) (node (lf 138001394393267) (lf 837769590141796396) (lf 138001394393267) (lf 138001394393267)) (node (lf 7315693605) (lf 1044940127917113380) (lf 7315693605) (lf 7315693605)) (node (lf 974943) (lf 738667309266403340) (lf 974943) (lf 974943)))) (node (node (node (lf 10000343173) (lf 3178801) (lf 8560090972305744085012) (lf 10000343173)) (node (lf 57728185999399) (lf 1080980466318344227) (lf 1099008059235991620) (lf 57728185999399)) (node (lf 44535388921925) (lf 7896134305132256542774) (lf 44535388921925) (lf 44535388921925)) (node (lf 110016824868412175078228012) (lf 12818448452) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 5301723147) (lf 3293523) (lf 6936804524210208047140) (lf 5301723147)) (node (lf 7449468971) (lf 1116976278525280280) (lf 7449468971) (lf 7449468971)) (node (lf 64327672045637) (lf 8855419057754612645974) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250681444) (lf 6051162634893771505672) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13745439023113) (lf 3359103) (lf 9002956955159259398182) (lf 13745439023113)) (node (lf 31339772796967) (lf 9298122869240100470812) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 945832893937762316) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255135803) (lf 846751501300236296) (lf 8255135803) (lf 8255135803))) (node (node (lf 221199) (lf 116561319460908) (lf 7748524324844804292664) (lf 221199)) (node (lf 68723570860061) (lf 113254932774956) (lf 68723570860061) (lf 68723570860061)) (node (lf 7986798631) (lf 990896932522786854) (lf 7986798631) (lf 7986798631)) (node (lf 8658034801) (lf 6936804511016068513804) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355786375) (lf 3440955) (lf 891794094777991188) (lf 13355786375)) (node (lf 101716168319113) (lf 1117024662070427760) (lf 9003056051943247773766) (lf 101716168319113)) (node (lf 51132458639373) (lf 9150539925943575281722) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194347) (lf 945864786217418822) (lf 16175194347) (lf 16175194347))) (node (node (lf 1147016) (lf 3277149) (lf 909817289648930852) (lf 1147016)) (node (lf 925743) (lf 9298239960631389061144) (lf 925743) (lf 925743)) (node (lf 1098999269653364884) (lf 12818571332) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549845) (lf 6936642379230459625480) (lf 16980549845) (lf 16980549845))) (node (node (lf 828746454143238280) (lf 954870333587488792) (lf 93463857627178) (lf 828746454143238280)) (node (lf 9076653869361651925142) (lf 6715398561528040243240) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2105565) (lf 81370236354580) (lf 2105565) (lf 2105565)) (node (lf 68727329366109) (lf 7453376393276635529224) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 319523) (lf 837765199141748782) (lf 9003074058645175894072) (lf 319523)) (node (lf 565315) (lf 1135023662652096556) (lf 565315) (lf 565315)) (node (lf 8121032807) (lf 1044940128319766570) (lf 8121032807) (lf 8121032807)) (node (lf 3326211) (lf 891789696731480076) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375389) (lf 8707908114877520871436) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 981891933365026870) (lf 9003074060844199149628) (lf 56628540153895)) (node (lf 7047012421) (lf 1116988373153185838) (lf 7047012421) (lf 7047012421)) (node (lf 1925227) (lf 860290895269298232) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3162439) (lf 1044916484390387732) (lf 2885787659)) (node (lf 129205167055019) (lf 963853888912719896) (lf 9003002015344788996178) (lf 129205167055019)) (node (lf 62127843434573) (lf 1117010363385823308) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347177) (lf 115455096930384) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10182981044251920580612) (lf 3309933) (lf 9003056033251550101540) (lf 10182981044251920580612)) (node (lf 8929061901273685835922) (lf 9150368772665060474908) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16711852185) (lf 891787499385962504) (lf 16711852185) (lf 16711852185)) (node (lf 66528440393785) (lf 6789149491433807593480) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 33537319477269) (lf 1116999920441557020) (lf 1044932977064706098) (lf 33537319477269)) (node (lf 16711622825) (lf 9150666016837537234984) (lf 16711622825) (lf 16711622825)) (node (lf 1925315) (lf 860290893927120932) (lf 1925315) (lf 1925315)) (node (lf 139104664395965) (lf 6272559594774731063308) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1089541) (lf 3211559) (lf 7453250299084138692628) (lf 1089541)) (node (lf 8486285992611741450374) (lf 131954482479180) (lf 127550328799300) (lf 8486285992611741450374)) (node (lf 99740291233317385855918146) (lf 9150666020136072118318) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1941613) (lf 105015977574460) (lf 1941613) (lf 1941613))) (node (node (lf 42333143932939) (lf 3457359) (lf 8560036937906308562980) (lf 42333143932939)) (node (lf 4094009381) (lf 7822239225953552613400) (lf 4094009381) (lf 4094009381)) (node (lf 8929206034056162730178) (lf 9298122896727891165262) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16443662547) (lf 1044956066809110620) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838921751) (lf 3449251) (lf 9002857875967457067046) (lf 5838921751)) (node (lf 16443187349) (lf 954848888547278876) (lf 16443187349) (lf 16443187349)) (node (lf 1126020867820241050) (lf 860285394758287372) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 136905641238713) (lf 8560090965708674318344) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 121508719730837) (lf 95662008287276) (lf 846777890384609336) (lf 121508719730837)) (node (lf 138001260109979) (lf 963870381587218476) (lf 138001260109979) (lf 138001260109979)) (node (lf 15906709733) (lf 1098968476817285156) (lf 15906709733) (lf 15906709733)) (node (lf 2105583) (lf 8707601870102859120652) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074183301) (lf 3195187) (lf 828743699860488212) (lf 11074183301)) (node (lf 7046766629) (lf 1117009268907638868) (lf 9002920943954426413126) (lf 7046766629)) (node (lf 51132458688581) (lf 8043744286519220420662) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135039063399416036) (lf 120959097602116) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171595) (lf 3408215) (lf 828752496758816804) (lf 1171595)) (node (lf 11142328842320922066958) (lf 8043708241229526974488) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12544308438262509879316) (lf 9298239994716249522262) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13724936103172250566740) (lf 6936606350433440595976) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10330428900450345598996) (lf 3506559) (lf 7305739408983605051434) (lf 10330428900450345598996)) (node (lf 11437512781245968695334) (lf 9298275991627431346204) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14832853205) (lf 1062954524816015372) (lf 14832853205) (lf 14832853205)) (node (lf 16980598971) (lf 8117414143935113560072) (lf 16980598971) (lf 16980598971))) (node (node (lf 10551960966120767406094) (lf 131948911886371) (lf 909828285167910968) (lf 10551960966120767406094)) (node (lf 68723570745373) (lf 136347495530540) (lf 68723570745373) (lf 68723570745373)) (node (lf 16577798375) (lf 1098969576328912934) (lf 16577798375) (lf 16577798375)) (node (lf 17249050865) (lf 828739302619283468) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13355901063) (lf 3244349) (lf 990873288056537108) (lf 13355901063)) (node (lf 828755251310133384) (lf 1135043458626453624) (lf 1062960569982255178) (lf 828755251310133384)) (node (lf 1695823) (lf 8855419042361449857082) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 1044943972181205062) (lf 16040943823) (lf 16040943823))) (node (node (lf 3422740499) (lf 3514795) (lf 1044925280483311652) (lf 3422740499)) (node (lf 1369155862459154472) (lf 819740897712635932) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 12618104422856248573974) (lf 129755190755423) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147495) (lf 666607517010395144) (lf 8121147495) (lf 8121147495))) (node (node (lf 3959660571) (lf 1080971123154092056) (lf 1062942977796112426) (lf 3959660571)) (node (lf 3825655849) (lf 7822203205952626606120) (lf 3825655849) (lf 3825655849)) (node (lf 942181) (lf 909808494965243924) (lf 942181) (lf 942181)) (node (lf 114852675792889672658419804) (lf 8707754990291166740488) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1368227) (lf 954858789453594670) (lf 1044938474622844988) (lf 1368227)) (node (lf 1630403) (lf 1135024762163740716) (lf 1630403) (lf 1630403)) (node (lf 7584161833) (lf 1098971775352168490) (lf 7584161833) (lf 7584161833)) (node (lf 3293449) (lf 990868890010025996) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335429) (lf 3522845) (lf 738671707312914452) (lf 1335429)) (node (lf 88859811120685952419553314) (lf 107214866579514) (lf 990900775847247940) (lf 88859811120685952419553314)) (node (lf 7047012361) (lf 8855364992568851546158) (lf 7047012361) (lf 7047012361)) (node (lf 7315742763) (lf 909832140437930040) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885902347) (lf 3490121) (lf 8560235087493820203028) (lf 2885902347)) (node (lf 1053937981793255562) (lf 1134990677302935576) (lf 9003074078436385194076) (lf 1053937981793255562)) (node (lf 1728595) (lf 1135026961187029068) (lf 1728595) (lf 1728595)) (node (lf 140753663541484) (lf 129755190755408) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14295408787) (lf 3457393) (lf 6936804525309719674918) (lf 14295408787)) (node (lf 16443187379) (lf 7822239228152575868956) (lf 16443187379) (lf 16443187379)) (node (lf 51133398278219) (lf 945830694914506760) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259515448) (lf 6789167505832317108232) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 51131384569869) (lf 878297596123529256) (lf 8707755013380910923826) (lf 51131384569869)) (node (lf 33539064487979) (lf 95662612267052) (lf 33539064487979) (lf 33539064487979)) (node (lf 8929278100447367282850) (lf 891802892548751396) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513900345000124) (lf 7453151215494289850380) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 8560054943508725055508) (lf 4630585349)) (node (lf 2751782949) (lf 954876383787122766) (lf 1044950569250865220) (lf 2751782949)) (node (lf 99740291233317385788735498) (lf 7822257256844736544822) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 68727060930637) (lf 1044940129527726140) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797121271134789642) (lf 3211601) (lf 6936741473815424745508) (lf 9887797121271134789642)) (node (lf 7315365933) (lf 8043618169236979400728) (lf 7315365933) (lf 7315365933)) (node (lf 8929206034056095482002) (lf 9298239990318203011150) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 1098999263142862940) (lf 16846315731) (lf 16846315731))) (node (node (lf 14429659287) (lf 3187075) (lf 1062940778772856870) (lf 14429659287)) (node (lf 16443023509) (lf 1134992876326453276) (lf 16443023509) (lf 16443023509)) (node (lf 51133398294605) (lf 76972189843468) (lf 51133398294605) (lf 51133398294605)) (node (lf 17249018041) (lf 828737102790721544) (lf 17249018041) (lf 17249018041))) (node (node (lf 990895282651873428) (lf 102265520603180) (lf 909828284765208632) (lf 990895282651873428)) (node (lf 9224227824150619963546) (lf 1135007169977434156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15906676901) (lf 860290894061338662) (lf 15906676901) (lf 15906676901)) (node (lf 2056383) (lf 6936741460621285212172) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2617368583) (lf 3326259) (lf 8117396136133673811988) (lf 2617368583)) (node (lf 7046897705) (lf 1080981565829988419) (lf 1098987168514834502) (lf 7046897705)) (node (lf 59928551710733) (lf 9150666024534118629430) (lf 59928551710733) (lf 59928551710733)) (node (lf 138554371817700) (lf 129755190755396) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 11745222795) (lf 3539287) (lf 846766894463025188) (lf 11745222795)) (node (lf 131403384938639) (lf 8043735262827291246616) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916693) (lf 105012488036360) (lf 14295916693) (lf 14295916693)) (node (lf 16980549875) (lf 630578719991365640) (lf 16980549875) (lf 16980549875))) (node (node (lf 10268893333) (lf 83567380365336) (lf 846770192997908522) (lf 10268893333)) (node (lf 101717107957927) (lf 92364077367336) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980353237) (lf 860277698713649172) (lf 16980353237) (lf 16980353237)) (node (lf 16846250171) (lf 891787497708224520) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237135) (lf 136347495268387) (lf 1062950674377605176) (lf 1237135)) (node (lf 139100906021021) (lf 981897974504865836) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911015) (lf 105014769516586) (lf 16040911015) (lf 16040911015)) (node (lf 2105585) (lf 7305757406889440149516) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1677795335) (lf 3408193) (lf 891794095449096212) (lf 1677795335)) (node (lf 1044936279962468488) (lf 9297861658262689251352) (lf 9003002010946742485066) (lf 1044936279962468488)) (node (lf 100949364644900102929465414) (lf 963883575726948428) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040714415) (lf 1098987168514957382) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013707411) (lf 3260771) (lf 7748524313849688014884) (lf 12013707411)) (node (lf 11289668611578869858322) (lf 954848888547016732) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16577650887) (lf 666607518017028104) (lf 16577650887) (lf 16577650887)) (node (lf 7986667575) (lf 8707529810309797806088) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361547) (lf 89620667007004) (lf 990885382684540970) (lf 10537361547)) (node (lf 3825541145) (lf 9297942731852075089960) (lf 3825541145) (lf 3825541145)) (node (lf 942187) (lf 945837291984273428) (lf 942187) (lf 942187)) (node (lf 139105067245805) (lf 9002920909869565952008) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10773096719422698307588) (lf 981891932828155950) (lf 8560181066288524214332) (lf 10773096719422698307588)) (node (lf 97926681115943859833552900) (lf 1117024657037197356) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132506789404841) (lf 97862910771250) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326221) (lf 8560181039900245147660) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 8707601874500905631764) (lf 1335431)) (node (lf 96218610196615) (lf 1135014320964337722) (lf 111056043720772) (lf 96218610196615)) (node (lf 7047094281) (lf 8855392014166615818286) (lf 7047094281) (lf 7047094281)) (node (lf 15906726091) (lf 990896933730746424) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476770955) (lf 3244363) (lf 8707854076080038838292) (lf 11476770955)) (node (lf 4094009387) (lf 7822203197156533583896) (lf 4094009387) (lf 4094009387)) (node (lf 102158438002440724053245970) (lf 7896161339924160348238) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255348851) (lf 990907379560972370) (lf 8255348851) (lf 8255348851))) (node (node (lf 10537312389) (lf 3228021) (lf 8560118003799113007142) (lf 10537312389)) (node (lf 12013838485) (lf 837755297698627612) (lf 12013838485) (lf 12013838485)) (node (lf 138003542139091) (lf 1062924286098661384) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554793) (lf 7453250292487068925960) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 85837127663781805736230924) (lf 927848736896958504) (lf 1098976173398556722) (lf 85837127663781805736230924)) (node (lf 11584825526706189451290) (lf 981880382318559276) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 7047258181) (lf 90166329475108) (lf 7047258181) (lf 7047258181)) (node (lf 1056887) (lf 9002677717688710758412) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2483200005) (lf 3260715) (lf 7453286327881157722132) (lf 2483200005)) (node (lf 3825541159) (lf 1117005970372755534) (lf 1062970465587003460) (lf 3825541159)) (node (lf 981897982089117834) (lf 963870381587398710) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 110016824881924623630630988) (lf 108864469516356) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10537246853) (lf 3162451) (lf 8560054952304818077732) (lf 10537246853)) (node (lf 59926403915789) (lf 954846689524023320) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995624981) (lf 8855419056655101018196) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 1099005860212703327) (lf 2007157) (lf 2007157))) (node (node (lf 14429642887) (lf 3416479) (lf 8707773021182350671910) (lf 14429642887)) (node (lf 1098979476094877844) (lf 8855364982673246896156) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 51133398229021) (lf 909804096918732812) (lf 51133398229021) (lf 51133398229021)) (node (lf 8389615731) (lf 7748461248061741924360) (lf 8389615731) (lf 8389615731))) (node (node (lf 270359) (lf 113260637044780) (lf 1044936275599589432) (lf 270359)) (node (lf 4094124061) (lf 981886979388424236) (lf 4094124061) (lf 4094124061)) (node (lf 7986815079) (lf 909832139229970470) (lf 7986815079) (lf 7986815079)) (node (lf 1153058960071049406) (lf 8560054939110678544396) (lf 1153058960071049406) (lf 1153058960071049406)))) (node (node (node (lf 79187223900077411688054791) (lf 3522871) (lf 846758098370002964) (lf 79187223900077411688054791)) (node (lf 128104447402149) (lf 1080983768276009050) (lf 8560280150977884684358) (lf 128104447402149)) (node (lf 59929625501773) (lf 1116994970222952506) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584211047) (lf 909835989198389318) (lf 7584211047) (lf 7584211047))) (node (node (lf 9530605704) (lf 3490139) (lf 8560136017098110894116) (lf 9530605704)) (node (lf 1071961176664227982) (lf 8855401009271242670104) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443482325) (lf 105014501302310) (lf 16443482325) (lf 16443482325)) (node (lf 16712114405) (lf 8707493781512778776584) (lf 16712114405) (lf 16712114405))) (node (node (lf 101715094446217) (lf 89620398833688) (lf 8707709972986590625834) (lf 101715094446217)) (node (lf 100617327796375) (lf 981877083783659560) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135028616763703452) (lf 860285395295158292) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727732084845) (lf 990866690986770440) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 2214830105) (lf 138546787147820) (lf 8707854095871248138296) (lf 2214830105)) (node (lf 1564855) (lf 963886874261880876) (lf 1564855) (lf 1564855)) (node (lf 9076870068535266164902) (lf 105014769614890) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260675) (lf 8117414146134136815628) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10268778631) (lf 3522881) (lf 909808493958610964) (lf 10268778631)) (node (lf 32438613270539) (lf 8855193843688383250456) (lf 1098993765584617552) (lf 32438613270539)) (node (lf 113813078204559) (lf 1135020364117164108) (lf 113813078204559) (lf 113813078204559)) (node (lf 70926084186217) (lf 945866978798223434) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013756563) (lf 3178857) (lf 8117477209723059650596) (lf 12013756563)) (node (lf 12550856883) (lf 1116978477548273692) (lf 12550856883) (lf 12550856883)) (node (lf 1761493) (lf 860280996443275272) (lf 1761493) (lf 1761493)) (node (lf 16577880279) (lf 6789140484234552836104) (lf 16577880279) (lf 16577880279))) (node (node (lf 14698111123) (lf 878301993364799516) (lf 8707908131370195288106) (lf 14698111123)) (node (lf 11511308765289750265880) (lf 7822257249148155150376) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1990885) (lf 1062954525352886292) (lf 1990885) (lf 1990885)) (node (lf 139105067049149) (lf 8117513223126915891208) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10773348923200854310916) (lf 1116999921649516590) (lf 8560199080687033729084) (lf 10773348923200854310916)) (node (lf 98531217821735768159698950) (lf 7822239238048180518958) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835899561) (lf 97862910869554) (lf 136904835899561) (lf 136904835899561)) (node (lf 3293461) (lf 7748542315054057996300) (lf 3293461) (lf 3293461)))))))
set_option maxRecDepth 524288 in
private def p38811 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfbc202444187e21102221c3f1088512d61f984b4a5570fc49555135871644d29edc5b726a14e160f89384a5fb0f7c97e464983de19229ecc66d0d314f5e17d935f02214f56072806980d208ba403c92f100d4f4e42e88d591de235242dc92f10b54f4603481dca79f19b434950299116248a813d02720514f363ff8922a797176c2e9873aa793192c326859685af1efc16b81dca78f07cc3a78749061d4f1606c80d700594f0e2c48021045d44d61ef86fd026a0d9a259c3f30965409e9e19027099a44d29e1c4c5098240929e0c3e101a64b9a9dfc1ed00924e842bd8206a77b07b42e99357002208c29ddc1e1077e05bc0cc53b9898a48d291bc4cd098a48da9dbc183276b033c0ee53b38b5e182240bc881102d4ec60b98747093214629d7c74f0765481e2e98608a3e719a433385969e9f0f7c09a8362925b24bc4964a7d86f20dec1b98a7c9de70de41bd89529db73d3c76d8195032e3b1276dcef303223b6a7a7cee71d9e064c7a74ab5a1424904261928e89671aec2594a81956a2a028a3d3a916520ef457f5029a052451c2619138a0cb419490384c323e512ce08184b2a75b2aec1de8a94935326a41bb8970a7570fc43158596a7530f241df8bc2876b0f741da4b7d83a2059a421c87310852ad61bb837116f92a0655a836f15014e9e07c84b4a74b4e7c9d053a3861e00b41468181076d4e860328230a73f176c2eb87be85f707ac17d539d87e603e4259539b8e9e0ed29cccb35077e317a99ac7cf26694e5e1f984b28fdf23b43f75395933e0ddc4b1539386ee25829c8c04702c202229c7c13d01114e361f785d1080d3fee7fd900308e2402a9c5d21d245211c4919538983de174c11643b787ba0eda9c3c17903714e1631580ab05310b7e1f082de9f833f047db82a31fc53f0615b829f1f814ac615a92b0a7070b6c9c0c6750ce2165a9bfc1e9011e0a2a9bec1ed04b60d9c11947e587d618643f29378a6f700f49bb537983d2026414553778b4a0fda445c8ed11151ffe47687fea6eb2234400c87310013dfe7bf8f8709823d7a9b9c5850b0e1d6a95cc5dd25714dc62d785d326954dbe06a8486a6db034c071536b8f8a0f92994c5a3006a4ca29b4c5a30ed2191a9b3c5a70c2e07a4047931305124d9696b8820a6c716cc2d790f0a6c31a1c7ad535f909a1fe239ad34b0f9a1efa392c7250e6a1efa9aec0990511213649b884ca6b703540704251a6b6094412290aaa6b7446411d90c8a6b34d642d585a7248d4d6687885a321e54d5e2d98206a6ab0fbc03580db08150c3601692c3061a0d9a9a9c5b326a30134103534f814210fa9a6c659005a05d40ee484592922112408c93f10214d2e3a587490b2d4d2606980e4a68f188c33c420783da081a117c1ef045d4d060508440a57307bc95c4ffd9ffa48c49a0921e9ffb3ff4229845120113ff693784691ff94d163138441087a00943a88596a68705c428d534188ae11447f552db81b64b6a99fc0a108854cf63a884a70a5d4cee025933981e600b299bc3dd0eae4cd633387bea6670f743ac87bea663034c06f53178af24c5c323532f899a03ac088532d8b4207f2995c66d0d2d4ca60f282bd03fd4c9e0f2882103f94c963a787bea64706c406053219216209298fc8cd1292200a018c03108c602d298ec7910ca94c6e3c883daa63315e498bc909126e23c298ac76709961b32989c1e500760afc0ff53118c2a190a987c18902214c360f282a503fd4c2e30b82ad0c854c2606e80f2a60f018c030930587520772981c8871217249c48553018ed21b3297fc18902491f863f089210d994bf6383814106cd226e44d893711054bee2d48041099a0fda97cc68f0d1a1efa97bc4c501da044297ac5ab03fd4bce08892f1904e1ff648987fc8e3f1c7c39487bea5df04b437892ed82a61c6c975c80b11de24ca974c66b0d2d4b9e33682dea5cb04ac37983530e3621644a48928a5c71d342974ec79d8e0acc1588ede9d8f3b1c15c8f0aa5c3180c96fc7230e661efa96ec0a10c3e110424487af0f6a1a343cb864e8d370fc496e46498ba6098c1ad806d04611916324856d0c891a5634a87af0d354b7631580ab08814b3e9679065065a4132967c333064a4172003c3330632412a002c007000a4b3a079c0f501e6077296dc677090d1e761f0867705bd0b761f082dc8f371e6c3d5879ca59f1a8c17d4837826a0e0c0b347e98fd220da41cd2cf1071223e49b889a8fb71f6c44752d9826a077296bc93710714b5609b81dc90c31fa443049018c2e18548b248c58fc223123eec7dd1201214e3f08852905f20bc49c884e8fcb10cc3f28840a5a7191c968c89b259f24dc48452cd927220ba965c5b30b6e490a451c5b121e50b661f082d88fcb1f9445152c9905e24e441d482d926e20b2963c851107b249c41e52c5817e06d232cc13b027e00b232ac6590afa1952961c13d027200b2960c133026200b295fc74d257b05ec29752bb8d2e16bc34c52b980e208c295bc863129224ea95ac081010a00b2959c2b305620a747e04fb1a2220ae47d852b185720a848af52af8d121a1c8f152ad83a206e2955c17702f6110a954d2a923a611a48db52a988ae114c8e052a7898e12ec8ee41fb83ca07ea952ca2d093228a2951c7b10f5605e41da52a18d0e1a24905529f93d60b9c517529d8f624a6e034806d03b9) (ReplayFast.packedGroup 6 0x529e54b86371525528ea51863b15cd52960938152a94718f431c8ac4a943011c092549f8026006c044549d8022006c060549b87ba05e40ee54998aa615a2a4bc179076d52563d587530eae4aec2cb545b852e19bca2d54938cee036c2445473825e51caa48c09f291f188414b548d852e522e051860d813e038a305c60b0af61832a44c053043551de33b9476a90f18a414c54858e861dcaa41c15310162172a33d4670331520609c8362a8ff0b6414692c286130c249e2547d90be1ea225bc4b709cd51ee9e282dea8f30fcc1f8852ca8ef036c16f547582f206daa39c6f706a150a6a1488aca8e304b4a37c819116551b60bf81dca8d71eac3d7853128d3074c2435467902a21a2a01c16f0e8a500c0cd47eb900e1faaa32c9450ee1518610e82db05b21ee4a305463843a0b7ca30c1d706d14d7606d935ca8870f74a21545f808e018c016545d83a60392a2dc62b090d51660bd85530371515e40a887ca7e71f449f95455844e0c24016545380ca00b2a28c17502ee4ad2a27c0bf269950d60b79434a89b05d40bb802ca89705f40ee5435878e50d2455c8db115551263fb8910a88f1bfc3df54458852199423c54438ea60ed435ac6b50f7d51063ee8822a87f00f405c543d8e9a15443cc543b82de0efc0cd54398f6a0edaa1bc16f286b1d141d154338fae15a2a18c621052950be1fa921ea85b0ac47de542b922621daa14c8d109dd509e16c82df0ce20a62a12c07501c9508e415888ca8430fd4a0fc429243d50760eb8166a8371d1c214851aa8330f949be8152a82f4b0c1b45415819a11eaa09c7590a655046085814ea81f1bdca06c12f09dd502e04380dea81304d41b3540781a20392a02c0e3019e11047fe49438c6e1f0c2a481710e8610a43b989430a35500e3b98945902e2512a00c0d501c94ffe15f8fbca7fb05cc28d53fb826a0da29fcc065045d4fde2e9822ea7eb04b40a953f38ab615a29f8c66b01aa1a6495d934509114fbe262922aa7db177420453eb83a603829f4c1710a824f9e3a1851a9287225c4a153e5a642191a9f1c10b03314f8640688e0a7bf034c16e53dd8dc61e4a9dfc17103354d9e0699366a76301149d2c0a101814e8e33083f908f54e0e4088804a6fb202c43e537b88520fe4924537787f210929b8c1710e86126428c53678cda0b729aec67705b94d162e88608a6872314444484390862072031c06100c6077299ac7e310354cbe0e788f8a65b19ac24453158cd61a62986c66d05b54bd64898774a5bb16bc96e52e583e64e8a16bc3e105ad3bce9be822e861b0f7c1864a8187c24e0a4d4c1ef274925462d19314929f16ac980494d86ea4b924a5c56127612526234937a928f1d2c99a47e581321f9249fcef3135124f653e8a80927307bc9b8493787ce4dda497c2bf26cd249e30c935c924315849a14919807e4bd2477c5ab261923b60f2932c91bf0fc49a2488180824cba003c331000d0bde0f582f683ef07940fb428783d20a1a145c1e905150a260f48288886f0fac21b421b83ce086a10bc1e7042d08660f38218842b079c10a443387d610ca0fec1e503f907e60f281f8850b07a414241ff83ca07fa17ec1eb05f90be60f582f887ef0f9c1fb449f87da127a1ffc3e907fd126e1f6849a89470fb4251449d87da127228dc5610a3511e62b284789033220440c487f910221fa435c88110d5217e440885e901b220440641cf91de073a40ac8ef1029229e47788a6916323bc458489791de237a439c8ef112d202e477880a801f21cc007482b90e620aa3fbc8730fed215e43988568fc723b43f148e991da23a245dc8ed11751fd647687f4918f23b446345cb9232172a48bc919122d22be48c88ae912b246444a48d1925e2342449c92f1125244e49f893c91b724fc46d48cb927e232a432c93f10c923d64a488f48fcf25243f3405f9292017a46cc94911b123364a488cc9153252445448639292218a42cc94910b123f6489892091cf244c4734871922621c2472c92711c9227e493889e90df249c437484b924e212a3f9c9270fe522de49c88b6909324e4424481f926e207a3ecc9370fb122fe49b88be8f5325443d448fb92961ea247cc94f0f5123de4a687a891eb251c3d445cb91fa172a2bcc8f70af123ce47a857891e323cc2bc481f91e215e240ec8fb0af1206e47c8578839f20740e74819903e073a3f5c81b039d1f9e40c81ce80bf1fac02f400f8fce003a3f1c7e3001d1f7e3ef800e8fb31f6400745198ac21462276c56309d913ae2b184ea89df158c27744778aca11da23dc56508f510c61f58430886b0fac21a442f87d610ba250c3ed09414ef612e93bea75f097c9de53ab87ba4eba9d0c1ef27414e9e0f893aaa7370f749cd537987e64e9a9a7c61926f14d061f8934ea67f0fc499f52fb87ce4bea989c5a726254b9e1f89340a57f0f8497345558aaa4afa451c5b311450b6e1f082da852707c4149429783e20a5a14ac1f1052911161f88444887f0fc421f443d87e210f21b2c3df06c90da61ef836886d70f7c1b544af87e612ba1dcc3dd07710ece1ee83b287630f741d8423183de08c2116c1ef045908ce0f78232853307c414c44b787e612da258c3f3096108ae0f7822a88130fbc204436387be0d8a1b3c3df06cd0c3e0f9830e853707c414d440b87de102a203c3ef080d100e1f78402880b)) (q (ReplayFast.packedGroup 6 0x107467e840f1b7a547e27894fd80ce10226d8d5491042223c66f84b9020e2a9c1ee83e11b72130c6e286af2a320ce43c795291b92103c6de84f1095e4e5c28a851d004600746df84090b0a0a6c6d883f50132186421a4031812200c26e5ccdf2a8a2a9c6c2952b065236dc8a383df028a1cc41c9823503ee20944858cdf29fa3724a8f875d0f16372c2d39530a9fb0514a95873107be0e4ca7e8cfd083a36e2a7ecaa71b0a0ca46db9147046a07dc412890b0e62337c25c826d1b9236e42d084c90986371c6e286af2a5e1bac2da8dcb29fa1a0c1fa8642aa5f2a9c6c285a10eba1e2ca9b552b99be041c5538db90992130c6e38dc52a56546419c552b99be1e3ca8f953c99bf546c5538d85007e0f7ca998dc72a9220844148827109a1ffc47e8111021e54d4aa88dcd2a5e337c6db878f065254ac6da837106f6312c36f954c99bf54bca8d95331b8e5524410884d104e23f45538d85007e20a43ff8111021e54d4aa88dcd2a9e372ca7e8825121653ac66f83dd07c20efc1e686410f96554c6da83171b660bdc35486a70d4a04ac6e2835309b2216c602866311ed554ea8d95331b8e5524410884d104e23f45538d85007e20a43ff8111021e54d4aa88dcd07ba0f7c1b884df186d54bea8d95331b8e5524410884d104e23f45538d85007e20a43ff8111021e54d4aa88dcd2a9e372ca7e8825121653acaa98db7079a191ca978db8aaa70ca418e8db51b660dc417d555183c2543c36686cb079a1f141bd8db707ca36d443c831110b636cca5d82faaa9f54cc6e385b50f165536a9a951b154e361401f95331b8e552441487ff022206244458821117e137c6dc83f70abe14546e08419088e37246df872d0a3a1bac6e2869d0941552e34e82fcaa6b2a9ca9a8d84aa9353ac5538d85007e54d40ff54eb954e36141ee914729d636dc6d882a9054e372c69595478f22550e0d883daaa672a9c6c2803f03ca54cc6e685ab2a86551c48c5543aa663734a878aa71b0a16aca8d803f1052209c3ff88fd2a8554ce5538d85007e36e42d69533105207fcaa3c2e903f954ce5538d850b5a546c01f87ff111604441fb819508ca36dc6e5878d2a6555166e384c91b71550e08886cd0eba54caaa0c1b107ba54fe3c783daaa7b37246dc84191b8154ee0c49512aa732174405814eaa6f372c34194fd0c8153ae5538d852a3a5444a7555358b5a36e2a99c18907ba06541ed8db6aa5b2a9c6c2803f03fe2094485952d1b6e06546e3878b1b9654c66dc94fd0c8e54be22d8dc0aa5b1e343c78dcb1b8e53f42a28646aa570c746d986a909aa3712a94c4b90b62130c6e295278e5a549635786eaaa3f12e42d8872d0dd61abc6e284c31b71543e351950f1b65546e07680eb1b8a36cca8cc3dd07be040c35d830eaa2f187c32755138eba0f6aa87c3dd07be1a74350830f02063712a7ec61729fa36c29d6c90b0c811fce3f980b4a28f2a9c6c282bd054a544a553caa72a2e01349ab826b19fa543c6da83e31b6e0c6419883332a3236cc6ad8dcd0066546a553d5172a3a36c4a878db507ba1ec41ef87bb1b922a9c6ad8337063e0cc46e6873b1b6636dc3899147072e30e408c837127592a9ea878db5154e0ccc55dc3e31b6d2a9e0838dc92a2e54746d8950f1b6a07641ee87b10f760f846e6873b0b3a1c4ca8f952519fa059c0a58aa7152a09f455d5525aa1e36d41f0950107c636dc18c8db30d465434365891d109a0014a91c3712a420b840438aa6aa43021c54a551f9b9a545ca8e8db12a1e36d43db87b127b636e46e58041099a54346d983191b6e1e54155876917f554761ee83e129ed545e69595170662356c01c83191b660ccc6e6950f1b6a5464a8dd50d066637342d48db8aa330ccc6e683312a02356aa8bcdb72a1e0f8c6da551586e22ed2a87c325065a0c4c1958db71b9a36cc6ad950f1a5636e40c886a301d60f9c26688810ff21ff4426888905fa25241cb95139b9654446d8550f83b6543c13380e4aa230f741f09430aa1f01341968dcd064a36dc3db87bd0f624d5c9ed8dc90d26372c3ca86830ed20adc5fc550d8d4603aca8382fb10aa21343ff891d2a17043ca84c37b0d95541e1b98371021e4f3436555058b36540e3418642aa0313346dc54ff811e02e2a7ec3dd07c2183c30a829b015636faa7dc3970c2e4dfaa7cc39705f91fce3f98824a9ef027c14952f1821e4bc447654f5a5e207f2a79c4f1273953c62e88408a9df1aa4078849ea9db23f441354eb9b960afc69554e98d461b2aa73c6af26f153961ef83e100ca08aaa71c74511e9538642c88748957161c20384aaa9bf07c40f782da895712ac27e54dd8fa6180434946b58d721ad2a6dc7450ee507de01f81f68dab1b543719380a9b3188432754d78f5a1ee434954d58de204b427754d3830a1d6429754d1819e034401654cf82ee05d40b6c08300fe00b2057c0af02da066a1d0c16f0e8a0e82a66c6f7025e0d4aa65c12d0de213b2a64d49b0181531e17886bf0681500e1e39402a98b531412c824d21a153167a0824f1dfd530e961802d06020d9aa60c30507694cee04f81f1267552fe04f80c0a97b2ecca5dc37502561bcc1a954b985720acc7d654b785720acc7d154b59fa60ac486954b3a21a0ac480754b1828213f2a57c6f10e2d52b6095812d175d52ae08080fd03b952a631d863717f5) (q (ReplayFast.packedGroup 6 0x34346e286caaa5b2a9c11c823b1a0509d6385831b062a53ac2bf869d0b0e0c8c0fa95192a5a09d253ec26f127909d6553820907ba0f7c7508ebd1c4238dc13a84c10d9a29f408e83c116fd54b6553820903ea391e13786089b8b0c54a8c82f11a1a130470e492183ea5464553823d1c8e010c490832329d61a7418a88ed104e23f4a96841d1a2a34846e284c10d9554b620c85e10f621eec39d8aa7041209c4a9655658e261b2aa96c3df1c32058449e49219c8e248467953e1883a33d2679c4191ae12486723804307ce2a9c2e1823d2a32079c47688211052209c3ff888b11fa33cc26692fb083a106474688bf01da1a8497b810f103e127c25086cb0d9a077c096842d0e8614fc490871327c2054a679c043154e08f447688290ffe17840fa951904120f741ef952d1a8a354c07684c30d621074087830f19e6051400a801d062e09c4044552daa5a5474aaec4191bbd54b60218aa7047a23b40fa95192a5a1064746552d90521ffc55385c30bc20f741ef80ed0986043c20e8145083254b41878e9b063a0c5c00e8015154e082413880891a060f8c682552d8d3a1ac41f38aa703ce208445f881f0942185c30c85151d822aec7444e479a6a2a9c11e8e4711da07e401f8d652a3a0c6ca964e479a6a209c412882311fa212c3ee8e471cae1a0c72b8aa70b8608f42f9955d2a1f543c72d4e47aabe375c7238aa7047a558e14e82c505dd391e3448e46aac30b146eb555f87ba0f843109146aabb546472587130d42384418883151c523594262894eaab70afc0fd555983f24c843215553aaa62082aabcd2d1b8234f2aaac6830be5554e4478432aaa31abc9cb554f81da043aaa6c6970c0536d61b88b929a1b38941918df0954f2a9c6868db4aa93010c01b8cf8aa7b06ac06055358e5a1baaa93c72d0c05398e07683dd07be546418786b11d5138fe19c833f0b621e3ca934d2b81d603b46c495191b4134361ef83e1271209946958d0d1c7e342420a8e469b9b023c0488dd71b82390a686c3df07c24e241328d2b1a1a104420d8e629a23076c06f4d0d9a1a10346884db5954e37346da4e6d89aa4e5a421c61910864d3a6e6ce6d2a6a34ac71f953d1b9954d6a9e9534aa8b00441034cdf87ba0f7c1f0829519be0a4a736ce531a5639b4aa2953d84ba53926dacdb52a5f54bc2d0859f1b2154be72985ad1b4d36d65538db52a5e394c6958e6d2a7a55162088d1aaa7b0f7c1f08065046615ec2c286530f7a1ec434c55378b0a193aa9acd2b081e10746865533867606bc0925531868653ac19d552f954e34aca978e3f0826391aa97cd2b081e1064731552d9bae0a94714552b8b6a1bac2c6864eaa5315eca8dc5850ca553ae1ee83df288303dc18752f1825a52bc749d2eb029d39c60b08e67835a049272fc4c3099a13246d08dad1b4a1abc716c5b50f161baa6edc5850cad372628e84ae9b8b34843898d029b6b37146958db51c7e394c6c88e571b92373620b8d089b9334ac71f85c129ca098411a8e1105661a0c38981f91b8f51042f94db59b8a34ac6da86a31d26371c6ca841d1a5639c46e494eb1cbe185c6e08dda9b8f103c7494db59b8a34ac6e383e71a56103c6ca8df91ce2079402195191b6a399c11a86a1098207f44108829104e222c47e841d126e1b346e68633103d36d61ee83df07c208ac116801d1b6937166958dc525e238b472d8df52a1f0c5c18e95019c2239d61f18e289c5b34ac207841d1a1a37e473a94e504c2385418e83e31c594bc66e38e529b8b37147498e52a28f027c14d4e939a56371e736840d1d2537161ef83e11b8a371c6e691471cb6342472b94e504c2019411a8e1104660acc341857b0b0a161c0fc8821104a208c426890b0fba17cc38592f1097213542718e4b1aca1aa4078803f1b0a0dd417d52f19cae1bac3ae92f10c82185c6eb51479a56451c2078e70a5e30f741f08294a28f34ac6e48e5f1b82451c30b840f1bb5451ea75869d0d52451a72fcd2b081e397a8a3d147046a4bc28a3cd2b228e010c6e68d2b07be0f8403282330af60acc0fd88251046242c3ee86830be61904207870b0eba39d473384d50dd553ae02183e71b9a07ac40e882b25e208d447652f19a5653948a3c40f1a1937261598dc89b9b34ac1ef83e10b7a170411980651a19372630a8451008607fc412890b2a05371e6958d91081e36526e2cd2b082e107471f4dc187ba0f846dfc62b01560a6a6dec7ff022136e63ec93269b6f23542774db58b0e0c3a6c2c0eb25e1356e46388289a570f7c1f08cfd8bba01c41194cdf8b0a006c1194abb8c3e4cfa553cdb919fa371c55384591b812a9e67e8dc719be356c55384c715752a9e5538d85008616b466f8d5b07ee2234444882b11fa07f40ff91471b6e0c9c19a8db51b9a0de4a8786ca99fb337c6ad8aa71b0a53ac6e08db90b5a010c0ff8829111634ac1fb8419081a106c6e48dbd19fa05842e8804700ce0224204826d09e236d46e283e3098236dc19a8dcc9a5736e46e08cdf1ab611742238d2b1b7e012c6e5c1ad27492aee6e6832f066a2aec6da4db1835a030266fccdf1b6254046e64db38a3a4cfa6d8ccdf2a8a372c66f84b92a362a9c6c2803f29d655244108829109a1ffc08695291b620ca418b87311b6e36cc1df83cd05fa15bc34e952d0dd554a666f857b0b6237246dc84c31b8a) (ReplayFast.packedGroup 6 0x369432b8791053e363a725c58d0afe1d7432b4d2b9a56355c18a831b1c7b362c6e2c3e31b1d350696b91471b0e350455346c58b1a451c6c395191b4213043508aa70c2e1b140068d2b1aae0c6c6c7876905561b3448e92d71a830b1414446c58b1a451c6c386170afe161ca8c8da109821a846e28d570636363c3b482ab0d9a1b1448f88c7121612846a093689b8b1634a8c8da109821a846e289230d9a1d7471e4dc58d42371271ec3dd0ed21d9c6efcd8f1037550c6d246c587ce2a9c0f3890f1246206c32086c50b8619ec38586031b4d371626188c71116128497d8d418a2a114499f8d989243371418f85712a320c641898ddf124238446b08e1d1c1e3434491888b25f6116c70c49219bbe0c646e2831f0ae2546473a89212ada38f46998d0d1246222c97d845b1a8138f6a8e8e3d07c6375271ec0ed0d4213340208aa705460b14a8383df07c22e4a6efc31306320c8471e4dc5864209d47258dc51bbe0c4c711831907c638ea6efc5711bbe398c1898d309ce320b410c4e6386320f8c6994ddfaa221afca8c83dd0f621eec9ed831f06320c4c7318d5d1bc6374c6ea8041099a03b46ef92f7021e052c67f826b0e76379c38993a89bbf03b435084cd0ff21ff445f888909424bec28a8abb1bba111c6ef4e638d7e2a9c1ee83e11cc6358470784cd053e0b145cd8b9509ce0f041df8ba50aba2bb2731d3db07c6358c7198041099a1a840768d63154e07641ef83e1058a398c0b38d050296541c54c4e638d7e1ec41ef87bb07c209ac39d8e370e26548c601457184ea15c42d48d911b8b0c6418995008ae309d4a8c83dd07be371472586b1061e0c8419180e91b4215c46ab4e4b9b5a0c641898e3d9c7a0f8c7124571898601042cf85a50b3215bc2b88aa703ce0f741ef86b1061e007418e83211b1e369c6938da92abe361c72587f9117e127c25084e90a2a2aec6cc80990fb20174a788d949c9704440ca95731b4937166c883211cb509d6a8c8aa703ea09d42b785992a5e16b42d585a71a6a392c72d8e57062e0c7419186b12abe38447148d651bae08e401f8e63054a07dc4108829117e1ffc6e284b9097e393c3c595349b8b127c087811109d205140ca8e4f0e5a137c2894d15808633d698081fc94fb130c3968ea88fdf0fdc981864284eb39c4021827503ea546455383dd19ea08e43f78d751a4a29f46c084c10d4207f44148827111623f41fb86cd0eba34541ed8aa70f6e07541f081b12a3a14bc6bc8d5d0a7a0b1414e8b9e9a2b0db41a14a7d863a24861f18d628fdf2a9c67a82391ce2010c13a892103ea54640fe8829104e1ffc3f7888b11fa37147238d1514fa130c754831d2ad929f67318aa7008608e40fe88290fde3714412884b11161ffc1fb8a7d021d398e0748e6294fb2a9c11c804303ea0f741ef8a7d1d4a0c3c75080e9261d3a96553858d0d62451c74d8ded0926558a750c04507ba0f7c1878e7d8046030253ec14506da2a9c10483df1a3634843968a7c9a2b546426692fb1cfa345407686a12a1539f626695191d4a1a74365870b1cfa55c40a2954f1d413a9626686bf06da0f741ef830f2a6203a47529513021d55c626683dd0f7a1ec41ef8e7d028a021c087860b01d24aec18785870c1139f602284cd0d7e0db4a8c81f307ba0f7c49e808106863a94a89810f01d203b41878e8d0b26111c01680a11cf9544e26695129d4b1334a8c83dd07be4bdc0888e8d01d2116c22c830f1d4a3a7c2c6857f2acf1e4432b551387ba06241bd95130d9d391e0ed80e299eb39c413a89212602010ca8c8cf52ae2391cab384cd2aea345420d8e8caaeb07f441088bf01da543c3508563093d559e18b95669c8f010c0fa8aa7041238846718e1d1a06543c71284110b62385439685d11c8d55c667a80432a3255c47108ce31c3a386407684c32a1e38942d886b1063a07f470788290ffe222c08883f7032a116c70f8e232ae71e2c39684df0dd555c60219519062e55ac6768ea11d7a543e04a81fc99eb35ec6b0950f19ea55ae13683df02ca54b639c8392aa1f076ca125301846e2a9a738c275124254645538ce71c96359401f950f1ce2253c04ac6a1098a03b41f68aa703ce20844148827117e1ffc47e849f09424bdc08786cb0d9a1bc409687430a8205c40ef87c10e364bbc4998053112e073c3ec80950a3539c635084c5007e03b4553823903fa20a441387ff11fa542a6e2c053029601f2686c4c50d424c0213ac921062a0c6ca808aa7008609d4492882b129f08dc0fe4275863653ac2bf858d0d3a0c8ca8c82751a8a354c69984c10d9a253c3ae86571a9d09d618d831529d6163434e80f70646546417881f3009609d47388dc5228e3434366956b1baa1daca968de4aad72a9c1ef83e12ad6383c0b082c52adf0dcc1bd8a98aad71c2c02185930afe161c55381e711de0a9441092d7058a0f8c4938e211c2e1824ab4c0a125693436ab58d0ca28f0f741f091469b8b546419180f71ce2010ca75858d0d3a2a9c3db81d51b8a08e40fe882911160fdc36595690a5e3ad499f844f1d1155a6025952d835a13840b081249ce3012c25c952d1d5212ec7388eb4aa5b12e402584c1098e39c474f427586360c54a75869d06465464a9682751b8a55a4ab584c12adb0f8c719556b87c638f2ab4c6cb2acf348420d8e9a9b8b0c54a75869d05e2)))) (q (q (ReplayFast.packedGroup 6 0x24e6c5832f1b5a03bc2d48d8f012603c46d08d8f072e135c55383dd07c2058e1628c0481270e5c35182fd10aa214442688c7107a247404940ef809612e426084c71b42369407c81631ccd024e366875d0ed21dac6d48da5035a024c9a78d991576145428e84a11b4101f66c78d8b1b12075408380eb00820d0403e8189036e03bc0a28391021a1fe43fd884d0a2e0dfc26c951d1b42361c35494f88a2f21bc3ae878b1b5254746c3839705560f421bfc51706fe36a41558d4081df1cc426f80ef2a3a361c1558da90f16145a077c4df01de1d741bfcb150a2e36a42d2804101d60f9c55381e7072e185c1bf86eb0af615f42d88da70b861b843548da11b6636642288099269e1f94420846f0fc6014402e84071b291b8617e885710390dfe02080eb06fd145e02080eb2abe16d46c386eb072e0dfe34e86af05fa368442a84c31b7903be26f80eb01de36a4aaf85b50f16361c37583970d3a0f4417e82f9909a21b2077c0eb05f203bc30786170dc10be622d8d9c81df169426f8ddf09860be46d0407d9b1e362c03e84c901de369217cc51309e2398c6ce40ef954e0f741ef83e12a3a361c1cb80ef174e2bc45ca810b04162a1c1c68b5481df0aac049878b1b5101f66c783dd2a3a361c1cb807d01261b9c1e48b2281270f741e483cb165501f61ee8bbd15e21b9c02bc3cd1789001613a8d910002362c0028d88801f119449b40059a4e00141ee83270652355c6d680eb00821a8c02b89230ffe04440c4800f07b5015e2d4804107ba1b343ae83db031206c40888da50ffa222402b83f6801f36b435185a9008203ac1dd83e71a4e3374553875d0d9a547448e8923124a361c42687ff11160bec17e8111021e0fdc095839b03be003c3f3880f0336015e22c8d9c801f079c0498057001d001619383291aae13346d640019a4e00046e2800507ba01f46ab84c9103501f61ee81ab07b500160028d89154e0d1c1b683dd07be01f46c78339067603bc36e8da1187212ec1df8da5035a2c72077cd8f1b120f741ef833906761b7461c876d072e557c6c3407d8eba01f46d083d901de0cd436e851681df001425c8d89154e0d1c1b68dad067e16a435186c7009603e4492812510c205140b0837f048a33e203ec4c1097636b43c78da4800b0dec3858517009600146d485a509723624553834707ce33744908dad0d46130426387110e1e36846d280f9035a04940b08cf92a92014c122951d1b0e185c03e8aa7068e079c3f6882d109a207c10a82fb0b8a03bc17c8aa705960f7c1cd839d04fa23e457781e1039d24866d484b90eda368435480f109760bec6d28851035a242c49083351b1e2c4c1cb8b159b0e451c2be858d0dd52c4e1ee83df18760f3458949218b4a1d743c78d8f2a3a361c30b82ab109f0fd4323476d9b5212e43db87b103aa03e435784b5109e36942988dc11b0e1db419a87988edb0f741ef83351b1e1db41cb8c3a909f1abc07c84b51b5206b428e8d99066a11446c783dd07be2c541df8c348a2f12e41b68d57098613342648da11b5a369428b878f06711b868a38d868a2f1abc6c48aa7068e0db410483df07c21bac71f857d1b4e451c1238d8704e20b145b340058e1612e40028e5f1aad00161b683dd000a36b42638da5035a4c6c19d4005866a3712000cd89154e0d1c69387b703aa00042b785a50b5236a46d6800506f61b846ab8e4b162e368427280f11b4a14bc17d8abb10aa3664463851709411b860758041021e4d7c17d4005aabe361c1ee8005072e363c3c683db066a06246ab80eb00824f5a002c3dd07be30e43708c368003362455383471a4e0f741ef89211aae00040a28005186e0dec625884f066a1b746c783c11899213e6c48aa7068e012c1b68dad06761a8c36581ab123a049442680e905f500166c489211aae00042718dad000a135c6d040058d462a9c1a380f105f6213448e95088003355c5538347000203c46d08d9d09ae3a9420d8cf88003355c55383471a4e36740008ea1154e0d1c35182fb10aa2134463888b123a0fdc73a845908b6111c2508da51b5236646d0851d15750006553834707be0004aa48ea509c636b4002884f259a08fc10a82e102c22a12752c3df02c22aba750cdad09c62c5e1ee83df162d39d628a86cd0eba14f46d281ad09c2157a725c3dd07be137458bcaaf186e0cd408c8d8f077e2c5a490cd271b1201040758aa7068e08fc4908189022254743fc8d87105a21341628e3d842e15d417d49219b3a362455383470f7a1ec41ef89211b521a5c22d8687188124866c48107154e0d1c1b683dd07be0f84aaf8d87058a2ffc19c833f0ae31b9c1ed427584ea24842b88dad062e0c7471e4ddf80820fdc44688871002242c08883cd0c8d3506a8e8d868d8b222c97d457184ea54644908da10d4215c46938d9109821b14a758d5707ba0f7c187801501d2008c00e80411cea377c6d48abb0a2a128446488011a81377e13a95191242368435085711a4e364426086c529d6355c1ee83df061e005407480231c961b343ae8d0d12a2377a73acda109821a846cc8e7511124bec2238d9c9ceb1ef4462849f09d24dbc6ce84051cc710346ca4e4b8082130449187ff1a830444695c18901811b16a8c8da109821a842c6857f228e361c3628da91a56392c366891d117e128428a933f1b32026430c85171a82) (ReplayFast.packedGroup 6 0x3ac39785ad00860f9c55381e70f7a076c98081fd104221343fd8ebd1d520cfcab58d2100a61f6404c8e890a3a36cc9a0858d095e13c424447fb954e08241ef83e10f1e0ca416287fb1c4209c41a38b668ff7133426180eb154e16c471f8a7d1c3a1bac1a3869d05f51f765538d792a82360411b84c11aea16b40218aa703fa1f7441085730b7a17244478d6909e2100c204846f003a12c428a851d1ada026421b400b954e08f42e1881b0ff635e40d8800b1ac21f741948d808fbb16b402183e7154e079c35184c103fa35d4410881f0c1e18646d98d6c80172a9c2e1823d0b5a010c1a381fd104220b4426821b00160bec35187dc8ff72a9c2e1823d0b5a010c2638d81065235841a381fd104220b43fd481b954e08f42d68043099213340fe8821105a1f740d88eb506522a9c2e18e1f068e1fee16282168fbb2a9c11e85ad008607f4412890b07ba0f6c3ae87fb0f1e1e343ee8eb08ff70f741ed875d1d6a1e4476087dd8552185c34186408e5f54741ee8d5d099213346f28ded0d4b06c4a9f407daa3a01f46ae951d1ba203ac2d68043154e1a946e983291bda1c46351894f0e1f0f7441488270ffe23f4088953b0d991a9655383df07c20d1c5ff82e11759084635182fb05fa1b343658347069650dc3b2871b125a219a03ec211154e01f43f68e050d4a340411d8d5f1c1633842d6804307c210446fc82c516de0cfc1b6838f071a543c28984f11c011a9655383e1046e0b145b7826d067d145e17d82fd068e0e6c0cd945726d50bce07585ad00860f9c55381e707ba0f843518285123207f41a4820d041e082c602827f05024cd2142c6a301d620844148827109a1ffc44588fd05f60bf4440810f07ee1b34365834706960e6c0ef85490f82066c38d892d1025084614e8349154e0f741f08bbd17360bcc14182108127187c2d786570f221c446b8407d850a01f46af8aa706920d1c1948d6080fb16b40218aa707ba024c03e80eb06920d1c1948e230f1a0f6c0c481b10222387c3fe844f11120fda108c5ad00860f9c0f3820b042236e21a4c3dd07be0f8461b8bff04fa2eb203ec5ad00862a9c1ee8e090f1a0f6c19481b11be2380c11c844f00fa07f2049c5ad00860aa404942cd87ee223441581fe850b0a142d680431bf635b407582cd1d0a0aa40ff882911160fdc22d8e78859b16b40218aa707ba1e341ed832903120b3470b4285850a0b2c7048aa707be0f841628bff06520d1c71142cd822208e4a7a42cb8f1a1c3a142c5ad00860aa41428d5f057a208441488bf11160fdc2328d7903621e3c2af85150a3a35d40c6c0f103190af62d6804303fd0a1615485ad00860ca40ff8821105222fc44583f708b611941428aa707be0f847018e1f068e0b145ff428583621e3c2af85150a3a3a340768dfd031b1aa4250409784ea025c714818d1a0a0ce4ab58e37083238ba0c6c41b1c5d025e0008275012e34d46978d25008616b407580c503fe20844148827104a21343ff887112160ce41a0828505fa1a740c68d4f0e6216d471686eb1a921d740ca83d0831b213407582fd0d3a15dc17b92d707ce2a9c0f383dd07c20634696955708a2063c321875d0e621bac2be85b10536352c04585eb0fb20844603428581d60e5caab83bf0222130c2648d451a921abc3988e2d1a9e0f040c7c4510c2a191a062c2a5057a34b4a888d4e812f000413a80c5012d058ea8e8dd6812f359401f8df5154e0ce41a0809702c6395c2d382bd19ea208441192d70fba06346eb91470afa163437582370e161cbc72985c32aa9063655383970c2e06320b1d55f0b6a375c152839701d62a9c1ee83e1046e0b140fb8b6910420e3c426954b0dd5025e6b28aa707ba07541f0875d0dca1b7404b8e572abe1e2c6eb8e4f036e0e5c0ca82c51605025e01f8ce70b4e0af467a8821104e209496b884d10e2242c04b8dd7228e183c2c286410d0619ec3018e52812f03ac55383970c2e0a1c14582fd07a20bdc32082cd0596025c35286a70f96063c1a4932e818b010c2d68339068233d4412890b018a357c14281630a2e130c2648e011c061abc39887fb0dd61d743c58e090c2e213a3fdc5b11c0a1fb620c8dfc8a2f2a9c1f082c51735058e02185ad19ea20a44458dd102c63704aaf83f71bf611447044285854a54746e840c5808616b467a88251216208442692d70d7e031428b8285054a54746ae4285850a35746e0955f228e35b46bf860f0afa163422886472a061d746bd872f0dd50a161cb876d050e0a142bb87e5801a0bf23b6c2c5154d1c4622c8d788e1f16d428cc61f0cad145e02185ad19ea208442692d7154e03ac0b182a5072e0bf42bb818d858a0a1a0b1c4c90986010c2d68cf5104a242c0b1951d03190dfe20c8e96831b132426185ad1bc637943578731031a1bac3ae878b1bd6213c30786151b6637720c6c5b12aba379a0b1c2bd2a3a37ac6f18de50b6a1abc3c587310dd503162d68043154e058c4a780eb07ce208441487ff0222063c0c68195077e21341b68aa703ce0f741ef83e1186e301417e83490696084410583cd0d521a9c3ec8b7f18d203141c78c670f921c5c4998897039e1464675855118c9058e55383dd07c254746ae839702c5024e0ff845100fb20a444583f6800b21fc49a400184ea36446938001000a362403e8d5701263502077c8fd1219)) (q (ReplayFast.packedGroup 6 0x22325b4c0ab0c5611125b3c3d90f29032e06380cb0fb12cae496871a963b119c1fb4b17821e2c569e686cc96270d9c1b4830314fb08942cb49f180ce10124d7c4ef082e1c6a4a7c759030a0eda3f7c6150b4a1fba490c6a70e8a0bf2463c1ef03da09c2437c07127d921861ea939a909f1f3c9924841870e0da2418d35f05f920bea558e6c9047017410c481b857e246217bc2fd258e0bda3fdc82126251fb604887f28fbb22fc3fc476d918e21523a6c2bb03fd1cbe3a6852a8e23188432b470f87aa0a62352c6210ca518ce38185968bc7187c22045c78c56110a2bac09108ae02d22b8c17b0a65145e3e88794886751f41a9437f8bc61b1a152c0910c2a0a921a5c8ed0be21b2a1a4cd0d0322248c3ff92f685ef185c156937e85eb105c87d42f386ae08c2165c07d03f501de03b810e854b115c219429b9002043a142c6e50f290a0605480ab076d083e38394b0818b024430a845725a610ca04bc21905de212c4184095846e07ea03ed2cd1045014628e93788017000413a800b0972014402185ad00fa0d0404a8d2f1a4a34cc06280eb03fe2084414884d0ffe04440ca83bf1a920bf426c86a91a89025604a85ad008612e404b8d6319ea03ac4108829117e1ffc445811107ee12e426a84df1c66083c71a4097808616b425c8cf51052222c1fb87ff10424b5c04a82812a3a35741528397269e35b43db81d509aa137c2978abb012d0a0642684b901d604440ca84df09aa3a7c35483bf05f902562d680431abe37cc67a88290ffe0a140ca829a81270bf444083c70d9901f6028800b000209d403e833f0b5a010c04985ad008612e4140882911160fdc04a95411af2025c22782cb1ad90256021828110521ffca8e83dd012a0a140c485708537137c70142858972044407684d51c010a062d68d14812b03ac2d6804309722a9c4108829109a22fc3ff888b02220fdc14083470472025417d42818972135426f8e1d1c3e083e29f818c812b1aa40758aa7041e0bdc3db81d507be135426f852f1d3e378c29f827d1761024e5538d2f1a4a34c40758347047207f4410884d05f61aa426a8d4480fb000400584b904ea024c6978d2500fa145a049c00100a216b4021800b097209d45538095012608441408e030fda3814ab58d01047607f4414888b07ee11646fe4281865254741b683bb0b5a010c55383e101d601f46f68237053a0b140fe820f16a220a41a5838d071e1ffc5418ba30222077c13fc7c9042f0f94002871680fb03ac03e8aa684230f74aa34093aa3a16b40218d5d19e635ec049829d03fd024e414888b07ee024c6b684471ae10256a8e836d0b5a010c1f384b9154e079c19480951abe336c6ae8d7f1b020aa430b86a303fe33cc4108827103e23f42e385c50d9a1b2c3af8765041b23d40fbc9290e350256194951d06da16b402184b9012a07dc6f68ec1055207fc414888b07ee116c74d41f7aa3a0eec2d68043154e07dc6f5820d03fe0dfc142420daa3a0a746f541f7877616b40218aa703ee0acc0ff41f78d4603ac1f381e7104220a4413884d0ffe222c47e888107ee1b34319881f0b860a1410840958b5a010c25c8aa703ce33846e88e091c161fb41548919012a20a4700888b07ee11942698e02812f35e42328d7e80a3002c25c800104ea2a9c6fa8d351aca01441a38e11012e03ac55383291cb601f6351823700f9025e6fa8aa71aca0144075803f1c52025c67a856d0ade169c72b955f1bae0a941cb81f705fa082c428883d050d025e7148df51aca03ac01f84b910521ffc08881951c9e137c1a04051954e08dc01f80eb154e0834107400b800209d45538097001637d469a8d652a3a00fc0758dd700a24c04162820f841e20840fe856f0ad60bec4178216841f20b44268e3c80a300040288d3504ea37d455383471c2209fc10783291cb5083e55383471c2254746eb86a30996393c0d884cb1c9e16ac55381e707ba0f841ed87911cae0aa430b8aed123226bc08588211506207c1c6820f16a109fe5538d35041b5474ab040519a6a0a6c13a8df5154e34d402883471c2254746eb80eb07ba0f84602832905ea396c2d583e113e20f74602803f154e2e6c03e828104fe083214dd51d04371db46eb407d807e16ac38781fc80a354741a48dd68017025c0008275154e010c2d6800b1a5e3494075807d1a5a0bcc6988347047207f4410882d109a0bec2ba869d0d52086c6a2805100ba34e41ee83e109e210249cb858500460a6a179c2f3099a145a179c2f30a2f0ca46a942f384ea34bc07585ad00861c44553420d83ce0834107933480fb03ac2d6804307762a9c03e86a51a620ca46a986a305e608f46c281fd104220a4413884d0ffe222c47e811107ee1b340ef85490a2d1a96553834706910a0e3f3887480fb03ac2d68043098613242668d451a92354c357807d065234c203ecaa7068e08e40fe8821105a213444782fb05ee15dc2ba821704360a0c028805d1a7213c420284af08de145428e84371a79002e1ee807d0016357c26484cd1c061a94705400b80fa16b40218aa70e5e002c3ee84c9098e12ec6bd8d811aea16c4357872d0dd60ca43ae878d1ac235fc11c82a90c2e11949f281fc8fbb01f4397800b154e0f7c1f087dd098613343fd8eb51d5a3a7c2d886af0e5a1bac194878d1c3e3ac41a382a9058a2e4a3fdc4cd0986) (q (ReplayFast.packedGroup 6 0x31ec894913922424c6e5b085eb16c544861218257224144e62dc85e10f721ebc39d8c7b0f6a1e542c08ec1076e06040be931b04ae09647a1804928a544a679d82ed1c032d941e08b5498f7483c8d9871304ae2d8a179c5e10afa1ef417991290d0644e415b82a326f2431485b809f052e19dc169869b04e6436c70090dd18f643629bcc20305e53f667ec84511fa944e63418bcd040644e47b693078dca4b12894c2f30bc215f43de9307225216e487090c5053e430404f82970cee0b4c1398e0126e338f4883533588a63f8a983c2f32252080c87086e5258a4b363449106a28f2f441e08bb8a2530bcc1019138a1570b9c5764ea9876e525c0c080c085e744a417986832162090c12c93651d520adc15190a91d8242da754c57d0af64b34754914708b6112c23190ab1e06439c9b88fa6a28f15f4372914721593aa63da87af0f2a2fe479d876921663c347548eb4a59b15f42bd90a91e024fe433b90d708d211447d292e721b542c65b08b81056e3db686b845b21b90bce894857d21c20bcc96686891eda2e04862829f2182027c14b90f10cee111c34d910085e743843da87af048609648588ec121820a7c17952cda252441a89cc5e10b7544a63da87af0b721e548948689260e4cb4121825926ca116c99a82b717f23cec3b492cd22714d961748bcca66b15f42bd845b08c6112c7a391251faa4dc48f5532da6fe2d82983d1290d121ed43d785b90f2a4cb49b28243260e1ed43d785b90f2a15f45e68f3b259a44dc2239334a6cb4d7c5b0532d883247c2894c7b50f5e16e43ca932d0d0644a415b932517f23cec1218769259a4512894d32d0d061ed43d785b90f2a4de49bf824326ca44a29bfcb810c7a2e429bcc68316c2090c12c9129179a47b422884690afa15ec7a68fdb23f64dc69fc867725cd4cb63da87af0b721e54996935f24094d967608ea4a6bf0bac983532d8f6a1ebc2dc8795240a4c94121932d1e764b348a1533586260a0489f532d8f6a1ebc2dc8795240a17bc992c7b516ca0f045aa85ed26372d941e08b5502f23d6a987c067080d3db687087b50f5e2d84121825921620bce7b682f30db61e52983c2e925e70f2c5c852d38d4603ac17e52cd8afa0c4c75a52c58f6a3cec5fc831724a70ed41e6817915f9451e79d83171d69431686282b7056a3eba862cfa505724382760c57d0af63b022f6c31307690bce2be857b1e1601949fc82f305a63ad486290c1072e2f042f68bc29edb15f42bd8f0b00ca0bcc75a82ed1e753da60758d409eb72d941e68ae89eaf23d449487169e772fe41e08bc09ba31da45fc42818f6a0a041d983b5052e061433b8dd09d830b4c117801b052d3ad63da83b3076a0b4c758c0a7052d3aa61ab89a89d4b3a9415b829f22f53a9690282a322b53a862d395588fdb112c3f6484387d6210a74fc7b529293a6e0f99454861b164c1864e978b3a55921a4c5a306911fbe22887ee9d1b52e4a5949a9a9ca26a26e2c5cd1b890b362d682cc9d1300ecaad4e85807e07f25bfc03d16fd213e1ee884e9037079440d4b1d807a2c720c7c5a5031d39e615594fa9ceb0334a224e6d82e6506a733c4912745398e29d93709bfb0ab46fe4db9827a36e2420c13510810e861e383a09cbf135ca79494987ce252248cc1e5123136060248d8089bb1374a734e4f81aa4cb2725c1d301c538fe157829d22b538f6209841921c938d61708e3385ca264a717c017003247ca711cf3b08a23cda70fc1ad03620d0a70ec68316c1385e79b845b1e7938262078f409c07531412582571e1138062c185810af6011403380c1081603749a64dfd811e185c1444dfb8a3a110a030c09f00c201949838df9a84e0a4a6f9c067272137ae2e685cf0f7d379637983509bc709bc2d982769bbf027c04d82dc9bbb1ee43da86bd23e5376e2c485810c0512ae03784048277007409d84aa9ba3188c2224dc58c3616bc2cb4dc18baa101a6dec06b03b936e611183689b5b01d439d85b91b4b0954a624d9581a207726c4c4c7099a42726c3cda51b0e365420b8d889b0f36946c38f5b08263d826d2cdad1b2a36946c44dad9b0e3d5a6d2cd95083e484a6c4cd89245d365620d8d949b43103c20c90f49b3b3674207840d250d3676933841924ad36662e182189b2b107420892529b13107c20a92189b0f361c7bc840f1ed1361e20c840d1ed9361618a8311036d360613593569aff4e7c118813327a135e606a81dc9ac707446b14d7583c6053a4b5c4ed27a651ca4b4c96912d6165a6b8c8e5118535b634c82730cd208ca6b4c66f0b2d358e0da92c5017a4b026afc6b10dd50b3602182cc9abb027c14c4d578f5e1ed43c94d53a76e51b40b64d4f876a07441b14d49a582059a6a2c1e1287531ee225847118f5350635182fa9a7b00fc97981fc9a7323344944d3384ce0222493c1e512324d9449346cb899a1b2a698c165011134bea7681fc9a5b09849d04d278b1a15fc32b4d25813e0a5a68ac2c5012d33d601d85a10562093c0fd4cf381e20bf2675c49917e117962f2881e99bb170c0298249043131a6354834705f5319e310829898cb51bc23c47a9901a1ea20afc04702be0984626c065011130ee2d0803b03fd30e612988ec986f1c5449688f6986b114430a88c3118a227c4448435000624da3f0c7e111112ec62bd8dda96ff114c1fb429b8536) (ReplayFast.packedGroup 6 0x3cec2858b5b0216133426584c515d243b487581a9096613d40ee4501a1e2434c888901f099a052c78582ed16b62d6428089f126be2d72786c3712192435480a84cd05da35fe2858b5a965702ec02c8951165609b45bec57d0af64d247b64b2b817601648908951865216ea3f7c3a9014e509a179c3a9053108161fc8b5c80b3081417990e300b202ea065c3e5165621e202cc5b30b720eec3d787b904060c94198831916c21cec1728bf717421f241bc867723ca46fc82c918117b213345f1805907ca078c063c50d1525016602084cd0fde273c4e9865b10fa44a4458881501d61a8c266804108f211dc02c80c701961f8c3fc8883123a2154088894912a2351417e4205823a438c17980bb0b6616e43dc87af0e761a1c101820506620c641408b7d1afe0deca52940906e64b926bfd1bf1e1a3f425bed1a50f721ebc39d82810b021ed4a2994a528124b945be89a923aa45041a3919c96fb1ef43da87af02ce2df46bf92caa94b0bb453c545386f64752983c87f07c94b961768b52a597075c96091ff813e0b628d8c3f909dd469617382ed16a1443e0a9812702560da45d9510984120874a5e50ffa94a0d9a871c0bb05e616cc19285b925324b2c2cc90e2a1cf13843c950e3a3c60cc418c90a3234a0104266950c85e70bcc08e82030f5e16cc2dc87b90e762fdc866c5f116c13ad675a90b183ae037a7b6c0e51ba3035433c4d4f882e107490d4b8f8aae1e4a179c5b30b721ebc3dc811d0e76080c2f5828185da2d8a08ec325017716042be82f3171e02ec08e82b705460a0486290df218e42dc2d8809f052e0b4c6a79453056e0a8c85b857d218a027c14b82d3215208fc8584d4f856e47fa140c2a3056e0ae43d7857d0f6a1ee42dc85b30e7646c47f0915d1aba027c14b82d3225608fc140820326f20dcc5bd82ff1a9d0a0615b8687240504763d782f3171e02ec3da82811eda04741f190d10b621e546e890d4823b1ebc3da90df218e16c43ca90e317f243345b085ff17ee0dec3618a9317c604741a150cda18e09541bb8f01152605841a14f6d8f5e02ec2be87b523fe3db42d8879521ce0b9c1f18ba5219219dc5e8846908a23e8c97390cca1cf16c43b483e321a93db68ff80bb07c64342420c21d10810a063d787b50f7216e42d987950e760a045fc8bf71eda0f8c3b491e49edb16cc8d8837904062d82140c2810406461a140c63704061b1205dc0bb0b6216e486f82b7050216e42d8930721bd0a0614080ba9e1b11a43624eb58afa15ec3de93eb01be228e6bc80d30cf10a062dc85b10d0e441205dc7b50f5e1e541408f6d056e3ad405d8bf90ed2443c451826d1e1a106c88440bb8f6a1ebc3ca82811eda3ad479d87690b7609b405d50b38de61c6a05dc2b705ce4d245d240b7816e43b422a90e6816f114423290fe800702ec00180b69e771a1c8844eb5856e3ad45fc8f3b0ed22d842c0857f0f7a1ed41e682e515fa2e84a4b817901a63b040ee83b521660d6407d8315048206cc78680bf00c64b9275ac2b71d693db614087b50f5e1e542be90df21ae3db415190c5216e357404f82970cee0b54a58826d1e02104486c938d002201bca6454b185d60ba4996549580ce4e327b6d0d71eda09b4a2bcf0128ab106c86e51ff8d0e43727b6cf6d17f2461e1768b649edb31ec7b68bcca253116c5e64c7b8c6e1b161768b5685031ed43d78795040616cc2be832b18f60ae415b82a31fc248348f7906322ba35741898395230e0a0435180eb23fe0bf422886c498f70cac2d9857d0f6a31ec894543b82f20ed2894d20d23de418c02084cd1d6a2d843f782e523fe2e8433b92e71fc211a45e64eb585da2d9431b8b56971f0bcc5c794371d6a50ec89454539bc651161a1833b01ee4ad2a1dc5b307c6478aa1bc5b10b724432a0dc6f304193ad61798eb50406443413693ed9e1643c49ebc41b220d4f4e379937f8d161c6c4968914a6bf0fe487d5139a6be525c89c8aed079a2e929afd253174a4c961e08b94a4a7034c16c5139876e074c16c4eb58f6a1ebc3ca82f3171e4d7c1798b8f1d6a4434890c7390c153ad63da87af0f2a31ee63d8bf91e760c4c9294c7b85da4c92362c6c510a92e3e90585b321c10bce2be85e105e631ec3418eb5056e0a8c5c785b9218a431c85b809f04ae0a5c169827121612e3e63d82f31d6a0a8c15b86830bc215f43da87af0f721e5439d9121218a438c86390b7013e1c4c12b8297171e0b4c1385121840617843dc87af0e760a8c15b86832242095c5c7837306f61c4c5bd8a7f22c204d47608368a2430a8c15b868322963b0488b824326fd3ad634185e1224216e489c90c727a609e413880650af61ed43728eb517f23cec11983cd05a6525c57e53d38b721ebc89c90c70bc21ed45b08243298a429c4d48eb58afa1b9479d82ff1d6944e62dc85e104ae2d8413c86df17ee0dec891c0871525448634187af0bc21ed43dc87950e762fe45fb912107c63cec3b483cd21aa2bf4101949716c23b041219122a2431a0c2f88b610406438c38990c698f70bcc63d85b9227131ee63d82f32272080c9e9829f0f6a1ebc3ca82eb25e6095c8908ec122a94f4e2f087b90f5e1cec90791b30e26095c1019378a79b0bac9d1c2e1185d4de61758b8e98f70bcc63d9139a1c244a61f190d298f7080c2f087b90f5e16e439d87b50f2a))))) (q (q (q (ReplayFast.packedGroup 6 0x18602c806106a924f61d2833e86ab4db45b9430986e62dea098c1dd02b60222030d0fd00b202ec2c087bd008a2dcc03080dd0612494c3f78355013e04c2184c5b316e619dc2be8ec121224d8ca4a94b880c302ec02c811d21fa24f402285810afa1ef45b980dd203a0184a7092530fde357404f81dd06124b04a5e94eb84ae08fc85754e18afa3b04848910f08324d8a030c0450b021ef486982a3216a3b0404f80610fde04c601681dd0262022249ec3190f721ebc2dc873b008a16042bd87bd16e6435406e94eb127a027404f81dd24a65314a0482eb29c124f63de87b929da1fbc1b281dd258224f2a76c7b50f5e1ee44d48065298553ae06e87b90f5e16e439d90d516e6011403a83bb0b021ef495794ed24a61fbc04f81dd024e4b04a7554eda55e1ee43d785b90e76435418c807507761ed44d4940906ce049ca75c2e914fe52ce3e49418a633475c1519150a1fb047402c94b31bc6539c2d9857d21224c6416990fd08364d8aa73c20304f14abe95791d70d064752a70c2e929930dec53f54c580da08c27a0d4c51e82090c78754c584b2090488f54bd94fe0dc45bd54b9881a514aa59c05926922dca891d10d22463c2a9bccd5d013e4b261e980c0a1ab0ba49bc4fafa1aa3eba08ecb7d259204726e8c57d0af64db46e880e2a9632b7c1fc8ad0a833078ca0c547f85c230329b1d36321e1514e85d82a321f550de87893dd85723e9a9ebc85f00c54dc688382b91f554c662be80e71a4a43f46d6931908364d8e15190b8a63343dc9b14b7385d62dca8ffc1850771442e35f85ba816f02dc88090f1089e442a887d10f22192dce17482e116e54796038822e9df73bec1218f0886b701b41ad5123883a43c208ec11d12a202ea17ad0fd05ea0a8c85f841721753ebe86082a11f5d443e15190bea1ff035c8ff50fd9e16438e1518efca1ab0ae41518fa0a123441c6d682b905a634947d54f718f92078c8714dada20e0a8c85e4d8d83c6032a2e5cf070b9643a25c7c7b50f5e2e3a595c12d025631423f7c1d30fde0b62422cf711f16103c7b2470d80de13e420443098612075ca3f43098f7a1ee40ee830906d51a7e33b87bd08164d5400d91e48a1f1a0c91841cb8a1e072a342d0711b124292287c6890d0e428a0e5d0910d06423a0d4c4b509f9016605d805903522cac287868500ea0eec3dc8f0d17ee072c1329123059f1f240f1837b07ca21e4403910e83971a142878f0d17ee01d41388065224608243e489cf13a60eec2cc857b0cb61ee40f1837b07ca434c6c690d110f221d42f3880710b621140a9910903962e8411982cf21fe185c18e90d50e1a23d43af869f26321902290c3f51799143e5b0868505ca2e8433b850f17ee0de45fb8b610c1617c4868450f8afe36b42d88bd9292a43f454985090a1e14845f550fd86ee432c1fc93709b5b1ebc3dc86df0e751a163dc8dad04f217fc5fb90fd06f60dcc5498685176543f677f90c90836433a6d6cb611b5a2fdc1bc860b298936b61728ba10cee36b42d88bd90afe15ec9eb8a930a12143c5f584030a432f8c1fc90e50a4243f26d6c7af0f7236b470153d786ee01ec77f532f8de604ac997539d8a6a1e4a9b8c50517d54d7e9b8910ca59b52a45e752c984da44828f2c06f284e4c1416c51298de62eb210cd2c904310d563de801b00c60d54929435b86b608c280ed01d259a4432876d3dd16b54066038840690bf02740d280c086ab0ea4a1342f5a21a0bd478541a99656016405d87b903523c3480c85e1225243b41aa82652a423db433b885f0d0e460603a8373010e2a2c5428369024e050454790f58de246027b6c08713af0b9c541485fa1e219dc883840d292a43ea1aac0bb00b22cac0d49019225243b42be857b27da0d547b64685826a502418d816686ab1a14343826f0b62178433b821d05a6087c9c6835510be0dcc5428bab07f2141c5d7485f8afe43f48728373150a141c28685211759172e20890f486ab09bc1048f0d152a2ed45ed856513ae166432d850717da1bdc09783f909de42ec87e88d311ae234445785cb10be23dc23b83550d3e0e744215129a032178478683bb21da44a43438b7d00ea09941bd839ea3030fe49bb84ef119a22421cfc65b0f723cec8c083710cee494c2128bb517b609ec448836510c622a417882ff08f62f0c0e3839ea2533c3487890f704ca479489490faa3cb0dec8c0c7b91e760dc433b8bb517b60da41fc814117d944a6033938d0cee0dec79d50f7a7ae3c2a876d0d30d0e433a873c2e7172d438ea5d9021a9c20f9280cc5bb203240763438683220940669669436a02b0b9c1b88ba3043a2ed27e8c37315093cee1738ba29e1b1ebc3dc86df0bfe1cea0d4c2ed234a19dc5ac8059165602ec0d482810c1617ac24891048353469433b857f0af61b7c0d494a50a1e1424201850121fa43942908d7f85da2d6a290c4cd098240649ce90f68a030bb4102c20516b106a636f91a5028a06a418d852125ca0dc417685008a431ed43d787b906ca0d9c760822703a204e41dc93911d6a012c0d583db21ce0492280d0c91afe0fd436241a98dbe0cfc78692e506020bb43dc857b234a19dc3d7873b1e1a4b9479d850101a615fc3de8b590352408480b901907f2142c5ae8b5b0282083c26381dd096a148480e4f3ba71a100c27c822706d106a68d280d30f7a) (ReplayFast.packedGroup 6 0xb2e2c1805f16fa021c1cf82e700b2099411a85990af611bc1658ba288df0b9c2c1805f16fa099411a80590b3215ec23782cb8cee4c3c165510fa5523f4c7e484511f9939c65f78637179511be3e582e70b06178402f8085010201d411a80590b0215f42cc857b0f7a19e47b6846f01aa078c6e891d723724bbc6928b9d1ce202849a680c0873f0b9c1cf849121fa0dec5d1867717b543f67b68677151543b61629150873f09942f0807507c643b41cf9520a1db09942f087b906f63db433b9180a0b70dec5414e71a39e39c48a8501586f64052738c615013239c27adc3bb0f290ffe2e483fe9e2b114449b4899901a2262760c18502fa12d2738c04308a2554c0fd4e2382a64bac38b4e17808600ec7f94e01858a450a6c2c12b290501f6142807d03f922a60a08368912311ec45488909ac710447fc4c7b8f8e253247bc04303f921ee7388820904721cc48d473fa2fe45bc20791748d97403c87e8ff28d4f1a9c40f469f8d861c72281c41b22dd14062f593d287fb3e24921841124c90d661dd92c485af48c42089254859746e416b804305950b5e88e91c5050b172441141bda3723cf420891c482eb459c8b884111e41017e02f8dd082d707841e6936a826f16042bf87bd0f7204dc6a984fd0a0652ac25a413185fe2d52057cb73234a2d8202fc05900be0a7415982af0afa15ec3d78b73015e092c11b824d037a01142b4813126f206c40b591548263457c760912c815f017c5b980d30cee016414e82b3055e15f416b835925ce2e0405787bd02622df2057c0d30b021ef43da80bd017e05d414280af034a06c40d58b9103ba14c46b18b8d297a14f48ef435985d6017a16bcb7301a619dc2be87bd0f6a457c6ae82eb170e4b9c5c0920108522e340c285310a660ed40ee854f09ea12ca0decf251d823c520cfcf2522de10448ba416b8182217c04f82d724a5017e02c819f049a08dc125857d00be1b2c1728ba10cee034c5ec816b15fa06f45fc8bcd25ce055424687bd23ae388c098c0450182217c00d8130837b0784056857f0afa1ef43da87c5079a0f9443e8815179a4b9c2a4819b033a05a40b881dd17e214cc29894ab0a9e4e5c5f181370e7d05ae33b8bd901a6160405e80bf02ea2f3424687b50f5e475c70b89a9223902be06985810af61ef405e80bf034a0f5c0ee81750379017e02c819f049a08dc12586cb05ca2e841ac82850a022bf40f083bb0cee2f644e980ad03ca16645fc936b10fa21d440a8bcd0a9202bc0ce819b007e071c0e2816b03fe20843ec83fd00bd0d660aa86cb033e0b945d080d300b208dc12580ad0f7a1ed45fc869f15fa07841e6936b10f221f442d881526ca15246a2819b178207140b483b503ba0bc41ac834d17651cfe0858a928d3f1b2c0cf82e5174219dc5ec80d300b208dc12785810afa15ec3de80bd017e05d49b292e70d3e154c0d38bf103ba0b5c21492c12a5a44f2365c2ed033d1a7e3d785688a0315f42bd86e507aa355c6ae855124a60b5c04e885f002a061a142c57b11ed067e0568b61234a19dc5ac82850d8a4fcc0aa8ae9033e1b941ea8d5716aa154463d8b5f101e2364736428596c20a148d2867716b2034c2c0857f0afa15ec3de87b516ca14045748f5b0d3e0f6c36292e70c6e250c5af81850a6614c40ee94ab0a9e2d6c9cb92d5027e0504a52823125ca042c92983712676416a34fcb61234a19dc5ac84910d8a18dc902450196ca469433b8b5901a616042bd87bd017a02fc0ba86c525ca18dc24786cb240a06940ee94c525961964a52869f0a020dc48e546cba34a034c2c0857b07c63804a4d8659080614048e541bda98a509a0cfc7b50f5e14d42a290ec833b06740de819e850b2d848d2867716b21f2c1b680ad00b216642bd865b03f2209c47e828507760ca447b8ae903c20f9443e887710f620544538913122e1b142478c7b16aa0f545b286370a921a2c3b98775033e11b42f5873f0d9531ee3da87af072a35149ce83da91ef034c05e81a507a60b5ca13428596c21f2c8d2836d0b0215f40aa9187050a08249298d5d013e23dc5748f5b03c20f9443d89171b0a4d8c63d8739254136163418689240923de8d2867716b2159406987cb06da1ed432d80bf293605e40ba8659076a4b945ae82f11b0a1bdca39855310b62d7c3a188f6850b2d840aa91870f960db41428ae91eb607841f2887b122e443c14085eb26c74d8c30592a0a6c71f2c63dc65b18f61a2a984c6c316b5443e1b681e10f960f9443c885b070a4b94a66850516b90a165b08155230e4694069805903ea160405e80bf0d8a18dc0ba81bf05020e4c960949b0c1638042f5920a82eb1ef4961949b03ba509c0ba8227005906fe36f87390b7505563da87af050905460aa81bf02a143f62078ff8a12313fc5ae435b838a066216bc7b50f5e1ee41ad82d696f71334166411d880e036416c40bba3ca01c433b8dc080b301646e8406181aa038a02cc06121fa047402c80bb0b0215f42bd87bd0406020406e8b7b0b6209948488d251b5a4d8c20694530e1a077404e92b5261203fc19f50918b0215f43de92531aba4cec49e4b7ba1fa0374030808100b2047410180450b0215f42bd87bd0f7209c48488b7b1a4a08cc887841328a61c340ee809d29852dee138867705a6101c5bd910ea9730a8c85a4b7b8826514a1aac17d2569)) (q (ReplayFast.packedGroup 6 0x2d645ab8b5b091a0704848537d94f20b945415379a20a08dc8a05377a7f24f5248bc0590b5e19ac03a80e501a2245a9b2c24f048642b2857c259048209348575307853a3c9280ccd87203209ca167c7c10d860b3a3bac0b1079e042c3ba52b387764c1a7d7d2b31f5d11b61fa846ca6c716d491946e38dc62e3a786c38f1e194bd674987168eeb18f42a4819d128a1dd2965c2ff25f9479e8bc841d22cd45f60a0836a9c2f16bc2db8e16a28b45f41629144a34b04bc276512ba1fe509a872c07504e53fe60df80c09daf0a847d348239dae401c20e8fea884f10348774151975a13fc5d741378dee51f4a66405982a244ac057867701a6109c5be85830af64c3c02c82e9170e29fc5c081370a1a12345c591a51711016602c912b015e034c2bd8b7d0cee4c3c0a884270b6e16bc2c18b6117b22a4c5e681370a1a43920a8c145225602bc33b80d3084e2df403a80590b6e16bc2da857b261e078c96582e9170e3fe45c0848d02a2142c2828b8917160fd409683f9104505460a282e91ff2078c2bf90d5122a2e2c3e482e903c61ef43dc84ff23ce2e24a5983e5024e21e40ee84fd100e04040a884b5021605ec57552cb8cee2d845ec8bcd2596142c28290e597c643945f552cb979a12341bb81e300ea2fdc2f8891517d64b1627f912d17c543961fc848d07ea48bc12790e488f750a423d52238a6e10a491152a98aae195262bc37b06e2315a950c5830b0215fc3de87b909fa52ac95a93b70969479e15791da83830fe4552891511a60704457847aa3b736848824915825a2a9444cd31f02a5109e175912b015e19dc1768b5916fa01d402c85af0b6a1ebc3dc8491084e1cec1b68165294a078c28585050d8a2d6c1028b5d07ea04b4411c8990845109e175912b015e19dc1768b5909222df43e5807500b218bc32d82810bd6208c3458b5d122a1b14449842707ea13fc5ad482389221f1c2f5868b10464dda8d2c3f5230f0fe4909517186e642ca895cb7d00b215f42bd8085225619e48b88654a30312442498bc6a2e31ebc04280870b6e16d42b4936d27e644e42ab8791018209840118125068544f609583f90dee13bc46988d7115e203473381c102a544e69b693f321fe0302896c3f5245d44ae3de80d501c606fc060910fa7e6195287ec7b90f5e43f2885c21d070209c2884cda1053a45c42079166a1fb0e3c39d50219b3a48ca6d0cda121d12a960968aa49ff31ebc3dc836d29921cec86a4f0785fe218270bce1704b2093c7834fb5825637927b6c3f52431385e882824d1ef136169be8d7498f7078c8104aa587f21bc42774957922624aa4a8c12b029d24c63e3937e8a031f1c28049179b82361a439c5eb18f502be0578b73234a0b945d047eb883a105c87246e99e0e43a420e91048d4f2a0c1738a928a07217c0d3879682530fe492a407d85d60b84552405f80860fda02cc57b0a0619dc2c1805900be04a415982b100fa2df4987826d0d960984929808501a6160c2c0857d0f7a1ed404f8d5d256a05f40ee80fb076a15f49bc42d785ae3dea309c41922dd01f62c1805902520ac414e82b303ea017c2bd807d0a071ebc2c1805902520a7415982af00be15f42bd87bd0cf203542818569010a038c69281bf2646457a03ec6770c264c3c03e827105a61cfa03ec57b0cee07d4309930f058608d42cc826500fa07d4309826524a616c404080d30b0616042be87bd21fe357499d92b502fa077407d833e8c2709bc16983fa8a0715f41fd84259a4a039a1fdcf250a0645ea1acc0f3028501f67da8ff91c2e01f2167c5430ee90b2e37485ba82ab1fac0a741298b06017c165838f0252160c02f8b7d00ea021c54982cb17ee1f24136836d00b207d41678bb3025650641dd815506b216ea167c58300be0e04165c58300be2df40438129152601d402c81f50b021ed43d787b903c60fec5fb837b1ba20b2c13882cf0b620eec3ca8bf9079a2bf405e94448597021c5498075059608748848d8517650b2e06e80850102160c2c0857d0af61ef43dc82cb0cf10fee2c18f0d00bd0b2e11981bf256a4b0c1b3821581fe07720dfc0d51ed904a62c182cb00b207d410a81bf02510d3e97a8876842b124424990e70cee2f1a094c58300b2017c5be82cb0f960b9c04381292a4243f404380750b32196c2b285eb12ae0db411a81e5070207e454288210de620b438d8933125224c4439885911ea245c212868b050a0fec30986a7069d04a62c1805900be2df416582e704c209b41b6823503ea16644a8838103f22084416925301a61f2c042808100ea08d42c185810f6a04a45da812b28320eec0aa8bfb079a0f0457f8bc3051a05e4a6092b48253078c3e585830b021ef42f592ef02520eec0aa821502a6049c09581dd176e029c1e68baf269a2bba10ac80b1266442c38e41298f7a52cc093812b0252077410a87ef2255226644c815292a3160c02c805f16fa0b2c173826104da07d42be87b51e7617ac6e889511a4a480c0aa913888df1bcc09592ec8597160c02f8f0d059611bc95750158d06472c20791c088df160c02f805903ea0b2c1388b7d010e11ba7b6c09d014235e4386848488df40547b69521043a3f421cfc69b221d0b2e2d8858300be2df40438081046a01642cc857b073e0b2c34384932382479c021840d03f6472c414840909e2222c8ed84c107ed) (q (ReplayFast.packedGroup 6 0x22402280e2a2131ebc3dc836d06171b4c39d40bb8ce219d433b87b90176101c929836b00360c2c14c50cd8606502270bd0f9082243ba701c48d17992ff65ae8bfd03ef1bc446681f69b5b17ac8664da583e207bc929471d8a662fc238cc71d0f3e1c626cec993132a4e024e0c6f10e351b8e336867106bf016432941519b4a380a02cc05902a21b8c4e0835f00b219ac33682e918530b845b54b6f85c22dba4e0c15100b22704371c5fd0dc61a524e0c35f00b219ac33689c0885b0b945cd435f82a20164335866d0afe15f42bd835f0b621a342fd85fd0b6652349bb8b7503ca50cc283850d080610b45bb8551087a12bc70b8b99173a2e6c5cf891787f21264928442d885a0b949849144885b2e645ce8b9b07f21b0c92b435f80b2054448b82e1185219ac336857b0a0e14342888695085a100c5b7835f0d8636725bacb751b593d9e7b3924d083a484248bc05902a2141c28686950dc6245a6dbc3f924c935b60588d449853021c1c694e695530f043a286c30ee11b8e2fe80870cda1ebc2db8d6d070e09e21a7c93307f204bc6db415180b2054461486e30cda0d3c34a415198521b8c0a880590cda19341708aa898531b8c02c8151152e1934336910926f91b8e02c8c290c9a1b8c884c5fd0d292dc605182968dc72dc41708b7100b230a4326866b0afa50cc3718551087a385c17293b69c2f0b945ad8b5f16b250845ab4b7180b230a4326866b0cda15f488486e30d2a385c5b785b307ea2dc41748b6aa2131934335866d0afa2e64a1986e30aa22e5c5cd843d173e406624694209853054402c866d16ee17f434a80590cda05445bb85fd0cd615f42bd85b7185252341708c1b18224064246930f1e1b44248ed829d22f130a602c85b70b6a19b40a88b770bfa19ac2be857b0f5e196c3dc8ba517ba2f4480c848d261e52346148bfb0e7614141c4847a985301d40f1848d06f6475448a826117de13fc5f383f522660b148b34b7798520b841748b7698532e941728b6488f72f74a568bb717de033423d48ab9cda22ac73a4bfd96b22d8c5528b5c96eb0acc9b2442d8d2a1934336842d16ed0d3e2fe8a7a82a30544170834e95470334550c12f08f50d3e1a7805928660544335866d0afa15ec54e8a7b0bfa1a542db8a9b203212349878b7107ea2a7c27f854f154210f49bd8aa296e343a414e82b117fa459a1a7c05928660544335866d0afa15ec5b885b10d1a17ec2fe85b305c20d3a094c63d091a04a24a2c94503310d3e1af8535069e2dbc60a863d1c2d0d3e361834f05662dd25b8c15105c22dc2612c3f5091a461a5fecd251fd52dc602c86950b6a0544335866d0af61ebc3dc8bfd1e1a1cec282836d0806361c03a82e90f8a0f2c9bc8b7097fb016434a862f28660544335866d0afa15ec9ce8bfd182b14d427f854f080610f460a8c19180a303c614937b185930560f183cb0f8a430c43c887711a2244ca428c15154a30925fec6950b6e18bc335866d0af61ebc28992a11ada01d4040823304e20db43e283cb03c64daca0c88770256244c6018bff059e2ff29cec6950c5e50cc29a866d06be4e745b786c3069f1f041e581e3069e430a9cec66d0cd615ec27f84031b0e01d417481e316da2dc41bd891496df0ba45b75379825a50629b2d17b053a441a6e3cc87091a3292602cc0f091a30625b5cb6d091a2daa584cc09161230140ef8dc6a1870f2c1bd936a9c2f0ba45b54d6d81ca03446b64dc78162500a5bacfb1054634948614a7b85d20b8453d447b87f21bdc23d435f85d20b845ba415180b2054470b835f28663c342fe86950b6e08d4335866d0cf616642bd865b17462f6c5e780cd20321234987876123b62f941fa922f242607e42e08dc69c2f01640a8866b0cda07942fd850b0a0a245c4e0d3d3276d245e02c857b0cd6100c2168b5716b608143d4c3f524251d862b284ff0a9e15645f68bf315fe04b4214817103be3192216c6950b6e19b42bd936527f2385a1afcf0d152907965b182e51745070612782371e25054602c866b0b0616042be85990af6245c2fe94330d2a16d42db901900ea0204042930f03824d8c848837b0d8250cc11a87c10e1619ac32d835f02a2144c2a78559087a4e749bc85e7082638f420c848d03ca07e490889c117ae2084216881e86bf1ef43dc8381298609c406780e3013a0774093835f29660eec19d41c18bfa19ac2be865b1b3a1b0c274837b03820e048ea44e995162a2454684ff0a9e2a3c21e937b1521070638581510a261564274812d038252cc1e68af489d32ebc57c812b079a52ca0a8c1e30d861f0427484ff02a22f4c09586f30aca52cc0a987610f514d8e545848d15114a862c185810f720e046dc814104f24bf46e092a1010a0c04a6851d5a3aa471420791b89b3b16d46ce9362a123367492284132439245e3e080590cd619b42be857b122e1a542f085b1286642449be82e506ee078c03d8b99172e4bbc2468b9d09fe49245cd509196ae4edc8488b5b24931b0c1fa9232a1234edc5ab8b590a9e13fc21e8b5f080608142149248922f16bc02c866b0cda15ec2db9377122e42449b293d385ca2e642468b96a12319ac32d8a7916ae4edc1bd90910d860fd49b153b796b212345ab539da6f2123457a8bd503be4bba9bccbc717962bcc0ef8914a6cb4d949bc537f979212345e9509194f2) (ReplayFast.packedGroup 6 0x4245c780590cf6042405d81df0f8e1ed43d7842b0216053c97a8f5b900e1afc43c8f5aa66b02ec32d850121cd4bae2f5871aa59b0b9c5c945018c6e124c28052a18c361942904c5590ad13db61738b989ce305e41e982ff076936de05d867b015e0e046db4b8f8dce2e3a6dbc0bb1e76016433d810906f619ec23b92ae9b3b07bc0f983649ad30ee45f4c6251a490d6e1ad814e96cf1ed43d78b6693a7538c3a283c7139f24ec3b8492191b623ea478c2e71739234e2e68604915f0b9c5d2480d87420f1c0b79466894f21f440a93ba88ef1734301442b85ce2e6a084c61b0ca5031e3398d688177016416180bb046a129c17788490212142c33689d113aa4e0434e867717b219c432d8bf70ca62f3436a8bf90f8213fc5f580c707f212344e989cf06f62a940fb88d30bd2179c45788f1085611da084c0bb094e016433689d113aa4e0433b8bd90f7204242828beb101a1444549480d81a604b40f192a117660dc437b930911ae2034a128152821319b425380bb01a604244908a93010e0392490c1450a25042633684a70212141c54941098cda129c5fb80bb00b219c433a86770f72180c9328bb31242078c33684a70cee2f64701810892431f245fb4109825619b425380bb06f62f8c11a82c305de211c426867717b2159402c89d113aa4e0433887b50f5e196c0848bf90dae194c5e68795225a0eec2f38f712966014c04b410982561bcc3d489331252202c42c88f5029e37940848920978f0c1c1da494395fa0f345fc47a98f821b0c38b44a7894e142c3d44841a4024cd48f847a9894e21043d449318032009c06047a98cea19dc288850515162a342018a8f09220fe43d48a88908302ec6d284a70cda19c433b80590f6a1ebc4208653230224c49fc866d0ce2194c33a86770a0a100c0a28da501a61ef43da87af12861b443ca934901c60204042885f018244e40ee8023043a050a4a1c1450ce219d433b8d9d0502165c1fc801912f226f43b1810b07ea419a498c66d0ce2194c282867717be27245ea8bcb27020fd43688d570aa210f4a0f8be89083016405d84a70cea19dc28284031b4a19b433887b90ca221041c7893113c22f745f38bd127020fe41fa924d236a0dc45db4931871e46044a1924d12620fe45e98bc717560fd431b8371238124c68e28371175a24c45d449439b3a0a042cb83f9137a24c61fa86372435210633686710ca236943dc8bdf13924e041c7924d175e0dc45e58e7107ea47023b1c7bd01e60492253c66d0cea01643018da50ce219dc3b18653094e24c42f5850d12b22a2c54486d5152e13fc31b84031b6e2a3a253c66d0ce2194c33a86770f6a2f6c4ed8f6d179e1b545fd92cd108213fc2ac840317da0fe4930853d17e6129c95e484197f62bfc1e689430a9221045f949318cda19d4301837b0bd61f1c33686710ca619dc32d920909fe24c43d792c58aae15a2498d1810bd61f1c96286f103ee4de449852c59ce24a12904c677178e0dec0fb84ff179521062a7933d241206141ed47638ec619dc5ed849117ca016433a86710cda180c3298bcf07ea143c89647638cda19d402c80bb0c061d8c3e386770f7217ac8c092eb225a2a245e388410a0e2ea49628bcaa5d71f1c33b87b9151a2f4c4208507175a2f7c962c6f3069e4b123b1c7c70cda19d402c80bb0c0619c433b87b50f5e196c3dc865325d617ac8c09403225a2f1c0f1837b0aca07dc5e5926517521404379812b258a24a449a885911ea21fc6f283e505e20e643b18bb925ca2f42a01d1810bd61f1c5e98bc903c60dec0fb8bdf24ca2eb428092c50c6e24d45f3887f0ab60f941dd8798a7f3156c1ec8798a5d7016405d866d0ce2194c33a86030cee1ed43d7865b0f7217ac8c093f9225a0dec2f587c70ce219d433b87b9178e2bcc0fb810b179649945d4812b258a4bac6ba53f9a30217ac3e3828117a62f240f1837b03ee2f7c9328bad0a024b1431b893517ce21fc36b8f5b9eb60f929ead2650a254e76a1583e48dab1b545c753798c6e2f72984c12f23614b960bc886083ef07dc552524d8702087492652c58bd645c2932c21d24ca0504987836b2212083a950c21d071249322f6c3250bd9499610e838104ed495e0258124a49b0c0c1b2430b8f5e1ee41c7830aa27b0deca8a510983e60fcc35d8596a02b25544ac85969edb27644ed85969b3b26fc4e18596850327144e38596817719b405d82811b3a14445fb4d9d8cee19b41408bd9017601642838beb07f219d42018b610c0e36b41bc91c902ca4d22140c2ed0cea19dc33680bb0a0e100c02c86070a2208141408dad0a1a2d6c7b686c497fb004400d8895834e0302404c30306cd14861c19408817719b402c867701762a4c5ec8b6100f6078c1bb8bfd0a0a2fac096815310122254290850b17c514861fc8e030a42108a5fec66d15262d841bb81e300f619dc5ec8bf71b5a24545f5866d0cea181c33b8bd9179a12349624227808a022205dc2ed294a19b402c86750c0e19dc6ce80bb0a0a100c5ae91090a1619b402c86750c0e2d6c33b8b590ce2089c1c292e5227a01d49a442278ca6405411340bb8f9652943368677050236b41bd80bb09fe2ff205dd4a505020dec3368dad00b219d43038b5b044e0e4c05d8512844f1b141fa91be817701646ce80d30f72050405d84fd0d760dac1139349228b)))) (q (q (ReplayFast.packedGroup 6 0x50cc04380e701ca075c067838d02ce06b45d3c11b018110b60aa89d70cd219ac33380bb00b210b430494330a0e1a542018d87010605840b28207174e2bc45dbc78b0cad2e9e35f86c306861e445bb4af1a12240824ebc15501760164057808708ee0e342838277135f21bc6c347618226059a274c1ef03da09ba140c3832199055628081551526199c3358669050212e427f840328664d8c274428182aa1404549866b1516199c05d8059151a50cc9be828114e2154c5448a91087a10a49b1942e850350cc29a8a950f922a343358a8b12b225548f9865b0f722c0454286f306e6001454b855115122a444dc8bc5150d00160f083cd26d600143d441558a0202ec32d815517462fdc3358bdb019a0a04a198bcf091a1d824bcc55928650a0605d8155174614045fb866b17b6033402c89db13b247cc33387b917ca0794a19828115fe154c5e78bf3087a40623f3c48d285d0a060f18be50aca042c580913d176a53b40958bfb029e15444018bf302e21f9a0aac7af02aa48241bd8155017601644bc86670cd619a4a1985350ab6154c32b843d0d2a1784a39828117ba2f9c5e8901917e90a0605d87c105021b0c38c8933125622c44898aa9172a2eec5df8bb9091a39d2140c65b17a62f245f08281177a44a44dc49798a0202ec02c87b50f5e2f8c5e6810912f24fe45fc497983c61f243da854312f22ecc7388bc107824e7455449798d86078c3e486f329921c5c083892b259a244c5548bc08743161c2c6867882ab05541bd83a088f7234455243a1817601643da865b0f7225e4333866b2866155c27f84df09a6195c34a85e1135e077c4eb86bd05e20c1c18194ad07422e945ee8bd1091a11ea1d0c7c9079a0f9443c887510b6218c6f283a1174d275e3e486690cce02ec02c87b913ae0f341f28879125a42cc38d941f0de25214a5e91f2935f2bd457c87c903ed25e6280805915fa04245c78bf929ce0a0e09686f103c61f241e6936b283221e4468892d135d05561bd8283209a19ac05d80590cb650cc29a8551176e055457a897912ee2bcc57d8aef0f9247cc37989b915e22f161ea92f093731594736874712410556333948d2866154429a866b03be2f1408587c906b60eec1df89b925e22e9c5ca8bbb177e04ac066856502e205524dcc7b51c5e26e47548e4b11e12f160ef866b0cb62e6c5e98bad17922f8425380cd0aca04ac0b8848d18c92ede82680bb00b21ee4a428bb715da25e417291f316022ba25dbc6670cd20a043dc80bb286614d402c810b0f920d6c1dd83bf28a62e544dc82e516022d52140c0bb00b21ee4140842d16030e046db435b83be0d6c1f244a797a62f242148be085070dec3da805901764134333866b0cb61ee45e2828315da2bd44bc897716022bdc3e481e3019a15948f9948d1b6e2bbc09586f327061ea2141cbc50f6a016405d904d0cce19a433581df094e50cc29a948d05060eec1ed93bb17ce2edc3e483e5021636129ddc1df2776042c5cd8bd305022eb49b580cd0aca0c1c095887d077205a40e753bb83be53b45d6936b1b0b04ac6c244a78cd2199c05d80590f7250cc29a948d094e275c6dbc8090282144a253c6690cce1ee4253810b05020f34404812703ae5094a5944a783be19a433387b50f7253b414084a710120c0c6db44a7a8ce2ef4253936a978b1ed405d904d0cce19ac32d8bc515da2bd45808af70f92078c17280cd0aca1b0c574948d07022bbc09586f30e2e4e0e4998929039e2164a7181691bca2bc417883b8978b1ed402c80bb209a199ca198535291a511414183db06220ee40c2855e850719a43358667178a042c1408be7079a4bc41414bc58cd2199ca7089d7176e4bc40958bc51aea4e0c9dd54e183be19aca7092f129da519c141c1df17362f4c5d68bbd26d603342b2812b02de0a0aa22c0bb07022ddca76842d885a2d6a978c6670f6a0c1ca22504d8a0202ec02c80af15fa0dec5f187c903c6042ca768bf9179a04242a28f5b17660e0482683bb07aa0f942538bc0a09b078c3e487b50f5e1e5435f92f117d64bf417f832317820efc8264f5b83c61f243da87af025653247ad8d74a9db042c0f183cd0a8e4dac1adc87910fa201c40a835a937326dc4dc91f2a9cf13fc5f554e18cd2199c14086c30cd2199c4eb941f0f82532609586f325e90be617c83d0a97b0fcc1f7820f139152969a882070092039a966c179259952164d68d9d070238d2a3ec36706ca04f41174eb187663ac41da547382f20f4c478546787822ef2a29c6670f6a0bfca22c8f10766060414b542983ae0392a0fc9b5136647ca8c3c1d701c5275e4ee89e10b2d23c633387b5076a0edc0f98307052e009c8f94501817614044eb8511017614044eb850d00b219ec05d84771e7617ac21590e707ea124c91748af846609da280c5010a161ebc33d80590f6a22bc08493f9017619ec05793790176140433d80af028a10ac87384932156500c28288f107ea3db499e80d11b82461aa01c10b07ea41aa457c0bb085619ec02c88af2542439c31b83f5092648c29bcc7bd0ce6035407280e3010a3fe299ec7630096021406f53358b1e19e2966c7b507a6525c5f481b29b6f07441dc45018cf601643da87af266a04249fc80bb1e7636dc89e92cd21ce196c28088aea66b02ec79d8db7227a4b34379812b0cf601648559335115e) (q (ReplayFast.packedGroup 6 0x50ca1adc0bb06b61c762ab943286b71f241bd81df07920f9443e8815286614d42a8835b0216302460e80b1277d1c664bd897d23e518d609480bb00b218d461986670cd219ac32b8c0f0c7a50cc60a8c0517ea308231ac6670cd604a405d80590c6a195c38c8c1118362c442469433291a50140d88ea48e33199c02c86570c6a19a433581290176078c1bd90c310f224b438c94330ab2305431e8b048e3302ec3e0812900b21ee434a85e10e3245c43618bff16de27cc4f78b0123e518d633386690cd604a405d8059291a195c34a85e10c6a304460d87c906f60d440fb8c2309fe30aa31ad4330c6a13fc60a863d18161b561bd82828c6b13bc3e085350312157c6098c0906f618f4584848d26324d94192894e8a031ed43dc84a90a0113be1bd94ec88f7404c151901e885b189414a412981760164336812918ca25bc4b68ae527020ba453f842d02122b1436a8ad9103a2acc1b9847b122a29d223dc7c9079207842a280b107ca21f440a819b1a8a05a440c8ab8885b19b433b8ad10cea4a84573842d09fe2b14a5884030c7a123492a442d8cda19dc5688ad91c062b12094c66d0cee01643da87af18ca04a46d28109085a1b542ab8a670c6a1e640f187c906f64acc46b442d80b219b409481091b4a31943388677017611ec21690d51932330c9c083f509de156c6ab86af0aaa326465a8cd1087a488a277c6770cda32d42468cc301a62d2c99e940288f719b4632805908ee04a40848da50ce219d433b80bb0f6a1ebc3dc87c906f611ec277871d103a1e8c48ac55b1bc9207633684770ce219d433b87b927a91e8e3e4866d0cee1ed43d7865b0f462ccc59f8b1b0de61b5c3ca8d5707aa14d42a88b2713722d223d1c37b0f92042c1a88f5b18811c763ae871d07762e7238ecca30d3a0dec3e481e305860f9443c88d1125a2a9465e926518921bcc0958f7121661c5ca5985e90d9a33743f4892489df19b43da87af2702292c517835127f2263223dc2e90cda1ed43d7838717122e049c083f506a22bac2ad8d570f320ca435791bd0aaa14dc5c643518792042c2a2835a827b0f24085853b06b504a6632866d0cea19dc05d8059254204f465a8cd506a213fc64c8ccd080604a21a8c66d0cee32d46618e03193104f602c80bb18ca19b495081e31b4a19d433b87c906f604f423d8351196e13fc2018ccf154a0fe448a81f711ae107443f83e5056e486a1a8c37b03c619b433b83cb26d621e44688635270213fc1bd83cb03c64dac43c892d11a21f2433686770cb61ee41a886f1025a13bc38d841728310d4634e837b0796078c9b58879125a216c40388750f9229546558a570aca49346288b2b0de60d4231aca3d154a13fc52c447b86f6078c174866d0cee2e445c392f326d613fc43c847b171504f602c866d0176319495082e908ee369433b87b91d261c7409e8cb7198a326c9c083f5091a44b42f4869d0bce18d49268c588c6b19b464d8a6914d60dec3e482c3025648c415b86351ee2506440e87e919b91c76336837b0f92078c33886750cee1ee41e5936b10f221dc49689130e3a1b0c3d494af0f461bcc3b8854318824994646471d86f60f2c0f1936b10f224b442d88d1100e21d433687c91b4a19c433a86770cb61ee45258a491946291c55293810aca32f434e926518921bcc0958351a2e20d4447a94e31aea179c2f4871c9d270dec0f18b9117124bcc9b5887712262e0499682ce9c0718f41fa848d2461379636b8d569b6f01640844d859d261c6a632c2eb01752fd61fa923097c31f040ef810b17bb1b0ca6447758d861dd25e9c1df28212efe15190b6973b1b5c3ca4aa1a5623f024edd4b72969275e159829d207122ce1e9874091270c4418c827890330c1c4304741860e50ea38ec0eb0e821b82280c3070d7910b61758a66870f0bac17489a6827b0bac53641138f720504089820f07de4e040f781f306d5044e33886750f720fcc884938103de0daa05dc059022610b405d86010f5e1ee41c7873b0cce50cc5db86948177044c28880bb26fa10b4334866b0cce044c05d87b90a0214149bb948d070e100c09e881906ee01ec38e481996a22d4c102837122360b148a7413d86d2075c09e80e3044e0392280c42d0cd219ac08980bb06da141439c83870806361c03a850110321c76172812d17321c745c94819825a2d645a9871d83c61bdc0a9931f261114061c28112885b044c288842d0a16044a216c50101762e8408987bd0f5e196c057842d0e3a19cc33780d501ca038c2829379010206fc20494990886121238ecbb317b203342828beb1c062a82216c501152602ec05789d513a2044c02c87bd0f720e246dc842d0ce619bc06a859701c6039402281bf061910b6280811317c602ec2828beb03c62e8432d8bd9085a01d4701842387f204b4a0a88ad100e224c468814d0846130c275442d8a02044c5f180bb015e0e242828beb17b20fe45d080cd0f7236e46e0812d03c61ed432d842d0b9a4d1c38e8e0328291c762b188ad1166234440c84eb02d2125c24c871c885b02ec05781130f5e1ee439d8279066e10b41f183331e92052c830442d9e72472420e91b482ab17343034113822614340aa438796ba0b945ce41e5826a0e1ca048167063e09e2089c155017610b44ec89db03ca021c07281d7071a059c089811b29a110b64eb8155085a) (ReplayFast.packedGroup 6 0x51740728d7900d52d3e1c9831122f92cae337933f15cd2b465688f1b1e4610647904ad1a3ce107c6084a9f953e3d447a384191e992a7e54f841f083a47b254fd1ef0836480a52ac2d3148d284e0f98b2a92db0c5c3ca49458d762ffa371c5a703f909f619c878f067d07962d2935882bb3d4c094d20b083a47c2070c0e105ea180460a40e181c214440708087269203841c68087025211dc5098eb51bc60f645a74129810e0e344b687b904ee05740f28b9d128a4fac54f40e181c209f40428129182a099489c442da6e20acc80482b126e10e8637285ba84fb4d24070c7af0dc61ed4070808505ea1b7460a8b670f2a17346c083d504f90d467d780ba84fb10b43da87af0f26142c282855118320e8425780bb06a23ebc59f863504f9234e312948c81c31ed43d786e311a61b743ca83d5085a1e4c5b3850b0a0a154407080e728520e8431a830d095e030410080bb06a22cfc13ec2eb04f9234e3718c27285251743de8d7901ce0c3452a80c10402234a13ecc0d091a318c6518ad1182e09f41fa810b20592cfe59f849309222cb259fcb33091a2cfa0c3c1ed040200b2070c0d50aa2061c0704c33a27a3f4454a4c0d990a324c62e8ac5181a3234085827d093240ca618d1d50832104c8da4c2f8216077c616c37529912c4e5898afd077a2c9a5d7c6f1175d30ae00b80250181309e3da87af27f1061e3de866f0ce64cfc0df848501821c3400a818692e32dac4b84c23a12a13048374c0185c20dc46004c21864a09da4ffc2030ca51b8e37189fe983b0dcc1bd8aaa96d70dec5b549ff93fe1a3460a82f4983716bc32949ff8c36306c32983d911e21ef43da87af0b06080c4ff86e51ba203543cb80bd034e06b407281dd256a03ec1a04c1b8c36194c10185af11a602144ff857b18331ef47fc806091a709cc13c80e7070252744694c158f5e1ee41c78ba6982710447fb4c11883645b2607d15718173c6420d915a978b1ebc3dc8ba78dba1cea589c3c9077e2f0253ec3811b3a2c4a404c3811b3a0504454880914f92d3e5e2894582ce0c345d3416f8e8a05bc3b9c9450ee5284e3da87af14ae29fc3ca40978b92025a4b8ca1312e12ca65a783c1079a2ca25a7cb4f077e31ca604c453239d301e2a393e282bb04d40ad815c960b155c5824b2b965600b254fc7bd153e4f441194bff820612d25facf450822470a5e2c135153d2e7608c816697230f341ffc6f306e6032a02ec05d07fd2e361e680ca97171a8c6794b8992f2144a5b5c37312b9284e1b88a12812f017404b4b4b8b6a193a595c7bd163703ec10a435583020d52588c7cb07c92c3e133825d06d12c2e0f980ff25692c263e483e491e30fbc4784b0781f20492582c6e70f2d102e2ea840a96070b9c6074b0188a641ca575caeb0d121a0c7bd4aeb9ef21a1c7c448f187e223c4573c0d50909032e3e480ca80e703440394ad9858a0a12559c37315652ae63e48d8c953f01b44694a9d9b72530a53fc5b108ed29d62ea840293ff15ec4ff4a6ba4f2113c9214187830e35e2534ca3f091a28ca52bc5af08ed29563de87b50f5e37ac23b89ff8afa19e24e9c5330abd0e1e88b82c522950576099815d070d23c62c4933491a71ef43da87af13a522be3118440912b490494a840f24c50e1e4b688ae861b1ef4184c09d01360772035c06b080d0bd64788129017601643de87b905d20bac17a808300fe225433b866d01a636945c38dc121aa0e1c9c080e311a62e2c1fc850d02ca056c5c481dd1aa602745c6816d061a1264a558309238d234e3de87b925aa04ec04e816c912b23c402c812905ea020c103807f01760b8417480af0cd619a43338dc10c1252345b58f0c85eb4d2417a4425813a225217ac12911e202ec02c80e726a229544698507021227fc2c285d5084a0bd252ac12911e2016433586690c12141c2018d8694934c1c7854a478c4a0a5a4ffc0bb280219e420186250c360bd617a829d056645fc8ba84171e4927f606980ae93df029c0ee49d3a73e08ca3b0d2c10ec200b24b6c5cd0bae09da48ac6f113a523c6094808711af039406781d701ce0e340b3881d8236046406042838566457a0cec1a1018104a605d8129033a01f4333866b033a04a405d805928665234141881d11ae459c151829f2462559c8f642838cce5234a19866b0176016438e89790cae1a5440e8ea516ea0c640f68d81050624c407348d785c22a6c1fa8a9e903b0b8454e848d1535206617f886103a20d9a3bac6670cad1c663338295052e0f5405388f08c6b012c060835b804604921a8c2cf0f222dd2167ce3f21ba0a7c85e419d81760b840ce428389be134c6ee419d98ca04a402c87b50f5e06741418b0d02124fe4094819d18ca30341418b0d185e02ec3d78c310c7a078c1e590c310ee244c1679209183d0a0e6328129033a01641418c3106a204245c74351833a31940948c2f0176307c60687c906f60d42141cc650252067461780bb181a0d6c60f837b050613fc613435b8f821dd20cec66b025202ec02c863506b627fc4fe8c1923e6303ca19871d0f4614d42a88c21161e30b408583c90162067440788d91cda2f14603435b8c6a04a405d805906b620741de87a310321c6240ec37b03c61f241f2887d112e1e8c40e866b00b22c1c38c94330a6a15445858e6d103120763d18b0490332f1458147a38ab6))) (q (ReplayFast.packedGroup 6 0x24421849e393c6360c72e8041083610642068d231d7e39dc2e8806729fa13c475584c3093a231444483f70b3216b46d7826b0092182428480889c1b064c2a6449d8ac2158c076849c93c7278c72e4def86f64bd24f1c9e321d6348a6e7c1ab2749278e4f18419081a3afc73b80612929278e67884191d7e103473b8df307de019ca4a85d10e1a53f4132826d01aa1e4c6e7879d1c4e06fc99d80f303ba37bc95a8b0b058a278c1a38e0ca1d7106c72e40958b5a025286ac82d291143363b485a30c8142be1ef86fd0f7d427e3eb936726da4cac95d93491bbe1b5c38845c78156171a82ac07120a942562fd85f50b2d42462b480d50f5e122282ec05925753c1694d82329c2f458c8b684171e351fae78287eb1c2d41562ee84069e0b3c24781840f1e09406e33692bf20360b6a826c5850afa182281cd09f20e6113c84350278036035c11892be8d671adc35987bea0431bfc3df86b709f9407e1d59486a037035c14c50198ba608c280bc7c10e8a50d495b8770a0271ce49a250018d5a1aac3df4ffd8fa64caa7fcc6f125d53fde2d7860289db042c0a7931f09d93f4637d86f90b2d3f063e993c90df21b4439d4fb587164fea7c4c7d70d313e0e05681b28aab03542aa80e280071914a2480029ef700942214555a8020354727866b090e1f3c34b869915761744a8f8554895b12b42aa4f798cd6035495d86970a32121a7a2c5a911021a8c58a4a75880629d4769c5d90f7d3ad66f586029a1b34343054bf597ea4732744c86f05be19dc53a4e7da9be00b49e2806505bd39d611b824b223d38be29c8499251d379609a8166982b30548474d0d84de174c3014cb59da64912624c58700d530c62bd9536985314e43618ab49237187432848b18bf617d49a5468b8bee17f49a5451b8c0211e63e98698838f10a433087c30c6e14f43a1868b1236225c458851b038e11e260cc5cd2a4d3056835840f20ed2d361e08b4c9823475461891bf081a47225ffc5a31a190d2601c834897fb16b465a4bc5835a30625c7c7d12589079631781e494af1a3452b47418ea61d025bcc70124992dbe1ba8fb491a71994a0a413b8dfe04ea459c5a71d110a06380828091531d4c45947938e0e22a2372c5dd23c91b861f892dc84fb07ac370411396f20dbc1bc8c4281c309f407081130b9a360437287930a220bd23c9c79317fa038c06988d306a11b5e02286d68dcb1b9462448a38f7a392c45180e2969f01148c3479381c2044c38cc68d1829044e0898bc505e91b5e9f980c08a073ff4156cf4508b6118c2258fe882b3112c8db4113822609f4070866d18c61ee40ac86e50a050566156815902261ce434a4015802a007404442ad84fa1ed43d781590f2a0594089866d02b2038413e8c6305590566089827d01c219b463187b90c9a3aa40ac85038dae1b7471781651bca4e3c1c9415984fa05943da87af0a061e5c089866d0c9a1c640ac8e4b04fa1a3433580e118c61ef45a780bb059e1c742a8850500c62dbc0449391002a12c43c98c28969f1ed43d785030f2e044c0ac91870cda19a413e866b261e038463187b907263044181871d0aa22ffa281c113061b1e44a19415984fa1ef43da87af008a03745fe8159061a077428180c0855b1ee45a78b8f0a25044e13e8165055a09f437386dd1b6e038428986dd0dae1b941c981410226318c73a42ad9d6a038405742a7855a39f480482a7220d3ad606987b50f5e36dc3ca827d01c21ef475a8159070607744d487ee9d6b038413e87b50f5e36dc3ca83d501a63de4a4f942701c209f40328eb49ef31ed43d78045225626a4032838301113d6e52c8a610932292a7a2cf45089a11749134f459fe6111c800401f802e007c0444f2180ce3702754c0491d251e4e813879308323aa47694f0d881a10648fb4f0b8baa11f49874c6380ca318a77dc54b1de323944434edd898a3fb2769d2910986429275ad36d18c53aa626084cd1d6a08f484b4793a04e1e4c754823d246e491275ac4c1099a406a754d017204a08f48384e938b6e081a5fec27d0f7a0384022808900c61ed43d78e9317fa1e5a749c27d01c2011404487bd27ad1d8e270876284fb09f40734e7d855a45ea73ac3850f6a1ebc3dc8de506d60c443ca4bff8726144c6088bff041d38fe06685651cea05c4a384de59bca0e4a2ebc5d704590ab615682a927fd0ab67d582ad2179380e1fa85eb085248926f2c31706d52e0e5b1837316a52de65c1837316f1377653c837b16c5374627881049b1b3b4c2078edc9aeb107420892669aa72bdc1df8bbc99e752ac9cb41c1a15e070477d4cdda09e4174260905486af0d0c1ab8340996b16942cf910c98e716842d385ad24853196223913e98c7175c1174c5998b2133426191dc98b3470c26291ba984f309c7748ef109823be2613cc27099a130c7c14c279eca13147ae4c198096136c5834b7d802a39f25b3c6a10d991e4e8759017098a43ca13ec0e10f6a1ebc60c8c270b9a2df4333866b0cda2fa417a80bb00b21b749a88b670f2609f45ba4b6d85c22db213ec71d0e722dbca4e822f26a21b74288863514f609f48849027185208dc03d823f1dfd312636e860898830784378837901952df661380e10b9a2df43034c278f7a361c2ea8c0c98331ef46db86690d1a30346c34c158b9a16bc3034c1186760dac1c94c0da852) (q (ReplayFast.packedGroup 6 0x208441488bf0fea128c00680b28967011c35085610ac603a401184a3119220ac67a8db11a6d126e673951f09e2161c4f884af272e05fc07e8d78848f019c2ce868909ae384c3898257048e23ac2f988ff109a22fc4768e4d2a3e13c42c385dd09664e5c6dd8df701d2126a476c5610ac61a8426284a31ace03c418f8df691d7012403385bd0b8610246dd825d0a0e0222123c06709ae384c2f082471c9a1b06350802f117e247474b44d782ca33da123c5632a3e13c42ea8f89197908f620c8413083e3904685806707de278c2ce84b919e2393426984d72a3e39446b385bd0bba17546dd823d1c261c4c12386890be6240c47e86cf0eba2ec211ec58b0002278c2b0816519ee364c01f823d11da20ac4758907124a33ec3518df702061b042a58461089234dc7229569044d1b062de85850b3a1d74360864f0cf617ca67dc5850b3a1784366875d1f12193a67bc0491a6533c625c80670d4200bc45f891d19e20d2c6c98e971c26099c698434b805e22fc48e88c910561a8403383ef19ce16741a58d671be608d467a8d3701ba4cec6ec829d03f133c601788bf123a232441586a10b3a011c0248d670696364a48cc4f11cdd18fe30a842f25a218fa1a5c03f0695230600e8124900320ac98940018002278a3f6cd0b265238aa3eec61727c916660258dce89b722fc01744318aca1584218405189b6014224dc3471a8104ce2b08d82805f15842b186a1093500062c185810afa16642bd85610ac60004099841b0832103468e8ced1cde4c3c386806729fa13c475184c10d42126c462888901aa1f741fb92fb005e00f46be8d591a991f76676845d08b2111c6a68eaf1d0635e4292933e8267000472a84131c82107c68581331a6e15eca7e84f11c9a141c350930f00ce1c342b280d50fba1a243f688c9118220ac45b8cf5092a364c23185b71cb11fb62b085630946126c07480ed097252846b347dd8d42339c2c185810ac2158c0c481dd289a00bc0238d67098a126c3ee92f6826701142bd94fd09e23934350930f00ce1c3467385830b0215f42b285610ac604cc72884bd0936230445b8d7906121a24016849502fe112499f8e44826701142bd94fd09e2393498780670e1a339c2c185810afa158405a80d51af2121c184866b0d1200b407a817f1ace131427f8cbe816b4cfc23f852503b900062d780011cb202d4231845f089634dc72881331c8907f60d681b11ace2ffc7154133814215f49738db31c9a4cfc2928133119220ac2d78e590b66364c2cc82b31232359c0fe8d0b006a07fa099c6a119ce160c2c085610ac6128c24d80e901da12e46b3804b035a00b409281331af102d62d780011cb202d472084151a161fb441488bb1a511fb62d78e590b66364c3f693131a6d1fb62d78e590b66364c67385830b0215fc2cc8045056624646b3816103fa39440878e4d09ae03e45839397034213d4184945e821f15842b186a1097a043c6b8849a83fb058402284e1035a049400a823503f1043e2b08767097a152a05ac5af000239642d98d930b321fb472680b51ace1314076849d007e232446188011056227c97b810f103607f421781891a6e01ec72282a9a762342a05ac0010fda39342d78e590b66364c2cc8cf71a1600d405a8d37055201c46dd823b264e012c35085610ac6223c45f842f0936391425e8dcb1ca102d601a86a10ac2158c15f9313104220a445f87f50946003405a42a9806a1a842c185810b32012c678882119f600b404f8dd9055207fa67dc6a10ac2158c07480f7094637dc46488c310ae227c0ff82fd085e0aa41ca8e45270a376267bc6a10b5e39642d98d9319ce160c2c085610ac652540338047110a34dc67b802d01d2128c461889f085e391423f80f299ef339c2bd870d061133c62c185810ac2158c44788bf085e128c72280e911d302840164885808e1a842b08563057e00ec9898821105222fc3fa849b094612e400680e90172058497f47ed8b5e000472c85b31b2615fc2cc857b0ac2397c2788d6729fa1024437803f1a1600746dd9397047612e426981fd1ca220a43b388e90a9500062d7841b081a33c46aa85b30afe15ec2b0800119f6343c02182cd1a2e397c2788cf70812133497d801d11124e5c47384d31b063462166c5610ac61fb2000c5b30ac2158c0008d9700860b3473487ed89821a846918936859b010c2bf857d110a34ec15f82bd059a1fb425c84c7099a398473580511ad522162b08885126e220c444888f11ce10bc7308db31cd6360e3b3854a910b131c2668e6b1ad605845e240018b66160c2c0857b292a53f4386806709e200046748da3110a13346bb804701aa01846acc309267122160218937110a22dc694c5650d0e1252000c0670b0616042cc85610ac61304350849b118a30d444483f725f6252401780431ab234a40008d9b014211fc99c4d558b6616bc2cc857b0ac2158c7398dab1a3e53f402184f11d4e130435083f71a474d0c24d4cf18b0616042be857b08ba116c2238d5119de39cc68f8e8725ce11fc02280670e1a4cfc050946d0059278e4f18cf11cba106422d8ebf0b5e3b0a678ce5d13c633c420d8419081a117422c845b088e348c75f8e771aaa3adc7618e8b0ba2525423e94fd0c3e2aec27b85230f7e4be43c2864e8137026c0508486885f15942b08615085d094e1298e848863) (ReplayFast.packedGroup 6 0x1b8406a92e68f3b17cc4f188ed110a1e7456386c31592206e3e885688f3b00342b2889d18fa206c06a879d04ca03923cec0d528661e745818c9891db00042b28c7521221004a1986028be700344f188ed069639546438abf06f617ca476c00d117b3abc22c8e549177003445d80a511da120400089e3092615a43d385610386158c3ea87d70fa233346638cbd199e10e4286864f15be0dec0658769117912062b18c810a1614346478481158123b605289e30ac623b448188b7191d240e25c856311fe22dc28948ff8a2215a43eb8493199923b636185690fae1f44475cc910926333a45ec76b1d6522ee05288b98aca158c63b85630aca124ca198caa916f1f542b448b586f639542f9c41b0be522761bd8762910b13342658e50903750cc30547638f4e070c0e687a11b0918ce28384ff0ac212546608ad709030dec2f9837d80ea500205ac07b01690d2e75784c71ca902d61be85f2814b02942b285610ac602d41a58c8b1952124c7278cc686971494291851d016a029429a800113c615942b1854f0ace15442a9834b0c66120464f8caf09260fd43618cab19ce39047268cad082a13143008d0b1ace018c9c84481814a02d428e854f000218cc4f185350a46159c2a885530696158c21c87e90cd6120423b864f0a221d8c3f6c49319791d8e3f6845b08c6393469b84c51ace012c3b147ed9cb2130475347e981aa1222319c00d087739bc2068e5486970fc42b2856318ee289c6408c91166210e43618c8f1fa21444560810b0696031c24481db0f7d0d2e0e185630d7a0bc4183880d18b502d605285610ac602d41a58c8a816b02d41a5c5250a4602940068567069611fc23e843b0e1a53f40ee87e919cd10ee2e885d919da1efa1a5c40314ea174467640b5814a15942b08563195211f42b38493198e02d430f8696816b158c2b08565195211fc99f80e2814b0034000834b016a10ec319843d0886029472a8ce70fda177424447ed8f5e1ed433585051d6918ce05a834b015118662e88488887702d41a5843b015302a422145f38f4e070c0e687a125d910ee05a834b087a10ec27885f303b61ef424445f3887613d41a581dd014a37ea21dc0b50696278c2b0843b09c24cfc21e85f30982320c22e8cd9081a177469d45f399d218642eec4f908fe077221dc9e3016a0d2c21d44958aca158427f8ca08877158499f8443014a10ec6bb8d47099a117427f8c82887716a4260802f118a222421d845d007a0fda21dccd903ba13e42068d3a816b0d2c00689e30a3a148c29284950be610ec27f85670aa2141c28285530bba33b475184c1005e231444480b5001a33b41f88001002e1fb432c81dd08fe120427e90210c651fb600680470c7f106c68e45dd87e2000431f801709b6177402387e91d6a19ac3df47e98836335a2eec01709b6196409284fd01ee17442ee463f800218fc22d87e90cae33ba3f4ceb50cd61efc27d8d788c7f0fc400089e30c7e133497d8a231106103426d88bf005e33a4734847d0f7d18fe6bb8cdb09823ad4511866b09b61efa05acd7d25f611742068d4d1cde13e405a4619881a39a22f9c9e3000200341a584950a460fc422092e709ae009422d845d1aa2353466c84db25f2154432745dd8d7a165a24ac5230a3a0d2c1f8800d0002278c24a84b91caa339c72684c51ace159c28385050aa63ad41ad84410cd61efc26d8017802e00a4092435b80260d6a26dc5cf0dfe165a24ac5230a3a0d2c1f8800d0002278c27f85670a0e141472a8ce71c9a3ad46f5802f0c12232411a87e909b6125426b8a230cd6511c2cb44db99ce39541f887a125f21bfc38384f70b2e4e9c5048e41149a25946ec8ad91299125672c84631a6e4ba4973434b801a00044f185850c3e188c1a58439092a135c22d85670a0a553472a44d78aca13fc2a8850518ea126e63f86c318f912560068ebb1cb2103420d8e73292a347a1a5c6230c3e0d2c000800d1d76161424a434b8c46189c2c2849b069512ce65886c31965126e33d800d0002278c2b084ff0ace14143018ced1caa1efc22d84f319061304751434b8696188c30f8585000212562b385052a990d2e311861f0c4e00344f1856119da13fc2b386910f7e32fc2798ea3098239520fec45b1ca900364f1800d083210dc259834b0896118c7228d3701420aa40fe8e4c855313c4269851d1bf6163425741fd88320aa40d681fd1ace247426284da8553107c154434b896610dc1f789e3001a10642b08563093634dc26b8e450142125445a88bd117222fc41588fd06963934350802f094607f425c84c501d203c46b38df7009607cc18f831b024a05b43f68d92869713c41a544958d02159424a44d78d021594217889d116e125224dc4b3086e278c00684190d0216742b2841f1a16019c24d8d9309ae23ac709871304ae17cc2ee89048937106420f8d0b0c32359c27088850936393230cc6810aca206c41485dd91761252259c43713c6003420c86810c5e16742f085631ca2117c08787671c9a18fc2788e45083e342c7858c91191a1f4434844378832104c720434b8ac2158c28e8c8a848f239c2a6423d8aca158404c8619086d06be335936e801b278c2b085630832104c20f8e591c82342c11e82471b26126c72686a1069612f42628e511ace058402384b3024a06240d681af1a6e38ac01d8cf50576)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b8e2e894fc8c7f00342b0856319921584006856300021cb498a852d998e124c645400d81aa0032259c5b50b621a4221dc43b0c7e395224dc45d1aa1117e20c8ea319da12ec3df85231d5d10ee20c841f1a1505be2c185950dd502a60b780a8880305bc23f87bf0a4602a6728845b1d65003605484b90002141422f800d08920ebc24484f109ee10ec0b7840108ff339c22d8cee8893121c23f84d70cd64a8424d400d88be003428380a92932112496d8487090a19ac278807909662a6c1738ac48893141425c845f001a02a428394990f4e0ebc24484f7089212cc5648a730a8e001460e83df080112ce00086bf0f4e070c0e687a109662cdc58f837b0782388c20f8ab889671afc22c447d8a8e5194603445f83fa02a222cc10b1bdd003605484a9001a14d42b4416f88b2117c72c400d81525264006850502de11241d78488889313dc23e933282df02a4a4c800d000212e428283af091213dc278816f087716d4375900119d2339c26186fe82df12e40b784018002400437587bf0b62148c75784191ca105be0008ce919ce33bc261845b19b64e6419a8ce4801b000425c85050a0e121c24281fd0cd613c4a95816f00f214d42598ac7166a32740068c5e815310042b0852d0152121c242866f0cd60fbc27885050ea200042828a7f0a0e158421d84d70926297c2cb443b8ac210ec2f58c928877000435f87a70ac2070c0e687a11caa1c54751841b1266130c405814d1585031e2f58e3881530fc429684b9000202a425a84f10052122406385b1034510de2d886ea880319cc2008488815314141d78489080202a21d7c0010cd611f453f81a3886e10ea054c1a3091213dc1ef87bf0c4e02a42ee41a38a0a068c24484f70832339c3df86270bc213e4283852d097200042b085690bba38b43bc86911cb21d6c340949b075e2b846688b4918aa334c30c8be08347122427b852d0002068c6738e5508921efa0d1c48909ee141c25c852d0a0a000420d86e30f7e11247518d1d098612ec6be8eaf008e177407981a30249112631383f10b621122371cced0ad216c43018e2d25d114b6371852c8ea333442498c948c330dec30c46ff8d5e1ac434e85610ac62a9c6748ce119b603c4251832f1192338c42b8c688dc7163499f80608c330db497e85f386e62ac2296c4870a0a0bd2280c0010d5e1ac434e84930d1215842b18e831c0e3a8c07884a31186227c217823d08623aec6f494911a99135e00085b5096711fc24dce87088e396223fc44b08b639120bfc17f005911de0e9847f0a6511267bd85968697120c24287b903ae13f20b7c52b0a5a1ed4a3440a58a8e0036085800c80f30614a09400d8392070c0e687a1078e05bc03c8198800302942b2856300020034285834b08ee112464f8c81092606bc65e447783fa15942b18caf1922124c0d78cce889300342888001014a15942b1844915822b3424981af15bd11260528001001a1f541a594990ad21124230c5650ac62cc459d8493035e2d12224c535014a0f3408587a50392070c0e687a1180e1dcc03cc813100e053420d807900f639146b38e2b089610bc19888a51b2620ac371434b800202941a541fd8fa212a2006c001014a278c2b28563001a159c1a585510a9e112423081fd193d118623b89e30d86118223bc5650ac607f465644618aca158c0fe8cae8893323c64886c319010d2e2b085631916158c2b085651952124c0d78cc6801b00042b08563001a322c2499433198d0036052800d28d615a2006c8b9000311842828507014a00044f1834b27e61f44224800d08ee126c254c5510ad1126e2b28561145a31e45158483090e13dc20081db26961efa006c461001a278c72a84c11d46103448c44778aca158423b8a570cd6355c26b8c788893029400689e309363954722844914ae112c72c449b88b2130422e8447099a3a0469f8d6f178a39fa224c0a5001a000472a8ce71c8a112c22684491cb234dc728877b1bd61efc75a8c2b12621bfc9e4434b8002118428280a5001a278c2b284a90f5e159c3eb834b0c061744241849b09260fd465b85431ca112a623085050a0e0294006800113c615942b081c3096617cca4c861918fa2b1c5188a33166a327408585470ea21ee43da80c70a0212a435e8c5f05e220323a8c483090e13c420081d30b3214ca30cc5650d8628d45648c7f166e02d40858b850ec60dd462283df02821c1c53e87550cde1efa2f9cc950d86325a259c00109fe118428280a5001a278c2b2856107ea3954722844b089a112472c8d371ca2295c2f9855f035a359c2628e4d09e2120c25945f389fe339c28394990cae18d43aa8d670f7e13142798e4c8b331d443aa859688c31184282850709fe029400687a70aca070c31985510aa6166437086191596329c2f98b388dc31e9c0e18abf191217cc5974619814a1414230800d0c6615442b381fd83fa4dba2f9c37b171907f600680010f6a1ef433592a11d6a07f475d4599994a321c24981af1985118628284ff0b3211846434599801a13fc283850508c223b445a8abe88c300340008565092618642cc88bc814b000405288bb09fe141c28285f30f3a11842b284930b321866a198ca28b3315a43d787d70c06035430c446193c6029445d84ff110a141c282879d0be60fd47288d67097a117c2308e4d1cb234dc278861f0b32) (ReplayFast.packedGroup 6 0x1445b800d000202a49f9949902f611843d585310dd615f49739459066a06d2054c1fd000a22dc00680010d7e1e942b281c903861e840c18507034602a421c41a3a86654aa0c1c00d117100160068001000a141439681a313e210ea002c0010a9e159400685530aa2159c0028b2d16720fd40c18ce70dd60bd480040058a9e154c2a882810a0e00042b287a7001a0ebc6af844915962b5456980050ee60db497e8aac889300042a8854f0f4207340e181c90aca1e943d386bf001a14d422486ff1b8e0f341bd80ca8893329c22c8cb8850300042b187a1038607242b287a5001a2cec63b818305021baa1d7c00d00021afc3d285650392070c3d0854f075e060e00085b50afa003426b92e703050a066578c9f0d7e151c37f83cd159a1444656828101960dcc6234439965a0ebe63f8abd0dfe31d210bc55125c5060e10b849b1cb105fe0c1817e85f70114474421788c6116c69b40c79de2153205ac5e107fd0036063800d00021f5c3e8856728d610e45a580a9001a1f5c3ea8563016a12e427f8481191e17ac64640b5818e00342b387d10fae1f5405a87b10f56000435f87a50392070c3d086eb0b62085c28382fb034613c4a69847d08920ebc64d8b3309de2b1223ecc9d158e321c594847d16690ebe2f584491caa3abc25d8ea285f7000400687ab0f6202d406387d50fae1f442b3946b042e1bac2d8817b0bba068a10bc6eb0b62158c6478c8d1902085c24b92bd01aa20ba10bc5631922151c2f58eae818f085c17d83af018d11de132860a875f13fc28680a4818f00343e887d705f60db410b870b016a00042b086eb0b62159c2688507075e11fc97e92cb128a0c742b0837b08ee2b8c57083c1018d122600086bf0f4e1e8438b42fb801a15842b187d70a5a0bec00687d10fae085c38580b50002122427f86ea8913000435f87a70ac2070c0e687a10b6210ec28380751c462b8217dc00d0fa2085c38580b5000213fc37585b50b621a1c3448eba842f00343ea85610fae1d4205ac00d0ac202d43ea87d70ea2000435f800d0d6202d43ea87d1042e141c2b0861905f511fe1bd85f285f700343e887d500021afc35880b5042e13fc1d787d70b0e15fc30185070ace1abc2b0847f19a60bec571447f8f4e1e8435f8717126a21fc0e18b0907761abc2b0800507960f0423b874115f511de2b08ab718de0bee2f5889d1d4612fc75742178f5a1e9c2b081c30f42158c6658cc905f6085c2b1856106da02941b99409189d0bee2b0856307760f341e08b43254631aa065c77128562c2205ac00d0f561ebc00086af08ee0beca6992bd08fe15fc3d687a703861f543eb87d12a2e02a42448507016a2cdc5998a73163e2cd42f5837b0782032a05ac5870afe180c00084890d62164c2c684b325fa20241b680b5099e321ca768ac6899f000435f87a703861e8438b893510fe133c56283cd1621133e00086bf0f4e070c0e687a11c4601d421d40b59592327405a8b848967000435f81c30f4212cc6448ac9193a31140858c2c8967000435f87a50392070c3d083cd0966133c643847d158d133e3d38773089112ce61e8c4309de2aaa244c7a70ac632046488c8f1662133c3b98281187d11fe36c800088ef120c23b848685f7159c006c0010ad2137c17d800d0ac632043f682fb01aa393c98a85d129fa039217dc5690002137c00682fb075f15842828cc10a0e2b5c00086bf0f4e070c0e687a1075e18ca17dc5050ad21544a4c8507001a0bec2248c86816b17c405a4449957e000435f87a7038607343d086e1075f0dec20f8e2285f700042b485510a0a0ebc22484b30dd60bec23f9000889300042a885052a5603549b7847f091214942ee43af875e035422442fb80021bac2c68656814b15842b1837b15b900362b480a5001a00042b085630aa21e2c64592e90926331a052c0a50e16003425c80010ac2158c31f86eb0d5a1aac17d8ccb29322d1c28087bf26660f7c6368c53077e0dcc3b145018ac60bec006866b11d50bee00084b9014a1c2c31f86eb0d561ab400685630eaa526417d84970a861404335849316891406a4c87a70f42158c3df933307be2c9458c8aa906e6250449687a885f7000425c80a50e1618fc37586ab0d5e1ab434e8d5f0ac2158c28087bf154e33a467080f10946232442b82fb05fa0d1c1e3876399c60ca467245018cd618fc00084b9014a1c2c375800d0f4e158c280851305021d8c3b9c37300091d8e2498c508a0319ac0068563191a19dc3de800109720294385863f0dd61ab475a83af0a011d562b0800d0ac6322c00084b9014a1c2c31f86eb0d561ab42c687550cd61efc0ed847f19ce112455d845d19b11d562b0856319160004663952b0c6e396422e84471aa24cfc743463f801a134600085b10af610eca7e81a2899f32442778ac0892f158c59844618d5a1abc95e445fa002100625986ea830b16d432b414d830a1d641da40a5801a12e400085630c7e02940a68513191e23fc1fa849319ce33343359315200216c42a886ea829b003400085630a221cb45608493262a2b7a052c00d000212e4a4c8563028a144c390872d034610eca7e857b0ce612a405284611662100498a9516814b000439084a926661cb421d80750d7e070c0e685630216053440288cb0ad214d426784d1092e0fd422f8c91014a316a37fc3cd08f9)) (q (ReplayFast.packedGroup 6 0x103c92c84c320f5297e94584c3213929361f783f10cd6122a518c66b090505ee0bd94788a6f150c29b8a6494570fbc91e8f5f082e485a513ca4b05d6271a140c2ff0501288e505820f148528262bd85870bea058a4e7c7431cc61f0436188d9139d27be378837b299634e438b493d927a0d0a4b2c7d7279d22ee437947713e1142645d8b8081ff142407f80d300ce278c4b2905491770bac5ab40ff8a12019c1f789ef28ee036c9ae81ef10de4ae445d80fe93df1424033905501a6278a07fc3e101064b540b280a701fe50224f1d4771b820b7a4b6c7850ef61efa4b2c22700c124be2da890486d70bfc1b548bb8bb21c1ca7e45098a121b9448c892f11763e224b0ceb908d2352a4afc3c129b522ee284860b0ba224bc30487d7257522d645a94eb117524d63bb864e8a13019c05787d3125e1a642e8949529fa03542849144925f19ac79049258c3618743df4919923202ba07fc0ff0059246617a8856916f19b445b490785a2512c6334905a702165c31082dc920751340ee80e3017a4b0a47fc61b0c424f7a476c8ed164e0f3463848ed877e2d32474d477115e23a2148c2910ce24f7a44cc6f7025a2264a0648eb88a2473a474c69b05b5236e6398bfd21e2166c87746db8da21b6c2cb450f91b61a2428748dba45e1a1c92148cfa8ee1a6a144c6290769002615182c50c2e366400482888c0b18148078605119e401a465c45b1195233e302845b1fe1232e2259224800b1f4c002487f8c4221fa45ec0d5019e110245dc8b5214e090c86848b98d2a0bd432b88b78f9e1a6245ac24f1ce9227e6ef80c08fcb1eb43dc869885170e5c3f2828a913b0b14442c397172921fe633829501460b7a43dc61f13fd215e06982de838f123c0e348498c42357241dc135298920e628e8944905f20ec42482ee8c4f16e410344438c4e148c221480d8b0e15fc301446388d2118c8c647fb843a0b7a3f6c6fd1f691e9e155864710724d3a3d2c2c51bf91e762638b1c8ee739e496b87fa842721340f386a301d6207c3ec82131a811d362bf864e8b5716ac3a6476381424dbc3de8673037d1d5662b8ae48ea3185422586468e832a9c1208cf88dff07441da46e18ea62f1a36cc5d727121a62358c2930d5b028c4f746ab8a3e12ba31fcc5919b918ce4b0895f0059186624d85028c0b181422e8469250918169218463245d17ce30086948be347bc8f6841323d117762fc85ff0b2d15ce4b88a33144a28d4502896103c61f045ee435986b207722b6c5910b06195a2b5c52d1f923f3c2238fcc8a5b14b48dc844d236d14b622e8c088a4b162c2c186028a03451c1e583bd18c1135e2d2859f0b524a62268c6391909133ea548bf70c7a3352259c5850afa1812250c5910b06193a24dc58f0b02193a24bc5850afa180a10ac3df02720854140c6fd06cd086e180836282c747cc34940b9864e002a02dc039032202e2001c05b1cae000c15c82a302c634d2001caa70006384411f805b1cae0f8414084970436126c5a8449787ba4e14a8e8e4308ae34d2140c0031c222a9c11f805b0f7a2d5c24d849729ba0a0224dc0031c222a9c0ed83df07c22e4c1a383711bea2a0c13a80ad2815125e0018e1103b60f7c10d82e72a3a2ecca05848986e22a4a140c3df17520dcc5e7400387ba016c72b8281270a547469a8e4308ae12240018e2905ca0b9c1f082950572183c1928ea11b21000e15c82e717720efc1e080028913016c72b82812a3a34d415c83dd270a390c22b83e1172d0a0602d8e571bae086c15182811c520c9c1408e291cae0c946c8892f00150a061f083dd172a1edc3d883bb07820e5c5d2896d1be9016e1ee81d507c2016c1dd95111bae086c14f83e3172a38441cb83bf1bea2bb410cc3151f0609d202dc05b1a1238a4a88821b1bae2a9c0ec83df07c20864150829d04ea36446fa8331064a35940b38e1102960d1c54c4219954e016c684824100a638a4a88821b1bae08641928d91006a0c9c140800a84330f7c1f08e292a22086c5c98aa700b634241208b5104120764708826f06e20cc40b38a8280b7544410d8dd7154e0f7c1f0805b1b02364411b829d16a22e4c1368e1106e2021c541405b892e01d471495110436375c55383df07c2126c1508b9300b60c9470883190911016ea88821b07c2375c1508dcd092e2a9c1048d9104e200ec1b6821900b60e341c78a8329662e8a24dcaa70412126c005832704e1126e13a8df51ca62a9c3d883df0f760f8419283331c221cec72d83470e26300a24bcaa71ca6090ca88821b1bae0f8424b8d3527b6364414e8b50892f2a9c72982432a22086c6eb83e105422d4210ccdd7154e086c11b8218892b05840054489868e37d2240c665154511fe30b864688fb013c9ab408f83d2023c3ec44618b5634bc5b34459809654f2224c78b0f1a3f7a21dc0ed098a10e635084a0875f0ebc82584c120850ebe26684c323450a060478219850215b42b5821905110a060fd8281104215cc96b8288850321ec0fd41c982f6154c0db41a38a72252a006c8db119d00168f986988003158c3d081cd038615842b287a700021afc0068005195212542838505159e32c40d184591679068e2b18561001a15940028ca90a0a4fcc6598cb10a0e2b3c0e1837b091224d443f90c317ad060e18e92fc815317442014005800a02a427f81828153) (q (ReplayFast.packedGroup 6 0x66424542c783320b1c3a2848b8a4e28d223ac50714ba0fbc5188c2514810e8e1d185490a8a29421d1ca350a8e2892163c189004e00641f883f307460b1c3d985330182392a1d1c3f107e61eac2b3852a858f066451587c307de0fc41f982c728f214cc29a87b509160efc1d18a35144a28843e086c30aca405c3b8827b12264f7c4f5866508ea23ec1078a62874706240cc8027003203041d145278312066458843a38f8616042c483ef07e6186407391870d3213f42248512858f06642c0858f0cae0fbc1f981d109fa07541d185350a4e1efc32d82c708eb066451587c3146a289451487c10d86158c48a42c78f86144c2c081990b120b1ca2e86950893021c30442c783120b1a1d1c1890b2616043e181990dd650cc6ed83a3031228d4512854711290e8ea198199058f009c00c80c10c31066639787d10ad24fcc2248a2b0a6a198443b8199145e260c5188a21157e27ac33280cd02e61d1c2b0802b0042009c00c83ef07e61f240f083bf058e28a41078507140a4cbc319419990ee198429a93f308921d1c2b08a2b0f860fbc1f883f3074629d43e48817131a28f40cc84291cda29647ad88970de2492c934847511f1205e55f83a38cc214d49f98449074627ec4be8a3113da39b447088171ada26c21d1c6610a6a4fcc2248a2b074626344bf8a31130a19943e489b8874721dc3308535089228ac1df8a9b146206641638a2314710b1e3e481730e8e1584378894b11c2225c43588f9058e0e8a0ccc3bf03c228ac3e4817307de0fcc107850712e20f9443e8815112e0664736810b12c52a6e1f783f115ce28f4511c48d115521de330853527e611243e18a4b144a261c5188a371cda238440b8d6d138d198629a844914561f0c1f783f10f8e21dc5118a9b0cb619842418a36944728ac3e183ef07e6288a54dca2507de0fc44dc8ae7146d21de51587c70a6a4fcc22487470ac20fbc1f883f310ee260c4bf8a9b11f226e444b898512960d2c4c44a9b87de0fc432d86610906261252fcfeb14be4012451c7c707de0fcc56588f90de21bcc5558a2890ef19ec29a8a2b114621dc056936d253d21de1df81e10cf600ac010802700323514408929f05da21dc9a4899d1612021c1bd863291470fbc1f88ae7077e078429a84491456228c0568d45101e204446c88771cda252c584837315f5228e51587c708920fc428183ef15ce19ec29a858f0b120b9c8c380e31146076c069896d13da1bb4534c66113711126013801907e24fcc51684490182140a224c4490b02163c32944498f8629144e68a3114760fbc1f893f313160f0c51689310a8a02c428184491ff60c341f98fd509823f72533c4992349288e37886f31445298e3798a0494b70fbc1f986f10de62b92519d093098241aa515ca2b1465293e1f783f107e64204845847120f128ae3e18a4f07ea28aa51fc4cd1ffe06b48404a2b945628c451f87c3149e164c015858100320fbc1f883f314ce298c39785530dd64e2c534922b242613141fc906b14b629be283812494cf28ac5188a3f07e210a4534921e94bf13048054a2b945629bc3978a631466299c3e18a4f07de0fc45738a3f091e5082515ca3314ce1f0c52785930b020fbc1f883f30eba18dc375849b15ce28fc24792892462130493e4895805600641f783f3112a297c09281611efe28ac20e841115352b063e88b049563038442b448b87de0fc424547c3971e1f0a552c3ef07e61bc45614a6b8112361a3fdc0d30ff51f0e28687c2931f021c0b347c396320fbc1f88aa5164a376c27f87c3131e26342f58a6b0a9e262c4c18ae7038e2612535c98d07e2126c4c1863714d64a4a3e1cddb0f86163c1f98553024215642738b290d7e2d2c5718ac114a62cbc31b8ab1248648fc2f5853d14c52ac61f78b2d15612cbe5198a29159617ac3788c36965b0fc429e844f14c617ac93c4ac18aa60fbc5308a2f0a7a275431e8ac125251f0e3e187c114cd2ca61e9947494a7158c2b08a52964f0fbc1f88f66964b28c41f783f112f250cc4c289830a9e13fc246898b26f62622552cb1907e625cc53789910242156427386bf09fe2974552897914d92a9637883ef07e21f1c2f58715126623545528ae714812c660c48b19162228d230cc3f10c312c6658c84ff005600840138019146618cc36a8a28963f1f5c34b4b1983122c462c0858f07e2195c581c9310a052bee1f783f3140e083c51c4ac38de62b0a4fac3ef07e6279410789f492ff0fbc1f986f10de625fa572ca53041e283a245c0d509152b8e3a2874314352b8614b8fae95bf28dc2ac898495bb28c43274ad98056008401380190c652b560f08171033124fe1b68f4f15a624fa47bc5ad11ed2b4e37e836485fb0e5c17e92c7269d2b3e07093de9347268c1fc899e8c87185422886428dff0bfc1b283630f661bfa566c5ad03f52b2e331866113d629d45104ac7a7262672561ca15041e2972560d261081e48fa518c3ef07e228c2397c5510e5d2afe336909e957b0f4ca134ab787a60a62558d261081e4a4a556c35d04612aae1078a0495470fc42814a9b87de0fcc92f92190976496a54cc45124d525fe4bf820f13111cbe1f883f30e5d29fe2c0858f0cad29f6261928c8aa7154c0bd4a758cee0fbc1f880db091529ce1f991bd23b213048f04a5f87e6297c91a84c520dd297e1f783f314be) (ReplayFast.packedGroup 6 0x16241f783f327e628a40cc82c71442068c1fc921524a2106420d925b08923daa0d1c0b113061f0c512802b0042009c00c8633024a042c527419981621f0c0d18a2482e702c451a844d055a141c51581730d8606642c985810f861bac05883f3246649fc2618572889b0fbc1f9820f05590f1e9e1899b05fe24fa1a5c0b1001a0fc41f98a1700f228b2156c173016228ac15681730332164c2c087c30dd602c41f9927f0347068c952419981621f0c51281a303320f1c00085930b021f0c37580b114560fbc1f883f3146a28b43e086c30e86113424c8a29041e0d2c2838a0514422b64379837508e63d5a226c3ef07e6103492e4199816200341f883f3033202c451582ad0b2616043e186eb01620fbc1f883f3271648ec226849914420d2c514444d816228b21e3c5930b021f0c37580b114560fc41e382ad24510f1e2c985810f861bac1f883c707de103492743c7816228ac156c6c31469068e058800d07e20fcc0ccc079142d02c600683f107e606640588a31034601e42468a18834705cc0cc80b10b2616043e182ad0dd650cc5188a2b07e20fcc2af81a3078e1174226927308ea400a226c3f107e6130451f43c787e248a4361848d1481068e15687c302e6066405885930b021bac5188a2b0b1e111c22581a30d86195c92343c588ba126a156c3c5016205cc3e1859307e20fcc226848b08ba0f1c1568fff1c5a126e2609002878f0f1c1e2448b81620f141f8848b078e0ab2245c3ef07e2113490883f3244202c49f983c502e61f0c2c9802b003238b491484c520d204940b084151eb1113605893f30e5e0f140cc8a3102e61f0c2c9802b00320fbc1f883f3088e11341e382ad1fce3fb471684711fea28ec26284991f2a29bc51c4475898606b484443a3835a24c2058c0b1033205cc1f883a30936122c23a926b0f1605ea245c3f107e6122a24dc0b102e61f0c2c9858107e20fcc37584750917487c260926888eb0fc493840b182e6003451587c30b2616041f883f3016201e439786eb2492287a058c199146205cc51587c30b26160405886eb03461b0c53f928908a248ca0d1ca6508522902058c1730f86164c1e2855b078e2a8c0d18e2d0852262c05889cc878f156c49841a3833228c42ad898502e61f0c2c98aa31c5a270c058c0b103450f16a1981988747066429a943285c71bcc1b987168333066417182c714790b8e0cc83f307e2003450e807914c2149c0b942c787e20fbc57341a387e6297a0ccc19909360bac2c985810f861bac0b98a2b07e22784361863724f6491c2239288833300343978199143605cc0068a2b07e20b9c4f48a751bb6380c50c41998e9e06643e88581004e163c00c83f10ca61e64281855b018106662c0858f07e20f5c3298b0282e71f0c0b98a2682f71f3c070869682e71f0c4e382e105ea427c4f9400d8f8605ec0068173034600340bd81730f860b1c51587c10332261c2a98a450a7a0b8c1e383a30b02163c32b89c7078a47c21d1c5810b1e0fc41d143c78b02163c32b923e85c7261c2a98a450a7a16042c783f105c6195c93a844725010e8e0d883c685c7261c2a98a450a7a1d1417193fd11b224ec4af42e3930e154c522842915be29d451889f314960b8c4e341a38c7a271a0b9ca2b033205ec00683a31622154c2c985810f861bac0b981a2878f195c28141738a861b0c3e0874507de0fc41f986f10de6296c506817308ea4e2c1a58afa8347150c36187c11552250449687a906e62dac5078507034628321d1c48b078e0fbc1f9820f001a05ec2a18a2b0d861f043a282c70b2616043e181990dd6154c4c48563074623d432d83ef07e2120c4c283f52715122e1e38a2b058e154c4bf43c7868a00340bd854314561b0c3e087450b2616043e181990dd60fc41e386f114b605cc23a922908522bec9198a310896126c923447587e211d49f388d9127649c422d876e88eb16042c7842908a2111c57d8add25110f1e006817b0a8628ac36185930b021f0c0cc86eb0b1e0fc41e392772482114432b9296878f0fbc1f9820f02f628ac361800d0b2616043e181990dd6157c1e38619036206b41e09064878f294c2a187c10e8a28c41e38a3b074623d43328abf13ed0e8e3e083a2878f150c36187c1034628e473688d9074724ec55441a38a861d141f883f30932068c91d927311b2114449d876e801b28ac0bd87c10e8a164c2c087c303321bac1f783f30746154c5128a2d0d86158429c800d041e28a43788e2f0346237446c88970ace24b449d88a311f21c543b78a2f0cb617843178690801b1f0c512817b074628ac2a98a2d140a1bcc0068a290a0e14e43e08ad906ea1ea4495891315510e8e1638982801b299c00681a282f7066451a819907de0fcc1e3820f14ba158c1638991074628ac55287c314a20fc40bd852b14ca252c24c88dd112e2344a65897308ea29b43e3848b11f2290432d84828a5706641638553132105ee29a817b0a6d0f1e0cc82c71322154c5328a2b0f8629441d18a15078e290451a852788520fc43f3448b8f8e29a21e3c561154a0fbc1f883f314ea28c45018a6d078e1f1c47c88d514ce0d2c52e43c78cca198c5208a3114d90e8e1f883f30e7a1d1c2b88a64858f06242c985810f8606643758a2b005600641f983a3058e157c24583c70a4e28b45128c29139e04942838a288917)))) (q (q (ReplayFast.packedGroup 6 0x38cc141447388aa3d7a22ec3c1136d0fc61f88977077e26da1f8c3bd07922602141cda505050c3639c826e850726b414182eb13f10a0e1f88283135a07b40f88faf061a15b21f8c28318560fbe0d8943285070fbc4d681f108920fc422e829d050511760f681f1089b2efc870444983da07c41f984019f4a0a8485b43f3853a0ac47db43f18b0616441f8865287df26b41de83cb13ce0fbc50043f187e225ec3d1856c87e3062461543ef83e607c41ea93aa87af233c92943c7801a4fac05f944c874700340438d4886971bcc095880710b624b40a78b6f0e2e041ca6342c78ba609949d042ad89e221ba153c3b507620a063148d24838f270469c94d483331c8439587be82e701542e482411a2905a61518d14825f1f5c9f98400824b1bec2ef40c3801a1d4c3ab9094805716bc32740279e22449c2089124804300847a3841723dd0086208840f1ea1006610f8072801b0fbc00c85890b1e009c2c080210056164c00680c3025e0bb409285110a160b1c4b1895312ce0e3c31983f50a0a06644b4412582e604942a9800d058e141409782ed01860fcc0b48a391442267c51d83f5071e12648dd4169801a141409782ed02d2124414081c7071e2652140c16907f227220e3c0c307de47120b9c2c7001a142c282812f05da030c1f78a43146e26841fc8491071e4712092c02b028a00342858019024a0b1c282812f05da030c1f783f302e626244c2897507f20e3c82891c7098646d20b9c0c329da042c00680c307e6071c36e863f0e720e3c0b941c7858e0034282812f05da030c1f78a4114ba26ac1fc838f20a106661fc91b482d30bac097c12f001a071c1c780c307de3042097c00d038e18040b4800d038e0e3c06183f3025e46ec3968601097218fc288800d0056006409285050aa63d6a097c00d038e1cb41c780c3005600641f9812f050212e431f92a714e6066413581612a65066606183ef17ea13040cc4281801a071c3008168825f00340e38601025e05a62858a4a825f00340e38601097214141f983f102d200ac2c9830f00f20bc450880c314b23d6c37b812f12d5071e140800d004200642888089018600341f78d870e723cdc0e38f3885030034288816906960a0415680210b1208c49e083a3054e0fbc727800d0a0a268a1d1c0c307de446c2089118869701d4006873907de361a153c07b12b6082c4ae4169801a0e140b482a706960a064d3896f018600842c0858900320fbc044860700f60a0479b434b854e05a4006834b01622afc9e1434b803200840449428855b030c1f791b508364712153c00d0dfa0ab40b483ef07e6083c4b7834b07de0fcc1078a5902d2030c006802b0032142c1638a4b147a06641fc8f5b1e7246d42a9841b09860a9a1a5ca59025a078c061800d07de0fc41f9807502a6200c466850b058e28f41fc91b1238e1e7c7ad941900f2154c39788ec854f049482942819c123ce20e3c40d1e79066606183ef07e6471c8dd84111e7d05ce006802100320fbc2888a6a8187030c0b4c5110019030e061895905d60b844b78abf12b5030e06181730b0216241f781690c0e361a0b4c0c302e600341b68abf2786071c0cc40c382e6030c1b68371054e05a41408a1082d3003437e8169069627ec17089d486970034156c5810b1e180434a81a30cad0a9e1b880c306da0a9c0b482eb13690a9e17582e713610a0600683ef0c02361a0e3d429016105ce0a28019004202241b6800d06e2030c2c0858f0faa05cc30094330a361a543dc8bb70e7505ce013858f0b0205cc36b8653154628bc17589bc82e7051400c80210112009c2c78299058e160432881c701ba02b400687d50ad214142c9802b01820e8c2a981a70eb605cc00581dd0286518447890ae82e700343ea80190042022412e925311e242bc0b941c7801a0fc48c38503140a071c37e8b0e838f16042c783f10ca6140c51789bd1442124415341a38f9a2e9a0ccc37106ee26620b4c00d004e087405881d7284d04f620e917281870fcc1f8807906e204f450785610186078c1ee8145001a00ac01082c7140e05cc0698abf142214140a18a0d03ba04b4733816928dd05ce4f282e1136904f61bb8145027a003428587d50ad20fcc1f8807906da003437e881905fe2b4c10e81730abd04f6006836d05fe2b4c1f783f3041e0fc403c8395078e269409e8a750b02162400c8abf189a181c4d18b2708522b1a0b9c3d3001a0bfc14081d1004e163c14b83b0827b003453a899f043a0bfc56940c3827a0dc41bb80c3157e284453a8a0707e60fc403c8a0f001a12442828a0d07f200342828a0d07de0fcc928850b0932282a09ec14506e20ddc0618a7506da003417f8ad3043a4e5455f83ef07e6083c00682ff15a608741f88079134a1bf440c89ab14ea051400c813d189a268c5938429133904f64d385e1038e2672061c36d001a04f437e881902e600342c0858f0186265c32b85f28187030c526800d019a267c28d82e1017505ce00683f307e201e41f782c702e627b44fb89f513f6142c4f98491122d05ce06682e7147904f61f783f113ca03345738a0681631bf41b4400d816200ac010802700320664283863307de0fcc0cc820f02e602c40068a2b0f86285c512834b140a068c1ba89830f9204f44de41a38e9e1f441eb855b25ca05e43cb8323036d06660b980b10b02) (q (ReplayFast.packedGroup 6 0x52445f48d251ea616142be862902ba26c413791f125c206bc82a841123f126c6692862917d254744d6d2df209905760df89a713060acc4d5949102b926ae15981bf1256260c4c289a729222fa4692920126de1614902930f23f20c16238830516d9269e15882b3037e260c7f189a5a91e028c07149a388323f524d0c0ff1fae103c7ea499b883647c20dfc983037e435ca2b81bf130642dc1508fa50546438486b8d8f21ba26844d1840d133643624d1c983037e42dc4d090dd0546438486b840d21b2174437185051fed26860df8998933f435c4cac41921bd264620690d8837f260c14e91571816260c14e83f31322265404081bf059d26768ac899b8d1e0114a4a86e309f213dc0d78d79124a4aac9d241bf81ba01148ab8dd502de10348ac94950ba21b8c27c81bf11661cbc5be49959306265486e90d70836103478080ff21b126664c190df132f435c20c90dc932b260c14e82cf22ae106c2068f1901fe45624c8c983053a45748ab841922b526362d7951b0c05262e20d8efc9313056c0ee4305813e0a4c0b7804501020d5415383050059260e1f18983055e0a7c15b82b5216a434ca488fa2930f03dc01649859306092c11f825504ae42a4780894121bd260e863829d05660ac48a591b329223f1a297ca8515062a2c2408a8e82ff05fc29749818efa37aa4bfc0e10e6925f63d687b90d2d210e053884292f703ec0a1475598ae2acc3aa497781620da42e7860292eb432c11b911a92e703ec0ee497195c230ca4b7c0e107b525ae8678237223925a611f824b21591fb69fd87ed0b9e18223d3c6170f4d030e1ee80c30f7d00ee048803a92cf038c72581050fcd06060c0896382fa00b20e3c1c7082a4bba4afc2030cad04e609c810492bb0f7c96c495b81a60772313c28d030250e416e405f8b5a017a25ec0490c4d12ee4ad84bb2136131c83644bb897612f483a495b984642823cec5d3058e1a3c3ce85970e021efa435c38110d525662d787411235254e3dc85d926de101a4a5c06f080d2506032826527ed1fce990931080774c4c01d87f2927f1b842cb48f780be508c47b429ba5f6010414d493b91ee16b4a11805e927316342bf86528883078c1f883ff025608242f090e50881060e1948182926f442c10e8b790402080c10d879f11b924c636f86d30b2d24be28d860106161dba237c1e30f9211ba496c6a30b461da430b86cd123a4b5c426828a91670114184802c8fc316a426384650ece1f8449b430f861e0c444a747dd88c61f74459406f80de36f2495c0ab0c560a5a48bc0bf036501a61dc81dd05a201a248ac6e525b64152417c2a1105e37f2489c04b033924163d78209154e077494e81350d56377c119419d813a067203cd2e700f1240e3dc87af0e751ca62e981ef0b621ca438f90010c52165a2eac5d51da5003624c89ee800b003400248f9801a2412478c00d120523b6006892e8db7003436d48e1801a282246ec00d28f5177600685dc85f7003417d4599801a166226dc00d09b5058e006816282ff00340bf48d9801a39f2467c00d289d2336006944c8d17003434548b1801a22c2455c00d1f81228e0068fd0912f0034a0b4895801a284a404c00d1011061e006818686ab00341aa4877801a5142435c00d15391d860068760908700345854817801a37120b6c00d02d9201e00694ce8fcf0034a6847c3801a530a3d1c00d26751e7e00693808f3b003474f4799801a3a6a3b8c00d27911dbe00691f28e8f00345404741801a24e239ac00d0e691cbe006934c8e2f00349a54715801a4b0a355c00d2581196600686588d3f003495a402d801a00b22cbc00d0b2d1a46348829d28591a4685e82a11f55196e32d8fb08cc70b4c1a8466185620acc7f9465b85620acc808464f88ae11a4898463f83e607bc1c28ad284fb03ac351827c8b07160c2c586088033020400c46338f8e3fe204ac043012918662d88c188b93010c56645ab8d6e1aaa2cad3010e81164e01d85aa8b2316a43ce42538b42094a10dc1390435163e71a82828b13027c80f4001800235ca2c0c0011c9115ce0008d128ae3000474a455380023a422a8c0011b8515260008dfe8a8b000470d453f8002378229ec0011b3d14ee0008d428a73000474c4537800239ea299c0011d1d14ae0008e9c8a4f000473244b5801a0b0c14193c488471994211449b96561fa2247c37b157104de2b1813688eb1f14554445d9c7a3682224c7c10d3d11061bd94b283d307a442143f186e23dc21e2c7c922e105be0b793f307e20f1422e897687e307cc0f8816f27560fc21e2c1f303e205bc9d582830b2a00a40128591185611244db89bb07e201844df844108ea1c74a1989c50a6a154428189cb096a1e2c21488ab23d60f148fe4475937607cc0f8816f275626dc14185830b22194c4e88475091e272c29f88aa889305bc61581f303e24eac1f8844888eb1f44a1e445d985611220b7c16f070f0b84141434b8a762b520b7c1f303e227740b7845d079a0ec40bc897682df05bc4ee84750b2a160c2c8858b06960e3480a434b870226cc1c789d906da1f140f681e306964daa0b7c4750506231c0b7860105ce27420b7c49b12aa27740f981ed13b20dec1c3833906760f340b7812112ed126e23a81ef03da09bc0f9816106710e1e14181ef03e20e1a1a5c34b10f1122e0008e3088eb) (ReplayFast.packedGroup 6 0x1b4a4d446180b20c2a226c5b713090e2e34a835f85d61d52185c2f506161e7a163c28f042b05bc101893e837f08c4466871503b905761758ac4803b007446c407982ba0854a3b86e9120e0d7c294844d013e06fc06993c122560b7c02c86751e42118430380791366437a03cc1bf0a5208540ae80d305be01649e0867506be113404f912b0dd21184303901d28ee1ed403c8f21120e0adc4cb90fb08e2440210ac529089a0574169835f0dd2011404f82150d2a3ff42e982651342413414c421586be1ba40ae8529089a027c02282d311b20b444c88265058e11dc626838b042926462948907037e264415b899e9323443420c90f0920f14a40df90dd056e441a374c529037e4fb415b89908a5305742948401a7821002294c35f02ba14a4374899d26cd1ba6294835f02ba36dc37448f98f661eac39d46e99bbe011446c83e127be2124483817d01f64e6c32a452982ba0d7c29485af0ba61ba434788f88dd314a42e985af02ba0f846db895925c114a60df86e90a523c0c20f90ee8a53106420d8f08888b069c0ee40798c56111403c85290c564e1403c9109076911360df899b089923e60b780d3134a23e24d5c3cb07922d024d2c66d26ce5174a2188488803034c200499d8cda377c02288d907c205bc424890702fa1c5407d82c7076a1eac34c499785d22e1a476c7b90f5e016417a861b25421b6c39d4079813e18ac9c2807908891e761a189310c520662200cdb705bd0d7e0df8401218a05741f0816f01ce0d7c3ce866d134a4f023cec1bf218a26d41af43f381c20b7a1afc1bf133a26ac0df899d056a265a186c06720aa278a157c5af0c4223b20dfc15d055e0a7415982b1037e3f8c8af809f06be034c1f993c105be37e402c82f502aa0c34230c7b502de01140408355112a0ed21f9c35f05660abc0df91f107e63d4c20d920487e7099490280ff081a47e21afc2b3055e06fc90591f1083248120cec04b0f46067494d42cf828607720dfc15d02de0b3c310835f0cda06fc42484610b5e1a3c3ce92bf03a60fca3cec68f0b5e2124336862107c205bc2e9879d0b2e5174a214905a3ee10747a4446182ba0d7c9e0835f02ba19b434c82cf037e212415783e102de0b444d68a9f013e05bc0228065005a03040be88cf11e24a8ca4d890512f506fe0ae835f278205741af866d059e188415882af07c205bc0df85af0d1e174c2cb90010d663f947ee86570eba1d0497c8701058e3b3c01a824d08c213047ea49a58d1e16bc31085d30b2e1ad416382650f3a182414c9135293d0c161828fe08b43511c3b8435f859e18840ae816f01a60d7c2d085af11db23b432845a18b420b3c0ae82af134a195454f809f10920f840b783550d3e241c07d939a934b0b4c04f83e102de2a7c0228065044e236435589069343034c0328227274223640be895c8b430b3c3108c1b0b4123b61f082d30ba626922d0c15d01a60b3c310835f055e0ac47f089bb02ba034c4d082210b420ac4157816f04c23f1c7ea80430caa1d7449c88ed1fca1c4c61c840f104e3f5c47e86c70d9e1a842668fdd1cbe3e4a4d0c2b1055e26844ddcecf136f10747ea49a1855e0ac44d0435f86be0b7a4d3d1f51e9a10448f649a58c06262e45187348e4b1e0480042cf853a0abc0ae935d22ae1c94986905522b2103416747258e4a05724c2c8ff0ca51c9647f835f27bd0fcea2185970b9e213c32b415d930a0fcc0ae898b218a269414f82b7218236a45f48d250c521c9487885850afa182413690f6934b0fcc4c590c5130a05746c790e1054642dc5f48d250b0a15f431487250c1209b44c8cf0128aa435a4c5c98507e605744d29491059e269c4c8829f131609b407f840d217526461f989a52922269c167899108363c024c8c3f3134a52444d38985059e057413680ff132126961f989a5080126d62d786a508012656175947e930b0fcc4ca89b5130a0adc891498587e626d44c290d6936b0fcc4ca90c5136a0a7c15b90c11a4a16145f4892b221a4dbc883930f082643ea4dac3f3132a431487082a3216e34942c28be91256437c9b790dd261e26ce20990d893370a7c15b90c0932b266ca4882cf07e6269c4ca829f083242fa4cac99b29220b3c1f98995134d26b62bd85850b0e001445c499b87e626744cd83f3056a26ae7d584191f4d13e627c84048803100414f82b51f41269e86b829f2171267686f82b51f59266e1f989969307176c42743f382ba0abc14e82b30562260c1f9915f1c763f8c5f48d250b0a15f431487250c1209b415782b31ea6266c90243f393060a74157815d07e652448ab899d04da302a4cec2af13060fcca48829d22ae37545b982cf083610344ce8f1887e70abc4d283f2934713e44f84983837e0acc1578983125652445f48d25240a482c9b78585083e104c7a9930f23f1260e14e82af130526661c08cfc93070b3c8ae841922ad06fe15782b11fc206fc7ed430593463f6a0dfc2af0562268a0aec983037e24ac0ae83051e0226ac13790d7133206bc82a841121b126660ae89831332269c0df8d250c5215f42c28be91b1e4b824d5c999037e269c692862917d205744c18d8f135926660ae8998930b3c0420e90de860b06fc495898302ba436c4c289a717d234949b7858521ba4c3c18290d8934f06fc0ae89a5218905760df892b13060acc4d589a72a3a))) (q (ReplayFast.packedGroup 6 0xb4414f8c6703ba12b6011814287f742fc1508fac858f0774289835902860adea5584e6856b1efc1dc86b50e110a7e1d480a718cd081e0e981d7096a37449aa419f80e22122094c77d0f0e1efa03cc7270e6e1efa038c3d50ca9006603c8019101201c409485b326ae4d440098aa1148e0a5c1498629209a0f7496f412990121a54038801916e5028e2be935080e3202403c801907c201c42d98d8126ae4d440088aa1014619b40949477271a067c16383fb133d067e03c801900e216cc9a8880907c22a84051866d02524d5c0089477271a360415b82b51fe6358c76f4129a6ae013c2d9816f240e4ebc2e984ad0e521f4c37e90af033e0cf406186290b321ae43ad40a3803201e403885b326a2181c2e986e080e301e400c80a3027201c4404812900f20064051813928ee01c49a8857b00b20b7c0358020814701e400c80a307c201249de8c4d040e034c114883b12b615f402c82dd014e0a640be88d8814701e400c816f00da4cc2038c079003201c405181398092081c02c8856814701c4a3b82b7101201e400c89bd07fa4d442bd805900d60b7a038c2b5056e0a7c1f0880900f200640388049277a313407f8207045220ec4ad86cb0e7e15f402c809d13423572038c2b7101201e400c816f137a0ff40269351014601c495c886f0afa027c6ae8799259600b4195817d055a04e2420c9a710823d242068f469083105420d91e89013006403c86138b6e5292256d207070a4eba051c92f053e0adc309402787c21aac4ad40198032028c30082f5004e2c7a23bd1c10836475a1fdc4110959067e0b7871708ed00660138079014609a41018019033e21041f189b51541067e00c802700f2028c6c083fb0b0a1744692819f101226cc20889a4833f01e46c0829f056e067a404c80922b10fee1fd80a30032009c4a98be9120d254e03c8d8113663a9420d89a4920f01e40518d8103b6080c483860287f70adc14f8019004e01e40518d8112a62fa41fd495380f2028c1018603056e0a7c0138079014636041fd8079014636040ed890780323494482c62925bd006603c80a304be3604101816f28ee215c92980d30f721ed417a86750ce21e7c49880191aba037a256d1f905723f5a163d1f105723f5200cc0d3120e0b1c18381d10d7a00642788402804f009c03c80a31b02039a200cecd1f9210447e54027920a01e4051826904be3604100816f080252444a986010bee50a4a2e81db1b2a12b40d78407181e26ec01382c5134e30144ea80bd173a061c10d956e93ab076c4e7d42913970c2406044ad8402080c050861f15764e940c38597095a195a4ddd1af1e6a106c8d5495380f2028c6c0820303b604244ff85850c3a4b7c7fb41db83b6039249fc9250ca2038449f490580f2028c6c0825f0802524414f826907c61f0e78b915108364532337c0e503b63032051c0a30cde254c48286950f8526d64da89948f872a8449587c3132926b60e883550d61254e05182b70cde0ad4807900908323fca182c9250cad028e33780a31376254c4d6830508320a848ad49bb8cde0a7c05182b51f7e3ef420c8fb88cd30b8458640a39376021c03c825d04ce241431082950dfe523c05382150146008c00d951104061a9433481dd0cae050c381884e937b0adc15a89ca937719bc07349ad9faa0a848ab49539fc20a848ae487b8f621ef43494809854647e2337c87b0cde241403c8809137a24be75289bb0832269245cc41d1c6d21ee3378079040605bc40485f110f624bc4d688b9261e187c0d7487b8cde17c4404808100f2099c101887b12a60bd42f8936f2a364c3a2f8c5f11e1a480c20791f490132a7c337c809056e0a7c48280790cde26f4309d17f0c263a924dec08102de027c69282930c520d544de466f901219bc15b829f120a01e413b945d0626266c792917f083e3a924e6cb150221271e3e88796901301e4101816f101224bc4dbc2f51f110ede0b78355076d20264829491053e01e4404826707c626da4a9c953034630c4950936f261d26de8a6915308324542404c90529220a7c03c813d13fe03942c280d500d519be4db807904ba096c15b8905040205bc1048aa7138e0ff61fe8d4f1ec6103c7b7430184b6080c67e886f20aa01c497e8707101219bc04d8301030d26de03c825d040605bc4db89cc827b385c4e7813d1e39273e20784111e4526de49789ad05ea26dc45c49cd80f209746db89ff0b0a26de30f89b6938f33f443780710dd126de4e38d8726de01aa482c079120a05bc101830b10ad04a64cf8129057226dc7f049c99392403a4e5d00f1dbe272620e8ff2920b01e412e93488043008448291e8938f121c82a8d868dc305bc06982df00b21e7c10380130092509c9f586e0938b04543f349c3a35646b422391ae938324944b68656937f4fac0d949bd830e530414949bba2ba0a8c90549b592561a943e149b39ea60a8c78c49a5a2ae0a8c8f8499f9ea60ae4767499d8d36140a4cdc09f054e0a4a476c67511d9265e48194dc932316dca6c45db8bb62ab2483c627120e061a420c841056e0ad47e9493f93161942483c17d058d142625d814b184d0ba6174850890833f1c15c91b28f87210415c8fd88dd31c1c0a083090f8514a61048aa703ba1c5478244778dba1f343ca406d809a034c1048aa726a215ec2be80591bbe4f7c0608299037e) (q (ReplayFast.packedGroup 6 0x80c13b836725fa088c11286ab081205740b682a10c4204f21aec1b5004e01c45b9827304f219dc1ae8654836b009c0388b73036a0c06180802700320f54192827719fa05740b682a1286204f20dac02716e601c41808019036a05b467e8c20836b4fac98e85b713220cc40da83db11261c02180c02704e633f43f582b102b901c603884b5004e2dcc6c38381060209da038c01900e212d40138b73009a30840138019041233f4553842d0f12027c69282930b0a0ea4782442d84122a9c3be878710be10b225ac02716e609cc13c838109690d761ae8018896b009c67e847b804e1fac25a829d292204f2038c02716e6006423d8893064a09dc03892fd135d01c60138b73003211ec19282770caa01340f6802719fa00643c4809f1a4a1cdc03886698b0a14a223dc02716e609e41c0802716e609cc32a8cfd09690d763be878706b910b69cf8f0488170bac1708c1e87570bac334435d84122a9c1ae838905ea1efa185ca490566438a168c77f05a101c666f8b710b0a3c12013c0710616009c161828327be494c3dc87af0f6a0bd433a867105d226a2185c30b004e4f7c92980590ce2194c1d5430b804e4d74986905500e20eac18593db07e704f4150815c8617009c18543ab804e4d7482a878886c31aac3df42e9870a24c439d401d803600720b6c8bb02bb1e646c6841d1825050e282806f080901b615c82b302b9009e013836112c9009e1b080710032034c1748143004e037c041847b0755009e0a1836105860a0c00c809f004e2df4060949d02da012c02683f3106e01b21f9c0d307c20064a3b87ef05be4b5420584b4804f0b0c14181a5017e009a036c07125720b0c141806d06c212d20a1c0d30286038a1ebc3d70a05050e04f814301a6006455e809f00e2050c05f82c305060f840698019034a077438a94c50b0a2ada0a1c14326d90eae9c285028287050ca4e83ab11da050c00c83d500e2027c06080451b0e24649c28914875700642c4809f00e2034c1f083ab0f9a20241f943ab80e2006448c82310b0a1c3a0a1c07106c2050c17480611339050e00c83db07560ea4146828f074a034c1b083e116fa0304a4e804d008a012c0a181dd0d7a1bf41c28365045210b235ec14100e2246443784b4828701c406982c305060f840ee8143120e0b7c48c87b900b219d43cf89310d79241e03892b9096923b637e8385034522ee15c83fc912b1f3485748438cda0b0c14183e10fa6228c3df436180e2210c00c83d518ce035c00d829f0efa1e1c1f080e110fe1efc9cf823106c20772421cabf0ca920269cf823082bb05747d347999fce3fc420b8ed08e073b5c85c46e19f520a8485d46b5899212ea230c4bb099a2ad2185c6b526190b6e30e82078ea6165a00ec01100390806a2387030b2d05767d4840f1f5901c655f807102ba118437082c30506006419883190406080418582db05ba08841038789827a0a8c1fe446185860a0c12e846105b50ade8519073083a3bda0aec07105860a0c101830b056e05723adc4c3099a4032394c6b319e50e8e7ca8f9f09823e6a168c7890f7d0576038815d04060b0c1418019064a09dc18582d107b20e8c06f45099602421a268cf951f3a11447cb43a38402227a0aec07105860a0c101830b02ba0ade12e885682bb0b0c141801900e20c94101830b04ee0b440ae80df0402377c991415d803201c4192827705a2037c00c8071064a09dc168821f05860a0c19982030616080419886e107c2377c0c383a3056e006439b832506660b4419883e107761d6c43794ab02ba14241fe87290c7a1342394c2eb19891426284872882bb0574a5183fc8eb70b0c14183e10cb2077239fd49316d11cde1d481a507b51ca639487370992132c8e14737a37a13348f04729a59e413c26390568e4f175420347058e0a41c477a841120f91c16382841d081e3baa382cee9082e419a370c0710b6e0b0c141830b0dc24f7a380c3b907aa246a370c0710b6e1a92355c7050e02165a23dc2c305060f8414683a907431aac0ee40e993ae11ea038d3490102021c06982c305060f84074872704e20874038887703ba0e84011850502850e869a482c3050603a4370872704e20b4c06983e10e520062038c071269203a4370872704e20b4c11082c305060f8400c873705220a341ed83a113151cde06982c305060f84394c69f203e03cc0cc833f108625ca330c661286d1c9e1c780e88d7b13d435e46e185860a0c23093de885b0b0c14183a5051e24c419f40e9a692021c03882f510ae088410e8d2d01d23a344ed87550d1210b2074c2f510ae08749a482211a5a4f7c03888db0102021c069823505860a0c1f08019013e1e8c34f80e929561b840c481b1119e22ec60887550a1e40740e582b31a7a132453e46e185ea4f7c04f93490d97021406046779d1a3b1c20e866127ba448a25ac7eb05660ff20cfc57d1ab901e626684cb247d01c6038827100f2021c10f821d0caa0b0c14188ed00321e1c1f0877d0f7e4f7c14f80d307aa067c0ee4071871e01e413082f5003201c4303419f89f612d203cc273043e09e40cf83e1003219dc03c46b5a6ba415435a40798caa1df403c467785a619dc6e086b58fd60a7409e419f80320bd49ef819f2661181e43f82da89cf215c3da87b90102021406982c305060f8487f869f112a52ac35e44b587c2) (ReplayFast.packedGroup 6 0x272a03ec07d010e0844073411b82361d82108c07d00320e34043942903b60c2407284592839060e492865280fb01f401385af030626140c1807d004e16bc1c382110bf21c8c399893f000626541fa850b081508460c1807d131a009a03ec07d26da01f41088faf1256060c16842118306265403e80270b66360412f8d11042217e4030850311be4d1c96f4211804e360485885b300320c944bb860306be174414e407d83060e1c013821104ca01f442b80590f3e1864273407d8422009c6c08183003201f416387330566142c2b4840b03620eac31a828e8567547415942c78422060c03e802704da36049e684971a4a0dec2164211a692084215cc589013e295496f42b38b122fa496f4211804e060c108899503b65174a148d951af24e34159848d09260b1a158c367053f0bfc1ed421183060e1c013801904be0c641088733053e06c42b442118032009c2d9804d05620c64192838705ea0ae41af8019009a0ac4192821085730d8c1b287150f661aac050862c8563027c96494f685470b4c13740e9861610b40a580e8853f076ca2e829f0f6a35a44b742a18e0e21aa14fc5ff0e4617e439a92df07b61d4c3ab85dc851f042c07442118f860a8c23b8f42830700640c183ef053e060c013860105ea17f42fb801918560ae4347828f0a2650cc38e821107b60a841aa945c851f1a3ca4e8b7d185617f414794330422270427d88b2851f1a3ca4e8c2b0bfa17dc0ed945d051e215c137949106220ac418042b9804e180415ac2f5163d081e1ee87bf266e081a159c2d70566172a158c68b0b410a8616d83d50e220c0417f82b4851f1a3c2fe85f7051e0f6c3a085a0851f0b6c97c84db0e0e08cc147936681db213445f82b10d420a8424f80ed20910ac684c92d323410a7e0c1802700323604026829e85432e2c3b694ee853f076ca1494330362272a0c1c18301cd0a7620082b923823d0c20891ca8307009c30082f5163e009c30082f504ca215c0408d810032461c03081b5271a01b614e83f3081a1a42035c0dd008a201c05e83a0804f01b40138b7300d61f5c28882f50d3101ae036802716e600640c1806b008a01b4a4f932328650a4e98286b0830701b40138b730d2a060c036806b1d5203fc013801902b60a840dad48f053e54449da418380da009c03580ff1d52527ca4782a082c70c441dc406d80da26dc1c7806d118e009c03580810fa6060c13882cb04122a9c39087d30dbe1b4c36e830502c5060e036806b0032099c19989030a3501b60358087052601b40da818300d602143ea8569230e142c1588505070e009c00c833306320cc439d89670df23724168c50313290a4e03687d500324c742b44203924a19420dac019036a0ccc036806b008a1f542b481830e761ecc0d893b11206231c98e8203114652fc31641b58032009c035806d0306231c3ea8569263a06c4285808104e20a4c2dd81b505961e3c1ed82d105fe12d42af42d1980201f2165d3cb0e761bf411942c785c2305a0c1c38f00d902e605e88ce80db01ac04382c7118e01ac04280b908f60064036825d06320cc4030806b230e0d8c4b3838b182213c44f8406d804e02e423d82350032276c7d78e8d04e20d7c49582eb274617a4389865b0306144c437866100da140c25c88f726bd0b1e05c847b00320c94158c0271f5e26544958502817301ac04380b88527231c035802704e216ec21640b981720a4c035808108f60bd400c86d70fa20ac404d83df0f6e0e2c25640b9815a006419280b900d6006414982f505631b5c3e88b8f061215a428984fb05a10a4e149801905960ccc03581ed01ba020402282f5056202f40d281b10ad21ec446788f1058d0ac6101831904ba07b406e83db27624dbc294429380d60b2c04080270032027c14982b1030d0b2e23d845d004e01ac46382710b7610b41048aa701ba020402280190716089447883db0dd20bfc1aa83b90eae1d4c2cb82cb0a2516ee1048aa701ba01144d68d25013e19a222ec06b04c20374040804500320e04194831108ba0e1c2dd83db10ee02f40d885690f621cbc16345bb80d611ec1c380dd05ea00641e993b126de16ec294c3dd06aa07741dc87b30eae1d4c2cb89a30bbd12d63ac91fe88bb009c035801903e2027c149869f05630f4c5be42a185420fcc207829d8dc20a741588fba884f11748ed842721f112b660887271c32388420c800288f7006432a87910f0e15a2216c42d22aa0a74869442d856652e207dc17d03ba03ec1dc43fb803612b21f9c703053a0ac47dc42a187f60a741588fbe80e30ee41ed406b80e21a54150801907a60f64a008027085a42c468880df0d622ec403583f2885b006415083d900e2009c05e80bf034a2ec42b6847b06320c947498277041214a455381d701a23bcc3d6842c88f7006415083d9176206ac0d280ad2802002c4a5847a885b1a6482e8774854301c434a80e700e20a841aec7cf01c21a62150d49d05422ec49ed9401080e11ea180c3db17620b6c1dc42a18032009c03882a1041207bc1ae8aa707b61f3c07086930efa1934325939f0f7e1aac119949d06010d760738019004e01c4a4e869507aa0a844499491176208cc1c08279009a257c42f861d07710a866108272836b2dd480e86870d120a748bf416d80de1022038c1b5004e01c48588b7306ba07b400c88930702))))) (q (q (q (ReplayFast.packedGroup 6 0x8d400c867b2572092c9b380d301be1a6c0ce8231007d09361bb80c0807f236c3f5870507fa093c126803f1ec23dcc0ff84510fe508c6336936704622ec44c18848849704fc11a85d71f1104fe05a8235027e07020bed3db02f908c6118836f2939059e9a993572162059a11bc237049a092c787417da1623a4c0b3c04f02cd02d602c808300fe08d405a8251055e2504826901926ce034c0be895c855f02d411a83111f11094611a80b50622539402c808300fe1f4c23c85f51282406441d936712b642bc314817c816b094402c82af00fe0b2c172938d1b0200641c5836112ea0ba405a438b80b2056c11a82af060b1fb41b485af12f90ba620690c9046e4462172c23501fe393a157c251055d0b2e288805884a3059402c40b592d225aa02cc25101c208d405a82510f9e01641ef86990d2e4aec2c1904d0d5625b4a194251803202ec7c48235016a41340b18b1e817f02f405f802c827f1a549ed80e6816b04fc07080590dfa0f7c09f8947016a17d42fd863f131504fe3e9823500b202d406185f526564ddc05a8059027e50a439c80b0827f08d402c80b501861f4c34b932b0dfa527c00f8c630e720da45a78896818717ec37e87d307be0c1205ac05911da016416580590dfa1f4c1ef8925176215b4174407b827e02e2034d49f13521d3c6334059846a01a41c980590f9e006405a80c30bc20b9482e920727822e8c5c98a8300f611ba061c7cf046a22dc36c82ae80d3006405a823500d24f0406185fb294a1ce44b5820b27a5030e1ae8059846a030c1c9805900322afc3eb86d9055e17841728b7717462bb45c981e11721030e02c8019016a08d403493c10a160b945bb8aed150653b45cd40698fa607bc36c93670cda3ff447f93d92576030c03442078fa60baa02cc019016a08d402c83bb02de081c1c99433157e1f5ca4c86d91712082c157904d087a0e2c2b5852d017a02fc9a981a7035a002c32c896b03ba365406e938d04a210344ba438b85ca2e5a157c235055e1a521bbc57b0afa409ca62949b05310abe30988b4840f01641dd816f003208d43e98abf055e17ec2fa872301760b945bb820726490abe3e982ae86df4d9c06993c1204e5314a4d8c6685d70064157c0bb0d31082e0308e4f05d6500202cc01900b202d61bb836f1509016600c805905ea0b9455f87d717462a0c5c9869903c602d202cc0590fa6006455f80bb05ca417458f8699172e195c39c861f1385016611a801928662afc3eb94990362018407180cf087e01641c9856b0415016672387d7157e006405d905d00b20abc34c438795fe0f345fd4057877e015a1bccaf9079a2fba1b1c115023e00b21afc7c90f8a2fea122ca97079a29c211ccaa706be091411c8cf886c30de41b78bb481130f74044435f954e340c11d8d8a84a3094479b435986f20ddc54a420b972e2f3c5d4820b15110d5653c837116a5068e45586fb034505b62ea816c83032704a194089811206044c44351919a0d6218dc16f078e06da167c5b50dd500163e987e5000a16d439d406380c60b3a18cc48d09010c463368c628187228c06142af855e4b7a038c1ab00e1082e10583f080e30c6c038430ba4aa48c420792848603450c632913685ff44cc228913a85e70f6c18884b485d7019c11342e183e217ec2fa872325be081c314829485b70aac7dc42cb870a18fc163c7d311c2535c349873b0cce24c2037c06f09f2077215cc57b2a8905f60538299052e05f433688d8856b1f3c3ca42b38d720cea158c64b0c9a1c5c1b042af8efa187432b429b8fce037a101c36704061eb43dc92ba84071aac1b341bf8d5650220dac12b2a7252ea0b1c5af0cad055691993ef20d501f6613841b184e105490e9067098a4852036c0a705e501a614c901b0ba6409a022c4cd0535009e0b183da80330064069804501c5006600c807d16e5006655f804500fa009c00c8069056a144415a87d3004e17ec022807d00b101a62d780e7230e529407f81b500d901660738697294a527c5238350808b0114013807d003201645b9873907c20bd4259891927be35742e986490b120ea41d2806880b32afc02280270e720162074c5af0405016603e80590c16009a02cc01907de01640228019064e0b6a02cc2b5008a1ce4013404581d2034c1f0807d0b1e009c00c8155008a02f40d280bf037e0b7c9e08058837f174c94d81be82ab034c2d788ff0e320b7c9ef92070b12210c157404581d2034c1f0807d004e0064022860b00b20b7c15c93de80b301640aa4045a78219b42e9889f293a0114118932b28521eb43e782b081d301f45b980e90032009c15985110d1e4d4c05682d1092a076a159c0e90a2201f415a8b7281d3006407481ab00fa2dcc31a84e1286503a607480270b5e01f45b9868d0d1e00642c79353015a002c16885f50566262c32b42b38032009c03e8b730d1e0b44346861d25bd03a603e8019058e069453d802700fa4d4c0568019001603a469282b3209903a6013935301d2018c16542c7858e0b6e01385af00fa2dcc346868f0b1e4d4c056801900160b442fa82db0c96262a16dc5af0d1a0f6c32b875725bd0b462d7904d0c12260432b42c7a93a01f453d82c70597009c9a9822701d10b1e03e89b1004d0a7606e80f30d3d0a3e7989197082246420f2c5a90b5a079488842118afa4b820abc04b02ae) (ReplayFast.packedGroup 6 0x24da0b3c7c102cd058e0ef816283470014084419d8f920b8a0c2d4df11b905f62668f4482f70064a8241739b4a1d1a0b4c01905dd035e06b8626812b006404a416786ea2f720b1c12d09d9053e00c817282771354a9240bb803202ea09ac39704f904c61ac8ddc825f04bc22d88ea825f474c22391d682370d9c6ce871481df03bc32040d1897e1ad491d40cb8f82032a061cd9d112d02d622891d0815315d4a249310814b0eb419c409780a6170c0b44065858a20ba02cc0850d3e1964a5584fc8077115c01d403f807e3b542288ede807f11a42298f7480372ad423093b90975001602c8097000a006c00c806516ca1f3c288803f016a0baa032c01900b2006c4c980050f8a2afc3eb85110a1a141c01f8b5127e22d8c5ad8b5d026a2d6417586c30ac61bc433285e1209a30dc1018745026100fe00d8019007e2d4c1b9806516c500fe02c803f012f001404384e901ca033c068811b283900fe01f801900b2006c002813b16b214345ad8b57091a0fd48dc403f803600645b2806516c600142868b5b0d86141c3eb803f00b24fc410280a91c2a473405d845e80cb1444002c01b003200140328097014a30cc6ee85f701c204bc4aa837b13b10296002817b012e030c2fb8065000a016434694330e3a1e4409d81810a2605bc0528e190006103470a414187761102061c01b0032030c5a9806516c601643e48a79012e178400287cf27e22d640fb8b5d02821e4a061c019003629e40328b6300b2078c04b85e1000a04ac23783c507fe01d449989290776202c42c814f16de041c178833d06721b9c9a98b5b137e504457440a58c9a1f3c3b88717288d025e1ae800480cb001402c801b003201944c98097116202941aa80e11129025e02c80970009019630088c70346231c3e7887b00c9029600280590036006438e85050276025c300818116ae2d6c10283f52369025ea198f890d2a1e2c4814065a9ae23844cb89470db5001655f803f000a016400c94330fae3de4032818102fa2e24289854f012e030c05281e306f62e8c5e78bdb17da2bfc71f8bf2814b0d7c54a8a9715062a245458a8f14e22a4405286650de21d0c214892127d1030e0b3837b26c5025e02c803f0fae3de40c0801b003219ec06191b9238a02ec58f81630c42454404b911d1282104479e40c380b200fc03287d71ef20604061817d87be1f5c3c9870725fa13fc10781ef0ba64ddc4a286bb0bfa16643b787be818700643eb8f7926c6078c002835f02ce00fc2f081c717aa12345e540658fae3de401f800500b2006c00c867b1866060406191c501762c7c0b18bb10c42454404b911d00ca08ca061c019000a1f5c7bc8167007e060402c8c33018617840c2817d08dd06165d4848d175506069c69495280d05f620d84152369059e5e7848d17b5030e54493630a5e46e427f83f51519025e1628096800b01643e98167000a18042e993890bf61bf4061947d03de1a5c181876e800b059c0f780590d2a349c00241678032059c3e980bb0d2d059e10386010032006c53c8b5100b2059c3e9868d01862d4c1b88e19223a0b8487641678fa6006c00c816725d217cc9db41678fa601640b387e50d321cec333818482cf006c00c860102ce030c5a941678c02006400d8a7900b2078c2fa83710a0a082c2018b5d040a46d420d889882a308043df406584122a9c032945d2535016602c815104c609841c08d87269233f20a8c05902832afc3eb93770ba60baa09fcbb517462f6c5e7831917d904ee0d78061280215549d8405982761f3c02c93c1003600641c18391071a05ec070835d16a62d445b186f30f922d5c9f893b316b2173c332884f16aa50cc254853513722d7a09dc13b00b200fc2f0836d003600641c1838d16a62d945b187c10de61f5c28393f116ba42cc1a78b5882770e4402c412f87be1f3c158869680b300fc02c812f04da0e3c2fe80e10f9e076c0bd80e70c9650cc38e855b1382144c61584da825f54b41c280b58032006c4c9904d07be03843e7817b25761aac0c04059807e17841b68059070a0e0400d801916ca2d8c3e08a79286614d41058b5903ee2d740a0870709fe0dac5ad8b550892255c23a4059807e54b41c785fd0bee09b41b680e728ba50a40ed805928661f5ca00830905ea2c7c69381630bc62704384861d09e613fc4e9405981ce02b40ed942928ba17f42fb85e100323654a008c0d28661f5c5c4949912f214d40d681b102de02fc09d876f0b2e04bc58f89c10c42187431786ed09e6525c420805906be140405a871b1266229c235846d094d02d65fd83c11785016603e937e807f006405d8f88803708d402c80b5007e04fc0b3823902a2174c00d8de502fa244c9f5417d90764a6c4ad822e82a302d409f823500b200fc0b382cb003205441b081350609054611b8eff0482429a00dc03f059602d411a90192712004400d80d126ce037c0608377240d04fe02c8383007e02d411a813f26a6039a09fc13f003202ec58f413f816a00fc073868d059608d4347859528520164184945d276637ac2e7904d0b5e0b4440e816313821ddc0db834116fa4f1a01fc0b500b208d409f803f02a205f40ce94d7026a379418f8366807f04fc02c803f0706067611a80b5033a4d9c33680d301be4d446ef804d0499067611682b9045500fe02c8383027e082455380b52802)) (q (ReplayFast.packedGroup 6 0x74358801d29350e463e893c70f290b2e0358005294601ac00282ca86d32e941738bf8861317ac43987c703ee2eaa0e4c8bd000a140c0ec4105889a0f241de8b20812f039c04b832528ba013400289cf036e156c32a409781ce01340f683250626025ca2e9429139e06dc6ca8449017d025e073832506265174082899b012d041612d80d310ae44ac3da85ec812f0c4ca14945d03da096c0738325012e365405f8105036e02ec0e48d870ace0c2204bd45d0762494c002807f03de0bbc04b810b03962c4a04bc391081a1334897920f1eaa458404b920c85df006422e407f800a01fa144c4f519e5090e00280bb10ae07620f7c01900d6001435341d98032439c5e641a59d96118c798415b8032116203fc01901762f8c42b842a80d701fc08c806b154e082411b806b03b20e344c74087898e4232035c07f0806021c06e806b02de06944c44087800a100c04389fd01c502265b882890d61020e2ea8408807f00fc121403b807649b203fc5110806021c00289fd0806021c0b280050c1600640f782ef0a0e0584041807f0a1a038c044815b08c212f4a5283690afe2df49cb41ef83de117a0adc0e3015a100c0b0815b0106102a230cbe51aa62d6c57b8c4117bd117e0f688b5132504a600281288807235c201445da1562bf222cc42b17c507960f29358803f19e400f444d95ea0efc5dd444989a6041221fc4d7087e49142d19242887f166c21f440d881a47c221fc59d248d10b620890768853168c323930325f510368f78f47224a025c8ab42fb85f63cbc20c8f2a85f7107c20d918e80d353f4034858b05f5102e00589ca880b013406042efa63636b417742298f661eac1144403800a4d2405742db85b63fca200cf8d08ca3e1a1f9cf6308e63d621f7c46508a2420a121cf631eb2115c768424188822a4a04bc241012d00261218008857f0014329420f9b4a083a01dc2bf007506be6d281ae87af0aac496422f82ca08ba16ac62505a90f360f98986879700144e843c78b4e1f72183c3df11e1025e341809685630c1c15843c58cba197c40f42df877a2c8a0e9c2df0c0e074c9cd41b9919a06e216ac2d516e10ee6935910322ee4a0c493908c875b09b41c143ab87ea0552052d2fb182a106405243a98de604ac711438582ca0e3c00a438382ca005206dc0db19f904761c183850832106c7c540dba6ba047206cce8901b2036c2024173a0d6423c20e8eee823b05cc82a857b02390e9627f84b6874709a489043a18eee1e0475a4351823e0d421b5c2390f0a0daa1cfc9990dc90e4682f9063083a3b9a0b9d35d20aa05cc62482d88367074c0d9438b84122a9a1c2cf65083e49121c1d287246610747be43778b9e25b2184c4f106110dbe4a7894507660ec435b8ec080230044460436b8f661ee43dd815086d332d491b9097098241c21b3c8451aea487420b924486cb0e8c3ad8edd1fe90d8622d844b23d50d765d6837317c90c7e1e4831e86b32a245798bd1179213bc5e7435786e2312a1aac40d1dd50d3e538837115dd0c7e1e58a76863347b48fd845124090ace1598158862302ac1164187867a2c6c0c340b586320c4423280b4863347048ef844f23a50c468de8455236d0c2635984ae860b400421b4159867651041a1412f825e47040ac91b8809f013c749430386c22e0a177c5ef17ed0b9682a82e485c307c4170893085d737ac2cb42e98d560da2172c793080612ac2ec836885c71aac1b242cb85962b12170c6250c521c7a16ec0f324ad0b46367856f0d910b2e31c8ac88573034c5b842b187660ed41468962855f13842b442998532102214fc9ab17ce0f3457b4197832e3fbc0ca8f94832f065c0c8906e85334dcc2ea401d83a206ca00ac005002a0074113401782de06ac00b4237800a08dc057427d834a07720c1c3df16365202068c1830ca9006e00d84bb09960342128c7bb0f621cea126c4d10a12115c2349068845316d4492893484171f3439d42078d0a081c1054139915e0932094c0bb27be02ba07fc51d09610296206907c80d327c4a7e867326dd007e39a812902dd007605780bb0039005600280150092313409c4015800a02bc100806907ae3134023806901fe094400a949f003e0014052866327be0f84114879d203e0ac2034c0d304a203fc00282af11fe0b7c9ef8c1b0caa23b40344251800a03fc1008251015e034c030829e84a302eca4f8919015e313447f93df008e194c128829882bf193c7d940ff82be03fc100800504f9057e0af8385000a081407080af10ae01a49ef415f9d520014a4f815f0725081e3428d8909924a520afc0bb015e246415c801d27be23fc0af806d040d0ae605d80af0caa4f7c47f8f0705310ac63ea90ae855f186c38c80e11696240a13ec0bb015e09f49ef429f803202ec0578131073e0b7213ed493133909462da893c845b23a4116424f829a171a126c8df0f7d092e05d93de847303844b642078caa0f7c2ed8206846f02ec42b40a5817602bc46c83e127be215c02393a10b0a0a6449e8199203e0292118c343053e0cfa09cc139015d08be0338cf6845b171c0a68dbe80d34e8461887cd00d108ae63393de841f1e7c16f420ba48a132c91e4201800a0802103c357030716d43c08182840b001432a40c38d56030a101c58d0e99080600c86c51799071e002844c801b1f2400641af8702) (q (ReplayFast.packedGroup 6 0x460c754804f1e66412c0a5806b04aa29e2036c0050c4206048c1801913fe18842db81ed1d26013c009833d291e319c80f806d10c219444218303037e04c20c1c41b232506068c980b11e66107420891a702ba46620bfc51d0b8d05762d982692025049613493528187107479940b184ce0e0a034c261070501262f082770102012400c806b03da15ec2c280b102ba1e4c06182e90d56008c8c380690176177a058c5850af609dc02481ed1206049401380b101860b9404d918682eb099c010415d800a1d520a9c0191c3905460a88082825f16c439684df025e10da09ece79072e20fc43883d0827302440c79449287d04be3c1877920020baa091c4f702d9047e81c83ef20de11548344117a07e114481d4115800a092c0ec410584e2005203dc16f00f64ab207dd4ff289211fa074c7b10f6e1e5a072c7cf0b621ddc325868d0e4a0baa067c5b71b4a4f6c0268205159e2124310874f07aa2ac410f82210562165a04ec09d00d629c205fc6a301d6273205bc8950e921d2c2ee88ec816b1f5485783df26de15a43f4852310de0a6437f83a715a5027604e800505dd02760028afd013a0bb4574409d83c6027457c812d028a02ec42b821d04122bbc1a786f7299a217446a880b2362054c1be8af4813b02742828afe813b02ec0028afd0f8e17ac17782ed15d2215c104821d129a2bba044c01501cd01c6035801501c900a601382e71b69009e035800509122eca012c15b03de042c177401f80d600541328027004a018407180cf005217e42ff87d50e46391c9298005027201c4492801f01d101c628180b48053009407180cf004e01ac00a826d04ca02041358085000a125c292802d0436033c929806b000a22f460d8971017d0096035801504ca009c929826d0bc201d400280dd00521d8c04e80a1017a009431a8b8f0a160abc32a87ab0f62006403881dd016e04fc37f81270f26079417783192752041487a8378804b022439680890b6200a403580150ec602840128265004e494c1368005092e306c00c80b705c602fc18e813f03ca0f8c18c40bf825e090a05bc06b016d0226014809d01ba01ac00a826b015a002c0ee826d0686022405f87d1171e1dfc07087bf25be13ec28940bf80d60054136826b04ca009c06e8029013a028405e80ad0016008c00286550462018c2828019016f30cc09780b5a4a604fa044c06b002a09b41358265004e00a43b1809d014202f4a4a8023046a00142b4881b0f561f5432a82310a62203400c80b5074a0d62014c06b002a09b4135800500521a7c0f985250a161cb400b833e805301ac00a826b011209b4014872d1c3e01ac3658014805301ac00a826b01020224014808501820374056806b0ab206b4289800b0e5d022636b808900d60054136826501ba060c0148027010209ac0428235000a15a43d587b10faa03ec0798b1b2956125c0bf833907b61cbc3718019267e02d42b487b101ba009c3d580fb0faa1b5c035801504da09940c18029010209ac04285e100322df42808bcf15121cbc20440b580d6001405a80b70eaa124c05f8103a462487c22a922c817f1724410882d012e49548bd83011c020a1204bc4651531022600286d70ca9009e035801504da09940f8807d011203741358005004e0f8442b80f31636186419f4027811201ac00a81f100fa008c0028d25148e54741408026811301ac00a81f100fa008c9b68e470112291c482829681130014305852500fa008c24b936d052d01f604287e70c1a1a7a015c06b002900861c78020804f16141084021804200144c6802b00424fac85880052662077424b81c88043009c193816f0056008408a811f05350086010802706560c541c0802b00d6001403e835b00221954a9480e104e64fac1198861045501f6013802b064e01f2010c027065600ac1938315003209cc85893eb046a4d6c99880df20aa02240ae813d07fa1fac1b380210ee61da41e3407d82de045c091829a8057009c015816f009650a407289c5139500ae1938027812e1ce404b8005131a025c01390b127d600140ee8497117a098c2818242804f025c13481a92802009c0b7826307020d04a2e942903023654121802b017e1564081807f00fa0eaa015d34904c6001424b940118360604692801903de14d440680ad0bc20db45be82ef07220c3c0ef855f005613fc1c393492802001412181ef05de077c015894306f207943e3830903ee05d41628b9880570d7c01541a9804e025ca2e81b716fa50a4a2e8005092e203403594010ad2060497387ad0f5614c40d883a5035106c61d2851282e30b9c1e5413f800a0762013c09704c6009c070885707b200140f782ef048600640028b8f280201fc0f2940280570bbc00c83e510fa20540cd8171173e0b9c5f84027812e009c1318243000a0e3c24b802b01be22f42814027812e50a4a2e8005071e125c015826304d208d400c80bb0486215c692802704fa06c46bc8181117a079409f4027871e006413180bb10ae07bc00284971a4a5174179933f26de009a0f2d181091a2f6209fc1e5003202dc0fc8821105a0bfa013c38f07020eec13485e105e6009c3d585690abe13fc204813e85ff0b5c0ba82ff058a0ee41428465242510262478441175d100e04f945a807700ec80343bd85f6463201dd10500764a1204bd349012e09cc1cf8d86803b) (ReplayFast.packedGroup 6 0x3bba00dc32d0656076408b801b08d209943b4801901561914487888b014a08bc0b940ab81560cac31781ca815719ec1d140318b461b348148948803700c4195801b065a076400c826506263e4408b8f9908b606347c780ab0c561a6c20d8ec5045e524c14b41178656045c838906b0826419c117841f1dd1045e018832506260cac13485b3075a1ce40ae8ee920ce182c33d9207204a0c440a7902c810f4e14495814d0e7d00c600d832d0656076413287690032168c3178313049a00c42bb869d0d461a843238f91207e40ec8218909121e024401e888f111610d478a8515097212bc27880b104d900c61958031010e41fc20d8eed08320eb4842408780620f9c195832d03b209943b480190b4618540c7890d121623f4363870b022e021c0b9c173083607c208bc32d0656076413287690032063c487888b0c5e006c126822f075a0292018c32b065a07641328769003600642d18f9520d241ac062875108e2243c83387f5006208bc774408786260cac13485b30c12481c2de88f303ce07ac811401b824a006c026832d0656076413287690032168c18980870466045c0f586a303d2027ca8e80a3018200140ba857d031235741ca92e507a22d944ef8bf910da18c42f241e98d461da42d1826b20d240b4480839701de07a4484891d06fe4332135c451205e185c0778909023f1a0c8664087810e006c196832b03b209943b480190b460c4c140811f04d6063481d841d01623b8a135d02b205e09ac8164281809a0c4c19680a3084a2f442be88611ab909ae1f386a303d61da42d18615031e4c5c48688fd0bce1b1a0c6c7690b46185c23f890901df4b5c42680ee823f411c8429037072e1e9a077c6a30515021e192832d00360cac1328019010d028ea8e817526a1021e317879b03b21da408f8bd080370cb419581d904ca1da43178325062603bc127818d01461e6c140801b06de021c343800504d5021e043906a84d7326c638839704d5028e142832d01460a4e13381308147028c6d94289809a4e92142c313064a093c050844307660634077832d06560764132876900320a1430b83d7072e18bc144908b20da116c3438c61056a3172144c1d90b4628cc5c58687275a2142142c1d9205a40c4819845b09822f22140c76907ae09ac644418d81de0cb41958019062640ec05081d9031a0ebc26390451b66147415486230fd24d020c6d03b2082116c5e440ef8972099400c832d065607641928313049e06341eb80ef0d0e40c20c6c32b06260634823832b062640ec0ae83ad04db40f42088ee2831b0c4c192824f065a0cac0ec826500321a0c077902b0c2e433448492d7105a002481180691dc6107481d40ef89721da42d186a307ae1b34077891d123e183c45f890b267e191428a818d20661474135d03508ca40b2077c5a301de1b32127c62b049e3572132c0b106560c9482f832506563b9c20e906308220574830424b9e8e0aac78d401d836600720ffc5a7119222fc415891d03fe18f45b3423981d61a8c58b4233847208ca122c0eb0d460bf211cc451089648ba119c8cb24d908c6144844484570b2c0358005294d086e0d8829c82af06c40ab42118b4a190a04bc45b012d082e0d887a2804300140104187830e0d0a0fbc11906a106e60b781b8836b0dd40da40a7863e0912010c655014e01c405380211561071e04f86d68043029c0e381f707c2188460d8021010a034c88782d3113e038a053c65528620f540fb80a728621d3c4e340a78416188414b80a71e0e50c2105c06b0c42544414b80db2a22188414b823909f61ab20fbc5b50d490226035808883e33bd420c8ee883b71f444b6856883b3424c83a841b08323be400f90a48393097401541bf8b5e295c30183771861001ea8e8aa707ba0f840038ded003222720d8c06b0f6206c42b481ad0c6906c63d882ae820b007c06e82dd071604120cac195099206a6020811126ea0fda072c5b501ca0e820abcbc5035a055a038c0d300e1068e24182d50909060e91c9247098a41ca010c02104f106062d486cc8263076c01041138ed204f206dc3fb0d59030e252854f29a502a6130801480cb464c0548065234d02a6054801f1e6502a60c1919e80cb10648cf404f8dfa082a024c86f25fa036a003c06b00ca3ccc003804f235201247e284630302460c8c980a9234e11f4825814b00322a22054c0c300cb01946c091a680cb013c8d48065000e06040d1918280cb36040c08007009e46a40248fc508c6460c0f68015058e535c2908112800f00140c09183017601946c0825f10ae04c47998181230606fc0034065a34e013c8d486830b3602ec00c823500923f142318181230601ac54981a9000e00e40a58f3304ba445442b8065229224ac054919a8093013c8d481812306001403580490362097c12e91a71e6600643418a930296001c09841b1800a0762024c005009a013c8d48181230607240d88007222a001402791a90302460c70580190176215c0f7814b1e66360406e91a7233e1a0c0248ba108260b148cc91490e1a0a4a0ecc1812306013c8d4804d03934d5c8d381a384ae054a036c7910409013e00c804f000a01b48a485b70302460c03581a327be06c400381c91b0209748d39115058a2e8454185eb17462b4c01441c99e6606fe0a581ee836306040d4d18302630f8c8c4404f8302)))) (q (q (ReplayFast.packedGroup 6 0x4a48b793a501250076003801d00360194018803f00b60cb421f80392486107c91840399392064407584cd03521074302401d807e016c3b48007065a10fc01880650162006c195801d011e06441608039027a02440be9237040e45b40bf9224811f3fc420d8822803b00fc02d8769000e0cb421f80650062006c192801d011e10747dc82db072e185c077817b1212433434080e8811f1da40c882c1069200e409e817d099645a48b5808f22ca024622b8172811f023420b8112811b13c40ec401d807e016c3b48065003602340c882c102f60e549c2808d007e016c3b48065003606440be82c100620074047825b0d0609640028b60803b001c196843f007e016c3b4808d0582024400d8065032205f40188053049236641618003064a0cac00e809c8123006c02d803f00ca06440bd83950d4600c401980eb064a0cac41a88330ffe1fd447e8853021a1b1c7b481450e160d141c9825b013a06cc6fc808b0165023e0af81732261023601f805b000e0cb421f80650d46006c01881eb06560db404684cb099a0d947f7817f1fd20fac30a808f11e6242c00c811e811f17042e18fe7055a3eca046c7690d4600cc07581eb017e08e4366841d032e051c48e891f1a6e21344858f6925a60e641e1808d1fda05fc7f483eb0c2a433440f867f078a16fc2e18432811b22fc35181eb07da10e4a7785150b8e3fa430a90cd103e19fc1e285c3026d016e055832d01620472022c175000a054a01fc0ab064a02c454f40318036019407580b1000e0c94189832d06da029401f8f551a0e045c7a384cd00b609ec0188ecf049e04a47a5818908a206a2018c4cd00820f9c35180eb08d200c44a4804503521d943af88831112077c0c5884d11fa3da496994e9025650d4379886710d2219442d81cf11f60d4c04686110425016e0588325007e3d1c052832d1eaa006c02080650d461f8426683e7000e045c68380eb03d60db478c861700b64bec02281a91106222444381df25ae213440f88fd12163da496986cd29d204ac1ce839b0eca02440cd808f261637f406483c5265d024637a8813101e216c47a85c506a5016e0528325007e02c47a3845b1e9900fe052801b00ca02c4192832d065600fc0488f6500b6116c7be405b81620cb4195832500360194052803f01223d9400380eb1e4e0c4c02d8397055616940d484b9184e0dbc5dc405b812206447708f27072e03ac02d8f6503120aac026815c81231a8c2d1876901220104266817d07ae00e40c081891d92248c026888b1e2a4e9478f40918d4603ac78d824b07ae0e5c12284cb184e0bdc7ac8f5f0a3a07a4768403f814a006c03280eb0162001c1928313065a0cac01f805b0b461da4048817d029a3d7c0dd8134812306240948eda80b73d947c384010b4a065201fc0a50036019407580b1065a0cac01f8f650b4a028c770819108d206a4613817f1eee11a4160809100b61fc43fb888f12220a9410884911ef9028e058832d1a42028c09481250af615f415c84450e1a0d9a01fc0a500ca02c4003801b064a0cb419586a30b461da40c7891d0d9a12e42668c27000605fc01f819f019e028c454857d057208c201fcf591da200fc0b9418f814a019405880070036213445f92d3072a033c0c78ed1069206947ae418f8ed21a8c2668181006205f448f83c31216063c76a85c702fe145421d8ed8814b0194058800700360c941968f8d1ea63d8c0528f2503ce05f4440876b0ff21ff47c2884d117e222496992fb072a033c01f85c702fe145421d8f80814b0cb400380b11f1a006c7b184cd00ca1a8c1928f53072e02949698edf10aa213402687ff123a22040c08189079e09149d28f7483cf06240c881291dbd06960bf803f02e63d620cfc1291e36092c12282891eb105363b485a300ca02c4003801b064a0c4c7af84cb07ae3c6c092824f07e605320aec425274a0ec47bb8451177104a602694be819f0cb406740398072064405f40cf833e028a032c0b1062605741968007064a3ca409481e704d2019400d8f2b26a6033a0aec1e70626069420d841502ba462a0d2c1e706264634208815d232904a60f383130162001c0ae828e819f13343b481291d96069406741e7862602c40f383bc83d350049a041e785f6467420e82fb1e59076626980ff00460aa20bdc2f925a505ce160861501224da4a24805a82a709640a9414f84b64ae2012c4cd004904d626581350ece02fc8c28fc3058202720a6c17d017e1a8c01986cd1ec63d647b0891f0c2a242c0bd4135807200cc0208ed082533b2c1608f30822f168c2d491f08227486c8b181131fcd03a67f5819123d9033e0188577085102960c8803901d61a8c1cb88310221024e1eb8245244d00962d480eb0d46024a003c117065a008400280070b6e006c192831304d2099c0ba8653154e34840018d1b1a0a33fc680860f0b860f9c2d48134800f0014012801b064a0c4c1968655014a4f6c067826902ea000c07488b9000e1574266815a804b0094052c11700ea0cb40524025a7b6033c00d8325065a00140ba865501d2155c0028024814b34440ba401b8656006c052812901620ada094c0b1022e0294196832b02ea000c9f08d7a822f008409440a586560eb40ae80a520d6419c20a8ee8814b05741d6832b0149006e00d80ab84d2001489040a5814a106c21640a586aa) (q (ReplayFast.packedGroup 6 0x15842c88467098e3bea03ec08d0a6501b6229843111362dfa031c53b0aa6119c2c04041800a195402081fd1575010629b858100d614ac02084c7098213342a98533178a0002020c0210a7e08f445088e7118a23f4452882b0a56001432a875d00d600bc29980630aa601b45e2848b0002010416888ef0e1614f409a93db052615c4389854480c71584227854a80b3114c012402388a210bc9688210802711442174007800a001c00c8d7f17c5001e141813d000e02ec9ef807f003201ac5468209000a2f8c10e8bad10e62f9411089310c520322003c13d0506004c069806b01c64d2400f8007004602a412e80590ec60c34608405980d6047c031869e80474d24040801f01a6038c035885713c643fc3dc805921fa144a003c01306da4d24042801f01a6038c0358b7d113e01f44819461000d004e01180d3002644ac9b640138026034c035821d043e4d249b680a904ba03bc0d580b912f60cfa031c10d067d004e00980d300d60014072807f0412087c08980bd02ee037c04880a904ba049c19d82f100322f8c5d68a8d0f960dc463d834c8047034c0bc8023043e0f4c06b814680470f4c06982d9051a215c33886750f6a05e41da810d0d3e04c410a82a2802701fc1dd80d300d6087410f81430292044c0098023052202f40bb81b901be02a412e806302b20acc2bf814d022e145a0a6c019177a0f045f3411386c6051c0898877026105260a1821f0776034c06b8179028f0d8c48b8039021a00b20a1c3bb053e050c3a78acf0042145a0a1cd5307920b7a09fc469004904f6002815a81cb034c10e8b79070206bc42b82d9041e007c2d982a281b71e340b780e48007000c06d41378006076a072c00301c904d600181be825f000c0a841238006048a094c00302850496001812e80f7000c03d40838006020a08fc00305b9047600181f6822f000c1b5411580060c12089c003030d044600182e0821b000c58d40b9800602e2079c003045103be001827c81d7000c4bf40d18006034202cc00300b1018e001806281d3000c0b6406f800601ba067c003139503260018198817f000c6bc40b380061aca055c0031b2902960018dea8147000ca55409980061c7a04bc00301e5024e00187be8123000c0ee408f80061ca2045ca950bd62a4a03cd4cd10ba2354405940f082e4fd203bc00325bd019610d802a80b7077c4a8402580d60064032805b000a0092032ca890176080409f8bcf000a2f3442b8209043a21cc5d4405b871e080202acb6f033a0bc435f8038804b015409f806b00322f34544802517520dc49a4801f255d0156100813f043a090a022c23500560112029c235070501160e0805304ae0112029c05303823c4c11f804480a7070412a804580363d0201fc09724de113c94040398682006c19e4033a92624ac0d14009a5ae20b40044031803e039a012c0210229002e12f9352800f001c1bd8373155d001e1ab8ada8007391c05681b10016006c0028e472a3a00640018aa707c200e46e982c51c321a245d04003800e000c71b8031015a06c4005801b0072383a001caa704120f743de800310fe00fc0228275003200cc0128030807f0f743de8aa70412000c43f800703aa0f846f3801907c60b147108b95072e0efc70282190139000e1ee83e1000602b40d894f704ea002c00c8033803600cc01c8dd280672a9c1ee83e107c60b144428df0800700cc001803112c100ce55382090485001e0198007007e002c022c0ad006100fe0038031000e006c01983bb000654741998d81000a00fc01c8d60807f00e41f081ef00322a9c1ef8e251ba6340c26682c50292056c5c983ff0a162e8a01cc3e103de00641ef80288067001c0d88031803e3442003c007066a001c01883311b4d00c60038019154e08241ef81f5064e09c471082510605001e01880ad0032000c5538d7b000e369c04a8829111600cc75e8b7b0b2225840368eac8067001c5538209046e0ca413840079af6006400183df000e38841998ebd04a21334619850d06b900c600c8aa707be0f8413a8d4b1c0a06c4a8e800b1bce0b145c98347000e3882012c1b1001500762789550803702ac003c031000e006c20e8003065a011200dc025007e016c0038769003a0194058801b099a05f41eb818902522b42012c03f00b6001c00e8065003600949698851121620f43b485a3003205ec0c4812922da185c32082e7050d009600e803f00ca0e541cb80cf22d9001e00e804d00b6019400d8039004a022c00392d310aa1ffc6958880800f0074032803f0062001c1ca8397019e10748bf402580b6006c01f8031006601940758007082200940298055109a3da49698345072e01dc1ca80ce80ef45d40a7911280ab133401987f900ed00961f380eb03d61f643ef87f9123a214c0124039800e0cb421f801d00ca016c35181eb00360cac921809125a62154429803900f2060c0478055014202346fd921b0c1e17041f4857880ab006c018803300ca03ac0f58007244e0fac3f1805300aa44dc156921a811f0cac19680070306016c00d8079097200c40458405034e023c20b921a811f001c1928313011a13c491385ab01320ed404740398036016c032801d01224b4c4268007065a10fc01f80390061024601f8065000e0e541cb808f819e45ba01cc04d0d4600cc07587f9123a04443668189079e) (ReplayFast.packedGroup 6 0x29c0f0816b10f221f443a885b102a218ca668353286a2a3c0e28a870336151c2a08a8d01862a42003c50b00be02ec42b821f01a61fec6d280070066141408e403380be034c00380bb10ae087c9ef806b1b4a0d6c013c09704161a7c06f4007804a017c1c782c3000e0fd402f80bb10ae08849ef87fb00a200cc088850501b20064608850f004d00ce161800707ea1f5405d93df01a6001400c8505011e03640aa803303c9000e9a480190176017c3fd806b10ae07240468bb5010e0db49ef80d31b4a1414001869f021a025c19f8339203e0322043c0190176017c3fd8005176601ac42b8051010d023600c80bb00be1fec0028bb300d62a1442b805106f6021e9a4801f01524aba041d4bb10b224a40ce40438b5e010a027c6550dfa0344027407d8d3e0374086402f805e2034368820280e316142be804280db02940214067a0b62e8a031d053209e106c20c8ee5003e416201ac5a70069017e0028071015d017631b802480a300849ef404587f22244210403f807e040a000c00128350106000820c807b000447a401d879a046a00bc283003205c2009c273003609da007d0070d064022000c001001e004c004c5b10ba20142000c571000210742c040018012160400b85730026000400785330e62059426a84f10a25003e02e852680030174293800f0026019c29e8165044e0cbc13080010aa200f46ad8094802f15142b985710b02002402e80130a4e14f400b800104a6208445f803d0a661354278801d13e203f408080be802f003c015801309c6058400b8105017a086a004c581001210742b840098ae215cc00481c90aa1002602f800f041200249ed8277001e004c2dc802327b6017405d80410b0a03740408527090e101a020c00f01764f6c00985b900ba004c00280810ca2010429340238c3e0afa004c2090026003c1998009013e0c8429c8023045a14da011c0190d06008a004c53f0a720b14104804500121a0c423816880bf0cb4009402f805e1e3402f816f102d00be2508c31005d017e06d8777013100be40b85b11fee00bc2cb4035806a08ec0fd405d8b0201742b9840f003e15c202ec4110b0101662d880518e5a010e0028602807b130c24e400f8a761604007813f0a71003e00780590a65003e007803d00a205bc009878b0b6a000427286af09ba0174a92851f008615c202cc00f00a2122c0098001064615242c0853b0ac2158c07886a90946232441583370a7a0aec15e405180260cd4000403d80c60092007c53b0b0200f42b080510a7211a402c8553099201f4007405980be15c403685270026016429984d9003a13c408085ab0ace03a2036c40f0b01017e00980590a66136429d858100a214e423485a50d5e00f42d8872d2a4a1d743bc87830f1e02940b7848b0b2e064416080fb027214fc315853680a3017c2b880130b6a0164299805101b604ea02fc0590a66160429d85610b3e017403185530992064c0638b1c80bb160400985b50f161364a92840f083a149c2b9872b00ce13c42d5808280b314ec2c08013098612744628889129214e42da80590f16009422985190a6d01662c084c3093a230c472853b0ac2018c706855280a31cb40094043902e0262020c7810eee020c27b8092806f1e2c26f80c9059d00be30e809880270144295853b00b2004c01785330b0213340ab8000805f13042c040138b02016429580410a72168c028853b0ac200dc29e8043005e14cc02e83f71106223c00985370a3a134c641405d805e14cc22885370a3a4d04046849a805f010c01781ff059900de02c80510a76010429c852b0ac2013402e80370a6600bc02f8c350002372c29b40378ae600dc2d1808707ee220c447801300d9021e228806d8a6e14740f4405d80a214ec02c852b008214e402e800100be14cc0f6802508a214dc05080dd0056028c34f405f809a158401788bf186a247429b8bff01424c8c245405d80a214ec02c852b00d6007c0158bc50ae2099c29986c10a89016629580410a72168c028853b0aa601642c08465021e04cc29988e311ce223c444801307ee017c97d8537006e14f400080a10ae607b407c869f0055016629584c70b01014629580410a7201442a9876701221602028c52b008214e402c8533015a134c036853d0b02014400080f900ba14dc07f84f10a4e103c018857080db14ac0208539010e1604028c0590a66134c2d180ad0ac2158c23492fb099a01b444188890a3a20e43ed884d11fa32ec2a484f10a0e3da4a74852700a22b5a043c52b008214e402c853309a6168c2b2800101f20cc424582c10ed2031429b883901fe16042a484f108d20634043853e80b3160401e805880a30dd40e181cd0f4201444a694bb082e520a02ec565054a2004452405988d20b32028c5650ac60172020c58100a20164020853a80a3014429b407d9112064c123406d8a7614dc2c085a9099a01b2028c0410a5614ec2c0861f01ae15c4071875d0122154c3bd87850f2205bc245807d0982014429989390a3a02cc335843c80fb187c207852700fa209c2c9841d0a7a15cc2db8f0b00ce04ba071c61f01c6154c32b8d270b6e14f4028840f0a4e01f44138cf480a31334260800100a214ca03ec8c5005e01f2071c5610b22119c2638091111a22243b5882b11ce122c2a6819300020cc467a853c81af187c0028c1a8123))) (q (ReplayFast.packedGroup 6 0xc009801f0ba6002c00c8005001a02ec3f4801d0922017c00480171a1a1c8c03b80eb12b2008402e82d6803f0064002800d017600543f4801d0922000c02f8013001250a403e8de312ee00a40de40158006004c2e8866e8027000c05d805f0002004c82a80d5090e007c0118014803f000c000805f0026415406a80bb0136100c67e822300fa0064002800d15d6007c95782790092052c02683cd0395007e02f839f0025000e00b807d00320014006805f010a020400f80dd00564fcc0128205060e00842498637250a17ac001838f00524aba015c01f00be02ec04280c10136033c0e880dd00de0002004c0090261009e9898c3b2509008600280070065007600c8f6c802b004413c40098e5a002402c80710b0e162c2e68125000a007c017801500420cbc18b87e90062517497381b7003a2cfc40d85690f560ed4012805700690086396800900b2174c2e6858b00e2161c0928015000a182c00f8031285209bc0268073066e0c6c06740158e5a0ca400283330b62007c6864011800a00542da865500be04c4070801127e64dbc9d880608023017c00a85b5026216bc2bd8010802b005432a87d10f1615a200ac1090ca6187c9b7805f2a5204c400f8011a61e00060008c11003201f40148025003200140068493000e02ec0358d87002a004400088c7009e02dc1858637006500460008c11000e0042000cd87070a0002008c01900d6001403382e70019000600380050022361c32a87d1000100466c38165002a0bd43f48267084e014c00c800d0a1e1724414888b004a07941fa830b00422524008823327e64ec400740218032003401980030a1e17ac49d863703ca4a12000c569000a4aa40b2801505ea00142b4803715e20064006802100d20db403f802727e61dec3c8809d004a17c41db80012751009e01986c30005007601f802480231a0c008401b85ce019a008c019001b006c02f838100d600340158bf715260dec27f8beb0de204b43e4801100f2010c3d9894310322c4a008c06b001a00ac5fb8a9306f62fac09687c9008601e41dd8ac1128500365f1801b00be0e040158bf707962a4c1bd800d013a53b40858bf900c60d6c0088027160e007401682a10dda03d401e8bea801b00ac5fb801b06f6078c9f98bf90d8600347388bc100821d140658543179900360158bf727e62fe4361801b00be0e041bd81e301761ecc39e87ab179a150c065804125964ccc5f5800d17e100ae00d805f01760f2c28883890faa1bf454990af28c636e40f18ba10a0a2fac09680b70a1602d45f18bd9019a19941fc8bcd03ca0fd421188d3008a01d445685e111a223e413b84eb0dbe089424c859917e1006e02f802b071e00e49f9809d00b607843e8802b06da2ecc02f8bf70f92006c3a7838d152604ac5608be3185e042c5e981b50d7e200c40582090f2a21644998b6f00aa0bc4023804b0765006e01c93f31626006a02dc3bb003700ac5d9805f071e0e3400d824117ed00e60158bb300be0e3c1c6801b17ee2a4c0a0806d00be00ac1c68a93071e2fdc00d80391766016c020844080b74e1c0328b28807300ac02d8a9303c62fe43e2806d0ab22f8c1b68bb300be02ec1c7801b17ee1bcc0b386c30f52110408383a912520eec020807510b252ec5b7820905e209cc01c92a3022901b65d9802b00b62a4c02f8943071e006c2208bf680b70e3402f402b80fa00ac04e8bb3079605141b8806d17c6042c031805b29da0d6c0088027160e0f344028bf9005a204407a821710c22fc4589834a80db0274a73850b17ee1b545c78bf8807b058c10b8cea80572ecc0158bf70de6001c5d0806b152604ac1b881e327e62fe43e2805f00f213fc5f181670d861ea4083827f0752020c494804100ea08241648b291bc609dc01e85670e7a01b203cd3f317f201ac54987c517d6144c021855902422ca4020402b800e2e840358a9302560dc49f98bf90f8a2f342828beb0dee010c1dd804102f201e40309401017a00ac153407997b20794240404383c60f94a0c887900ea2344a0091b117b101065898bc127e60f045fc403586320d84900844723e100061fa867b092617ac8dc87d10e16010c3ca873d0bd6124c1fa87c70cf61c2c91792310c160eb4131863b046a09a49b0913321d219f401a80410002208437790d4808754a4021922e80cb048403c81190a261cc40d5816f017a0194098805e80f306ac0b781ad034201e405e80ab06c5015e1e4805680a31ecc03d402b80a200aa03ec00703dd00a6003802880f71eb4091407983ae01ea01bc78b040603cc01b405183e601f2025c6211d620a52023c0bb004e061407b81d2806700641b44027808e012c07340238b6e008a001c01917ee000c79d40078176000c9ef9349038e4db2001d34901764f7ca458da500be1a7c16180bb00a2034c42b82090006001c01980190ff644f403581c90152021c00f821f27be001411a8027021a028c9578bf917ee05a40f183f10106211c1e086c30ed201e40764087803e001402f82350032478c86885a703f22094425816910e6133c0124033800e02ec42b805f0ff601440358005003200cc00f80a9011630cc8f1822b004900ce003801900d64cc40568003152a1bcc0028a9301764f7c13d805f10ae087c10480d30ff63694619803301722a3ca668859125218ca019ca97013a) (q (ReplayFast.packedGroup 2 0x17ac96b9285228200ec3d2892b22f1002e00c8f3a8003000c00c8005001a02ec04480e70102392c018806b00c20004094840700a20b9461992af026e30c2000c00300620002004c019000a003424880610039000e0098019000a003405d80150fd20074248800300be002403581bd001617fc00d400b802a) (ReplayFast.packedGroup 1 0x1c00c8005001a000c04480e7006201ac0048001002202c4054800f203a0e3c013800b1042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38811 : (runProg 6 (evenMask 217) (s38811,get4 s38811 0) p38811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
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
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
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
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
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
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h72 h86 h88 h90 h98 h100 h102 h104 h108 h112
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u72 Z793 72) 79) 112)
  have u26 := (R u90 Z1288 90)
  have u96 := (R u32 Z1606 32)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s38811 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3420,Z7014,(R u1 Z3 1)⟩,⟨(R u90 Z904 90),Z4366,Z7710,(R u90 Z904 90)⟩,⟨Z1808,Z5440,Z1808,Z1808⟩,⟨Z2691,Z6426,Z2691,Z2691⟩⟩,⟨⟨(R u72 Z173 72),Z3620,Z7146,(R u72 Z173 72)⟩,⟨Z1032,Z4935,(R Z7828 u104 104),Z1032⟩,⟨Z2019,(R Z5796 u102 102),Z2019,Z2019⟩,⟨Z2871,Z6615,Z2871,Z2871⟩⟩,⟨⟨(R u65 Z450 65),Z3794,Z7270,(R u65 Z450 65)⟩,⟨(R u90 Z1264 90),(R Z5087 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u108 Z2271 108),Z5978,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u127 Z3057 127),Z6753,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4142,Z7575,(R u79 Z658 79)⟩,⟨(R u90 Z1422 90),(R Z5282 u102 102),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2528 113),Z6166,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3214,Z6872,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3488,Z7052,(R u65 Z27 65)⟩,⟨Z950,(R Z4592 u102 102),(R Z7742 u98 98),Z950⟩,⟨(R (R u36 Z1839 36) u44 44),Z5492,(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,⟨(R u113 Z2733 113),Z6482,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3666,Z7169,(R u65 Z227 65)⟩,⟨(R u24 Z1079 24),Z4960,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2108,Z5818,Z2108,Z2108⟩,⟨(R u49 Z2920 49),Z6662,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u90 Z504 90),Z3847,Z7341,(R u90 Z504 90)⟩,⟨(R u90 Z1323 90),Z5130,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2328,Z6026,Z2328,Z2328⟩,⟨(R u108 Z3100 108),(R Z6786 u104 104),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z702,Z4228,Z7621,Z702⟩,⟨(R Z1470 u31 31),(R Z5324 u86 86),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u49 Z2545 49),Z6210,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3235 63),Z6902,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3524,(R Z7100 u104 104),(R u1 Z44 1)⟩,⟨(R u24 Z976 24),Z4648,(R Z7765 u98 98),(R u24 Z976 24)⟩,⟨(R Z1920 u102 102),(R Z5622 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2775,(R Z6535 u98 98),Z2775,Z2775⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3699,Z7200,(R (R Z298 u86 86) u102 102)⟩,⟨Z1096,(R Z5023 u102 102),Z1096,Z1096⟩,⟨Z2144,Z5845,Z2144,Z2144⟩,⟨Z2966,Z6710,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z557 79),Z3876,(R Z7380 u104 104),(R u79 Z557 79)⟩,⟨(R u90 Z1339 90),Z5177,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2358,(R Z6074 u104 104),Z2358,Z2358⟩,⟨(R u63 Z3126 63),Z6826,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4283 u86 86),(R Z7650 u98 98),(R u15 Z728 15)⟩,⟨(R u32 Z1504 32),(R Z5360 u86 86),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2597 49),(R Z6266 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3265 63),Z6944,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3587,Z7119,(R u65 Z115 65)⟩,⟨Z1004,Z4700,Z7792,Z1004⟩,⟨Z1939,(R Z5679 u102 102),Z1939,Z1939⟩,⟨(R u63 Z2814 63),Z6571,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R (R u72 Z401 72) u80 80) u104 104),Z3741,Z7246,(R (R (R u72 Z401 72) u80 80) u104 104)⟩,⟨(R u32 (R u24 Z1184 24) 32),Z5048,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨(R u108 Z2175 108),Z5903,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u90 Z3007 90),Z6730,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u108 Z606 108),(R Z4088 u102 102),Z7443,(R u108 Z606 108)⟩,⟨Z1387,(R Z5205 u86 86),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6122,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3184,(R Z6845 u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4312 u86 86),Z7684,(R u32 (R u15 Z761 15) 32)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5398 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2647,(R Z6323 u104 104),Z2647,Z2647⟩,⟨Z3324,Z6989,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3436,(R Z7020 u104 104),(R u1 Z8 1)⟩,⟨Z917,Z4442,Z7728,Z917⟩,⟨(R Z1815 u100 100),(R Z5474 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2697 u100 100),Z6442,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z191 u100 100),Z3637,Z7151,(R Z191 u100 100)⟩,⟨Z1046,(R (R Z4943 u86 86) u102 102),(R Z7832 u104 104),Z1046⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5801 u102 102),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u24 Z2878 24),Z6626,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨Z463,Z3810,(R Z7277 u104 104),Z463⟩,⟨Z1273,Z5095,Z1273,Z1273⟩,⟨(R u108 Z2278 108),(R Z5990 u98 98),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3068,Z6761,Z3068,Z3068⟩⟩,⟨⟨Z671,Z4168,Z7587,Z671⟩,⟨Z1429,Z5295,Z1429,Z1429⟩,⟨(R u113 Z2532 113),Z6182,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3219,Z6881,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,Z7067,(R u65 Z31 65)⟩,⟨Z961,(R Z4600 u102 102),(R Z7747 u98 98),Z961⟩,⟨Z1873,Z5497,Z1873,Z1873⟩,⟨(R u113 Z2744 113),(R Z6494 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3680,Z7177,(R u65 Z238 65)⟩,⟨Z1083,Z4965,Z1083,Z1083⟩,⟨Z2121,Z5823,Z2121,Z2121⟩,⟨(R u49 Z2932 49),Z6670,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z517 15),Z3858,(R Z7346 u104 104),(R u15 Z517 15)⟩,⟨(R u90 Z1327 90),Z5136,(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2339,Z6035,Z2339,Z2339⟩,⟨Z3108,Z6807,Z3108,Z3108⟩⟩,⟨⟨Z707,Z4248,Z7632,Z707⟩,⟨Z1481,(R (R Z5343 u86 86) u102 102),Z1481,Z1481⟩,⟨(R u49 Z2549 49),Z6226,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6908,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3546,Z7105,(R u65 Z64 65)⟩,⟨Z980,Z4663,(R Z7769 u104 104),Z980⟩,⟨Z1926,Z5635,Z1926,Z1926⟩,⟨Z2779,(R (R Z6543 u98 98) u104 104),Z2779,Z2779⟩⟩,⟨⟨(R u15 Z317 15),Z3706,(R Z7228 u98 98),(R u15 Z317 15)⟩,⟨(R u24 Z1136 24),(R Z5028 u102 102),(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨Z2154,Z5855,Z2154,Z2154⟩,⟨(R Z2988 u26 26),Z6716,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨Z576,Z3881,Z7422,Z576⟩,⟨Z1355,Z5184,Z1355,Z1355⟩,⟨Z2368,Z6086,Z2368,Z2368⟩,⟨(R u127 Z3151 127),Z6830,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4292 u86 86),Z7657,(R u15 Z734 15)⟩,⟨(R u32 Z1514 32),(R (R Z5383 u86 86) u102 102),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2610 49),Z6282,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6972 u98 98),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R Z7129 u98 98),(R u65 Z126 65)⟩,⟨Z1011,Z4725,(R Z7797 u104 104),Z1011⟩,⟨Z1943,Z5692,Z1943,Z1943⟩,⟨(R u127 Z2837 127),Z6579,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z406,Z3747,(R (R Z7250 u98 98) u104 104),Z406⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5057 u86 86),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2189,Z5931,Z2189,Z2189⟩,⟨(R u90 Z3011 90),(R Z6738 u98 98),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z618,Z4098,(R Z7447 u98 98),Z618⟩,⟨Z1392,Z5210,Z1392,Z1392⟩,⟨(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),Z6134,(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112)⟩,⟨Z3195,(R Z6849 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4324,(R Z7688 u98 98),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5403 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2661 36),Z6339,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3328,(R Z6993 u98 98),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3452,Z7036,(R u65 Z19 65)⟩,⟨Z934,Z4460,(R Z7733 u98 98),Z934⟩,⟨(R u36 Z1822 36),(R Z5480 u102 102),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2701 49),(R Z6454 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3652,(R Z7156 u104 104),(R u1 Z201 1)⟩,⟨Z1065,(R Z4947 u86 86),Z7841,Z1065⟩,⟨(R u36 Z2036 36),(R Z5806 u102 102),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2906 u104 104),(R Z6639 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z484 u26 26),Z3817,Z7292,(R Z484 u26 26)⟩,⟨(R u90 Z1315 90),Z5101,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u112 (R u108 Z2287 108) 112),(R Z6002 u104 104),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3084,Z6768,Z3084,Z3084⟩⟩,⟨⟨Z688,Z4188,(R Z7595 u98 98),Z688⟩,⟨(R u90 Z1436 90),Z5311,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2536 113),(R Z6194 u98 98),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3223,Z6888,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3501,(R Z7075 u104 104),(R u1 Z36 1)⟩,⟨Z967,(R Z4614 u102 102),(R (R Z7752 u98 98) u104 104),Z967⟩,⟨Z1893,Z5507,Z1893,Z1893⟩,⟨Z2756,(R Z6507 u104 104),Z2756,Z2756⟩⟩,⟨⟨Z267,Z3686,Z7186,Z267⟩,⟨(R u24 Z1088 24),Z4986,(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2131,Z5830,Z2131,Z2131⟩,⟨(R u113 Z2947 113),Z6694,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z539 79),Z3862,(R Z7354 u98 98),(R u79 Z539 79)⟩,⟨(R u90 Z1331 90),(R Z5159 u102 102),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2345 u111 111),Z6054,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u108 Z3113 108),Z6816,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z717,(R Z4256 u86 86),Z7640,Z717⟩,⟨Z1494,(R Z5347 u86 86),Z1494,Z1494⟩,⟨(R u113 Z2569 113),Z6234,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3252 127),Z6916,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z88,Z3557,Z7109,Z88⟩,⟨Z984,Z4672,(R Z7776 u104 104),Z984⟩,⟨Z1930,Z5640,Z1930,Z1930⟩,⟨(R Z2801 u86 86),(R Z6555 u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z3719,Z7235,(R u79 (R u72 Z331 72) 79)⟩,⟨Z1167,Z5033,Z1167,Z1167⟩,⟨(R Z2162 u44 44),Z5866,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2992,(R Z6721 u98 98),Z2992,Z2992⟩⟩,⟨⟨(R Z589 u44 44),Z3886,(R Z7427 u104 104),(R Z589 u44 44)⟩,⟨(R Z1364 u31 31),(R Z5193 u86 86),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u112 Z2377 112),Z6095,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u127 Z3162 127),Z6836,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4302 u86 86),Z7663,(R u79 Z747 79)⟩,⟨(R Z1525 u26 26),(R (R Z5389 u86 86) u102 102),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2623 113),Z6298,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z6979,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3602,(R Z7134 u98 98),(R u65 Z130 65)⟩,⟨(R Z1018 u88 88),(R Z4905 u86 86),(R Z7802 u104 104),(R Z1018 u88 88)⟩,⟨Z1978,Z5706,Z1978,Z1978⟩,⟨(R u127 Z2847 127),Z6594,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3765,(R Z7255 u98 98),(R u1 Z426 1)⟩,⟨Z1235,(R Z5076 u86 86),Z1235,Z1235⟩,⟨(R u108 Z2217 108),Z5951,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3024 63),Z6742,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4116,(R Z7454 u104 104),(R u15 Z622 15)⟩,⟨(R u32 Z1400 32),Z5216,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u49 Z2512 49),(R Z6142 u104 104),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3200,Z6855,Z3200,Z3200⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4343,(R Z7695 u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5409 u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2667 36),Z6402,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3372,(R Z6998 u98 98),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,Z7044,(R u65 Z23 65)⟩,⟨Z940,Z4484,(R Z7738 u98 98),Z940⟩,⟨(R u36 Z1830 36),Z5486,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u49 Z2719 49),(R Z6466 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3660,Z7161,(R u1 Z213 1)⟩,⟨(R Z1074 u86 86),Z4953,Z7852,(R Z1074 u86 86)⟩,⟨Z2084,(R Z5814 u102 102),Z2084,Z2084⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6647 u104 104),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z497 90),Z3830,(R Z7333 u98 98),(R u90 Z497 90)⟩,⟨(R u90 Z1319 90),Z5121,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2318,Z6015,Z2318,Z2318⟩,⟨(R Z3095 u44 44),Z6782,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z694,Z4204,Z7604,Z694⟩,⟨Z1454,(R Z5319 u86 86),Z1454,Z1454⟩,⟨Z2541,Z6202,Z2541,Z2541⟩,⟨Z3227,(R Z6894 u104 104),Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,Z7080,(R u1 Z40 1)⟩,⟨Z972,Z4628,(R Z7757 u98 98),Z972⟩,⟨Z1911,Z5596,Z1911,Z1911⟩,⟨Z2768,Z6523,Z2768,Z2768⟩⟩,⟨⟨Z272,Z3692,(R Z7192 u98 98),Z272⟩,⟨(R u24 Z1092 24),Z4999,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2136,Z5837,Z2136,Z2136⟩,⟨(R u113 Z2956 113),Z6702,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3868,(R Z7361 u98 98),(R u79 Z550 79)⟩,⟨(R u90 Z1335 90),Z5165,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2354,Z6066,Z2354,Z2354⟩,⟨(R u108 Z3117 108),Z6820,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4268 u86 86),(R (R Z7645 u98 98) u104 104),(R Z721 u80 80)⟩,⟨Z1499,(R (R Z5354 u86 86) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2576 113),(R Z6254 u98 98),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3257 127),(R Z6936 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3572,Z7115,(R u1 Z101 1)⟩,⟨(R u24 Z989 24),Z4684,Z7783,(R u24 Z989 24)⟩,⟨Z1935,Z5651,Z1935,Z1935⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6563 u98 98),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3733,Z7239,(R u79 Z343 79)⟩,⟨(R Z1176 u88 88),Z5039,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2168,Z5879,Z2168,Z2168⟩,⟨(R u90 Z3001 90),Z6725,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z599,(R Z4060 u86 86),Z7435,Z599⟩,⟨Z1370,(R Z5200 u86 86),Z1370,Z1370⟩,⟨(R u112 Z2387 112),Z6103,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨(R u127 Z3166 127),(R Z6840 u98 98),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4306 u86 86),Z7674,(R u79 Z752 79)⟩,⟨(R u90 Z1545 90),(R Z5394 u86 86),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2634 113),(R Z6311 u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3317,Z6984,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3616,Z7139,(R u36 Z156 36)⟩,⟨(R Z1022 u88 88),(R Z4921 u86 86),Z7815,(R Z1022 u88 88)⟩,⟨Z2001,(R Z5791 u102 102),Z2001,Z2001⟩,⟨Z2855,(R Z6602 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z441 65),Z3773,Z7262,(R u65 Z441 65)⟩,⟨(R Z1257 u26 26),(R Z5082 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u108 Z2224 108),Z5962,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3045 127),Z6747,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4128 u86 86),(R Z7471 u104 104),(R u79 Z647 79)⟩,⟨(R u32 Z1412 32),(R Z5238 u102 102),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u49 Z2524 49),Z6154,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3209,(R Z6866 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R Z886 u26 26),Z4358,Z7703,(R Z886 u26 26)⟩,⟨(R u36 Z1770 36),(R Z5416 u86 86),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2682,Z6414,Z2682,Z2682⟩,⟨Z3412,Z7007,Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3432,Z7015,(R u1 Z4 1)⟩,⟨(R u90 Z905 90),Z4368,(R Z7715 u104 104),(R u90 Z905 90)⟩,⟨(R Z1812 u100 100),Z5441,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2694 u100 100),Z6434,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u72 Z178 72),Z3632,Z7148,(R u72 Z178 72)⟩,⟨Z1037,(R Z4937 u86 86),(R Z7829 u104 104),Z1037⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5797 u102 102),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u24 Z2872 24),Z6619,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z452 65),Z3797,(R Z7274 u104 104),(R u65 Z452 65)⟩,⟨(R u90 Z1265 90),Z5090,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u108 Z2272 108),Z5982,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3061 127),(R Z6754 u98 98),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4156 u102 102),Z7577,(R u79 Z659 79)⟩,⟨(R u90 Z1423 90),(R Z5283 u102 102),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2529 113),Z6167,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3215,Z6873,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,Z7055,(R u65 Z28 65)⟩,⟨Z951,(R Z4594 u102 102),(R Z7744 u98 98),Z951⟩,⟨(R (R u36 Z1840 36) u44 44),Z5493,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,⟨(R u113 Z2738 113),Z6486,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3668,Z7170,(R u65 Z232 65)⟩,⟨(R u24 Z1080 24),Z4961,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2109,Z5820,Z2109,Z2109⟩,⟨(R u49 Z2921 49),Z6663,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u90 Z505 90),Z3848,Z7342,(R u90 Z505 90)⟩,⟨(R u90 Z1324 90),Z5131,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2329,Z6027,Z2329,Z2329⟩,⟨(R u108 Z3105 108),Z6790,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z704,Z4232,Z7622,Z704⟩,⟨(R Z1471 u31 31),(R Z5325 u86 86),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u49 Z2546 49),Z6211,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3237 63),Z6905,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3525,Z7101,(R u1 Z45 1)⟩,⟨(R u24 Z977 24),Z4652,(R Z7766 u98 98),(R u24 Z977 24)⟩,⟨(R Z1922 u102 102),(R Z5623 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2776,(R Z6538 u98 98),Z2776,Z2776⟩⟩,⟨⟨Z300,Z3701,Z7201,Z300⟩,⟨Z1129,(R Z5024 u102 102),Z1129,Z1129⟩,⟨Z2145,Z5850,Z2145,Z2145⟩,⟨Z2977,Z6711,Z2977,Z2977⟩⟩,⟨⟨Z562,Z3878,(R Z7381 u104 104),Z562⟩,⟨(R u90 Z1340 90),Z5178,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2365,(R Z6075 u104 104),Z2365,Z2365⟩,⟨(R u63 Z3127 63),Z6827,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4284 u86 86),(R Z7651 u98 98),(R u15 Z730 15)⟩,⟨Z1508,(R Z5361 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2598 49),(R Z6267 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 Z3266 63),(R Z6961 u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,Z7125,(R u65 Z116 65)⟩,⟨Z1005,Z4704,Z7793,Z1005⟩,⟨Z1940,Z5684,Z1940,Z1940⟩,⟨(R u63 Z2815 63),(R Z6574 u104 104),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104),Z3742,Z7247,(R (R (R (R u72 Z403 72) u80 80) u88 88) u104 104)⟩,⟨(R u24 Z1186 24),Z5050,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u108 Z2178 108),Z5907,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3008,Z6735,Z3008,Z3008⟩⟩,⟨⟨(R u108 Z607 108),Z4092,(R Z7444 u98 98),(R u108 Z607 108)⟩,⟨Z1388,(R Z5206 u86 86),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6126,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3186,(R Z6846 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4318,Z7685,(R u32 (R u15 Z764 15) 32)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R Z5400 u86 86),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2652,Z6326,Z2652,Z2652⟩,⟨Z3325,Z6990,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3437,(R Z7021 u104 104),(R u1 Z9 1)⟩,⟨Z922,Z4444,Z7730,Z922⟩,⟨Z1817,(R Z5475 u102 102),Z1817,Z1817⟩,⟨(R Z2698 u100 100),Z6446,(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨Z194,Z3639,(R Z7152 u104 104),Z194⟩,⟨Z1048,(R Z4944 u86 86),Z7837,Z1048⟩,⟨(R Z2029 u111 111),(R Z5802 u102 102),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2880,Z6627,Z2880,Z2880⟩⟩,⟨⟨Z472,Z3813,Z7288,Z472⟩,⟨Z1274,Z5097,Z1274,Z1274⟩,⟨(R u112 (R u108 Z2280 108) 112),(R Z5991 u98 98),(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨Z3071,Z6762,Z3071,Z3071⟩⟩,⟨⟨Z676,Z4172,(R Z7588 u98 98),Z676⟩,⟨Z1430,Z5300,Z1430,Z1430⟩,⟨(R u113 Z2533 113),Z6186,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3220,Z6882,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,Z7069,(R u65 Z32 65)⟩,⟨Z964,(R Z4602 u102 102),(R (R Z7748 u98 98) u104 104),Z964⟩,⟨Z1874,Z5498,Z1874,Z1874⟩,⟨(R u113 Z2745 113),(R Z6495 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3682,(R Z7178 u98 98),(R u65 Z239 65)⟩,⟨Z1085,(R Z4982 u102 102),Z1085,Z1085⟩,⟨Z2125,Z5825,Z2125,Z2125⟩,⟨(R u113 Z2940 113),Z6671,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z518 15),Z3859,Z7350,(R u15 Z518 15)⟩,⟨(R u90 Z1328 90),Z5137,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2342 u111 111),Z6038,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u108 Z3109 108),(R Z6808 u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z714,Z4252,(R Z7633 u98 98),Z714⟩,⟨Z1482,(R Z5344 u86 86),Z1482,Z1482⟩,⟨(R u49 Z2550 49),Z6227,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3248 127),(R Z6910 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,Z7106,(R u65 Z66 65)⟩,⟨(R u24 Z981 24),Z4664,Z7770,(R u24 Z981 24)⟩,⟨Z1927,Z5636,Z1927,Z1927⟩,⟨Z2781,(R Z6546 u98 98),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z318 15),Z3708,Z7229,(R u15 Z318 15)⟩,⟨Z1141,Z5029,Z1141,Z1141⟩,⟨Z2155,Z5856,Z2155,Z2155⟩,⟨(R Z2989 u26 26),Z6718,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z579,Z3882,Z7423,Z579⟩,⟨Z1356,Z5190,Z1356,Z1356⟩,⟨(R Z2369 u48 48),Z6090,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u127 Z3152 127),Z6831,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4294 u86 86),Z7658,(R u15 Z735 15)⟩,⟨(R u32 Z1515 32),(R (R Z5384 u86 86) u102 102),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2619,Z6286,Z2619,Z2619⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6973,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,(R (R Z7130 u98 98) u104 104),(R u65 Z127 65)⟩,⟨Z1012,Z4727,(R Z7799 u104 104),Z1012⟩,⟨Z1948,Z5693,Z1948,Z1948⟩,⟨(R u127 Z2840 127),Z6587,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3749,(R Z7251 u98 98),(R u1 Z414 1)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5070,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R Z2211 u44 44),Z5939,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3012,Z6739,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z619 15),Z4100,(R Z7449 u98 98),(R u15 Z619 15)⟩,⟨Z1393,(R Z5213 u102 102),Z1393,Z1393⟩,⟨(R u49 Z2509 49),Z6135,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3196,Z6850,Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4336 u102 102),(R Z7689 u98 98),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5405 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u36 Z2664 36),Z6342,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3340,(R (R Z6994 u98 98) u104 104),Z3340,Z3340⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3454,Z7038,(R u65 Z20 65)⟩,⟨Z937,Z4464,(R (R Z7734 u98 98) u104 104),Z937⟩,⟨(R u36 Z1824 36),Z5481,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u49 Z2705 49),(R Z6455 u98 98),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3654,(R Z7157 u104 104),(R u1 Z206 1)⟩,⟨(R Z1070 u86 86),(R Z4949 u86 86),Z7849,(R Z1070 u86 86)⟩,⟨(R u36 Z2042 36),(R Z5808 u102 102),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R Z2907 u88 88),(R Z6642 u104 104),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u90 Z488 90),Z3823,Z7305,(R u90 Z488 90)⟩,⟨(R u90 Z1316 90),Z5115,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R Z6003 u104 104),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,⟨Z3086,Z6776,Z3086,Z3086⟩⟩,⟨⟨Z689,(R Z4190 u86 86),(R Z7596 u98 98),Z689⟩,⟨(R Z1445 u96 96),(R Z5314 u86 86),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R u113 Z2537 113),(R Z6195 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3224,Z6890,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3503,Z7076,(R u1 Z37 1)⟩,⟨Z969,(R Z4616 u102 102),(R (R Z7753 u98 98) u104 104),Z969⟩,⟨Z1894,Z5508,Z1894,Z1894⟩,⟨Z2761,Z6510,Z2761,Z2761⟩⟩,⟨⟨(R Z268 u8 8),Z3688,Z7187,(R Z268 u8 8)⟩,⟨(R u24 Z1089 24),Z4988,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2133,Z5831,Z2133,Z2133⟩,⟨(R u113 Z2952 113),Z6695,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z543 79),Z3863,(R (R Z7355 u98 98) u104 104),(R u79 Z543 79)⟩,⟨(R u90 Z1332 90),(R Z5162 u102 102),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R Z2347 u111 111),Z6058,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u108 Z3114 108),Z6817,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4262 u86 86),Z7641,(R Z718 u80 80)⟩,⟨Z1495,(R Z5349 u86 86),Z1495,Z1495⟩,⟨(R u113 Z2571 113),Z6242,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3253 127),(R Z6922 u98 98),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3559,(R Z7111 u104 104),(R u1 Z91 1)⟩,⟨Z985,Z4676,(R Z7779 u104 104),Z985⟩,⟨Z1931,Z5642,Z1931,Z1931⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6558 u98 98),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z3721,Z7236,(R u79 (R u72 Z334 72) 79)⟩,⟨Z1168,Z5034,Z1168,Z1168⟩,⟨(R u108 Z2163 108),Z5867,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u90 Z2995 90),Z6722,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R Z590 u44 44),Z4056,Z7431,(R Z590 u44 44)⟩,⟨(R Z1366 u31 31),(R Z5195 u86 86),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u112 Z2378 112),Z6098,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u127 Z3163 127),Z6837,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4303 u86 86),Z7665,(R u79 Z748 79)⟩,⟨(R u90 Z1532 90),(R Z5390 u86 86),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2624 113),Z6302,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R u127 Z3295 127),Z6980,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z139,Z3613,(R Z7135 u98 98),Z139⟩,⟨(R Z1019 u88 88),(R Z4912 u102 102),Z7807,(R Z1019 u88 88)⟩,⟨Z1980,Z5707,Z1980,Z1980⟩,⟨(R u127 Z2849 127),Z6595,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3767,(R Z7256 u98 98),(R u65 Z434 65)⟩,⟨Z1247,(R (R Z5079 u86 86) u102 102),Z1247,Z1247⟩,⟨(R u108 Z2218 108),Z5954,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3025 63),Z6744,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4120,Z7458,(R u15 Z634 15)⟩,⟨(R u32 Z1401 32),Z5219,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u49 Z2514 49),(R Z6143 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3201,Z6860,Z3201,Z3201⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4344,(R Z7696 u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5410 u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2669,Z6406,Z2669,Z2669⟩,⟨Z3375,(R Z6999 u98 98),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3463,Z7047,(R u65 Z24 65)⟩,⟨Z941,Z4496,(R Z7739 u98 98),Z941⟩,⟨(R u36 Z1831 36),Z5487,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u113 Z2727 113),(R Z6467 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3661,Z7162,(R u65 Z221 65)⟩,⟨Z1075,(R Z4957 u102 102),Z1075,Z1075⟩,⟨Z2104,(R Z5815 u102 102),Z2104,Z2104⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6650 u104 104),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z499 90),Z3831,Z7334,(R u90 Z499 90)⟩,⟨(R u90 Z1320 90),Z5124,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2319,Z6018,Z2319,Z2319⟩,⟨(R Z3096 u44 44),(R Z6783 u98 98),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z695,Z4208,Z7611,Z695⟩,⟨Z1464,(R Z5320 u86 86),Z1464,Z1464⟩,⟨(R u49 Z2542 49),Z6203,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3228,Z6895,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,(R Z7097 u98 98),(R u1 Z41 1)⟩,⟨Z973,Z4632,(R Z7758 u98 98),Z973⟩,⟨Z1912,Z5597,Z1912,Z1912⟩,⟨Z2769,Z6526,Z2769,Z2769⟩⟩,⟨⟨(R Z273 u8 8),Z3694,Z7193,(R Z273 u8 8)⟩,⟨Z1093,Z5000,Z1093,Z1093⟩,⟨Z2141,Z5838,Z2141,Z2141⟩,⟨(R u113 Z2958 113),Z6703,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3873,(R Z7370 u104 104),(R u79 Z551 79)⟩,⟨(R u90 Z1336 90),Z5166,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2355,Z6067,Z2355,Z2355⟩,⟨Z3119,Z6821,Z3119,Z3119⟩⟩,⟨⟨(R Z723 u80 80),(R (R Z4278 u86 86) u102 102),(R Z7646 u98 98),(R Z723 u80 80)⟩,⟨Z1500,(R Z5355 u86 86),Z1500,Z1500⟩,⟨(R Z2593 u98 98),(R Z6255 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R u127 Z3259 127),Z6937,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3575,Z7116,(R u1 Z102 1)⟩,⟨Z998,Z4688,Z7784,Z998⟩,⟨Z1936,(R Z5674 u102 102),Z1936,Z1936⟩,⟨Z2806,(R Z6566 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z346 79),Z3735,Z7240,(R u79 Z346 79)⟩,⟨(R Z1177 u88 88),Z5040,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2169,Z5883,Z2169,Z2169⟩,⟨Z3002,Z6727,Z3002,Z3002⟩⟩,⟨⟨(R u108 Z600 108),Z4064,(R Z7437 u104 104),(R u108 Z600 108)⟩,⟨Z1375,(R Z5201 u86 86),Z1375,Z1375⟩,⟨(R u112 Z2390 112),Z6106,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3175,(R (R Z6841 u98 98) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z754 79),(R Z4308 u86 86),Z7676,(R u79 Z754 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5395 u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2635 113),Z6314,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3318,(R Z6985 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3617,Z7141,(R u36 Z161 36)⟩,⟨Z1023,Z4922,Z7817,Z1023⟩,⟨Z2002,(R Z5793 u102 102),Z2002,Z2002⟩,⟨Z2859,(R Z6603 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z446 65),Z3774,Z7263,(R u65 Z446 65)⟩,⟨(R Z1259 u26 26),(R Z5083 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u108 Z2225 108),Z5963,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3049 127),Z6748,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4130,(R Z7472 u104 104),(R u79 Z648 79)⟩,⟨(R u32 Z1413 32),Z5244,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2525 113),Z6158,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3211,(R Z6867 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z887,Z4360,(R Z7705 u104 104),Z887⟩,⟨(R u36 Z1771 36),(R Z5417 u86 86),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2684,Z6418,Z2684,Z2684⟩,⟨Z3415,Z7008,Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,(R Z7016 u104 104),(R u1 Z5 1)⟩,⟨(R u90 Z910 90),(R Z4436 u102 102),(R Z7716 u104 104),(R u90 Z910 90)⟩,⟨(R Z1813 u100 100),Z5447,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2695,Z6438,Z2695,Z2695⟩⟩,⟨⟨(R u72 Z179 72),Z3633,Z7149,(R u72 Z179 72)⟩,⟨Z1044,(R Z4939 u86 86),(R Z7830 u104 104),Z1044⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5799 u102 102),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u24 Z2874 24),Z6622,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z455,Z3799,(R Z7275 u104 104),Z455⟩,⟨(R u90 Z1267 90),(R Z5093 u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z5986,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u127 Z3062 127),Z6755,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4160,(R Z7578 u98 98),(R u79 Z660 79)⟩,⟨(R u90 Z1424 90),(R Z5284 u102 102),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2530 113),Z6170,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3217,Z6879,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,(R Z7058 u98 98),(R u65 Z29 65)⟩,⟨Z952,(R Z4596 u102 102),(R Z7745 u98 98),Z952⟩,⟨(R (R u36 Z1843 36) u44 44),Z5494,(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,⟨(R u113 Z2739 113),Z6490,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3670,Z7171,(R u65 Z233 65)⟩,⟨Z1081,Z4963,Z1081,Z1081⟩,⟨Z2110,Z5821,Z2110,Z2110⟩,⟨(R u49 Z2927 49),Z6666,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z507,Z3849,(R Z7343 u98 98),Z507⟩,⟨(R u90 Z1325 90),Z5132,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2330,Z6030,Z2330,Z2330⟩,⟨Z3106,Z6791,Z3106,Z3106⟩⟩,⟨⟨Z705,Z4236,Z7630,Z705⟩,⟨Z1478,(R Z5326 u86 86),Z1478,Z1478⟩,⟨(R u49 Z2547 49),Z6218,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3239 63),Z6906,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3536,Z7103,(R u65 Z62 65)⟩,⟨Z978,Z4656,(R Z7767 u98 98),Z978⟩,⟨Z1923,(R Z5624 u102 102),Z1923,Z1923⟩,⟨Z2777,(R Z6539 u98 98),Z2777,Z2777⟩⟩,⟨⟨(R u15 Z314 15),Z3703,Z7225,(R u15 Z314 15)⟩,⟨(R u24 Z1130 24),(R Z5026 u102 102),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2146,Z5851,Z2146,Z2146⟩,⟨Z2986,Z6713,Z2986,Z2986⟩⟩,⟨⟨Z565,Z3879,(R Z7382 u104 104),Z565⟩,⟨Z1341,Z5180,Z1341,Z1341⟩,⟨Z2366,Z6078,Z2366,Z2366⟩,⟨(R u63 Z3128 63),Z6828,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4286 u86 86),(R Z7653 u104 104),(R u15 Z731 15)⟩,⟨Z1509,(R Z5362 u86 86),Z1509,Z1509⟩,⟨(R u49 Z2607 49),Z6270,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6970,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,Z7127,(R u65 Z117 65)⟩,⟨Z1006,Z4708,Z7794,Z1006⟩,⟨Z1941,Z5688,Z1941,Z1941⟩,⟨(R u63 Z2826 63),(R Z6575 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104),Z3745,(R Z7248 u98 98),(R (R (R (R u72 Z404 72) u80 80) u88 88) u104 104)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5054,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2181,Z5911,Z2181,Z2181⟩,⟨(R u90 Z3009 90),Z6736,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u108 Z611 108),Z4094,(R Z7445 u98 98),(R u108 Z611 108)⟩,⟨Z1389,(R Z5207 u86 86),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6130 u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3188,(R Z6847 u98 98),Z3188,Z3188⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4320,Z7686,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5401 u86 86),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨Z2654,Z6334,Z2654,Z2654⟩,⟨Z3326,Z6991,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3439,Z7026,(R u1 Z12 1)⟩,⟨Z925,Z4448,Z7731,Z925⟩,⟨(R u36 Z1819 36),(R Z5478 u102 102),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2699 u100 100),Z6447,(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3641,(R Z7154 u104 104),(R u1 Z195 1)⟩,⟨Z1063,(R Z4945 u86 86),Z7838,Z1063⟩,⟨(R u36 Z2031 36),(R Z5804 u102 102),(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨Z2886,(R Z6630 u104 104),Z2886,Z2886⟩⟩,⟨⟨(R Z480 u26 26),Z3814,Z7290,(R Z480 u26 26)⟩,⟨Z1277,Z5099,Z1277,Z1277⟩,⟨(R u112 (R u108 Z2281 108) 112),Z5994,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨Z3073,Z6763,Z3073,Z3073⟩⟩,⟨⟨Z677,Z4180,(R (R Z7590 u98 98) u104 104),Z677⟩,⟨(R u90 Z1434 90),Z5304,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u113 Z2534 113),Z6187,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3221,Z6883,Z3221,Z3221⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R Z7072 u98 98),(R u65 Z34 65)⟩,⟨Z965,(R Z4604 u102 102),(R (R Z7750 u98 98) u104 104),Z965⟩,⟨Z1879,Z5501,Z1879,Z1879⟩,⟨Z2750,Z6498,Z2750,Z2750⟩⟩,⟨⟨Z247,Z3683,(R Z7181 u104 104),Z247⟩,⟨Z1086,Z4983,Z1086,Z1086⟩,⟨Z2128,Z5826,Z2128,Z2128⟩,⟨(R u113 Z2943 113),Z6690,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z519 15),Z3860,Z7351,(R u15 Z519 15)⟩,⟨(R u90 Z1329 90),(R Z5157 u102 102),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R Z2343 u111 111),Z6042,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u108 Z3111 108),(R Z6811 u104 104),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z715,(R Z4254 u86 86),Z7635,Z715⟩,⟨Z1491,(R Z5345 u86 86),Z1491,Z1491⟩,⟨(R u49 Z2551 49),Z6230,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3249 127),Z6914,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3553,Z7107,(R u65 Z67 65)⟩,⟨(R u24 Z982 24),Z4666,Z7773,(R u24 Z982 24)⟩,⟨Z1928,Z5637,Z1928,Z1928⟩,⟨Z2790,(R Z6547 u98 98),Z2790,Z2790⟩⟩,⟨⟨(R u15 Z320 15),Z3716,Z7230,(R u15 Z320 15)⟩,⟨Z1142,Z5030,Z1142,Z1142⟩,⟨Z2156,Z5860,Z2156,Z2156⟩,⟨(R Z2990 u26 26),Z6719,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R Z587 u44 44),Z3883,(R Z7424 u98 98),(R Z587 u44 44)⟩,⟨(R Z1362 u31 31),Z5191,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R Z2370 u48 48),Z6091,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨(R u127 Z3153 127),(R Z6832 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4296 u86 86),Z7659,(R u15 Z737 15)⟩,⟨(R u32 Z1516 32),(R (R Z5387 u86 86) u102 102),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2621 113),Z6290,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3291 127),Z6974,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3598,(R Z7131 u98 98),(R u65 Z128 65)⟩,⟨Z1016,Z4728,(R Z7800 u104 104),Z1016⟩,⟨Z1950,Z5697,Z1950,Z1950⟩,⟨(R u127 Z2841 127),Z6590,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3756,(R Z7253 u98 98),(R u1 Z415 1)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5073 u86 86),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R Z2212 u44 44),Z5943,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3018,Z6740,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z620 15),Z4110,(R Z7450 u98 98),(R u15 Z620 15)⟩,⟨Z1394,Z5214,Z1394,Z1394⟩,⟨(R u49 Z2510 49),Z6138,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3197,Z6853,Z3197,Z3197⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4340,(R (R Z7690 u98 98) u104 104),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5406 u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2665,Z6346,Z2665,Z2665⟩,⟨Z3351,(R Z6995 u98 98),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3456,Z7041,(R u65 Z21 65)⟩,⟨Z938,Z4468,(R Z7735 u98 98),Z938⟩,⟨(R u36 Z1825 36),Z5483,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u49 Z2706 49),Z6458,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3656,Z7159,(R u1 Z207 1)⟩,⟨(R Z1071 u86 86),(R Z4950 u86 86),Z7850,(R Z1071 u86 86)⟩,⟨(R (R Z2054 u8 8) u48 48),(R Z5809 u102 102),(R (R Z2054 u8 8) u48 48),(R (R Z2054 u8 8) u48 48)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6643 u104 104),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z491 90),Z3828,Z7331,(R u90 Z491 90)⟩,⟨(R u90 Z1317 90),(R Z5118 u102 102),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2295,Z6006,Z2295,Z2295⟩,⟨(R Z3092 u44 44),Z6777,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z690,(R Z4192 u86 86),(R Z7598 u104 104),Z690⟩,⟨Z1447,(R Z5315 u86 86),Z1447,Z1447⟩,⟨(R u113 Z2538 113),Z6198,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3225,(R Z6891 u98 98),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3505,Z7078,(R u1 Z38 1)⟩,⟨Z970,(R Z4620 u102 102),(R Z7755 u98 98),Z970⟩,⟨Z1896,(R Z5589 u102 102),Z1896,Z1896⟩,⟨Z2763,Z6518,Z2763,Z2763⟩⟩,⟨⟨(R Z270 u8 8),Z3689,Z7190,(R Z270 u8 8)⟩,⟨(R u24 Z1090 24),Z4989,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2134,Z5835,Z2134,Z2134⟩,⟨(R u113 Z2953 113),Z6698,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z544 79),Z3864,(R Z7356 u98 98),(R u79 Z544 79)⟩,⟨(R u90 Z1333 90),(R Z5163 u102 102),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2348,(R Z6062 u98 98),Z2348,Z2348⟩,⟨Z3115,Z6818,Z3115,Z3115⟩⟩,⟨⟨(R Z719 u80 80),(R Z4264 u86 86),(R Z7643 u98 98),(R Z719 u80 80)⟩,⟨Z1496,(R Z5350 u86 86),Z1496,Z1496⟩,⟨(R u113 Z2572 113),Z6246,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3254 127),Z6930,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3560,Z7112,(R u1 Z92 1)⟩,⟨(R u24 Z987 24),Z4681,(R Z7780 u104 104),(R u24 Z987 24)⟩,⟨Z1932,Z5644,Z1932,Z1932⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6559 u98 98),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z3722,Z7237,(R u79 (R u72 Z335 72) 79)⟩,⟨Z1171,Z5035,Z1171,Z1171⟩,⟨(R u108 Z2165 108),Z5872,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2997,Z6723,Z2997,Z2997⟩⟩,⟨⟨(R Z591 u44 44),(R Z4058 u86 86),Z7432,(R Z591 u44 44)⟩,⟨(R Z1367 u31 31),(R Z5196 u86 86),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2384,Z6099,Z2384,Z2384⟩,⟨(R u127 Z3164 127),Z6838,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4304 u86 86),(R Z7670 u104 104),(R u79 Z749 79)⟩,⟨(R u90 Z1533 90),(R Z5391 u86 86),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2632 113),Z6306,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z6982 u98 98),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩⟩,⟨⟨⟨Z141,Z3614,(R Z7136 u98 98),Z141⟩,⟨Z1020,Z4918,Z7813,Z1020⟩,⟨Z1983,(R Z5789 u102 102),Z1983,Z1983⟩,⟨(R u127 Z2850 127),Z6598,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3769,(R Z7258 u104 104),(R u65 Z437 65)⟩,⟨Z1248,(R Z5080 u86 86),Z1248,Z1248⟩,⟨(R u108 Z2219 108),Z5958,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3036 63),Z6745,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4124,Z7459,(R u79 Z645 79)⟩,⟨Z1404,Z5220,Z1404,Z1404⟩,⟨(R u49 Z2515 49),Z6146,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3203,Z6861,Z3203,Z3203⟩⟩,⟨⟨Z864,Z4348,(R Z7698 u104 104),Z864⟩,⟨(R u36 Z1723 36),(R Z5411 u86 86),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2678,(R Z6410 u98 98),Z2678,Z2678⟩,⟨Z3378,(R Z7000 u98 98),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z7049,(R u65 Z25 65)⟩,⟨Z948,Z4504,(R Z7740 u98 98),Z948⟩,⟨(R u36 Z1834 36),Z5489,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u113 Z2731 113),Z6470,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3663,Z7167,(R u65 Z225 65)⟩,⟨(R u24 Z1077 24),Z4958,(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2105,(R Z5816 u102 102),Z2105,Z2105⟩,⟨Z2912,(R Z6651 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u90 Z501 90),Z3842,(R Z7336 u104 104),(R u90 Z501 90)⟩,⟨(R u90 Z1321 90),Z5125,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2326,Z6019,Z2326,Z2326⟩,⟨(R Z3097 u44 44),Z6784,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z696,(R Z4220 u102 102),(R Z7615 u104 104),Z696⟩,⟨Z1465,(R Z5321 u86 86),Z1465,Z1465⟩,⟨(R u49 Z2543 49),(R Z6206 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3229,Z6899,Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,Z7098,(R u1 Z42 1)⟩,⟨Z974,Z4640,(R Z7763 u98 98),Z974⟩,⟨(R Z1918 u102 102),(R Z5618 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2773,Z6530,Z2773,Z2773⟩⟩,⟨⟨(R u72 Z275 72),Z3696,(R Z7195 u104 104),(R u72 Z275 72)⟩,⟨Z1094,(R Z5021 u102 102),Z1094,Z1094⟩,⟨Z2142,Z5840,Z2142,Z2142⟩,⟨Z2961,Z6706,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z555 79),Z3874,Z7374,(R u79 Z555 79)⟩,⟨(R u90 Z1337 90),Z5167,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2356,Z6070,Z2356,Z2356⟩,⟨Z3124,(R Z6822 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4280 u86 86) u102 102),(R Z7648 u98 98),(R u15 Z726 15)⟩,⟨(R u32 Z1502 32),(R Z5356 u86 86),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2594,Z6258,Z2594,Z2594⟩,⟨(R u127 Z3261 127),(R Z6939 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3578,Z7117,(R u1 Z104 1)⟩,⟨Z999,Z4692,Z7786,Z999⟩,⟨Z1937,(R Z5677 u102 102),Z1937,Z1937⟩,⟨(R u63 Z2808 63),(R Z6567 u98 98),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u72 Z380 72),Z3737,(R Z7241 u104 104),(R u72 Z380 72)⟩,⟨(R Z1179 u88 88),Z5042,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2172,Z5887,Z2172,Z2172⟩,⟨(R u90 Z3004 90),Z6728,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u108 Z601 108),Z4072,Z7441,(R u108 Z601 108)⟩,⟨Z1376,(R Z5202 u86 86),Z1376,Z1376⟩,⟨Z2393,Z6110,Z2393,Z2393⟩,⟨Z3177,(R Z6842 u98 98),Z3177,Z3177⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z4310 u86 86),Z7677,(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5396 u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2636 113),Z6318,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3320,Z6986,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3618,Z7142,(R Z162 u8 8)⟩,⟨Z1025,Z4924,(R Z7821 u104 104),Z1025⟩,⟨Z2015,(R Z5794 u102 102),Z2015,Z2015⟩,⟨(R u24 Z2863 24),Z6606,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z447 65),Z3789,Z7264,(R u65 Z447 65)⟩,⟨(R Z1260 u26 26),(R Z5085 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2241 u111 111),Z5966,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3051 127),Z6749,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4132,(R Z7473 u104 104),(R u79 Z656 79)⟩,⟨Z1414,Z5245,Z1414,Z1414⟩,⟨(R u113 Z2526 113),Z6159,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3212,(R Z6868 u104 104),Z3212,Z3212⟩⟩,⟨⟨(R Z888 u26 26),Z4362,Z7706,(R Z888 u26 26)⟩,⟨(R u36 Z1772 36),(R Z5434 u102 102),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨Z2686,(R Z6422 u104 104),Z2686,Z2686⟩,⟨Z3417,(R Z7009 u104 104),Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3434,(R Z7019 u104 104),(R u1 Z6 1)⟩,⟨(R Z913 u86 86),Z4440,Z7722,(R Z913 u86 86)⟩,⟨(R Z1814 u100 100),Z5452,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2696 u100 100),Z6439,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u72 Z184 72),Z3635,Z7150,(R u72 Z184 72)⟩,⟨Z1045,(R Z4940 u86 86),(R Z7831 u104 104),Z1045⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5800 u102 102),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u24 Z2875 24),Z6623,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨Z459,Z3800,(R Z7276 u104 104),Z459⟩,⟨(R u90 Z1268 90),Z5094,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z5987,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u127 Z3063 127),(R Z6757 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z669,Z4164,Z7585,Z669⟩,⟨Z1428,Z5289,Z1428,Z1428⟩,⟨(R u113 Z2531 113),Z6174,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3218,Z6880,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,Z7062,(R u65 Z30 65)⟩,⟨Z960,(R Z4598 u102 102),(R Z7746 u98 98),Z960⟩,⟨(R (R u36 Z1844 36) u44 44),Z5496,(R (R u36 Z1844 36) u44 44),(R (R u36 Z1844 36) u44 44)⟩,⟨(R u113 Z2743 113),Z6491,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3677,Z7176,(R u65 Z237 65)⟩,⟨Z1082,Z4964,Z1082,Z1082⟩,⟨Z2115,Z5822,Z2115,Z2115⟩,⟨(R u49 Z2930 49),Z6667,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z512,Z3854,Z7344,Z512⟩,⟨(R u90 Z1326 90),Z5135,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2331,Z6034,Z2331,Z2331⟩,⟨(R u108 Z3107 108),Z6792,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z706,Z4244,Z7631,Z706⟩,⟨Z1480,(R Z5340 u86 86),Z1480,Z1480⟩,⟨(R u49 Z2548 49),Z6222,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3242 63),(R Z6907 u98 98),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3545,Z7104,(R u65 Z63 65)⟩,⟨Z979,Z4661,(R Z7768 u98 98),Z979⟩,⟨Z1925,Z5626,Z1925,Z1925⟩,⟨Z2778,(R (R Z6542 u98 98) u104 104),Z2778,Z2778⟩⟩,⟨⟨(R u15 Z315 15),Z3704,Z7227,(R u15 Z315 15)⟩,⟨(R u24 Z1133 24),(R Z5027 u102 102),(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨Z2153,Z5854,Z2153,Z2153⟩,⟨(R Z2987 u26 26),Z6714,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z567,Z3880,Z7387,Z567⟩,⟨Z1343,Z5182,Z1343,Z1343⟩,⟨Z2367,Z6079,Z2367,Z2367⟩,⟨(R u63 Z3140 63),(R Z6829 u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4288 u86 86),Z7654,(R u15 Z732 15)⟩,⟨Z1510,(R (R Z5382 u86 86) u102 102),Z1510,Z1510⟩,⟨(R u49 Z2609 49),Z6278,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 Z3269 63),Z6971,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,(R Z7128 u98 98),(R u65 Z118 65)⟩,⟨Z1010,Z4724,Z7795,Z1010⟩,⟨Z1942,Z5691,Z1942,Z1942⟩,⟨(R u127 Z2834 127),Z6578,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104),Z3746,(R Z7249 u98 98),(R (R (R (R u72 Z405 72) u80 80) u88 88) u104 104)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5055,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨(R Z2187 u98 98),(R Z5915 u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u90 Z3010 90),Z6737,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R Z612 u80 80),Z4096,(R (R Z7446 u98 98) u104 104),(R Z612 u80 80)⟩,⟨Z1390,Z5209,Z1390,Z1390⟩,⟨(R u112 (R u108 Z2492 108) 112),(R Z6131 u98 98),(R u112 (R u108 Z2492 108) 112),(R u112 (R u108 Z2492 108) 112)⟩,⟨Z3194,Z6848,Z3194,Z3194⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4322,Z7687,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5402 u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2655 36),Z6338,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3327,(R Z6992 u98 98),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3451,Z7034,(R u1 Z18 1)⟩,⟨Z926,Z4452,Z7732,Z926⟩,⟨(R u36 Z1821 36),(R Z5479 u102 102),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2700,Z6450,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),Z3642,(R Z7155 u104 104),(R u1 Z200 1)⟩,⟨Z1064,(R Z4946 u86 86),Z7839,Z1064⟩,⟨Z2033,(R Z5805 u102 102),Z2033,Z2033⟩,⟨Z2896,(R Z6631 u104 104),Z2896,Z2896⟩⟩,⟨⟨(R Z483 u26 26),Z3816,Z7291,(R Z483 u26 26)⟩,⟨Z1287,Z5100,Z1287,Z1287⟩,⟨(R u108 Z2284 108),Z5995,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3075,Z6767,Z3075,Z3075⟩⟩,⟨⟨Z683,Z4184,(R Z7594 u98 98),Z683⟩,⟨(R u90 Z1435 90),Z5310,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u113 Z2535 113),Z6190,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3222,Z6886,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z7074,Z35⟩,⟨Z966,(R Z4612 u102 102),(R (R Z7751 u98 98) u104 104),Z966⟩,⟨Z1892,Z5506,Z1892,Z1892⟩,⟨Z2753,(R Z6506 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z256,Z3684,Z7185,Z256⟩,⟨(R u24 Z1087 24),Z4984,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2130,Z5827,Z2130,Z2130⟩,⟨(R u113 Z2946 113),Z6691,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z531 15),Z3861,Z7352,(R u15 Z531 15)⟩,⟨(R u90 Z1330 90),(R Z5158 u102 102),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R Z2344 u111 111),Z6050,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3112,Z6815,Z3112,Z3112⟩⟩,⟨⟨Z716,(R Z4255 u86 86),(R Z7636 u104 104),Z716⟩,⟨Z1492,(R Z5346 u86 86),Z1492,Z1492⟩,⟨(R u113 Z2568 113),Z6231,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3250 127),Z6915,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3555,(R Z7108 u98 98),(R u65 Z69 65)⟩,⟨(R u24 Z983 24),Z4668,Z7775,(R u24 Z983 24)⟩,⟨Z1929,Z5638,Z1929,Z1929⟩,⟨(R Z2800 u102 102),(R Z6554 u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z3718,(R Z7231 u104 104),(R u79 (R u72 Z328 72) 79)⟩,⟨(R Z1155 u31 31),Z5031,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2159 u44 44),Z5861,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z2991 u26 26),Z6720,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R Z588 u44 44),Z3885,Z7425,(R Z588 u44 44)⟩,⟨(R Z1363 u31 31),Z5192,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u112 Z2375 112),Z6094,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u127 Z3154 127),Z6835,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4301 u86 86),(R Z7660 u104 104),(R (R u15 Z741 15) u31 31)⟩,⟨Z1520,(R (R Z5388 u86 86) u102 102),Z1520,Z1520⟩,⟨(R u113 Z2622 113),Z6291,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3292 127),(R Z6975 u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3601,(R Z7133 u98 98),(R u65 Z129 65)⟩,⟨(R Z1017 u88 88),Z4732,(R Z7801 u104 104),(R Z1017 u88 88)⟩,⟨Z1977,Z5699,Z1977,Z1977⟩,⟨(R u127 Z2846 127),Z6591,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z420 1),Z3763,(R Z7254 u98 98),(R u1 Z420 1)⟩,⟨(R u24 (R Z1205 u8 8) 24),(R Z5075 u86 86),(R u24 (R Z1205 u8 8) 24),(R u24 (R Z1205 u8 8) 24)⟩,⟨(R Z2214 u44 44),Z5947,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3023 63),(R Z6741 u104 104),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4112,(R Z7451 u98 98),(R u15 Z621 15)⟩,⟨(R u32 Z1399 32),Z5215,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u49 Z2511 49),Z6139,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3198,Z6854,Z3198,Z3198⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4342,(R Z7694 u98 98),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5407 u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2666 36),Z6347,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3357,(R Z6997 u98 98),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3458,(R Z7043 u98 98),(R u65 Z22 65)⟩,⟨Z939,(R Z4480 u102 102),(R Z7737 u98 98),Z939⟩,⟨(R u36 Z1828 36),Z5485,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u49 Z2707 49),Z6462,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3658,Z7160,(R u1 Z211 1)⟩,⟨(R Z1072 u86 86),(R Z4951 u86 86),Z7851,(R Z1072 u86 86)⟩,⟨Z2083,(R Z5810 u102 102),Z2083,Z2083⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6646 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u90 Z495 90),Z3829,Z7332,(R u90 Z495 90)⟩,⟨(R u90 Z1318 90),Z5120,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2300,Z6007,Z2300,Z2300⟩,⟨(R Z3094 u44 44),Z6781,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z691,Z4196,Z7603,Z691⟩,⟨Z1452,(R (R Z5318 u86 86) u102 102),Z1452,Z1452⟩,⟨(R u113 Z2540 113),Z6199,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3226,Z6893,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,Z7079,(R u1 Z39 1)⟩,⟨(R u24 Z971 24),Z4624,(R Z7756 u98 98),(R u24 Z971 24)⟩,⟨Z1897,Z5591,Z1897,Z1897⟩,⟨Z2767,Z6522,Z2767,Z2767⟩⟩,⟨⟨(R Z271 u8 8),Z3690,Z7191,(R Z271 u8 8)⟩,⟨(R u24 Z1091 24),Z4997,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2135,Z5836,Z2135,Z2135⟩,⟨(R u113 Z2955 113),Z6699,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z545 79),Z3866,(R Z7360 u98 98),(R u79 Z545 79)⟩,⟨(R u90 Z1334 90),(R Z5164 u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2353,(R Z6063 u98 98),Z2353,Z2353⟩,⟨(R u108 Z3116 108),(R Z6819 u98 98),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4266 u86 86),(R Z7644 u98 98),(R Z720 u80 80)⟩,⟨Z1497,(R Z5351 u86 86),Z1497,Z1497⟩,⟨(R u113 Z2574 113),Z6250,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3256 127),Z6935,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3561,Z7114,(R u1 Z100 1)⟩,⟨(R u24 Z988 24),Z4683,(R Z7781 u104 104),(R u24 Z988 24)⟩,⟨Z1934,Z5650,Z1934,Z1934⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6562 u98 98),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z340 79),Z3724,(R Z7238 u98 98),(R u79 Z340 79)⟩,⟨Z1174,Z5037,Z1174,Z1174⟩,⟨(R u108 Z2166 108),Z5875,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u90 Z2998 90),(R Z6724 u104 104),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4059 u86 86),(R Z7434 u98 98),(R u108 Z595 108)⟩,⟨Z1369,(R (R Z5199 u86 86) u102 102),Z1369,Z1369⟩,⟨(R u112 Z2386 112),Z6102,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨(R u127 Z3165 127),(R Z6839 u98 98),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4305 u86 86),(R Z7671 u104 104),(R u79 Z751 79)⟩,⟨Z1536,(R Z5392 u86 86),Z1536,Z1536⟩,⟨(R u113 Z2633 113),(R Z6310 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z6983,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3615,(R Z7138 u104 104),(R u36 Z150 36)⟩,⟨(R Z1021 u88 88),Z4920,Z7814,(R Z1021 u88 88)⟩,⟨Z1998,(R Z5790 u102 102),Z1998,Z1998⟩,⟨(R u127 Z2852 127),Z6599,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3771,Z7259,(R u65 Z440 65)⟩,⟨(R Z1256 u26 26),(R Z5081 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 Z2223 108),Z5959,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3037 63),Z6746,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4126 u86 86),(R Z7470 u104 104),(R u79 Z646 79)⟩,⟨(R u32 Z1411 32),Z5221,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u49 Z2518 49),Z6147,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3208,Z6862,Z3208,Z3208⟩⟩,⟨⟨(R Z885 u26 26),Z4352,Z7702,(R Z885 u26 26)⟩,⟨Z1737,(R Z5415 u86 86),Z1737,Z1737⟩,⟨Z2680,(R Z6411 u98 98),Z2680,Z2680⟩,⟨Z3380,Z7006,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,Z7051,(R u65 Z26 65)⟩,⟨Z949,Z4512,(R (R Z7741 u98 98) u104 104),Z949⟩,⟨(R u36 Z1837 36),Z5491,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u113 Z2732 113),Z6478,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3665,Z7168,(R u65 Z226 65)⟩,⟨(R u24 Z1078 24),Z4959,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2107,Z5817,Z2107,Z2107⟩,⟨(R u49 Z2917 49),Z6658,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u90 Z502 90),Z3845,Z7340,(R u90 Z502 90)⟩,⟨(R u90 Z1322 90),(R Z5129 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2327,Z6023,Z2327,Z2327⟩,⟨Z3099,Z6785,Z3099,Z3099⟩⟩,⟨⟨Z697,Z4224,(R Z7617 u104 104),Z697⟩,⟨(R Z1468 u31 31),(R Z5322 u86 86),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u49 Z2544 49),(R Z6207 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3233 63),Z6900,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,Z7099,(R u1 Z43 1)⟩,⟨(R u24 Z975 24),Z4644,(R Z7764 u98 98),(R u24 Z975 24)⟩,⟨(R Z1919 u102 102),(R Z5619 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2774,(R Z6534 u98 98),Z2774,Z2774⟩⟩,⟨⟨(R u72 Z284 72),Z3697,Z7199,(R u72 Z284 72)⟩,⟨Z1095,(R Z5022 u102 102),Z1095,Z1095⟩,⟨Z2143,Z5844,Z2143,Z2143⟩,⟨Z2965,Z6707,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z556 79),Z3875,Z7375,(R u79 Z556 79)⟩,⟨(R u90 Z1338 90),Z5169,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2357,Z6071,Z2357,Z2357⟩,⟨(R u63 Z3125 63),Z6823,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4282 u86 86),(R Z7649 u98 98),(R u15 Z727 15)⟩,⟨(R u32 Z1503 32),(R Z5358 u86 86),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2596 49),Z6262,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z6943,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩,⟨⟨⟨Z113,Z3579,(R Z7118 u98 98),Z113⟩,⟨Z1000,Z4698,Z7791,Z1000⟩,⟨Z1938,(R Z5678 u102 102),Z1938,Z1938⟩,⟨(R u63 Z2811 63),Z6570,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3739,Z7245,(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R Z1180 u88 88),Z5044,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2174 108),Z5891,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u90 Z3006 90),Z6729,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z605,(R Z4086 u102 102),Z7442,Z605⟩,⟨Z1381,(R Z5203 u86 86),Z1381,Z1381⟩,⟨(R Z2399 u102 102),Z6118,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3182,(R Z6844 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z759 15),(R Z4311 u86 86),Z7683,(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5397 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2645,(R Z6322 u104 104),Z2645,Z2645⟩,⟨Z3323,Z6988,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3619,(R Z7145 u104 104),(R u72 Z172 72)⟩,⟨Z1031,Z4934,(R Z7822 u104 104),Z1031⟩,⟨Z2016,(R Z5795 u102 102),Z2016,Z2016⟩,⟨Z2870,Z6607,Z2870,Z2870⟩⟩,⟨⟨(R u65 Z449 65),Z3793,Z7268,(R u65 Z449 65)⟩,⟨(R u90 Z1262 90),(R Z5086 u86 86),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z5970,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u127 Z3056 127),Z6752,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4140,Z7486,(R u79 Z657 79)⟩,⟨(R Z1418 u26 26),Z5251,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u113 Z2527 113),Z6162,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3213,Z6870,Z3213,Z3213⟩⟩,⟨⟨(R Z889 u26 26),Z4364,Z7709,(R Z889 u26 26)⟩,⟨Z1791,Z5436,Z1791,Z1791⟩,⟨Z2688,(R Z6423 u104 104),Z2688,Z2688⟩,⟨Z3418,Z7010,Z3418,Z3418⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38811 ok38811)
