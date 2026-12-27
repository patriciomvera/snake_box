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
private def s34921 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 1062939679261065252) (lf 57349)) (node (lf 1400995) (lf 7084369458605781860368) (lf 1400995) (lf 1400995)) (node (lf 647185) (lf 9298239993616737894484) (lf 647185) (lf 647185)) (node (lf 16175194343) (lf 891820484734795844) (lf 16175194343) (lf 16175194343))) (node (node (lf 10268778631) (lf 3359103) (lf 990889780730806320) (lf 10268778631)) (node (lf 91277957943850287122137102) (lf 7600842268271616311320) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1761367) (lf 1004384090159480844) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 1099008059235991647) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 123158389325868) (lf 8707854102468317904964) (lf 10403094675)) (node (lf 12953526455) (lf 954876376337989676) (lf 12953526455) (lf 12953526455)) (node (lf 16980386013) (lf 1062972117538930708) (lf 16980386013) (lf 16980386013)) (node (lf 16980599021) (lf 738667307924226060) (lf 16980599021) (lf 16980599021))) (node (node (lf 1269899) (lf 1117005970372755534) (lf 1269899) (lf 1269899)) (node (lf 12027736546106338197510) (lf 9298276001523035996206) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7047274535) (lf 909832139498405930) (lf 7047274535) (lf 7047274535)) (node (lf 3293443) (lf 765693303735009300) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3490133) (lf 9002893903664964468772) (lf 1597579)) (node (lf 12416508069) (lf 7822284257551779889168) (lf 12416508069) (lf 12416508069)) (node (lf 102158438020455122562727954) (lf 9298276029010826690656) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7584161841) (lf 1099000917779185732) (lf 7584161841) (lf 7584161841))) (node (node (lf 11476770955) (lf 878304191582781456) (lf 1098986069003108400) (lf 11476770955)) (node (lf 62125695688721) (lf 8265069170114444247064) (lf 62125695688721) (lf 62125695688721)) (node (lf 2040023) (lf 891789698409218060) (lf 2040023) (lf 2040023)) (node (lf 2039929) (lf 6272631650169745866760) (lf 2039929) (lf 2039929))) (node (node (lf 10268876933) (lf 1008901984982138926) (lf 9003074072938827055186) (lf 10268876933)) (node (lf 12550824091) (lf 1080983764853276716) (lf 12550824091) (lf 12550824091)) (node (lf 843877) (lf 1004410480049553444) (lf 843877) (lf 843877)) (node (lf 1056863) (lf 101164465389580) (lf 1056863) (lf 1056863))) (node (node (lf 1220749) (lf 1135024766928781398) (lf 1220749) (lf 1220749)) (node (lf 15637979273) (lf 9150593969139103825978) (lf 15637979273) (lf 15637979273)) (node (lf 16175145191) (lf 107758515421232) (lf 16175145191) (lf 16175145191)) (node (lf 3522847) (lf 1098959680723877908) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3490145) (lf 882806693175001126) (lf 10000343173)) (node (lf 1400875) (lf 8265096187314162008080) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 738665112055087112) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846332147) (lf 1044946177043005514) (lf 16846332147) (lf 16846332147))) (node (node (lf 1140973579) (lf 1134996725959720976) (lf 9002893911361545863218) (lf 1140973579)) (node (lf 133603213598867) (lf 9298275989428408090648) (lf 133603213598867) (lf 133603213598867)) (node (lf 104576584825608357357961242) (lf 1099000914021089292) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956283577) (lf 1062924286098276360) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429642887) (lf 1080971125167358006) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 9150422825756193669166) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 1062939679261450276) (lf 1990891) (lf 1990891)) (node (lf 2023647) (lf 7453367388276404027404) (lf 2023647) (lf 2023647))) (node (node (lf 1269911) (lf 6715299469142098378768) (lf 1269911) (lf 1269911)) (node (lf 761931) (lf 9298122889031309770816) (lf 761931) (lf 761931)) (node (lf 7315742763) (lf 122607895986226) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 7453367392674450538516) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3178869) (lf 891813892698193962) (lf 10134560903)) (node (lf 26941055131661) (lf 9298275985030361579536) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330785989) (lf 1004411577682149384) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566549) (lf 1098993765584724050) (lf 8389566549) (lf 8389566549))) (node (node (lf 26939175837705) (lf 1135014318682636312) (lf 1062958376059502662) (lf 26939175837705)) (node (lf 11437512784544503578646) (lf 1080963973643681836) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 68725987057755) (lf 1004410478975811604) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980598971) (lf 8707908112678497615880) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416393367) (lf 1008913531800387648) (lf 12416393367) (lf 12416393367)) (node (lf 680003) (lf 8265096203806836424750) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 1004423674323501094) (lf 6778560549) (lf 6778560549)) (node (lf 8657838145) (lf 8707908114877520871436) (lf 8657838145) (lf 8657838145))) (node (node (lf 1319065) (lf 1008885487811002384) (lf 1319065) (lf 1319065)) (node (lf 6241689613) (lf 9298122896727891165262) (lf 6241689613) (lf 6241689613)) (node (lf 7584194605) (lf 1098976173398679602) (lf 7584194605) (lf 7584194605)) (node (lf 3506487) (lf 747687701318516772) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155655) (lf 3211591) (lf 8560090981101837107236) (lf 155655)) (node (lf 15369281669) (lf 8264961079325340647440) (lf 15369281669) (lf 15369281669)) (node (lf 925793) (lf 8855446079352376918102) (lf 925793) (lf 925793)) (node (lf 16040943791) (lf 1004413780731969604) (lf 16040943791) (lf 16040943791))) (node (node (lf 10268778629) (lf 3506559) (lf 107764488110128) (lf 10268778629)) (node (lf 131403384971407) (lf 9150368770466037219352) (lf 131403384971407) (lf 131403384971407)) (node (lf 16577650899) (lf 860278797688422412) (lf 16577650899) (lf 16577650899)) (node (lf 8121147447) (lf 630578717843881992) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 136352529055788) (lf 9003074065242245660740) (lf 14161207443)) (node (lf 16711622839) (lf 1117005965339246636) (lf 16711622839) (lf 16711622839)) (node (lf 794719) (lf 860278799299035172) (lf 794719) (lf 794719)) (node (lf 17249050869) (lf 8560027917512914272268) (lf 17249050869) (lf 17249050869))) (node (node (lf 14698111123) (lf 981901280086278228) (lf 14698111123) (lf 14698111123)) (node (lf 13893165191) (lf 8265096208204882935862) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 1004423674591936554) (lf 15638257831) (lf 15638257831)) (node (lf 3227913) (lf 7453250299084138692628) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1089541) (lf 3490135) (lf 8117513238520078680100) (lf 1089541)) (node (lf 15637880999) (lf 8855301925681393827856) (lf 15637880999) (lf 15637880999)) (node (lf 133605361361107) (lf 122606687084582) (lf 133605361361107) (lf 133605361361107)) (node (lf 1153054011731837160) (lf 1004418178912763974) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11476885643) (lf 954870333050617872) (lf 1062960569982206000) (lf 11476885643)) (node (lf 62126769446929) (lf 9150539907251877609496) (lf 62126769446929) (lf 62126769446929)) (node (lf 2040021) (lf 945832893937762316) (lf 2040021) (lf 2040021)) (node (lf 1693423836756623476) (lf 7231862342004387381256) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1237015) (lf 1116988376039227438) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 1117015860944044076) (lf 138001260109995) (lf 138001260109995)) (node (lf 843843) (lf 909832139095752740) (lf 843843) (lf 843843)) (node (lf 974943) (lf 990868890009862156) (lf 974943) (lf 974943))) (node (node (lf 990879889287708812) (lf 1135026965952036954) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 6107553867) (lf 8265069192104676802624) (lf 6107553867) (lf 6107553867)) (node (lf 136905372803301) (lf 122609103093808) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309861) (lf 7748434233061047418900) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3195235) (lf 8707908129171172032550) (lf 11074117765)) (node (lf 58827026554891) (lf 8265105194513416765456) (lf 58827026554891) (lf 58827026554891)) (node (lf 46734814781461) (lf 860280996443275272) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 1062960569982378058) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 878301993096364056) (lf 8707854092572713254962) (lf 9731956875)) (node (lf 1089973376418857106) (lf 927837185984806956) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003542139083) (lf 860278798225293332) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018089) (lf 990893082218823688) (lf 17249018089) (lf 17249018089))) (node (node (lf 13745439023113) (lf 954870335869190202) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047604256) (lf 8265006131814288850990) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1990819) (lf 1099000915631702052) (lf 1990819) (lf 1990819)) (node (lf 1827007) (lf 8707745985290935238668) (lf 1827007) (lf 1827007))) (node (node (lf 1564823) (lf 8264825971336519286800) (lf 1564823) (lf 1564823)) (node (lf 7315480645) (lf 9150593972437638709312) (lf 7315480645) (lf 7315480645)) (node (lf 15906726091) (lf 891817741525762098) (lf 15906726091) (lf 15906726091)) (node (lf 3244337) (lf 9002893894868871446548) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 1098979475557613610) (lf 13355835527)) (node (lf 59926403964941) (lf 864774695634173976) (lf 59926403964941) (lf 59926403964941)) (node (lf 117112149942421) (lf 1004418174752014344) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905641320661) (lf 1044957723861254236) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 79724190736521) (lf 107214597963820) (lf 1098999267706437724) (lf 79724190736521)) (node (lf 135802102669491) (lf 1008908577555300396) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321749) (lf 909808494965243924) (lf 6510321749) (lf 6510321749)) (node (lf 16846250171) (lf 6272559594774731063308) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268876937) (lf 1116999922857476160) (lf 10268876937) (lf 10268876937)) (node (lf 1728707) (lf 8265105211006091182126) (lf 1728707) (lf 1728707)) (node (lf 15638241445) (lf 1062972118746890278) (lf 15638241445) (lf 15638241445)) (node (lf 17249050817) (lf 738671705970737172) (lf 17249050817) (lf 17249050817))) (node (node (lf 10805780625) (lf 6715398548333900709904) (lf 10805780625) (lf 10805780625)) (node (lf 5302214727) (lf 9298167932724164952142) (lf 5302214727) (lf 5302214727)) (node (lf 139104396091621) (lf 108864470450246) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440955) (lf 7231889378995314442276) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 891813892295540772) (lf 1204357)) (node (lf 10847144907794593103878) (lf 7084387473004291375120) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1513271053890732048) (lf 9298239994716249522262) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 8855513644349823500462) (lf 990899676537126980) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1187977) (lf 734170311808974864) (lf 129754720993328) (lf 1187977)) (node (lf 1071961176664260750) (lf 8855256894083166552088) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577650839) (lf 122604942131212) (lf 16577650839) (lf 16577650839)) (node (lf 16712130775) (lf 7453115184498247565320) (lf 16712130775) (lf 16712130775))) (node (node (lf 7748434236364146507923) (lf 837765199141748782) (lf 9003074066341757288518) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 1008922871206674476) (lf 16711622809) (lf 16711622809)) (node (lf 1843423) (lf 105014366699556) (lf 1843423) (lf 1843423)) (node (lf 139104664527069) (lf 8707610877302113878028) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14832328853) (lf 1117009268907638868) (lf 14832328853) (lf 14832328853)) (node (lf 1630405) (lf 9150666024534118629430) (lf 1630405) (lf 1630405)) (node (lf 16577781927) (lf 1062972119015325738) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 801722100888240148) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630585349) (lf 3440987) (lf 8707908128071660404772) (lf 4630585349)) (node (lf 15637717129) (lf 7896134284241535614992) (lf 15637717129) (lf 15637717129)) (node (lf 120410953375891) (lf 120959097626716) (lf 120410953375891) (lf 120410953375891)) (node (lf 140753663541480) (lf 1062958370959122502) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1155085) (lf 1008895936393117712) (lf 1098993765584617520) (lf 1155085)) (node (lf 11216124835161333678096) (lf 9298122867041077215256) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 2039961) (lf 1044940126306500620) (lf 2039961) (lf 2039961)) (node (lf 136905775554793) (lf 765686706665242632) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 5838921751) (lf 927841589735833654) (lf 5838921751) (lf 5838921751)) (node (lf 2072763) (lf 1135043453861691436) (lf 2072763) (lf 2072763)) (node (lf 1925349) (lf 945846088077295652) (lf 1925349) (lf 1925349)) (node (lf 2105583) (lf 828760197366693900) (lf 2105583) (lf 2105583))) (node (node (lf 516123) (lf 1117015865977405536) (lf 516123) (lf 516123)) (node (lf 129207314800843) (lf 7896161332227578953792) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908965) (lf 122610311200816) (lf 1908965) (lf 1908965)) (node (lf 3227943) (lf 882806691967041556) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3178857) (lf 990885382684278826) (lf 13221798021)) (node (lf 129205167055019) (lf 8265123208911926280208) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045589) (lf 1004400582565707784) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 1099000918181838922) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 981891931351760920) (lf 9003074055346641010738) (lf 11745222795)) (node (lf 7852154901) (lf 1008901980485435436) (lf 7852154901) (lf 7852154901)) (node (lf 9224371956933029675210) (lf 105013292957716) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445854497302812360888) (lf 7748515291257270468616) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1261021641035644936) (lf 1080971125435793466) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 11806492703664705503264) (lf 7822347324439237607470) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7852597349) (lf 860285396503117862) (lf 7852597349) (lf 7852597349)) (node (lf 8658067569) (lf 8117477196528920117260) (lf 8658067569) (lf 8658067569))) (node (node (lf 8191210140627507527822) (lf 783705503087034384) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315480589) (lf 7896161339924160348238) (lf 7315480589) (lf 7315480589)) (node (lf 16846250187) (lf 1004418177570586674) (lf 16846250187) (lf 16846250187)) (node (lf 3277107) (lf 9002920916466635718676) (lf 3277107) (lf 3277107)))) (node (node (node (lf 7305658333200028598407) (lf 3539321) (lf 8707809052178392956970) (lf 7305658333200028598407)) (node (lf 59926403915789) (lf 981868287690637336) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832803989) (lf 1062954524547579912) (lf 14832803989) (lf 14832803989)) (node (lf 136905641205973) (lf 1098999263142862940) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 87970662170764) (lf 113260637044780) (lf 7748542345840383574084) (lf 87970662170764)) (node (lf 100617327796375) (lf 927847081589604396) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839492374438441861204) (lf 1004418175557320724) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329366109) (lf 7231790286609372577804) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12416458905) (lf 954876383787122766) (lf 12416458905) (lf 12416458905)) (node (lf 11953940565910645915652) (lf 8265123225404600696878) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16443547845) (lf 122606955397162) (lf 16443547845) (lf 16443547845)) (node (lf 17248952545) (lf 7748371182666264117268) (lf 17248952545) (lf 17248952545))) (node (node (lf 15101075617) (lf 7822203192758487072784) (lf 15101075617) (lf 15101075617)) (node (lf 131405532684431) (lf 8265105231896812109908) (lf 131405532684431) (lf 131405532684431)) (node (lf 138554573168874) (lf 122609640865874) (lf 138554573168874) (lf 138554573168874)) (node (lf 3408193) (lf 8707628904894762926116) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3162451) (lf 7748515306650433257508) (lf 1204359)) (node (lf 15503581351) (lf 8855274904083629555728) (lf 15503581351) (lf 15503581351)) (node (lf 63228026216531) (lf 9150666044325327929434) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926084186217) (lf 1062957277017636932) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 2885804043) (lf 783715955024183312) (lf 945863679390810160) (lf 2885804043)) (node (lf 26941189365777) (lf 7600923333064909127704) (lf 26941189365777) (lf 26941189365777)) (node (lf 1761493) (lf 122607895674892) (lf 1761493) (lf 1761493)) (node (lf 16577781975) (lf 6567707497755597504520) (lf 16577781975) (lf 16577781975))) (node (node (lf 5704458261) (lf 927837191689322542) (lf 8707854105766852788298) (lf 5704458261)) (node (lf 11585104751532957909034) (lf 1008923970718318636) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843297) (lf 105015709827108) (lf 1843297) (lf 1843297)) (node (lf 9445872513900345131228) (lf 7231889365801174908940) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1319061) (lf 1008923977362178134) (lf 1319061) (lf 1319061)) (node (lf 1630345) (lf 9150512904345811009594) (lf 1630345) (lf 1630345)) (node (lf 1621357445551800420) (lf 122607492284464) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3424537) (lf 945837291111579668) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 101166210220070) (lf 2483200005)) (node (lf 127554490237064) (lf 9150512881256066826256) (lf 127554490237064) (lf 127554490237064)) (node (lf 8929188018558074372242) (lf 860268901815189512) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679251) (lf 1099000917913403462) (lf 7852679251) (lf 7852679251))) (node (node (lf 9731940491) (lf 1080943082922860560) (lf 1099005860212703280) (lf 9731940491)) (node (lf 92487031319406406267060242) (lf 9150593950447406153752) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 51133398278171) (lf 1062926485121916940) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775456441) (lf 801715503818473480) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429659287) (lf 981891933365026870) (lf 14429659287) (lf 14429659287)) (node (lf 516155) (lf 9150404811357684154414) (lf 516155) (lf 516155)) (node (lf 1925351) (lf 1004423674189283364) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 990893082487259148) (lf 2056431) (lf 2056431))) (node (node (lf 1319063) (lf 1135039060579942512) (lf 1319063) (lf 1319063)) (node (lf 1053955576127045770) (lf 9298113881832055013440) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 2040041) (lf 129749620613168) (lf 2040041) (lf 2040041)) (node (lf 3326251) (lf 990893083024130068) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617319431) (lf 3342701) (lf 7748434245155675324458) (lf 2617319431)) (node (lf 1053937981793255562) (lf 9150593946049359642640) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14832804051) (lf 882780300131205128) (lf 14832804051) (lf 14832804051)) (node (lf 8389599349) (lf 1044950569250971730) (lf 8389599349) (lf 8389599349))) (node (node (lf 13892968591) (lf 1080971123154092056) (lf 990899682509815876) (lf 13892968591)) (node (lf 169332575600660) (lf 864791188308672556) (lf 169332575600660) (lf 169332575600660)) (node (lf 9224371956382669815962) (lf 101165002645524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 8707773004689676255240) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094462613) (lf 963875884313002048) (lf 101715094462613) (lf 101715094462613)) (node (lf 1597507) (lf 9150512897748741242926) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 1004410480183771174) (lf 7315693637) (lf 7315693637)) (node (lf 8658034785) (lf 9002956940865608237068) (lf 8658034785) (lf 8658034785))) (node (node (lf 6509830169) (lf 927820693310373904) (lf 6509830169) (lf 6509830169)) (node (lf 893021) (lf 9298113889528636407886) (lf 893021) (lf 893021)) (node (lf 1941613) (lf 1062954527366152242) (lf 1941613) (lf 1941613)) (node (lf 3506485) (lf 9003001981259928535060) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1188963496369373188) (lf 3391869) (lf 8707908131370195288106) (lf 1188963496369373188)) (node (lf 1433647) (lf 1134990677302935576) (lf 1433647) (lf 1433647)) (node (lf 134705007206597) (lf 1098953083654496264) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135043461982863572) (lf 1062977070374420584) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3422724115) (lf 117658683621420) (lf 8117513256112264724548) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 1008911876090232876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853205) (lf 1044940126843371540) (lf 14832853205) (lf 14832853205)) (node (lf 14020102025499227553884) (lf 8559955859918876213260) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3959644171) (lf 1008919579315667022) (lf 3959644171) (lf 3959644171)) (node (lf 1026937276495052932) (lf 9150593962542034059310) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 882810541734133802) (lf 1892455) (lf 1892455)) (node (lf 3162371) (lf 9002749779680795328532) (lf 3162371) (lf 3162371))) (node (node (lf 352291) (lf 8855220860888101011472) (lf 352291) (lf 352291)) (node (lf 1071978770998018190) (lf 8855446078252865290324) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584211023) (lf 129755191378028) (lf 7584211023) (lf 7584211023)) (node (lf 3522881) (lf 882795691481890852) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3293509) (lf 1098968476816900132) (lf 155653)) (node (lf 1466531) (lf 7600878292670588829712) (lf 1466531) (lf 1466531)) (node (lf 7584096335) (lf 8265123247394833252438) (lf 7584096335) (lf 7584096335)) (node (lf 16175194319) (lf 1004411581708681284) (lf 16175194319) (lf 16175194319))) (node (node (lf 1122439) (lf 3383707) (lf 1044932977064558640) (lf 1122439)) (node (lf 91277957943849737030778894) (lf 7822203197156533583896) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12618104422856248672278) (lf 860277698176778252) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147507) (lf 1099008066416705644) (lf 8121147507) (lf 8121147507))) (node (node (lf 12013707411) (lf 131952334995500) (lf 9003002007648207601732) (lf 12013707411)) (node (lf 106115288719513) (lf 963883575726948396) (lf 106115288719513) (lf 106115288719513)) (node (lf 16980353237) (lf 1098983322371915796) (lf 16980353237) (lf 16980353237)) (node (lf 16980599005) (lf 6567779557548658819084) (lf 16980599005) (lf 16980599005))) (node (node (lf 1532059) (lf 1135020368882270286) (lf 1532059) (lf 1532059)) (node (lf 12027736550504384708614) (lf 8265006136212335362102) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6912794663) (lf 1004413778987139114) (lf 6912794663) (lf 6912794663)) (node (lf 3326211) (lf 6567806583544469602324) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3359063) (lf 9002902910864219226148) (lf 1335443)) (node (lf 11208532105) (lf 7896071233846752313360) (lf 11208532105) (lf 11208532105)) (node (lf 102158438020456222074355730) (lf 9298276037806919712880) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 111225898279995991999184944) (lf 909835982755938374) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 13624254603) (lf 864780748316999696) (lf 1062958370958917680) (lf 13624254603)) (node (lf 35737416605713) (lf 8855364980474223640600) (lf 35737416605713) (lf 35737416605713)) (node (lf 1761433) (lf 1004411577950584844) (lf 1761433) (lf 1761433)) (node (lf 70926621122665) (lf 738665108900970504) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14295441557) (lf 1008913530592428078) (lf 9003074078436385194076) (lf 14295441557)) (node (lf 16845856947) (lf 1117012562409111596) (lf 16845856947) (lf 16845856947)) (node (lf 876645) (lf 891817740586237988) (lf 876645) (lf 876645)) (node (lf 1007735) (lf 882782497342357516) (lf 1007735) (lf 1007735))) (node (node (lf 14832279693) (lf 1008926176385433690) (lf 14832279693) (lf 14832279693)) (node (lf 1908873) (lf 9150666026733141884986) (lf 1908873) (lf 1908873)) (node (lf 16175145191) (lf 122608700391472) (lf 16175145191) (lf 16175145191)) (node (lf 3178789) (lf 828760197903564820) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3514795) (lf 8707745999584586399782) (lf 11074084997)) (node (lf 32438747504683) (lf 8855391997673941401616) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672045651) (lf 1004392885984198664) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443662547) (lf 1044946171204460618) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 1135014318145765392) (lf 9002902918560800620594) (lf 3154255887)) (node (lf 837769598262853778) (lf 819750793317302316) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 104576584825608357357895706) (lf 860277698713649172) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712114409) (lf 1098953083654111240) (lf 16712114409) (lf 16712114409))) (node (node (lf 14429905047) (lf 1135014320695902262) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 7600923345159537033262) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 1062972118612672548) (lf 1925315) (lf 1925315)) (node (lf 2023615) (lf 7748515293456293724172) (lf 2023615) (lf 2023615))) (node (node (lf 1269903) (lf 6862873421732043227152) (lf 1269903) (lf 1269903)) (node (lf 893003) (lf 8265123235300205346880) (lf 893003) (lf 893003)) (node (lf 7181262891) (lf 882810542271004722) (lf 7181262891) (lf 7181262891)) (node (lf 3408175) (lf 7748515297854340235284) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 990893084500525098) (lf 11208302727)) (node (lf 59926672416811) (lf 783709901133545496) (lf 59926672416811) (lf 59926672416811)) (node (lf 134705007206611) (lf 909832137216704520) (lf 134705007206611) (lf 134705007206611)) (node (lf 7852564565) (lf 1099000918718709842) (lf 7852564565) (lf 7852564565))) (node (node (lf 1140957193) (lf 95668450738220) (lf 1062960575082758218) (lf 1140957193)) (node (lf 11437512784544503480342) (lf 1116992771199516716) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6241869909) (lf 891794096455729172) (lf 6241869909) (lf 6241869909)) (node (lf 16846315739) (lf 9003056017858387312648) (lf 16846315739) (lf 16846315739))) (node (node (lf 88520954912905) (lf 1080969474624847936) (lf 88520954912905) (lf 88520954912905)) (node (lf 1614019) (lf 8855392014166615818286) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 1044940128051331110) (lf 15906709733) (lf 15906709733)) (node (lf 17249050873) (lf 9003056020057410568204) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319057) (lf 1080943082922672144) (lf 1319057) (lf 1319057)) (node (lf 7315431437) (lf 8265123242996786741326) (lf 7315431437) (lf 7315431437)) (node (lf 8389500973) (lf 1099000916571226162) (lf 8389500973) (lf 8389500973)) (node (lf 3522871) (lf 765702099828031524) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260743) (lf 8707664933691781955620) (lf 77978150488493595035746308)) (node (lf 125355399856260) (lf 8855256889685120040976) (lf 125355399856260) (lf 125355399856260)) (node (lf 794641) (lf 9150593984532266614870) (lf 794641) (lf 794641)) (node (lf 16040911055) (lf 945863686705791044) (lf 16040911055) (lf 16040911055))) (node (node (lf 1122437) (lf 3539327) (lf 111063023042608) (lf 1122437)) (node (lf 131403384938639) (lf 9297942723055982067736) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134423) (lf 1004393985764278284) (lf 14430134423) (lf 14430134423)) (node (lf 7986667575) (lf 6567671468958578475016) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 138549404860460) (lf 8707854103567829532742) (lf 12013756563)) (node (lf 12953526425) (lf 1135020364117164076) (lf 12953526425) (lf 12953526425)) (node (lf 778331) (lf 1004393987374891044) (lf 778331) (lf 778331)) (node (lf 141304224653533) (lf 8707601870102859120652) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698111115) (lf 1008922875703066708) (lf 14698111115) (lf 14698111115)) (node (lf 14430036103) (lf 8855401025763917086774) (lf 14430036103) (lf 14430036103)) (node (lf 16040911047) (lf 1044940128319766570) (lf 16040911047) (lf 16040911047)) (node (lf 3293449) (lf 8117333085738890510356) (lf 3293449) (lf 3293449)))) (node (node (node (lf 872488965) (lf 3539287) (lf 9002956954059747770404) (lf 872488965)) (node (lf 15637733513) (lf 9150449830861283524624) (lf 15637733513) (lf 15637733513)) (node (lf 120410819158163) (lf 12819300447) (lf 120410819158163) (lf 120410819158163)) (node (lf 1153054011731837160) (lf 990900776048754758) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13624369291) (lf 963859940119330832) (lf 1098989367538040880) (lf 13624369291)) (node (lf 11215908654132681342992) (lf 9298113859841822457880) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1745049) (lf 1004418175020449804) (lf 1745049) (lf 1745049)) (node (lf 1693419988264583272) (lf 8707601867903835865096) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1677910035) (lf 1135002774548742190) (lf 1677910035) (lf 1677910035)) (node (lf 9224227823600260169882) (lf 1135030259721961516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843811) (lf 909817291058266148) (lf 843811) (lf 843811)) (node (lf 115457138689183988937637950) (lf 1044912086343614476) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 270359) (lf 1080987066810892384) (lf 270359) (lf 270359)) (node (lf 50033081278475) (lf 8855365002464456196160) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175145189) (lf 115461539381296) (lf 16175145189) (lf 16175145189)) (node (lf 3326245) (lf 8560090972305744085012) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3260771) (lf 9003074048749571244070) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 8855401004873196158992) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327135158293) (lf 105012487651336) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315731) (lf 1062972121162809418) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 864780748853870616) (lf 9003001997752602951730) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 954858784151683116) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733373595) (lf 1004393986301149204) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956185273) (lf 1062950676256882696) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143619751945) (lf 981891933633462330) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441222253865320496) (lf 8855301942174068244526) (lf 1441222253865320496) (lf 1441222253865320496)) (node (lf 8929278100447367282850) (lf 1004396186532397094) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445859000902036996286) (lf 9002893890470824935436) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826967) (lf 8855121781696298680336) (lf 1826967) (lf 1826967)) (node (lf 5033730061) (lf 9298167925027583557696) (lf 5033730061) (lf 5033730061)) (node (lf 15906726059) (lf 1004411580500721714) (lf 15906726059) (lf 15906726059)) (node (lf 3309873) (lf 9002902902068126203924) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 7453367404769078444074) (lf 11208417415)) (node (lf 26941055082509) (lf 927825091356885016) (lf 26941055082509) (lf 26941055082509)) (node (lf 134704470319253) (lf 990896930509520904) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576213) (lf 1062970465587028060) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 720655664502898824) (lf 102265520603180) (lf 1062977067757174888) (lf 720655664502898824)) (node (lf 101717107859607) (lf 1080966172666970156) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057749) (lf 1004413777510744084) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846119099) (lf 666609713886167052) (lf 16846119099) (lf 16846119099))) (node (node (lf 12416393365) (lf 1135014321366990912) (lf 12416393365) (lf 12416393365)) (node (lf 1613893) (lf 8855401021365870575662) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 1098983323579875366) (lf 16443613413) (lf 16443613413)) (node (lf 17249018097) (lf 828752501322055700) (lf 17249018097) (lf 17249018097))) (node (node (lf 12953329817) (lf 6862972500923845558288) (lf 12953329817) (lf 12953329817)) (node (lf 131405532717255) (lf 9150666037728258162766) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135039063399416036) (lf 122608835559494) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3506491) (lf 7453250307880231714852) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 1062950678135930916) (lf 1335429)) (node (lf 10847144912192639614982) (lf 7600896307069098344464) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728595) (lf 9298276023513268551766) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 1004423676336767044) (lf 1974385) (lf 1974385))) (node (node (lf 1253513) (lf 878285499884830736) (lf 134152767569968) (lf 1253513)) (node (lf 1071961176664227982) (lf 7822257240352062128152) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 860285394758287372) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 9002641686692668473352) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 878304193596047406) (lf 8117513259410799607882) (lf 1220629)) (node (lf 1116998273120780440) (lf 1080980466318344236) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1827035) (lf 122606552743972) (lf 1827035) (lf 1827035)) (node (lf 16980549869) (lf 9002758782482003574796) (lf 16980549869) (lf 16980549869))) (node (node (lf 1269901) (lf 1135023667417153620) (lf 1269901) (lf 1269901)) (node (lf 15637995717) (lf 9298239977124063477814) (lf 15637995717) (lf 15637995717)) (node (lf 15503777959) (lf 1098983323848310826) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 101165002260500) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1409392645) (lf 3490139) (lf 9003056033251550101540) (lf 1409392645)) (node (lf 15637880969) (lf 8043708236831480463376) (lf 15637880969) (lf 15637880969)) (node (lf 133605092909203) (lf 129755190755423) (lf 133605092909203) (lf 133605092909203)) (node (lf 140753663525096) (lf 1062972120894373958) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 24740152582155) (lf 1008913528579162128) (lf 1062970465587003440) (lf 24740152582155)) (node (lf 11216124835161333661712) (lf 8265123213309972791320) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1117015867253227672) (lf 1044912086343999500) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712130805) (lf 828755799051681800) (lf 16712130805) (lf 16712130805))) (node (node (lf 10268893331) (lf 927848737836482614) (lf 10268893331) (lf 10268893331)) (node (lf 2072769) (lf 7600878309163263246382) (lf 2072769) (lf 2072769)) (node (lf 1990885) (lf 1004418176631062564) (lf 1990885) (lf 1990885)) (node (lf 2105567) (lf 9002812825677532119052) (lf 2105567) (lf 2105567))) (node (node (lf 778263) (lf 1135030264486920288) (lf 778263) (lf 778263)) (node (lf 120410416439435) (lf 8265096213702441074752) (lf 120410416439435) (lf 120410416439435)) (node (lf 16712081641) (lf 127556167467056) (lf 16712081641) (lf 16712081641)) (node (lf 3309863) (lf 891813891221798932) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7231862348606289805445) (lf 3211625) (lf 1062942977795948586) (lf 7231862348606289805445)) (node (lf 129204361715851) (lf 8855419019271705673744) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327135043605) (lf 105015709597704) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 990907379560972370) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 1008895936929988632) (lf 891820490707484740) (lf 13892706443)) (node (lf 7852040213) (lf 1080959575597105196) (lf 7852040213) (lf 7852040213)) (node (lf 8191345281055680184474) (lf 122605479002132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056315) (lf 8117450172732132589576) (lf 2056315) (lf 2056315))) (node (node (lf 1261025489527685128) (lf 1135014320964337722) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12953526433) (lf 8043708253324154880046) (lf 12953526433) (lf 12953526433)) (node (lf 7047258181) (lf 1004400584578973734) (lf 7047258181) (lf 7047258181)) (node (lf 8658067553) (lf 8707773006888699510796) (lf 8658067553) (lf 8658067553))) (node (node (lf 1318945) (lf 819734300642869264) (lf 1318945) (lf 1318945)) (node (lf 761925) (lf 8043735292514105196622) (lf 761925) (lf 761925)) (node (lf 16846250155) (lf 990896933328093234) (lf 16846250155) (lf 16846250155)) (node (lf 3375413) (lf 8117513229723985657876) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3187075) (lf 9002956957358282653738) (lf 1122313)) (node (lf 11068532859376786292748) (lf 1008889885857513496) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16443416773) (lf 1062924286098661384) (lf 16443416773) (lf 16443416773)) (node (lf 139104664461525) (lf 1099000919389798492) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 87970662170760) (lf 113262784528428) (lf 8117477227315245695044) (lf 87970662170760)) (node (lf 135801968418983) (lf 954868679756480556) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103322218715) (lf 990896931314827284) (lf 139103322218715) (lf 139103322218715)) (node (lf 114852675792889672658419804) (lf 7453151215494289850380) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12416393353) (lf 963883583041880142) (lf 12416393353) (lf 12416393353)) (node (lf 15369674949) (lf 9150566940944269787182) (lf 15369674949) (lf 15369674949)) (node (lf 16443547813) (lf 860285396771553322) (lf 16443547813) (lf 16443547813)) (node (lf 17248952513) (lf 8117306064141126238228) (lf 17248952513) (lf 17248952513))) (node (node (lf 1335331) (lf 7895990169053459496976) (lf 1335331) (lf 1335331)) (node (lf 1071978770998051014) (lf 8855401042256591503444) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138554371817700) (lf 120959098355804) (lf 138554371817700) (lf 138554371817700)) (node (lf 3440961) (lf 9002776810074652622884) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1597575) (lf 3195219) (lf 8117450188125295378468) (lf 1597575)) (node (lf 12282290311) (lf 9150422809263519252496) (lf 12282290311) (lf 12282290311)) (node (lf 102158438020456222141603906) (lf 9298239996915272777818) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7584194665) (lf 1062957271447494724) (lf 7584194665) (lf 7584194665))) (node (node (lf 5033517067) (lf 878297594512916496) (lf 990899676335603760) (lf 5033517067)) (node (lf 62125695688749) (lf 7822284261949826400280) (lf 62125695688749) (lf 62125695688749)) (node (lf 14430150809) (lf 882810539720867852) (lf 14430150809) (lf 14430150809)) (node (lf 16577781943) (lf 828743704423596040) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182981044251920580612) (lf 927848737299611694) (lf 9003002010946742485066) (lf 10182981044251920580612)) (node (lf 11585104751532957909018) (lf 1080981565829988396) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12987084341976450695200) (lf 122607895871524) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056891) (lf 8707628891700623392780) (lf 1056891) (lf 1056891))) (node (node (lf 14832378005) (lf 1080981569252753494) (lf 14832378005) (lf 14832378005)) (node (lf 15637995657) (lf 8043735281518988918842) (lf 15637995657) (lf 15637995657)) (node (lf 1621361843598311524) (lf 12819300400) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3490073) (lf 990873288056373268) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630683653) (lf 3375457) (lf 882796790993518630) (lf 4630683653)) (node (lf 1044936279761125512) (lf 9298086833846011674640) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 8929206032956583854226) (lf 666607518017028104) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7852679219) (lf 1004418179181199434) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731940485) (lf 1080971122617221136) (lf 1099008059235991600) (lf 9731940485)) (node (lf 102816619585683) (lf 9298167903037351002136) (lf 102816619585683) (lf 102816619585683)) (node (lf 67626206978075) (lf 1062972117002059788) (lf 67626206978075) (lf 67626206978075)) (node (lf 16712130745) (lf 101164196954120) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282159251) (lf 1008906383028650038) (lf 12282159251) (lf 12282159251)) (node (lf 516151) (lf 7600896323561772761134) (lf 516151) (lf 516151)) (node (lf 1990887) (lf 1044940127917113380) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 1044936278015803404) (lf 2056415) (lf 2056415))) (node (node (lf 1319055) (lf 1135043458626453624) (lf 1319055) (lf 1319055)) (node (lf 1053962173196812426) (lf 8043744292016778559552) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1925227) (lf 129757338239024) (lf 1925227) (lf 1925227)) (node (lf 3375405) (lf 1044936278552674324) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 8117369126630537445418) (lf 4764803079)) (node (lf 1053944578863022218) (lf 9298167898639304491024) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14295916741) (lf 1004410478170505224) (lf 14295916741) (lf 14295916741)) (node (lf 66528306045013) (lf 1062964968028889170) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 7600842263877932630150) (lf 1116982327987077144) (lf 1044942878038360132) (lf 7600842263877932630150)) (node (lf 1499191) (lf 954863182198259756) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 122607895740436) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 8117513223126915891208) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268893333) (lf 963877535526600768) (lf 10268893333) (lf 10268893333)) (node (lf 565315) (lf 9298086850338686091310) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1004411579695415334) (lf 7315693605) (lf 7315693605)) (node (lf 8658034753) (lf 8560280119092047478796) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346513) (lf 954842291477250064) (lf 4362346513) (lf 4362346513)) (node (lf 761869) (lf 8265105228598277226574) (lf 761869) (lf 761869)) (node (lf 68726792478765) (lf 1062947375842844722) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359031) (lf 8707908119275567382548) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188963496839159814) (lf 3416479) (lf 9003074050948594499626) (lf 1188963496839159814)) (node (lf 26941189349415) (lf 6715398552731947221016) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510330671253) (lf 1099000913752653832) (lf 121510330671253) (lf 121510330671253)) (node (lf 1117027414004498644) (lf 1099005865245966440) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 5570207763) (lf 117660831105068) (lf 8707809066472044118084) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 1080969471201902636) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353243) (lf 1044916484390510612) (lf 16980353243) (lf 16980353243)) (node (lf 14020088513050675347548) (lf 8707529812508821061644) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6107127819) (lf 1080977171206242382) (lf 6107127819) (lf 6107127819)) (node (lf 1630279) (lf 9298167915131978907694) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 882798991828877354) (lf 7449944167) (lf 7449944167)) (node (lf 3187075) (lf 747678905225494548) (lf 3187075) (lf 3187075))) (node (node (lf 417827) (lf 9150368766067990708240) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 9150593983432754987092) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 129757338861676) (lf 7584210991) (lf 7584210991)) (node (lf 3547567) (lf 891802890870849572) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3342661) (lf 7231925407792333471780) (lf 548869)) (node (lf 1351717) (lf 7822239221555506102288) (lf 1351717) (lf 1351717)) (node (lf 6510206993) (lf 9150566962934502342742) (lf 6510206993) (lf 6510206993)) (node (lf 16175194287) (lf 909834889686761540) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731907717) (lf 3408255) (lf 1062947375842476080) (lf 9731907717)) (node (lf 96218744414351) (lf 8264925054926368129048) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248573974) (lf 738667311078342668) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147495) (lf 5460866824533992112136) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 131954482479148) (lf 8707908145663846449220) (lf 14161191059)) (node (lf 136902151184567) (lf 1008919572671741996) (lf 136902151184567) (lf 136902151184567)) (node (lf 1135030266232520916) (lf 1098959680724262932) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 141304224719085) (lf 828752500785184780) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1794203) (lf 963886879429279828) (lf 1794203) (lf 1794203)) (node (lf 14430101703) (lf 8855301946572114755638) (lf 14430101703) (lf 14430101703)) (node (lf 16040927463) (lf 945849386612178986) (lf 16040927463) (lf 16040927463)) (node (lf 3178761) (lf 828755799856988180) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597587) (lf 3408215) (lf 8117477209723059650596) (lf 1597587)) (node (lf 15637733541) (lf 8043645186436697161744) (lf 15637733541) (lf 15637733541)) (node (lf 120410953392339) (lf 105012756471820) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192107241) (lf 1004413780866187334) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476787339) (lf 878307490117713936) (lf 1098987168514752560) (lf 11476787339)) (node (lf 62126769446957) (lf 8265096191712208519192) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843413) (lf 909804096918732812) (lf 1843413) (lf 1843413)) (node (lf 13872528070710259515496) (lf 6567779555349635563528) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14295408773) (lf 1080959579020197934) (lf 9003074085033454960744) (lf 14295408773)) (node (lf 12550758555) (lf 1135026961187029036) (lf 12550758555) (lf 12550758555)) (node (lf 876647) (lf 891802892548751396) (lf 876647) (lf 876647)) (node (lf 1007727) (lf 891789696731316236) (lf 1007727) (lf 1007727))) (node (node (lf 1810581) (lf 1080983770423492698) (lf 1810581) (lf 1810581)) (node (lf 127556637982856) (lf 9298239979323086733370) (lf 127556637982856) (lf 127556637982856)) (node (lf 16712016103) (lf 122608834625584) (lf 16712016103) (lf 16712016103)) (node (lf 3195173) (lf 7231925398996240449556) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 9002893904764476096550) (lf 13221568645)) (node (lf 25841543503883) (lf 9150539902853831098384) (lf 25841543503883) (lf 25841543503883)) (node (lf 51132995624981) (lf 860278797419986952) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443662515) (lf 1044957722653294666) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 89620398571544) (lf 9002920932959310135346) (lf 5301739535)) (node (lf 1089973376620322978) (lf 837765192095219756) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 104576584825607806998102042) (lf 738671709124853780) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 136905641238713) (lf 9002812823478508863496) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7896026202252887867526) (lf 878307492936286266) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564847) (lf 7822284274044454305838) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 1098983323445657636) (lf 1925283) (lf 1925283)) (node (lf 1958111) (lf 8117450174931155845132) (lf 1958111) (lf 1958111))) (node (node (lf 1564827) (lf 7084234350616960499728) (lf 1564827) (lf 1564827)) (node (lf 614413) (lf 8855419045659984740416) (lf 614413) (lf 614413)) (node (lf 16040960235) (lf 882803389875388466) (lf 16040960235) (lf 16040960235)) (node (lf 3178801) (lf 8117450179329202356244) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 1044936280029069354) (lf 13355786375)) (node (lf 24741897609229) (lf 819738698689380376) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510330785941) (lf 1004413776705437704) (lf 121510330785941) (lf 121510330785941)) (node (lf 112434676557187077582389332) (lf 1044956072647655516) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 3288473613) (lf 107214061027372) (lf 1098993770148298834) (lf 3288473613)) (node (lf 101717107957927) (lf 1135007169977434156) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605909) (lf 1004411578487455764) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846315707) (lf 9003074032256896827400) (lf 16846315707) (lf 16846315707))) (node (node (lf 101715631349909) (lf 1080971125838446656) (lf 101715631349909) (lf 101715631349909)) (node (lf 1630403) (lf 9150539919346505515054) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 1044957720237375526) (lf 16443580645) (lf 16443580645)) (node (lf 17249050865) (lf 9003074034455920082956) (lf 17249050865) (lf 17249050865))) (node (node (lf 1581217) (lf 1116971880478507024) (lf 1581217) (lf 1581217)) (node (lf 7315628045) (lf 8855446074954330406990) (lf 7315628045) (lf 7315628045)) (node (lf 110016824881924623630630956) (lf 107764958822468) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359035) (lf 6567806592340562624548) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3293511) (lf 9002812838871671652388) (lf 1106053)) (node (lf 1368103) (lf 9150404794865009737744) (lf 1368103) (lf 1368103)) (node (lf 925713) (lf 9298167937122211463254) (lf 925713) (lf 925713)) (node (lf 16040911023) (lf 945863680263340100) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268844169) (lf 89619861889040) (lf 120958627840048) (lf 10268844169)) (node (lf 855780147877691534) (lf 7822239225953552613400) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16577650887) (lf 860280996711710732) (lf 16577650887) (lf 16577650887)) (node (lf 16712130803) (lf 828739306377019400) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161240211) (lf 138551552344108) (lf 9003002008747719229510) (lf 14161240211)) (node (lf 16711688377) (lf 963886874261880876) (lf 16711688377) (lf 16711688377)) (node (lf 778327) (lf 860280998322323492) (lf 778327) (lf 778327)) (node (lf 17249050861) (lf 9002749775282748817420) (lf 17249050861) (lf 17249050861))) (node (node (lf 14698373275) (lf 1008922877850550356) (lf 14698373275) (lf 14698373275)) (node (lf 127008023109831) (lf 8855446061760190873654) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 1062954526829281322) (lf 16040911015) (lf 16040911015)) (node (lf 3326217) (lf 8707628896098669903892) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409359877) (lf 3359067) (lf 8707854084876131860516) (lf 1409359877)) (node (lf 12416491657) (lf 9298023783451228373008) (lf 12416491657) (lf 12416491657)) (node (lf 133604958691475) (lf 107764958093380) (lf 133604958691475) (lf 133604958691475)) (node (lf 132507124990184) (lf 1004423676470984774) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13624500363) (lf 981874338628845584) (lf 990907372917112880) (lf 13624500363)) (node (lf 11216124835161333678124) (lf 8265105198911463276568) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 2040033) (lf 990868890211549196) (lf 2040033) (lf 2040033)) (node (lf 1693423836756623464) (lf 9002749773083725561864) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 3691192343) (lf 1135014320159031342) (lf 3691192343) (lf 3691192343)) (node (lf 1581243) (lf 1117024657037197356) (lf 1581243) (lf 1581243)) (node (lf 106994141370981130044981282) (lf 1004413778584485924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105595) (lf 1062926485121531916) (lf 2105595) (lf 2105595))) (node (node (lf 778273) (lf 1080987068958376032) (lf 778273) (lf 778273)) (node (lf 58829174300683) (lf 9150512907644345892928) (lf 58829174300683) (lf 58829174300683)) (node (lf 16175145189) (lf 120959097602096) (lf 16175145189) (lf 16175145189)) (node (lf 3162407) (lf 8707664924895688933396) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 101166478655530) (lf 11074183301)) (node (lf 90068884532266470469812234) (lf 9150548910053085855760) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327672045637) (lf 74773166424072) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 1098989372571549770) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745239183) (lf 963859940656201752) (lf 8707908135768241799218) (lf 11745239183)) (node (lf 3422855189) (lf 963865983540641836) (lf 3422855189) (lf 3422855189)) (node (lf 138003407855819) (lf 860280997248581652) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249018041) (lf 1098979473275912200) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330320810210796666888) (lf 1008908582051905594) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1441222253865320480) (lf 9150449847353957941294) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1876069) (lf 105014500917286) (lf 1876069) (lf 1876069)) (node (lf 2105473) (lf 8707754992490189996044) (lf 2105473) (lf 2105473))) (node (node (lf 1564815) (lf 9150269686876188377104) (lf 1564815) (lf 1564815)) (node (lf 7315628107) (lf 9150666030031676768320) (lf 7315628107) (lf 7315628107)) (node (lf 16040943819) (lf 909832140035276850) (lf 16040943819) (lf 16040943819)) (node (lf 3326257) (lf 7748542319452104507412) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 9002893906963499352106) (lf 13355901063)) (node (lf 59926672416805) (lf 954846689523761176) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832804037) (lf 1004423672310235144) (lf 14832804037) (lf 14832804037)) (node (lf 139104933028069) (lf 1062972122370768988) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 720655664502898824) (lf 107214866432044) (lf 1099008063799459948) (lf 720655664502898824)) (node (lf 135802102669479) (lf 1116994970222805036) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389402717) (lf 945860935041040404) (lf 8389402717) (lf 8389402717)) (node (lf 9298289549712696230074) (lf 6567707499954620760076) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 101715631349897) (lf 954876376337989667) (lf 101715631349897) (lf 101715631349897)) (node (lf 6778691653) (lf 9150548926545760272430) (lf 6778691653) (lf 6778691653)) (node (lf 15906676933) (lf 1099000915765919782) (lf 15906676933) (lf 15906676933)) (node (lf 17249018081) (lf 7231862348601457147924) (lf 17249018081) (lf 17249018081))) (node (node (lf 12953329809) (lf 7084333429808762830864) (lf 12953329809) (lf 12953329809)) (node (lf 113813078204559) (lf 9298239990318203011150) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135039063399416036) (lf 111063493705802) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3350935) (lf 7748398213060121411620) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3260753) (lf 1098979475154960420) (lf 1597573)) (node (lf 12282355879) (lf 7822257235954015617040) (lf 12282355879) (lf 12282355879)) (node (lf 50033618231379) (lf 8855446081551400173658) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946281) (lf 1044942878508122180) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1138699) (lf 89619861700624) (lf 891820483057057840) (lf 1138699)) (node (lf 8781505959233624260750) (lf 8264979098121896673304) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 1004400582834143244) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880279) (lf 6051198663690790535176) (lf 16577880279) (lf 16577880279))) (node (node (lf 1677893651) (lf 864786796906020910) (lf 8707809069770579001418) (lf 1677893651)) (node (lf 1531963) (lf 1117009263874179116) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 860285396368900132) (lf 1827031) (lf 1827031)) (node (lf 16980549853) (lf 765688905688498188) (lf 16980549853) (lf 16980549853))) (node (node (lf 1810587) (lf 981902379597906006) (lf 1810587) (lf 1810587)) (node (lf 13356277897) (lf 8265006138411358617658) (lf 13356277897) (lf 13356277897)) (node (lf 9076870068535266164902) (lf 1099000916034355242) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375385) (lf 882786895388868628) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483134469) (lf 3539291) (lf 9003074047650059616292) (lf 2483134469)) (node (lf 101166211170440) (lf 8265069165716397735952) (lf 101166211170440) (lf 101166211170440)) (node (lf 8929206034056162730178) (lf 860264503768612872) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1990771) (lf 1098987173548294214) (lf 1990771) (lf 1990771))) (node (node (lf 3020038157) (lf 1080943082922598416) (lf 1098999263142838320) (lf 3020038157)) (node (lf 1466419) (lf 8855419023669752184856) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1044957718492545036) (lf 1794139) (lf 1794139)) (node (lf 136905775554745) (lf 7453250292487068925960) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10268893319) (lf 954870335600754742) (lf 10268893319) (lf 10268893319)) (node (lf 16913006778) (lf 8264961095818015064110) (lf 16913006778) (lf 16913006778)) (node (lf 1876163) (lf 990896932388569124) (lf 1876163) (lf 1876163)) (node (lf 2105535) (lf 882806691430170636) (lf 2105535) (lf 2105535))) (node (node (lf 86441664369572614215221262) (lf 1117024659922944112) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1053962173398212802) (lf 8855392024062220468288) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712081641) (lf 127550328922160) (lf 16712081641) (lf 16712081641)) (node (lf 3162411) (lf 909828289731313684) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3309929) (lf 1098971775351783466) (lf 1105927)) (node (lf 837765199679471754) (lf 9298140877041540218896) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12544308438262509879364) (lf 122607895642120) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 66528306159701) (lf 990907373118521426) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11745222791) (lf 1008913529116033048) (lf 909834889216999492) (lf 11745222791)) (node (lf 169332575715364) (lf 1116988373152940076) (lf 169332575715364) (lf 169332575715364)) (node (lf 9224371956933029675162) (lf 860285395295158292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 8707745983091911983112) (lf 8389615707) (lf 8389615707))) (node (node (lf 1261025489527668744) (lf 927848738507571264) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 17248559289) (lf 8265069182209072152622) (lf 17248559289) (lf 17248559289)) (node (lf 7047258149) (lf 105015709843494) (lf 7047258149) (lf 7047258149)) (node (lf 8658067521) (lf 9002920912068589207564) (lf 8658067521) (lf 8658067521))) (node (node (lf 2214797329) (lf 837748699420786704) (lf 2214797329) (lf 2214797329)) (node (lf 892997) (lf 8265096221399022469198) (lf 892997) (lf 892997)) (node (lf 15772246187) (lf 1004423675128807474) (lf 15772246187) (lf 15772246187)) (node (lf 3391797) (lf 9002956945263654748180) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9739988966106397196292) (lf 3219847) (lf 8707854088174666743850) (lf 9739988966106397196292)) (node (lf 11068532857727317475340) (lf 1080947480969183256) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295802005) (lf 1062972116733624328) (lf 14295802005) (lf 14295802005)) (node (lf 9298276040563618513108) (lf 1062977068226936936) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 87970662154376) (lf 116559171977260) (lf 8707773037675025088580) (lf 87970662154376)) (node (lf 135801968320663) (lf 963875879145439276) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305051) (lf 990873288258060308) (lf 15101305051) (lf 15101305051)) (node (lf 14020102025499227619436) (lf 7748299120674179547148) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 6789122479188201341064) (lf 981897981551394894) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14295801989) (lf 9298140893534214635566) (lf 14295801989) (lf 14295801989)) (node (lf 15369543845) (lf 105015709876266) (lf 15369543845) (lf 15369543845)) (node (lf 17248821441) (lf 8560027921910960783380) (lf 17248821441) (lf 17248821441))) (node (node (lf 303139) (lf 8043564121643404345360) (lf 303139) (lf 303139)) (node (lf 999912930287337614) (lf 9150548947436481200212) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 138554573168868) (lf 122610311954524) (lf 138554573168868) (lf 138554573168868)) (node (lf 3473729) (lf 801730896981262372) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204363) (lf 3277139) (lf 8560172045895129923620) (lf 1204363)) (node (lf 15503646887) (lf 9297996761853464100880) (lf 15503646887) (lf 15503646887)) (node (lf 102157552558725185994768402) (lf 9150666047623862812768) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 62129722695729) (lf 1098986074036666436) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9597722763) (lf 819744752043212816) (lf 1044942872669356080) (lf 9597722763)) (node (lf 35737416622097) (lf 8265006119719660945432) (lf 35737416622097) (lf 35737416622097)) (node (lf 1843415) (lf 882782499154460684) (lf 1843415) (lf 1843415)) (node (lf 16577650871) (lf 7231790284410349322248) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876947) (lf 954870335063883822) (lf 9003074068540780544074) (lf 10268876947)) (node (lf 11585104751532957843482) (lf 1117010363385823276) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17248821469) (lf 882810541331480612) (lf 17248821469) (lf 17248821469)) (node (lf 1056887) (lf 9002776796880513089548) (lf 1056887) (lf 1056887))) (node (node (lf 1319053) (lf 1080981571400237142) (lf 1319053) (lf 1319053)) (node (lf 1908933) (lf 8265105217603160948794) (lf 1908933) (lf 1908933)) (node (lf 1621361844068098148) (lf 14966784048) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3359007) (lf 1044916484390125588) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3408225) (lf 1062940778772693030) (lf 4630814725)) (node (lf 127555698213000) (lf 7896161305839299887120) (lf 127555698213000) (lf 127555698213000)) (node (lf 8929206034056095482002) (lf 1004384089891045384) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 990902975072010314) (lf 7718199347) (lf 7718199347))) (node (node (lf 79174300680324) (lf 1116982327450206224) (lf 990893085037396018) (lf 79174300680324)) (node (lf 133603213631667) (lf 9150666008041444212760) (lf 133603213631667) (lf 133603213631667)) (node (lf 50033349713947) (lf 1098983321835044876) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956283625) (lf 882780298319101960) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642899) (lf 1008913531129298998) (lf 14429642899) (lf 14429642899)) (node (lf 516143) (lf 8264979110216524578862) (lf 516143) (lf 516143)) (node (lf 1892547) (lf 1044925280483532836) (lf 1892547) (lf 1892547)) (node (lf 2056383) (lf 1062950676525318156) (lf 2056383) (lf 2056383))) (node (node (lf 1564833) (lf 684626311150501904) (lf 1564833) (lf 1564833)) (node (lf 8634058124478159274122) (lf 8265105220901695832128) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255283307) (lf 134153237332016) (lf 8255283307) (lf 8255283307)) (node (lf 3391789) (lf 1062950677062189076) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4765048839) (lf 3482023) (lf 8707664936990316838954) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 9150666003643397701648) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16443416787) (lf 891817738707189768) (lf 16443416787) (lf 16443416787)) (node (lf 8121131109) (lf 1062972121699680338) (lf 8121131109) (lf 8121131109))) (node (node (lf 1187857) (lf 1116999920173121560) (lf 1062957276547874884) (lf 1187857)) (node (lf 11437260579116744491030) (lf 963870381587218476) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332555817045) (lf 882810540257738772) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980599019) (lf 9002956938666584981512) (lf 16980599019) (lf 16980599019))) (node (node (lf 101715094462601) (lf 981891934036115520) (lf 101715094462601) (lf 101715094462601)) (node (lf 581699) (lf 7896161322331974303790) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1004413778718703654) (lf 7852564549) (lf 7852564549)) (node (lf 8657969249) (lf 8707854071681992327180) (lf 8657969249) (lf 8657969249))) (node (node (lf 6509830161) (lf 963849490866208784) (lf 6509830161) (lf 6509830161)) (node (lf 892941) (lf 8855401038958056620110) (lf 892941) (lf 892941)) (node (lf 8389533805) (lf 1062972119552196658) (lf 8389533805) (lf 8389533805)) (node (lf 3408183) (lf 9003056024455457079316) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1188963496839159812) (lf 3441021) (lf 101167015542832) (lf 1188963496839159812)) (node (lf 26941189316623) (lf 6862972505321892069400) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704470204565) (lf 860268902083624972) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513980628) (lf 1099005860212703327) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 5570453523) (lf 119859854393388) (lf 9002956971651933814852) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 1116998268757737516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103322218709) (lf 1062954525352886292) (lf 139103322218709) (lf 139103322218709)) (node (lf 14020102025498824900700) (lf 9002677717688710758412) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 6107389979) (lf 1080977173353726030) (lf 6107389979) (lf 6107389979)) (node (lf 12027736550504854511682) (lf 9150666020136072118318) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7986815079) (lf 1004410480452206634) (lf 7986815079) (lf 7986815079)) (node (lf 3219847) (lf 7231871355800711905300) (lf 3219847) (lf 3219847))) (node (node (lf 1351843) (lf 9297942718657935556624) (lf 1351843) (lf 1351843)) (node (lf 794703) (lf 9298167936022699835476) (lf 794703) (lf 794703)) (node (lf 7449731119) (lf 134153237889140) (lf 7449731119) (lf 7449731119)) (node (lf 3178821) (lf 990882084149395492) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90119) (lf 3162439) (lf 7305712384087305895972) (lf 90119)) (node (lf 10773348923200854310916) (lf 7896026197850478526480) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7583948817) (lf 9298140915524447191126) (lf 7583948817) (lf 7583948817)) (node (lf 16040943823) (lf 909834883244310596) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731907717) (lf 3441023) (lf 1098976173398310960) (lf 9731907717)) (node (lf 131403384971431) (lf 8855220865286147522584) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134471) (lf 1004392886252634124) (lf 14430134471) (lf 14430134471)) (node (lf 8121147479) (lf 6051162634893771505672) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 136350381572140) (lf 9003056050843736145988) (lf 12013723795)) (node (lf 12416639129) (lf 1080977167783411756) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 1099000914557960212) (lf 1826911) (lf 1826911)) (node (lf 141304224719069) (lf 7231862344203410636812) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550627475) (lf 963886881576763476) (lf 12550627475) (lf 12550627475)) (node (lf 15503843527) (lf 8855364996966898057270) (lf 15503843527) (lf 15503843527)) (node (lf 16577798375) (lf 990885382885965866) (lf 16577798375) (lf 16577798375)) (node (lf 3211529) (lf 7231889370199221420052) (lf 3211529) (lf 3211529)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 9002920925262728740900) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 8265006115321614434320) (lf 12416508041) (lf 12416508041)) (node (lf 118211795902611) (lf 105013293342740) (lf 118211795902611) (lf 118211795902611)) (node (lf 141303419347177) (lf 945864779774967878) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13624270987) (lf 927831143100301328) (lf 990902974870536240) (lf 13624270987)) (node (lf 62125695672337) (lf 8855392002071987912728) (lf 62125695672337) (lf 62125695672337)) (node (lf 16711950549) (lf 1004413776973873164) (lf 16711950549) (lf 16711950549)) (node (lf 13872528070710259515496) (lf 828752500516749320) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 954846693886673028) (lf 1080971124630487086) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16845856939) (lf 1080987063388209196) (lf 16845856939) (lf 16845856939)) (node (lf 942183) (lf 1004411579561197604) (lf 942183) (lf 942183)) (node (lf 1007711) (lf 909804095509233676) (lf 1007711) (lf 1007711))) (node (node (lf 1810573) (lf 1117012567442522202) (lf 1810573) (lf 1810573)) (node (lf 1663051) (lf 7896134310629814681664) (lf 1663051) (lf 1663051)) (node (lf 1908967) (lf 111063492804656) (lf 1908967) (lf 1908967)) (node (lf 3227941) (lf 7305712375291212873748) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000375941) (lf 3162467) (lf 9003001991155533185062) (lf 10000375941)) (node (lf 58827831894059) (lf 9298113855443775946768) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327135158341) (lf 1004393985495842824) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880275) (lf 1062960575552520266) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 107212584615960) (lf 9002956961756329164850) (lf 5301985295)) (node (lf 1089971177395601554) (lf 864786790262095916) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 121510733439179) (lf 1004392886789505044) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712114361) (lf 882806691161735176) (lf 16712114361) (lf 16712114361))) (node (node (lf 1253401) (lf 927848738104918074) (lf 1253401) (lf 1253401)) (node (lf 1581121) (lf 7896071250339426730030) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1098968476817285156) (lf 1990851) (lf 1990851)) (node (lf 1958079) (lf 8560172032700990390284) (lf 1958079) (lf 1958079))) (node (node (lf 1237135) (lf 7600743184681767469072) (lf 1237135) (lf 1237135)) (node (lf 6241738821) (lf 8855446067257749012544) (lf 6241738821) (lf 6241738821)) (node (lf 16846266603) (lf 1004410480989077554) (lf 16846266603) (lf 16846266603)) (node (lf 3211569) (lf 8707745989688981749780) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 1062950678538584106) (lf 11208351879)) (node (lf 59926403964965) (lf 837753097467297816) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704470319301) (lf 945860934235734024) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104933028083) (lf 1044956066809110620) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 3288473609) (lf 100066497314860) (lf 1062970470687408220) (lf 3288473609)) (node (lf 101717107957911) (lf 954865381221548076) (lf 101717107957911) (lf 101717107957911)) (node (lf 8389369947) (lf 909832138022010900) (lf 8389369947) (lf 8389369947)) (node (lf 16846250203) (lf 6051198665889813790732) (lf 16846250203) (lf 16846250203))) (node (node (lf 10805780629) (lf 1116998271643877440) (lf 10805780629) (lf 10805780629)) (node (lf 1663171) (lf 9298113871936450363438) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 1062954526560845862) (lf 15638241477) (lf 15638241477)) (node (lf 17249050849) (lf 6272631656766815633428) (lf 17249050849) (lf 17249050849))) (node (node (lf 1843361) (lf 1134986279256424464) (lf 1843361) (lf 1843361)) (node (lf 1695823) (lf 9150593980134220103758) (lf 1695823) (lf 1695823)) (node (lf 139104396091627) (lf 122608701341764) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391803) (lf 828755800930730020) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138821) (lf 3342663) (lf 882806693040783396) (lf 1138821)) (node (lf 56628540203047) (lf 9297978747454954586128) (lf 56628540203047) (lf 56628540203047)) (node (lf 7584096273) (lf 9150666042126304673878) (lf 7584096273) (lf 7584096273)) (node (lf 16040714415) (lf 1004418178778546244) (lf 16040714415) (lf 16040714415))) (node (node (lf 10268844169) (lf 123156241842243) (lf 127555697705008) (lf 10268844169)) (node (lf 1071961176664260774) (lf 8264961083723387158552) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430036119) (lf 105012756086796) (lf 14430036119) (lf 14430036119)) (node (lf 16712130791) (lf 7231754255613330292744) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161436819) (lf 819750800632234030) (lf 8707908146763358076998) (lf 14161436819)) (node (lf 136902151184537) (lf 981901273039798316) (lf 136902151184537) (lf 136902151184537)) (node (lf 778319) (lf 1004396186398179364) (lf 778319) (lf 778319)) (node (lf 17249050845) (lf 7231871351402665394188) (lf 17249050845) (lf 17249050845))) (node (node (lf 1269909) (lf 1080980471888609364) (lf 1269909) (lf 1269909)) (node (lf 8486466157489704943750) (lf 9150593966940080570422) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781959) (lf 1062942977796333610) (lf 16577781959) (lf 16577781959)) (node (lf 3293453) (lf 9002776801278559600660) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 9003001990056021557284) (lf 2483101701)) (node (lf 15637880997) (lf 7822347307946563190800) (lf 15637880997) (lf 15637880997)) (node (lf 133605361377491) (lf 122608834625599) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663541484) (lf 1044943972181205062) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 7453250302387237781643) (lf 981891930814890000) (lf 1062964968028782640) (lf 7453250302387237781643)) (node (lf 11216124826914795126800) (lf 8855401009271242670104) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1843353) (lf 1004423672578670604) (lf 1843353) (lf 1843353)) (node (lf 1693423836756607080) (lf 9002758780282980319240) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 5838675991) (lf 878307492667850806) (lf 5838675991) (lf 5838675991)) (node (lf 16980123835) (lf 1135039055815114796) (lf 16980123835) (lf 16980123835)) (node (lf 1892581) (lf 945860936114782244) (lf 1892581) (lf 1892581)) (node (lf 2105591) (lf 1098955282677366796) (lf 2105591) (lf 2105591))) (node (node (lf 221207) (lf 1117015863829921888) (lf 221207) (lf 221207)) (node (lf 58829979607051) (lf 9298086860234290741312) (lf 58829979607051) (lf 58829979607051)) (node (lf 16712016101) (lf 120952655151152) (lf 16712016101) (lf 16712016101)) (node (lf 3211559) (lf 9002812830075578630164) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 882798990016774186) (lf 13221666949)) (node (lf 102816082649227) (lf 9298122862643030704144) (lf 102816082649227) (lf 102816082649227)) (node (lf 51132995510293) (lf 860285394489851912) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 1098989367538212938) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892722831) (lf 963877532842246168) (lf 9003056040948131495986) (lf 13892722831)) (node (lf 7852154917) (lf 981880382318559276) (lf 7852154917) (lf 7852154917)) (node (lf 120410684874907) (lf 1004396185324437524) (lf 120410684874907) (lf 120410684874907)) (node (lf 16712016057) (lf 7453367386077380771848) (lf 16712016057) (lf 16712016057))) (node (node (lf 1261025489527685140) (lf 1008913531397734458) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11806492703664705503264) (lf 9298023799943902789678) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7315726437) (lf 122606686961702) (lf 7315726437) (lf 7315726437)) (node (lf 8658067577) (lf 7748542315054057996300) (lf 8658067577) (lf 8658067577))) (node (node (lf 1826959) (lf 9297843639466133225488) (lf 1826959) (lf 1826959)) (node (lf 6241738765) (lf 9298239982621621616704) (lf 6241738765) (lf 6241738765)) (node (lf 16040943787) (lf 945860937054306354) (lf 16040943787) (lf 16040943787)) (node (lf 3162419) (lf 8707773011286746021908) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 9002920928561263624234) (lf 13356032135)) (node (lf 59926672416781) (lf 963853888912719896) (lf 59926672416781) (lf 59926672416781)) (node (lf 16443482325) (lf 1044909887320743944) (lf 16443482325) (lf 16443482325)) (node (lf 139104933028053) (lf 1098999268176199772) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 79724123619464) (lf 107215269134380) (lf 9002902928456405270596) (lf 79724123619464)) (node (lf 135802102669463) (lf 1135009369000722476) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369941) (lf 945837291984273428) (lf 8389369941) (lf 8389369941)) (node (lf 2072701) (lf 828743704692031500) (lf 2072701) (lf 2072701))) (node (node (lf 10805780617) (lf 954876381639639118) (lf 10805780617) (lf 10805780617)) (node (lf 5704818693) (lf 9298122879135705120814) (lf 5704818693) (lf 5704818693)) (node (lf 15906676901) (lf 105014769352746) (lf 15906676901) (lf 15906676901)) (node (lf 17249018049) (lf 7305649324896429572116) (lf 17249018049) (lf 17249018049))) (node (node (lf 15100813457) (lf 7600842263873569800208) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717199) (lf 8043744303011894837332) (lf 131405532717199) (lf 131405532717199)) (node (lf 131957302051044) (lf 122609103994954) (lf 131957302051044) (lf 131957302051044)) (node (lf 3375425) (lf 8117333094534983532580) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3293521) (lf 7453367401470543560740) (lf 1138823)) (node (lf 11745419399) (lf 8264979093723850162192) (lf 11745419399) (lf 11745419399)) (node (lf 63227757764691) (lf 9150593986731289870426) (lf 63227757764691) (lf 63227757764691)) (node (lf 7584210993) (lf 1044942872669577284) (lf 7584210993) (lf 7584210993))) (node (node (lf 2885787659) (lf 107212047745040) (lf 909834881834975280) (lf 2885787659)) (node (lf 35737416622125) (lf 8855274908481676066840) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101255893) (lf 105015709630476) (lf 15101255893) (lf 15101255893)) (node (lf 16577880247) (lf 666607514862911496) (lf 16577880247) (lf 16577880247))) (node (node (lf 5704425491) (lf 878307492130979886) (lf 9002956974950468698186) (lf 5704425491)) (node (lf 67623924949019) (lf 1135023662652096556) (lf 67623924949019) (lf 67623924949019)) (node (lf 1827023) (lf 1004400584444756004) (lf 1827023) (lf 1827023)) (node (lf 16980484317) (lf 828755799320117260) (lf 16980484317) (lf 16980484317))) (node (node (lf 10805747853) (lf 1008923975214694486) (lf 10805747853) (lf 10805747853)) (node (lf 1908935) (lf 8855364999165921312826) (lf 1908935) (lf 1908935)) (node (lf 1908841) (lf 105015306240048) (lf 1908841) (lf 1908841)) (node (lf 3408153) (lf 891794094777827348) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630618117) (lf 3277149) (lf 801731996492890150) (lf 4630618117)) (node (lf 127555698213028) (lf 8855364976076177129488) (lf 127555698213028) (lf 127555698213028)) (node (lf 8043744303020015894674) (lf 1004379691844468744) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8255348851) (lf 1098987168514957382) (lf 8255348851) (lf 8255348851))) (node (node (lf 9887652990688889487364) (lf 1080953530431176720) (lf 1062977062656868400) (lf 9887652990688889487364)) (node (lf 3959873587) (lf 8855446045267516456984) (lf 3959873587) (lf 3959873587)) (node (lf 51133398278219) (lf 1062954524816015372) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130793) (lf 9002776794681489833992) (lf 16712130793) (lf 16712130793))) (node (node (lf 12282175639) (lf 963877534855512118) (lf 12282175639) (lf 12282175639)) (node (lf 532543) (lf 8855256906177794457646) (lf 532543) (lf 532543)) (node (lf 1876131) (lf 990882084351082532) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 909828289194442764) (lf 2056439) (lf 2056439))) (node (node (lf 1319067) (lf 1117024662070427760) (lf 1319067) (lf 1319067)) (node (lf 981897982089117834) (lf 9150539929242110165056) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974505) (lf 129755190755376) (lf 1974505) (lf 1974505)) (node (lf 3195179) (lf 945857086750343188) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1006706695) (lf 3342697) (lf 7453286339975785627690) (lf 1006706695)) (node (lf 1053944579064422562) (lf 8855446040869469945872) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12544308438262509879316) (lf 882810539452432392) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 68727597867093) (lf 1004423677276291154) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706439) (lf 1080953530968047640) (lf 945863686236028996) (lf 13892706439)) (node (lf 169332575715348) (lf 1135002771930857516) (lf 169332575715348) (lf 169332575715348)) (node (lf 9224371956933029609626) (lf 1004400583371014164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 9002893888271801679880) (lf 8389615675) (lf 8389615675))) (node (node (lf 84122774184073) (lf 954870336271843392) (lf 84122774184073) (lf 84122774184073)) (node (lf 1153027620231119008) (lf 8855364992568851546158) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852630117) (lf 122607895887910) (lf 7852630117) (lf 7852630117)) (node (lf 8658034801) (lf 8117513225325939146764) (lf 8658034801) (lf 8658034801))) (node (node (lf 4362346521) (lf 864770297587662864) (lf 4362346521) (lf 4362346521)) (node (lf 565261) (lf 8855392031758801862734) (lf 565261) (lf 565261)) (node (lf 9224444023324234301610) (lf 1044940128856637490) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424565) (lf 8707854076080038838292) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1188959098322862084) (lf 3375485) (lf 9003001993354556440618) (lf 1188959098322862084)) (node (lf 11068532859376786243596) (lf 1116976278525018136) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16443416725) (lf 1098983321566609416) (lf 16443416725) (lf 16443416725)) (node (lf 1135043461982863588) (lf 1062977062656868447) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1204243) (lf 116561319460908) (lf 9002920942854914785348) (lf 1204243)) (node (lf 7010591510958326464662) (lf 981890277923356716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139103053766869) (lf 1004423673115541524) (lf 139103053766869) (lf 139103053766869)) (node (lf 14020102025499227619420) (lf 8117234002149041668108) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1269787) (lf 1008919577168183374) (lf 1269787) (lf 1269787)) (node (lf 15369543813) (lf 8855446057362144362542) (lf 15369543813) (lf 15369543813)) (node (lf 9003074085041038983332) (lf 122607895920682) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 9482761497348356702400) (lf 8707601874500905631764) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 319523) (lf 8264925050528321617936) (lf 319523) (lf 319523)) (node (lf 1071978770998050958) (lf 8265123246295321624660) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1957999) (lf 127556168122472) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 101166076002340) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 8707745998485074772004) (lf 1335435)) (node (lf 8486322024707295297670) (lf 7600923328666862616592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102158438002440724053245970) (lf 9298240000213807661152) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7584194609) (lf 1098986069003329604) (lf 7584194609) (lf 7584194609))) (node (node (lf 10403029131) (lf 837759150552727568) (lf 1062957271447273520) (lf 10403029131)) (node (lf 62126769446959) (lf 8855301930079440338968) (lf 62126769446959) (lf 62126769446959)) (node (lf 16711950551) (lf 1004410478438940684) (lf 16711950551) (lf 16711950551)) (node (lf 9150697582724241866934) (lf 9002677715489687502856) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14295408787) (lf 981891932828155950) (lf 9003002015344788996178) (lf 14295408787)) (node (lf 12550824107) (lf 1008926169741606956) (lf 12550824107) (lf 12550824107)) (node (lf 1153045214564941984) (lf 882795693293994020) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056879) (lf 801717702841729036) (lf 1056879) (lf 1056879))) (node (node (lf 1810593) (lf 1117010368419266646) (lf 1810593) (lf 1810593)) (node (lf 1613961) (lf 8855446063959214129210) (lf 1613961) (lf 1613961)) (node (lf 136905372803303) (lf 107764957872176) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490079) (lf 1062930883168043028) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3440993) (lf 1098969576328527910) (lf 9463472261)) (node (lf 127555698196616) (lf 8043735258429244735504) (lf 127555698196616) (lf 127555698196616)) (node (lf 1744981) (lf 860277697908342792) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 1004423676739420234) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 1116999919636250640) (lf 1062950679075455026) (lf 1171471)) (node (lf 133602945163411) (lf 9298239960631389061144) (lf 133602945163411) (lf 133602945163411)) (node (lf 67626072694811) (lf 1098955282677751820) (lf 67626072694811) (lf 67626072694811)) (node (lf 17249018101) (lf 909801896485978120) (lf 17249018101) (lf 17249018101))) (node (node (lf 12282159239) (lf 1080963977066709046) (lf 12282159239) (lf 12282159239)) (node (lf 1581247) (lf 8855274920576303972398) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 1062954526426628132) (lf 1892515) (lf 1892515)) (node (lf 2023663) (lf 1098979473544347660) (lf 2023663) (lf 2023663))) (node (node (lf 1826977) (lf 6420151563962208682000) (lf 1826977) (lf 1826977)) (node (lf 614469) (lf 8855401031261475225664) (lf 614469) (lf 614469)) (node (lf 7315742795) (lf 134155384815664) (lf 7315742795) (lf 7315742795)) (node (lf 3457325) (lf 1098979474081218580) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597689991) (lf 3539313) (lf 882806693443436586) (lf 9597689991)) (node (lf 26941055131685) (lf 9298239956233342550032) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916693) (lf 891787499385962504) (lf 14295916693) (lf 14295916693)) (node (lf 8121131093) (lf 1098993770618060882) (lf 8121131093) (lf 8121131093))) (node (node (lf 3288473615) (lf 1134996726496591896) (lf 1098986073566904388) (lf 3288473615)) (node (lf 11437512784544503578662) (lf 1008906378532012076) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510321755) (lf 882786897200971796) (lf 6510321755) (lf 6510321755)) (node (lf 16980599003) (lf 9003001974662858768392) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893321) (lf 1008911880586788928) (lf 10268893321) (lf 10268893321)) (node (lf 614467) (lf 8043735274921919152174) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 1004418176765280294) (lf 7852564517) (lf 7852564517)) (node (lf 8657969217) (lf 9003001976861882023948) (lf 8657969217) (lf 8657969217))) (node (node (lf 6510092321) (lf 981863889644126224) (lf 6510092321) (lf 6510092321)) (node (lf 7315628101) (lf 9150548944137946316878) (lf 7315628101) (lf 7315628101)) (node (lf 68727060930605) (lf 1098983324385181746) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424567) (lf 9003074038853966594068) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9731907719) (lf 3506557) (lf 882803388063301680) (lf 9731907719)) (node (lf 91277957943850287122169870) (lf 7084333434206809341976) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002017000365523092) (lf 666609717040283660) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135043461982748884) (lf 1099008064269221996) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10134659219) (lf 123156241842220) (lf 8560280149878373056580) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1135012667535654956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305045) (lf 1062930883168428052) (lf 15101305045) (lf 15101305045)) (node (lf 16980599029) (lf 6272631652368769122316) (lf 16980599029) (lf 16980599029))) (node (node (lf 1269907) (lf 1117005968225271886) (lf 1269907) (lf 1269907)) (node (lf 12027664488512300269574) (lf 9298239972726016966702) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7047274567) (lf 1004411579963850794) (lf 7047274567) (lf 7047274567)) (node (lf 3285391) (lf 9002758786880050085908) (lf 3285391) (lf 3285391))) (node (node (lf 1368227) (lf 6863008529720864587792) (lf 1368227) (lf 1368227)) (node (lf 925775) (lf 9150666041026793046100) (lf 925775) (lf 925775)) (node (lf 16175194347) (lf 134155385372788) (lf 16175194347) (lf 16175194347)) (node (lf 3195205) (lf 1044925280483147812) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p34921 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x96212bc20104ad48f61b3912889a3144c268523b86c60de21dec36707790ede1b383b6876b0d9c1da467f840619fa1fac51707e90fce28b83f287f3145c1fc42f986860be217ec34305f90bfe1a182fe886b0da421a432b86820caa10fc1ff043d096e100825aa28702948a142c384060b0a163c203058d10f61b4843c886f0da421b44958a2a125217bc34305ed0bee1a182fa8597080c16542c584060b12164c20305910976100825c871f0d941c743b986ce0ee21ddc367077510ee1b4843a89b3144c26c44d58a261352269c51309a5135e28984d6a2770d9c89d451f8a22147a90fc365243d47c61b491f0a3bf08048ef51838406460a0b1c34302c511f6027847ca473159433b52378c0a18c291ac14f107e1e664368798a467063c0e8523180760dc276dcedb06e148be23b8678a45b14ec33b4829908620a23efc86d0fbd48ae03381d0a4531814315522783d203ca912c56d06f1488e2f385e90a9548863a5828b03a1487e0378593071d487606a80d1004d0dc61ad8370a43714243b0851a88730da421c5219868a03348ae5217889643e290ac7590a1a479c20a882d105e220c43d883b104a146c0d58482a3fb077c8fe51e782fa1b6420a84c0a033479c80c8f6d088a406a909c6010bfe152a908c343026e0bda907c17f004d483628487590a361a94905c83f10d721b4435520987920f8c7aa52079fb2440c224911ea40b1cbc39b87188873193c21c52039a0e398c2248e20a40342847d08449216110e60878438a3ff1d948c391ef0a9547f628487610a36462c1a751fb86ce17542a551f9836e07040ba47b98fda1ee20e5c1bf039605d28fbc05106f147d6082843aa3e7145428884b2a3e3144c28a8434a3df16442c6874aa3db07840ba51eb85422d328f4c369020a10e28f3d1e71ee211047b951e7889e112481451878eca461a8f2c3690871478e2bf805b0b3601e48f0c8550f1720e43c550efa1de0fa487b428181860a028efc5d5015a096a8eec74f0cb21bda149c3450525082e0fe85730415476e2a9859aa3ab1834304854a849b07e404b824c86af1dd41ab51d3a3a647547a283c91eb947568e991d5078e3d228ecc55306e1475e0fe822105f6087a8eac3cd23a73d4c7a883df1e8147461ed83d7078a43ca8e7d1cf1d76038c79051cf81ca039c74651cd879e0f2c88051cb83f2026c12651c783fa471a401c839100547262b986768f2320e43c851c78092082a8e2c56b0e2619da8e1c7151dbf11bc33c4edb900a1e4e3f687929da73b6c76f84471da51bb629c853b0dd947062b18589234146fe06680f0a37b1d541a651bb8f6a1e8a8dcd1a10ec61d2a8dbc3650a2e14541c751b583de4672365c6b90d961d2a8d9c09b04951f3e43987ce81eb17842ee8b2a81df03d40dd80eea36346c42af855b221146c680f8557204146be087843c85c30cec17051ad8f0e1ffa1a8c33706a101a61b2806901b20e3a8d5c0a3076d46a60c28181076d469e28a813d004e05fc0e851a58fde1f0644187c0a34706f40e680eca3431b7436d854aa33f07b48cec0cd01e5466e2e68610a333028c1dc5197867e1dbc1828356a32b0cfc1ab519386ca07b40798069019e0e3a1fbc51701b20fda8c8c0a30775463e371842909a946362b185c90bdd462e3fb8841908621021a8c1df06a1462636c817d0635461e2ff874aa30b07c41ab51838c9e043c1635181819a07b4075517f8c7e152c347867aa2fb160c02e8382a2f7081c8bcc07722ef1e943c3c8750f0d45d6302862ea2e71d9438c51719046220c3ca516f8e2e17c28b6c25f040d45ae19281d0a2d3064c0e841638d3a050c17d415782c6055c0e846278c4e18943a551678c9a1bac16451658d621af43a5516382a61ab48b0c79b108621ba8afc1bb03720a4c39f82fca2bb18141495155867604b434482e30d5a1f6c44188668d931b7c26a46b78d6e1b243a5463386ce4552316c62d0e6218ca8aac5d5015a0ee2080c10101fe07423d6d1550f590fde30783f685230d14148515b827a07428acc51707ed203641c880c900f15d48a7477b8ef6201a8abc80722ab21cc428447d86c611f23dac8730f69454e1e6909a903b04e40e8477f8efe2072002c0050002214e2bf83808efb1df442947d18efe1f42404c77d10111ede2b485750ade441223ec57108fa0de2146c34505191ebe3d788750f6d454643987aca29f07f4105514d8b02166a2fac1e3017606a209ec13d0282009a2f8c5f50a6217c28a5c13f0276009a215c513019e032c013842b09aa134c2e883b8a29304d40998026a28f1b7c0c284d4a28b18bc2b18630a0a71f944418876869f0cdc1a7467f82060b1a33cc67f0a6619e278acf1b1e2a09c48294f1b84da09ac12f8f1a9fc73c0480082691fc5450e0ff828504a9450681a900304de3c3289fcf3901c23b2289ec6210c3e43aa89dc181030a0eea899d13321c60f8c86a513387a20f2c86e419b8306060489941918e6a1ccc0c8819b03a144e6226844121c944de1728312840f07d4103513583fe14ec15e821e922f44c44b288a50542245a898d131124e0a7445d51338206009c2a382c8a2630a7c154889aa25f1cd4399912d80ce01ac0e8512b853e0aa44fd512980960de2742d1291d0a00ac0178ee69d0b44a474a80351d0944a6016803300723a1a893c1df0699) (ReplayFast.packedGroup 6 0x179c3df83310f7602fc5e48b2916f22f9c14b8243018e4a9c38b87c320a21ef493140bf87fa2d645d68b09052e077c04880ef01e602c405f827284ff469413f47bf84b2029405080f08f772e841fe8b988e3f496c9844273848609cc3dd87bf0f821fd413f871f069d4c263b2930907fa102c9368a38a6132964200926d17cd4c1e1fe8beaa60b4c1452c840914b94c16205840d18394c0e322867aa60304c434581b50fc20b82965d2cb03120b0a97fc56b0ced4be602c8212a5c3183c9704357881a0d5a965d18325f20b12864c2c50a66471a37dc5d304b50d5e5e6832d06ae13b42778c1d094a2ffa1abcba325fe0cfc1ab86ef0be22cb42f1830117220adc3ba86d724fa2af409693010df21bec38e866105c22ffc3ee84ff0fce43248c492cb18314c0643e87df05c21a2c24e8c0ea5ff102c60e52fd8daa1be297dc2cf1d854be632684d4a2cf1cdc8b382faa5ef0a34127914aa5eb0aec90e52f3856e41f2978c2b723114bbe27581d923cd4bae09892eaa5db040c16151e7a47e479c37b52eb8a1a0ce434582b725d30b84395c7e30e554b9e10b8292a5cb487414952e386d20d9c26952e181b20a4a96fc68b05c14b761fb91df24294b6e3ba851ea5b31cb439892d789ae4b560e19158a5a70c048ca872f0e624b3a968c1c309ad4b3610a828f051a1cfc96652cf842a0a4c966c1c705f94b2e16282c30216463a90ac0d924294b2604880f2a53f079c94f52c7815a0962962c04b24494b0e8f3923ea583070c07952bf87120fd295ec5312577150433d526f84b209542ea926ea573010c2b7914ea56f0e241fc528ba5160dc295ac77124fd4ace2db86032531469e05d91a6a56305fc0c08026a55f0bc416352ad9e523c8c1e38f26a5570f2c84f52a98d2a1d2a324c6490e954a9e2fe827ea54b01348a752a38efa1e92950d2a107c20f3c84b52a1a1360f2c853529f8ee2147a94ec5cb04ad4a4630280cd0c624a44079481d8a2a207294dc755252d4a663b98630a52f0d3c37c929590c61fc2949c121023a009a948c22b22b94a3e10a82fd038e45728dfc77503ce147c0d391bea4b71d9c92d528d851a0a4c304825aa5171eac4025289811a07a493b9287838e05d2261c6d90752130a942c34d2486054a941c6eb09b14a06302927f8b6e18c293ec1eb0616465293dc09124c949e6048919ea4ef02340f480eaa4eb04dc17d42c18dca0b02939c0cb01e50b060c382c1065549c604891b4a4df063426b526d8b6e4612935c56f047149a604880eea4cf16dc3165265819e03ca931c3db04e549860479226a4bf0e1c2a5439b819e0fe4318839b01e549760978152a4b7079c280851ea4b3061426b5257838603b292ac6d50985494e0c686eb09ad49461c283f4a49f1d7c1a7524d819a0a4213bc34f04ee1efc3fa524b819a4882924d09b07ae3ca2923c3d51e4549160f7851ea4871e6c3fb5241834e03ba910c605052148563078290a3ff1dfc40044c18daa13028f3c8631079476619f8356a39b200c3cf47b98f721e828e0d09121120f8c79051bd871e0e92030c1e52329017e02f806103a11e063c0879ea367180c1fc51878c0618a28c2c6030c6145ee2238f94a2db1814147515f821e193c164512790c61bf2445c1ff23fd10ae064842a91130d1491048878d0e4852442c02f22f5146e3ac851a8337080c0cd48838a16479a43dc3d1239921e601891d890eb1b748c3437986ce0de2140c33d050121ce0ff91c090db0cdc8de48658b8646ca42ec7730c5d214e0de915e90871dc48c2483986ba214a419c55522d909fe19e827e849707e4125437d86ba0df21c1c35d07050b8e19d82e2842707dc109421183ee084216fc33b05bd0b7619d82dc86330ce418c4283867a0a0a15cc1fb05711fee19b9126869b0cdc1a6434b866e0d2a1a4c3370691107e1b0841e86ff0d741bf438186ba0e0220dc3610835108e1b08422883b0d8420e44c38a16130a3cec7fb0f391fe63fd87f88fc71fec3f141b5908606d2410c84310411fb642188328f37210c3cd400b8fda002a3e6c7ed0f991eae3f687aa8f1b1fb43c6478190721e0240bc839102d1e3e41c878e8f7f21743df47d790da1f5a413c86d104d218e43d8878905f21ec417481f90f6207a3f3c87b0fcd1f5643d87d48f7b21ec3de484b9106212a3c1c8830f0520b6441882c9047220c41147e591061f923edc8830fb5216e42d8862906f216c41b481390ca204a3e4c8650f911f1e43a87c6908f21cc423477990e61de240cc87310311cae445872a91032214395484f91121caa426c8870e55212e440872a8a5b212c2964849909214b2423c8470a591e86427852c8f3f213429641b58f3e06d23cec7a103691e0e3ce81b480171e0c00547818f02002a3bcc779001511ee027847b24750c6e19c831a863b0ce418e44c58a161312260c50b0981120e2868482890b1434242442186c2108291fc5090a3548961b19224a437077c90d46c98a261b221abc1f106ad44a61b19128a3ef0d8c8fb51fb840247ea8fac36923e90d463b08350a397170c8e551bf83da46fa8d4c367235146ae1b391aaa35f193c8d7519186ce46428b3c20322cd462619c9188a3330d9c8cc517d86ba45f28c7c513231d45761a2915ca28f13ec8a3428f868a0a3a14ac34505290fee28b83fa84ab080412a42598402)) (q (ReplayFast.packedGroup 6 0x4d1470e4c3f98e24df41a1833f1ade348c68a8d19044e30fc018805b1ae6351431d93630dde1c5c69a844d06e22014400878d10b601e43328dc9828e4d4a235c643020a11ac8f24d6f86820cfc6b78dc9059a4d1468181a5034239bc1f08cbc9b9331c46ef8d7386820cfc9a24d6f807a31c49be82cf1b92375c6cb8d6f0f521e94401877d06e2197c9a74d6f906633246b941fb83f631c46d58d6f1a760b3c6eb4d6f9ade0f5469f4d6f98e24df4167803d1b9237646b7820704da365a6d5cd1d1b030b3c6e141fb83f6312463883d51bb135be2bf87a50efa166430e8d9698e30d041a1834518d70b14161853b18cf006410f4c4986820d0c70e935f1b8507ee0fd8c491c293176050825c98930f5473a41fba6f24ddc0fd8c57044e37920fdc1fb18e2089c6fc41fb8792317471a81fb0b824e0a0fdc3c918ba07ec31a863d1891317601e8c5d27023602624ce35007a0d0c1a28d6f1892319c13382070f52200c1b883df07c610fc6358e47186935be01e8c5d06860d14031821f0a7235bc10387a50efa166430e8dab07be0f8c6d69365191d4e166738d9a83f700f41ad8c5d03f60d043d087ab040e099c9c091df270735d41138c4898bb4df41a183450af215fc10f806318b94e0639e83410e8e0d0c1a28d6f0a72175c10f801704a935be1a0834504da099c12b8d6ea6ef4de49be8343068a347461f8d231a8a34fc031857f1a22087c30e853b0b3221449bb83c91a514dde1ad81fb1c6a34342e09377108d4de6039937d07494dde31e8d2f06860d141ef83e31a6a320c2318e47898e028c21d83bb003214e410f4e3586820d146c6c5d5015a09726c0c2070f4a369c3be8ce78c3a1662631cc4526fa0d041a1834518c614bc2a685310a6615d42b385710ada087c02a80170032018c12e82cb26ee0dcc6738e351cf6377c6a28e7f1b260d742bf81fb005e170413382070f461dec42383830c7a12048f28e5e99cf0d041a182cb068a09746c08dc91a2a375c6b98dd906ba15fc0fa802f0b82099c10387a30ef6211c1c1863919cd36069bc8d81059e34ea6c0c35d0c7607ec1a0834504ba15fc9c0877b108e391c41c8d8d07ce16fc1dc8d80a70321442cc82cf0c3634fa723c57f06ba391a9bcc2cf1a45391e3bd88471072170c2e083e70772391a9bbcc77187e0b3c62753718b82211a9b5c011247545de38a867498c7318c6224e418efe202a6e7d177040d37361108df699cf12048f28dce98c74df41a08747039a0d0c1a283f918c647dc91d800d001e0044027804b043e14e429d83b9059639041e28ce71a520b346e64e4198fa324c1668c8298c74dac63193710e7a071422d846d09a9318e9b58735037a11b428f937907820e741cf8c631c821d1c0e68735037a18c407993771b4d4dfe1fe8a36a6fb0d0c1a2937b8b2601bc10f5379873a07340de92c926d64de41cf8c6aa6f3399439a81bd0a3e1d1c3188dad26ef039c3109375946e4dce1fe8a56a6e30d0c1a283b5076e4dbe29c936d802e087a9b5c747039a0d0c1a283f9070e0e2410f53698b9246429b3c57f06f94d962639190a6c31e6c0a74d6b8c8619d26b3c3410686358e087864f059535562e485ea9a9b159c8944d0986820d149aa4cc986820d1494e4c459ad64d846648d0926c6311439e8735238e15cc644c1a70e3131166a693611ace33246848747039a1cd40de8c8904de3554116822f188a03ac6b1862b01c218744f1536386820cfc19a536186820cfc19a8cc926ba34229afc64505894d769a481bd038a4d6e38b81a8a69315bc8e34d6b9ad60d046648d09009a1cf439a833f229e15bc0d28719066935ae6648d091aa301341054cc9a69235441668cc91aaa0b3c6b58343067e05ac3638312a6b3159433d53578ada4d1a9aac0a104a94d4e3508312a6a315fc02d8382a69f15fc8ed51e9890e47a29a6c105024d4d2e2b88473268d4d261a08343058a4bb43228cc905a635aa9a3c04524754d163898334a6870ce436b884aa6831f6c3f7533f840207fc147533d8ee649f299dc76b0b6a18aa324c64d0c914ce634482b705bd1be636b86f8a66f1dc492253358cd619cc8ea53338bb218ba92fc3b124bd4cc6343812f09094cbe0c686eb09a9479e3a991e6a65b03240658026a5b707c496d532b8d1604c4171532983da4c5e1869316a64f0cb49465325825e1a1c24147e78fce2202991c56106e14c5e3b7919481eb4c5c07a8b26a6432b8498fc12d0d120b8a795cf2b04e209bc7ff4f2b9e5609b4784531da63a3c841368f04a63b09c41378ff6a6373cf41359012a63340c485b826b1ec14c5e07a85e3183d4c562ef86fca627050c24a531183b2054a987c6870d514c36096812f15b904368e9887b21e60f8c88c4109821a04240e8530b8bc21774598530983ae21b2983c3430602210a96fd2df14b20ff451c52df881610045f352b78682060c0e852af89ea147a953c0d70c064ada948d135255d1c7e3ae85df0daa138437c40bfa4b61c7c05f929107fe2f9a948c409017f496c05f93071839498e9318c1d14ba10145f55263a4c6103c2038be6a4c729642018a38975b183c06c83f887270e541c98238973304c496f47f5872a0e4c11f47c3833204023ddc0a104e51c7e05f925b260a078c93d42738b96096205fc76524da1c7c19981e30eca4a4492d92670bb2) (q (ReplayFast.packedGroup 6 0x471a9d1d34903514e8628a851319214e7e17f8312a73b354438c539b809e11d4093427f9576196455c40c7818e17f413f53998e8a1ccc31853978db21f9c97853958ebe0d2a9c7d2950ded373e01580e104d6373c03e535d8a8217ca950c1050879320e6418cb4a29b1c442824c958a2a144c64a4cab8c8647c264ac105086d32461b491ae99074e3c2a9935d26261ff440287ff2542454440c878d0efa32bc8a693950d4232646408c83198232441698c86992308b41108c91186e322c2c08059186b166461a80769907144c28b8713238a470c33c85410c861914657843f1956325464184b7076a329a651cca3243e322a9cac47125594e3e01e803b190e32049c6c56f25494d7698992a1195e4ab421f847106e200ec64053138a26145c974c5c907694ab628885130e2e14128a6c5530a2a145c9a78ca3243e453464552a1878e0f8465352978ea61bf292bc7550daa4a5a905d2a1255945de27686a9241648fa187c1eb061e4652864c1ff03fa08da752c50909d6195c28d920b0d513a6618382fc9cff06dc92b4e5f80ba0842729c68925d1393672682cf05a23a52726ce9905a63a9270ac3e9145d37f61ce823e9bcb0c7c12d4dd98b924e4a6e9c6df09a137362e585f29b27172c2f74d678d32152a6a2c5c9077134fe2ea83ba9a6b153c70a92a3040d34be0b88d2982c2074268cc1850a0934562828d0d830a136267ec58100b20842679c57f00b60e02676c57f1bc933562e082690499325e2c092f8991b0b941634c7d8d3a4c4a3d8c211055e1f243d847918f2212d463e879119aa12d46468d73192d330e3ad8cbd869a32de58786a8992f32dc65e4c8d834e325c6468cc319e533563c884b51b860b3466e4c93803a02f263ecc93059a31f2666c6c72385330e1ef8cfc997b33541698dde996f0b3c1668d02992f33f41668dd8990703f46414c8d859a0f7c6e94c838c7a108262ec5c90be530d6150821097371b1c33c4b5f8eb61aa41a78b0f8ff221c23c8c4b51a2a34746418341067e0cd40d081a719862c3c69f87130f212c3e1ef8d348f230b446a247498e2a19e22abc5310a8219d225ac4b50aae320c6b3834106860d1419f82c325da0b1400e85410c8a097468683351a5e347466184490e7a0d043a48735068a069c8a38d3508fe1c649b48d29096e2e6c5af8243161d155e1a0834327220b142998557238e32f22abc34106860b142998e4d0aae471c63e455786820d0c16182c50a6615041a2801d04ba18d43c88557186a471c64d4c3588a6471c1ad81fb03ee325c646822d045e170461a8cb110f216048e647918f2232dc1a0834321911e46726879098934544108479186820cfc9ae83348aaf12d43c8855d0aae347464d93491c311e4625a938f0ab24e446a28cbd269239fa25ac2b5096a15842af8c48896b12d4726938d0f2231749c88cbc98bb4e3472684b50f220b4c63e479198ba1e4416993911cf51e463c882d30d9e33323c8cd670f2210fc224844f08a6397c72985650c8a45da3c8c79105a633361a083431bf91e461698dcd272200f46de8ccd0f22081c12f8d091b251e463d48791023533361a1833f028e0c4a62ec34106860b146b38ced2722340c2238cd10a823174666803d04be34626e6c0f71b994e4e38b85f29bfb4d7c6fe539186820d0c9af538f856a3122726c34106864bb262ec341068a317225ac34106864bb49c68d6706820d0c25a8ced1c9a111c9af8d029c9b00f41a08343068a0b0c162801d0a8209746668371100a1eac4198cd0896b4e3401e81fb0b02359c1a08343068a0b4c16182c501ee007431a85410c8a097465e8d931cbe112425a88331b7912d61ad81fb03ee1e8c40c8847084217042e184b51cfe4da4726538d856a0d041a192ed18924e161698cdca51709c410351ad8afe016c2cc8077080e0e026f2c05b1bc938562bf861b0b3137ce2bf8de89bdb01dc8f085989bd318842cc4de587d20e02631c29905462d2a622c57f0b311e8615082a914fd07ee6228c630f4207ea6e6c0fb06820d0c6b382cb0c8a397a6d5c03d1a334a2c1034c5380620dc48d680768f4308a46f28343068a08a46cd822b18a6089468c803d0b12087c02a85611b56081c3d087a89b57097c73a8d748f431e2c073807683f7318c62287a103f51e7e406879e8f43373470a82211bca08849be8343068a1e846f680311be637a46d5805b00ee037405e8017043e14bc8a74df98a5e471a6f9c03126fa08840248dab9bd2366c64b805b1b5537b61118c528f43088c3d080310442314a3d0c78d10ae39d4111937d270a08843d08de91bf215fc2cc86130be217bc38885c91be60f1c6f6538b801a453a3d0c78d100a0dc48e3885706b60d040e681bd068a03ac6fe8c531bd235d46cd8c970afe4d3c0fc826101c219544ea89d1048e1e829c2d37d0ade08846fccdf91bd215fc9c2536f8a7217ca73ac34106860d1412b936f04a938569c58e150ab239d42ae8d731cf54e2e2a982211bc907ee63181fb271615542a98d1ca71738542b08d3a83f7318c0fd8c44a7131d1c39a8630a70f15ac33a93838a8217aa9c0c12f261e4de68b0814ea6ef0aa41508b44a68b184c2cc4e6f8b92466261fc56b0e2219d20fdcc3f03f5391e38986789c6b016c03c4dab81c201da6b7c5eb1a47150433b4c3f86820cfc6388c3f1b56) (ReplayFast.packedGroup 6 0x145c9ed41499c0611e4716406581f603e40328e290c9e030208dc14727f104566ad80f7273a00bc2aa93eb2516099c6518d4b01420c7c12d82c90a7200648db40f787320452032c5150a2603dc07d843d1c51015e2bc85810afe015c9ce8deb00ca4fc208acd5b044e37aa04cc745039e356c17282c7058a006418f8291043d015e2bf85810b2e4fd42bf858101324f5c61793dd0062148422982d106e220143c980c1274238a402b80fb0235015e2c0857f01324f5c16880c1274238a461793dd0062148422983710ffa206429381150842052c2bf8581185e4f7404c93d708a6045402b8c290292141c2be8527006214841b887fd10320b4406093a11c52107c242882b0f3a209c3ff877d0af612f425f93e1109a4c4c3518d910c321672060c5150a2e4f9202bc0310a420dc43fe85290a56015c3bc80c118a502666e5857f0b0230bc9ee8031185215f429085270a5214ac28a85070a2e333c66593ab087e11bc22e837127aa38a43fe80fb1032107c21084b709724f849d88edb02960524242882b0f3a015c3bc80990f1d3b6e2c0857f27561174714843f1b96333c66580fb185e4f7401885211db54eae2bf85811b96333c66586c7185e4f7401885210a22145465584b31c52051c22493aaa29b20143c9811a9b9715fc2c08dea985f15fc2c08deb27ee0e442bf8581229a4f5c23986c70ae219ec3228dcb059a30ba8a6c57f0b020b4c617cc2f22994fe6288851508e61b1c25953f78afe16042cb93f5816e0d7c0d08ca2985f08846ad4c298a2a145c617921f18514fc61138d5aa7cb372c90f8d529c53145428b8d5f243e38a29e6d1b700aa01e29cec5150a2e318490f8c469bd7145428b8deb243e355a651c5150a2e328a641c35f02d6320a64fd1510f09320e1af810303420d7c05b8c832736327a950c5410a6617ca6f2c0a11bc9453628a851727c934060508258999f1b1c6674ceb8f1a203a667c16b08ee47ca640cc83193d0d7e39d80b7196a320466392a11a020d7c2aa939d19c200f467587ff0efa20143d5856b27ea333c4198cd299d7144c9b48ceb06e20f1c21f914d19ed4e7623992c486bf341c9ce8513016e32049508d0126d233ac1af8cb50e76331c2aa81f519964f34670856d27e221243be8cd31bd315546f453f58aaa332c2e593450bdd4fc69508d010e8a1ccc2dd86310bdd4f362899369077e33aa950c0b71902144c28b83c325414f2e289851701460ef29dac04b08e648ea950d1ab19d51cee95081a70e754e7628a85130c7218ec6788c9119ad4dc639d81a325431cec05b81a519013976428877b22f92c960fc854f26e11cee39d8733276a4f2c9ce93cb276a02dc5928d511cba06846604e5d9b761bc40d08cba9b7706846574da9858e0caa592d3cb276a2c925bac14f24860d32592c7450e6618ac65a8b251b3a2dd430e8dfa96eb37d428885131836137c60f4b25809a082c3a281cf04424a94149854d0a6214cc2ba822d25422c947368db11ce635847098c6d1cae187402c8447165e2dfc14c8c52964b073c3a282930a22144c28b83b51b522c945ba84df01e92dd672584b71cb92c965928c1b05362dd26d4cda9079a36ea9e5d3b5016e144c28b8c811a0233dc8d583cd19d54ed605b938d269232026b8c45d195502de9e69313016d118e2318caa816f0f7405b478f9afe487c6a5424d8cbe300205bd3cd1a0202dc6a185130a2e0ed429892a4816f4f3465a878f1ae202dc6808d91049a4ed472e4d918a2a145c2c0857f27d109369e593b11b2215540fa85130a2e09342dd83b4a7974ec46c880350aaa1e8c103424d86c21ed4423824d0c7a18e418a8ddd27963a0a05bc0b727e2334a9f9c05911094fc69e680b70a26145c1da853107ca0f8c6d8847b1b4535c69e693b1016e35c26c8c27104ca36423c7d313279902de9e68cb527de1ea43c7826b006a144c28b83b7012a039405b53ef806a15541358206a7db15d48fb53d187d20e029e6d3d1034a4f329f5c555040d4fa6719921f1ad14f9e2e5825a992b119464a53e58b0215fc9f1cd0b243e349a23cc5110a2611e473453d1a79a33ac9e8846d255a0f4468053d1879633829e6d3d12799332e28a85170b0215fc665921f19c928ce1f480e314654f461ed93d0a7c3145428b85810afe357490f8e24a7bf1e544118484a6c34d843ec53dd8a2a145c2c0857f27b7356490f8e02a7af145428b8d6d243e38e2950c5150a264a829e8d3d71c7e11d49e853d79c7e4f5c9e893d9809e48929ebc3d11cd94f5628a85170b0215fc9e9cd61243e38b29e8c3cb1c254f3e2e585eca79b33ac1e78cf6a79719149e4c10305914f1e2b587131b994f162b98043229d4f0e2898517235539e607183e9146628ba734c7150a0939163778504870301742c18380996b391465a83c507ba39e2722c5130a2e46ac72283c1034e39a29e0c43723e2006429d91b69467145428985171462105451953bf88e2141273cce791c894ef609781d90ea648d691a923e80cb01948db53bb8a664daa9b7c52f26dd4536288851322994ee62b6847aa76f01448a753b58a2a144c28b83b7076a00742a0843ca767005c8eb53b18a26145c9d7c0ad0baa0ef273cd3131cf14eb623993a8a75703ec76dcedb02354ea62898517076e0ed4007853124754e9e43586aca7474e349d153a58ae6)))) (q (q (ReplayFast.packedGroup 6 0x28404e8290985310945e9c18509a928ce39f87390ca2484a4b6c1c1037206a2467c5c50ac6152a466c21b05f90a0614e8349234a0a02410c1e3019607423cec58104211e4e3c982cf059a3f2a3c9cfa705a6430a3c7c78f219e0b4c7d5478f859e0b347ee47418a2e033c0e845278382149a351c1d7029d18660ff83650b2646822fac8cd119e152a2bec5090a1a302a2bdc2b705ad15e631882390c02087a295d3490c5914a6303854a8a4f078c0d485f50172452225fc0a104b512e639887390e310c3e3b7830e88f30784944808d017602e422ad14902e9106651884031495105e15282a913c10ebe9dd8436870739449d88d9482930b4c1688d16823721ac35441178c8a19da08ac31f05f503de2b591c50e264e0a04ccbd717f21014521400b8b2e002c05b835f0342322a005c0650b2e02640058d590aa603dc1b888050f1a0e0c08a8d6d0236355c08b8e35188d046e1c1809900ca002c6ac859701ee154c1b887ff0efa051c8f986a1269d045604c800b1ab2165c07b855306e21ff440c811b1abe045431c842105a6052468583af1aba12dc6b08717079235a20a4c00b1ab20e0c0a443af813201940058d590b2e03dc2a983710ffa0d7402b85130a2e4ec46a581f9164a211c6b485bb0ade0ef41d6c00f229d052628885130a2e14140a48d60870702640058d590b2e03dc2a983710ffe1df402b83831ac20eb46b48717268a17c21d6c11b1abe02640058d590b2e03dc2a983710ffa0e0c6b0846f1ada18e41d683c91ab90eb6032835d00ae4ec49898d4b164a35a21c1c00b1ab2144c28b8149878e357498991ab1ad20f94645400b801611b46b083c11aba4f0c645931307ba35a2005c11b1abe045404c80650a26145c0a4934b188e00b49d48d5d07d2002c5e9854f096e35a49568d608017016c1ae80570a2a144c28b83e912da2f445e98cf30832203c404800b075e21220a4c11b1abe0264032835d00ae145c6b685510c724ea46ae83e912da0e7c623814919e616ec3cf4149805a019402d811b1abe18e42a8811501320d7402b85130a2e25b46798bd3101e20240058849012a0ebc1de8d5c823714542898369235e354c0a48cab0235052628a851306d246bc6a9845d02370b446b641158a2a144c07d80f91abe32446a940f7807600f439d8d0a8133019421f80f70132045408c81491bce045c08d4149887e32ac22784491cae33346f8411b887e32ac01c85551c1e316c22291e31c261a848e141178a22145436381730965045604c80f7022a0b4c7104115813203dc08985150a26114c9018369235e052204cc0f70b2e045404c8d2108a6352204cc099022e114c1108d6c822f08846ac4099887e044c08b80991ab1045e21f811308a635b404cc2230131045608a843f195634cc6af82211be1045607b8449088a112c7108e13199a379a07bc06501ee15d421f853323e215c425c81a7073e045a07bc43f268e10fc03285150a2603dc08a9129022e4dac21b4117822e31a4225847918f5045e0898e85087e4ea41b581cf037e045c6438d2d1a6603b4519411780b6136c1ae805703ea155408c8e3523c61e143c686a10ef6215c67983830b321a1c3ab82d3022e1aa43bc886f1042115420b8847075a470c7284115887e045425c811b088a34cc634802f00b612fc03c814727f237c225fc7850ef633cc1f493a91c75046e25c80571a7231b42aa802f02361e143c6877b10ae33cc1ff8598823731b402d8df5023601e225cc4b91ce6112c72b44b988a21114731411586c610fc28a8513235e32ac08a8451039735240a4c2cd1bc5045669c8e73059e375207bc43f23ed026639985110a2a1d040e586d10965019604c80c100ca154c25c80510a9a48ec032855127ae154c25f406580ca026406081490722356a032c0990182149c28b8515243e12e407b8065022903de9a4931319460f2c6ae40658a2e1454293921f09720d6c032843f01ee4e7443c87ff0efa015c6738d4e8a4f356c04c81490181019604c80c100ca356c0a4c2211bd501962cb809901821cec07b939d0a4e38a41b0806527ae15cc0a4852b001a01448db84b90a7621e43ff877d0a5219ea295c0990182165c39d806527ae15cc0a485271c520d8407b939d005a48ec25c8879100a1ffc3c6877d0a5247cc0a3867b0a764f32294c0570d42476a0a4c5271c5211240a440658a4e38a42cb809901821cec225852700ca38a2293c5150a264f02032c5970132030439d806501ee4e7401683610a4e1a848f98147072212e48a688788a4f03dc9ce80570b362154401887902930e4425c40c18a2a145c9f1409981324f5c0a480f7273a015c2cb8527022a0b3c16980c1190637aa293c02f0aaa339c13684bd90ae1eac9f541158a2a145c9f440998b2e026408a835e8293145428b8da5243e353a08acccf1bd5026625e8e290132112422284b90722052204cc099059a030204cc0f7273a37ac36384bd1c520d842aa80570a2a145c3228099028e4fe425c88790ffe1df48e28115243e36946738e32813337ac32286c70a2a145c08a921f013112fe23984b8822b19148e2855500ae353c6b48ce72546045204cc0f7273a00bc2aa8d5b1b4a02641728dcf0a720b1465193cb062a0c7c7128d7f1066097c8dd91ca897b12f46b893d6897b14542898369235e0b3c06044b98a2a) (ReplayFast.packedGroup 6 0x4c8476d80610ae615a4298852f06a60c34596822d269e3b8a76dc527219a15a42ba8edb07aa436a76dd321219a149c57d857321fe2cb4110822d04124eac53a830715c21a2476d4ee39dc6278a76dcafb165a14c429793eb1db6278a9f5c75b03b64e9e1a693a70fe54eae59693ab15f53b8e07393fd1dc54eae3ad81d7069a1fcc43593fd0d5d43fe2b4857506122b8487f831114e943fe87f8b270ff61fdc42083d9243543fe09681d7094e127c5898b1b02321a2c35187950f2e1e6441187d50fe6120c16c886d088610542238b2f164213cc87f53718e8e1d1416382c50642041c0e8501ba756406a9b5c65f02324e02990c61f219941b606792269d6b02841464eafa6d64dc23e6ca69055226f22f2c119029d149e86685690ae615d4398873f0c3a149c3688b2d0bca3abc53a861d0f9a024c7664eaf8aea15cc30e85690e7e1cc43688b2d0bca1f2c398861d0e721cfc3ad81d7069a1fcc3eb886b27ee3b3416a8223056a0be457086890d5121661068215264117960398c83041a18742f28a7507aa437c3e6c65f09562c4a2f2c7310bca1f2e0308afa8bcb1ce4398875b03ae0d343f987f70fae1f7c4358841263e2b842f2865f0cb22c4c597871909b613f491f8b268bcb0b5415a930f02c62c6a293d0cd0c3a15cc2ba85310a9a1ce43988221045a149c1a38353061a0c2c1808b2d14ea4fac06e901b05661f3442b88590f963abc32f865916262cbc2f28719065e16fc2e084f7097e464475a4eaf9d5e41ae2c085988f9718741a382b30f9a216442b87cb100614c42a687390e6241b432f8659162621e459785e50e320cbc2df85c109ee12fc8c8906aa0db1874298854d20da21e42cc83df0232160482381a31efd4fae30e857327d62b8429993fd27f63b1415b93f1865a2baa9f5c61d01ce278a98cc4a516253b6e0f4901b26d64f02293d0cd0c3a15cc1168afb1db60824110931901de14d4298852f0e721d14398936b0c22033c6448526a63318749f55315a7e22cba76dc30906222b8453a812d095a2c9c3fd87f30f321a8c08c8edaa0db41142c080590f6209e413d8d0120d94a2e2568b26a19b15a498c90eb045a433498a928b01dd4c562b4822d1dc215cc89289e301c23d849fe931516594ff639c873127ed4c5618884a914ea068458981191fb54336866822d262a078c80d5315a19a4a2e2b4822d1dc2088482480590ae644943db80dd0a9a314c22981a11fb543362b4822d1dc2088482480590ae644943db85330a9a43347b080e125160c3498a89e4a51744944eb928b27b64c5632f8c52a5171d7c184831113a626f409681d7069a1fcc3cc928b0d4543368929315060206847ed93fb05a243329fdc32d05894c5689287390e624fec9ed865f0cb24fe49f89314a7f744940d08fdb08a612a49fcc9db05522bca98cc621263215cc2b4873f0e621b44596873921da4fde32c865f165e2c4c9f8c5030e314c66310822d27e24c64077501ba0364e7e0e380eaa63318849f8852f045a14c498c8353269f467c9e053198c424fc4297822d044214c439f934f273e18440679318a73f03348fb80f3097e0c7c0dc81e9273d4d3e57d8573045a1ce439886a106124fdc30780cf269e03cc38c81ef09b62c9c8c5d21b23161fea9fbc0dd0a621534297861104f20abc3e688570b3947868f08076a7e315cc9f58afb27e22cb44f1822d01ce3b9432c8333165d4fd627e8718a7e34fac1868afaa7d7278c9f4c29d27cb2b4c9f1c60f27c3100458353dd83da46529edcafd27af0aa44f24fab850e1ce43a287310e7e0cd40c1819d1f5622229eac9e5279b0a8456a53cb868e0ccc598835713c94eae298852f27564f069328610a75714c48fb939d865a12fa9c1cb170cb22c529b8c0cd1d49149e19a80b90a4d4dae29a85310e8a47dc06684bf0142149e0d081a7033a4adc8a5852706254d3e29985310e8e1ce419a8183033a1d0405c82591f573eac1955345a68a0a8414f89d6a68b2b1c15489d0a6330674079531595fe4c0615489e6a5df042421e52e789ce40961d49118a03714c429787471cfe03ac3a080cd0c21405e34486ac879b409480d83cd202d40961e483df20494abe344872aa55b10145835291a31648fa945c45318a547de066828ca3e72f3c32c8bcca3e30a7456951e9a3c62f3414b8b7ca3c70a9414d8b4ca3b70a1c30851cb819a46ee0f180f2a35f0f541ee8f06a34b028405e514d8cc2197c5985147a21244741e58f649f57041c1634fa7873e15da64fc03100b233f464f80769e5700fc05e4edb89522c4a752c1e301d53a664258e3590ce1aa261ac0590ffa20143ff91510f1a1df461a4e33850e095a215c1c3085538a628693009be30354973428183b60a026f5c74f1d49339e2a78ce69b9f01ac9484dcb9e564c626d2c751262936563a992ee919f16144674d918aa648c2261c17d0985146e284851a919b1dcc8ca413f827e23326bfc02f27d535c609b8e989ad3117c8f44d6583ce4aba43cc35b10f121960fc886490870cfc42147fb8ec21fea6b0c11326e1357e06791b29abb144c8a3400b801635926adc8f107fa23fa6acc0e501ce3a1a6a9c2030402353e19a8d4b83060caa667c575238d332e2e0824a9957131c1dd4ca3808205a40934c2989f230a2645c68905c1320e11a85690479311e27a929e985f)) (q (ReplayFast.packedGroup 6 0x406e5bf829914bd0d5e1ab8a5c8f8b01b4116901b00da1f140458227203e14c42978611073246bc06980bca35f0fd4818c0a30179407e298939d1fe20a323e2c06d045a1f1480d47d994ba0a8c5e647c580da0e7c0368179045a40c43db808b044e06743e28ee30c1e024c29a85310e621cfc2bb831303421f6497a86730e2a12fc28f90ff051a290c0e3901922be0bfa3e2c22d0f89406e1cf8f0a9fe3034405e4f0ba35e407c1eb8f0a80db01b4298852f23964ff275acbc707fa2eaa3eec18d065501b603687dd02f13a867f882611e151f762d887dc9ab3197c52184a526e51f7680d8353280214c429787470e8a1cc4186927d060208e43ee821f1ab201ac033806f14ba07441d281930ae20dcc8a0865f14851f76106860f050e3ad41b98ea101ce29744e58a0b14864c7c33887d50fb93ad62bb83a5243e126419986789d5702f467ec0d11d691eb62c08cfd0f5a16626accd5901ce3404750ceab04c63a8277fc26f04c63bfa756ce4d1d59406ea0087b70c1e16c411c821527fe1eba665c75b03ae4d023d7d0ff26e912160eb93a680db12143d7848500da14c42978cca80db12842b485750a6214bc1d2822103c601b49e04eb78e721cc49fa482b8ce204649b047e3825e04b45c547d99dc60c4c97a83348a4f196498744858a4e15a42ba81790a5e0e941bd901b06a61f8c25684af093a12941108301281650343ec829914ba292c521812f0d0e12123eccb7d166e2dac5b1812d0d121216338848510521f623f1d01b06a615d42b483a506f615cc398822124fa0c041868eb70c1e0e14a06932114ba292c505812f0d0e121441587e3065a322c15b8a18a6430a645be8b77166e2dac073812d0d124f7c9884eb7868e14c429787470e8a1844771806d0932123c0e8828906663adc52b8a5d1396290c5058a5f03b24c8275bc357049a039c77282631d6d093632c824ca6431a246f5501b8aea15a41d285730a5e1edc110901b03ce502a80dc7b70c1e406c87f8a57145229743fd876123161fcc26d886b0972297c32c84eb261e290c24c8a4aa1ff0a8c5e384051755406e3db8ee30c1e14cc2978739094212a4036838f0032067c0cc91e50972135480d932105462ed487f8bce9dc7070c771828c86af0d5c611540d93960a6454352f786420b2297ad2f5038e4bda97ac7470e8a1cfc0e892f505fd4c865218a5f21ff1984903501ba0360a8c5218a5309ca297a80dcbb5178a13945e747af86a61eba631cbc7052e2dda3dbcc6314520a5c4fc45278ad215cc2ba8179054e0a6c110932121fe0d4c80d87b70a4e14bca05c3a5093a01b23dbc29b054e15a42b985750f6e149e4fd8527066627f2a01c7990fbe21aca0154098dae4baa3dbc60f0ad215cc2a686210c3e498c770912520921edc32f8059219901b630787470e8a0e3c034801700d9500e645814f05a21aa287fc179264208842b485730aea500c87f829b054e0a9439c87311456149c51685010e31500e0bc932105360a9c15285310a5e4c54665cccb27f94c8614d82a7054a14c4297830d095a4c5499093fda8121842990c2a5054e0a6c8e5931593da4a46513860f1fb7100c50f4eaf856e322a293c5df0cb2149c772904b193e4422665c20904423aba42cc6210c3e3f6a3e5c1190cbe3f7430e8fde8ce3046432f82d88a4f177c32c912482f31cc4293940302f2332c2d88091012608dc4f18a750f96075414e8ad30ce22cb43ad932110b119c6398873f0ce21b42665c5b1047d05e6a0185270e6205e40398ccb24ef49f4180830d14ea2b84596812d0bee49dc0a8931102322c9c5898333065a2cbc57584970e9e1b5c9758b1aa4ef1a243ca879b0fb621bc17082b715d60cbc5978d298e9e19643544ccb95f6332c596822700e634a40b98a749a531d6c39c87310e7e075c1a687f30f321f5c0a98155025204b457082ff056a046416a8b130ca6196498a4ccb84660c4453a86711f4d1f161cf940485030c7c17f4179a806149c140817906a61b3c59687af0aca278c9fe80e71d5905e61a983470e6249f4180830d047229d45708b2d041a4c7c3f087af15c204b419d85330a5e1d1c3a289e303aa05e4569821f018601ac03381d102ee064c0da8c8501c231020bccae106761ce413c860f05160a1c1568b0726e21f1428780c50f6a06d40bb832b15d60adc0bc900b19963f9216fc49d164d0a062d8852728062bec298852f0e8e17dc11c820d25222cb4a05830705be1844569821f050201ac03389e303d249dc0c9874085bf0c1c5708239041a2bec3a387390e8a0a2c14382df03a6076c4f19277032634a216fc68915f61d6c1a687f30fbe0b7c99c82b51a962baaa05c20d15f614c429785f7062608543088ad30502278ca04c0cf23754a4657d831114ea075c338857706e612b45898b2709d21d8494887fa8ce3194c3368671165e2c4c98481190fe61f5c16c534f81ce0ffc4ec47af8a6214bc9a7406d80da4a348b5828c84231ebc10854078f6620348be54058d8e15daa01c5b10a4e40c2a00c5b120614ffe25784ad06254fee4de82a114c54fde56182a113a540c630f862120614fae534829f14c54eae02d8c52a36b46d457e5341a63e4c869a0834ca36b0a7c56a50ff83de14c429791b5278143360738c529d5300b47544ee3864a02a49464edb864a096a293c7310a4e) (q (ReplayFast.packedGroup 6 0x183c036856d0ade158c11c93e924ee01b42b78563047208540aa8d5927fa4c5410687d928260a8ca0a8ccb095e272aa0ad2770c1e35649fe87af02a9504e6ac815527fa49dc036856f0ac608e4307856d281e50461d2849d243d503e87f8a28a62b282c1518b849eeb490c3514d5982aa49dc13c82a5054e4ff46ac84ad2629356603692770c1e15bc2b1823902aa4ff415282a7042a2804143856d0a5e4a143ab820d1ab2503c4e24f6f8f1e3dd23c9c7931edd4f967c7825f1ef10b8e11c9401047d055693b806d0ade158c11c8215041a08fc9fe93e513c62bec57081db02aa0c4453a812d01ce401c171815282ab278c57d81db0ade158c11c821515c2083411f8b2d0eb650041a687f30fbe4cac0aa5401842a0c4a9f2d27700da15bc2b182390c1e15b49f4927700da15bc2b18239042a4ff4a00856d0a5e4f6c9f282a90eae0a1c106860f1ab226f4a07c62122a94f9693b806d0ade158c11c856d27c9503625787cca7cb183c1d2921f093a4f929fed27700da183c2b78563047215b49f493fca817487c1d253fd8ade158c11c828b042a08fc9138312a7d30e94250921ea7cb2be42018af0a4ef49dc9f0c7b7268a278c8f8d1f115f54dc65348a63053e29d29b0d36105360a9453f5361953e0a5c543534f9dc60742036c53700da02448e5853700da024493bc5310a5e4ff2907c05b22f34784622516982020512899c4ef0df9449e2768b16a21f29cc1858af8a0930e143084fa7821607427a6d1270fe11d868998f3d1e6a0f2479b44558ec2401a155c5370a6a11520a6caf9053e2b4208ac02f1afe016c8bc406d80da0814398814d0b623e9c78d9049055608dc08a8287037246543db42ab84da09ac15582050b62372c78d90490a6215341138f110b02166442891511e9a09e43db832d04ad3d36135826d1cbe0e647a650498a6214bc11c823f050e1edc12c830126d93e9e036814d055608144f19049012629d40ea93e5053a2bec7d391d908162c9a7d3c09314ea01cc2d88301061a2b84596812d0d123e9c596865320f22c9c8e192daa0f31d6482ec15322c21aa2824c06d029a0aac4f185b1040a1cc411c823f041a41243078ad3053a2bec93e8301061a29d45708b2d03aa04b498f87e10f36039c0a9504980da053415593e113c50aae155826d04d616c483c42aba0ba16c4155913d0e6249f430791690b62089c30f83e70a9a41e401a82070f461dec310904907020f5c8878395220945a61f385b1040a14cc2a6852f047e08e4180821f001a00641c482c7074a0dcc8b48127101e3a143d58206a2d315c41b981271c9a1e3c67987928557187c298852f0c22417413c85b1068e153483c8035040e1e9c3e480e505554176102905d0b624d8283cc6211ec1312662487a2a0bb4d1430783ff0f8f2bc415489d8829b01b4299853127d241e40a6803f0f8e09b412f934f1a0202f419681a1003a0b2482e47c7829a01cc39881e5232a1cc493b414d8b621cc493e8347040a14cc2a6852f047e08e4180830d041a45a410f8279050e0a2c0a6826d04be0d4c0d0937120b9053653a89e315c22cb415681d5263e04b43e387e10f4a1e6c103802f0072053283cc06d27d214d483c8083241e41e4041803f0a6214bc9a786110e6249f43a38745017a079400e809d014646540e883f506020e140a2534f8e6200fc05e81e519fa089c8ca50798b620814297823f04720c048b4821f269e09b412f9078a2d31d1c3a2806700d607948b4507984720a1c3109078a7d3502c9f487b70c1e1cc40d3819d0a3e1ebaa05d3e90f6e183c15282a707fe287a9f4d40b27d24d1401f85b1017a33f4113913ca817502c9f4c9e327d22beaa05c5b1268a4d3e307861f0c424d3c770520f807e027c9074e5f8b06397aa02c1a70971500656c82a913a50b8e3ca871d0fb60b8a97bc10b25ed4fd63e387a5040d4f7e3fc87faa783042421d505d9f1a0b3482e53b38d9e50129cec1a725b539361028e4d1d3e0b347625373905a130a0d5c039040d05562518b1a82a305540d58150a6c318846e553418d8e4c862528678a35f0adc82e4ff190ee1bd2719ce3305a60b3483d8de521a138ce7ef8f8d059e12fc18f8fac9ab30e942518179a43e01a4146406d80da32240bc41158a6214bc39f8063050e38cc08a821e99131cc40304179991202440bc8ff100da32246ac87c50f6e0a1c2d882369ab302442b485730f6e183c39f87310da23eac89e87d90cbe356415190ff094a2ed26accd59146d3fc6644809102f201b46448ff10b6246ba97ac2a5054e2882942c2a5054e28aa8d7c7b7046e0a1c809901f84c63f9a7f8c09104461edc01f8ff1007e46941464eff8fb64caa750c75b200d322603681790a6214bc398873f19123a848ca81b919063bfc2b487c5050e38cc12c831f002e0bec10f4eff990608fc80f8efea0472df414c8a5ca03f14c429787470e7e0a1c719831f2766096277fceff1e7a09848334fab9e7e09bc8764eff84de098c78b4ea181de1edc641860f050e1f142ba8569074a487c24e913d0f5d3226036873100c201b40bc85b119111ede3db82a5054e0a6c4f64c89847e15d464183a50ae614cc298852f227a322430887b707e246ea644c7390e6208546448faa8f8b3bfc750406d80da0e8c03680910f89401e0eb92849edf408c7b782d1200d) (ReplayFast.packedGroup 6 0x516451d806d0c06181429888450b5a18b42ec856b0ade15b4a3d829717920244a2580ef1766340432b811903424f92a3dcb4916f2075c43687f110c644cc5b0944b812208e4a3d83a4908b0e2ca2c8a3b00da180c0ec85ad0c5a17642b7856d108a0a5c2768753012208e41d2921f247e126441e88630ea6512ca368bb6908b181427681d90ea648fc41e884510c61fe4a259309169951ee24c921ea8f3464c1d2547781e6032c2bc547590d6218c78b54738bc650cc5acc3fd16b151c66808ff2a8df2a1414b8a9ca8db13bc33086fc9e2f196478b546b8cb250f2a2cca3b00da180ca2c85ad28d318b42b7856d28230244a08546589ce13b458f5459a8b228ec03686030b5651042b7856d01220e9411c921f09422c241fe8b28871701b451d94410ada15bc2d586050a5e1cc49ee809106020e942bc838b23253d363a793090cb23d32a2cca3b00da180c30287310b5651042ec856f0ada02441d29411047e08e4037921f0af21264180945928ca519e53583fd14e55196a198b1126121fc4a31c863226550ce32c9432a8b301b43018af9289f0ff457854418b5618b2a1ec74f09da07648bbd1e70e4645daa19c74f09da07649614f1b8232054251dd441287a01b43028f1b286628ec14b84ad13f528eea208f1b286628ec2568a2aa88350f478d806d0b5a1814a279459052e51044fe5459a89e3c6c03685ad14765104516544fa87a01b43028a3b1e36513ca19874f00da16b4302862d0bb251640eb8297069a1fc44319133094a27c2899c74f0cae44caa2cc06d0c5a15ac30185330a62287c32c8c47094a127451283b514425164511543d9e3601b42d6943d2882279aa1ecf1b00da181451d944f13ae50cc2d6943ca8b310d41d48415222d5046a088238a87b1d5498487f110c650f425689e4a87b196431685d90dfa136c94f4f1b80da28eca1e82a3053251623e2cf1b0f895166302860308022d0aa1ed45900da1814301829d2879516651d806d0c061004578544fa8b626f26f5c1d91bd6195c3918d94a86750cc51d806d0c061814a27945f28c20a5ca2c546187fa287aa2fca2728bb0a5c4fb545b937e0a5c4e2544f8c06515aa21c405168550ce51d806d0c061814a28829908162ccaa18c4fb24b150a6578829d159129a656b829d15fd298e531829d14d12cce57c829d15a128ee03685ad166618b42ec856b0ade17a4a218a3b260e4b6c0d39429139a279453084a5148a069408c8661286150a60d384db2852513c4e784a5148e0694a19544f8e9e196437e887d10d61aa49878689140f1274503542993ce274c3a786590d12513a51dc60325be180c39881e5232a0c0451d874f0cb250a451a8a030d12271c0ec9176a853143c1fe9429141151664f783fd13ed28ee51d83fd14b5515e4ec83fd13c146be12191aea8ab4de4354543f863e095a59dc68926852ccea1f829900da16b430186050c5a15ac2f4941928a24c1c599840116b12cce302860328a217dc1968c4708022d6c5998b3b16a61d3c34494538a164e5aa28c40b08022d52a27c6fd0237046c43e544d966a0adc59e544b8eb2178c32c84ed0df950fea1f806d0b5a180c07380e50c5a15aca0c840b289a512c2008a6aa89701b42d6862d0bd215b42b5833d0c06512c30187310bee0cb40f281a7232a4b6c1809446a89b1004584544ba896506c32c865f094a2c5aa25ce931e963cfc1138f13077e09ec7aa86331e3938d69a18e34a88b1f6ca225449803a006406d54479656394e3a78b0515d22b7c28786d7056e04b472954458fca0b7413d8318a88716b4a0c856b0c5951062f4862ca87f01b43018605287b1004564543b82860bfa961d2c3252d05563448154a873211c3c254378262120aa1accfd251950ce32f811928633de41358efca85f1a2419d85f7065a0ccc5cf8c1f056e1b5c3a7872b8e56322aa16c33306ad50ae0398238a8531a24a13c5f7065a0ccc50b8a5b0dae4d0c32c8ff082ab1b5c9a18ff080db01b493b8154a72f0cec9cb4f6f881e3dbaa12c73100c30c040305423a0462cb2a10c40b13c5507ea0f8b26a55b0c1436850099fe609847864fe7a55a278a7b7c40313b11e3e3c78f6f201240ca756c05b26a233ae67580769c9b39347564eaf9fce0a6459b8eaf167d3f9e5058a191d5f04b47574f178dea1c8c3544f059fce3c1412f8f169fcf09ac1308fe6a83f295c14c8b76a83b0984783500985a20b4c804541b8cb22caaa0cc7310e7e0c3436853d5a7aa505e14d82a713f54fde9fb941585360a9c4f4540fa81e0a9c1508ad0a81f27dc14d89e0a7d3501c72f5277866617c222ac75309d648fa0aad27702aa4fa4048809308aa4d164e582a3153d11569f4815501221edc307927700e601b42b1856b0e621cfc9a286d10612128425687e3281e0a8c22a8a56a68b4fa40aa80910f6e183c93b80730fb24d141519415093a3a840978a4aa82b02443d75345a4ee4fa40aa809100da4d1487fca290f6e183c87f5413882a120a3f3c7e706314fa693b815500da2bec04889e3053a2b4c04889e327d24d1459353fd895a2cb29f4c60f255945c68b88152a4ef49dc0369345a4b617c298ac49d15e94a463db9344a4ef4c5415282a724ee4a443db5315a4ee4d1430787c7262a100c20b531595f2103c4eb5277812205526acc4d709a206248f24155a4ee))))) (q (q (q (ReplayFast.packedGroup 6 0x448c7408b0295cf01840a6873127ba4ca41a385f706660cb40bb927d221e29945368a7914ee299c284875d06761a2432f86d71d3105360a684ad15cd2b265648af095cf105ca51814d2652018256dc7470e8a03ac05d81930172456a40fc1d9023213ac91a414d80c2184c20b814d0a76150430880cf103e07bc964481f882e207ca514acf8e721cc4281866b0e31207e030841703da053429d86130a8249ec308472b834e03c20a6c4170e5610240a6925b082e1cac204814d094a105c39591b5103e2b6c204814d29161774036861309761a2419d87570bee19d4345865709de5034740912310ce212c27a86d5159e0a7c57b4adb95860a7c56c472b86662b6c40f8ae30e5617dc598875123ee2b6c03686771662184c9fb881f15c62c5433081191bc219fc1968aed26160adc8684adb8e56207c0368333065a19dc252875716b62b6c09686890d521d5c43388690fb6218c64582b715de2b9c2ee946c95b701b430993f715b62b9408c84ef0bba37840d291229bc3187c7ef472b903e105c03687390bee3784199832d0cee0b143958ad516522b8c5988aed0eba04b436b82b725d6511458e887718522c8c270861f25f91cae1968333082e17dc3ab84090e554fde2e285ec9bc3207c20b806d0bee0ccc1968675058a37846cacb29162a2cc457686610dae36526f0c7571c6a1cae5688ae915be2caca0d833d056e1b5c09686891bc21caa71ac1d91c6a2c5c9f18ae49c6b142432c8deb15b638d4573481f903e12949fb4ac9853e2b229fbc41727ee528e204814ca93707fc10182f8a7f7173c6804af58cb245da40fc4170e724fec9fb91b50d16526c57a4457a64a115c40f8824a9431b5c43b86f6a93f20bc440549d828e1464259549b8eae046432f930f270221bc0eb81d910522be49928413082a2bdc27a8bd295eb2b3414f8af4a92b4cb40e8548b95fe0a7c56b53fb882e10249fb849d02994fde03089d98e6205da345cacb053e2bca25dc5c50bdd05de18093dc80c352542549495082e1cc4309929124fa4fec2fb93d50eae5274a0789d90a120764a4d948b0d0e04bc03093f706761a2c4268621081e20fc8aa901713a248fc437827d09b606d40bb84bb231e277aa4ec4a52929522e56682a113b9276620b806d281e100c207948b13b114a63058528a9371264a4ac4170c264a449699494a933453c11f548b8c16181ca455495882e52543988613252249f49fd93d50eae526c8ec830127ee04b43449498a937105c3988613252249f49fd841727aa5254a07875703b201849f193f680c3105c398861300c24a42a4acacb0542276a20bd1bb082d129e2538b26a7c704b43449496882f181420b93e313c550363a786570d514f8e302841727c53bfe7f38b2695bb050c77f8c7c882f105c2568adca7f307c498b53db88522f4a9e5c42f17a547de196849715da502458e4add882e49c456e4eb7a66a3ada651c0cd0e8e1d1408081a119464602581c5f7065a13d4533939714e12b7620b8add281a183c398927d14d6101c4de4add882e2b741a382a927b647dc4ee8b030d0e04bc0eb875f292d2b768fb8add27b62bd4343812f13ae07543ab8417292e2c0e25293f895bb105c302860f00da1ce4398873f10a647640f8930d27961d5ca4a86210a3e12946668add202e21bc43388290fb6322c15a865108264c944ee840716055266a4c81d5292d526634481190cbe1aa4434832d0faa15ec4ea468b90d61a2c329930e95bb4c344e98add15b607543439496a92b1d5c98686090c1a522c0ea94950d12525c25286aea92f046432f9454a92b239c47491d4a3ef127420b4eff8c9e0bfa038c21700e124261b4836511f631f447447c79dfe219a20bc7c712122be48dd8416857b024410a814323ee0bfc15e84bf01dd524e10a830904791f1e48487c72377033404891baa7bf4f7c43847c78c1e1f1aa48c239291f471c077548d84060da4327854a8f8f100c3e352d383ca4c5a429c30125a6085442949098c1e2424582840724f22782484c403081e49e44ec48f3920e24242a548f191e223cc2a548f591fe24042a546af91ea23dc2a5468b8d1604c439c873f104e1f7c3574b9989522cb238ec20103fe47da357c4831732104c15a86508d571abc38e86aaa917225c44a854aa9131a1c35654878c0a1824a42c06d0bdd520e4f2829d15a92cce59989e0a903517c14c8b48a8ff06140d4547d8dae195c37b4a3b826e06940ba457981b607421c5c519147501b6036838b012616b42bc823f288315bc3164579812616b4183862d0b5a1814398856f0ada08e42bc806f07491c6e15b868905aa1c6c3e981af28811c6e16a87d30faa1f94434831b0e361a9aa3dc2b70fcd3fc636b93430bc63fc2a20c7db191538d63448e34a823023c0774b5b8cbe4e0a51dc40b28ad2116052825887170e2c4228a3b00da180c30285ab288215bc2b685e9282251ec5ad8297175f2ebc1fe8bca96b72d6c1fe8b7aa8f72cac1fe8b0aa8e34f74180947aa8df13640e08494a8d304bc80354598cb219845b2484580da16ac4224b3b967621da54cd4712281211651d806d108a180ca344845a8b201b43018605108a0e2ca37947d052e0ff454c547d87fa2a02a3dc0912815211651d806d0c0621142d4862d0ade15b45e4540b83c651da5e4c0910942502c11c48458716) (ReplayFast.packedGroup 6 0x1a240969079262219643ca8bed0fb6212c3c1832f05c20c5c5cb44198a321814307926300c20a9c152860f1fb60184153883d0c1e106420189c688331d7415386050c1e23fc31084030832280c097901710ce1f6c1968c8b056e284a47fc49903b21d74153860f080628bc9f18a02907b214c3078061107a181403085190c1e1eba462c4bb159d20f615282a71fb51f3e3e788b70546258a3e7c2a5054e228a20bc403114d0e2e1c58965054622ea1c5c2a5054e22920cdc1d90ea613ac91f883d10c620fc3eb81190cc24a5c13682d880c31f3c036819b00c223141c5841703364b4c2568b32871701b40cd80610716231630185b5012218b407792c5238e2f221c5c38b00c11f3e254819a80c31f3c04881e324ca01840cd84ad11172c9c1fe8b068f9f01840cd841713c64b4c8f84635a38e51da0cdc6350956066c2578634857f07fc0fe8234833718d444588c50c0217fc20b806d14d623fc48088f516661f3c04681e10e8e1d1439f8137060e0bec8f6813f057e04840cd949494d7222c53587cf071529be2ff806d196d29ae445863500da0c1c1c58a67811a2bbc2db823e918b222c99e8634911718d40308731164e49f471a8afa8c6b18d4252888b00c229d42ff8635082e01b44628af1161123164458a6d00c229d43018a6b00da231c462921314ee18d439c8333065a29e45ad8a6709de1d3c36b86f710fa21fc43587ed261e130c5378a7114d313d49e5488b8c6a129420b888b00c22cb403685ff0c6a29a45788b0294d3222c58a8061165a105c56a863506660cb45988aed0cc21b5c08c8a69260e2b8a534c12d0af60adca2287d2911718d42528635111629a403685ff15e34cdc28085f315ed222e20b8af10c6a496c47c8b5b111632240ea8b1c99132b7c4eb4b1d8e9e046456f938126292bde0d3862d074603ba578c63514d201b42ff8333196d29a6030873114d22bec5898adf15d3496c5974ae78a7615043084adf83ae1d6c43684ef16161fc4391886323b929a658991d906660cb45978b5b15d61d3c36b811914d213bc8ee887d0fae15ec0bb8ae094d3278c18081d50d5e2b82532c50f09861b64a4f48e5853a239247ccaf315960a744ed488b94d2279a357c12d0d12515231ac061163a01840368635165a02fc591463595e2018403686350d5e2c9c57c88ff1202180c3ad81d724262c14445866b06620d3457487f70fde1fb43f284c5163e10a46ae44c5875205f436c918911f21312445cb1111fe24049098af903ae1d6c32f811927022c646448a650c86222c9f18ade911731f41cb888a94cb180c5828b1f07522c4427185ff076a3f440d2911a91f3104c15a8a3291e313dc8c746af8c6a2bc45328af71ca61abc3e7c41700da1cc42db8091291e502a357ca6515e218d457b8e530c02180c2ff806d0d5e23c433587ce91e3140c30181e300da1d1c39c87450e7e12e43138d5b11e2024407780f30176471c11c944b05ca0d8c5199213085a4cb2357caf10c6a2bdc7298ae70d5d222e389862c8d5f299431a8af115ee394c03686af0a92151c0f187390e7e462c26d85b7012212e407780f301764b1499683a5057e12cc24386508d5f18042ff875903b21d1c39c87450e7e1abc32f8119270223ec909888b040650ec47c48fb86d20d9463e88fa9ca701840368903120a12ec71a8acf07fa14a45834e3596263786274918a95ef018457b8afa991310bc6ae4af78c06513a478c06d0e8e1ce43a2873f0972189c048948f047d1f3e1fe88f08c6b2bc4030806d15ee2c9c57c875b165618d46448ade8c6b2cac57c93090fe2218c3f9886b28361d6c39c863516164c3c3918b1923ba30a4a32463585b62cac57c93090fe621ac3eb8799283623fc48092130c6a075c58886ab023219c416b814f02a235fc19a812b0f460c543e782b899131a245854af780c201b457b8b238bfe32da578caf100c22c7653a860328cd2bc66448af106662cc2578cc8916522bc4571812d103e2c543a981d9082e2b5439c85f7065a2bb415b86d725d6511458e883b185248fc2708b22903f1d4c40f4c8980c2105c6448b2715e20ccc568833d0c062cac2fb832d1ca536560e380f299132994030841700da322439880910b6e03bc8e39470996f17cc9334c8986662bdea358b2e95e31cc40bb8a6580c2105c5328b3315e22bda585d3090cb232da578ca6515e12c2653189bc9607520c57e4af793c60e2e301838a95e3105c599806123e2180c202942894cb29944f28061165a180c5848405165129965328c89082e2b4419e8061164e180c53985f706020ccc196944694cb3224578832d06661d6428487390bee2bdc53c8a6706021b5c53292eb0d1229bc9cb8c2914e12bde199946b00c2279c5978603080a2c2a578c333065a2bc46ca8a7695e31cc40f29195065a0ccc03084170bee2bc45938ad114e62cac301833d0602394a578caf1137a29b453c8a6703ba13ac36b865f23cd2bc63ac83011c692b9e3899266829b07649f1406195ce105c0a68061095e4faa577d1c7254a4a22573c4172946018657384a515ce01840a6873127ba4ca41a387390bee0ccc196817724fa443c5328a7714f2299c284875d0d121b5c9cb92eb14e230a45374ae780c2053439893290c2601b4573833327ee19e40bb927d14ca29b453c8a770d12197c3a884ef0bba)) (q (ReplayFast.packedGroup 6 0xaf619980f581ea037c15e871f05aa1cc40f6806d13b218d604885b70c6a03ba16ac0610532180c51a850f14b61d3c03085f70cb250945048689284e0cb41368a17056e4d0c3e982d481eb1c7c03082bd04fe037c0368731283e4fdc0bb8b8d065a280c1ab8b9f048603d46c7471f857a09fc06f806d16461c7a415c6590eb245da38fc75903b21424030806d0e6217dc9fb871f065a0d5c0bb946b17262e94344812d062e4e5ca4b883f1836300491f84f925960f648d7471f80c20a6419e87310bee297c0f2832d232a286418086d71d5e4abc50542bd86660af2170cf6704c63dda15ec0df04fe29bc5bb946b16fd09fe13f925b01be0af4030829b054a0b8215ec33304ff037c13f80610536184c03687390e6217dc9fb82bd23c62e040bb85df0ea22ce438f8b790f9e17dc1968497168250245b647cf81be2e04030806d28b219e43e7471f82ee2ce40968b81103e2d943a8832d16821b5c9758b6d18522dcc38f905325e10af606f873104fe0af43ecc1ef0122490428f47cf865a0d5c1c5d07b04be098481a91c71ec90d5e2e78256857b037c030829b054a0af4170c40916910af6398827f0eae018414d840916f605dc59a8689025a196435488670fb60b84196944c84ff184c94893d50666018414d82a70c264a44204940f23b20c044f4812d0d121d5c4fe86590d5227f42ef873910ce21a43ed886305c2369437a82b5056e136c36a89eb13ea063419592590b9e4b1a06fc0610c0a037c13f82bd06ae2a7c55b82a324e2272a1abc2bd04fe037c03082a5054e2a7493889c4857b0e2c938838b141a0d5c13f80df0c0a01b460e8bc70e3a18144d691d5118a1d6c0eb871d0c0a26b48ea86090e7e2fe43e78b8d057a4dac60447cf8eb6075c9f1438b941a0d5c13f80df0c0a01843ec8a1300c218143e7838b00da283c030860510560a8c0eb875b148612749b58a4a90570184302806d0f9e0e2c8ea86090c1e28a45da81d5097612745df812f140e09b44154a079756140425c86431aba2f141da8a0694272f1c1518a56941b28349388a0d0c0a0d5c13f80610fb2284c1518a5f03ae21b43f9886b143612945214a1b8eb6195c987849d1495284e50684a50c0a0d5c13f8bcf00c21f645068bb5142612745df4a13945207543a7936a941b0d5c13f80df0c0a307460f8bc70e9e075c1a687f30fe2218c07a886b0e9e3c5a1abca0d24e2283438e835700c20a9413f80df00da25848ea9487159e521c5068061054a09fc06f860f175203341ab86090e722ecc2f0809103c603ac8cc94311786138c1d481a7223128361ab8061054e0a9413f80df0c0a01b41c587cf144e2834507c4bb1d6d283613f8061054a0a9c302806d0f9e0e2c8ea80df144e183c50f83570c12288428094870972190c6ae8a25076a1784503c4e320491f2e9bc86ac86af0d5c03080df04fe0a94938860f0f2f0ffc5d4457ba81a518c434435780c20a9c152827f01be289c252827f00da18149fb8061054a0a9c51685df250a2884899887d0fae195c33c81190f2e0b6213fc0df0c0a0d5c2bd827f094a2ada13fc57b06ae037c13f84a5157115ee036873103ca46543e58a070c0a0ccc9fb83570c12018433c8a0f157a2afc1268a0d0bc615ea507c3330e6219e403681e5232a1f2c503860527ee0d5c304806104fe2b045548a0d0bbe19842bd427f80c20ccc3e5832d06ae037c30785f7237e09fa2bdd03504be09ac7198f6484ff1d5c550827f15762a5428788530bbe1b5c2bd8a8e8f970d5c06f806d0f960cb419986050c1e1ce42fb88d911ae2af45518ab7157e2a5c8ea850f0e9e1b5c4298a910d124e5c9758ab514d22aba3e5c32d06660d5c30780610bee0a9c4e689c7139e270c42987570a1e177c32c86d7138215ee59d86f486af0d1c06f86050af61f2c60e8333237e0d5a503d1c7045a46023e5c57b01be1f2c8df8a06941b07946514a078e3a03340f2832d066617dc4d88c211742214c3a886d7171e4bac605809115b51f2e036860506664fdc1968061054e17dc52c8a611436214c2ef87510dae283497582b7149a125c52286790232198486892ed1fbd15ee06f87cb140e46fc06f87cb140e181430785f70af51e5e030826d04d63f7c0d08f648af70cb419984a510a609342bd81190d5f290c2008bd68af712743f18a0f0af6075450c8a5f14961b5c3a792ea8af7053c35787970e9e1f542bd8ba4941f282c5c98b8b03aa1d3c9c04a078c0a183c5f2850f1406214c5c64a03825a50ba4ffc26d04d63bea3e5d27910a6018415380df0c0a183c03685f70f96165c199832d14064fdc25286790eae27fc344812d202e219c3ed82e10d12281c15b8a1c8f9718140308853054e037c307806d0bee0ccc19693f71406129415389ff0d120a9c33c8a07148e287432f87cb0bc20adc97690d0940f1d5c2ef86591d021aa443388692686218ca368a1493ff1d5c50789ff0bbe196436b86f510fa21ac9878a0694070ccc3ab8a351412296c28786890bbe509a480d1c7047123fe0978ea0907b4c7498d478384da097c7c640dfa376037a20cc4f927b5037e30280610832037c3ec83472859037e20c85190c0a183c03087af0832181430780df26fd0c5e09686892805037e20c883d0c0a183c06f84051545037e0ee87590a12181430785f7080a039c06f8b870676) (q (ReplayFast.packedGroup 6 0x29665338a6913e5295e52c8a5694cf299c150829d177d296652c82a914d5299e5a382a916d5295e5338a5694d3288c14f8a4a94b32f1c14e8b76937f26fc52c8bcd053a2df252cd12b23d526fe52c8a5c8f4329a43d089c5053e26fa535c2a1169129a654f89cb053a2a1a533c9f7053e289a52cd12b1455293639c873f28dd28763a78bca943715ac2f54a0f8e8e1d140838fa6941b0bec11382fe940f117426a4a03a31e46424fcc58b071d27d61e58fc693df3ddc168900a93d3188430f8ee093b3191416349cd819e0fd24e1c7590eb62f1a442c2cf1f591f9e3ad93a68fb3016c44244858eb612123cbc06b02a91bf60dc939e89fb14bc27e4635837236522c2c5850b1a08e2308ceb508121e5a27ec5310c2105563a387390e8a1cc40aa438b8b9a0ee218cc64523910b7604f809d03a10b563a38745050e0a249a742bd8e8e1d141ab884522d509fe006800f01b509f60858321058506d62e7825881eb0e94251838e81bf02a40e84085810a12bc03080df0e62021493e80f50f6e183c0da82a50f5d06d603080df0e62021493e80f50f6e183c0da82a7143e100c51341b580c2037c398808524fa43fc07ac085095e03d20aad1ef043d03d6042815500c203d4152808501be1cc493e8c6300c20a9414b80df010a0234836891a81eb021407a8155819a498207ac0f5010a0234398927d169241b4398808524fa2d0c04280df0e6249f42018b4a81eb0214046906d010a037c030829b04f201b407a8611095617142e785410e62021493e80df179a01840368bb50cf6197c1c5826f04c609b478e91c71fe503d604685850b1a524206fc085095e021407a86050c061cc493e806102aa037c0da82a307fa27ba0dac6050c061cc493e944313d9055630286030e6249f40308299052e5184a2f40f5810a01b453380850c0a07a4398806d060e18d206fc9f705465202042c06101be03d404281b50e620b549b0817702aa0ccc030936100da4fdc13f8a8b14f61a2413e427f80c24d8414d8a91157e1a2432c874f0bc6046c37a86d7065a2a5a13ec74f0cb21cc40f693dd00c201b427e851f09b63334694886910c61bf4131826d1fe6173c54c415580c203d406f808526c206d41998154836b2af414d8a8882ab1cc416a806101ea037c042936102ee17dc19681b5150e2a2c5428a7d14f61d5c32c85df0a1205520dac33d05362a4455b8abf152e1a2415b85090eb2090c36b87e6833706dc96040f584fe021407a833300c20af414b819b05aa078c93d8eb48337496c07ac08500c20af414b827f05aa1cc407a8bcf179a47cc0cd84a5287a2f1a0cdcbcf179a2ed46f587d9178d03d604282bd067a09fc16a80610e721cc42fb8177065a066c4e180f5183a308c5c88ba30a1207643a986d7025a0adc12192eb0632303c3f487eb18521f7c60c82dd02fa09f40da419b810a09fc03089c301ea3074611819b17fd270e39887d905a920ae2ff85f2810b29bc16a882b0666078c301806d012216dc04280ef01e608e411f944b0176070c0e381ff226e0d8c9969213023e10b4088482b94de0b544e1833300da02442db808501de18b411c823f258a07fc89b83a509660d9441549c192c20ff44aa482b890e1c4c5194085a29e471c04280ee8f9f1c5c93344c583b220aa15ec27f01be018403684c509760af419987cf24b6318a3e7c927124a1f3c5b18acf0a52246e1fe8b568f9f0ccc6f08b4a857b037c262827f00da12ec5be806116fe1d3c2f187cf057a0cb41ab8b3f0dae19641c586f50cf221f424b886b261e2daa3e7c5e31696075c43687f70fe22104431913316c619c42528c628ce31d3c276923e898b1314199867105aa13142ff860301be01840368b810be6178c3e7947316f21efe27f93368ce3131419982d5098a0af439893dd266e037c2ff806100da17cc0f687bf09fa069c3e244fd845a523a262c2d501be29bc26284fd13862de227ec60316b11316537860305aa037c036873913821d6c0eb891b069a19c43fb87ef09fa1fb43f2892116aa248c90984190cd62dc426289cc8ce3075c3ad834d0fe61fbc3f289c316c221ac3eb879900c2046432f8671029e1aa412f81af0e460c744e6c3311679246e4e0806d139a180c39c918b07fa137c48c891b16a6106490949cd9382180c8c583fd09d22d424e0c9c11692270e28093369383180c1fe8b4289fb13f499b48c58ca61aaa16ac0df00c20b543e98333118a0b5403082990536272c4e680df0fa6273c3a78603138e143c19e85f7065a270ca1286d704862704344947a918b037c16a80610fa62a244df82a7150e23145428333260e29ec34486031502143c2fb8a8b0e9e19641968ff114f923164df8061054e2a1c301840515011f4ea2d8299054629fa16ac0df04fe1f4c46282d514de508a462c06114de1eda3e9c0df00c20ccc3db87d3118a0a8c92d94810c060a8ca2148c58fa6018406f83330f6e180c4f7925b07fa517a3e9c06101be0ccc14c82970fa6496c51347d380c20a5c14c87b70c06518238fc71f13f60a8c5a6471f85320a5c51542d580da2c8c16a438b80c201b41c542d5857a4764180806105aa0a6413f80df14be282c3448d2910ce0cb43ed8eae85ab17dc06f82bd05aa09fc5378b7f13f22cdc3a781d50d1204b4a4b8b63065a125c59f940916d50b5615e830123b1) (ReplayFast.packedGroup 6 0xefc6954e4f89b614c41ea83bf197d38de642856f07aa32e2655c41d07ae0efc2a6803d1a0a14c465581a305a638da655c54d007a341429985311952329465584c7003a116421d4e3799d24d946774e1f88a6116469e4d47898e0efc7214c7998f2107269ec50b0a1a14245f7849d17ed119623291f49a0b111c69e4c7998f2113422383d507ae0efc6824c798a9a0f5c1e983d5077e31e46828d3d86e247fc20d4d058a6232fc2b18cb31cce390c9b28e58997f39ac65c8e4926ca396a20dc50b0a1a18e420d4c79807a31e42b185691a8131e601e8d3d0ade0f5473b44618146009a20ed0531a0a142c28684611c3e00ec1eb83d307aa0efc65f8e711d02393c2e493651cc203ec224841d0efe20041b885612692351a230c39d073e31e473e90531a0a1184730839120da38dc407880b205e016c3c6877f20f610fc91d804b197e43d60719032a05f15342ba856d1a8e40bc740446188c214c42b68e8107ba0f641e18cbf1ce24d94727446188c232fc0258b8088c30f741e283db1d02393c73885c908c232ac007923aa1cb172465550d78a1e14349b3507b8a16143407d841ca0db14341cf839118f24d4471b5053a0a641b465f50798f5635fa829d0531c3e0f741ed8e81277239c2836d0531c3e068c73883d91d0211d49ec505387ae0f4c65f81a31ce1204e20888130f4d412610f853b058940ce0158076a05f203c3bd87ab10a235fc2f08c44900f014440347b983f21ee26b7c56b1add36361ab8d8d22b140a60f6927aa04b199c3368528a01318145f650058ee2492c8ba914524b6373269fc0ad1a7d16a62d4859f0a953fc639883f89fc71dc4301851f03760fe27edc06d22893f5e804826b04be3c72649c01119253f4e009801f01793f16896821e9f5b150c29a85f29f4b3eb416982cf1f493ede1b4842724391bee19386fa9f5b3db416890049db33b641474fa78c920b127a9c5330d3d3d0e7a189930cbe26ea7a1c6610cb22642770cfd71f8e0f1c7e7464b8c663b841dc46478c96191c3a54f3d889a114c7b94f17a2ae311278acd450c663b8606882909dbb1dcc9404ed981a2096a75bcfc9059a4302156d3f505591d26180869e8c7f190431f874a8d8b1b143a44eb583b62a5e3ad8a97069d3ac6370832a9d5f1b5427286f29d33047c092921c9ca7076c151834e8d1b1a3c346854a9c6b1dc43184e33825e1a1c3ad834f0fe61e64413886b0d464c9422586a89bd7490c9274dcf8ec61c62545cee705a23c0a43ac01f07750e6e3b288750e961b7c8c8407d8c061d940f1839a80f701f4000807a95132a2c5444da58b1e1d2a6cac121023a0d1490e81d103024a4a6add33f004e48740318292852b07fc14a4071810201c25e6c13702e9290e5218bcd05520a8c5894a439486288265bca5d05462cb2521ca43054a276a5e6caf325ea2ed257ecafd250a2f325c3cb87213642d42298f9a9947113c84c4c89a13642b42248f9a98431d549c79308983b171c2f64c198e721cb4315485f8e721cb42d1862a8b5b1d7c42f87f90695168e2d185ad23412fb62da8bc98ed618c25e2c05b0c3a153c8bc4bab820e373a443c4dd110d2df63e28b7c96ff173c5bf45598bb2156250ec7591439270e3ab89c295bb1a7456e44198dc610625d2c6df28612e8e1ee83c31e6d2e3e5c783d507ba0f0c7a04ba197420f541ee8f34974343741eb8f3c971b183c1b38b8d07152e7e1e190d4972f0f4c1e0909696fb3f8c5be8f1504ca3cb25c9c99d134a10544c74b918b9a0ed25c7cb8f078a0f5c87a4b8f9e920efc7a94b8d803e47525c5c5630bdd0d260a9924306912d362258f42961f2d345879200970f2e1c7d0844d1f292e1e228844f2141219637e82fc8f73170c3dc88649703116c91d4b7f8b1a476a5becfe304ce3c525b9c48702212dc622684411db92db62b684ba96d740a47b9844b205d2c065898b1108062c025adc27b193d2d662ae903296ab3ec47df84471f6d2d4e2aa9124969f0efc1ea8ed88f031e04229844921c91e0686f844b21ad026e02e81f701361e025a6d2010896114c84c4b4b9d823a8c1338eb0836b0a1c0da4a8584062a1253ec64f14f92d1e01c8e9c8ab315648d84b438f8a01825a0c3c307aa425a59ed04f04ce3fe259dcf3d078a438a59cc109086d2cd60ef81d711a52c8e3a3874527812c767e984471f892c3e8bd8f98847707fc0fe823a8c471d7c3114b09960e12ca08bc56b022d2c1e2c5904895ef11b49f64af19d9a038479f4ae395c621b2577c09304792a3e0e081c7015e452218dcc8b035e0c6a53dca8f055229ea43dc65709d6479a086d1d3021a21ec1f283e121e92bb6245814495c72c3c6944adba2be31f2567c05d04252b061c28494957b13d492c4a1d8eb6287255dc4e314c92ae611f82eb04712ad62008be4955f188430f912495432b9c27e867a953319643a781db10da2a5e587930e8b0b08e42c2879695174ddc5458bb4952b219c6944a91a7d2412a547ca7b053a2dfa545c29d16c52a265108a43053e27c2219c093047110b621684330965299e5338a2c950f10245144a85941e009a540c23f046e020410f47978e8e1d143cb922b043d29fe1d1823494fb043c21d4a7b979e0a845a74a778d121f9a538c6590cbe291a537c4ff253d29ae3ad8757145129a645b829f1145299e4fe829f14bd)))) (q (q (ReplayFast.packedGroup 6 0x91c263837908a6111c67781a307ae32a21bcc379082200a41cd824706ce141c284898b07aa0f5c26584c9102639da265c1a7184913262088367073614244c5824707aa0de426385070992204c72d44c986ce0e6c12383d707aa132426581a71971132e20e841b1032218431c84110a12262c40b855d0a0e189c2f58bf90dde1c2c20686650e96290468286a1010a02440188c4c86f3107420880290736091c26484c706ce143c28385090772466400f83d507ae32e46598c251952205c22386270bd613dc2798bd4848f12742ce843f098e091c1bc841d082200a4263859d0caa0e6c1b383b30995195623d839d1cb2112c67d44cb870a00a4208841d0a1e142c2868e171c1a38041d186390896316466f805b06fe203c405878d0efe108c07e8dc50406205c24a813d008e43d464e437987360d9c01484110a1e14241dc919912ee2f94007840d06f228d470b83a3072e205c37e8494848f167421f84c9073600a4208841d0946128440d843f0996132426383670e421434284838518fa2eb48d981c7092a1a5434c91fb0a96004c0f98203135e223c469892112760de4195865b0caa45546bd8e01129a083c8be82470f3d206e01484110772003c1bc8e17185a0d9c28785070a1246644bb8c9d102e206a2cec4c7093a12642ce481b87ba189c70d48178b0e1a542a5459d8942143c2848bd5005210740d681b30e422fec2518385154a31f45c4901710de219c3cd87db029e0b44645439b8736131c1d8859d093a143c284849917a9167624e84a1083a143c2848be70cae35745f4458f8eca18ba1cdc5c9073612640148e77073a386c20e849d0a1614245fb83d708a6398465c439b8736127428585090bc22c7a1cdc39b07aa0f741ce8caa873700a424e85cd0b92142c2848c150c521d94282846d07aa385a014c02907aa0e6c2ce8029073610442c783a787b20f741d3923a8b1f0e6c0148411083a10fc1ec83dd106e0e9e0258cac873700a420e83d508220f74655846d08f644a49f6881680a3142c28685091c6e2fba014c39b00520e9a022c5c90a9500a6208841d008a10fc91d93ed258a4f649a380290722205c2c7844b08a2014240bc81718fd0146022843f082248ec00793d9258a4fb4028841c8b1f143461d8ce301c63ab2028cb9d078a0b4c67a8cef21ca33a2022c411083a163c41b800f0052012c027804500a20e4440d841b157a435c407878d173a0b4c63f8c3b01c6016c03b4b9d990a34c469b83c521ca34aa55ece2b1942389c1e290e51c45206e40d880921ae338c1698d24906f48ec1c8846d08b638ac72a90d71c82106a2c7c41d0822143c285850d0a12136c2c7923b0722129423a845b09322f6c6018bad07b64cbc5ce88370836206c40490d719c6328416993491a4920de286850916d232a43dd8d8504862c6240bc2d31909163e028804f009610742c783db18fd163e16983db19090e9e1cd8411083a0e9c73588170b1e206c40490d718f1205e21f84512476013c67f458f8822107420d8e5b08b648ec025846587b632e21d3c39b082211b49f69129268e350468f8cb901c631ca1cdc81707ae205c1cd841d0aa20e9c2238d05083600c440d8c731012435c1cc8e30874f0e9c1df8e48874f0f4c1d38e5b1cd632fc263854108ca387c67f439b883a10441eb83d3077e2af41cd81a71c790e6e2a8850706ce17249b491990bde17cc3018765106e004c0148049008e34143c8839b1026301c9b286471a6e152c2c78d86980f14342848e5519de13cc27b845317e12af66528dd9195920de051919900fa02f240bc4111c36205c64e83c507b6381c6ec8e10902f165c2088817106e17bc2f98765230a143c285850923322e945f148378b92381c1e081a71c21205e208841d0a16143440b85c70b92496c55e84a51a7a12742568c070cae3012419c49d071d205e92d85f2902717bc2f986030eca1b7c3a586951acd13c629c85ee882313c420e88370aea205c4198411034e0f646d748118a1e14342848bdb0afa180c3b586288823186c2878509073e204c62080e710221042409c61b04da204c16981a11875204e287850901ce204c6bf4833902e15b42ba85310a1e14246a08db90c420e7c63980e7102600bc16788331bb637946c74d698206049a68fc50d073e0e446398e31005e3ab240bc56d0aea205a63cc3911c61205e40b83dd07b2321465682d3034a31fa40bcd411972205c6dc481190221dec86b83911a4920de2788567106e32cc2b3856d07ba39da41bc4f10ace15b473b83d9034e399a278cc7909e220dc70d83dd1957069c64e48378ac6385c2b78d1f034e32746d088178a1e142431093ef01ca204a40ac0e71b4113c663c84f11c2e158c70d859d87b23842278cc791c2210746d0854d0a1e142c2848621102e16746f98e01073231640738411102a20dc32f865909e1205e310850f0a12214442a877b102e435c2088e0101ce0e6462c4c79883a31e46558d689c9f0f547354d699ad20f541e98e6a9ad314cc298854d0ade0f5c1e983bf1a6e38f4656803d2332341472a8d871ad20b4c67a4d87807a38ac5d690d70f76203c6c387ab106636ba71bc4a518053316287850d0a1212945ed4cab87ae32ac20e854d1c6e393c682803b07aa33142b78e61834633fa662c1a31989393e6558e370a62393c2b78d3126ca) (ReplayFast.packedGroup 6 0x356432184d288d71674284839b0a1a11ac55684b10af911ae1cd859d0afa142c284850d1806000c08c86e3181a35742358c270d211b8e377850d0b3a14241cd80030232142c601843f0dce19f432086430dc62f4c30193f7181217740d28cfe8dcf000c28685090ae215ac2b2881118121b9c70d8cff08d6069472d84411cd51b9e30f861b1b691b8e28386410c8618fc5e981a5184d1a462868509132e26642858c030a0e1b7c8128cd90d6a1d2a2cec39b0a1614342568d6518090e6e1cd859d093a142c28484a1182d16761cd849d09461ca428581ad03661c8428494971565124e32985710aca0e94251807320ba2aca1f8c56b0aca18a21cdc49d0b3a0fc4266848907e21674266839b0d221cdc0e68507000618fc06781c3087e135461f84a30926357433a44938006194c39481ad03661c8428485710aca18a41d2930500e6124c206905d1391124e82e8ab687371cdc249839a899b07340e385070e960e1424a84cd07e50fc639f859d038e0fc424a80030c860da41f780cf093a180c28484cb0dcd167625086e30b3a0e3421f8003070a0fd41fc870b0a6e152433d470b86ce000c38583790c86131c29480450eff15c4217470b8dbe000c0e0848b0e2a1352371c43f0006128433c442f8dc610ba218c3b306ce04f4013843106f110be7278e108853456421484cb0c064fdc21746e387a60f6470d46ad8aca19d21c6c60b071a0fe22cec7290a1606b40d987210a12127425184a11566525c60b404586ce15ac02244cb800615ac2b88429085f39241df8e1a88530f0c1ea8e06883b013c91d41898312009a1cdc1c307da1362004c8750a95000e20e850b0a1a1424004839b0006300c25084ca88230fcc1fa873f0053071c24a4003800600a420e8429082216741f983f50e72070c26c44118852000c37183f3000610a437189cd06d2002420885090c061ab421786e78a5226ac20688b08d5b143428486ad18111b8e1cd8029083a0e5c1c88e17089a351c73346ad8a1a14244e6840d14911a561f983f50e724b42269c4d109a61ce496a4627831a4a0a214c009083a0e6c28685090a1e2f6c250865f17cd0e6e004800308220e6c287850b0a1212645ea898b17ee26341c284f7149a10bc294439b8012000c0148411083a143c285850d0a1226646018bdb132e2fc41cd87390a5210a42ce84d903860fd21cdc50d0a1200245f884a9181612ac556850f17b6000c014915903760e6a004c4ad093a1074285850d0012301432f80508013129400180090c4e1a5470383d31c791a561df83c11c21189e001802908221b8a004c4a5093a000c0148411083a002427986950c4e1ab4371d129073a32cc1e28e428d5b000c01484111c2e381c1cb83c307e6386c30193f68d2b107400480030a1a1ab41c886948d5b0fcc4e68603147a10345f94695805210741cb859d1a8e385a313c3d307ae0efc2298e3d194a068c67444f787e64564243838d03860dfc26c441b949a0fca1bfc6e30dce152a1bec60322b1000e1be849d000600a41bf8e6708360f4c70b441b86fe0df40148411083632cc24c923c8837000c014837f07b6399a1bfc37d0006104420e850708360f4c1ec83db0c4e0e746168e1b0b924da427b80a31a8a4da42e48c2d06ce141c2848e0d08860dfc32dc1a108fd189e1ce8c9c88370e74001837d06ce104420e8e1107aa0f5c7358cad0b924da48cc86270932106a313d3690b92000c618837d0822141c72a84f78912133431385ee883730c42838509088e0dfe4c5881286fb000c1b3802908221074285850d0a1213dc1be8c03132e0ec41d9865b17e20dfc34a839d0d5a106c67a8e111caa0f541eb81051cd632b40238027254e17ba356c3d307b6337c0d08c9c8d2b00a42088e6707a60f6c70b923d196516a63b585a90c61196e27b850b0a1214341be8c030762265c00183670052104425584a9155a302c1cd81b70376463c294854b0cab0e1c1fc439b8a1a142432a8bbd073601cc9328a49081a4acc60446558e5206b4390850d0a121ab41cd887100e61fe41a780e724ca29221bec4af095a129400192db09ee00a4208841d0a16143432a87710ece196c1bf837d180a303c60983b109de17742f58e6a86fb143432b837d1561196e39481ad0a1a2fd43f38bb08cab000c0f3851e86ff11441bf839d1ccd13de00180290e52143c0d6850d0a122f6c96d8ba708461f9c5ef44238a1a142428784ad17b5106e223839d1c210dfe22984511c210df639481ad03661c843e54247819e0fe2001c0290822107412384c70caa16dc00140098a1e14342848bdb198a12b42798bd117be195c5f04003883a10440148247098e19541ce80031c1a0f548c68e5a800710740148247098e1674208865507460e74285850d0c720dfc1be880f10161e343bf841b0846111c001800918b2205403b437f9c0213dc62f437d8a1e14341be837f0a42000402d8d0518b119562ce850f0a1a38bc72c8655073e385c2ae84471a0a106c000865a8cab39642ce8e2f0a1e14341d28c6f0caa016c20d865b9c820dfa2cec39107320e5c6378e171cb213de018855d1a09091e123841d0a1614342848c0300a212b432f8c04848f1074123850b0a12126424e84a117ee132e32f8c16899302ac1dd439b8e5206b40d9872122c50de639f83eb0929091e24e8499083a)) (q (ReplayFast.packedGroup 6 0x4e3419a934926b50eae95c8d1d1ae638749c283a786820d0c9768d80874307ec13d8d78871b0f5c1e98f5c81f3075c0ed89c8800303e4636838d196a000469c8745039e1ccc28881bf0a2e36c43188621044608b40488293232a1edc7f38a5681f3000469c838d0e7600b41d3807301f232d402b8745039e1ccc0df85130a2e36c431880f30c42039c51b88b5117201dc52987850f1a1de442b83ab19ce0ec471f438d800234e41178df480030e3465a8555000218846d8439b88122c121c6c3a1073a384a000c39b0742384c9e18e3f071a015c2cc885110ae1dec3d582071afe000463683951c5a0fa441c43a18a2e0e6c28983bf235638fa1cdccaf073631b41f58e1307424d2c1698e7287430e8405b43eb995e0f2c71f83e307634c4c736439b873639cc2af8caf074e00d41c682070f521e2c03b80e11b610e6e657839b078a38fa1d3c5150a2e016402d93d287374c4c73683e3275a384a1c6c38d074e4f1c1cd43a79b12097c6d8439b9ce60b4c67b8db104d636ea1c6ce6d04da36c207cc0fb01f237549d08e56870f1d5443687f328ea1fc218dc753258508461088faf088e3ea2108c4530892431a04bc0970636148c290821104950c6e103831b0f4614943da824a8637312410341b3856e1a2436b8a950fb61f9418d41ad89ca220a0c5c1b92329053e08c81d9029d01467458e93059e3a1a022d2130c61000e02284a500a20114001925b0cf101460228051093e108a0c4c18b0311046e01f8460808b0e1c287850900a2142c5f1804509f62fa427c84db036614345ed80030ca61ca43938721094219d45f385410c82190c6869199035a046c37941ad87ba06b21c3c0510a1e142c2848be3008a13ec27c81b30a1a2f6c001923b001e128433a85410c82190c1dc8d0c808b0e1c0d98003276a000c1c3847d0a1e1424028850b17c61a440c281b312f225dc2868bdb0352078c51a840d17ca484c022838d06fe30a42ce438d8b4212640438628808b1a440c2897912ee01121c3c00300a2143c285850917c61a440c281b312f225dc2178045808a14e43898a1b0cee484c2d443798e2617ca022c37f008a135a0d9c4cb000615ac2b8853100a246640d980030ad615c437141b3997206b61ea8c9c810f1dac3b2867480a3000c02886bf010e06b4239846f085e15ac3828676835b000c02886bf010e06b43b286750ad6159431641ad8006014435f81ad0e0e3b7a014c029096506b60d6805100064b640d9842f0ad61c146aa41b380a206b496c8087000615c491e83a70cea1c1423241ad86f21a8404380510e62000c32987290a1606b40d987210a1a14241c38c03070a126425183f91566033c354905d14a2124c43880e70cea1fe41a7876917850e1e1bc80510ece1a84990800286f301441bc850b0a1a1424601876d18090de624e80510006142c28486bf182d021e02887310e5e000c3298643010e0de43b6877500521ca428581ad0e4214345dd8cbd18090de628480870a16014439787310006190c28680291805021e028872d0006190c0438bd283831db43b38678810f014400187070d7e3b7a014c38500520fe2028c003070e0e343218051070a1042028c003038201441cd850b0a120fac00181c108de0ecc001838d0c8615242a381c1070e01441cd850907621d1c30183ef06f22fe40dc8141027a10345208087234e03b21d8c5070c7e3334615438d83820e1c028839b000614241f8841908de262c20d852909ee0ec42a58699099a0e3220dc50900a20e6c00181c108de262c1f883870ae215ac2b2918717f2132c2068a41019e0e141d283f900fe021c218441986d20d9c1b2841a87e30704028839b0006142c28483eb88de2fda0e0c50b00a214240e08387073612645fb41c1870e070426984870d2907061c381c103860fbc2668737091213520e0c38703821ce41c283f88383141c001838703820e341d8836707e20fac3bf854a87d701441cd850907d50fc62838003070e07041c680510736142402283eb87d6262a0e0c64309aa07040e283790c7d0fae1c38507084a13540e081c506f21d2c24683f8870f01441cd80030a1614342848c031332265c5f8846b070e303433586df0ce614a496b83b10a961954284850d00a20e6c5f88003070e30342858c0308d61b7c0e18a06870f0144286850907e23024377846b07362fc42858c030006103452480cf070e134c2338428870f01441cd85090a1a2fc423583f1083230242ee83870dde265c4cc850b1806000c28383b107d6286c2178c330ae218fc2a544198a121434604840d1492033c377850b1806000c4e683f907621ce450d842f08ce2f4a1c3c5090a1a182c2068a49070e091a1f8c46b07360144284850d17e2142c60180031332265c30183f10832061438586ef0cee167c318470b86fe152c1d884d688d701441cd85090a1a2fc428584f918050146001805108de14341cd849d0a1635945f74051893a0e6c0289245073611ac28684a5147911ae28f81b725c60e6c0de81bb0006141c286840d094a26145f986031fc60fc431f925f22b10e6e1cd925b08d51b9e43e886b28191b8e1ee83d71c351a46320864317a50e6e1cd846b88d61a8421f8679000515f60e683f887370e6c21f850b0a12143460186df00061c54389857d085e15c491e859d874e11962328e6a8afb) (q (ReplayFast.packedGroup 6 0x14d42a1853d118e23cc4848b0a91fb41347fb82651e41196e549853503ca293425585470cee196c0108543068e1cac12c8535002a453c2a3853d23b246543a687730bda2df44e088c711e623f40ec84e115e92a4e29a8015229e00842a183470e5609642a386770a7a0cb432d8fad16fa23cc47681b3060223a232dc36306d2069c32d467183b219c2526c4f911c91bde3a786a90dee21a249ec4991331224e1b283690d0e1a2449e450d8a1a142c4ca47bf8f7e224a499c36506d224cc63e897292131a1c344890892bb0d941b4812f025a2572524c68912b924e64ca8c7d12710fee06783fa947b1cac49149c18a8e14d401085430a7a23d412c8b7c92d713fc4b8496989fe26424b2d01520d2099479f47b984f61ee248bca07122d25862c18ace92bb250c63e89a0925f136c2708aa6914b2294497895586ca0d9c4e6492f925e2702452c8a5125e25544b0495b86d23572497c92f14792556207840512ca25144aa46f790c61bda4abc36507e524be497896512ae25144e0492f92ae25844ad836506ce100c497495b881e22924abca4912d613fc4ab8a3712ba1bbc2a3853506ce0da44a2895507521274256895b12d219d420a8657222d29261b2836712ca0ffc4aa89cd081a22924b5ca3712ba139c0f386ef06ca0d9c28f929f0e6225941d583f30bba442c4aa83e9223125161b28367130d24be4e6895491df181480247e981220e923efc4f314a51cae5038a49149a24bc5248a4d0fd225ac3ef88ef140e25540f180cd0a6a00842a1836706d225942f685df042a4a34313872b12b91fa652487df019a0084198821525191f7e5248a4d140e00842a1836706d21f7c12d8627066225743f4892f8c0a40144e047e9949229344b588ef140e25540f180cd0a6a150c4b285ed0bbe1cae395836725cd1f7e5248a4d11de03342a380252496493414687390fd21f7c3f5c1831b511fa60f185350a86069c075822316fa1c5c2f647df949229344a2836706d2493439c8d0d12ba0334146820d0e62492c4978a0712aa0cd497887e90fd61f7c3f6933912d22a4c337895709c6130a549c5350a8617bc38c4a4d83c6151c29a80210a860d8c1b4833315562394196931704b619dc925924d149a021423f8f4315252aae06680210a864c9c196825b249a1cc49ee8227034e4602524ca491dba14d400a80210a8617bc05e8aaa956702f4235c36708d521d616481eb060604dc43a82fa95630c0c09b9166955b0d941b4812d025e24f649e8c7d13312aae1b18367171d2aa626e8aa791ca22ba552caa513621d744db4aa58eae1d644d64a4d8a6a150c1b1836714992a6e24c869e952b260c1fe89b2949b06845264a9386c60d9c1b48b87215642d485884b713112a36202840f12f9295e84090b5059e3ff2529c36706d2374a526c5ed0219292650389550802229251ed25b12d528de27a88e4940f183c1b2836701b20fea4c3c60307e523960c292e2913713bc27189a8912f239444b82971135239615188e4926b24d463e8986860b0c1434982fb0372465a4e4c1e1256d26be0f0947e932f07b48cb48c58ff6462c3f984db10d6231423f498b8e024dba4c2c2c516e5253638085f091a7174c193825c88373e9420d48b98b8a171c3a548b5825a4c422bcc2dd0af1223e2b08daa8ea718143a948758e5e4652436c5c50b96493240dd2e10716206a430c5311a4520e637d83550e9520de1db8b8e903718cc14748178c8610ea40ac6670cda152a409c1bb0521204657e8cb7250a4f5a407d2e10c65001e1318006849737a495193ee800f09ec2e0879d000e092a405c3dd1e1d11962328f6108ca0f547a347e78ed601123e5c29322ba01b49fb47278b961c9a3d5c40117511e7e0e382928f0330bc05e477f819e03241dc476d8c5a02142f987538eca18c239dc49f15351ca6397873f0c611c9e9f38257014a0a4a390c12f22e24cc2383c60313f11c1606682928dc7033c1be46df8b9612fa34ac76524511a4634e943a8cab421c1668fa08837106c81045eb898e29f22d4c1eb179909a687682691e7d167e3bd8cf28b3b0854149452584aa034c6c645238a62150433e45218a2a4aa2287c1430d3a085417f45078ae248ea27bc101024e056c91944d38792454a266c2d12005132e2f890ba893f079424f93171551127e1998aab093e2a340d9832d152509a61349068893f0c04536833315561964350867903ca46543b98aa710a62a0c14d909281bf095405280de89271e045aa448994fa31f2235c36307562e3a233c3db07b23d22232c3d707ba4412230c5c9077510c60eb8e32885f16d43164429a2d20742212c5450a6e17ca211c4231e6a0efc79b442387ae0f1486a438d87aa0e3220dc2051f4a3ada20cc55316b10fc62f085e318010fae9858b2d0bc6308a1d8c5450a6e17aa1d5c5430a6a17aa14ac20105290e9e1a287710c0a1d2a1d0c343068a0adc5614097812e38641a083a123be342470283d119350e8604b8e191b3e0d041a183451af20e841318ac515860e9c97683aa874f0d0c1a28ac306822b1466e83a707570adc6e143a78e7a0d0439a8343068a0cfc6b193911c16387419a844b0e32140c56540979b3e33246bc809704be071468e40979b3e07ec1d58c5700b233241d08d791ae638740e28d1d005e0e9c04b8790838b0d040de81c5067e) (ReplayFast.packedGroup 6 0x1d3c04d865b035a28dc4c484e7004217642ee898f0ee225144b88a650bfa45d448e40218a12026c09581ad146e2624273850b0cb60ae43a786d70a8e14d42fc86750672008400a8f4301fa1bcc43f88770fda212c26185f712d625141a68ab2835b17e409585470a6a19d4284809b1e862634276836306da03f629a854306c60d9c418409b8a12151c29a812b0bf219d418a82b9004a006c010854306b20d8c29e836506ce0da432b84ef035a0b2c07e85c30e56097410f836f0135170e3eb88930dcd0dbe09585f90a120ae432b85470a6a19d41b1836d86ce069c7d6817da28e482487b83d11e9503f615c85f90a1206b451b85470a6a04ac33a817d0fa1026e88d911f220644348659077208e18f407e836d06de160c2e1809a82fb13bc32b874f0dae0d8c1b2836706d21a1c3448683126e05f441690ef082224ca3e8c4ef0dcf1d3c373947c835b06b451b81ad06ca0da463e850909de0ae432b874f025617e401287d109662ac445287d728fa266443e886b261d06b616d850909de0ae432b874f0dae151c29a812b0bf219d41b18367035a1a1c341817d105a43dc1d48933128a0f0c1d59108905b0efc92a882d10ee0f5437941ad8a1213bc15c86570a8e14d409585f90cea150c1b18367035a20c688d9103079217cc89141ad86ca0da463e85090572151c29a812b0bf219d428281ad0a1b069c23541ad8a1a13bc3a786d7067225140d68975132a20c442585fd123e1cac4778a99115d20c632b874f294106b627786570e9e06b44b984c3105a21dca3e41ad89de1b5c1b1836706d210540d690fd222e20b41e488770de51f5e36b81df10f514262fc836506d2142463e89a1057204ac4c986d9109e26a44438883082a26cc4188827264a1f5a427c5f9146e238454a46d989b6239444d45098bf204ac4c98509136628dc44d85f90a1226cc51b89a905720ce409589930db2250c4278983096e130c418882711a1213e28584b706ca0d9c1b48a07128a24b44dc88dd0eae213c41488c908222682284c5f90db20ae425b812b13260ce41b283670a121d6447989a909ba221c4d088bf1076212c2fb88fd07e6260a47ec4dd110e268445f9373107523ce2fc88e107fa260a470c36706d2343439c895691bb17f42fd8983128a26e2468c8c9106922fe28d81d90946238236cc36706d21b4c36c8d0d135120d624e89a08faf12bc47045f992b617e2248c4910d3d196e15c812b06ca0da445f45f9a4b617e432d89a30fae102c45747d786ca357c1fe89748cb7196c2fc88d105721d6c095898d09c60c542a385350042150c29e894512f2130c3eb88350bfa1fe449188f504b6394c92588b291a30ccc45248c9882a50da45fc6870d1224d23f4c36306ca1fa22fcc5f910ba26b420588ba90bb102420688b28d070d941b486870d1224e22fcc9550d062a942fc87d7134610244d247d787fa0ce415c812b11262aec4c645f98bf20ff44d6468392f210244be42b9857226c43418409136d1a0e3eb82b913620d946af86828fcb021442e47d186ce0da426c8d1909a10ae615c8945130204ac4c885470a6a0d9c1b487d7266e1f4424e899f146e496c4d386750752105488b83d70fbf114c7a781a31f991f4615c8945130204ac4c885470a6a0d8c1b283670fa2269c3ef86751376198487747d1857225144c0812b13220d8c1b3836907521f4487847d7857225144c08401117d1f4620a849d133d0ae64db836506ce0ae44e683ff13010ae64db840d117d04ae09582b90fa204ac3eb8981117e103c4a289b68faf04ac3e888bf094a10144d847d1825612944d8812b06ca0d9c4e6868387fa2602095c49902561f444ce84a508121a0a3e8c4a50d0604ac4a283fd12e51efe2a98d910afe4732391c36306ca1a162db83a48d0704ac49e43fb810a0fca095c4ab02550d361b2836707f50c763b493dc825704ac18e84a511aa0d3452988d10cb7137c199918b11490d36281812a863b04bc343812b063a22940eb875b06c60da41a68b750fe6044c43586a90ca614b6281847e863b0ccc095c12b063a243225bc36506d21a1c524431d825626ec25588e112ba151c29a867706c60da418e88a50eb6075c1a68b750fee044c420847f09b613fc90d89b2863b14d409589bb095623842a38677004a0d8c1b4831d0602250c16384b708fe136c29684ff13661d6428d8317107d17d67b38f83059e3e3a25bc0210a860d1c3958259125a14d400a914f149a26a423884b70486176e1968952896f0d9c1b485db0cb61a0c25b85f48d0741cc16790588cb741bc16790568beb416c16790768bb70d9c1b48fed1fd611c425b8fee8a5b076427f89b2863b14d400a914f02560c740f288cc86973c1447e431d8042150c1a3872b04b224b429a89b90bda0a6c16bd04d1fee099c84842b9894a26c2095c4ab0cb622944798535002a453c2a386770256237498487f30fee1e6442082b9149a26c44d384e124350ae621f836306d225a423f84970226267c09786a282571d5409582b91a5221c43fc834b0ff6394c15288d50f7e236215cc5470a6a150c29e836506d21a1c34485f518fa2322095c6590eaa0d641b183692612075c58587f30fde0e1c39186830d0a1a243cc87d70fca176c2ac8c2109b611fc08986a305b20b5c0d7812b03ea099c296831d0fa20ae2479c7550a8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa5606c860f05290bde10081ff00120a3499f81bb22da152429b8b8d0e6214dc009925b0a3e0ec427f923b034e2e3a004c2f711c600242a285370bde0d4217bc2f711c6002449285e1122a0a942a285370bde080c0fe81a105f33e7c80082cd2109002600a88e305ee24542a481fd0a6e151429f820106b23f4c0d3929f1242077c1fe89190dc601f4004892b084a06bc2f184ed20ea40b4488825f05f10d661ac842506c6248420583fd113201f448c4363a4b610921acc8e306a307f41008b7c85f31b5c94d42f791c60bdc48782f912520cb448881b3066624aa17cd329113207f40ff801b124a0a9c18682f7121e0cb4488820325e50bde180820303fe062e17c82f70e5e062a0d7c18d035d0d3600a81e902424a4c99680b901d90ce60f384ff03510cde15d832a860b183c1c542cb8d661afc3a542b98ac2154c7ff42b7972e429c1df909a84bb16cc3018bc8835f080c10086eb065504c6793909707c642a207ec40d07fe271a012c1d71bd61a8a010c55d06e100560108339095a217400a401b861a16d411b4015860a008425884ad09520ae412e8547004a00541638127003625044ce898f135a236409881190596207c45289b9061a03f47d182b712a1006e182825d003614f41a6821f004212c425684a90b7214d400a8337035e2294186914f046d06be0d791fd09b6102c55488a8866f0054012812700420d8c1b48336869b4024010433791aa263458781190d8e3e4a182c021060a402419b8305035e225a19bc021060a16e412e801b0a7a005439588a5043e0c3411b8bed04165062182c021095a26b419c88bb060a1cac493829912090c1645d9131140e2a3212ec02106120972165c021095212b44c789ad02323dd41a8425d84ba0c1419b82cb035f06bc01042cb80421a4c94782cb112e0d341ac84ad11650d6601091fd09b624bc55488c30cde22a21a6c0210d264a3c39181db112e008403984ad081623545568348866f0cdc12e830500420d941b48c7d11b226740eb812f06b201cc048815311761e6415184ad0fe60d444d6433780420cdc182834d11b20d941b48c7d133a04bc12e81d7068e008445d835900e6054c2568799135a1fcc1a8891715190d661b2802106c616e41d2434d84ba0c140108693251e16d429a801511f65264463812f03ae01cc0a987990fe6024401085470a6a150c29e889706a212b447a425d84ba16e4010425d914a008412e876f0d260054368820b047d097601088a50ede1a4c2a38025074612a4368825d0a8e14d407e867c8673008419bc5b90fd10c16258802085971dac2da86d085731284010425d85920c120d7c5b50fd106b632f8eb482571a24a06409b882a120c0d784c08043008451b809b035a151c29a812b04ba19d4010929f05720d9c1b482cb066e0f5c1a6911706723d521a6c36706d2111c3ef433786c60d9c1b490f121ee195c4d4841510690b2e12e812b013606b42a385350cea251415c854306c60efc1e182cb0cae17cc88440218256026c12e86d90a8e14d433a81ad128a008415c836306ce0da41a686270a0a2a5419b8657077e440a1a6c94f07fa251a12ed25b035a25141a683fd04b90d360108331129d0ce622481a31fa10cde1b1836706d243cc889844722350b2e4d483a9130509760108331128d06b6010812b06ce0da40d689510c4e09744d682cb17260d941b3836908220ff44be42cb8572026c0d6802112a20da41b38627134a138c12e833702560d8c16590f921e243f42828711078643ea165c2b9013606b40108951066e04ac2a385350cf60b2a19bc657066226e2165c36706d20efc88b425d86d20d9c01081ad12a2189c04d82b90256151c29a836304ba2e4c92d867513720eac32b912107aa43f212ec1ad04ba0b2c4be425d835a0da41b3802112a2189c4d2812b0752097404d81ad06d20d9c01089510c4e269427182b90256151c29a8363222643c4280867513720eac1ea865722390b2e1b2836706d2104212ec49d172506b604d8021035a0ce412e834d14a6252c27182cb0e260cda12ec339035a026c01082b90256151c29a8675075609744a9434d89b60ce40d680210666140445291fd129d0ce60d6833106720da404d812b0a8e14d41b18675161e068c235433986d20d9c313809b0256151c29a83310cea226c19bc36306d242d4856844721350b2e1b183672166134c853425d8cae177485d41ad81360ae409585470a6a0d8c1b381ad04ba19d41d58337096d097615c81ad00421a1c34482cb11d2008416588fa835b06b4204825c85970a9414d872b114a0cbc489425d8a8e14d42a1853d11ea0a9414d8a3c835b06b41d5825d114a0aa414f85470a6a04ac33a809b05720d8c1b382cb066f195c2ee911d077e4422165c92d24e2230a12ec09b00420ae42ed85dd0af506b60108331035a1cac489829b11d906b601082a9053e22849388912813704ac04d899300420cc44a440fd865e229204dc12b0042252404d832d1149026e15c812b004225240d6865b0e9e026c07e825d128a25c4165840111510b2e19b894512e20da41b386271312139c36a850b11de24742fe884b10ee4bf212ec6ef0a1906b6095802112921bbc1b483670c4e141407ec5470a6a04ac377867506d20d9c01089490c4e26242738f4301f9026e2f188f680430ae409583390a12) (ReplayFast.packedGroup 6 0x316c63a83e3186d0f961178d608397144c28a81491922072c67843658c7218ec1b28d3286db16fc2e08d2d2762343a1b2d3a11a2d02d605a8bd486c7296c1998a2686b30a645a242f783be1a1c571425d947e13ac52a42439bba0b4474141cb9cc60b4c69941498292341c66382cf19ad05260a481ca841f150429985ee83f3083c1e082f7073a083c1e081f8841f4c4c10741f985ee0e7c12183db194e4b1412e85cb1b0607e42dd8cb500ae31941c8847308ea116c7128e5106be38ec1ae85510c7200b442488090efa1e1c8d6425d84ba090c1a8c56d0bdd097612e939880cb016402d806484bb0f0428b851304ba0ed41ce82f787a6382212ec3c104ba17241e98e090e8a1ccc1ce8630857f15442aa8d48852b383c9d08dc684bb083c121c3d90782392a107c5130a2e46ac1ec83db197507ce0eb8ccb14ee04b4106859728563a8204dc87f0fda21f4413809a835f27bc1698884816b10142038bf8803f15d4952401b81f6112420f40138026006c12e801303fa07fc00f85b7086501ee1f2909e803f007c00d801300f64acc189407b835e004a00fc01b0026180c10181fd03fe1a4400f807b0b6e49b431682390e9a1cbc3b287710bb201cc50682f70252071c1fc837b016a259c80388da816b02d44ac8721119502d6803838711bd01ee10181ff06d9007e00992b30035004e05a8013116e14dc45e875703fa07fc14a88a3003e08e4039807b01260c4a03dc20303fe1a4418388ab28d2224200fc013116e090c05a8537117a0a5445193950fe621ac3f7801f06a21d5c00485fb040607fc2cb823306b20d94001807b0d225224455407b917a2234004833d03e622741898689041e051c42586a700f616f431b865d28710a56180889d052a0ccc460429583660cb444f424380260d8a05ac2bf07464322009c537002610344da4013852a14dc00f820303fe02d4121848300260ea634883128027090c14a801f0406008c0fe820100260ea41ac84c320063fd41688f690342038c2a443a9875202d4039840d12c623fc4cd43a98486103446b436d860e484205ac0b506da103449f436d852a007c1808482852b0db400440b580120db41d482db0a6e007c7e98549016a0ccc196829487530b6c29b801f0752090c18984828a93080c0fe85459e023c7c1678f2e848712bc1214351840607f40ff83508a6f12b412144c38986415432a8127034210fc7978265111e11d485044c3859e0b4c7c881a101c63c7a1acc20303fa0d62241c20303fa10968498ff7059e41f21b6c2a10fbd0d8e00488b70536225200fc5490a6e007c25684a50cf5007e00d801f0487090c45b840b1355090e20684091161007e3018bed0a9214dc8e2858f0ced006e00d801f04850d6675192fb1d710d4681b84c31fc1007e2a2801f07721524101802303fa14dc00984af08021294256923b06a2049c33d897f0836197c1df820303fa3f4486282cd204d0d46200896e848710042058976835f16dc86440c78d220e3a00dc1af018e0cb444f81e5048623041a888b703fa07fc00d88cd117a0c040d98482835f0d4445b82430a6e007c2a2801314de48ec0d740c79146090c46088a706a222dc06381df03ae22c42578890835f0ee42128fd3171d031e44a88a30eaa031c44f81af06c622b4396873906b2136c270929f11610d664518755112a0db41a787f110c64ccc1ac4243914e0ff492d88b0818f00241b68243018e0d3a3f4c6871a5101e62cd8dc900f11f9e7d08f91059e3da214ac90b052a239a3efc29912051f462b2867c8f2f196c0d445d5815a175412c472b81ae009a391c0b901761432388c05b01ce47846f9407d8146012c05e856d0b9217cc03e85ee884303ec210470b8e661cc410681fb03a244bc09b850d185e087a37cc73f0e621b421a6c11d06991b9ea0389608b17162c6d24015802a1f9a371c01510291b6600a92e48237005408d46bf802a1c2a1bfc01506fd062600a8188808b005402246b3802a356a346c01510bd1a0e00a8e988cb7005495845a3802a168a31ec0150d19188e00a8d948bf3005481245f7802a2a122f0c015151d14a600a852888f3005423c45db802a28ca2e1c015119d16ce00a93348b5b005499645a9802a4a4a2c6c01523a915ee00a92228a9700549094547802a21ca2a1c015237114fe00a917e8a7b00548d04535802a452a286c015229110ae00a842a827b005409e4027802a009a285c0150a951426a0b9022899b13348a045019dd20b4c78e44e395163c32269c28716851336135826d1ec9130e167903e896f13347fa44839276227420289308693075c1a442d58e7218c2038c0d500e10af616a82bc866f061c19b446b8c0a167220cc56108310c0e18185a881f3077c07c43a78a220e9a20bc0a10df5104600a82790012487215ec5cf05790ec63aa8b0a86770cec71443ab8b1a1e5a0bcd21502f10ea600483a9053a0a844b143a994d200221b7c0cf22b10db600482970532228a1b3c5b704710bde59a895f03b2232a14ac907036623aa004c00905ee1c741b38295080a0da445b4295852a07fc100916d12f50bde17b800906d226ac38e836686d307fc100916c86b31be492b835886cf0bdc004829506ce105c458436785ee002414a840f080e25da1b2c5ad0c450d8e10182011a950d6645681af113d0d461ff840d114d)) (q (ReplayFast.packedGroup 6 0x196c03c42dd8ac6151c60e40018002162a165c00105950afe0008fa6856b00042bc4295800222e2124c001139109160008838848700042144213800213da0fcc0010d6d07de0008d2e81bf000406f41f580022ce20e8c0010c45073e00082dc8397000432341bf800218fa0bdc0011f89055e0008156829700044104149800219220a3c0010f85042600092b682030004084405f8002017a07dc0011111031600091ee8183000436540b78002150a059c00122c90256000810080fb00043a540798002074203ac001017602e428681e1068a03340e889c90cb6085ca1a40658002191c977405d814601f46a240578b96095c2ea925280ab1e94010c77d1889006e31c8b24801714ec33d400180aa02dc00d8021045e32d4000855300ba015c2b7914f00220f94403822d0906088400580750292019443c8243100a1ffc6cc878d0efa0b0c19680788003008400d80b70442073c3a282930ade453c0078273045e32d402b81f90002069c4038c810016145c28992e9098605247108da3052a38246be85510c720d8413087b880bb07e400081a7016e006c010822f100e320465a8221001601d416d805500ca325c3d9878b100640cc43c843280ab006c01088070ade453c00681f900021c5c9b791b7016617cc2dd80b7045e088400581f7196a08b403a83e50b7a130c0a48c7b18c2017462d86390f7d008603a81f90002069c05b801b07ca1d140e787330a2a06fc2898517012a030490f83970732002c65a848300ae015431580eb0526453c0068011071e14ec21e80c5058e0084032841e818b006c0a480c480ab03041cb8cb500ae02dc00d83e5012a0e6424185150a2e487c005807503f200040d381490e8a073c39981bf0a2614bc29991b700aa006421e862901e20a4c01082c7018b37446e382b518a1008626180b705b60c0410993e10f6636fc6d188030041030605b801b045a006c0608569012a0e92060c01b012a07e400081a7229e003c2898517106d02ce1ad835d1c05025600d81f915ee000203ac01b087e4fb405b801b07ca130c0a485150a2601d46f18c91240501d605b801b07ca16f40a4844b08a60a5202ec5150a2631446488c68803707e400081a5098602dc0e580c101663524663801b0d9e32d415f86a1089607e400081cf037e145c254805d1a42069c1cf93a9190e310c07685491a590176225836503f2000428885131b22200442d8e450cc9006e26181cb0166331c07d8d4908960d9406083610a26145c00d83a3073e14dc65a8d211a16015c15f803b1b2207dc02e87fd0ef2211c3bd80950b764f441de8d2c803702cc66384c30396352422580c103f20004621805b005a344c00d80750f0a1e343bd880500423484236839d275232d46768d2c80eb039c03a401b8166331c621802d0182130c0e580fb1a92112c1b2837b06c202dc0a481f90002144428a8147029612cc2368d210aba0dc43fe880510321e34210801b018a342c11483a4818b45443bd805b03ee160c1c0877900ee4be4062817b067502ce26181cb01660b4c1af839d0bf6111c2af83a3018218dc02d90cd19a502ce26181f9000202cc23693a91ca2069c66080c10396073c0df8517073e18dc0768e788167130c6838039039603ec0fa80c106c2118c0fc80010bf6480c2b08245074618dc02d83710ffa1de44478c530166069c6604245898617ec65a80c11a0e118c9018d910ffa20143c687ff0efa092463d91510ef600e40e580fb03ea0d84447853700164f4402e8e5f070609143bc42498ef603042b084c31a0e00e48d640c188c6130c28a8517018218ec90f83970732002c65a835f0c6e015c15f82d300720e442fd920310f230d46df40c18986072c1b08d4906ca349c0608cc7072e0e6422580fb196a310c15f8065005a09243fe887907223482124c1f70ef2025402b81f722a2211c3bc879d06da092413c8d4304e6343a31dc4c319ca0b4c71c4637898631ec1698c3c8bf7130c71082d319c114de11380b688c707e4000841308c632540e542b580ae02dc1f2814919ae00b42a9844910f230d46cc4243986a21e205bc4c31bfe07e40008243016e05246e08745039e15a415a831f229e0894007829304a90ad605b8569238e35dc64c823118aa1d140e781bf044a355c1498d9d01d609ec13080e113a102de2898517056a02dc68d91c7193214dc6fd92e91bde201c1e58de68a6f07e400083e315ee379a05bc0b7098637fc28981f90002144416993bf19b502de2618dff03f2000429b8d1b05a6336c05b81a3193114de2fd8de703f2000438b8dfb056a471c29b45fb856a130c6ff85fb05a6201c68d45fb83f2000423d8cda8b83007412d453787c6326215ac53103f2000415a856f0aea069c2898517076a1d8215ac4c31bfe07e400082439a360b4c0d28cda829314dc0a482d1098637fa0a4c53702260ad40fc8001029208b429b81f90002333412145bf8f42046454442438b7e32d416882b518f608846b68dbf0486471c66085c1100e38822e0c0e116b60f2c1c142438a9a15bc2ba82431c4218743d6827b07920e0a2dfc22f02260ad40fc8149000114de15a81f9000214dc66d85bd029333340a445bd845e0d7a2a4c0e31c2914de0fc81a50001130e0fc80010a22144c2378e688907120c01d80311879120e670802d18b510ce0708da2883f) (q (ReplayFast.packedGroup 6 0xdde3e184a90942290c42e81190f95056603a8239015a05943e28285042e085411f831302b2179440887c504f200241a284ab02c207dc52182490152196c32f825b06ee4aec26645e584f200241a280530cb607da0b2c0ad00ea08e411f821502ca0c440d087c3041a12b425484a10cce290c0ec811910b21f8c2f287950f321f6c3f987fb0e224cac5df41658472085c10a8219047e01d40428c2f0c7e05923f6c7110d121aa443387db26562efc1538a228fbf28b41538bce8e974c7c3ed886713861d2c80b466794260a943334075812201d22fbd0e104da404203ad19f00e9134e33c867b065e0a1e29884be80eb08e410b8219019a02b413c800900ea1ce40368085050e182426987df00961fb419a8d4b03c617da3f6c6e3097211b489447df847201d4042828704321f7a2fbc0b90bed01d603a80ee8dc31b8441b47cb93fe3b9c1378f768d831ad4360807c80eb08e410a823f04f2002403a924d082e0d1441c478588a61144880478188fe12ca32ac27900120a1412786548e4f0d1441b41518d3e01f2056c151073e02b22fac727051d054605685f502a221b413c80090e8a0e645d686639e2a108a1b1c01d028905462fa80ad012602440398663046e085493b820d10221f0c353834b10be1c44096931f0d121f843ed879b10ce22d478d8a4302a2054c694811303aa0ce41b1471194020a9c5c24663810a02b4113828f0cc61c9a333c2a7144d198e19885f08c8f11447a245f5815a024404582790012191c2fa87450f0117d604580912062064c0d38093010609e4004822706120c3467e87c30342009c331828f00da16349fb86670952290c08c93e506da460c20d85f504be3cf2331c4170dbe135c198831f279e1f2c29981c70952044425084348c8f02b404580910c2f02143c04501a02a097c83440ad815a15b43238239042e085410c823f068a1e1430b830d06221f0c2f887170e261fb47eb8847051612a41c884a110ba290c74281190cc61c441de85011ee2110c7b9450184be09ac28047118f1e39343888792908f09e400483450d7602da3f6c27900120d142e582870fd9185e3c28239042a08fc1a280850be21c0438687170e2601f43408847242a0a447eb81c3037621cc19782bf1e2a135c28f92630c2e4dd4028c0e501ce014230bc2a70eae185c2048a09142e514c52848738626204432f84ab1485211e2b68d928d4f0a8c15286a68c334e1c1af8fd6815b08fc439830d108e191c11c8215043202b21afc48d06be29141538bfe891b198432f8a61054e308a0c0c353030206a2056c08506aa09e40048345074a02b406c828500d21274246849924c60a5403e86190e0215ac7eb835f94e20a9c12640ad874a0d14148835f243e0fdc96e80ad065e09147a993ce86bf0e941a9848f091a0d7a439c239042e085410c823f02ca21b61a286bb0d9a0a544a6948500f921760a38199031e1ada0b2c85d0625056613c800902b205940e84865868a0a440fb885f864a02a49f3485d868a03d4427817102c2036496e8849864a01e20f9c2a3054a07cc50548478c8e03348c08e7f10da08e410a823f068a17bc2f8806d0e02211a323c8490ada1e143234849a4ee08e410b8215043208fc424884e90b71c04386807c90930a1c424484fa42a1f7c07a8312909330bc10a8345082e4f9c1428325108f07dc41cc313106f1aec366807c906b01b414948319b260a3a0dec1bd039a03ca416c0a501b520862f986db0a15206631e86d082cf056c0b38078902b51048a748098b2a14f2247c48f074920061d2848709651b2e2a082c68c6718cc5c745998d960a6c2cc47fd85ce073a3f8c0ab1a891d1630687448fdf15bc9e747ed8cba17b23efc3a5094205e23e1c7c3054a4d123e1c9c5054e2a7a3dfcf871f160f1c7c442f3841a07ec0a482f3052a142a3dcc91b16ed1ece10681fb00f214d40bd47a580da471a3ced0ed21ce11447de47878096181461787868f173d9c7f982d11fc91e1e8e580bc8f0b21b41a84779895248ea3a5c62101ce28a23a2c73f0e6201b404285c527ee1b8c3684733985e3caa365c599054e327a35bc14500f11a9e6658a0a8ccb15b42f9465d8c7a02da32ac50d049118662f686190a161da4290464f88fe290a31dc0f50c75192643685ee8c8f18fc25d8c2e8c7f012c05e463b89420c4a31cc1bf0a1518de2db93e08c5f02443db453b8a5e14e429d80150ed905b60b6815d00f1166602c85810062154c3d6859905324782314c2e526f5188e02c85811bd917ee2b18d9282df00fc8d2415f82be05bc03c45bd818a087a2ddc1cf0179162e2b585f28a93040c01344b78a9212da2c1c18909a915e6397873f0c5d152616986548a8709b41318fee8a6f3ff482882672165145e41e931d2121145600e86d88a27457c9298c908a23158c6aa44f79e460f1484b44c3968242a41df909e885704ec08840ed89f210aa075c5ad01d901d60f180cd00ea03aa241c1bb250d118e1a1813700f110ce0bb8301046a320c39791c710c910a60f1810888430c7c8af441f80d6019c03c43e5838646a489d860707f10ef6087864f19190e6e1ff839a870715749184381803a049a1b6c36d07023f542268fc2870311042218fc886db2c747ec43658eb2405c8b088b486bf0914054807886bb1a4c956435b87720edc2e884d48677) (ReplayFast.packedGroup 6 0x356042829104f200246a8868306be09a2010c0850522071c0e1880704f2002402493a5238e0684208854d0a660b14088806d06be12347db81790a2a098c8308eb320be0084832406da0d2098c876404d80ca08242cc860d00ea09e400480d5259a08f4106821905820134148873900da1be42c682870c8a353a026c2c10556013424187c30e960464182404d900e09e4004804d1aa21a0c0d2841114860414130913903110aae06881bb058201249d291c7034e068415587c3060a04643ce82631f090b060428291038606ec068864f058235448e181a88c9f012405e460d8b32033492687a51d490356032880704121664110828f010a524c14680d5051e183442745998086088c147806d229d0c162548a42858320447d5865f148612ac2528616850f09e400480850c121b8c37c427585820cac137c6e90a1508260328209065a09bc021822304e909be0328209065a0a1c8ef807504de201c3b0426f8412019419682872302201c96980850666214c03a8345044209d4007824504b614e42a088610d3e09bc24c835e84df1d142cc826f060a44922cccf4b1ec616647494515a1c24374765802121d50ec61a2800100d10c1682591090b323b92127ca2f08062902104c07500ca201c104833123be0a1c5c74209860a082419a8aef049e0c7c182820900ca01d413c8009042e0a1432a85a9049201244b684b123861f7a182c73300ca201c03a8221060a0cd412783390092469219cc81b171d0826032880700ea082419891df060a088419c91c70ec10ce619891df0a6212fc5c743058662477c403827500922e3a13ac2790012453c298806d0a2a096a104c065100e01d419a831f04a20ce413a800d0022010c0248209047a1e7c18986c7066a094413c8009062618f41938325049e0c7c1a288370512163432887e1060a043213ac33925c20cd41938325063e1ccc34d8065100e01d413c8009229e01b436c82930376071c13a8c83234a193c0d487db0222131c9d74275a29e01b414981c704f2002436c80190ae614bc97087c30482081433483131022143c17f874f0cb20e3c34086a910de21a441487d505b2044c088841304ea4c94137818084eb19643a786a9076221bc43488290f7a4c9413a85df177d19a68a7806d0e4d193e0d28105021a2f4c9d74339866a0c9c1928251063e1ccc34d87c300ea019413c8009041a088410c8215042e0a14327804d009208243a5850b0232290c19c86170c7a19a43288fab08b20b4485e86f1217d193e127831f100e09e40048345229e009c2b981470c9e1f7e3ef8faa8c9f051c0ce81a70202124c327479f84f20024a4980ad010a1e7c17f47e1833e2bb403c47df8e960b4485f826f1e611cce03280cd0fbe1ccc1988ea5050f0a1c8e3473380ca033439987df8086088c41a914e8e6703340f18335064e093c18f818300ca09e400483451d4a01243d281a70e0a085c013810109aa34fc03280cd1d4a4e940d38807034211fc3d28705044201d424987330bc63b8485f82d121d91f6e1cf8b8e8f9711242298f588f5f04048f246178f86204435386170e21111e7788efd088e3bd23cdc70f00f91e564fa8fce8f073bc477d83c91de51d2e777826f1f791d16825826f1e251cce60082a517711a6e3ef82a3054a297a34bc1cb0d3d185e98f87e10f36199c3a588b4889b1134227845121bd113686c845321d10dfe2268fb880eb01d4032856f04f200248a7800f06fe17c438684910e8a204c8ca449184420c34042828e86ff1fbc19793e684c33cd4130905e8313418c1308f3880eb019495c806500ea4e342b78279001206243a2823d042a453c00883770522070c0dd81a90e2e17b419a8c1d0a821faa1bbc56f1b2506260328075271a15bc1108ee30be21c5c6c9828d037606a20acc085106102b634d86970a1501d69a4806580ca02b441e8065047e022c0ac807525a6185a032c0ad00ea0564186808500ca089c1478189073e090e19691df171d0626042816f82de0a3a0c0ca912221019611c815906160c340428df106a60d544298075015a09e4004834506ee1f14142832d06660afc0c08499031201941ba846d0f2d01963e582390f8a0a1410c830d010a37c40298065199a133416882d3201609bc7814189831e090a0c0c67906be1332032c353061a0d54429834500ca06fc34f81810489019613c8009068a11fc2bb81cb00ca47ec1bf818909ad0dde11c821902b20c34042835306aa214c03a80ad034230bc0c9832d0666069c1bb8491093205e42f2c63f0749134e726878f0f26008420d4491a42a0d1404282bf0cf20d7c248402180b621e462987ff054e0082248c51f155e3934073937486ef0d4c1a28285048a12fc03c854109210b863c182e082cb06fc54d84d282b305642f280ad1079056603a81650622056418485e5015a020c1bb46b388121cca1bbc7c5068a0ddc06882890df620da2f2c07502b2024c0b285e5033a08dc10b8215007e0d142508145992602f40a281ce8ba3174403e45e580ea056401f82271d5505960568165107a056404282270526034404586b301264b8405681651b9601d418986210bca12943d7473388164dd22f2c7c31022290c32f8119099a1f2c33c810324b6143c2594165810a056403a873282b301d40568239047e085410b81650f8a0a140ac8311068a)))) (q (q (ReplayFast.packedGroup 6 0x496424c8487020a01341ac806482e305c40b581a8820b0a8c08245e580d600249a48239047e08340fd85e50eca1c0431d80c5033a19a60c9817a8bcb002429d806b066a06749a48239047e08340fd87bb02ee352c5d58629039e1792327d4810546517229dc06b0c5a14ec07745018cb2140229dc193017600243dd93490172078c0358239047e07fc10681fb083e009c10681fb03fe00240bb853b02f60c0431d833706690b5616a863089271dcc94c82d59fb620aa0bbc72d05a901ae004806b02ee079419683330be2193c8cb8493093e142418086630cb24654269872f00da0c646a882fb238625b2327c06b06660cb400484930606127c9698509054f06cc14cc2a714320a6459f42a7854e0a6c4f544d384aa095c0078531229d0c0ea0a8302893f406c153829b13f9124e0bb80ee88f314bc0bd4433861a2062181ca0b05322cda0bbc06b067e193c0bb83010cc6476402493a50326093464981a7017a07940d080a3199e471c8ca81cf060614cc396814309ae134a1aecbab039d09363b7835c82ef193c035833f0012265c33481fd00924e946679349060205dc219821d23b21cbc3b4821b065a02e40d381a108f214d48eb915f08fe44f41268493093d093623f849317fe30045fc824d287919a6035864f0cc70c0411f464f80d60cfc00486630096193c0c98ccf0d0608e411f835302f619a42978145093248ea341c30b047d193e0d080b900d60cb43318ccf0012012c0c9806b03da0cfc31a814b047207fc0bd90490c9d198e33180490d06064c004806b067e02f40f28017039e471c297817b047a0c2c24781448d0701ac3318049032607b40fe8635074a03cc2d6832d0342471c2978533130a464a06dc01d01b519a60c9841e8ccb06fc33d852f0d3d198e004865d84724dec1d2406b80121edc03580ee8c771c0438686648a871cdc19182fe84c703140bd40c78e2e0522035c06b00121edc32e81fd00924e940638543047a08340fd8193238e4d24667852f0a62078c05c8331034e068423c927b02f60ee429a920504c64d8417d811922be44f423f863a8a87197402481fd00d600243db91c72692333c29785310a860d0c18393610326078c05c81a7034249ec1dc853504c6052c08c83a5071e1264306c60d0c772ed414b8b628a8719748e3852f199e00243db819303c649ec0de863a818f197402481fd00d600243db9363066a471c0c181e3017214bc063823d083e05ec01385350a860cda063c0090f6e078c93d865d238e14bc05c83350306333c9b1804903fa088433185350296009c1d282bb018d198e00487b70cba333c0f1927b238e14bc19a818326c618ee31a83a5029618ec1c742638f7e098c770465d80121edc32e81e324f6496c3314665841a07ec1768309010a01f232ec009047208340fd81ff047e01ac3db83350306078c05c80bb034e49ec20f80270cba0cdc39692450cc7184414b82a50f71197610681fb00124dec0bd86550a5e48ec1d24655895212ac189464f804e14bc5c0811080d700243db806b01dd191e381879a882f39d40dd864680d7002403580a106620952035c0090f6e01ac0778d010a62471c0508255063e34042a0853903264fec20b8343040208e411f82ed061201f40f180bb034e06843bb87b30b5a49bc252849d086a10aa035c0090f6e01ac0774647908a14e40bd406b8012340429889010012340429c81931a121edc10f806b02951836152829b168916662f387650bd21c042a6c0ad00f9150e39b832305f5145632c84cc89c30e9425089f889a710f43c0402181ce22d2004c0210c0a4a640044491a83a3fa2246c26d04c61e2a227c48d08a2113c884826d204112362a187852245002600480210ea60cd2160c44f06d909761b68453240d05260dd81c327450026010825d22da086491081c30c0a09e4004834505821d947589229029215ea160c0210c5a008412e916d0582089c2cc922101a2492c04580bd06950b06160802104ba48848b6806701a209e400485a909060c4411082150432181471a84ab094605e4246884f0ada489400886cb0ed9123633c8d4b0b8e1bac37283050cca10d42a6850509a60c9620d901906da0b3410842c18582008412e916d042a086491081c304f200242b783050656453c008935d058d0b06010825d22da086491081c30c0a09e40048345047e0b04182832b106e44da182c5c70dca142a160c23f004209748b6821504324884033856d109d097612e875300410a1e29086990a150976010860525320974010828700862052155c54104b50a1e010862d04ba022c0488287046e0a1410491a5004218141cc91b30cc50a1e12e80210c0a0cd418f8093044e45740e3863104d31cbc3b58a0d062509760108753004218b412e856f1b990976010860525320972130ca47148a28140d98a1484bb08e4142823f042a008412e83130c0a09843b288652451098611c8285047e0854010825d06260d1419a832503ed097610c8605068a4cec2e5825d066a0c9c41b425d8c0a09e400483450bd21972104c56d1b99062696e921e820b462c06ac25d09ba1384523407583b22712032ca1f07fa289a026d01906da09ac3e586471e950086032807504121664403860d009a214c24892d303ca0cb4199823d010a086414881c3004203540d491c31f560d7c24c81790749) (ReplayFast.packedGroup 6 0x150425f415182a219e20b2c1f3066601ac036800900ee08a4042829303e60d541a288530456034414782450b4e12fc2a0869f093212048ef8165073a0e5c1178279052e0d7c0d3818104da0f32115c32d03e700242d8806b00da021403b8229052606840e3828f25c208bc14b80130b2e204433387c3028a05bc19a84bf23be2e942a0839d19260b2434884b3087a2314308416f84a20c7c05682fe828b01ac004859703e61c441b280e7143e100c5144077828a20f403b8093054e01dc93e876903d601ac042806d0342214c0a283450026002411a848323f205d42c4870b05222074099804b095619e40b784bf058615040d391e51c9a0c94073826082df0cb41534077810a01b4035800900ee08ac0b742a5a34a0a3a03bc06b00da06841538347028a09e400482d5072e0e745d685f7054a039c02d803100ee1e243c687c9100a0ac41ea90131f7a4c8c08c80fc854f051441e82a701260a9c14b806b00da20444e18667028a00242cb8235041a085425184ab1486197c35593df0fd90a9e0a2808500da0a5c03581f902de08d20fcc06b041a085430b4145801201b40428225052603440a28807067105463848150828b0024118822505c101b603683a3001101b614b806b27c24b4c035829727c200240a2806d045e0d54199806b0a1202149f0833f0012127c16e8514831747e45e681f880db051441e829700d614249f08009044a0ccc196849f09a60a6432c81b300da0c0c18c818a828b01ac14b850927c20514104c30106060ccc19682a7093d051614b800905c20894104806b028a4f82170c2351906471a16acea704da3b2a152d0dd04da403a082c1f9046901fe03f927280d701ac1ac82e1001101ae004806b265202141ac82d5054a07b419f88cd063a0cb408280910dfa17c406f87c486b3068415242e1846603ba152c2a524d10b568c0822b0e090a9614b806b24ee01ac994808500120a94114870506020d54119822f067e037419981a7065a0b749aa82bf05c20e742278397091a106c16a81af0ac240d2182c55d0ac2156481a4151837e19ec37f849902a109be19586e504dd0b762b281bf0ced0a9600482a500d64ca404287050456467a152c091054a01ac18e81ed119a0b749aa85f104110b76035831d03da23342f8806b054a08d49ee872f03da0cfc004819b0c6a07e417d831f041104162b492a480d70414a08800905ba08a40828311010a1c1414b808d02c206f40f481930e8212bc255806b0c1a13a48c5861085bb0684082808d05b3120c91342d58f26106c9d58e4c83f316240bd4105812203bc08280090ac60a5c324809105aa00240828563052e0b643678235041a0b740fd84bb03f10b6614b9361020a00242b18597010a47a41cb81bd048e17c42f7870d0e2e491414a8681090a184216ac1050012158c8e34105812203bc04891cb001216e4082829726c2129430691e90012165c08c865f0d5621a43ea82d904da068492d86791fbd041614b806b010a00241cb82470c220ff42048104854b0024151c569238d0a6e25c80b6852f16dc00442699092037a126c3bf1ea1041614b8b5680d7318c152829b169101962e98064809b1bac3ee400980d618b4082804d00124b4c3174105810a01ac082824d04bf1d94315424d820a013400483330c5d0416035862d009a01ac16a80090c5e127c28481050cb2093428b93c51f5509360a2806d274a0826104906704be404a104c26d203d0516050832d04a9041602680090c5e0b54284849f06020c0c0d9832d053101ae03587130e1a01340048083028a0414186824d25721b4411b868f043d04160a2804d0106022c049806b0e261c3416a801300121edc2f485e724da128431e86d1073e12b411683090c62193c3a38117020a0cc41ab4105820a102c1fe83d32316287a0a2c06b06660214035870d05aa002431887b6822f06740a2406b8be201ac2f8808505aa013400481770c624a6439a808b022e4ae411b826906961754104842284d30cd43dd80bd033a0d746a5411785aa00242f8808525321c7c71a864f009a024c3e98083011618c439a8177002608b419a83130cb6102c1fe830504d20cac1cf8117020a3f5c1e9918b054509a603985d50b9650fc422826922b204a47508a1e860b1eec0ce80bd0ffa0caa16ac091009901ae3b582d4809b01ac026862c85471964516427f802e0d8a135c193039e0ad400680bc809b01ac02687730a76004c13585e70bd21c4c219876c84d701ac249804c820b124412f826b1e3101961938256809b01ac08285e7009a15bc8a7800d100e01943b64105809a15bc40385e5020a17cc0a4c5c90845041619a8009009a15bc8a7800f04e6004440385d90a76004c035936f0be60c142a085c50b92352c1638e3505ce0c24183864f0e3e1f4c50e81d9074a0dec082838522b2052426d918b247e20fc413933128662f02082c3a5001214ec32787d3066a003413f838f02121264243819f09a20414a198bae80cb2fb430184e0809b08e410681fb047e01ac004804d0eca1c042f4863b018a4dec10f800d074a195491d404d847e08e429d801300120cd49b7804d0ada08242f983050a82352c64682e518cd013619a823f0472179429d806b001205dc16a83a50e621dc4314937b0c9e352c55c85d50b96373442281090ad645640cc819f243e)) (q (ReplayFast.packedGroup 6 0x1034517468d89722022341c3ff17a909d630789f8830f061c13a461799a2185c6de4667833a064c03c464f8a5e48b2244c489096504f609e83990929133608384cc86db0e6463e42c183fe0bac19d425d84ba0db422882c087a31e0c3ca83d107c63f02326c009111d11062e683b4852f3e542208f9882172764322810b020e0a5c16246498b9a0eea31ecf9321260b4483e407b8c7a3c8c03d909a8c7b18f41ef83e11e5918f685983e31e510f2618f8b7c82630f24098463b8ec61b422accff70ab23e4a2e8cae7037d17362e685d08c672e1c2638b0e864b0c947ff45238a46286a2fdc5fb13b50c961928f9c8227044c3f3462f8c6618bc796463387ba0f0c793462f878a42a2306c03d0c1915361a1854c8c332eb431943c987924aac79643c987920f4479145258a4a2df230bc2d11b2d16d601e85b48c2312cc0b185eb18f90b7685d8f9f05a2421201bc03705b9183601a80391de117ee588840f162517de1fc873f0e72194429445eda1263e4c22990888bcb28848fe8a408b8b14cc2f6458d8b1a0a4a2dac0371e0113c629784f08af73e747ff82cd21050ab62aa82ac8ab30b3483e4537801214da04dc4e5013507460f081d0882f0a1420b453da67e1b621b4c3690d190ace00482b2855f0024157442d8c9a10b229dc03d264501c609a80708a571c7400945218116020c0488013004d031610680c4855b0024156451780121ec228ac45d1ad514267c98ff705a6424a030c00900c114067fc909f04e23c8a26bc3d5077e438a269c4d709a513de7ca8ff9059a41fa18cd0a11ff20b4c7ca42fb85f6526c29a424d86320932160c445058243f226cc4d9248e3cb226cc3dd07ae427a26bc3d307b24372248d09107aa422216ac2d509220f6c79a44d3a1ce0f5486c44cd821601e225bcdb7093f0f8c64744939d8e0f8c765449185aa4362197d37b04710976903825d242e0db2126c32f23a20932246c5e90eca15ec29e852088b316d43b2862d0c621c4c37c444f846e4ae411e4287850e01f2219c1df070d044e08984b6885f283c161442d86460b12214c5ab0a15108e05c80bb004d100e31a8364879b0f0c767436588520cd21b1c71725410d7e0df935882eb05d439186fc86bb4cbc21c804c818b07ec062435988b6176a1a4d30d06910d2e274912686731d5437a929526110cbe8e88f4486571bac16b432585a642e200ac76b0e5200542b586d086330f6c1e083d31e810c3e02f86b686074b143c842dd80763b9a16bc4d709b211648f242d587a60f5c79c42b1a112422c1e3908c854f0efc84542a59ff24284167907e8533002415b4297868201e2128c55504a109b6239867884a300bc907424587aa3fe2115c0090455090e5d18b3a845707cc84f41f980122d2a0acc5870d3d02362f385e90a7a1532035c08d00d602440779349085d0236035876b0b6a024411f8239061208340fd819b0c6a48dc0bb814b0b7901ae934820903f207a4046926900d6492c2db823f04720c1c0cd86350c5a05dc0ac8765041a07ec0c9826283f349a40fc82098b6e14aa0fcc09124d201ac92585b7047e08e40ff820d03f6066c31a862d02ee052c0ac87650e261c5c2f481330c6201dc99b82e50bb602e405d842d004d056610681fb02964dbc10f815905ca353a0f9c0091679062e00482d682b307b4180817a82671d942f4804480ef08340fd821f131616f2036c4f707ae0efc793406ba4ce332442f92690f76033490c8215012201ac0fb919f062501ae9349267012216dc9a4823e801300241d1806b03f20a5c004806d0ac601dc114831102b101de00485b900d607cc0fc8009010a01dc148848303423c12035c1f9052e0024036856300d64f84121833f24fa07ac187830b0ed204cc11a818b0956068430c413380da00242b1829700d64f840fc927d0ed217b42a0830f0a121cb4397830b03d6090c2cb8205044a4e346b8817523f212ac181813306be0b1c38d832b053107e614b800900da158c2dc808503f208241158229051e17d419793ce845707e410480090b7202140f98291037646543b482970be201b2104c1f9001216e414b806b0a12082400485b903f208ac035806d0012158c14b82430a120ccc6b78501093d090e12193ce83f300242dc808504560a5c03585970f6e1f0c40881f305220a3c0dd820d045207e410a86a70e220d2c0d391550e9a147a121d29d065e4f82115c29700da01ac004822503e616e4042828f24ee18da0f9c06d00120a5c2fd41658b9245620a8c0ad24e905162b185f2815302a476d406d801216e403640778ad208c411292a509060a4a036c077095e0514042806d00120594114815082cb051441e8145010a01b4004822502a30a4c068839d0671051603b939d00ee0214036806b002600240a2822905260a3c0e385b1062605bc92d8334828b0a5c03587c31022002403683a3010a05142cb8235041a0854353871105aa45540738a6a828b089402482a480ef02140368345052e01ac0048077045e05942d385b1028a0c1c1858873099a12ac0a8414580120e74004829700d601b403b822925c208bc0b28085051e0a4c0e392630486002414b806b00da4b842d880130cce1f0c5c791df02de05120b2c06d001201dc1148165060e4b8403582970616199c408859710e61aac43887f90ff618420c0c31f058a) (q (ReplayFast.packedGroup 6 0x1dac93685b7036a17a41d28753179213849c587b0836b0144250876b24da16dc00992a10d0a487c9358044832327944f3838713ad014602885e90b6e064404281b5058208e48e38788858316dc0c883a500a217a400987130c0a18a403785da836b1c5c028419180a204963b2927e80d30b4483f40518a564a849b785b7036a1cb439a8771074a01a497f8125047201440c884a3090e0c4c89b878b0582044c1c082731a9d0b06004886706960dec3a24191847201bc259838f032e1e7c1fb92dd0992133c99740518e5a0e9439a812504724a8497f936f0a0a34640cb84a3091e0e142438313226e34543c586271cde14d40c881130012219c02887d6832f08e403784b3071e203c3cf4125a54215bc8e385f3229e1724008824d0a0a346468a848705ad01a62db81b5074a1dc439a87310e5a14ac95080130956126497f865500d208e43c58ab9243e01bc89b81970226047c092872b03320b020cbc37d0de2065c12685d51a9d1bc6004841b1c9a0f4c1bd437d8012136c2388e4d06f7039c2a44069a5424bfc1bd936f0ade08849c691c70be6453c03485c9001a00441c7837d03860b5c21e847f09b601b400485490de2075407387208a9315244f04721906a102c5948721163106d629592a10b6e004c93683a5008a18c40bb8fdb0ade15ac30282390f3e18a490f849902260e040da8d4e86970d2c2778b2a90d33c542e4936d0771219e00488f8832f011c0cb452b80264a843b985b7074a01142b7852a80030a54000486580c21e2242ec20f0cf5215e0d0878887630ec414943278bea0c9c14746778ad64a8433b484f9d7a038c791483594e6102c4de47d793aa27844eb89e70fae2792383c8352169176e2ed84870e0d05e641c81790749138e20d888f07ae138a424c535077200741874847847e08dc04180c5043d20b61c883f48e6712ac25886788ccb169c10c823689cf11cc1d244df89be29442738a5a8b1b1634520840117a916361fe840b145d0a76a28829d0d3115268c589c51456131451644df89da137c52a417982f21972295d2990c0a0cba280c381269a04f2142c2851059137626e84eb0e65105e0048500811b0d0c04641878a561632011c023030d0cae06b92be85e7070c20b42898b9e0a22101c2030a9109de3978664811b1d940464015802a18b20b7c20102dd093e10182f2831b002413b4133831a0caa05ac1330c59026604c80b5049d20f657f9301165d20e62d383a50b2608e241acf9b05a24202203ceff1ede27842038b049063002456b89e705422cba415cef71ebe112c7ab40b5881e02d2414c125023e009a40dc0610bea4f8240cc061051e4f8240ac40b150d204e4f08b2705522be2407c0d903ed1f6e3ed903e90131a7c07d46e5901e1752144c2891089118626486e508c11ff63fe8805881250823fec9e1081a2c9a3fcc2f1046d1fbe53f8236850f1cbc14347ed873a1fae1cf823e8e8b1d1476947e79fa20f1477e44cd899a0b0a357c3f307ea1cc435747e186860ba414a427d885a09f413143f7844208a4113830707ee1e7c3f047e38e5614a48ac47e187e60fd403381548fbf1f7c206840117d51f7e52e83ff14711f763ee840d08022f723eeca4b07fe28c23edcf7b05a63f823dec39f04711d2e8568f9b089642d206ac0d50f79017e0cc818f00bd10663a584192042154480e47b987a61ee23c6c3130f1a2b6c259432385d20c8c03e47818f0210242058a5e8fab1cac1fc47d38e56046c1fa47678ece491233fc3550eed0a9618c867f05491f2e53d8a668d5f06ec28f468f8d1e1aba3e2c0e701ca3a3a3e1c4b315ba0c4a244c31309120ea2217cc6b057e0a2c21747bf867e0c040bd8238851b104414647bd9482296c2728a50865f0c0419746a98eb21aa2034c06905251eee587918302251ee684c90a10886426a3dbcc89088a328a3d9c03100763a523d8c23906124dea3d5c2e518d51e9610a86548ba3174433d479f84720c1c9bd479d85fe19523cdc2ed06251e5611c8793a26e044a359c16b1ad11a6e359869a8f1b0c1c18483a9875212ca3c5c21504711e2692483db07a63c8a3c2ce971d720b44761478384720c240bd4535814e3512093c381024e14d408182fe8d371a6c51a83ff26e91e0652d840d183d1cae069872a8edf019c1fc476187f2034c230474da18a0f2c7994381801e0e023a5c4190abe1554883474596e23b442218ed68e67103c60d4727858a2b9c15f42878e6e1cfc3a182868993172426440018002142a391c40f18011c7e8b38d0c8e3b16a48f64197832e16ea38dca9917e1111e22387cb169a3d2a388d2e904991c2e24d81588e0702940b346fd8a1a47b2134c84504d1189e02685d50c4d1be68448f2107c242322d1c5a322e51bc60048a628dd71bfc1654117817a005c08b46e98b6e08f2368c3d30a6d11363688c4486ff11347d8837f1f7d124e2498e8c8777029c1dd40af876602ba372c0a700f11b8e299914e8d4b219c35246d9809240c2339c66b0ce6142a368d07910ad1b2e0718f3e8397072c21a453d8c0a14f226bc4d7173e437235ec3c721511ade26682c686df14a41b746b18d7a1ac405b81bf0fa11aae06688448d4f133416445c58a520fca233c5410b890e361c684668d37103455a46998d32102ca3046998f56289a233c46722020f747a2468f87fe) (ReplayFast.packedGroup 6 0xa74199863508fe0cc48af879c853b490407791c70a62333c11083330c6a066c3b384b90e0a0a640ce80b90e820ee415b429980d600240f481b5023221645938de115f508ee24587ae83d30024047806b26e1072638c92050d1906d6004829c832300240308af316261c1414f8aca81d747842cd408f811e05a404780eb0342468a047c08f01d612ac0da80b1017608ec07581c9039a0cfc25581e9032108ee10585070f2107a60589349060506d68d180eba822023c07581a105b103ae0b580eb03d216c4117830724f603ac04781e9233a12c425784ab28223534035823b036a1cca11dc1a7011e066c05c84ab00d605d48c1835b04ba0a64580417580d604d608980f5801203e2075c08f03d203d411d8175024204741a680eb026a064c0a5417583d205d207ac307095607a4077919d033601fc93d80bb01ea4fb4152923a81eb03d46fc865c85732f5c1fe8bf8854b11e411c4105820a08fa14ec68b16250a3616182c504ef004437141af835e434481a82cd1fbd09d618291b083a709dc03e40ab81560ee2005c52f001506d638485d08323069c33383650e6a1cf438c418996fe01f207cc39b111501d607c8074827703e409d81d5144d05e60e381110e5504ee07c80751539049e1e9909e821f0af45be40af879a3b52028c08700a2128424c838f00a2126424e84a100020e640878087045a022c0418227012602bc09d83a90d66049a09dc3010f7635a49a681a50f72295a057c227045a004c09d878d07520c4c244809906420c7c15d80270fa61cac057413b860204ec0d288568277044c199832d08ce0b12093d16f170d043e0438051093a036e00487fc810f0144000808b0466024c0098729010e043c2808233045a04ec3098481044e0e6425081271c8e036c01e87db02f2214442a877b100645f41b890a508a63e5a09dc2b91ff2155484e40db81b63ffa093d095207645f44068855188a4272043c001046601843188765021e021c08780010466018411380511c6a4a645f680090e521204045809300260c4c28082db06da1a448af82bb0a7a219c05a865f106a04641cc8fcb0dce3dfa087c49900a1036e7fd8fe11cba311205ac0091605014605a8051061a0c24000808b044e024c1cc86bb095a036c087869b0e2e0ec43a38274821f02d42f840db8d9a1aec0c440b580a200041198083179201842ff87470ed649b4184808b0126004c32d8117021d0146000839900a1021e2b592a1010d01460288001012612cc92d85f1016a0144000809324b612ca05ac0510002024c11984b31c6a17fc2c580510002024c11984b31c6a180c042874702ee1ca41d38613045a022c041822700264a8406d82db024e02d4587819081b70c4c96d81f1034a044c16380db0d6d043e3c4806d033e212205ac43923ca04ec5064051895200041cc80510e2602d400080510116020c04981d30e1a1c5c1168227002613c4107828d0626215c23f8113021e0b242898c91004e0ecc0da428d8e2e0cfc1808275822e1e220e9c00100a202d4030822709e2083c0e983311035074e19f83f6816b00041198051087e08b411380930026184c05a85e70bd219ac3b6871703a60c4c16d88570321074e19980518952129402885f0836b0d0c089847f057610841918513051a466a0c4c06127c20c9c26740518cee00041198613073210fc11682270126062418982db00a2064423888568323106418c87db02f2214442a91511006258429d8ffa80a3000404580830026196c1198177073201840c8847108be068408f84d500a10646000808b0106004c0c4865b254208cc0bb8399045a089c04985d903a611fc0c88c930236496421e41918012004c3cb81b5037606448ae91b30539074e0308009066a0c4c21f801309b6069c2a484e3063e0aec8b687d5053906269508001045a08cc20c8613087e022c1138093067e0c0494c8117010a0a942da83710ffe1df40bc84710f1105e63ed906b064901463ea8710800305e40e980010b7212841d2830904721ec49be818900de09d4370400183a605e42dc83a50d9a1aec02880130ade1c040e2820f00010e3e2b5885c82f3014407b817924b6074a160c2210f25065e030859d27c105e60e980510026138438687010e2e0e3c18384ab094605ac0bc83970b4e16c40cb8b87058202621d8c57d10b5065e0308a4327c2133c12e83450d2d05e61c784a309560c1c1d283b1107208e40bc937d10be065a1d8c1d300a20c1c247438f89c2074c009831306860e3c259869d10b60ec41cb82290f86170a1d8c05103a61c3438084e106260e3c259869d099e0d0c14a885b074a121c1c28b0701321e2c9c68b0e871f138418981d30e021c34028838f0b4e16c4114822f076214ac0d085358e2e1e22295c05103a61c34380831307621c5c23f81130fc252321d8c01300c24f842a685cb051d0e3e24c84e103a61c5c380870d00a20e941d8885703a61c5c028847f0f2a15bc1c7914e8763126403093e10f4a0ec2270c33303a506261108229074a062432e437b86f62792267c06127c20d1403e44c98f8612cc18982eb0929123e2b781c506f90fde3a4885a871f004410785ef087a17245d2437d89e2083c25d869f10b50dee00493cd16590d2e7758f2f05a23c7a160c20f231a17120e9c0510be106d60e981a880eb077403a405180a2))))) (q (q (q (ReplayFast.packedGroup 6 0x15d43bd80a3247600145c0829907ce0d6a046c0e7011a0e447e5408d801204549a48f78810f02c43f383dd1fbe0d4402bc0871f920e7402b862c810f015c1ea8fde80af16dc7ee8fa10012010c74f806b0c26015c7bc823f03563f2c1c8808680af015c9a48efc80af010c74f85b700ae3de47d080e1011a08847df408d9f4215bc7ee80431d3e184c7bf80590b02145c13c827b1f1e0eb4139405780863a7c2db8fdd0792081401585d900d6004c3098fa10012018407093ef03561e9c7e5823f0f92164c03782ad055e0acc13c879f0f6202d410f8629137a02344f383391e9a0cd436986d509b6352c02b89de84973c5c67940439f420ff4428877b07463f741ac8fc9072a3f2c2bf809100863de412582111dfa00141f483f687fb0e8c7ee83591f920e547e5857f00863de46f48fa086b30e8c7ee80431ef200f41cc8fcb0afe0d621fbc3cd1fa1010e111804307ee1b943f3809123490fde1118fa100c23e3c14792b91f42088c7bf827b00120e8c7ee8fdf0c3a18b456943cd807e40c21e4c02f1efe16041acc2111f410ba61df918d1fa1031611b80c5150109ae2f385e905d212a413585b70eda14d2174c3750bd216dc8a7839f04720dd42f4914f08e6116c25484ab05d21d942db806b00261fb402281770e521d4c32882e5226e0d4c13e426b84d60ba63a3812484d701ac2f485e70b6e004c09286010c0a180c030867303420674198826b2692071c1748359099a0b9c3fc435980d6004c1ac42e985d2044a1dcc3df0d790ece39787370e7e0cda1d8d2c500a10e9e1188ebb0ad215749528f9308a6089481c805918a6471c8e7439ba0fe3e5416890a08513515c200840b16090306052828911a603021c7c3f305120fd21c1d0fb2212112c7e34135a69204d41b7c091037a0db6011823e85c306843c8424fa692142209ac70d012203bc09a8091037904d609a809100460b8209ac06b041e151c10681fb03fe170c03e836d0ac607fc2c4850b0b920dbc2e184a5049e0894048806b01de068409a436d893212a40ac43518b920d421b0c56b06c20b2a1b2c76125d10d862e38820865f114c1c142ad868e0cbc13c82ac8423002425e8de8800300041b2900d210e0d84868836d21820394799864d07a60efc86590c5034617249b2821086db000484380e7071d0d860008365201a421c1b690cf00120d8486180e51a6a3ccc01c81a11f5d0d861b08001210e039c1ca8ec486c30f54860400186c243040008ec50122022c1eb83bf1e6640c4862400186ca0db41b090c11bbe01cc11f802300020f54868436186c20e3e1cf8ec486c30d94806908706da433c004811506c10db684383a31d8a0db41b2900d001215841cb90c301ce1f620d5c555089901562aa805503550dc6349863a86db0e748604365900e43041b28f33269243441ef81a721950d96058880721820f8c1f0874d21a2432c2b78dd8853b038c14e43618722430a1a6c22d00450cde03e82cb257a14fa193c72b24a107d60fa81e10965064611781908033004c008801919261e5a164cc9305910c969f081128017002c2b98638864712fc05481a8847708ec03c432184b6095429c85cf068a02da01ac035005e3a22182c6c72605006e1b0801a86071bec6e742e98a5a0cc48af42d980c24cec9f042c783ae2a5a0e9c6790dfe074a160c091004506c634386d5082a4c944128827105e21340d884c0857b117c9a642bb867e4ca433c802285572df41e485c105850a9616182c5003a0aaa14fc80b208500de306803684b30adc7378788849313f42e8420187e60fe40e3846083fb01f417482be8323089411886e882eb080428681748313048408e8201004e196c381417584b6096420882488223201c02840f5a6f61dbc10f40ed85da062203fc75900fd008e01180ee817301f417685bc80470684011407f8eba2cb2011c0ef00fe40a41aa8301004608bc03580b9233e05d41968726817307b40d3851e80ff008c114822f00d601fc92d819b03c602e419881a724f604d48af835b073a11fc12e8191056d01fe01185b9011e0c4c114822f00d60cd40f1927b01ea18d403f85431aa603b409a40f583c6069c19a8635248a01fc2a1872f1aa60bfc076c3350576108a032c1ef24c9008e077802303c604440358239033618d48e5874124b60cc43d581348047078c8e58111047202ec011830903fa1de432e4023a3960444076802306021972011c11100d617c40768577017608e40ff81e301e616b40cd86350e82107c8e5808f06260cd489b82ed043a008c032877710660e92076c1a70176044411c81ff03c603cc2d6819b083e472c31a80f506020d5414f832d0b7a07f437680ed247503d63a0806b011e0c4c89b842b054a03d416042a58a3e2e04396853104d2353a14fc19b03da467c3df406580ca0af403e429d8c36188a14cc46d074907f6297866882972b5c57f829f165d0446077934901de01240fe8ccf238e14bc14e9241022211fc0a581ed01e616b42139478829711fc31a819b06ca052c06785ad084e46f2088c6350336490414e80ef238e14cc667804903fa023c14c81ed262e0c0496d80f30b5a0cb4162880102210a6631a91c70a62333c02481fd06ca0cd48e585ad108a1dfc0478299248a1cb4366833706250a6614c82b6832301ac0c8429d81de333c1109241240a) (ReplayFast.packedGroup 6 0xd3c3f9886b104e1e642578a830c2612745ae82c72662522492e855104950926042927e836b00b420589f082a72d8c016840d13e1037602c80f2805b46ec0168271095a2d82016c1b5011e2a0c1248b6500d62d8c3af81d701ba09c45b0862107fe0d3c13287f3025e1e6441386a302a64cc4016805a84e301ac2048b62836b01ac5b181b508122d820dac24916ca01ac1a381b5011e2a0c124806b16c61d7c0eb834f0fe621aca448264849309c4187833916ca0b4404882490cf22d9c15d865905c2424a124c09100d60c743b48023057240a412442d185a20ce413883330cf20dba170c00915950b46187808f0e760ce45b28271012240a416891d9063a2d84a358b6685a301ac15d82e10ed215cc1684339a65209c2187d27904e309c4579806b176a0c3c2048bb2861f00245db806b176a496c33c8bb90cb2177c265427184e212b45d9427180d610245da4265893a49c45ae405b99e6016c67541c98e960c3c7cc8443000903ae10c80ea822b004c11c839503910386070811504ca09c47c69075088a41c219bc2e508590c3e3a5844508a242c20b6c3d707aa3c42018c03102d90bce01883b280bf00c402f400b8062002a0e9c03103a50ba6018833683eb00c40fa42e180620d3216dc03106c1008e0188022840300c4100427d806209f20fec03103f909260188248817300c405c418980620622168c0310ba10a6e018829a820b00c408242cb80620df2160c0310b31045e0188116856700c415942bf80621baa0e5c03103950ae6018835e855f00c415742b580621a9a151c0310c910a5601887ae84f700c433342638062173212ac031088108ee018848c844b00c442d421d80620c3a109c0310c8d059e018816682bf00c40af420b8062098a0ffc0310d8107ee018841e83f300c416541f780620afa0e7c031056907360188294838b00c410941bf806207da06fc03101bd06f601881ce832300c40df417b806205ea0c5c0310e81061e018881c82af00c40ab41478062051a080c031020102de01880b6816700c405940958062025203ec03100f901e6018807881db00c411d40eb9db2061a074c56f0ada014411f40cd806220da065c03103c20cea064c62d0d35030601885ba81770b6c8c140b1975a17541c7400790a21ed48a88006811b00c407493a50046333c0d384d280b303340048059009202341108225274a02c466780e9074a087406580cf019201ac90f8163090e12641018833161e09a2058c0310376070c6fc817a812f0e9c844408d80b2012410580e9054600c41a6823c80b300c404680590d56033407480c9012e08d406080230a8209541989238812f023402c80cd0452175400487ed0985023602c80e9047200c43558539019a032446980cf0376070c03582f3047e0db415980ed0e12218202cc0e903f2002406780c901ba068404680970456130c1ea83d3076e40047cf85370ac2131c857844918a6062c02c82292079025e1ce808d8062068406580e9019e03340e381c3047208fc1b681ff0176069c2118537011a487c3148b72811b02342b884e7247502361e9822a8063025c01881fb041a02343de4097900e00c2046c39d006302346cd80310122023404b8031045a06f405882e080630234625803101d607ec04b8597041a08e40c881bd80a212da0c8c08d016206849d284b50c2d00c607581fb012e0d0c19f80dd011e4d4c018408d8e8e1cd40758597011a02c40d0879103224d24315822d096a07ec04b873d06861d0c19f84cf274a037404783130d4200c46278c3905a231da0c8c0eb0b2e1cf439a8743067e06449c484ce832301ac0468d09001203ac0fd83451aea09ec3108ad2811b1cf439a8743067e064404684ce832303ac2cb938881d707340e280eb068a0cfc0c887910162023431b419181d6073439e87350e860cfc1188191037a133a0e6c1c519a203ac15c93911b7a0b4c0e68d108573365c0e682cd1a2107361178d9a838b03ac0d081c5191e07346db85b7012e0f841e58dad1b4e1c5c28841cd812e03ac0e281a1093d07162db81a1011a1cf439a8743067e133a075c09701d607140d283e11cc907160e28d3b19f2073473d9391059a375a0e6c1c51a760b4c67c41c581d602c46d98df70e7a1d1c0e687350e860cfc11681c51d4a18ac26740eb9b6600240fd8341068a12d46588dd71a12362c13d83a1158900c602c80310aa61604075428981c63cb2136c6c704d904ee09d8f0927da11b41ec8f5a82770f647ad813b1ec6333479d413b82760b4c77c413b87b206947ad40f981f201ac144403786d600da03ac13b0a3201d2142c06705090ace3c1823e855f159435842ad807e1f4a14ccc71085d09ce2b185c90b6e17ba134c2b908121a0a10fc3d507a60efc88c41159056045400284451eb1045622184511de903865b580e11ef2111481540e1888611447b840b5971608fa046c0912345015e2e58cc904d1010e2b68c5c800b010c7ef800507aa3f22021c043000a3f2402b82e88087010c05a808d047d02d668182c1000a0142046c56f000a3f2402b93491dfa0f2c2f785c91fa100161ce8004810f463c35f4005800a0e7c74f40059f42039c7ee80871dfa02347ef800500ae187400489e2800b3f740438efd011a3f7c30e854f00960024039819b07223f2c5e28115188a0f0c7bc88511fa2)) (q (ReplayFast.packedGroup 6 0x1c0406383330e1a133c05c400d86620264055801101be031c199876501b209ac38b87010bd2179c2db80ad044a01843028051247600340458239026e0552056c0130e7e02b414381fd062607844d781a90646072c0e192210226219c070825c81b315e43b28099018e004c06680610972180c27d82550c5d033610985a304bd0266063833324b6033408881150662047c8af8111021e069c06680ab01be031c92d813d0a5a457c0e480990bf60c6406c93550da104f604e863e823f02ac06f811302220334063833324b6045600493e101b2101a088c0cd0156004406f80c7066609ec0b0831305ce065c089410f8e1a004406380cd06661c040ce810f00fa01442b6863f037a0bbc18981390595043e0668b6d04010336066826b018e0ec2066c0c7002603340d385a2819b1d9408740ab845e03343b280ab2692043ea02862a815703343b28807045e02ac31580610972180c27d8b910261033640380cd0012031c083d25b0ff90336055822f045a0044063925b019a041a086c3d52141041e1d280130d360e141c484b309b2130c0b0804907da032a066c0ab0442037c063833324b6140c23f8655240a12e4198915f05fe1a6c0e3896d0db24562055c0c7022100463b180110d76073406380ab0bde15b402840ab80221aec18480c7002617a413583310e020894055854b174a014425081f502ea1942008c6cf018e1aec0088807019a041c086811f00220cc418480c70d76201c0668107021a140c0fa8268821b1d8c009810f0229041e18483310a660b1406686950022201c06f80c724b6044c00480eba5ba101a066c011100e0c2406684b9033e06541cf8584819b0ccc008880701be4cec063876306620c240fb832480231aec19880c700260ccc08693b300220b6403080cd016e1b6c36e80ea8023043418480df00221a540838112821f086414d41078ec60cc4063925b03ee457c25c8609034e14b458782ab0bf5004608686bb0ec60cc4184831101be031c009833304ee0b0c0fb842d0f56457c008801d020e12e40cf82390a5a2c3c0878073027a29b41a48af284ef0434134c0df02250436198830901be031c1998221021a0a3413482d90e0e0b741ef839a84d312e4147829301a20c0a086c6bb021a047e0308212821b0c24146850309f608b408684a1023d043628184db01be031c199925b034e04343c2411f886e09dc21a410d961e1794071834a81bf047c06f81a1073e06941c640df818e004c08f80df021a06841998199034a063c25c933b05664f84134852f00f611d420e42b386620a5e063925b25ba1a6a134d3e1026a0aca086c5af0b4a1ae40d2829a81bf047c0638013034a037c2d1839d01be08a408f81a509720cc40d080c7066609a48ef810c84d30a3c13440df823e069425c920506620684063833304be037c40392a5044214cc9e4816b06260bfc0e3819700f5037e08f81a50972097c0cc83310342031c199925b02d608e418982e305d6037c5be87fc84d34f8403d411f818e047c028420f8242032a08fc56d009e031c009925b27b209ac08f820f06a21f8c34d4201818e01420b2c1e10242048c0e240a5814a4f9a087c71900fa069c087413782260b942844135900e01ea078c1370195033e3db82971911031e0f1927b24b6078c934809101f203cc004805924b6078c934806b06621c4c38b80c7041e068409a8113170e457c15a847f019e09a2063c1e32692031c07840b9a4b61a6c05c856f018e12ec0b285ee81730cc492d869b25ba083c380870d0e26004c100805106a215b45b6832b0b8a02e41c942018a124f2421240ab8e6202ac1634029859a01ac01483cd0086014416a414581f200243c44029859a0e642e4806b008601442f9856f028a4dbc163819f0402311c26384f90e522f241cc80930fde00a43088868859b17242f9814500d603a2163c5c9059a010c16385f30ade01ac0288061034a1422166c5c90c06466402188648157172403580130bd21c5c16680610c06152c1da838b01564664478800f24761e22166c2730c61080610092e8858f15ac1bc42bb8e5a1d946a7429f8aca0644285427188e6141a132c4f5030a079c0d44135826a4b120b6c16d053d092e1ce8ba084933b2c1ee8e8c83eb0b0c9dd82c482eb0ebc21a40e1873a038421f84af03c205d402781a90946070c258839103ea0f941fa82490e2612bc04780c8849303e400481c8836b30648b9417582ea00660f0808f023a00620bac0e1087e141c91d856d0972097c1c884af011e004c3ea869a81c30e7421f84af0a0a078407085f127b206a40c1933d0669038621f80e1036a0474090841d0a6205d400b8188836b038469f843f095e14140f0808f0352070c41680c881c310fc257850503c203840da81a907220f920dac0e1087e107429883bb2276059a070c43f095e14140f0808f002603840d4811d0242178403c872b087e4fb45be80f881c3063c0e1843f095e14149f684a3096207d4416867901c203e2000c2cd05a600020a9c08f0026022404080ca805b054c256802d13e2102c5b04153836a2d140a98249267a2a0a124c1b5168a054c016824916c24b6c3b9884324fe499c2ff80510ada4e4a124d49d02a606d45a28773005a27c424e8b6124da10145a841b5805a27c4200802d13e2076c5b2875b02a606d45b087710492) (q (ReplayFast.packedGroup 6 0x2040058381001a35440278019018e004c199925b011208e40458d6906620ea433686b5016e0c842ca828f072a4f8400840898032003406380130b4e0abc38482b8810300346a880c700160064199808901024f8433283810026496c19880950cda0bcc05b4095a7c24af412d9215080d02260058381001a354400c833306621c2437f81a1033201f40248b7d006208dc8a180950a410206027800d1aa2017a03bc019057d017e3f68010806308fc11c81ff0f3500660278019073a018400840198016003406380130032182c303867300ee00c4040847d00bd02061c080610e621cfc00684fb054611f4098403180ee003400c80310e2a003406380130c8614a42b8805e8063003403b80c70026006430586070ce617e4307860300c2002c199925b06620d5c04085290112018401891c08113201c01887ea810315c42b98b7d0e2a033c2fd40778032002c03b8533011202940d08080814b002c0ce8193018e004c00693a50c16181c33985f90c1e0ccc052827b1646040414a8ba50286050408d83130209029600680c70026182c303867307de2e94649881681130cc406382c88103031c009800d274a182c30386730bf2018439f833324b6156418984b302862b0203bc0c7002600349d2860f0c16181c33985f90c060ccc92d85290342191403085590063190c39f8b090991006631680ac801702a4052873f0662003403b830726be002c0c981a10dfe1c249d281e1018e004c00c8031010205cc11c816101f500c6183860f075608e404481790061006605480a500ee0c1c0058193001a4e940f080c70166183c1d58019047102ce00686430152029403b800b03264e940f080c7002602042d980ed02e60a2c11c4081860e0eac11c808102ba073a054c0a500c2013c1ce8010814b01dc1888307001a1bfc384819100fa02943858048814b002c00693a500ee128c0f0800d0e12064437f807d015206f41838311018e1a7c2c880a5047102a6188830702ba04e40ac869f0b2208e203bc00b0326068400686ff0e124e940f080c7002601dc03e80a904f6118c0c380b30142028c61785d7018a161c14f40b38dfe1c2403e81910a1a00fc15f8159047d01de00581a1018e01dc054c09d0906029604480bc80ef002c0c9800d274a0784063925b00ee1814307869a80ef118c0af810480a705ac052400b809e003406380531aa2201c0878709062212ac00992bd0016017e030807a80a7013c0f0800d00be043c188833109564af4029832316f9014e027805f021e05cc4d780c724b601dc029926701c217ea03bc05f009e003408783110e120c1c03b84a303a501de063804f00be078400689af035205fc40b925b00c2499c2fd8507019d017e0b58169049608fa027c7150019012605982b8803302240ae80c08023004409390b280230f541ec909a801b00440d280110e2e031c00c833300924f840088503001a069c28493ed09b101263e780118032003406380130022012402f804f0eca11642db8237047e018c03b82c1010a1422027c0490022003406380190666013a02fd205001a012400880c700320ccc00984b9019a013e9f085088093004400c800d018e004c1998049009e481425c8331019a0a349f0863c809f201c008833100920034027828d0c79013e0088019001a031c19993e104d60dfc43340498032031c00983330092201c02793e100c20b02027c0492692003437c40498032003406380130666481425c8807019a4f848e080492112423481883c72115004605a804f002206840638019066602a49f0839f00f5013e0088199031e06840638013001a006419980a927c2013c09a80d300f2041411a823f08c60bc41c0807b08d21fd42b385f6809f004419881a1240a031c00c833301524f84006805f009e01ea02fc199031e035c952805f0172041206bc52f0a66320c9e482fb02f502e610182fa80230064054800d016a1c340c781990e024e3405c823704160dc400881fb018e004c92d869d05ea01e406988290b5212ca02fc199031e017a05cc563015212ec05c405f80be04fc08240b98342006405a80c7066602a49f08013231a456406b80d310524f6490540b5a4b602a4063869a8153049492d84b90c0617a4135841d03420512052c169047d02669c6823e803302e419880d9013200340638013014a12e400c828f0522085c0e380d101261c7200cc099066203640f091df174a02a41918541016a12ac00c843a816b031c00680d901320cc48ef80a9021e07841918253016a0ccc296825d01bd02d6009804b01261bf2054c18f023a04842088166814b029405480d9001a1824075938d031e0474090841102ae02d2075c09901b20034075810f83c206a44b681c302a647e2075c061049d02a606c81e10132003406380130bea0a4410b81c3038e03440e8871d0352022406040a581b2078404c800d0b961b7c05280a90352055c9c680b481bf290c15840d981b2183c30280ac81b3026415980d906d245ca06cc00d05660cc422c80c70026496c13585f5043208ec25940b98eca4a0204cc70f0e2e0cc48ba8296801b026419892dd001a02b6063925b0d3502ae0dd81e128020a4a04cc0c7001a02b419880990156496c3fe85250d3502b600683310156037c063833324b602b4380870d0e7e07f4089800901d64f82056c00d0023) (ReplayFast.packedGroup 6 0x3ad2007c1e1011e12bc091800b00ce0684037815b006e037425186790cb20064007838721da076c9c6805712ca2782007c0db095e002c06e8a1d00de056c01b80670152083408e81230242023c0098b49177a1a1c06a821b01e2196c2d481890e56029c5d485fd001e21dc7578bc30e3e459c16b84390a8214cc0a8400f96920cf400780310daa2e545e1804d226a04ca06ac68717061f1ca06401981ba196404784af001602a4106806700de056c01b84a3143a10cc06a84eb01c2288c343801914021f1c0954019811e27b419e811d0242004c10d80f10cb616a40c4872b014e287c2fe80df0de6218c00c40df8da61b5436b8a2501be2842070c06701ba10cc06a84eb0cb2077418d40d5801606840b481230cf2035206fc2d7226a013206ec11d0246048425781e1011e004c0e2872b25bd036e09184af011e2fec5d98a4109461c6a06ac08f14422edc32c80cb8d963b32033c5d9015205940d0808f0026019c2d480a704850226037815b006e02a4005811d0246048425781e1011e004c3958167019604240c2821b23660224391826081131f2c8fe84dd01a901be25180a902b60474090808f002601bc044921e815305a4038823c81131cac10740878a820564131407180160e742d885b7034a06840644037811e004c03881d0806700dc01940778ebe021a01ec03d00ed018e8dd81e880071394001404180122cca013c7c5109d00560b483a3004e0e0400a402781ba036c23881a105a900560b4804101ba113c031839901be004c01380ff057a002c41480130be24a8439480150112125405440df8026051c01340dd80a2036e23a935681b3148c03580130ad64dbc2f982db0aad035e06e80ee81a7002c19a40d18ae20c12067c06b016d033638b876681930e346aa824c80f30a4c1758078818f00240a5407d80fa4f82062c77503e2069428f40c180120dea05ac5a1085100ce3068f0700663db2012c12f004902263028603289102068dd80da80fb46ec03e88110622031c1848081025a031400580bd103e1954521407da37601f400580bc8103002406089d280fb1a84377877723760314044807d01021fec0ef87f71082115424d8a4280fb46ec0308313032e0854287869d01a20a3c03e85d3016902068dd80c500120202044c0c50012022417b89dd05522c6a063c0090f9a29d2062c0091025030656c82a915c102f6004883c816345349c140ab8d861c5435640a188ee002c5cd402b8056153c14e409f807a1eca01dc03b00723aa2043c75b0eaa308a03ac3dd0275017e055846d08b60e441ce837506e6017c8d989870c06070c03a83650c5901d6953806b0026160c364808726de306202fc39108b611b4055839d017a02ac1ce862d003a11cc23a846d013e02ac1cf839d094a12a42558373014201ac00992a10a9603e497485d925be4a6403a8699143a02c426f805f1e5e3bac169818c80bf038c1e7805e81633ca41e290a681570e4405584a50d36030400e87fd0162201c5be40c186a22db41f940ab803a0e7c077409f894a027c0058009072229bc1ce80ab01f1027e004801d013d02f6316817709a213540e191b30fe1027e1cf80ef0ff900761cf801d073a333c11f404b811a03ca00ec04b04e2008c667804b017a0e7400e809f013a06fc06281b904f50076060863f014600741ce80130096126496283270191030625681a7018103160de8ab904fd03061ce80c10472004c0258271001606840c9819d095e07ec252849d25b64a7c08b8ab90f160b9413d81cf02f2104c0898a890f9626fc3d085bf14b219842778456818312949f640bf81fa2a8c20089ca8173287c1ff8a28816b0ca412d405d816a3ec41ce805c816f002c2f8405d9f2602d402e8fb0816b0f5c77783d3034e3ee2059c7090321017602e839f1d35017602e8fbd07b20f747dc81a71ddd01760048fbb0c420e447d981ab1ed62bdc7dc83db07823bbc02e8fb4815b126458940ab930e00a431640a99c6a12ca052c12f282502862db826b0369025613592a08117002485d826720a901de0178b4680bf3a440728ebe809f039c1444047808e086c0a18163037a080a024d1370471005e2dc9358801b01ac009854a80170034389925b0666031c0058049144e005c2068bc68093002c00b80c706662052001c003036100c600193428033000c440400f8006212a005c00d001e19bc92d83330062031c00580750032194c024868116be02fa024c7090dfe01f2018c0c7002e002408340178032163a007c0190b1e013c00c800b001a194c063833324b6003c00b804900ee0cc438482b900fa00c4340808b00be07f411383a8811701d44088cc301132be4040c9d7081e2bea03bc6ff0019012603b800c802f006400680c70026005a007c019001a031c009800f002f15cc38486ff05d1003e0048081009e006400680c700260ccc1988049001e005c04480a10f2e1c2437f819103f24af433d82570ae202ac8e04089801e00240068b7d0a6e028c28383b90455012600c800b001a031c199808916fa1c2437f804900fa3cac018408986620064006825b0dba07e495e4081810200346a8804f0016031c19980890452089c36382e327c2022c2b880108117031c199800b001a354404080890452089c92d86c705c64f8418982ed009e022c1c88010811719ec32184c88113)))) (q (q (ReplayFast.packedGroup 6 0x12c048808880b3012c00780588047024402586790045017e30d80748097078c067804b00b3024431a819b01ae062c07c404b8096024411f839d24d2024402f81ef01e60164031406590621964060404b8016012a022d0dd008a4222025c09101de033c046804b0122100a010c009227a0082025c0cf012207b4025926880c702440f7919d23b201ac018805f00ca12441ff806280bf01ac06685f080af11cc06840298b6e003431640158be20036006856b002900360288029001a017c043800f2112002c2f985c9054d0056014800d00be021c028807f00d6003c2d5856f074a0054284400d80a201fc035800f011e00342d5856f074a025400a80610a11003600592a1005200340438057012b00a4043808f00a201fc035800f1c6a0e942c680150bd9023e00592a10ad6003406c405f80c2181431287390e6201fc035800f00be0e9400a8095001a15bc2b58237026e211a043c009256a03e2014c07f0c06261c2db86310eca00a203fc399001e0e441cb800b00d603a411f85f304120522023c55f008d01be173810a80cf29f45c784c70719018e0048ac880a315b49db839f001e37f2021cc45241e2144200859e807700ec7b6401780c60e7402185650b6e032402886c3002e0e5c029869b07f602141fc81c3247219e44308a02808716dc199805100de014400b8397175a1a6a00bc4a5072e0e74361856500fe018c1c68043002e496c28a86750aae19048c884d5036e070c7f8851e802f46642a08016808716dc0288063072e1abc361839d00fe1f7c24e87dd0d0e12bc05f83a30086019c2cb805301ce121405c406f8c6e014a036c215010d019e25292db0d8a4762028c3a301de0e5c361805100da014a028c6c3073a033c02884d309ae11bc95e919880a3019c02940458012187c0104043969e02ba007c00b001e023c6e6400f814602dc2db800b254201442b6800d253202640358013008a0aec5f6936f0be6003c183839f0091003e05b85b725322fb4189800f008602dc035801301ea0e4c03740a3803a014204cc80700a1010e028800b008615b46e692148087026440380b701261e1c1b38219001f024c00780b7100e0d9c0f0830b095e002c021856d00d6004c2db8177095605840698183021206a41428d15077a09ba04cc0990ada02dc30280a3062611ac10a81c70bea05bc8b640a39dba02da04cd009016d023e2b6805081131b1c011407f8b6e16e407b406f8a6215042e485c480db02141234067872e08cc2dc85b7033603bc011806d139a019c252927103822a8415c40678466066c0778067004501b60518085048e466495e846f00dd019e1cb85b9001201b40518085048e46642a092bd00ce01be22e835a80db273407c40638d86470a02bc39d00ae0964008405780ae0e8c077839d019e130c8cc854100c6019e23780aa80c7033c011849080af0e7402b916f06c6004c05a85c9034e01b202bc39d098613648cc81a3235615042db869b094a13cc3e886330d1d014e1ce805300ae069c26c40578b6e45ba029c01104e60ada028c0cf00a101360048020808f156c5a940378206003c9cd40318062014c0238a75009a2cb402b8b13023200dc58d93bd2515015e0268b9880a7013459684ef09da129c589404d806e2c6c0238a7500420134593805315f610c498c4053809a2c9c92d8b2f00a613bc98c4053809a2c9c92d8b2f006e2c6c343832d15d6196436b86f6809b00c43ac804714ea00dc58d8671107e21ac2934047809a023c4024037893a1ff401b8afb2052127407c4037893a2c9c8c584e901590086010805716350086023802106022bec1838a7503ae00dc0338b2c804300dc5968021164e476457d805327c2018c0eb80571636019e3438ae30061015e01082de80a7011c0308021164e476457d91bb13c6076c9678681006e2cb45718ae8808f0084593925b00a6011c01093ff164d014e5978ae100422c9c9fc8b2d03664fc2026c4af164d011e0108b2715c24ff40108b2723b22bec0058b2f095e29d498487f303ae1d5418b4037a51600860108037095629d201bc03700162cbc969946b1659008601092d3006f00dc57d4021962613a4596807f0042462c57d830b060229d40a68ae080432cb40268ad3006e2bec0298b2d006e2bec58984e914ea00844f1831d098a2cba010cb13165a13a453a81d90a3620fc3cc804700422b82023cb13165a13a453a81d90a3620fc4358799006e2bec03f865f029e04649b58f1b0d5204a402e8b1b00e607940d2868105fa011c89f4053962613a4047809303d649f44f184a30ed207740618b1b165e146c343865710f620fc41d920d0e4a1b5436b886b0f82165c5908aeb15de0834141812b04822b8451d835c809b2cb4589803709d246ec4f181dd0a3620fc435879915f6214c570804d004229d2026d27d0ed204ac5974037a316002c2768b2e8063002c597401987e22c4c1f885dd162d003e0b5811d024604840f0800f08220712007c019023a003c196807100a64a942998874803307840c7816900e200c4952852f003100c60388052803305ec11e400f8962002c06e81a102d2048c33c808f001e00645dc8a2d0cbe032a00cc08f095e048c00581690342037403384a3001e006433c8071011200c432f8a71080a2f62018c09921d9006633c8bcb17fa296c606865f15e2) (q (ReplayFast.packedGroup 6 0x96028925b003200cc252849d005a00945b74019807e12bc00c800b00aa2dea00cc4af00a60d1c014808d0082128c00c807880a712b4028c05900a1011e00580470022014c0148ad080a700cc25680530bba013c02e86d70022195c3a886f510fa21ac24e87e9159901760088ac480b3002c02ac029008f004456b40298052011a029c01115a901360088ac680530134019807f00510136207804c80a30044568404f894a00b2023c011011d011600a805c80570e7402285088047011c103401996922de40d68b68802b01c400c801500160044018802b001e0284186804f00462aba027c0150097000c0404019802a006403a800700e2000c03e823e8057012c00cc08b1aa2005400880190056003c11784ad24b600c40588aae805700648ec8015000601d200cc05b00290036003800c802b01fc0d0802a802701fc0094003a4b600440188051095a127425784a5000e005401f802b00c2014c4f480190bba013c05480630132000c32b8087155e48bc1324053a4b6005402884ad093a0e741cb838d171e2eb430c851d0c9601b41474051a73a014400e84ad094a496c0d381a10cf201941bf4051895a1274252925b00222c545868af3162e2a6405440038cae000a025c007047d010e80980a521d900fe019840d0022028a01cc44707ae0f741c14035838e01ba019c0110061004e3108096800f0e7c1d180070026089c116800f071a11940b6802b1e16160410881a50065004e003839f00a9001e0418093006a01fc01f8399073e01cc06680ad019202dc057809d002602cc24e81e7043a001c113830101762d0484f403581060efc1ea807f073202b40648013043e02cc27f81a309ea127405c8fcf086e112488a40118016005401a801d006a069c0048010806b0024015c03509b1006e01a87888033006c005801900a21034025401b80721274005801b095a00ac03b81d7069e1fcc3cc925d00b210340214039801612bc02f840d0111006e015803500e600ac005801500a6006a012c119004900668ec830d094a00ac8ec800f003e002c33c8019017e197c0628038805712bc00580090056476453c8031014e0754186830116622b943ab812d0d121294a4b8b168057002c05e401b8922003601780c3001a201c75e400d801a030c017800f003e153c30d82210056333c0d0903b274a471c7ca906b0f5a4284298885104f23404827801b00d100ae007801f0442201c81d802b1e450036061800d005f003c00f8035048a0304017800f003e186c018402f801e007c01a802f0472030c27b841703e60b940c040c3801e0f5400f40c1806a003c00f83d5213900a62ee801e804700a401140218052008203ec02900f900660148018809b00a40264031805200c2040c029010102f601480bc80ef00a403b40bf80520faa05dc029019502e601480c0816b00a406340b3805202e203ac0290169017e0148abe80a300a45e740438052304201ac03500a2007a01ac3dd073a007403a854f100e0e441cf8f011e4a3a2401a805f008501d61ce8074813f0b4c01c409b840a08fa04bc61b003d022e252807b80f600a4061407b8052002c00a805b003e178c05f405b8052033a02ac00b002a2e82022c039045e025a00dc58122a2006c64b80bb213100e6849800f003e04341ce88070a12003c00f8005200600e408990b907220e7c85283dd1a6a3cbc11c808b026e060201bc085016500be007802f073e027a017c00f034208140178653008a151401b81a500f500be00f83dd005d01161ee801e805f08147978017014208fa00fc01f1d820e7c06a401f80aa00bc00f8044805f035400e80d5200200bc04d90b70722013c851805b07fe094206ac4d90342015204dc0550136027e0d084d8813701542b381a108f63cb41ed90b280ab0114403900121223e7c16982f900ae42ea022c4d9034e0042006c8072139001e00383a30135001e06a809b000e422486d800d21ba403c1ee8f350c3a002426981a300ba01541cc90d2801b0034022400781aa026c844800721ba00341d18045809a188486d4007a112011482f82230462410486d8581000d0116022809f17410116104809f0089001e0038ce681ab0e7c04d40a585a6017204dc09b1d8e014400e82488137026c03f8eca81370dac04d8ec707be069c764409b8bb2124a001c74f0d0e0294001809b1d5e208c30a86a481a315c4239867c813f00341bb40038e9e000a03fc00b002901e6255802c807b00b424b807e8077027c01e803a80cb00a406a800b01ae19fc25787310e5e03440328193033a03641898079042a034c0e382810195036606880b500c9035e36680d581a201940d3819d0a3e01f2068c065034e003c18687e525b6033e00480c280cb00740d3800f0021008e0118064819b008c795407d804601f205ec0230179032e01188188193008c1e6404180460102061c0230ff90306011868e8027004c15640bf80461e0205cc0230d3502de01191a4816b008c9f040af8026196a056c023192502ae011912a8153008c4ed40a78046279a051c0231379026601189e4812b008c4e9409180462752047c02313a1023601189f68113008c4e740878046277a03fc02313e501ae01189fa80c7008c4ee40598046293a025c0231459004e009802383c6008c25280588047012c031925b0045018e0f180588097) (ReplayFast.packedGroup 4 0x1600a80050037007400d805b24b64d0200dc015003a3334032801a803b003c0328024800b005410280070b2e003c00e80050d8e09b40148709032202140174005840a008c00081af000a0b3c1ee8eec804b008c0008205035e001420d82cf07c63bb2011c023004a0e741028007047e198c11c835506a60cb414c4023804a0e741028007047e005402b8065002200941ce8205000e08fc0078e8500461e8c3da823905ca034c0138315007a007c04f8f8119aa3baa014c00b01a1009e18f82a4804b00540138065004a009c363800b1736005c014849906a600d41aa800b0c9e191497b8007040a08e41808337101209f2014cccd0d8e005c32292f7000e08140b88048804f009400b800701350096012806500fe00a410283d5008500960088027004a003c447843f00ce00e2013c205004a0c64008802d001e09d4003803f0076009c9f9403f85ca00f41a98355009609f201ec2e527fe016a01dd04505a63df2016c0071d3a0b4c76b4025805201fc2b08205000e00ec0088207111e1ea421f8803005a00942f5838c805b0f44197817c8053029486f402587ae111a00cc019009a0cb40234019804a0d1c029801900b2010492d80b5006602ac98487f310d61fa41548adf007900960298033004a1034035402580a200940278adf0031))) (q (ReplayFast.packedGroup 2 0xc03e400d800201fc010400180260034117839d001e0002006c00d0027004c00a8016802700440188013211d005e00b802a8003007c1ea80008007000c00c400784f201d2002cbad003100067fc8205000e001411f8017004600040224005802a006c00a8005073a0814011878f0af61b1c13680370051) (q (ReplayFast.packedGroup 1 0x29c04c8301012a06cc1968090800300cc03d80010542000a004c07b23b20012003d2d3000b0034000800700120e5c001800501f100360008007001a) (ReplayFast.packedGroup 0 0x90016001c00880050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34921 : (runProg 6 (evenMask 217) (s34921,get4 s34921 0) p34921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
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
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2985 := (m.upC 57 0 [49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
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
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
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
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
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
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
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
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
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
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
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
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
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
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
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
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h28 h38 h40 h78 h84 h86 h88 h90 h94 h100 h102 h104 h108
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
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
  have u14 := (R u78 Z671 78)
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
  have good : Claims4 f s34921 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R Z7213 u88 88),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4827,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5851,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u127 Z2837 127),Z6535,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u84 Z175 84),Z3880,(R Z7497 u88 88),(R u84 Z175 84)⟩,⟨Z1154,Z4958,Z1154,Z1154⟩,⟨Z2189,Z6032,Z2189,Z2189⟩,⟨Z3018,Z6711,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),(R Z4300 u86 86),Z7764,(R u65 Z437 65)⟩,⟨(R u84 Z1425 84),(R Z5390 u86 86),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u78 Z2390 78),Z6164,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u94 Z3212 94),(R Z6903 u88 88),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),Z4644,(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨(R Z1788 u36 36),Z5508,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2598 49),Z6318,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3325,(R Z7068 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,Z7256,(R u65 Z30 65)⟩,⟨(R u84 Z998 84),Z4852,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2108,Z5871,Z2108,Z2108⟩,⟨(R u40 Z2878 40),Z6568,(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u65 Z226 65),Z4004,(R Z7530 u88 88),(R u65 Z226 65)⟩,⟨Z1192,Z5032,Z1192,Z1192⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6067,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3071,Z6749,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z496 78),Z4354,Z7842,(R u78 Z496 78)⟩,⟨(R u94 Z1479 94),(R Z5409 u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u49 Z2509 49),Z6196,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3235 63),(R (R Z6947 u28 28) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u94 (R u78 Z714 78) 94),Z4692,(R u94 (R u78 Z714 78) 94),(R u94 (R u78 Z714 78) 94)⟩,⟨(R u100 Z1860 100),Z5703,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2679 100),(R Z6363 u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3467,(R Z7094 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R Z7333 u28 28),(R u65 Z63 65)⟩,⟨Z1023,Z4885,Z1023,Z1023⟩,⟨Z2141,Z5963,Z2141,Z2141⟩,⟨(R u113 Z2943 113),Z6618,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4046,Z7596,(R u15 Z302 15)⟩,⟨Z1280,Z5056,Z1280,Z1280⟩,⟨Z2318,Z6100,Z2318,Z2318⟩,⟨Z3110,(R Z6804 u88 88),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z556 79),Z4460,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5452,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z6227,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3258 127),Z6993,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4738,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5742,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u49 Z2707 49),(R Z6404 u28 28),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,Z7129,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3842,(R Z7425 u28 28),(R u65 Z116 65)⟩,⟨Z1079,Z4903,Z1079,Z1079⟩,⟨Z2167,Z5996,Z2167,Z2167⟩,⟨(R u26 Z2984 26),Z6671,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z365,Z4120,(R Z7658 u28 28),Z365⟩,⟨(R Z1364 u28 28),(R Z5349 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2351,Z6132,Z2351,Z2351⟩,⟨(R u127 Z3154 127),Z6881,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4540,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5490,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),Z6280,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3274 63),Z7034,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z4795 u86 86),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u38 Z1942 38),Z5827,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u38 Z2769 38),Z6447,(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3578,(R Z7174 u88 88),Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,Z7224,(R u1 Z9 1)⟩,⟨(R u84 Z906 84),Z4834,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5857,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u127 Z2847 127),Z6540,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u84 Z181 84),Z3885,(R (R Z7502 u28 28) u88 88),(R u84 Z181 84)⟩,⟨Z1171,Z4964,Z1171,Z1171⟩,⟨(R u108 Z2218 108),Z6038,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3025 63),(R Z6717 u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4308 u86 86),Z7768,(R u65 Z447 65)⟩,⟨(R u84 Z1429 84),(R Z5395 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6170,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3216 94),Z6914,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4656,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u100 Z1798 100),Z5634,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2624 113),Z6336,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3353,Z7074,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z35,Z3722,Z7279,Z35⟩,⟨(R u84 Z1005 84),Z4856,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2115,Z5890,Z2115,Z2115⟩,⟨(R Z2906 u104 104),Z6580,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z237 65),Z4024,(R Z7544 u88 88),(R u65 Z237 65)⟩,⟨Z1202,Z5040,Z1202,Z1202⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6079,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R (R Z3094 u28 28) u44 44),Z6754,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z512,Z4362,Z512,Z512⟩,⟨Z1491,(R Z5413 u86 86),Z1491,Z1491⟩,⟨(R u49 Z2516 49),Z6202,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3242 63),(R Z6955 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u78 Z719 78),Z4708,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u38 Z1873 38),Z5728,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2684,(R Z6372 u88 88),Z2684,Z2684⟩,⟨Z3495,Z7101,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3767,Z7395,(R u65 Z67 65)⟩,⟨Z1039,Z4890,Z1039,Z1039⟩,⟨Z2145,Z5970,Z2145,Z2145⟩,⟨(R u113 Z2953 113),Z6623,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4072,Z7628,(R u79 Z328 79)⟩,⟨(R Z1286 u90 90),(R Z5319 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2329,Z6106,Z2329,Z2329⟩,⟨(R u108 Z3114 108),(R Z6825 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z567,Z4488,Z567,Z567⟩,⟨(R (R Z1627 u28 28) u30 30),Z5460,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u113 Z2538 113),Z6232,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3262 127),Z6999,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4747,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u38 Z1930 38),Z5748,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2732 113),Z6414,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3547,Z7136,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R Z7433 u28 28),(R u65 Z127 65)⟩,⟨Z1086,(R Z4941 u86 86),Z1086,Z1086⟩,⟨Z2171,Z6008,Z2171,Z2171⟩,⟨Z2994,Z6692,Z2994,Z2994⟩⟩,⟨⟨Z380,(R Z4264 u86 86),(R Z7684 u28 28),Z380⟩,⟨Z1371,(R Z5359 u86 86),Z1371,Z1371⟩,⟨(R u38 Z2359 38),Z6139,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3165 127),Z6886,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4548,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5495,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2571 113),Z6288,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3294 127),(R Z7039 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z789 79),Z4800,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u40 Z1978 40),Z5834,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2790,(R Z6458 u28 28),Z2790,Z2790⟩,⟨Z3593,Z7192,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R Z7229 u28 28),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),Z4838,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 (R Z2055 u36 36) 40),Z5861,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨Z2855,Z6555,Z2855,Z2855⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3974,(R (R Z7510 u28 28) u88 88),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z1179 u88 88),Z4988,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2225 108),(R Z6048 u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3050 127),Z6723,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z455,Z4322,Z7796,Z455⟩,⟨(R u84 Z1440 84),(R Z5399 u86 86),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6178 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3220,Z6930,Z3220,Z3220⟩⟩,⟨⟨(R u78 Z704 78),Z4668,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5650,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u113 Z2635 113),Z6344,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R Z7082 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3737,Z7290,(R u1 Z39 1)⟩,⟨(R u84 Z1012 84),Z4877,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2122,Z5939,Z2122,Z2122⟩,⟨(R (R Z2910 u88 88) u104 104),Z6595,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨Z247,Z4034,(R Z7556 u88 88),Z247⟩,⟨(R Z1207 u20 20),Z5046,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6090,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3099,(R Z6779 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z531 15),Z4438,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u94 (R u78 Z1536 78) 94),(R Z5417 u86 86),(R u94 (R u78 Z1536 78) 94),(R u94 (R u78 Z1536 78) 94)⟩,⟨(R u113 Z2526 113),Z6211,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3250 127),(R Z6959 u28 28),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z733 15),Z4716,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1911,Z5732,Z1911,Z1911⟩,⟨(R u100 (R u84 Z2689 84) 100),(R Z6388 u88 88),(R u100 (R u84 Z2689 84) 100),(R u100 (R u84 Z2689 84) 100)⟩,⟨Z3501,(R Z7108 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3793,(R Z7407 u88 88),(R u65 Z71 65)⟩,⟨Z1064,Z4894,Z1064,Z1064⟩,⟨Z2155,Z5980,Z2155,Z2155⟩,⟨Z2961,Z6628,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z340 79),Z4104,Z7632,(R u79 Z340 79)⟩,⟨(R u26 Z1298 26),(R Z5323 u86 86),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2342,(R Z6114 u88 88),Z2342,Z2342⟩,⟨Z3119,Z6842,Z3119,Z3119⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4504,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1631 u28 28),Z5481,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u49 Z2543 49),Z6242,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3266 63),Z7012,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4784 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u38 Z1934 38),Z5817,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2743 113),Z6428,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3559,Z7151,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z139,Z3864,Z7477,Z139⟩,⟨Z1095,(R Z4947 u86 86),Z1095,Z1095⟩,⟨(R u108 Z2175 108),Z6022,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3005,Z6699,Z3005,Z3005⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4282 u86 86),Z7742,(R (R Z403 u88 88) u104 104)⟩,⟨Z1381,(R Z5365 u86 86),Z1381,Z1381⟩,⟨(R Z2371 u14 14),Z6148,(R Z2371 u14 14),(R Z2371 u14 14)⟩,⟨Z3194,Z6891,Z3194,Z3194⟩⟩,⟨⟨(R u108 Z610 108),Z4624,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1736 u36 36),Z5499,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2575 113),(R Z6296 u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3298 127),Z7047,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4806,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2022,Z5839,Z2022,Z2022⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6472 u28 28),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3615,Z7200,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3697,Z7251,(R u65 Z25 65)⟩,⟨(R u84 Z950 84),Z4846,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2095,Z5866,Z2095,Z2095⟩,⟨Z2870,Z6562,Z2870,Z2870⟩⟩,⟨⟨(R u1 Z206 1),Z3990,(R Z7525 u88 88),(R u1 Z206 1)⟩,⟨Z1185,Z5004,Z1185,Z1185⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6056 u28 28),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u127 Z3061 127),Z6735,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4338,Z7813,(R u26 Z475 26)⟩,⟨(R Z1469 u30 30),(R Z5404 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2454,(R Z6186 u28 28),Z2454,Z2454⟩,⟨Z3224,Z6936,Z3224,Z3224⟩⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z4680,(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5685,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z6352 u88 88),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3434,(R Z7089 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,(R (R Z7308 u28 28) u88 88),(R u1 Z43 1)⟩,⟨(R (R u84 Z1019 84) u88 88),Z4881,(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨Z2133,Z5958,Z2133,Z2133⟩,⟨(R u49 Z2920 49),Z6600,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u78 Z275 78),Z4039,(R Z7565 u88 88),(R u78 Z275 78)⟩,⟨Z1261,Z5052,Z1261,Z1261⟩,⟨Z2302,Z6095,Z2302,Z2302⟩,⟨Z3106,(R Z6793 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z545 79),Z4452,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5441,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2530 113),Z6220,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),(R Z6978 u28 28),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4728,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1920 u102 102),Z5737,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u100 (R u84 Z2693 84) 100),(R Z6395 u88 88),(R u100 (R u84 Z2693 84) 100),(R u100 (R u84 Z2693 84) 100)⟩,⟨Z3525,(R Z7114 u28 28),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3817,Z7417,(R u1 Z91 1)⟩,⟨(R Z1072 u86 86),Z4899,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2163 108),Z5991,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u26 Z2978 26),Z6663,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4112,(R Z7648 u28 28),(R u79 Z346 79)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u30 30),(R Z5341 u86 86),(R (R (R u26 Z1314 26) u28 28) u30 30),(R (R (R u26 Z1314 26) u28 28) u30 30)⟩,⟨Z2347,(R Z6123 u28 28),Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z6861,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z594,Z4530,Z594,Z594⟩,⟨Z1659,Z5486,Z1659,Z1659⟩,⟨(R u49 Z2547 49),Z6256,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3270 63),Z7026,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4791 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5822,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨Z2753,Z6442,Z2753,Z2753⟩,⟨Z3569,Z7169,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3874,Z7486,(R (R Z165 u20 20) u36 36)⟩,⟨Z1129,(R Z4951 u86 86),Z1129,Z1129⟩,⟨Z2179,Z6027,Z2179,Z2179⟩,⟨(R Z3014 u90 90),Z6704,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4290 u86 86),Z7755,(R u1 Z414 1)⟩,⟨Z1389,(R Z5369 u86 86),Z1389,Z1389⟩,⟨(R u78 Z2381 78),Z6158,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R Z3201 u30 30),Z6898,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z632 15),Z4636,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1763 u102 102),Z5504,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2594,Z6310,Z2594,Z2594⟩,⟨Z3317,Z7052,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4810,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2028 u104 104),Z5847,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2814 63),(R Z6486 u28 28),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3619,(R Z7205 u88 88),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3639,(R Z7214 u88 88),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4830,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z2038 40),Z5853,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z2840 127),Z6536,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z3881,(R Z7498 u88 88),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1155,Z4959,Z1155,Z1155⟩,⟨(R Z2212 u44 44),Z6034,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3019 63),Z6712,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4302 u86 86),Z7765,(R u65 Z440 65)⟩,⟨Z1426,(R Z5391 u86 86),Z1426,Z1426⟩,⟨(R u78 Z2393 78),Z6166,(R u78 Z2393 78),(R u78 Z2393 78)⟩,⟨(R u94 Z3213 94),Z6904,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4648,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1789 u36 36),Z5604,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2610 49),Z6320,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3327,Z7069,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3716,Z7264,(R u65 Z31 65)⟩,⟨(R u84 Z999 84),Z4853,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2109,Z5872,Z2109,Z2109⟩,⟨Z2881,Z6571,Z2881,Z2881⟩⟩,⟨⟨(R u65 Z227 65),Z4006,(R Z7537 u88 88),(R u65 Z227 65)⟩,⟨Z1196,Z5033,Z1196,Z1196⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6068,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3082,(R Z6750 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u78 Z498 78),Z4356,Z7851,(R u78 Z498 78)⟩,⟨(R u94 Z1480 94),(R Z5410 u86 86),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u49 Z2510 49),Z6198,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3237 63),(R Z6949 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u78 Z715 78),Z4696,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5705,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u84 Z2680 84),(R Z6364 u88 88),(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3488,(R Z7095 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,Z7360,(R u65 Z64 65)⟩,⟨Z1025,Z4886,Z1025,Z1025⟩,⟨Z2142,Z5964,Z2142,Z2142⟩,⟨(R u113 Z2946 113),Z6619,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4048,Z7604,(R u15 Z308 15)⟩,⟨(R Z1282 u90 90),(R Z5314 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2319,Z6102,Z2319,Z2319⟩,⟨(R u108 Z3111 108),(R Z6805 u88 88),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z557 79),Z4468,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5456,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),Z6228,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3259 127),Z6995,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4739,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5743,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u49 Z2719 49),Z6410,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3538,Z7131,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,(R Z7430 u28 28),(R u65 Z117 65)⟩,⟨Z1080,(R Z4937 u86 86),Z1080,Z1080⟩,⟨Z2168,Z5998,Z2168,Z2168⟩,⟨(R u26 Z2985 26),Z6672,(R u26 Z2985 26),(R u26 Z2985 26)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4254 u86 86),(R Z7665 u28 28),(R u40 Z366 40)⟩,⟨(R Z1366 u28 28),(R Z5350 u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u38 Z2353 38),Z6135,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3162 127),Z6882,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z602,Z4542,Z602,Z602⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5491,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2568 113),Z6282,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3291 127),Z7035,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4796 u86 86),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u38 Z1943 38),Z5828,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u38 Z2773 38),Z6448,(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3579,(R Z7188 u88 88),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3647,Z7225,(R u1 Z18 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4835,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z5858,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u127 Z2849 127),Z6546,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3886,(R (R Z7504 u28 28) u88 88),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1174,Z4965,Z1174,Z1174⟩,⟨(R u108 Z2219 108),Z6040,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3037 63),Z6718,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4310 u86 86),Z7792,(R u65 Z449 65)⟩,⟨(R u84 Z1437 84),(R Z5396 u86 86),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6172,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3217,Z6915,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z659 79),Z4658,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u100 Z1800 100),Z5640,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2632 113),Z6338,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3357,Z7078,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3724,Z7282,(R u1 Z36 1)⟩,⟨(R u84 Z1006 84),Z4857,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2116,(R Z5907 u28 28),Z2116,Z2116⟩,⟨(R Z2907 u88 88),Z6587,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z238 65),Z4026,(R Z7545 u88 88),(R u65 Z238 65)⟩,⟨(R Z1203 u20 20),Z5041,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6080,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R (R Z3095 u28 28) u44 44),Z6762,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z513 15),Z4366,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1499,(R Z5414 u86 86),Z1499,Z1499⟩,⟨(R u49 Z2517 49),Z6203,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3247 63),(R Z6956 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4710,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1886,Z5729,Z1886,Z1886⟩,⟨(R u100 Z2685 100),(R Z6378 u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3496,Z7104,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3771,Z7397,(R u65 Z68 65)⟩,⟨Z1046,Z4891,Z1046,Z1046⟩,⟨Z2146,(R Z5974 u88 88),Z2146,Z2146⟩,⟨(R u113 Z2955 113),Z6624,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4078,Z7629,(R u79 Z331 79)⟩,⟨Z1287,(R Z5320 u86 86),Z1287,Z1287⟩,⟨Z2330,Z6108,Z2330,Z2330⟩,⟨Z3115,(R Z6827 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z576,Z4496,Z576,Z576⟩,⟨(R (R Z1628 u28 28) u30 30),Z5461,(R (R Z1628 u28 28) u30 30),(R (R Z1628 u28 28) u30 30)⟩,⟨(R u113 Z2540 113),Z6236,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3263 127),Z7000,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4748,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1931 38),Z5749,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2733 113),Z6416,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3550,Z7144,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,Z7445,(R u65 Z128 65)⟩,⟨Z1088,(R Z4944 u86 86),Z1088,Z1088⟩,⟨Z2172,Z6014,Z2172,Z2172⟩,⟨Z2997,Z6695,Z2997,Z2997⟩⟩,⟨⟨(R Z400 u88 88),(R Z4266 u86 86),(R Z7685 u28 28),(R Z400 u88 88)⟩,⟨Z1375,(R Z5360 u86 86),Z1375,Z1375⟩,⟨Z2360,Z6140,Z2360,Z2360⟩,⟨(R u127 Z3166 127),(R Z6887 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4552,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1712,Z5496,Z1712,Z1712⟩,⟨(R u113 Z2572 113),Z6290,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3295 127),(R Z7041 u28 28),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z790 79),Z4801,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2015,Z5835,Z2015,Z2015⟩,⟨(R Z2800 u102 102),(R Z6460 u28 28),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3595,Z7194,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R Z7236 u28 28),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),Z4841,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2083,Z5862,Z2083,Z2083⟩,⟨Z2859,Z6556,Z2859,Z2859⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),Z3976,(R (R Z7511 u28 28) u88 88),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z1180 u88 88),Z4995,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2229,Z6050,Z2229,Z2229⟩,⟨(R u127 Z3051 127),Z6730,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z459,Z4324,Z7804,Z459⟩,⟨(R Z1443 u90 90),(R Z5400 u86 86),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6180 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u94 Z3221 94),Z6931,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u94 (R u78 Z705 78) 94),Z4672,(R u94 (R u78 Z705 78) 94),(R u94 (R u78 Z705 78) 94)⟩,⟨(R u100 Z1847 100),Z5651,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u113 Z2636 113),Z6346,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,(R (R Z7083 u28 28) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3739,Z7291,(R u1 Z40 1)⟩,⟨(R u84 Z1016 84),Z4878,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2125,Z5947,Z2125,Z2125⟩,⟨(R (R Z2911 u88 88) u104 104),Z6596,(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z250,Z4036,(R Z7562 u88 88),Z250⟩,⟨(R Z1208 u20 20),Z5047,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u108 Z2291 108),Z6091,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u108 Z3100 108),(R Z6781 u28 28),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z539 79),Z4440,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 (R u78 Z1542 78) 94),Z5435,(R u94 (R u78 Z1542 78) 94),(R u94 (R u78 Z1542 78) 94)⟩,⟨(R u113 Z2527 113),Z6212,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3251 127),Z6970,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4720,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1912,Z5734,Z1912,Z1912⟩,⟨(R u100 Z2690 100),(R Z6390 u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3505,(R Z7109 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z87,Z3794,(R Z7409 u88 88),Z87⟩,⟨Z1065,Z4895,Z1065,Z1065⟩,⟨Z2156,(R Z5982 u28 28),Z2156,Z2156⟩,⟨Z2965,Z6658,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),Z4106,(R Z7643 u28 28),(R u79 Z341 79)⟩,⟨(R u26 Z1308 26),(R Z5324 u86 86),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2343,(R Z6116 u88 88),Z2343,Z2343⟩,⟨Z3124,Z6844,Z3124,Z3124⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4512,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u94 Z1644 94),Z5483,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2544 49),Z6244,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3267 63),Z7014,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z758,(R Z4786 u86 86),Z758,Z758⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5818,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u113 Z2744 113),Z6434,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3563,Z7159,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3866,Z7478,Z141⟩,⟨(R Z1100 u30 30),(R Z4948 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u108 Z2176 108),Z6023,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3008,Z6700,Z3008,Z3008⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4284 u86 86),Z7744,(R (R Z404 u88 88) u104 104)⟩,⟨Z1382,(R Z5366 u86 86),Z1382,Z1382⟩,⟨Z2377,Z6154,Z2377,Z2377⟩,⟨Z3198,Z6893,Z3198,Z3198⟩⟩,⟨⟨(R u108 Z611 108),Z4628,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u100 Z1752 100),Z5501,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2576 113),Z6298,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3299 127),Z7049,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z811,Z4807,Z811,Z811⟩,⟨(R Z2024 u104 104),Z5840,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6478 u28 28),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3616,Z7201,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3699,Z7253,(R u65 Z27 65)⟩,⟨(R u84 Z951 84),Z4847,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2104,Z5867,Z2104,Z2104⟩,⟨(R u40 Z2871 40),Z6563,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3992,(R Z7527 u88 88),(R u1 Z213 1)⟩,⟨Z1186,Z5005,Z1186,Z1186⟩,⟨(R u108 Z2272 108),Z6062,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u127 Z3062 127),(R Z6736 u28 28),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z481 u14 14),Z4340,Z7814,(R Z481 u14 14)⟩,⟨(R Z1470 u30 30),(R Z5405 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2477 u44 44),(R Z6188 u28 28),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3232 63),Z6944,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u78 Z710 78),Z4682,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u100 Z1854 100),Z5688,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2671 u20 20) u36 36),(R (R Z6354 u28 28) u88 88),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3437,(R Z7091 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3758,(R Z7310 u88 88),(R u1 Z44 1)⟩,⟨(R u84 Z1020 84),Z4882,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2134,Z5959,Z2134,Z2134⟩,⟨(R u49 Z2921 49),Z6608,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u78 Z284 78),Z4040,(R Z7566 u88 88),(R u78 Z284 78)⟩,⟨Z1273,Z5053,Z1273,Z1273⟩,⟨Z2305,Z6096,Z2305,Z2305⟩,⟨(R u108 Z3107 108),(R (R Z6794 u28 28) u88 88),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4454,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5446,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2531 113),Z6222,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),(R Z6979 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4732,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1922 u102 102),Z5738,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2700,(R Z6396 u88 88),Z2700,Z2700⟩,⟨Z3527,(R Z7115 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,Z7419,(R u1 Z92 1)⟩,⟨(R Z1074 u86 86),Z4900,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2164 108),Z5992,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2979,Z6667,Z2979,Z2979⟩⟩,⟨⟨Z349,Z4114,(R Z7649 u28 28),Z349⟩,⟨Z1341,(R Z5345 u86 86),Z1341,Z1341⟩,⟨Z2348,(R Z6124 u28 28),Z2348,Z2348⟩,⟨(R u127 Z3151 127),Z6870,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4532,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5487,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),Z6260,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3271 63),Z7031,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4792 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 (R u38 Z1939 38) 40),Z5824,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨Z2762,Z6443,Z2762,Z2762⟩,⟨Z3572,Z7170,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3875,Z7488,(R (R Z166 u20 20) u36 36)⟩,⟨Z1130,Z4953,Z1130,Z1130⟩,⟨Z2180,Z6028,Z2180,Z2180⟩,⟨(R Z3015 u90 90),Z6706,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4292 u86 86),Z7757,(R u1 Z415 1)⟩,⟨Z1390,(R Z5370 u86 86),Z1390,Z1390⟩,⟨(R u78 Z2384 78),Z6159,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R Z3202 u30 30),Z6899,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z633 15),Z4638,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1765,Z5505,Z1765,Z1765⟩,⟨(R u49 Z2595 49),Z6311,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3318,(R Z7054 u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4811,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,Z5848,Z2029,Z2029⟩,⟨(R u63 Z2815 63),(R Z6488 u28 28),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3620,(R Z7206 u88 88),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3641,Z7217,(R u1 Z7 1)⟩,⟨Z864,Z4831,Z864,Z864⟩,⟨(R u40 Z2039 40),Z5855,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z2841 127),Z6538,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u84 Z179 84),Z3882,(R Z7499 u88 88),(R u84 Z179 84)⟩,⟨Z1167,Z4962,Z1167,Z1167⟩,⟨(R Z2214 u44 44),Z6035,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3023 63),Z6713,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4304 u86 86),Z7766,(R u65 Z441 65)⟩,⟨Z1427,(R Z5393 u86 86),Z1427,Z1427⟩,⟨(R Z2395 u102 102),Z6167,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3214,(R Z6905 u28 28),Z3214,Z3214⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4650,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u100 Z1796 100),Z5605,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2621 113),Z6327,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3351,(R Z7070 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3718,Z7268,(R u65 Z32 65)⟩,⟨(R u84 Z1000 84),Z4854,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2110,Z5879,Z2110,Z2110⟩,⟨Z2886,Z6572,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z232 65),Z4008,(R Z7538 u88 88),(R u65 Z232 65)⟩,⟨Z1197,Z5038,Z1197,Z1197⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6071,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R Z3092 u44 44),Z6751,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u78 Z503 78),Z4358,Z7852,(R u78 Z503 78)⟩,⟨(R u94 Z1481 94),(R Z5411 u86 86),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u49 Z2514 49),Z6199,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3238 63),(R Z6950 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u94 (R u78 Z716 78) 94),Z4700,(R u94 (R u78 Z716 78) 94),(R u94 (R u78 Z716 78) 94)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5706,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u84 Z2682 84),(R Z6368 u88 88),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3489,Z7097,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,Z7361,(R u65 Z65 65)⟩,⟨Z1026,Z4887,Z1026,Z1026⟩,⟨Z2143,Z5966,Z2143,Z2143⟩,⟨(R u113 Z2947 113),Z6620,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4058 u86 86),Z7611,(R u15 Z309 15)⟩,⟨(R Z1283 u90 90),(R Z5315 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2321,Z6103,Z2321,Z2321⟩,⟨Z3112,Z6817,Z3112,Z3112⟩⟩,⟨⟨Z562,Z4472,Z562,Z562⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5457,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),Z6230,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3260 127),Z6997,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4740,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5744,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u113 Z2727 113),Z6411,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3545,Z7133,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R Z7431 u28 28),(R u65 Z118 65)⟩,⟨Z1082,(R Z4939 u86 86),Z1082,Z1082⟩,⟨Z2169,Z6000,Z2169,Z2169⟩,⟨Z2986,Z6690,Z2986,Z2986⟩⟩,⟨⟨(R u40 Z369 40),(R Z4256 u86 86),(R Z7677 u28 28),(R u40 Z369 40)⟩,⟨Z1369,(R Z5351 u86 86),Z1369,Z1369⟩,⟨Z2354,Z6136,Z2354,Z2354⟩,⟨(R u127 Z3163 127),Z6883,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z603,Z4544,Z603,Z603⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5492,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),Z6284,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3292 127),Z7036,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 (R u78 Z787 78) 79),(R Z4797 u86 86),(R u79 (R u78 Z787 78) 79),(R u79 (R u78 Z787 78) 79)⟩,⟨(R u38 Z1944 38),Z5832,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2775,(R Z6454 u28 28),Z2775,Z2775⟩,⟨Z3589,Z7189,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3649,Z7226,(R u65 Z19 65)⟩,⟨Z917,Z4836,Z917,Z917⟩,⟨(R u40 (R u38 Z2046 38) 40),Z5859,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u127 Z2850 127),Z6547,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u84 Z184 84),Z3895,(R (R Z7508 u28 28) u88 88),(R u84 Z184 84)⟩,⟨(R Z1176 u88 88),Z4984,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2223 108),Z6042,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3045 127),(R Z6719 u28 28),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4312 u86 86),Z7793,(R u65 Z450 65)⟩,⟨(R u84 Z1438 84),(R Z5397 u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6174,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u94 Z3218 94),Z6916,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4660,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1808,Z5647,Z1808,Z1808⟩,⟨(R u113 Z2633 113),Z6342,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3359,Z7080,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3733,Z7288,(R u1 Z37 1)⟩,⟨(R u84 Z1010 84),Z4858,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2119,Z5915,Z2119,Z2119⟩,⟨(R (R Z2908 u88 88) u104 104),Z6588,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z239 65),Z4030,(R Z7553 u88 88),(R u65 Z239 65)⟩,⟨(R Z1204 u20 20),Z5043,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6087,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R (R Z3096 u28 28) u44 44),Z6763,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4368,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 (R u78 Z1529 78) 94),(R Z5415 u86 86),(R u94 (R u78 Z1529 78) 94),(R u94 (R u78 Z1529 78) 94)⟩,⟨(R u49 Z2524 49),Z6204,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3248 127),(R Z6957 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4712,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1887,Z5730,Z1887,Z1887⟩,⟨(R u84 Z2686 84),(R Z6386 u88 88),(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3498,Z7105,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,(R (R Z7399 u28 28) u88 88),(R u65 Z69 65)⟩,⟨Z1048,Z4892,Z1048,Z1048⟩,⟨Z2153,(R Z5975 u88 88),Z2153,Z2153⟩,⟨(R u113 Z2956 113),Z6626,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4098,Z7630,(R u79 Z334 79)⟩,⟨(R u26 Z1296 26),(R Z5321 u86 86),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2338,Z6110,Z2338,Z2338⟩,⟨(R u108 Z3116 108),(R Z6828 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R Z586 u28 28),Z4498,(R Z586 u28 28),(R Z586 u28 28)⟩,⟨(R (R Z1629 u28 28) u30 30),Z5462,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨Z2541,(R Z6238 u88 88),Z2541,Z2541⟩,⟨Z3264,Z7007,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z754 79),Z4749,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u38 Z1932 38),Z5750,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2738 113),Z6418,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3551,Z7146,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,Z7452,(R u65 Z129 65)⟩,⟨Z1089,(R Z4945 u86 86),Z1089,Z1089⟩,⟨(R u108 Z2173 108),Z6016,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3002,Z6696,Z3002,Z3002⟩⟩,⟨⟨(R Z401 u104 104),(R Z4268 u86 86),(R Z7687 u28 28),(R Z401 u104 104)⟩,⟨Z1376,(R Z5361 u86 86),Z1376,Z1376⟩,⟨(R u38 Z2362 38),Z6146,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3175,Z6888,Z3175,Z3175⟩⟩,⟨⟨Z608,Z4621,Z608,Z608⟩,⟨(R u38 Z1729 38),Z5497,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2573 113),Z6292,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3296 127),Z7043,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4802,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2016,Z5836,Z2016,Z2016⟩,⟨(R Z2801 u86 86),(R Z6462 u28 28),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3613,Z7196,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3692,(R Z7237 u28 28),(R u65 Z23 65)⟩,⟨(R u84 Z948 84),Z4842,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2084,Z5863,Z2084,Z2084⟩,⟨Z2860,Z6558,Z2860,Z2860⟩⟩,⟨⟨Z194,(R Z3986 u86 86),(R Z7522 u88 88),Z194⟩,⟨Z1181,Z4998,Z1181,Z1181⟩,⟨Z2241,Z6052,Z2241,Z2241⟩,⟨(R u127 Z3056 127),Z6731,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u26 Z462 26),Z4326,Z7806,(R u26 Z462 26)⟩,⟨Z1447,(R Z5401 u86 86),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6182,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3222 94),(R Z6932 u88 88),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u94 (R u78 Z707 78) 94),Z4676,(R u94 (R u78 Z707 78) 94),(R u94 (R u78 Z707 78) 94)⟩,⟨(R u100 Z1848 100),Z5659,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2645,Z6348,Z2645,Z2645⟩,⟨Z3432,(R Z7085 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3741,Z7292,(R u1 Z41 1)⟩,⟨(R (R u84 Z1017 84) u88 88),Z4879,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z2130,Z5954,Z2130,Z2130⟩,⟨Z2912,Z6598,Z2912,Z2912⟩⟩,⟨⟨(R u38 Z263 38),Z4037,(R Z7563 u88 88),(R u38 Z263 38)⟩,⟨Z1235,Z5048,Z1235,Z1235⟩,⟨Z2295,Z6092,Z2295,Z2295⟩,⟨Z3101,Z6785,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z543 79),Z4444,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z5439,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2528 113),Z6218,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3252 127),(R Z6972 u28 28),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4722,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1918 u102 102),Z5735,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u84 Z2691 84),(R Z6391 u88 88),(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3517,(R Z7110 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3799,(R Z7410 u88 88),Z88⟩,⟨(R Z1070 u86 86),Z4897,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2157 u44 44),(R Z5984 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z2968,Z6659,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z343 79),Z4108,(R Z7644 u28 28),(R u79 Z343 79)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u30 30),(R Z5325 u86 86),(R (R (R u26 Z1310 26) u28 28) u30 30),(R (R (R u26 Z1310 26) u28 28) u30 30)⟩,⟨Z2344,Z6118,Z2344,Z2344⟩,⟨(R u63 Z3127 63),Z6846,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4524,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u94 Z1645 94),Z5484,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2545 49),(R Z6246 u28 28),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3268 63),Z7015,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z763 15),(R Z4787 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5819,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u113 Z2745 113),Z6436,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3564,Z7162,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3868,Z7484,(R Z163 u36 36)⟩,⟨(R Z1101 u30 30),(R Z4949 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u108 Z2177 108),Z6024,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3012,Z6702,Z3012,Z3012⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4286 u86 86),Z7746,(R (R Z405 u88 88) u104 104)⟩,⟨Z1387,(R Z5367 u86 86),Z1387,Z1387⟩,⟨(R u78 Z2378 78),Z6155,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3199 u30 30),Z6895,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨Z612,Z4632,Z612,Z612⟩,⟨(R u100 Z1753 100),Z5502,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u113 Z2577 113),(R Z6302 u28 28),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3300 127),Z7050,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4808,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2025 u104 104),Z5841,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6480 u28 28),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3617,(R Z7202 u88 88),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3703,Z7254,(R u65 Z28 65)⟩,⟨(R u84 Z952 84),Z4848,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2105,Z5869,Z2105,Z2105⟩,⟨Z2872,Z6566,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z221 65),Z3998,(R Z7528 u88 88),(R u65 Z221 65)⟩,⟨Z1190,Z5008,Z1190,Z1190⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6063,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u127 Z3063 127),Z6738,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u78 Z486 78),Z4344,Z7817,(R u78 Z486 78)⟩,⟨(R Z1471 u30 30),(R Z5406 u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u108 Z2492 108),Z6194,(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨(R u63 Z3233 63),Z6945,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u94 (R u78 Z711 78) 94),Z4684,(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5694,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6356 u28 28) u88 88),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3460,(R Z7092 u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3759,(R Z7318 u88 88),(R u1 Z45 1)⟩,⟨(R (R u84 Z1021 84) u88 88),Z4883,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2135,Z5960,Z2135,Z2135⟩,⟨(R u49 Z2932 49),Z6615,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4042,(R Z7574 u28 28),(R (R Z296 u86 86) u102 102)⟩,⟨Z1274,Z5054,Z1274,Z1274⟩,⟨Z2313,Z6098,Z2313,Z2313⟩,⟨Z3108,(R Z6796 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z551 79),Z4456,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5450,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2532 113),Z6223,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3256 127),(R Z6980 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4735 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1923,Z5739,Z1923,Z1923⟩,⟨(R u49 Z2705 49),(R Z6398 u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3528,(R Z7116 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3830,Z7421,(R u1 Z104 1)⟩,⟨Z1075,Z4901,Z1075,Z1075⟩,⟨(R u108 Z2165 108),Z5994,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u26 Z2980 26),Z6668,(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨Z353,Z4116,(R Z7650 u28 28),Z353⟩,⟨(R Z1362 u28 28),(R Z5346 u86 86),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2349,Z6130,Z2349,Z2349⟩,⟨(R u127 Z3152 127),Z6873,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z599,Z4536,Z599,Z599⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5488,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),Z6264,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3272 63),Z7032,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4793 u86 86),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5825,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u38 Z2767 38),Z6444,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3574,Z7171,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3876,(R (R Z7489 u28 28) u88 88),(R (R Z167 u20 20) u36 36)⟩,⟨Z1135,Z4954,Z1135,Z1135⟩,⟨Z2182,Z6030,Z2182,Z2182⟩,⟨(R Z3016 u90 90),Z6707,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4296 u86 86),Z7758,(R u1 Z426 1)⟩,⟨Z1392,(R Z5371 u86 86),Z1392,Z1392⟩,⟨Z2386,Z6162,Z2386,Z2386⟩,⟨(R Z3203 u30 30),Z6900,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z634 15),Z4640,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1786 u36 36),Z5506,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2596 49),Z6312,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3320,Z7058,Z3320,Z3320⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4812,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5849,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u63 Z2826 63),(R Z6490 u28 28),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3632,(R Z7211 u88 88),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3642,Z7218,(R u1 Z8 1)⟩,⟨(R Z887 u20 20),Z4832,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 Z2040 40),Z5856,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z2846 127),Z6539,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u100 Z180 100),Z3883,(R Z7500 u88 88),(R u100 Z180 100)⟩,⟨Z1168,Z4963,Z1168,Z1168⟩,⟨(R u108 Z2217 108),Z6036,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3024 63),Z6714,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4306 u86 86),Z7767,(R u65 Z446 65)⟩,⟨(R u84 Z1428 84),(R Z5394 u86 86),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2401,Z6168,Z2401,Z2401⟩,⟨Z3215,Z6907,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z656 79),Z4652,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1797 100),Z5629,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2622 113),Z6335,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3352,Z7072,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,Z7271,(R u65 Z34 65)⟩,⟨(R u84 Z1004 84),Z4855,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2113,Z5883,Z2113,Z2113⟩,⟨Z2896,Z6579,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z233 65),Z4018,(R Z7542 u88 88),(R u65 Z233 65)⟩,⟨Z1198,Z5039,Z1198,Z1198⟩,⟨(R u108 Z2280 108),Z6072,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R Z3093 u28 28),(R Z6752 u28 28),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R Z509 u90 90),Z4360,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u94 Z1482 94),(R Z5412 u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u49 Z2515 49),Z6200,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3239 63),(R Z6951 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u94 (R u78 Z717 78) 94),Z4704,(R u94 (R u78 Z717 78) 94),(R u94 (R u78 Z717 78) 94)⟩,⟨Z1871,Z5726,Z1871,Z1871⟩,⟨(R u100 (R u84 Z2683 84) 100),(R Z6370 u88 88),(R u100 (R u84 Z2683 84) 100),(R u100 (R u84 Z2683 84) 100)⟩,⟨Z3491,Z7098,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3765,Z7394,(R u65 Z66 65)⟩,⟨Z1038,Z4888,Z1038,Z1038⟩,⟨Z2144,Z5968,Z2144,Z2144⟩,⟨(R u113 Z2952 113),Z6622,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4060 u86 86),Z7622,(R u15 Z320 15)⟩,⟨(R Z1285 u90 90),(R Z5316 u86 86),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2326,Z6104,Z2326,Z2326⟩,⟨(R u108 Z3113 108),(R Z6819 u28 28),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z565,Z4484,Z565,Z565⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R u113 Z2537 113),Z6231,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3261 127),Z6998,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z751 79),Z4743,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1929 38),Z5747,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2731 113),Z6412,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3546,Z7135,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R Z7432 u28 28),(R u65 Z126 65)⟩,⟨Z1083,(R Z4940 u86 86),Z1083,Z1083⟩,⟨Z2170,Z6006,Z2170,Z2170⟩,⟨Z2992,Z6691,Z2992,Z2992⟩⟩,⟨⟨(R u40 Z372 40),(R Z4262 u86 86),(R Z7683 u28 28),(R u40 Z372 40)⟩,⟨Z1370,(R Z5356 u86 86),Z1370,Z1370⟩,⟨(R u38 Z2356 38),Z6138,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3164 127),Z6884,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4546,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5493,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),Z6286,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3293 127),Z7038,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z4798 u86 86),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1977,Z5833,Z1977,Z1977⟩,⟨Z2781,(R Z6456 u28 28),Z2781,Z2781⟩,⟨Z3591,(R Z7190 u28 28),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R Z7228 u28 28),(R u65 Z20 65)⟩,⟨Z935,Z4837,Z935,Z935⟩,⟨(R u40 Z2050 40),Z5860,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z2852 127),Z6548,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u100 Z185 100),Z3959,(R (R Z7509 u28 28) u88 88),(R u100 Z185 100)⟩,⟨(R Z1177 u88 88),Z4987,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2224 108),(R Z6046 u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3049 127),Z6721,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4318,Z7794,(R u65 Z452 65)⟩,⟨Z1439,(R Z5398 u86 86),Z1439,Z1439⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6176,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3219 94),Z6922,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R u94 (R u78 Z703 78) 94),Z4664,(R u94 (R u78 Z703 78) 94),(R u94 (R u78 Z703 78) 94)⟩,⟨Z1817,Z5648,Z1817,Z1817⟩,⟨(R u113 Z2634 113),Z6343,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3378,Z7081,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,Z7289,(R u1 Z38 1)⟩,⟨(R u84 Z1011 84),Z4876,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2121,Z5918,Z2121,Z2121⟩,⟨(R (R Z2909 u88 88) u104 104),Z6591,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z244,Z4032,(R Z7555 u88 88),Z244⟩,⟨(R Z1205 u20 20),Z5044,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6088,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R (R Z3097 u28 28) u44 44),Z6778,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4428,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1530 94),(R Z5416 u86 86),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2525 113),Z6210,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3249 127),(R Z6958 u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4714,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1891,Z5731,Z1891,Z1891⟩,⟨(R u84 Z2688 84),(R Z6387 u88 88),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3500,Z7106,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R Z7401 u88 88),(R u65 Z70 65)⟩,⟨Z1063,Z4893,Z1063,Z1063⟩,⟨Z2154,Z5978,Z2154,Z2154⟩,⟨(R u113 Z2958 113),Z6627,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4100,Z7631,(R u79 Z335 79)⟩,⟨(R u26 Z1297 26),(R Z5322 u86 86),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2339,Z6112,Z2339,Z2339⟩,⟨(R u108 Z3117 108),Z6840,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4500,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R Z1630 u30 30),Z5463,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2542 49),(R Z6240 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3265 63),Z7010,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4750,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u38 Z1933 38),Z5751,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2739 113),Z6426,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3553,Z7150,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,Z7467,(R u65 Z130 65)⟩,⟨Z1092,(R Z4946 u86 86),Z1092,Z1092⟩,⟨(R u108 Z2174 108),Z6019,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3003,Z6698,Z3003,Z3003⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4272 u86 86),Z7740,(R (R Z402 u88 88) u104 104)⟩,⟨Z1377,(R Z5362 u86 86),Z1377,Z1377⟩,⟨(R u38 Z2365 38),Z6147,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3177,(R Z6889 u28 28),Z3177,Z3177⟩⟩,⟨⟨(R u108 Z609 108),Z4622,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u38 Z1730 38),Z5498,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2574 113),(R Z6294 u88 88),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3297 127),Z7044,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4805,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2019,Z5838,Z2019,Z2019⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6464 u28 28),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3614,Z7198,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3694,Z7249,(R u65 Z24 65)⟩,⟨(R u84 Z949 84),Z4845,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2086,Z5864,Z2086,Z2086⟩,⟨(R u40 Z2869 40),Z6559,(R u40 Z2869 40),(R u40 Z2869 40)⟩⟩,⟨⟨(R u1 Z200 1),(R Z3988 u86 86),(R Z7523 u88 88),(R u1 Z200 1)⟩,⟨Z1184,Z4999,Z1184,Z1184⟩,⟨(R u108 Z2269 108),(R Z6054 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u127 Z3057 127),(R Z6734 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u26 Z469 26),Z4328,Z7807,(R u26 Z469 26)⟩,⟨Z1466,(R Z5402 u86 86),Z1466,Z1466⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6184,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3223 94),(R Z6934 u28 28),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u78 Z708 78),Z4678,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5684,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2647,(R Z6350 u88 88),Z2647,Z2647⟩,⟨Z3433,(R Z7086 u88 88),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3746,(R Z7307 u88 88),(R u1 Z42 1)⟩,⟨(R (R u84 Z1018 84) u88 88),Z4880,(R (R u84 Z1018 84) u88 88),(R (R u84 Z1018 84) u88 88)⟩,⟨Z2131,Z5956,Z2131,Z2131⟩,⟨(R u49 Z2917 49),Z6599,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z268 u14 14),Z4038,(R Z7564 u88 88),(R Z268 u14 14)⟩,⟨(R u26 Z1236 26),Z5051,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2300,Z6094,Z2300,Z2300⟩,⟨(R u108 Z3105 108),Z6792,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z544 79),Z4448,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5440,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2529 113),Z6219,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),(R Z6974 u28 28),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4724,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1919 u102 102),Z5736,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u100 (R u84 Z2692 84) 100),(R Z6394 u88 88),(R u100 (R u84 Z2692 84) 100),(R u100 (R u84 Z2692 84) 100)⟩,⟨Z3519,(R Z7112 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3800,Z7415,(R u1 Z89 1)⟩,⟨(R Z1071 u86 86),Z4898,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2159 u44 44),Z5990,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2977,Z6660,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z344 79),Z4110,(R Z7646 u28 28),(R u79 Z344 79)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u30 30),(R Z5326 u86 86),(R (R (R u26 Z1311 26) u28 28) u30 30),(R (R (R u26 Z1311 26) u28 28) u30 30)⟩,⟨Z2345,Z6120,Z2345,Z2345⟩,⟨(R u63 Z3128 63),Z6847,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z593,Z4528,Z593,Z593⟩,⟨(R Z1657 u88 88),Z5485,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2546 49),(R Z6248 u28 28),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3269 63),Z7023,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z764 15),(R Z4788 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z5820,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z2750,Z6438,Z2750,Z2750⟩,⟨Z3566,Z7168,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3873,Z7485,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1102 u30 30),(R Z4950 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u108 Z2178 108),Z6026,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R Z3013 u90 90),Z6703,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z406,(R Z4288 u86 86),Z7747,Z406⟩,⟨Z1388,(R Z5368 u86 86),Z1388,Z1388⟩,⟨Z2380,Z6156,Z2380,Z2380⟩,⟨(R Z3200 u30 30),Z6897,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨Z618,Z4634,Z618,Z618⟩,⟨(R u100 Z1754 100),Z5503,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2593,(R Z6304 u28 28),Z2593,Z2593⟩,⟨Z3316,Z7051,Z3316,Z3316⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4809,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2027 u104 104),Z5843,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2806,(R Z6482 u28 28),Z2806,Z2806⟩,⟨Z3618,(R (R Z7203 u28 28) u88 88),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,Z7255,(R u65 Z29 65)⟩,⟨Z969,Z4851,Z969,Z969⟩,⟨Z2107,Z5870,Z2107,Z2107⟩,⟨(R u40 Z2875 40),Z6567,(R u40 Z2875 40),(R u40 Z2875 40)⟩⟩,⟨⟨(R u65 Z225 65),Z4002,(R Z7529 u88 88),(R u65 Z225 65)⟩,⟨Z1191,Z5009,Z1191,Z1191⟩,⟨(R u108 Z2274 108),Z6064,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3068,Z6747,Z3068,Z3068⟩⟩,⟨⟨(R u78 Z492 78),Z4352,Z7839,(R u78 Z492 78)⟩,⟨(R u94 Z1478 94),(R Z5408 u86 86),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R Z2504 u104 104),Z6195,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3234 63),(R Z6946 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u94 (R u78 Z713 78) 94),Z4688,(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5702,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2678,(R Z6362 u88 88),Z2678,Z2678⟩,⟨Z3465,(R Z7093 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3760,(R Z7319 u88 88),(R u65 Z62 65)⟩,⟨(R (R u84 Z1022 84) u88 88),Z4884,(R (R u84 Z1022 84) u88 88),(R (R u84 Z1022 84) u88 88)⟩,⟨Z2136,Z5962,Z2136,Z2136⟩,⟨(R u113 Z2940 113),Z6616,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z4044,(R Z7576 u28 28),Z300⟩,⟨Z1277,Z5055,Z1277,Z1277⟩,⟨Z2314,Z6099,Z2314,Z2314⟩,⟨(R u108 Z3109 108),(R Z6798 u88 88),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4458,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5451,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2533 113),Z6226,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3257 127),(R Z6981 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4736,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5740,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u49 Z2706 49),(R Z6400 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3531,(R Z7117 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3832,(R Z7424 u28 28),(R u65 Z115 65)⟩,⟨Z1077,Z4902,Z1077,Z1077⟩,⟨(R u108 Z2166 108),Z5995,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u26 Z2981 26),Z6670,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u40 Z363 40),Z4118,(R Z7651 u28 28),(R u40 Z363 40)⟩,⟨(R Z1363 u28 28),(R Z5348 u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u38 Z2350 38),Z6131,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3153 127),Z6880,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4538,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5489,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),Z6272,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3273 63),Z7033,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4794 u86 86),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1941 38),Z5826,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2768,Z6446,Z2768,Z2768⟩,⟨Z3575,Z7172,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3878,(R Z7491 u88 88),(R u100 Z174 100)⟩,⟨Z1153,Z4955,Z1153,Z1153⟩,⟨Z2187,Z6031,Z2187,Z2187⟩,⟨(R Z3017 u90 90),Z6710,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4298 u86 86),Z7763,(R u65 Z434 65)⟩,⟨Z1393,(R Z5372 u86 86),Z1393,Z1393⟩,⟨(R u78 Z2387 78),Z6163,(R u78 Z2387 78),(R u78 Z2387 78)⟩,⟨(R u94 Z3210 94),Z6902,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),Z4642,(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z1787 u36 36),Z5507,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2597 49),Z6316,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3324,Z7067,Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4826,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5850,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u127 Z2834 127),(R Z6492 u28 28),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3633,(R Z7212 u88 88),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34921 ok34921)
