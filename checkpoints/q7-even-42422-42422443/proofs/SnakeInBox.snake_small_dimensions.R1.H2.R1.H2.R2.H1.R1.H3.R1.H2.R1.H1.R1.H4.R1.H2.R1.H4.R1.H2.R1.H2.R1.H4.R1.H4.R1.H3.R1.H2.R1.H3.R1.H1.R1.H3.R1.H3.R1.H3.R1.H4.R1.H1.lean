import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s29945 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440993) (lf 9002983962463372509196) (lf 57349)) (node (lf 100617059360903) (lf 900825483422728208) (lf 100617059360903) (lf 100617059360903)) (node (lf 1053955576127045770) (lf 1135006070466052148) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980484325) (lf 105014501015590) (lf 16980484325) (lf 16980484325))) (node (node (lf 13422895238) (lf 123156241842200) (lf 1098969576328445988) (lf 13422895238)) (node (lf 133602945179827) (lf 1135006070465789976) (lf 133602945179827) (lf 133602945179827)) (node (lf 1089988771729391762) (lf 8855446067257749012544) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577896665) (lf 134153237332028) (lf 16577896665) (lf 16577896665))) (node (node (lf 83418980840616371656237060) (lf 1008905283517022260) (lf 7969876236634862157862) (lf 83418980840616371656237060)) (node (lf 9076653868811560468630) (lf 8264961085922410414108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139083) (lf 129755190755423) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 1098999263142862940) (lf 2105583) (lf 2105583))) (node (node (lf 121506572181645) (lf 1008923977362178134) (lf 972892974139195452) (lf 121506572181645)) (node (lf 12953526433) (lf 963875879145439272) (lf 12953526433) (lf 12953526433)) (node (lf 1925349) (lf 1098983321835044876) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 7748515291257270468616) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1204363) (lf 3342709) (lf 7748380189865518874644) (lf 1204363)) (node (lf 1400875) (lf 1008919572671741968) (lf 1400875) (lf 1400875)) (node (lf 761869) (lf 7896107283534492270646) (lf 761869) (lf 761869)) (node (lf 1657395039200723052) (lf 105014769451050) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 13624369291) (lf 89620667334684) (lf 120952453562404) (lf 13624369291)) (node (lf 33538661834789) (lf 927847081589604376) (lf 33538661834789) (lf 33538661834789)) (node (lf 64327403610181) (lf 8855401035659521736776) (lf 64327403610181) (lf 64327403610181)) (node (lf 8255135803) (lf 1004423676336767044) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 1135014320695902262) (lf 828760191998033970) (lf 12282159239)) (node (lf 12953526453) (lf 900805693018800156) (lf 12953526453) (lf 12953526453)) (node (lf 8389369947) (lf 882810539452432392) (lf 8389369947) (lf 8389369947)) (node (lf 8658067521) (lf 7231790284410349322248) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319067) (lf 100059182202896) (lf 8707836088069808390212) (lf 1319067)) (node (lf 1026930679425286276) (lf 1008923970718318632) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693637) (lf 891794096455729172) (lf 7315693637) (lf 7315693637)) (node (lf 3506479) (lf 9003074032256896827400) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10000343173) (lf 10939072528) (lf 8707691946493453205524) (lf 10000343173)) (node (lf 1941675) (lf 1135030259721961488) (lf 1941675) (lf 1941675)) (node (lf 8781650092016033906830) (lf 7896071256936496496698) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880275) (lf 1098983324385181746) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706443) (lf 102265520603176) (lf 1098997064119549988) (lf 13892706443)) (node (lf 93091568025198314593337364) (lf 1008919572671741976) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 9298140911126400680014) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329366077) (lf 945866978798223434) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959660571) (lf 963877535526600768) (lf 909828284765143096) (lf 3959660571)) (node (lf 1126004372998013082) (lf 1134992876326518812) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139103322218653) (lf 1099000913752653832) (lf 139103322218653) (lf 139103322218653)) (node (lf 3285391) (lf 1098953083654012936) (lf 3285391) (lf 3285391))) (node (node (lf 2214830105) (lf 900805692213133328) (lf 9003074076237361938520) (lf 2214830105)) (node (lf 7896134315035445444742) (lf 1080959575597416494) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1892551) (lf 1098959680724262932) (lf 1892551) (lf 1892551)) (node (lf 3375425) (lf 747674507984289804) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355901063) (lf 131952334995472) (lf 7969939277134040809492) (lf 13355901063)) (node (lf 96218744414351) (lf 109955994943512) (lf 96218744414351) (lf 96218744414351)) (node (lf 925713) (lf 900825484228100160) (lf 925713) (lf 925713)) (node (lf 16980549861) (lf 1098983324787834936) (lf 16980549861) (lf 16980549861))) (node (node (lf 12013707411) (lf 819750800632234030) (lf 8707664934791293583398) (lf 12013707411)) (node (lf 65424633258007) (lf 85767544438812) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287332425) (lf 8855446079352376918102) (lf 53332287332425) (lf 53332287332425)) (node (lf 1153060609606975724) (lf 1062964968028889170) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 33537051025421) (lf 981897979403911246) (lf 7969939296925250109496) (lf 33537051025421)) (node (lf 532543) (lf 1080962874132037672) (lf 532543) (lf 532543)) (node (lf 6510321753) (lf 891789698409218060) (lf 6510321753) (lf 6510321753)) (node (lf 3326229) (lf 7231952413996934955016) (lf 3326229) (lf 3326229))) (node (node (lf 319523) (lf 819754091852234768) (lf 319523) (lf 319523)) (node (lf 13490512069) (lf 7896071253637961613364) (lf 13490512069) (lf 13490512069)) (node (lf 7181262891) (lf 122609640030244) (lf 7181262891) (lf 7181262891)) (node (lf 3195219) (lf 1062926485121630220) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 155655) (lf 3162467) (lf 801722100888141844) (lf 155655)) (node (lf 819750800901554310) (lf 1008911876090232848) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 761931) (lf 9298140896832749518900) (lf 761931) (lf 761931)) (node (lf 7449927727) (lf 882796792805621798) (lf 7449927727) (lf 7449927727))) (node (node (lf 2885787659) (lf 89620666974236) (lf 882803388063301668) (lf 2885787659)) (node (lf 133603213631667) (lf 100061195714584) (lf 133603213631667) (lf 133603213631667)) (node (lf 48933972369477) (lf 7896134315027861192776) (lf 48933972369477) (lf 48933972369477)) (node (lf 2105589) (lf 1004411581708681284) (lf 2105589) (lf 2105589))) (node (node (lf 85771907383428) (lf 1135006070465912884) (lf 7969903258232626429990) (lf 85771907383428)) (node (lf 31339772813337) (lf 7600896313666168111132) (lf 31339772813337) (lf 31339772813337)) (node (lf 8191345281055680184474) (lf 1004379691844468744) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056431) (lf 630578717038575624) (lf 2056431) (lf 2056431))) (node (node (lf 990878240020267148) (lf 1008926176385433690) (lf 1098999263142838332) (lf 990878240020267148)) (node (lf 581699) (lf 109956800512040) (lf 581699) (lf 581699)) (node (lf 1925351) (lf 860278798225293332) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 9002893888271801679880) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 9002758786880050085908) (lf 7158066364012550996100)) (node (lf 10994736881380318601250) (lf 119852807913488) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 7315431437) (lf 8265069186607118663734) (lf 7315431437) (lf 7315431437)) (node (lf 1974509) (lf 990896932791222314) (lf 1974509) (lf 1974509))) (node (node (lf 1946296333) (lf 981891931620196380) (lf 909834881834975268) (lf 1946296333)) (node (lf 64324987412517) (lf 1080969471201902616) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995510293) (lf 8855446071655795523656) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980598971) (lf 1098986074036666436) (lf 16980598971) (lf 16980598971))) (node (node (lf 31337759285257) (lf 927843788759089210) (lf 972875381952970802) (lf 31337759285257)) (node (lf 33539064487963) (lf 8855337961075482624028) (lf 33539064487963) (lf 33539064487963)) (node (lf 68725987057749) (lf 1004411577682149384) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105597) (lf 8117233999950018412552) (lf 2105597) (lf 2105597))) (node (node (lf 1826977) (lf 113254932348944) (lf 9003074065242245660740) (lf 1826977)) (node (lf 98531217821735768226848834) (lf 1080987063388209192) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6778560549) (lf 1004413777510744084) (lf 6778560549) (lf 6778560549)) (node (lf 3277107) (lf 7231790286609372577804) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13221666949) (lf 100066497314832) (lf 972858889278554132) (lf 13221666949)) (node (lf 1433647) (lf 864776894657298456) (lf 1433647) (lf 1433647)) (node (lf 647185) (lf 8855337977568157040698) (lf 647185) (lf 647185)) (node (lf 16309182643) (lf 882806688410271800) (lf 16309182643) (lf 16309182643))) (node (node (lf 9346855575561) (lf 113262784528424) (lf 765703200144965670) (lf 9346855575561)) (node (lf 134702591025301) (lf 123151745450008) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 981902372551442516) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852675792889672658419772) (lf 990902975072010314) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10537361555) (lf 1080971125838446656) (lf 1062950674377441336) (lf 10537361555)) (node (lf 68723839311931) (lf 8265123215508996046876) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135030266232520860) (lf 105012755988492) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3260681) (lf 747672308961034248) (lf 3260681) (lf 3260681))) (node (node (lf 2214797329) (lf 1134992876326060048) (lf 2214797329) (lf 2214797329)) (node (lf 1646665) (lf 819754093865517108) (lf 1646665) (lf 1646665)) (node (lf 16577781959) (lf 105015306240036) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 8707610877302113878028) (lf 3506497) (lf 3506497)))) (node (node (node (lf 22541666230281) (lf 13086556184) (lf 8707836061681529323540) (lf 22541666230281)) (node (lf 1974465) (lf 131948911853592) (lf 1974465) (lf 1974465)) (node (lf 7584096273) (lf 927847081992372288) (lf 7584096273) (lf 7584096273)) (node (lf 7986798647) (lf 122608700391484) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013756563) (lf 900815593925050414) (lf 7969822193439333613606) (lf 12013756563)) (node (lf 101717107957927) (lf 6641611578635998052380) (lf 101717107957927) (lf 101717107957927)) (node (lf 103971162662587912732344344) (lf 9298167939321234718810) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1153060609204256988) (lf 1099000918718709842) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 51131384569877) (lf 1135020366734786638) (lf 9002983986652628320312) (lf 51131384569877)) (node (lf 1581247) (lf 100061195714600) (lf 1581247) (lf 1581247)) (node (lf 141302345474209) (lf 945860934504169484) (lf 141302345474209) (lf 141302345474209)) (node (lf 3490073) (lf 7969822176946659196936) (lf 3490073) (lf 3490073))) (node (node (lf 1400995) (lf 98961684070416) (lf 1400995) (lf 1400995)) (node (lf 14564270277) (lf 7600959377255090946100) (lf 14564270277) (lf 14564270277)) (node (lf 15906726059) (lf 129755190755364) (lf 15906726059) (lf 15906726059)) (node (lf 3424597) (lf 7969876222341210996748) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 909808493555646484) (lf 1138821)) (node (lf 8486322024707295297670) (lf 109956800512016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7315480645) (lf 7084387493895012302902) (lf 7315480645) (lf 7315480645)) (node (lf 16175194287) (lf 1004418176765280294) (lf 16175194287) (lf 16175194287))) (node (node (lf 80396297311661228071944203) (lf 810737553593761820) (lf 101159096746020) (lf 80396297311661228071944203)) (node (lf 8929043885775664726162) (lf 1135007169977434136) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327672045651) (lf 9298086864632337252424) (lf 64327672045651) (lf 64327672045651)) (node (lf 16443449529) (lf 945863686705791044) (lf 16443449529) (lf 16443449529))) (node (node (lf 98966516703364) (lf 900827140072210486) (lf 8117540261217354580006) (lf 98966516703364)) (node (lf 35737953542185) (lf 9297996768450533867548) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810525) (lf 122604673597448) (lf 1810525) (lf 1810525)) (node (lf 2023647) (lf 7453115184498247565320) (lf 2023647) (lf 2023647))) (node (node (lf 778273) (lf 1080987066810892384) (lf 8117477227315245695044) (lf 778273)) (node (lf 1663171) (lf 1135017065582231592) (lf 1663171) (lf 1663171)) (node (lf 1990891) (lf 1004400583371014164) (lf 1990891) (lf 1990891)) (node (lf 3424553) (lf 9002920909869565952008) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 7748434233061047418900) (lf 4630585349)) (node (lf 11745452171) (lf 981902372551442448) (lf 11745452171) (lf 11745452171)) (node (lf 131405532717255) (lf 1080963973643927606) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 122607492366386) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771370446980) (lf 1080971123422527516) (lf 1098986069003108388) (lf 85771370446980)) (node (lf 64325524332597) (lf 963880277192015896) (lf 64325524332597) (lf 64325524332597)) (node (lf 102762974726248130400518164) (lf 1008919572671791182) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16846250171) (lf 945864779774967878) (lf 16846250171) (lf 16846250171))) (node (node (lf 84626873552489231146975240) (lf 1008908582051905594) (lf 9002902918560800620594) (lf 84626873552489231146975240)) (node (lf 94905178124558541550665754) (lf 8043708243428550230044) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057693) (lf 972852292678778888) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105585) (lf 765686706262540296) (lf 2105585) (lf 2105585))) (node (node (lf 1826971) (lf 123151744958480) (lf 9003074068540780544074) (lf 1826971)) (node (lf 118211393167559) (lf 7084360467899201519662) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443613413) (lf 972882532805312532) (lf 16443613413) (lf 16443613413)) (node (lf 3506487) (lf 76969840771084) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4765048839) (lf 107215269134352) (lf 7305793440084505690132) (lf 4765048839)) (node (lf 11142328850567594852390) (lf 963856087935844376) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 7584096335) (lf 963872580610719802) (lf 7584096335) (lf 7584096335)) (node (lf 13724936101522781798484) (lf 1004413779926663224) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1543675923) (lf 119859854393384) (lf 7969759143044550311974) (lf 1543675923)) (node (lf 1098979476296319124) (lf 1008923970718318616) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798001593970114710) (lf 1008926169741606996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245805) (lf 1098989372571549770) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550627475) (lf 963880284506996808) (lf 7748515317645549535288) (lf 12550627475)) (node (lf 35738221977629) (lf 864786790262095912) (lf 35738221977629) (lf 35738221977629)) (node (lf 794719) (lf 860285394758287372) (lf 794719) (lf 794719)) (node (lf 3244301) (lf 9002758780282980319240) (lf 3244301) (lf 3244301))) (node (node (lf 6509830161) (lf 109955994943504) (lf 6509830161) (lf 6509830161)) (node (lf 5973286983) (lf 7084387492795500675124) (lf 5973286983) (lf 5973286983)) (node (lf 1892553) (lf 14965768228) (lf 1892553) (lf 1892553)) (node (lf 3260741) (lf 7231952416195958210572) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79791760533807327459983364) (lf 102265520603160) (lf 765703198936973348) (lf 79791760533807327459983364)) (node (lf 32439284424723) (lf 837768490630152216) (lf 32439284424723) (lf 32439284424723)) (node (lf 102157552558725185994768402) (lf 963875879145603136) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023639) (lf 115455096930364) (lf 2023639) (lf 2023639))) (node (node (lf 29139004497941) (lf 1080959579020197934) (lf 882796790993616934) (lf 29139004497941)) (node (lf 135802102669479) (lf 7084360458003596869660) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272265) (lf 105012756471820) (lf 15101272265) (lf 15101272265)) (node (lf 1056863) (lf 1062968266563772504) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663780156267462668) (lf 119859854393428) (lf 909834881834975292) (lf 85837127663780156267462668)) (node (lf 1581121) (lf 864793387331960872) (lf 1581121) (lf 1581121)) (node (lf 1153045214564941984) (lf 972854491702034444) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440925) (lf 882780298319200264) (lf 3440925) (lf 3440925))) (node (node (lf 10773348921001831055364) (lf 1135006070465789968) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 972888033719779464) (lf 8855337974269622157364) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16846250155) (lf 134148203995172) (lf 16846250155) (lf 16846250155)) (node (lf 3178841) (lf 7969903243938975268876) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138823) (lf 3539313) (lf 1062930883167944724) (lf 1138823)) (node (lf 31338833158153) (lf 1135017065582231568) (lf 31338833158153) (lf 31338833158153)) (node (lf 761925) (lf 8855274924974350483510) (lf 761925) (lf 761925)) (node (lf 16040911023) (lf 1062954526560845862) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624254603) (lf 837759151358033948) (lf 1098979471933243428) (lf 13624254603)) (node (lf 33538930286643) (lf 1008908577555300376) (lf 33538930286643) (lf 33538930286643)) (node (lf 64327135158293) (lf 1080973869248577608) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153056760913395896) (lf 972885278027612228) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 3691175955) (lf 1008906383028650038) (lf 9002812842170206535722) (lf 3691175955)) (node (lf 11511056563710617616424) (lf 8265006121918684200988) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 53332555816989) (lf 860288693024784392) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445859000902036996286) (lf 666607514057605128) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 188431) (lf 85763786211344) (lf 8117513256112264724548) (lf 188431)) (node (lf 97926681115941660810297348) (lf 123151745450024) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 122605479100436) (lf 1990819) (lf 1990819)) (node (lf 3260715) (lf 8117540244724680163336) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483200005) (lf 123156241842243) (lf 7231952420594004721684) (lf 2483200005)) (node (lf 15771984011) (lf 1008926169741606928) (lf 15771984011) (lf 15771984011)) (node (lf 1071978770998051014) (lf 9298167919530025418806) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577896691) (lf 1004413779524010034) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154239499) (lf 107214061027368) (lf 990907372917112868) (lf 3154239499)) (node (lf 33538661720085) (lf 1135017065582231576) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748167) (lf 8265105228598277226574) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727732019261) (lf 1062958370959122502) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 84628054252200188107210760) (lf 927847087293972544) (lf 9002983983354093436978) (lf 84628054252200188107210760)) (node (lf 138001260044443) (lf 963856087936303132) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369885) (lf 1062924286098661384) (lf 8389369885) (lf 8389369885)) (node (lf 17248821441) (lf 882780298319003656) (lf 17248821441) (lf 17248821441))) (node (node (lf 1564815) (lf 810733698323546128) (lf 9003002015344788996178) (lf 1564815)) (node (lf 118210990497927) (lf 864786791604420654) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 990873288258060308) (lf 6912794663) (lf 6912794663)) (node (lf 3440955) (lf 1062926485121433612) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13355786375) (lf 13086916624) (lf 8707745989688981749780) (lf 13355786375)) (node (lf 16040452267) (lf 98959536488472) (lf 16040452267) (lf 16040452267)) (node (lf 925769) (lf 8265105217603160948794) (lf 925769) (lf 925769)) (node (lf 112434676543674628493180980) (lf 972878680957845560) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 5570256915) (lf 131954482479144) (lf 801731997163995174) (lf 5570256915)) (node (lf 31339772698647) (lf 810733698323644444) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603545) (lf 1135039055815114836) (lf 48934106603545) (lf 48934106603545)) (node (lf 141304224719069) (lf 972892974609006674) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698373275) (lf 1008916280780783688) (lf 9002893914660080746552) (lf 14698373275)) (node (lf 11658630518499585720348) (lf 900818886352863272) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 1843423) (lf 122604942229516) (lf 1843423) (lf 1843423)) (node (lf 3490065) (lf 801715504489578504) (lf 3490065) (lf 3490065))) (node (node (lf 15101075617) (lf 123151745089552) (lf 15101075617) (lf 15101075617)) (node (lf 4899512329) (lf 8855274923874838855732) (lf 4899512329) (lf 4899512329)) (node (lf 131956832239816) (lf 122608834625572) (lf 131956832239816) (lf 131956832239816)) (node (lf 3211591) (lf 8707691942095406694412) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9195012228) (lf 113262784528408) (lf 909818389160312868) (lf 9195012228)) (node (lf 92487031301390908245950482) (lf 98961684070424) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605092909203) (lf 1135012667535818816) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 120959097602108) (lf 16577781975) (lf 16577781975))) (node (node (lf 83417800140907063963435012) (lf 878301994975412276) (lf 1062940778772791334) (lf 83417800140907063963435012)) (node (lf 7010591510958326464662) (lf 8855247889082935050268) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 12818571324) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 909407) (lf 1099000919121363032) (lf 909407) (lf 909407))) (node (node (lf 121506572230797) (lf 138551552344148) (lf 1062957271447273532) (lf 121506572230797)) (node (lf 11806492703664705601592) (lf 1080966172666970152) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942181) (lf 1004423672578670604) (lf 942181) (lf 942181)) (node (lf 3359007) (lf 1062924286098374664) (lf 3359007) (lf 3359007))) (node (node (lf 30239724216359) (lf 900822184887795728) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 8855364995867386429492) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389533805) (lf 1004400584578973734) (lf 8389533805) (lf 8389533805)) (node (lf 3539291) (lf 7969939272735994298380) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 8707854071681992327180) (lf 90117)) (node (lf 127005875364007) (lf 927847081589604368) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173196812426) (lf 8043744285419708792884) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1135039063399416036) (lf 91265840939046) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13422895236) (lf 123158389325848) (lf 93462515236900) (lf 13422895236)) (node (lf 102816485367955) (lf 837769590141796376) (lf 102816485367955) (lf 102816485367955)) (node (lf 1089990970752647314) (lf 9298167925027583557696) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577896633) (lf 134155384815676) (lf 16577896633) (lf 16577896633))) (node (node (lf 99516339626131) (lf 1008913530995081268) (lf 8707745999584586399782) (lf 99516339626131)) (node (lf 1515577) (lf 8855256896282189807644) (lf 1515577) (lf 1515577)) (node (lf 121510733373595) (lf 134153237332063) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105567) (lf 1099008064269221996) (lf 2105567) (lf 2105567))) (node (node (lf 720662262378037388) (lf 1080981571400237142) (lf 1098993765584617532) (lf 720662262378037388)) (node (lf 17248559289) (lf 1008911876090232872) (lf 17248559289) (lf 17248559289)) (node (lf 1990885) (lf 1098955282677751820) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 7969876220142187741192) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335435) (lf 3252619) (lf 7969741118750436147220) (lf 1335435)) (node (lf 32438747488267) (lf 1080977167783411728) (lf 32438747488267) (lf 32438747488267)) (node (lf 892941) (lf 8265042165009354391606) (lf 892941) (lf 892941)) (node (lf 16175194349) (lf 882810541734133802) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624500363) (lf 107212853379100) (lf 129749620326436) (lf 13624500363)) (node (lf 33538661834773) (lf 105558753935384) (lf 33538661834773) (lf 33538661834773)) (node (lf 48933972254741) (lf 9298122893429356281928) (lf 48933972254741) (lf 48933972254741)) (node (lf 16980599027) (lf 1062957277017636932) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 864793393975787578) (lf 7305739413381651562546) (lf 14429642887)) (node (lf 105565532897460) (lf 7896107269240841109532) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241869853) (lf 882780300131205128) (lf 6241869853) (lf 6241869853)) (node (lf 8657969249) (lf 7305577260705321746440) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319063) (lf 102258473893904) (lf 9002983993249698086980) (lf 1319063)) (node (lf 125357547602052) (lf 1080981565829988392) (lf 125357547602052) (lf 125357547602052)) (node (lf 7315693605) (lf 1004411578487455764) (lf 7315693605) (lf 7315693605)) (node (lf 3522863) (lf 6124985642184786214924) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13221568645) (lf 13086556176) (lf 9002839851673342902292) (lf 13221568645)) (node (lf 15906201741) (lf 1135039055815114768) (lf 15906201741) (lf 15906201741)) (node (lf 647241) (lf 8265006138411358617658) (lf 647241) (lf 647241)) (node (lf 16577880243) (lf 1099000916571226162) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222791) (lf 107214866432040) (lf 1098999263142838308) (lf 11745222791)) (node (lf 101716973740181) (lf 1080977167783411736) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 8855446074954330406990) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329235005) (lf 1004418179181199434) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107144219) (lf 981890282822516800) (lf 945857082320977976) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 8043744272225569259548) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 138553499295962) (lf 860268902083624972) (lf 138553499295962) (lf 138553499295962)) (node (lf 3293443) (lf 6272640657369000624136) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 927827290380009488) (lf 2214830097) (lf 2214830097)) (node (lf 8486430125394151096454) (lf 8265105211006091182126) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892519) (lf 1099000914557960212) (lf 1892519) (lf 1892519)) (node (lf 3408193) (lf 7231871351402665394188) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 131954482479120) (lf 8117513229723985657876) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 5637472280) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7584096329) (lf 7896107289032050409536) (lf 7584096329) (lf 7584096329)) (node (lf 16980549813) (lf 1099000916973879352) (lf 16980549813) (lf 16980549813))) (node (node (lf 14161191059) (lf 878301994572759086) (lf 9002812839971183280166) (lf 14161191059)) (node (lf 93694038668630720082395158) (lf 1008892084880736284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287332377) (lf 9298167937122211463254) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153060609606975708) (lf 1062972121699680338) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 33537319477269) (lf 1008919577168183374) (lf 9002956965054864048184) (lf 33537319477269)) (node (lf 516155) (lf 837769590141796392) (lf 516155) (lf 516155)) (node (lf 106390194929471084095537184) (lf 909832137485139980) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3375385) (lf 7305739390291907379208) (lf 3375385) (lf 3375385))) (node (node (lf 352291) (lf 864790088797028368) (lf 352291) (lf 352291)) (node (lf 14564270279) (lf 8265006135112823734324) (lf 14564270279) (lf 14564270279)) (node (lf 16040960235) (lf 118760074313764) (lf 16040960235) (lf 16040960235)) (node (lf 3277139) (lf 1098955282677465100) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 155659) (lf 3342691) (lf 828743699055018004) (lf 155659)) (node (lf 1035927981531652258) (lf 1080969471201902608) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 893003) (lf 8855446060660679245876) (lf 893003) (lf 893003)) (node (lf 16175194347) (lf 1004410480183771174) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033271307) (lf 107212853018652) (lf 972875381952888868) (lf 5033271307)) (node (lf 133603213598867) (lf 981884780365135896) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327403610195) (lf 8043708267617806041160) (lf 64327403610195) (lf 64327403610195)) (node (lf 17248985273) (lf 909834889686761540) (lf 17248985273) (lf 17248985273))) (node (node (lf 98966516703378) (lf 1135014320561684532) (lf 8707773021182350671910) (lf 98966516703378)) (node (lf 35737953558569) (lf 837755298235498524) (lf 35737953558569) (lf 35737953558569)) (node (lf 9224371956933029675162) (lf 666607518017028104) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056415) (lf 6789032397843495747592) (lf 2056415) (lf 2056415))) (node (node (lf 990879889489035404) (lf 1080983768276009050) (lf 7969885260326791331908) (lf 990879889489035404)) (node (lf 680003) (lf 981894675969933352) (lf 680003) (lf 680003)) (node (lf 1990887) (lf 1004393986301149204) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 7969885227341442498568) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1089541) (lf 3391869) (lf 6789203541226405904404) (lf 1089541)) (node (lf 10994736874783047434250) (lf 123151745450000) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7315628045) (lf 9298086854736732602422) (lf 7315628045) (lf 7315628045)) (node (lf 2105585) (lf 1098983323848310826) (lf 2105585) (lf 2105585))) (node (node (lf 9887580933094851559428) (lf 1008895937198424092) (lf 945863679390810148) (lf 9887580933094851559428)) (node (lf 64324987412501) (lf 1135012667535654936) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327672045589) (lf 9298239987019668127816) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315739) (lf 1098986069003329604) (lf 16846315739) (lf 16846315739))) (node (node (lf 48929945329673) (lf 102265520816186) (lf 990889780730888242) (lf 48929945329673)) (node (lf 33539064422427) (lf 9298059818845317169180) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555767837) (lf 1004413776705437704) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050865) (lf 8707529810309797806088) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269911) (lf 5637341200) (lf 8117540281008563880010) (lf 1269911)) (node (lf 98530627489893313900199942) (lf 1135030259721961512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941733) (lf 945860935041040404) (lf 1941733) (lf 1941733)) (node (lf 3424565) (lf 9002677717688710758412) (lf 3424565) (lf 3424565)))) (node (node (node (lf 882786900221427845) (lf 107214597963792) (lf 990873288056471572) (lf 882786900221427845)) (node (lf 25841409253391) (lf 900805692213133336) (lf 25841409253391) (lf 25841409253391)) (node (lf 6510207049) (lf 9298059835337991585850) (lf 6510207049) (lf 6510207049)) (node (lf 9224480056519836713138) (lf 1004410481391730744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140957193) (lf 13086916648) (lf 7231889380094826070054) (lf 1140957193)) (node (lf 101167217918100) (lf 131948912214040) (lf 101167217918100) (lf 101167217918100)) (node (lf 8191327264458147414166) (lf 1008923970718318676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658288700) (lf 1004423676739420234) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10537361547) (lf 1135012670153392192) (lf 1098979471933276216) (lf 10537361547)) (node (lf 33539064504349) (lf 9298140883638609985564) (lf 33539064504349) (lf 33539064504349)) (node (lf 138553297944732) (lf 122604942032908) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293449) (lf 7231871349203642138632) (lf 3293449) (lf 3293449))) (node (node (lf 4362346521) (lf 98959536488464) (lf 4362346521) (lf 4362346521)) (node (lf 4899528773) (lf 8264961099116549947444) (lf 4899528773) (lf 4899528773)) (node (lf 16577781927) (lf 122607492284452) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 9002758782482003574796) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40133852274697) (lf 95668450738200) (lf 9002983966861419020308) (lf 40133852274697)) (node (lf 16107700398) (lf 138546786926616) (lf 16107700398) (lf 16107700398)) (node (lf 1728595) (lf 7896134310629814681664) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 122608834625596) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 900827139535339566) (lf 8117396146029278461990) (lf 14161240211)) (node (lf 101717107957911) (lf 6862972507520915324956) (lf 101717107957911) (lf 101717107957911)) (node (lf 123709622509769) (lf 9298239996915272777818) (lf 123709622509769) (lf 123709622509769)) (node (lf 1056891) (lf 990910678095855704) (lf 1056891) (lf 1056891))) (node (node (lf 85837127537679366701088780) (lf 117658683621460) (lf 8707854095871248138296) (lf 85837127537679366701088780)) (node (lf 1564859) (lf 1008906378532012072) (lf 1564859) (lf 1564859)) (node (lf 1153045214564942040) (lf 945832893937762316) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3277083) (lf 8117396129536604045320) (lf 3277083) (lf 3277083))) (node (node (lf 1466531) (lf 963869282075574288) (lf 1466531) (lf 1466531)) (node (lf 119310502109321) (lf 900818887158333492) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943819) (lf 129749620613156) (lf 16040943819) (lf 16040943819)) (node (lf 3359063) (lf 8117450174931155845132) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 945837291111481364) (lf 1204357)) (node (lf 31338833174565) (lf 981894675969933328) (lf 31338833174565) (lf 31338833174565)) (node (lf 5033730061) (lf 7600896327959819272246) (lf 5033730061) (lf 5033730061)) (node (lf 16040943823) (lf 972882534013272102) (lf 16040943823) (lf 16040943823))) (node (node (lf 9597722763) (lf 878300893853155356) (lf 882806686598234148) (lf 9597722763)) (node (lf 8929061900174174208146) (lf 864793387331960856) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 51132995624981) (lf 963880277192114248) (lf 51132995624981) (lf 51132995624981)) (node (lf 2105561) (lf 945863680263340100) (lf 2105561) (lf 2105561))) (node (node (lf 1237015) (lf 107214598209590) (lf 8707836071577133973542) (lf 1237015)) (node (lf 35737953542169) (lf 7379562406379015110684) (lf 35737953542169) (lf 35737953542169)) (node (lf 53332555817045) (lf 860278797419986952) (lf 53332555817045) (lf 53332555817045)) (node (lf 2023615) (lf 8117197971152999383048) (lf 2023615) (lf 2023615))) (node (node (lf 221207) (lf 1080987068958376032) (lf 8707773037675025088580) (lf 221207)) (node (lf 1728707) (lf 1008919572671741992) (lf 1728707) (lf 1728707)) (node (lf 1925315) (lf 828743701672427540) (lf 1925315) (lf 1925315)) (node (lf 3457321) (lf 7969939270536971042824) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 7969795161945964691476) (lf 1409392645)) (node (lf 15772016811) (lf 1008923970718318608) (lf 15772016811) (lf 15772016811)) (node (lf 113813078204559) (lf 1135007169977679926) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896947) (lf 882810542271004722) (lf 7986896947) (lf 7986896947))) (node (node (lf 1171471) (lf 1134996726765027356) (lf 972886377069330468) (lf 1171471)) (node (lf 31339638464533) (lf 981894675969933336) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 1080977167783460942) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846119099) (lf 972886377539240006) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054144109948558278664) (lf 1080966176089964602) (lf 9002920932959310135346) (lf 84628054144109948558278664)) (node (lf 102816351084699) (lf 8265069172313467502620) (lf 102816351084699) (lf 102816351084699)) (node (lf 8389369941) (lf 1004421473286946824) (lf 8389369941) (lf 8389369941)) (node (lf 2105569) (lf 801715503818375176) (lf 2105569) (lf 2105569))) (node (node (lf 1237135) (lf 131948911722512) (lf 8117540285406610391122) (lf 1237135)) (node (lf 127007486189767) (lf 810743596075876398) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906676933) (lf 972858889748545556) (lf 15906676933) (lf 15906676933)) (node (lf 3277113) (lf 882782497342259212) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9597689991) (lf 109964249595920) (lf 7748515297854340235284) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 1008892084880637976) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510206993) (lf 1008908577555513402) (lf 6510206993) (lf 6510206993)) (node (lf 13724936101522781798452) (lf 945857083193573432) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3422724115) (lf 123156241842216) (lf 8117333095634495160358) (lf 3422724115)) (node (lf 134152566751380) (lf 1080981565829988376) (lf 134152566751380) (lf 134152566751380)) (node (lf 1777753) (lf 1080983764853276756) (lf 1777753) (lf 1777753)) (node (lf 139105067245789) (lf 1098989367538212938) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698111123) (lf 981894680869027912) (lf 7969876246530466807864) (lf 14698111123)) (node (lf 68723839311925) (lf 819754091852234792) (lf 68723839311925) (lf 68723839311925)) (node (lf 778331) (lf 860288693293219852) (lf 778331) (lf 778331)) (node (lf 3293453) (lf 6567806576947399835656) (lf 3293453) (lf 3293453))) (node (node (lf 6510092321) (lf 113254932480016) (lf 6510092321) (lf 6510092321)) (node (lf 4899528713) (lf 7379535397975390371892) (lf 4899528713) (lf 4899528713)) (node (lf 1974501) (lf 107764957872164) (lf 1974501) (lf 1974501)) (node (lf 3293509) (lf 7453313345080875483148) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79791760605864921497911300) (lf 105564055535640) (lf 801731996492808228) (lf 79791760605864921497911300)) (node (lf 63225878470707) (lf 864790088797028376) (lf 63225878470707) (lf 63225878470707)) (node (lf 102158438002440724053245970) (lf 981890277923520576) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023607) (lf 122609640030268) (lf 2023607) (lf 2023607))) (node (node (lf 46731190542357) (lf 1080971124630487086) (lf 909818389160493094) (lf 46731190542357)) (node (lf 100617327796375) (lf 7379508363183486566428) (lf 100617327796375) (lf 100617327796375)) (node (lf 123159866687688) (lf 105013293342740) (lf 123159866687688) (lf 123159866687688)) (node (lf 1007735) (lf 1062972122102333528) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736230924) (lf 123156241842260) (lf 945863679390810172) (lf 85837127663781805736230924)) (node (lf 35738222010401) (lf 900822184887795752) (lf 35738222010401) (lf 35738222010401)) (node (lf 1153045214564909216) (lf 1004421473555382284) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3473693) (lf 909801896486076424) (lf 3473693) (lf 3473693))) (node (node (lf 88255274414891845003001860) (lf 864791188308672528) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1663051) (lf 9298059832039456702516) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 134155384815652) (lf 15772246187) (lf 15772246187)) (node (lf 3391835) (lf 8117477196528920117260) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3178869) (lf 1098959680723779604) (lf 1204359)) (node (lf 1333096278779019300) (lf 113255335444496) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 892997) (lf 7379562420672666271798) (lf 892997) (lf 892997)) (node (lf 16040714415) (lf 1098983323579875366) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476787339) (lf 864780749122306076) (lf 107756703416356) (lf 11476787339)) (node (lf 31339638579237) (lf 1080966172666970136) (lf 31339638579237) (lf 31339638579237)) (node (lf 51133264076869) (lf 1135017065582329928) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056315) (lf 1004421477313478724) (lf 2056315) (lf 2056315))) (node (node (lf 5838921751) (lf 1080963977066709046) (lf 828755793951522858) (lf 5838921751)) (node (lf 106115288719541) (lf 8855301932278463594524) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241869909) (lf 1004403881100640264) (lf 6241869909) (lf 6241869909)) (node (lf 2105473) (lf 6124985639985762959368) (lf 2105473) (lf 2105473))) (node (node (lf 778263) (lf 2684551184) (lf 8707809066472044118084) (lf 778263)) (node (lf 125357748953282) (lf 131948912214056) (lf 125357748953282) (lf 125357748953282)) (node (lf 8929278100447367282850) (lf 882810540257738772) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 8707836055084459556872) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630683653) (lf 13086425104) (lf 7748461254658811691028) (lf 4630683653)) (node (lf 129205167055019) (lf 1080983764853276688) (lf 129205167055019) (lf 129205167055019)) (node (lf 999912930287337614) (lf 9298239977124063477814) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846332147) (lf 1004418177570586674) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154239495) (lf 98966985670696) (lf 1098993765584617508) (lf 3154239495)) (node (lf 64325524299813) (lf 113255335444504) (lf 64325524299813) (lf 64325524299813)) (node (lf 135804250415315) (lf 8855401038958056620110) (lf 135804250415315) (lf 135804250415315)) (node (lf 70926889558077) (lf 1062972120894373958) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 84628054252200188107194376) (lf 927848738507571264) (lf 9003001997752602951730) (lf 84628054252200188107194376)) (node (lf 855786745484361882) (lf 981870486714220572) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103322218715) (lf 1062972116733624328) (lf 139103322218715) (lf 139103322218715)) (node (lf 3162371) (lf 891787497707962376) (lf 3162371) (lf 3162371))) (node (node (lf 1826959) (lf 819740897712504848) (lf 9003074072938827055186) (lf 1826959)) (node (lf 127008023109831) (lf 900815588623450158) (lf 127008023109831) (lf 127008023109831)) (node (lf 13208400242012120989734) (lf 1062954525352886292) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3506491) (lf 1098955282677268492) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 119857706909712) (lf 9002893894868871446548) (lf 11208351879)) (node (lf 11745419407) (lf 100059182333976) (lf 11745419407) (lf 11745419407)) (node (lf 598033) (lf 9298167921729048674362) (lf 598033) (lf 598033)) (node (lf 13724936101521842143284) (lf 1004421476508172344) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 5570453523) (lf 138549404860456) (lf 7231925408891845099558) (lf 5570453523)) (node (lf 65424767508519) (lf 837755296490520604) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348809) (lf 8265123247394833252438) (lf 53332287348809) (lf 53332287348809)) (node (lf 141304224653533) (lf 990907379560972370) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8043618171440365453450) (lf 1080973874818842696) (lf 7969885253729721565240) (lf 8043618171440365453450)) (node (lf 11658900736126696767540) (lf 98961684070440) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1827035) (lf 882810539720867852) (lf 1827035) (lf 1827035)) (node (lf 3195157) (lf 7231925392399170682888) (lf 3195157) (lf 3195157))) (node (node (lf 123158188531868) (lf 131948911853584) (lf 123158188531868) (lf 123158188531868)) (node (lf 48933166948361) (lf 9297996781644673400884) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 122609103093796) (lf 1925227) (lf 1925227)) (node (lf 3260743) (lf 9002839847275296391180) (lf 3260743) (lf 3260743)))) (node (node (node (lf 109960357789828) (lf 13086916632) (lf 972868784883023908) (lf 109960357789828)) (node (lf 92487031319405306755432466) (lf 963869282075574296) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 133605361344659) (lf 8043744292016778559552) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781943) (lf 120952655151164) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840616371656237074) (lf 900827139937992756) (lf 1098969576328626214) (lf 83418980840616371656237074)) (node (lf 9076653869361651925158) (lf 9297969746852769595420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825607806998102042) (lf 107764958093380) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 115457138689183988937637950) (lf 1062970465587028060) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88521223348365) (lf 981902377450422358) (lf 1098986069003108412) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 1135009369000722472) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942187) (lf 1062954524816015372) (lf 942187) (lf 942187)) (node (lf 3440927) (lf 1098953083654209544) (lf 3440927) (lf 3440927))) (node (node (lf 30239724199943) (lf 102260219002896) (lf 30239724199943) (lf 30239724199943)) (node (lf 120410416439435) (lf 963869282075836468) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314408036) (lf 860288695038050342) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3318163) (lf 9002956940865608237068) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 9003074034455920082956) (lf 155653)) (node (lf 127005338427527) (lf 105558753935376) (lf 127005338427527) (lf 127005338427527)) (node (lf 8634058124478159274122) (lf 8265105214304626065460) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1957999) (lf 122606687060006) (lf 1957999) (lf 1957999))) (node (node (lf 1138699) (lf 131952334995480) (lf 828760191729549348) (lf 1138699)) (node (lf 133603213615283) (lf 864791188308672536) (lf 133603213615283) (lf 133603213615283)) (node (lf 8929206034056095482002) (lf 9298239982621621616704) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023641) (lf 891820491177246788) (lf 2023641) (lf 2023641))) (node (node (lf 99516339626117) (lf 1080962877555081268) (lf 9002893904764476096550) (lf 99516339626117)) (node (lf 35737953558581) (lf 7084387479601361141788) (lf 35737953558581) (lf 35737953558581)) (node (lf 138003407855819) (lf 860264503768612872) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105535) (lf 1099008059235991647) (lf 2105535) (lf 2105535))) (node (node (lf 990879889489084564) (lf 1135024764781297750) (lf 990910671452045372) (lf 990879889489084564)) (node (lf 1153027620231119008) (lf 1080969471201902632) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876163) (lf 1099000914021089292) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 8117450172732132589576) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335443) (lf 3449251) (lf 8117315071340380995604) (lf 1335443)) (node (lf 58827831894059) (lf 1135020364117164048) (lf 58827831894059) (lf 58827831894059)) (node (lf 7315628101) (lf 8855337975369133785142) (lf 7315628101) (lf 7315628101)) (node (lf 1974511) (lf 945860936517435434) (lf 1974511) (lf 1974511))) (node (node (lf 7453250302387237781643) (lf 963877533110681628) (lf 134148203708452) (lf 7453250302387237781643)) (node (lf 64325524299827) (lf 963875879145439256) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327403610133) (lf 8265123239698251857992) (lf 64327403610133) (lf 64327403610133)) (node (lf 16980599019) (lf 1062957271447494724) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 878307492936286266) (lf 9002839868166017318962) (lf 14429905047)) (node (lf 1531963) (lf 8043681221830785957916) (lf 1531963) (lf 1531963)) (node (lf 68725718605853) (lf 1004410478170505224) (lf 68725718605853) (lf 68725718605853)) (node (lf 8657969217) (lf 7748299118475156291592) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319055) (lf 105557411430416) (lf 8707854102468317904964) (lf 1319055)) (node (lf 1630279) (lf 1008926169741606952) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 909832138022010900) (lf 7852564549) (lf 7852564549)) (node (lf 3162419) (lf 6789068428839538032652) (lf 3162419) (lf 3162419)))) (node (node (node (lf 10000375941) (lf 95668450738192) (lf 882786895388966932) (lf 10000375941)) (node (lf 1941645) (lf 819740897712504856) (lf 1941645) (lf 1941645)) (node (lf 794703) (lf 8855301948771138011194) (lf 794703) (lf 794703)) (node (lf 16846315731) (lf 122607895019576) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706439) (lf 105564055535656) (lf 1099008059235991588) (lf 13892706439)) (node (lf 134702591025331) (lf 1135020364117164056) (lf 134702591025331) (lf 134702591025331)) (node (lf 118211661586583) (lf 9298167932724164952142) (lf 118211661586583) (lf 118211661586583)) (node (lf 68726792364093) (lf 972888583004946506) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6107389979) (lf 1008911880586788928) (lf 972878680487854136) (lf 6107389979)) (node (lf 35738222026805) (lf 8265105201110486532124) (lf 35738222026805) (lf 35738222026805)) (node (lf 123160135155868) (lf 666609717040283660) (lf 123160135155868) (lf 123160135155868)) (node (lf 3178761) (lf 6567788562548890320904) (lf 3178761) (lf 3178761))) (node (node (lf 4362346525) (lf 85767544340496) (lf 4362346525) (lf 4362346525)) (node (lf 8486466154191170060422) (lf 6863008549512073887796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 105014500835364) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 7453232280287582666764) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7305658333200028598407) (lf 138549404860432) (lf 9002956945263654748180) (lf 7305658333200028598407)) (node (lf 1581231) (lf 117653515862040) (lf 1581231) (lf 1581231)) (node (lf 6510157841) (lf 8855337980866691924032) (lf 6510157841) (lf 6510157841)) (node (lf 16443547829) (lf 107764957872188) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 837765199141748782) (lf 828753594928267302) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1080949679992406044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 48933972287513) (lf 9298239994716249522262) (lf 48933972287513) (lf 48933972287513)) (node (lf 1153060609606910172) (lf 1098993770618060882) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 33537319477261) (lf 1008919579315667022) (lf 8117540271112959230008) (lf 33537319477261)) (node (lf 516151) (lf 864791188308672552) (lf 516151) (lf 516151)) (node (lf 141302345474265) (lf 909804096918732812) (lf 141302345474265) (lf 141302345474265)) (node (lf 3408153) (lf 7453313342881852227592) (lf 3408153) (lf 3408153))) (node (node (lf 417827) (lf 900818886352863248) (lf 417827) (lf 417827)) (node (lf 119310502125705) (lf 8855301945472603127860) (lf 119310502125705) (lf 119310502125705)) (node (lf 16846266603) (lf 122610042732580) (lf 16846266603) (lf 16846266603)) (node (lf 3342675) (lf 7453367388276404027404) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539303) (lf 81367887282196) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 1135012667535654928) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 614413) (lf 9298167918430513791028) (lf 614413) (lf 614413)) (node (lf 16175194343) (lf 909832139229970470) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885902347) (lf 783715955829489692) (lf 990889780730806308) (lf 2885902347)) (node (lf 6863008549520194945170) (lf 1008906378532012056) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48933972369429) (lf 8265069196502723313736) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007257) (lf 909834883244310596) (lf 2007257) (lf 2007257))) (node (node (lf 98966046916740) (lf 878304194132918326) (lf 9002920926362240368678) (lf 98966046916740)) (node (lf 35737953558553) (lf 8264979100320919928860) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029609626) (lf 1004384089891045384) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056383) (lf 630578718649188360) (lf 2056383) (lf 2056383))) (node (node (lf 270363) (lf 1080983770423492698) (lf 7748542345840383574084) (lf 270363)) (node (lf 1614019) (lf 1008916274136809512) (lf 1614019) (lf 1614019)) (node (lf 1892547) (lf 860280997248581652) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 7969903241739952013320) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 801722101559345172) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 131948912214032) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1695823) (lf 963870381587464246) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 1004403883919212594) (lf 1990771) (lf 1990771))) (node (node (lf 10537246859) (lf 1008913529384468508) (lf 972885277557686308) (lf 10537246859)) (node (lf 33538930286629) (lf 927851479636181016) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327135043605) (lf 963883575726997582) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315707) (lf 1099000917779185732) (lf 16846315707) (lf 16846315707))) (node (node (lf 48932092846101) (lf 963872585778118714) (lf 1098976173398392882) (lf 48932092846101)) (node (lf 32439015923739) (lf 927827290783072284) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389402717) (lf 945830694914506760) (lf 8389402717) (lf 8389402717)) (node (lf 17249050849) (lf 9002677715489687502856) (lf 17249050849) (lf 17249050849))) (node (node (lf 1269903) (lf 117653515730960) (lf 8707836091368343273546) (lf 1269903)) (node (lf 98531217785703672605851654) (lf 1135039055815114792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007269) (lf 945837291984273428) (lf 2007269) (lf 2007269)) (node (lf 3359031) (lf 747674506507878412) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617319431) (lf 102265520603152) (lf 1062930883168141332) (lf 2617319431)) (node (lf 61026049810471) (lf 927827290380009496) (lf 61026049810471) (lf 61026049810471)) (node (lf 7583948873) (lf 8265069188806141919290) (lf 7583948873) (lf 7583948873)) (node (lf 2007157) (lf 1004411580903374904) (lf 2007157) (lf 2007157))) (node (node (lf 10035172900632860393480) (lf 117660831105064) (lf 7453250308979743342630) (lf 10035172900632860393480)) (node (lf 134152768102578) (lf 138546787287064) (lf 134152768102578) (lf 134152768102578)) (node (lf 9076798002144061571222) (lf 1080981565829988436) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672121417788) (lf 1062960569982378058) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12550643867) (lf 927851487487967304) (lf 7305793459875714990136) (lf 12550643867)) (node (lf 68723570860085) (lf 9298167905236374257692) (lf 68723570860085) (lf 68723570860085)) (node (lf 138553499295900) (lf 860278797688422412) (lf 138553499295900) (lf 138553499295900)) (node (lf 3326217) (lf 7969741112153366380552) (lf 3326217) (lf 3326217))) (node (node (lf 6509830169) (lf 102258474024976) (lf 6509830169) (lf 6509830169)) (node (lf 48933166964805) (lf 8855256909476329340980) (lf 48933166964805) (lf 48933166964805)) (node (lf 15503777959) (lf 122607894986788) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 801717703512834060) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40134926016521) (lf 98966985670680) (lf 9003001981259928535060) (lf 40134926016521)) (node (lf 1466419) (lf 1008901980485435416) (lf 1466419) (lf 1466419)) (node (lf 50033618231379) (lf 8043708263219759530048) (lf 50033618231379) (lf 50033618231379)) (node (lf 2023667) (lf 111057050353724) (lf 2023667) (lf 2023667))) (node (node (lf 14161436819) (lf 95668451049518) (lf 8707691956389057855526) (lf 14161436819)) (node (lf 135802102669491) (lf 6715425576528734748700) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101272279) (lf 9298240000213807661152) (lf 15101272279) (lf 15101272279)) (node (lf 1056887) (lf 990910671653404760) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280084) (lf 117660831105108) (lf 9003002001051137835064) (lf 85837127663781805736280084)) (node (lf 1564855) (lf 1080963973643681832) (lf 1564855) (lf 1564855)) (node (lf 1013431976714764448) (lf 1004418175020449804) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3375389) (lf 8707691939896383438856) (lf 3375389) (lf 3375389))) (node (node (lf 10773132748219717271556) (lf 1008905279020367888) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13490495625) (lf 8043681235024925491252) (lf 13490495625) (lf 13490495625)) (node (lf 16040943787) (lf 129757338239012) (lf 16040943787) (lf 16040943787)) (node (lf 3408215) (lf 8707745985290935238668) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 972858889278357524) (lf 1335429)) (node (lf 22542605918217) (lf 1008916274136809488) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315628107) (lf 837769591886659638) (lf 7315628107) (lf 7315628107)) (node (lf 16040943791) (lf 1004421475300212774) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403029131) (lf 819744752848519196) (lf 972878680487821348) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 900822184887795736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327135158341) (lf 981894675970031688) (lf 64327135158341) (lf 64327135158341)) (node (lf 2105529) (lf 1004418178778546244) (lf 2105529) (lf 2105529))) (node (node (lf 3691192343) (lf 963877534855512118) (lf 9002983976757023670310) (lf 3691192343)) (node (lf 31339638497305) (lf 864776895999770652) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510321755) (lf 1004393985495842824) (lf 6510321755) (lf 6510321755)) (node (lf 1958111) (lf 8707493781512778776584) (lf 1958111) (lf 1958111))) (node (node (lf 221199) (lf 1135030262339436640) (lf 9002920942854914785348) (lf 221199)) (node (lf 1613893) (lf 1080977167783411752) (lf 1613893) (lf 1613893)) (node (lf 1925283) (lf 1004403881905946644) (lf 1925283) (lf 1925283)) (node (lf 3162411) (lf 8117513223126915891208) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483134469) (lf 3473791) (lf 9002812830075578630164) (lf 2483134469)) (node (lf 12550758539) (lf 1080981565829988368) (lf 12550758539) (lf 12550758539)) (node (lf 131405532717199) (lf 8265105215404137693238) (lf 131405532717199) (lf 131405532717199)) (node (lf 8255332403) (lf 882803389875388466) (lf 8255332403) (lf 8255332403))) (node (node (lf 3154255887) (lf 1135014318951071772) (lf 1062960569982205988) (lf 3154255887)) (node (lf 64325255864357) (lf 1008916274136809496) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151126) (lf 1135020364117213262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298289549712696230074) (lf 1004421477447696454) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054252200188107210772) (lf 1135009371618508858) (lf 9002956961756329164850) (lf 84628054252200188107210772)) (node (lf 138001260109995) (lf 8855364982673246896156) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241820701) (lf 990866691188293640) (lf 6241820701) (lf 6241820701)) (node (lf 2105537) (lf 828737101985251336) (lf 2105537) (lf 2105537))) (node (node (lf 1564823) (lf 138546786795536) (lf 8707836095766389784658) (lf 1564823)) (node (lf 113812943986823) (lf 9297969756748374245422) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443547845) (lf 1004421474092253204) (lf 16443547845) (lf 16443547845)) (node (lf 3359035) (lf 909804095509135372) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10134560903) (lf 113260637044752) (lf 7969876226739257507860) (lf 10134560903)) (node (lf 11745452199) (lf 1080949679992307736) (lf 11745452199) (lf 11745452199)) (node (lf 7583948817) (lf 1080966172667183162) (lf 7583948817) (lf 7583948817)) (node (lf 13724936101522781667380) (lf 1004418177973239864) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 5570207763) (lf 123158389325864) (lf 8707628905994274553894) (lf 5570207763)) (node (lf 134152768102548) (lf 1080987063388209176) (lf 134152768102548) (lf 134152768102548)) (node (lf 53332287348821) (lf 1080987063388209236) (lf 53332287348821) (lf 53332287348821)) (node (lf 139105067180253) (lf 1099000918181838922) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550627467) (lf 981894683016511560) (lf 8117450199120411656248) (lf 12550627467)) (node (lf 68723839311901) (lf 837768490630152232) (lf 68723839311901) (lf 68723839311901)) (node (lf 778327) (lf 1004403881369075724) (lf 778327) (lf 778327)) (node (lf 3375377) (lf 6789167505832317108232) (lf 3375377) (lf 3375377))) (node (node (lf 12953329821) (lf 5637472272) (lf 12953329821) (lf 12953329821)) (node (lf 48933166964745) (lf 837768492375031860) (lf 48933166964745) (lf 48933166964745)) (node (lf 1876169) (lf 107758515421220) (lf 1876169) (lf 1876169)) (node (lf 3342661) (lf 7969822179145682452492) (lf 3342661) (lf 3342661)))) (node (node (node (lf 79791760605869319544422404) (lf 109964249595928) (lf 91263491948580) (lf 79791760605869319544422404)) (node (lf 92484965266054652776169490) (lf 900818886352863256) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102158438020456222074355730) (lf 1008911876090396736) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880279) (lf 118760074313788) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801155093) (lf 1135002774548742190) (lf 972868784883204134) (lf 46732801155093)) (node (lf 135801968418983) (lf 810733700471226396) (lf 135801968418983) (lf 135801968418983)) (node (lf 51133398278219) (lf 105014769737770) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 1098997069152944216) (lf 1007711) (lf 1007711))) (node (node (lf 86322065875085) (lf 123158389325908) (lf 972885277557686332) (lf 86322065875085)) (node (lf 70922862567481) (lf 102260219002920) (lf 70922862567481) (lf 70922862567481)) (node (lf 843877) (lf 990896930777956364) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 972852292208787464) (lf 3490077) (lf 3490077))) (node (node (lf 10773348927598900822020) (lf 100061195714576) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 6107553867) (lf 927840484922605620) (lf 6107553867) (lf 6107553867)) (node (lf 9224444023324234301610) (lf 860280998456541222) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440987) (lf 8707773006888699510796) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335431) (lf 3277173) (lf 747678906030800916) (lf 1335431)) (node (lf 1333096278779019272) (lf 963883575726948368) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 565261) (lf 864791189650931766) (lf 565261) (lf 565261)) (node (lf 8855513644349823500462) (lf 1099000915765919782) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624270987) (lf 900827138327379996) (lf 111055640952868) (lf 13624270987)) (node (lf 31339638579221) (lf 1135009369000722456) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327672078421) (lf 8043744296414825070664) (lf 64327672078421) (lf 64327672078421)) (node (lf 8389615707) (lf 990899682979577924) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159251) (lf 1080971125167358006) (lf 9002893906963499352106) (lf 12282159251)) (node (lf 12416639157) (lf 9298023790048298139676) (lf 12416639157) (lf 12416639157)) (node (lf 68725718605909) (lf 105012487749640) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067569) (lf 6567707497755597504520) (lf 8658067569) (lf 8658067569))) (node (node (lf 778255) (lf 95660598820880) (lf 9002956971651933814852) (lf 778255)) (node (lf 109964384813188) (lf 138546787287080) (lf 109964384813188) (lf 109964384813188)) (node (lf 1876069) (lf 882786897200971796) (lf 1876069) (lf 1876069)) (node (lf 3440943) (lf 9002983960264349253640) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4630814725) (lf 89620666875920) (lf 7969822183543728963604) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 1135026961187029008) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998050958) (lf 7379562422871689527354) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662547) (lf 972882534818578482) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301985295) (lf 107214463729704) (lf 990910671452045348) (lf 5301985295)) (node (lf 64325524299797) (lf 963883575726948376) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441748119) (lf 9298122896727891165262) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926889492541) (lf 1098987168514957382) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1269787) (lf 105564055699520) (lf 9003074055346641010738) (lf 1269787)) (node (lf 1126004372998078634) (lf 1008892084881096732) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709890977949) (lf 1098983321566609416) (lf 123709890977949) (lf 123709890977949)) (node (lf 3187075) (lf 972852292208590856) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140627507527822) (lf 837755296490422288) (lf 8707854113463434182744) (lf 8191210140627507527822)) (node (lf 118211393151111) (lf 8855337970971087274030) (lf 118211393151111) (lf 118211393151111)) (node (lf 1958119) (lf 1062930883168428052) (lf 1958119) (lf 1958119)) (node (lf 3277117) (lf 6272640659568023879692) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355835527) (lf 123156241842192) (lf 7969885233938512265236) (lf 13355835527)) (node (lf 16040452263) (lf 102258474024984) (lf 16040452263) (lf 16040452263)) (node (lf 925793) (lf 9298239979323086733370) (lf 925793) (lf 925793)) (node (lf 16980549875) (lf 1062954527768805432) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 138551552344104) (lf 7453286337776762372134) (lf 10134659219)) (node (lf 30239992635415) (lf 864776894657396764) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348761) (lf 8855419057754612645974) (lf 53332287348761) (lf 53332287348761)) (node (lf 139104664527069) (lf 990907373118521426) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1286173) (lf 1135017068199903304) (lf 9002902921859335503928) (lf 1286173)) (node (lf 11658900734477227950108) (lf 963869282075574312) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1827031) (lf 882782499154460684) (lf 1827031) (lf 1827031)) (node (lf 3277077) (lf 9002812823478508863496) (lf 3277077) (lf 3277077))) (node (node (lf 1335331) (lf 138546786926608) (lf 1335331) (lf 1335331)) (node (lf 5973286921) (lf 7379562419573154644020) (lf 5973286921) (lf 5973286921)) (node (lf 7315742763) (lf 115461539381284) (lf 7315742763) (lf 7315742763)) (node (lf 3342663) (lf 882782497342455820) (lf 3342663) (lf 3342663)))) (node (node (node (lf 109960357789828) (lf 117658683621400) (lf 990883183660941348) (lf 109960357789828)) (node (lf 102816619602099) (lf 1008905279020367896) (lf 102816619602099) (lf 102816619602099)) (node (lf 1089990970954113218) (lf 8265105220901695832128) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 129755190755388) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840614172431630340) (lf 963877534721294388) (lf 7453367402570055188518) (lf 83418980840614172431630340)) (node (lf 9076653869361651925142) (lf 6863008536317934354460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 121510733439179) (lf 115461539487826) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 1062972122370768988) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682645) (lf 981902379597906006) (lf 990902974870536252) (lf 121506840682645)) (node (lf 11806492703664705601568) (lf 900825483422728232) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 106994141370981130044981282) (lf 1062926485121916940) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 7305793433487435923464) (lf 3473695) (lf 3473695))) (node (node (lf 56628540203047) (lf 981886979388424208) (lf 56628540203047) (lf 56628540203047)) (node (lf 1053962173398212802) (lf 1008905279020630068) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16980484331) (lf 828753597277077542) (lf 16980484331) (lf 16980484331)) (node (lf 3375457) (lf 8117540246923703418892) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90119) (lf 3539297) (lf 747678904554389524) (lf 90119)) (node (lf 127005875298439) (lf 963875879145439248) (lf 127005875298439) (lf 127005875298439)) (node (lf 614469) (lf 9298122882434240004148) (lf 614469) (lf 614469)) (node (lf 7584210991) (lf 882810541465698342) (lf 7584210991) (lf 7584210991))) (node (node (lf 1812045835) (lf 131954482479128) (lf 97860561813540) (lf 1812045835)) (node (lf 102816619585683) (lf 900819985864507416) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133264076883) (lf 927851480038883400) (lf 51133264076883) (lf 51133264076883)) (node (lf 2023609) (lf 891820484734795844) (lf 2023609) (lf 2023609))) (node (node (lf 810733704834072708) (lf 1080971125033140276) (lf 7748542329347709157414) (lf 810733704834072708)) (node (lf 31339772813353) (lf 7379535384781250838556) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029675210) (lf 630578720997998600) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 1099008066416705644) (lf 2056439) (lf 2056439))) (node (node (lf 990879889489084556) (lf 1008926174237950042) (lf 1098997064119550012) (lf 990879889489084556)) (node (lf 565315) (lf 1135012667535654952) (lf 565315) (lf 565315)) (node (lf 1876131) (lf 122605478903828) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 8707745983091911983112) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597587) (lf 3187075) (lf 8707610881700160389140) (lf 1597587)) (node (lf 10994520702000933650442) (lf 117653516222480) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6241689613) (lf 7896134305132256542774) (lf 6241689613) (lf 6241689613)) (node (lf 17248952557) (lf 972882534281707562) (lf 17248952557) (lf 17248952557))) (node (node (lf 1155085) (lf 981874339434151964) (lf 891820483057057828) (lf 1155085)) (node (lf 29140480991253) (lf 1008911876090232856) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327672045637) (lf 8855419050058031251528) (lf 64327672045637) (lf 64327672045637)) (node (lf 16980599003) (lf 1062972120760156228) (lf 16980599003) (lf 16980599003))) (node (node (lf 963870385950048390) (lf 900822190994817082) (lf 882803388063383602) (lf 963870385950048390)) (node (lf 33539064487979) (lf 8265042150715703230492) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321749) (lf 891787499385962504) (lf 6510321749) (lf 6510321749)) (node (lf 8657838145) (lf 7969660047360073564168) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564833) (lf 109955994812432) (lf 9003002007648207601732) (lf 1564833)) (node (lf 47834058006599) (lf 1080983764853276712) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852564517) (lf 909808494965243924) (lf 7852564517) (lf 7852564517)) (node (lf 3227955) (lf 666609714691473420) (lf 3227955) (lf 3227955)))) (node (node (node (lf 13221601413) (lf 98966985670672) (lf 909808493555843092) (lf 13221601413)) (node (lf 15839084684) (lf 837755296490422296) (lf 15839084684) (lf 15839084684)) (node (lf 925775) (lf 9298023806540972556346) (lf 925775) (lf 925775)) (node (lf 16846315699) (lf 882810542673657912) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892968591) (lf 109964249595944) (lf 6567806593440074252326) (lf 13892968591)) (node (lf 134702322573461) (lf 117653516222488) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 9298239990318203011150) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672658419804) (lf 1004421477716131914) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85232590957988797898440714) (lf 1080969474624847936) (lf 990893079265771576) (lf 85232590957988797898440714)) (node (lf 35738222026781) (lf 8855401011470265925660) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520860) (lf 1004384090159480844) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3211529) (lf 6789149491433807593480) (lf 3211529) (lf 3211529))) (node (node (lf 6509830173) (lf 963856087935844368) (lf 6509830173) (lf 6509830173)) (node (lf 8486466157489704943750) (lf 7084369478396991160372) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 122606686879780) (lf 16040911015) (lf 16040911015)) (node (lf 3473729) (lf 7748380185467472363532) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122313) (lf 107212852920344) (lf 8117540251321749930004) (lf 1122313)) (node (lf 1974447) (lf 123151745089560) (lf 1974447) (lf 1974447)) (node (lf 7583899665) (lf 9298059838636526469184) (lf 7583899665) (lf 7583899665)) (node (lf 1135041812513980596) (lf 107758515421244) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 14161207443) (lf 878304193596047406) (lf 7231952430489609371686) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 1134992876326158364) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332287234073) (lf 8855446081551400173658) (lf 53332287234073) (lf 53332287234073)) (node (lf 1139548161054703836) (lf 1098993765584724050) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 33537050976269) (lf 1080977171206242382) (lf 8707836081472738623544) (lf 33537050976269)) (node (lf 516143) (lf 900819985864507432) (lf 516143) (lf 516143)) (node (lf 123709890961569) (lf 1004413776973873164) (lf 123709890961569) (lf 123709890961569)) (node (lf 3424537) (lf 7748461248061741924360) (lf 3424537) (lf 3424537))) (node (node (lf 1368227) (lf 927840484519739408) (lf 1368227) (lf 1368227)) (node (lf 13490512009) (lf 9298023803242437673012) (lf 13490512009) (lf 13490512009)) (node (lf 15906726091) (lf 120952655151140) (lf 15906726091) (lf 15906726091)) (node (lf 3391829) (lf 7748515293456293724172) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 882786895388770324) (lf 1106053)) (node (lf 1035927981061849222) (lf 927851479636181008) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6241738821) (lf 9298239976024551850036) (lf 6241738821) (lf 6241738821)) (node (lf 16175194319) (lf 945860936248999974) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033517067) (lf 878297595318222876) (lf 1098976173398310948) (lf 5033517067)) (node (lf 8929061901273753084066) (lf 1080963973643681816) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51132995625029) (lf 8855365006862502707272) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007225) (lf 1004413780731969604) (lf 2007225) (lf 2007225))) (node (node (lf 810733704834072708) (lf 864791194952532022) (lf 9002956955159259398182) (lf 810733704834072708)) (node (lf 31339772715033) (lf 8855274910680699322396) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956382669815962) (lf 105012487553032) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023663) (lf 7231754255613330292744) (lf 2023663) (lf 2023663))) (node (node (lf 270359) (lf 1135026963804553306) (lf 7969903274725300846660) (lf 270359)) (node (lf 1630403) (lf 1080973869248479272) (lf 1630403) (lf 1630403)) (node (lf 1892515) (lf 860285395295158292) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 8707773004689676255240) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3539325) (lf 7231925398996240449556) (lf 2483101701)) (node (lf 12550791339) (lf 138546787287056) (lf 12550791339) (lf 12550791339)) (node (lf 5302214727) (lf 1008906378532257846) (lf 5302214727) (lf 5302214727)) (node (lf 7852679251) (lf 105015306321970) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246853) (lf 1080953531236483100) (lf 1062957271447273508) (lf 10537246853)) (node (lf 33538930286613) (lf 109956800512024) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762089264516544363790356) (lf 981897974504915022) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846250203) (lf 1004413780866187334) (lf 16846250203) (lf 16846250203))) (node (node (lf 48932092846089) (lf 981886984287633466) (lf 9002893911361545863218) (lf 48932092846089)) (node (lf 67623924949035) (lf 7896134290838605381660) (lf 67623924949035) (lf 67623924949035)) (node (lf 6510321693) (lf 1004418174752014344) (lf 6510321693) (lf 6510321693)) (node (lf 17249050817) (lf 747672307484622856) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564827) (lf 119852807421968) (lf 9002983996548232970314) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 6862999539014284247086) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876165) (lf 1004418175557320724) (lf 1876165) (lf 1876165)) (node (lf 3424567) (lf 828739301008506892) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764803079) (lf 105564055535632) (lf 1098959680723976212) (lf 4764803079)) (node (lf 61026049810447) (lf 85767544340504) (lf 61026049810447) (lf 61026049810447)) (node (lf 5302198289) (lf 9298086856935755857978) (lf 5302198289) (lf 5302198289)) (node (lf 68727329169461) (lf 909832140437930040) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1204243) (lf 119857706909736) (lf 7748398214159633039398) (lf 1204243)) (node (lf 1098979476296319124) (lf 981902372551442456) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798002144061472918) (lf 1135024762163740756) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792886373586534460) (lf 1062972121162809418) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698127515) (lf 109964249694280) (lf 7453367412465659838520) (lf 14698127515)) (node (lf 68723570860061) (lf 9298239962830412316700) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 860280996711710732) (lf 1826911) (lf 1826911)) (node (lf 3457291) (lf 8707610875103090622472) (lf 3457291) (lf 3457291))) (node (node (lf 4362346513) (lf 105557411561488) (lf 4362346513) (lf 4362346513)) (node (lf 40136939708425) (lf 9297978767246163886132) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974503) (lf 12818284580) (lf 1974503) (lf 1974503)) (node (lf 3178821) (lf 9002812825677532119052) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40134926082057) (lf 100066497314840) (lf 9003074038853966594068) (lf 40134926082057)) (node (lf 32439284441139) (lf 819754091852234776) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020456222141603906) (lf 8265069192104676802624) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2023655) (lf 115461539381308) (lf 2023655) (lf 2023655))) (node (node (lf 1220629) (lf 1008901984982138926) (lf 9002839861568947552294) (lf 1220629)) (node (lf 101717107859607) (lf 6862999529118679597084) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384969) (lf 105012488036360) (lf 14564384969) (lf 14564384969)) (node (lf 1056879) (lf 1062968272133914712) (lf 1056879) (lf 1056879))) (node (node (lf 85837127663781805736280076) (lf 119857706909780) (lf 9003074058645175894072) (lf 85837127663781805736280076)) (node (lf 1564847) (lf 1135007169977434152) (lf 1564847) (lf 1564847)) (node (lf 9445746397716005191840) (lf 972882532268441612) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3391773) (lf 9002839845076273135624) (lf 3391773) (lf 3391773))) (node (node (lf 10773348927599102173218) (lf 1080962874132037648) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 14564270217) (lf 8265042163909842763828) (lf 14564270217) (lf 14564270217)) (node (lf 16846250187) (lf 134153237332004) (lf 16846250187) (lf 16846250187)) (node (lf 3424599) (lf 9002893890470824935436) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 990873288056274964) (lf 1597573)) (node (lf 31338833174537) (lf 1080973869248479248) (lf 31338833174537) (lf 31338833174537)) (node (lf 7315480589) (lf 8264979114614571089974) (lf 7315480589) (lf 7315480589)) (node (lf 16040911055) (lf 990896932522786854) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476770955) (lf 878301993364799516) (lf 1062950674377408548) (lf 11476770955)) (node (lf 1482805) (lf 102260219002904) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1008916274136907848) (lf 46734814781461) (lf 46734814781461)) (node (lf 1777849) (lf 972885284470063172) (lf 1777849) (lf 1777849))) (node (node (lf 5838675991) (lf 981884785264377910) (lf 9003001991155533185062) (lf 5838675991)) (node (lf 35737953443865) (lf 8043645193033766928412) (lf 35737953443865) (lf 35737953443865)) (node (lf 68725987057755) (lf 1004400582565707784) (lf 68725987057755) (lf 68725987057755)) (node (lf 1958079) (lf 9002641686692668473352) (lf 1958079) (lf 1958079))) (node (node (lf 778267) (lf 1135039058432458864) (lf 7969939303522319876164) (lf 778267)) (node (lf 5704851525) (lf 117653516222504) (lf 5704851525) (lf 5704851525)) (node (lf 1990851) (lf 105013293056020) (lf 1990851) (lf 1990851)) (node (lf 3244331) (lf 9002956938666584981512) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3506559) (lf 828743699323617300) (lf 4630618117)) (node (lf 15772115115) (lf 1135024762163740688) (lf 15772115115) (lf 15772115115)) (node (lf 131405532684431) (lf 8855446061760190873654) (lf 131405532684431) (lf 131405532684431)) (node (lf 7718199347) (lf 1004410480989077554) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 95668450738216) (lf 972892974139195428) (lf 5301739535)) (node (lf 64325255864341) (lf 1080973869248479256) (lf 64325255864341) (lf 64325255864341)) (node (lf 103367511432038939215052822) (lf 8043744299713359953998) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2072701) (lf 990900776048754758) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252196339615170568) (lf 900825489529700416) (lf 8117540267814424346674) (lf 84628054252196339615170568)) (node (lf 138001260109979) (lf 9298086840443081441308) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725718556701) (lf 1062954524547579912) (lf 68725718556701) (lf 68725718556701)) (node (lf 17248952545) (lf 74770817515528) (lf 17248952545) (lf 17248952545))) (node (node (lf 1826967) (lf 85764591550480) (lf 9002984000946279481426) (lf 1826967)) (node (lf 127008023060679) (lf 837765193840148526) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 990896931314827284) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 945832893064970252) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 10939432976) (lf 8117450179329202356244) (lf 11208302727)) (node (lf 11745452175) (lf 1134992876326060056) (lf 11745452175) (lf 11745452175)) (node (lf 794697) (lf 1135009369000935482) (lf 794697) (lf 794697)) (node (lf 13724904574675183108148) (lf 972882535221231672) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 3422773267) (lf 131952334995496) (lf 9002776811174164250662) (lf 3422773267)) (node (lf 31339772796967) (lf 1135030259721961496) (lf 31339772796967) (lf 31339772796967)) (node (lf 48934106603593) (lf 1135030259721961556) (lf 48934106603593) (lf 48934106603593)) (node (lf 141304224719085) (lf 972892981051457618) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 14698111115) (lf 1008916278633300040) (lf 8707746009480191049784) (lf 14698111115)) (node (lf 68723570810909) (lf 864790088797028392) (lf 68723570810909) (lf 68723570810909)) (node (lf 778319) (lf 105012756185100) (lf 778319) (lf 778319)) (node (lf 3457297) (lf 765686707470549000) (lf 3457297) (lf 3457297))) (node (node (lf 15100813469) (lf 119852807553040) (lf 15100813469) (lf 15100813469)) (node (lf 5973286981) (lf 8264979113515059462196) (lf 5973286981) (lf 5973286981)) (node (lf 1974473) (lf 122608700391460) (lf 1974473) (lf 1974473)) (node (lf 3162439) (lf 8117396131735627300876) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760605869320014209028) (lf 113260637044760) (lf 882796790993436708) (lf 79791760605869320014209028)) (node (lf 92487031319406406334308386) (lf 927840484519739416) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 133605361377491) (lf 1080969471202066496) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 122610042732604) (lf 16577880247) (lf 16577880247))) (node (node (lf 46732801187861) (lf 819754099167117364) (lf 990883183661121574) (lf 46732801187861)) (node (lf 135801968320663) (lf 8264952078723155656732) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357961242) (lf 105015306608690) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 1098997064119607384) (lf 974959) (lf 974959))) (node (node (lf 121506572230805) (lf 131954482479188) (lf 990899676335603772) (lf 121506572230805)) (node (lf 11806208975238779568160) (lf 1008908577555300392) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 876645) (lf 990868890211549196) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 990866690986704904) (lf 3522845) (lf 3522845))) (node (node (lf 1368103) (lf 864793387331960848) (lf 1368103) (lf 1368103)) (node (lf 7181262859) (lf 8265069185507607035956) (lf 7181262859) (lf 7181262859)) (node (lf 1941613) (lf 860285396503117862) (lf 1941613) (lf 1941613)) (node (lf 3490139) (lf 9002920912068589207564) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1597575) (lf 3309941) (lf 7231871355800711905300) (lf 1597575)) (node (lf 1333096278779002888) (lf 981897974504865808) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 893021) (lf 9298023804341949300790) (lf 893021) (lf 893021)) (node (lf 1974385) (lf 860288695306485802) (lf 1974385) (lf 1974385))) (node (node (lf 11476885643) (lf 927831143905607708) (lf 118753161871396) (lf 11476885643)) (node (lf 64325255864371) (lf 900825483422728216) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133264076821) (lf 8265105225299742343240) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389615675) (lf 990899676537126980) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642899) (lf 1135007172595253302) (lf 8117540263416377835562) (lf 14429642899)) (node (lf 12953526455) (lf 7600959364060951412764) (lf 12953526455) (lf 12953526455)) (node (lf 51133398294557) (lf 122604673794056) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658067553) (lf 666607515668217864) (lf 8658067553) (lf 8658067553))) (node (node (lf 86441664369572614215221262) (lf 98959536357392) (lf 8117540277710028996676) (lf 86441664369572614215221262)) (node (lf 1026930679425286276) (lf 981902372551442472) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852630117) (lf 1004410478975811604) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 8707854069482969071624) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9463472261) (lf 107212852920336) (lf 8117396136133673811988) (lf 9463472261)) (node (lf 1400973) (lf 1080987063388209168) (lf 1400973) (lf 1400973)) (node (lf 1071978770998018190) (lf 864793388674187322) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662515) (lf 1062954527366152242) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222795) (lf 107214597963816) (lf 1062968266563715108) (lf 11745222795)) (node (lf 64324987297813) (lf 981897974504865816) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415303) (lf 8265123242996786741326) (lf 135804250415303) (lf 135804250415303)) (node (lf 68727329366109) (lf 1099000917913403462) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1946378259) (lf 963875884313002048) (lf 882806686598266936) (lf 1946378259)) (node (lf 1126004372998078618) (lf 1080949679992766492) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 139103053766813) (lf 1098953083654496264) (lf 139103053766813) (lf 139103053766813)) (node (lf 3219847) (lf 1062924286098178056) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 864776894657298448) (lf 9003002018643323879512) (lf 1318945)) (node (lf 8486466157489772093634) (lf 1008901980485746734) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2023655) (lf 1062972117538930708) (lf 2023655) (lf 2023655)) (node (lf 3350935) (lf 6567788564747913576460) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 123158389325840) (lf 7969903248337021779988) (lf 11208417415)) (node (lf 16040452239) (lf 105557411561496) (lf 16040452239) (lf 16040452239)) (node (lf 794641) (lf 7600959383852160712768) (lf 794641) (lf 794641)) (node (lf 16443662517) (lf 1062972119954849848) (lf 16443662517) (lf 16443662517))) (node (node (lf 10403094675) (lf 810743601377476654) (lf 8117369124431514189862) (lf 10403094675)) (node (lf 65424633258023) (lf 900805692213231644) (lf 65424633258023) (lf 65424633258023)) (node (lf 48934106505241) (lf 9298140915524447191126) (lf 48934106505241) (lf 48934106505241)) (node (lf 9445872513900345131228) (lf 1062964973599031378) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 33537051025429) (lf 113260637093966) (lf 8707773031077955321912) (lf 33537051025429)) (node (lf 1564735) (lf 1008905279020367912) (lf 1564735) (lf 1564735)) (node (lf 1827023) (lf 1004410478438940684) (lf 1827023) (lf 1827023)) (node (lf 3293461) (lf 828737102253850632) (lf 3293461) (lf 3293461))) (node (node (lf 303139) (lf 95663149137936) (lf 303139) (lf 303139)) (node (lf 119310502125765) (lf 864790090139303988) (lf 119310502125765) (lf 119310502125765)) (node (lf 8255266859) (lf 115455096930340) (lf 8255266859) (lf 8255266859)) (node (lf 3162451) (lf 909804095509331980) (lf 3162451) (lf 3162451)))) (node (node (node (lf 109960357789828) (lf 117660831105048) (lf 1062940778772611108) (lf 109960357789828)) (node (lf 100617462112403) (lf 1080962874132037656) (lf 100617462112403) (lf 100617462112403)) (node (lf 981902380672499858) (lf 8855401031261475225664) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023669) (lf 129749620613180) (lf 2023669) (lf 2023669))) (node (node (lf 83418980840616371454885892) (lf 981891933230809140) (lf 7748515307749944885286) (lf 83418980840616371454885892)) (node (lf 9076653869361651826838) (lf 819740899725983772) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003542139091) (lf 118760074371160) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105591) (lf 1098999268176199772) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682637) (lf 1008923975214694486) (lf 1062960569982206012) (lf 121506840682637)) (node (lf 11806492703664705568800) (lf 105558753935400) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892581) (lf 1062972117002059788) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 7453367386077380771848) (lf 3490079) (lf 3490079))) (node (node (lf 88859811120682653817520134) (lf 1135009369000722448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981897982089117834) (lf 1080962874132299828) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980517101) (lf 1004403883113906214) (lf 16980517101) (lf 16980517101)) (node (lf 3408225) (lf 8707836057283482812428) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p29945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xefe1c783be87830e3c1e0440187221002201c3910805120e1c984828993157426444cb8aba132a2b7c5590add143e2ad850e8a17156c28545098ab61422286c55b0a1947461c891d08adb15642b6456b8ab215aa2b8c5590ae14af61c792bca5270e4c94952038aba480a0c5c1eb031548361b6920ca3e3079c8f847d980921f62967c13510021d9e4128766a59b424c2569098a597170c107420d8b9a0832814d01f205244542519104a59349b41cc4791904a1e423d7c8250f5d4b1e117833aa58b05340c152c38cae0e643e9881ea21f034c9535021a042443a960c75f103d4afe2d983a2a57b018c2e683c6a57707ac35486a3052902fe06180bf00510e661c38398a483163400f923ca1ff1544393856298371c9c271852b01e64abc92092b896cf2d9c24584a50942414a5b3cb670932125482a4b67a0c212b48cb4a8798362a1c530830d16cd2a1e18b8a86948b0c5c1858a44a0471a9c29f86e298372a7c60d830f16f912061c98480a03f407c88084ad2045407e25284a1203d408695d9021095a43fa95dc499092a407a95cc1c5068e05040b652b7893246623bbc7cd0eed4a7e0e9929ea56b0514350846d09ed4ace354833c8743010c1d052b18c1a182c2cd52af8aa2071c2958562a55b010403c4ff7882210a47fb52aba0b6468c246919ca55341b48d3849723714a9e1c3803b01fa49b41cc44818c921202952c72b0bfe1b82951c55d0cf20edc267510fa052443c24b9104a543413c8c1849722f512060768480a53f15443938563245a0df219fc36b067d4a760718482a537005c00f8078a53301040849297803601e294ac057041d4a4e2ad855d08f94a462e585c70e314a3e117833c84f3079413c528d8726038c240528b8d520cfa7c9cf931f2a12347cc4f93893e124c7c943858e5e0e12944c39309012a1e543830b153d1d2e3fd874aa50f232443c831712754a16020807ea5070e3c1f185c107854a060f385c3041549fe05a825286830dac1a0527d86d61aa41a0527b8c3218542cd527983c6022411645738e6e15ca8c8c421083a10348c8527786d618ec31f8342a4eb0dac31d863f067949ce0f1808f04591f4e3fd87d2a4e3035401c82bf093248148ff80fc8ebf1fec3af526f8c56189438c526d8faa1d863df8760a4d710942138f14a4d316242c586b4a3b717348ed526781ee05b2932c5ab0b8648fa101c70d0e121c1c10183010366098a102c70d0e120814131473986d21ce40ec8384a4c71ce42b84815905620b440a52618e420dea374c0ad0dd2016c014525f8f2a1e0a92ed23f0e521c6292dc38f0abe15741e352538e72494a92cc6870d2a1c6292bc263013a031c2005255811e08aa3d2c8270f49494e2ac81d90ae5439e8738219042e41da873d0e7042a424a928d2510b4e168c8d45251a15e167c858524f81da1212172c36505c948a61b09228a49b0e3c02e80c7078d08360f3806304ba0832925c2e923b5492626a84dd1599491e04c83fea48b053c0a583fea4871f043cdc8330f3549063ff876f905a1dba91fc6a50d46166a91ec1e7041948ee04c8400a3b7079c8ed52398bde10041fe80230d56166a91bc369070948d6353853f0dc948ce30381f904a510f62af80c7087948c604c8402a45f14fc373522d8f92200e4028802a4571cd4351865d0dc148a60e9837ea44f0d940fc860704a60664173522586d61ac43058718a447156c1b586b30e310e7e024839e831719240768290831306240d0818aa4430aac25680d301fd0ebe2dc8051075d487e0f8921d80e620a63c2874790521d1a90dc5af22a616ac8b3c41b22cd48663f588330ec5485e2119166a42b10748a941ef83be07ba0fac1df006a07d2909c1df057607d2408c8231021484615d920f8d821962906c67d024a0bf2905c1df03e948260c081088c4f189c3118718a40f126406a80fea40b169c15f81f4a40719f409284cca403071c0cf85630ef220cc3fe51ff8f121d76409875ca3fb19fc3448718a3f71adc2fe86530c5a166a8fcc047073d04461f7808082171a9c28540838222004c08540818106003c04051f78ab215ca8fac68523e71a4c38c51ed872247b28f8c5c305de017c10751ef81be041a8f6c5f3014610028f5c38d07d20e828f4c6b10679037e06f80dd037910f630d843ca38f157c30d8440873b0e341ce46e982ea05ec05681bd01ba471a373c6e70dfa1ba28e3c1e7016200a40ba817b238d475e0f582c723ad479e2af843c8faf0e341d1473d8e7a1f5a8f1c0e102191f8e12290b48fb30e348f14795904e1e52087c021021d1d063a087e28f531d043d4473f8e7e1f628f2c38d0741478e2da83a28f4f0384087478f904e1e3a3cbc7a710461e5a3abc8170ead478608f81230051477e090811d00514776353814f0a15476e031820e86fb0d841be51d98586038414851d781c218fc14851d5834606ac0c351d3829a0a2419d51d18296053c20151cfa39e457c214914ea39f105c2099156a10b06940d6818683e3077c0f84fe3a10a47448e74fcd9f9a3ec41548fe2a3a34744852829b2259421684282b105320ab484751d1853e0ad484351cfa39e42168e882a5057642128e8d099054244928e7d09122420aa48a551cd9952117c50b51cb88ae116c2218a20a39311742238c8ca38f017c0de51c5808e0e8a8e1c045021d) (ReplayFast.packedGroup 6 0xd8c34f877ca7334e645ee834917a54e661a68353187947268e48a17191e114c65452f9a5f207c29cbc47909a1190e3238642a72b1a7c3665393807207b29c8c0a9038605ba9c7c06916e14e360d5850ea5d30fe4974482980ea20a40f9538b82b21acc28552398e3e48e29c4c7330d314e1e3999382a51f4a3c1bf538582821a7c198481783b2205a9c1c1d70add4e06335811b05cd4dfe2988b9ca6fb16a41cc537ba3be00a413f82fca35b049426840eb839a04e2073c0eb01ce06f27ffd1ad1ffe104c8d053798a5a14bc2938b40a6ef072c1a9872106260dea9bac7210d3a1484980537386d605340de5371829a0d0298fc06b263d4dbe29484e3253d4db630d80c7087d4d7608d935ca6d7012408647b78f6e1f0a93fc1d324fd4da6222845f08ae283a990c14d26414d9e11783408e9f1d3c3b38130a6cb01ac09c47bb8f7605b29b1c0e105194d8609284cea473158c91c86caa6bf0e4c1c88508a6bb19ac172535b85260bf29acc1ad23cd4d5e976816e8f771dd43dd53558ece1d3a9a9d2ed0d954d460a184f6a69f06b4286534d89c643fa982c1d726094d2e020810ca693183c1d8843ea68f011c95f53458d624d0e11b8340a6230dac98853418082484c014533fa30e41242569174a67b010499dd21300f14ce6021839ca66f1d9c3e2837ea66b0ed421d5333a1f20854851533181be0432997c14f0a7a061a996c159067d4cae079816aa6531fcc3ff532786fa05bc992c7750f914c8e97c8398a4c71cb49315321845e49f20a5c149029600a298fc11502714c7631e928ca63706f41798262a633053493e53178b82166a98ac23d048d4c4e33a8718a6231ab419f86438c861c62987c05900f54c362f8823ca6171ac41a053098d4e14ec372530782820d1c0b752e186aa4b82982c7370ae14c0e390930186fa4bfe36692fd90121f0a97dc04707394be63c687d48beb08cc2fa52f786f64bd63b48138a5e7477c17f52f18d66143a25bc11b096d4bbe02280b0a5db1ddc41752eb828a13e2973c5c325cd4ba61d9859aa5cf015c91e52e58b8648f2971c5b307354b86390837ca5bf170421c5271a4e204ca96ec14f0a194b6e2e683c4a5b3050c29292d78d3a13e2965c3a507e14b1e0ac86b30a194b0e079816ca56b0ec421f870f099d4aae392837ca52b14f42b8528f8eb21f22931c54124c549fe393837c90331f2c40c52718ede1d92932c31706ed498e0eb85708ed31da43e4526182861a7423684f6a4af170c94a52558e821f4291cc8090ffd48860eb91f6a427014c02a81bca423067c3bf52058c1e10fa900c5a5258547ee1d884cea3a703b43248292906f18048fd46e9808a1ba241ac551240120ce0f392ca90630e4492b482d96ce4aaa415c5a72421209e1b592c6904b154c95a43a387220e8a411c36724fd20761b7928e902f1564931481383ce4992406c36124c1202e0ef9270900b178492a47fb807248123fbc5a724251f361c8923884eb00ec91041e583ca09d20f6c1df03d90dfe1b0837e8453078c114422d83c608b2115c1e304550ea61b691d287130e241d442e786ca0b9a0ffc1e103fd094e1b3825285c70d94171425186ce09420f9c1df03e5089e0f1822684f7079413d427783ca09da1bdc36106f50de61b0837886ef0d841bb4473871611ca1d5c38907550eb61c483ac88df0e2c2374475871611d2238c38b08e113e62a984f88ed71f343b547cb8f9a1f2a3d1c7cd0f45067e402819e8eeb20143ba47bf900a1fda3acc8050eb11da640287688f1b1efc3c6474d8f7e1d32006c7fb00191d4e3fd87528123205c048479f902e1e7a3c9c8170f251fa641287e88f5720943d547ef904a1fba404c82d10551fce41687f28fcf20b43f347b7905a1eda3bec8330ef91d0e41987428fd720cc3f547b590661ed23d6c8330f59051e40981468fbf204c40e47bd90261ef23d9c8130f651d4641187508afb209c2be473b904e1cea3c0c8270fbd1bee41a86fa8eff20dc37d477d90621bea2ddc80d0b7515f6404857c8ef7202c2be419f8efe067a3bcc77d033d1dae3c0819e8e9f1dec0cf47438ef2067a0a3c76b028d02463a78090801b1d0c006473b8e76003296ac0490fad0cc61b1833089f7154c27d44f78aa613da25ac555096912de2aa84b68ac715442b152bf871a4afa87fc1d321fd4ace1b592b287430e341d0410b8ab6042a2b9c5590ae50e161b48384a52b079c94a51c5871a4712945c36b25154a761c9929ca497173492552298e4e48a2939c5e124e508160618204a48b0e4492252478722491a927c649249d48c61c8923083eb168c0fa523b872248ea1d7c389075d0e7e1c6839ea3f30e348fc52d38b5e47aa8f4c36b23d1477629f91dc84c70dbc13144418abe1102968c3912389141e2ad850687370e341cd4405872210121ffc39107fd0ff61c883fca3b307ac8ec443b8abe10ea21cc55f087110fe2af843e85f70db417d42ff86da0bfa180c36d060111f61c9847c86870dac1a1433d86d60cf219dc36b0675083e0f3820e8417079c105421183ce0842146c1eb05190a460f58290890b0e4c242447f872611fa104c1e704110f161c783c489a3157426844cf8aba133a266c55d09990be61b682f885fb0db417e429583d60a52147c1eb051d0a4e0f58292847b07a411e43c7871e0f1a1e1c38f0785)) (q (ReplayFast.packedGroup 6 0xe4094821910514efe1508e64a6d3003c00d810ca3974c8c0f94e1b86d60db41b7820900360a542c5820a9c330dac1b68ea9278a38ca70bc0970479384e1b5836f1c1f17cc051823c9c0f0a5c1914e01801a1e2a6fdd369239632342248a149bef0db41b792809b8b179c9184d8980f6353600c80b080ef01dc703841d083637da03bc077124a3622689c12f00e924962d792d490174c8c90543a189fa48c203bc3a100ee4f3c70d40779a26202c3488076901716d42d893d88f2f01641e240779bf60e84077880b0f2e344c9ed878b0e9624946e28039275e0fac03b8d4c9a274f1c4058297124a371401c93db0f161d7c07c83a11c26128c70393af27a501de689821900ee0e6a492d3d707411e5e70384971c1e4edc16543a1a78e4f6c3c487df10160a5c6e280390f161d7c07f83a10f2e386c70b8e191c02059c6a693af27a11e5e3cb880b052e249432c83551c01385e6e28039278e202c14b93bf1c2e4f6c3c5875f01fe1e5c1b586dd1c024f761a3835518ad0e866e28039278e202c14b93db0f161d7c07e859d0b52381c1d0839b1a260fa40958e12a7b7371401c81df10160a5c90587fb0b3a16a470d8e0707424f729dfcdc503be4f6c70d87fb1b8a4f1c01c880b052e4efa9edd3c71b8a00e4405829727b64f749dfd3bf0f154f766898dc510160a5c9c982190d1e37ea9edcdc50072202c14b93db1c0e16a49ee878b24154f766e293c70072202c14b93bf8ebe4efc07f53db8b6a0e829d8c36b06de17a495f801104794ebe2da91c49bef35341228e188f2f1e5c6e280ef1bee16742d48e07275e4ec40d381af06d247140c18b14a7634ebc6e28df70b52381c2ce8369238a35340548a04a75f37146fb85a31c32169c70d8797275e4ec436e8e17277f05a470053b182ba37142d38e1b0e0a069c29a8e170d1a47dc2a653af9b8a37dc2d48e070b3a1e5c07793af034e06bc8e28182a75f37142d38e1b0f2e0da49eb8a489bef4efc70d8df7275e4ec29ecce1927a3106c70353b190160da43318c789bef37dc9d7d3bf1c3616b46e2880b052e1e5c01c920b0f161d7c9e393b11c0e4f6470993af01f247149e853d9a77e1a3470d53b189464ec29ebd3af27614f561f4839aa75f04ac25193af1a254f466a693d10f2d37de6e2880b052e1e5c01c920b0f161d7c9e38df701fd4f4e6a693d182ce38026fbc36b06d230fc1a78e00924b18c44928df6a78f03540698e0f276e37da9dfcdc510160a5c3cb803924161e243ef93bf1bee18c49e393cf894a12b47098e07279b0fa49e5c5af07354f1e40582970cad4efe6e2880b052e1e5c01c920b0f121f7c49293b71c1e126432b53b786d60db49d9c0ed0c920a5298bc5e70c050e861f683a0a5a716bc1f491f89beb16bc8e2492586d60db4316862f052a03b470747979b123714405829706d60db44928df7058e038470d82950b4e18b46fa92d3275a3714015802f007a344c3cb8e06a5a70dac1b680e1052a1924707880b058e386c24a848b1c26381c902c04925a537d64928df706d60db407082950c5a371440582c71c36169c1618e01052e38643608df51c1b1e243ef86529beb371470d85a710160a5c9e381ee924b249470c8df5276635326face01124a202c1b5836d06d208fc6fa832718222dc470682c91bf60c3c5494e0d9c323804386836b0e0a0da470d86e10d82311a492c2411c0216ac9db80411b8a202c14b836b03720da46fa8327124624949df93cb0f2e381c2d4803d24161e0c3c487950f4a1ef4939822d06b6383400586b70bce48ec13d86030c5a4c5c90247978b564f32001c003000a08b43cb827aa7970c9c2d58dc510160a5c2bb857b0bb61784706809908064f2c905803d1c0e4f361f691e4a797202c14b87830f121e943de827b06b20d6c06d85391c1e13f470b53bf9bea16ac7008dc510160a5c6a680350c524efc93c85770bb6482c3c487bd06b61adc30153bf9b8a00d43ca87830fee10749df53b79b8a344c0178e0110160a5c9db823f048a37d470c83270b46177490587830f121e543d287bd24e608b41ac835b1c1a002c0ae86b70d8a09ec70b86371c1e13f42a553b79a9a4edc1b583691a9a344c06589f6a76710a470385af27654efe9df8e1aa76f38041938df504824eda9e4c79f0ef14f1e7008dfb1c361c34382836d06d2386437086c1183e0c3c55553c58c7e0a3a9e1c34717b54f0619385dd24f11d463a88786a77f1f6470353bd8302470a9ddc63d0dba199a03bc3c9019601da9dcc18302ce4e8e5788aef06922bea9d0c5c107894e7e31b80db08e54e76071810c87d70fac1d0480b86d60db41b493a31b8a4e846fb828f03164d8c9ce863f1c1e36245e38b531c36202c18b939ea74337149d1836d06d24e8470d82a9178e2d4c9d28dfb062e29ba9dac6570fbe1e229d0cdc506da0da49d085ad27464ed470053b7884638629dac36d06d22f1c1b58bc5034e06bc19383471bea2bb4120823f030638646a693b3a5aa10a470353b18d1a384a9d7ce0726730fb499c53a386da0da419193a2a75b195c9d5c8210f1a482a9d1d3a306d22d5c6fd53a996b60c2c5ef53a78c7a4a725abcb5706160c3c5394b5794b20c345ab53a586da0da419153a3a73a37dc1b683691b8a4e8614d939f864637ea9cec36b06da0a3c9b1863f1b12386c15f8dc4a737) (ReplayFast.packedGroup 6 0x353c9f18411048235ea1f2c5a9007a482a16fc7a50f050b761f2807a84530714993408d881e0b140468e651aae08a420d8e7c845300f42d48e2f1b2e0a9c9058783070e4fa471082290122125c25484ad1cde39e472e8e8084eb1b742d88666812301dc0f0836b06da0dbc5e48bd5176609cc76d408d881e0b140d381af011a356c6a88d43030600f42d482a124161e0c3c5878d0ebe0244114c2cb0d1e0b4a0afc4111af5051e03b81e106d60dbc0a3409181a60e1c03b8aed05ae354c0488229064e057c6a7422980ee0dac68c415f80ee07841b5836f06d209cc1a38bb1028f07f40fd877b0e76176c042823c81232bd413a84a31b021a446b7408d881e0b14048808d058a38cc150807706d60db41b7823f16aa388a046cd9b007238cc1508cfb0596091475185a324161e0c3c587890f0e1e543d2875f10223bfc3de830301a601dc1af83270bba057c13d81e5045208b435e86b90c660b740fc824d049602343bf8b75033e07040a34163825601d20afc0d300ee0d7c19385dd045208b413d835b06ba07942fd824d0496023431986350e4a058c16e921081232ebc16582d30122106c1228e3e812300f42d4829724161e1c40887890f7a1e0c3d287950f1a02440af82df047e363216fc32705be08a4113857b001609ea16fc327070e09146dd85dd05be08b400581e485bf01dc0fe82df05ba092c126832719e607841af85dd045a1dec046863507ee17ec1ad835d0e4a071490843f780ee07e419383f706b21c8403b81fd05be0b74125824d064e49cc6d28cf303c20dac1af85dd0d8a1ae4116877b1b6e1dfc04686370f7e067c6d584fb039e13f44fe43f786d60da49f54147864e1ef41ac81cb0e420dfc3e487c1033e1df406b808d0d3a051a0afc03d0b520a5c90587830f4a1e5403b80d30946057c19381e504f60b7416f857b0c6a08a411681f9049a092c046877907ed2dd614b836b06d24fac07c477986d60d7c1b486630d222dec5b88a5d19fe1af40e5921087ef1a441228eee82bf08fc2518e6081230a5c2d4803d1b1e2edc90580d3052e0e1c03b81e106be0db41b783690f061e2c3af80ff02c6057c5ba8347183a2ee416e827303fa07ec2be873b0bb60fdc05c8e17012233d43bc4b7580ee0dac1b6836f16e92ede03b836b06da0dbc5db4d8f80ee0dac1b6836f1bba36345dbc32716eb30545db81f916e92ebe1b58baf1c3e363c1508bd5064e37a270fc36b034e06bc1b482b917aa2f7c1a3834915ea30040c2854113d2117c5fe4baf975e363c2568e4109461a3471e4baf80ee0dac0d381af06da0da41508baf1bd2125c25684a90946387c16b8bc5178e2bb41a48185179e15044f0845f1795387e7128e1f0822393a712d3e91c5638947148e5d8b624eea727cf031cba1a447774e1f9c3e384c7688ec50d22393a70fce2b1c3e39863488e269bd336346eece1327d236942088dba975f0a8403b836b06da0dbc5aac327175e2d545e24d1986de2ebc5aac1f916a92bf657e81f915b52bb61b5836d06d22f145e3834715d911ce1a78c3e858b0b14207cd491ba6106c1228de8858b4edc1368077081e16a42d38e911c323aa414b82c5058e391c6cd821300724ed49c9878b0ebe346424684729a3303f409684738d1a3a5a207d3b700ee0dac1b6840f1d3a00f42398d691a86035424b8d191b0218fc90482951aa64fcc009801b042607cc3c5875f0fa603f41cc8129079201ec6824d199d3a103c2398d43057e4edc6b4807703c2483a239d3d9007a4edc03b8edf1dca37742398213042a34649f8920a9bbb0ae49f992091d0111ce9db8ee5276a00f41b5836d03e61e0c3c587810ebe1f4c07e80ff073205741e493f51b120a546ee862d0c7e11cc69e84df02523bd434b8e609dbf4edc15f84ad00ee07843fd87890fbe091432b862f1dbd3b9625184971dae1a347724edf88363b7a6c4c03f1b114fd6009802101614fce1b5836d052e0acc147863f1cc14fc63c587d307320f2404053ef883639729f5c35516e14f66122841b1b754ed606793d8a41f483c3fd520986d60db431f82c5051d346668c868f1a793a76207826d1ab6366c9048e9ca41f18bc24c93b4a4130a5c15f8e189d3b09147518e6500724edc748826d06d60db4905878b0f121d7c3ef882b1c323aa431f82c5052a391c009802100363a740ae80b09dff08fc7114e9d81aa03fc07c848d02523a5c69083ef00f520ae24c862f241d103e9db807706d60db48eb93d301c24d8c31682970586103c6ad8e911c8e084c0f787890fbe39940228ea9048a3a8c415849124123a72329c3490ca53b6e0fe82250af9103e1b6836b26c60a5c01e93ab06da0dac9b1829727a618b48eb93b7081e4faa70bc36b06de385a207d3b706da475c0708edb06d64d8c14b93d30b2218b438681af0cae4fb42858eff2462103c76853ed808a482276dc04527da011424a84a724123b6a9f6cee5091e482477f53eb9ad2360424a8656a7d30dac1b785e91c2d4f9e09680fca7cb0c9c00153e39a9e384c6b153e186de4f7e1b4826aa3d718f49444df78b5a47aa03bcdf700ed4f6e2c8823ca7b303546eec36b06da4edc14a863f1dc937266e493b71bb9022e044808b1c46384c74553d78b12180a9e9c36b06da4f460708294a79f1b0c32c4b5796ae2d4a9e3c00f0219443e256910ea78b))) (q (q (ReplayFast.packedGroup 6 0x3f442088fd28d8b1b14360916ca88b05640a88482a887049417f5441889e2fe29aec1a3099d27f63f987c283e303c4098418d93fa3cb41538f5c82e305c40c68172831f00e40f8413b84da4d7209bc13b031e04da0c9c19302d950fe5fc89ef08a6302aa1ec05f041d50ee5348b85061a2db297bc1cb25ed46c65348b9b09c62ea27dcd1b1215e10747dc543980c648f2a1bc9fd1e8128fe5118445147d50d603084c1078950160789404a867015c02a8300a16742cca198f39079a3ceaa19c3d507b6429a859cf3d215a0f3c8595431805a3ce2a17c0e1052150b61f38059103d50ae0a6833ea363106c2118fb2a00b46a48d88413200950a601d84ad284f18c4900542580b20f0aa11c5830afe0ba427d801b05291ba60f386e883ff18dc0ff415f8546057aa0fc675283d0246162809090570af441545b78b3e16da9e2c2b327894c7e0e4931e90630dbc41854158942508a9cbc5bd28291e660198798a4c3147c930526583924992919c367246509e601e8278a70b19d49cb532f869e4e1294ac1d725294b860e292e0900b075c99741e383c620128eec55b23b924d6a129427126a0d1c459542786920d5444c54259246252c1a7889aa00f420480384ad20ed36de24c8db6a84716941ed8398a84313f4201541f8b32165c8f080290772133a9a6c51326994d8633e9360a83b16f42df871881b3170c06c541b845e2ecaa0cc53d26094726a0991c88a17053c28543c180c20f028c5d41907b20f4c8c554199f160f2c7c15413a8265064227846719855066a098a21089a28faa0bc5eb080950562f185ab0b35504e23284630896288aa08c05d0379503e22b845b08b228faa06d40d20660a8480a540d85720a8c845540b863a082a048c0911ab55026321829290ff072c09a487d90fa21fc2cd5407838a073c0e58998a80b11b428f9062a8070d141a38af6858309bc16054018c26166a9ffc70923cd4ff6050850308054fee0ea9236a7e3123425284a327e23ab26bacd47091a12946ba5307838a4c1a6bdcd7b1abd36de01c82bf1b6d4fe615f82ab1b954fde68c84231df94fce9238ec6a73f12cc9cf53f19ad23a525dbcbb7167949b693680fea5f34be41cc5355807e4d529d4ccb319aa114c516525fa7522f22715d3af1c551fee0ef87fb24be20129f5c25506814f9e2238b928ef7006c3bd53e39d8e102c77953d99d86102c77153bb9daa102c7834edf8aba157c76f4e0b8aba157c70543df87be3b429daca6714ca1354531539381aa12349f3535580ae01e2993c2e90522006c27d53018036083a68ac55d0abe34a495e8d149bff15742af8e4d257a37fa97ec2c323c54b6e16180e12583011408651cb807a472a92dd25b05360ab4718525b9c8a0a847164829809a20a2927c55b0abe491a916cdaf1a863642907c313026a1da41bd51ad852e043287fc42f07593e463d282769e3b12cc7264eff80824a5c0864e2182ba3882772c2ff05213b7e6e392bd1bb13b6e0e9872706fe48b487f4ed18ab215742794e9da6aa04ca705ce0b257a3a22740cd8d1d2938562ae855f1c2a4af475a4e7d81c20a4a73cc63f01c20b1c14945498ab2156c36e85489ac74ebc2ac81a90362156c3ec8d629cdf138c65645b996fe0c345b443ad80a216e41d64db78c5e36dc9034e2b808e4afc7154e618aba156c23f92930036162c92d4e4f82ba020a71fc117039a137438f8e2fa59e158a715c70b0e0615642ad86e10a85363e2ac855b1b1d38a62d992d49c4b18fc1494e218d6e151a70fc0cb085e26a270bc55b0abe0ffc1fe80110b021f5a6f4c45d158537762ac855f15922aec2288aca9b7715742ad8d429b6f4b0432c4dab8ab215742af8abd15a211445694da58e4a0de26cbd2fd0d9535b62448d8d1ad9363e36e85429b1b15742ad8d4e9af712546b64d759b0a35b46b4c63d2525358e0c185449a9f038c23f4d438726493a68cc55b0abe30562f383fc977301641e045418e5a15049c14bb79682145c59d4bb38d6605641a04bb186aa0d3c5494baf8e421a749804b7580c64b6a5aac5c309f527f64fe82a905563c624fecf1d057e3cca40fc5c107851ea627885728f330af40b392068f1f1a9c283477d881a3e423bdc58b041d1de62f384008d7b077c3fd45f38be6100a06cc2552479021e1c580d9010e1cea2edc5db0d731cc438c46358a86053c2a64633829e143a2edc67109e516de15e882b02ce207c3af920689f70ba410743f78d521b821c3c0a101460d0216fc67d235909e601a802f1e1d09d611a8155067507fe06d82a104f60b7c9054003800615e40f787830f2a1e941c3400384ee000c3d4878903d9057e01c832701a608b43cc87950f521e0c13d8579241502466a88091052e0a6c9d28d528123355c2d4803d24161e0c3ca87a501220fdc9f181ff05921a446b7849b091235d46b4863d04ea057a0ffc03d0b52482c3c187950f4a02441fb8d4f1c2607a49f1878f00ee1c340d78d5305ae084c0ff82790c5a18dc6b48393253a14342088d7b0b6217a436e859b0b9e180a0ffc1e900ee002406d81ff1ad216dc1c9863d0b5a166c20885e91af50fde03b832724e6358c1c382d71aa61a446b7849b091235d46b4863d09fa4a721c3c27703ca15ec005822c812300f42d4920b0f060e1c03b836b06da0fdc1938091182a0b2416b8d5287ef) (ReplayFast.packedGroup 6 0x319c1a28c4a81f300e40f991ff01f154c621c952f878a01748f3552d80920e72a95c5ef07f954a6931845d1471549e2e985cf247d040639991f681f7040400280faaa4b17041f385d89c03179492c41df83be08540268e0103d92b6e1a48adaaa0f0e3ca9254e3862e0c2c54654bd95ba2e1c1a78b70969f0d245a75497a97a525a6dbc5a71b6d20ae2cf882a8b6f00cc2db4235846a541aa6ec18129c516862fb85a0a9630724a5854518d4e5142996c6b3265950560189414a8571ab4a15545f8d4e517aa21c67d288550e62e69438a70b047c9c2531b86de4c6a311c62329b944068808213215954962e2859aaa47548c20d84231fa1548e8ab841d1fb15486205914eaa3f004c00d807eaa0b132427e92ec8b7b16f42d785d8843b08743c887c49feb54147fa51938bd60ff27facff5081a10748c94ff59fda101c7fa5485a90a480aa8ec5bd0c39546e1d89360aa3320b45b384a309124192a27d44f19a9545e22c8cd4aa2b010c95f5513808251baa88c76906ed543e02b94e8aa1b148c2978cd09f6b101c7da480b807a202aa83c15506815396a8394e52035541e24a84ad20254f9ea83845d27cd171e2e3820a95370d1c54d5503aa065322a27d44f1596542e26a8ad2a89f138ca2750f5a1ea3dd410a909eaa1343947af82152121536626c8ba0a22b53645c250eda03e44527a7cf4f212e542479f4f4fa1da54241098f4ea1db3db410a90ecaa13086410b907ea2273e6c8898215217d541e5ca844517515416205842308363f92a81c8190c415406246849f237153fe252849d0916418aa7ec4a51e4143be10c821521dd53ee10b9080a6470f942d4803d264542ee24490baa9f3137465d54f7a072410c24a903aa9eb035424b92a6a9e7102c85454278062509aa63c2d5298e0b32a78c2d505d20b4aa77c495240153b6203841b1f1d53ae203910aa9d3171c91e54e78b8e097491e5163806248027cbcf97095a125c8b14f97a2b212648a84f2d9f2e3c8479284951e593e5ea7384ad092e3e5aa73cf8909323e02a72c497217546ee10a91baa9c70114a4a54e18c5e1962a6fd0ab201e126485854dd8b7a536e2d585d8a9b32de41a38ae4a1d33da484a821521d1535e64f84d9156951f61a3947ca9ab115c22c8990a37701348dd54d38e021c3ca61521da02a04a484a51bb805e48740f9519ba36a46848d4848b233546d68da8489094246ea8dad1c1092a46d2324c03b095a4802076c64901d952fe01c8f208b43168492841d3a97e074a372c7090e021b92a3ec1410451074e0e9947ca9a3039c23f54cf83962202a66d063092a415aa65c42f12995326392837ea98f038408446218e4a1882a62c12b206d530e3318698a2fb45f420c840922e145f68be840722ed53061c7838d07e152fe0e981cb038a294aa5ed4bd06920d5458654bd98b60d1c5a654bb845e4dc2a48c69f02821d963b286cca8930a5416947ab8b8a5122160c7ab05811c564fb8a0c81371c5c38a85ed047a524404d81bc8897279c22589e4a97328341ab89e2a58714dc96149f7937a26fc1a789f6a96f17e49ca4b1d86960d3458e54b5807e02c20b9c0f102e526f61a48355137952ce2248cc2a963072c0e089bea95f178c3014b178a2e2c5a890d03722420a9c84854ad8c02166aa55c45d141503b60768482a9533dbc1e79158a6bb4d748fb54a7a94e0d4c1aa89b8a94f27241a889f0a94b06842b854a38e121c0437054a1802a008c0584d4d801e3532a4fc10303051f9e384870f0fcd52761a58c3ca93709f413a54478e2e1c540729446a93308d40525491813e5242a4bcb1918860d3c6414c4f868e313aa4ac0e302110b8e08a82e2a9270d245834c458b8a0f1a5eccbd917ca31141a58b1aa43f00bc90f41d383a6071c0e68a4897db2fcc5f7851717d952462f6823ca91f0a8c892548d990a2c6c1a78c44a917452c81b82ab2241308608b81151841515ea34945696230d141a88353162151f655381c1163105ce1a8947d264a05ca5ecd48b15f20d1c5ec548b86a20d1458754898bd6100204ac095012606f2a43ca5301ee29f2a42c12528ce0c02a41c02102115206a3382d2906b14640a18834a8570a14a154e2f8e3e38baa3fc5bd0bb151f60e2835106f551ee5d98544a8f3162c2c8861c826b03cc0e583550a6e20343e287c90ece1dd409a547783461332996c285265951d617e82fb024248f2a39c7090e1e0a24a398300a4cf05041a592669c5f073427180f50a5238baa39c1ab068551c613e833e8327079c0f582fa826b064c09a47bba65e0d3c0a087baa803185ca00505da0aa41741e78f26a8df1c5c38a80df021151b60228108a8d713342648123078551a61c9838f0991519e0f583930c92166aa32c2bd21814b3e155908aa55f138c0e680f3259e4abaa31c7010e1e197c18e8698a8af478426752ed899e515c26447e78a1e06ac2684765a5da05b2367c5330c9e1b3a258c533072e03d4327813509621f9c3b2546181e605c2a2fc53f25b951760928300a8b7046c25a5437a8b650dc57c545b81e203cc5ff543781ea2cfa0c6c18d286d016602c843aa8b31c7c2948562a433486409c5457823e120aa2ac1ab0601514e3b4887ea8a314ec286544f89ba3332a26c0df024d512e38b87150e1e0c0419981bca8930ec430e544781d206f28e7d1cf1fb2)) (q (ReplayFast.packedGroup 6 0x206e7808ca48ca3154c2a8860f09da12fe652845919cd0286011873f014112f6011873f097e12f4050c0a1080512fe011839109d211c42ab85530a9e15440d181a5034e159c4c38cbf0ca2206c21f84bf0776334425684951b5a05f492e854690371c3c21884d08ca3008c2ab85530aa2159c65f81a5097210fc307951f19cd12f6011873f07fa194425c84bd03721c5c21f44bd8ca212f439f854f037a0274a10465180461cfc23885530a9e154491883fd1036125466884eb083a325467883cb1ac2176e26084330379008e276802287f7169467e8cef07b237aa011c02307f611c42ed84fd0ca212b424a8dad1016206e20e8d6a9017060497746518bb60e5420d841d0ca215441b58cf11a024fa416287e599ea33dc629832719f1194627483910e7e15444b98eb90bb611c420e841b0b4a140427e851107e6153c3288ee11ad6189ca8b880a8ca30e4439f85db08e2107420d850108de1f943b08dd51afa19442a6815d030239fc6de803b057a481a328c46f0f02206c31785a50ca13756238846f0f02206c31784e90aa225cc75c85a50a9e189c30186518d6e1942011c47109d21cfc2ed850109fa0e442ab854f0aa2100491d8023083610746be8cf11ad63ae424a86270c0614ec65845db89da176a41bc015004a04223f0c0112905176e2ed92550bb611c427484fd0fc24f5474984991b3a33ec280873f0722153c2a883fb09de399c41b8dd49ccf53544ab4dd587223ae48f084d1086247ca41bccfb09d211c42a78015005601146ae8dd50846169c75286030db6399ca0e82bb275620da92ac5570aa2330c2308a208bb713bc280873f09d20e6c92a8cfb0a9e183c2ed525599f60e442ab854f0aa248ec4b18d5d1d7249523f0c50109da1f8292ac4230c4e3a9275cc5bf0cea166a3f0c4e90aae153c2a88cb109de19c41cd8c9719f6116434987190c1e335239fc5ef0bce17ac92a84fd07f2162439f841b09d2155c2a7855109da13bc646839b282633ec2ed473f89d211c42ab85551dc24f5475285a5092a11bc3f0873f2a5237ac0008031075634e475c83ef284954a61e583d91d7250b469c5255a4aa13b42a9951f8a8615142309528a4ab179c2f785530aa213b467385431e0b1cac3704f0188b628e2738ce931d1a357404c8e70808f011c77bc09901613b06399856a9cf734c42528d0a9b7336e42528eec9bcf12742558db29b4f179c2cd480b9b4e379c4058e7a9b4f179c1d08d031bbe202e15d880a9acb35947648ec129ba369a773c0350fed3b762ab85530aaa154466d83b1197d37c6396856a9b070efca128d31097234b269fcedd09723bb235ec01b021113a62d7858108e213a46f885ab1d4a108c2058d5d1d1a02641d08e931a7e1f943c0878d1036360c6ea86bd25de3672769c2c3010539c66c1846f016212647384ebd802201e2755c41f1d4939c60228d9c9be313a474f841f1d4a10846f84e6d848a3a926f8c2451ab9370620d8efa9a0739b41d08e708b3b01149fa810889d311c4274841b0b3a340c01e8deb083237026f5c4951bd5370620e84071b8137ae1cc925508dd37062c085ab1df635f476683a11dc111be2a985550c5e11ba681c5ab1bd513a62c085ab09d23a94211841f0816357474f8e8d07423a4c69f87811036340c6c1c1811b3a20ac7334d038b020e847498d3f0fca1e346ea83c90b3a1af46ce80831a060a5c691802f241534fe31785530aaa11d406780d527da3672681c03f0302547c08447f1813200a2274c5ab07920f641e5841d083635f475c8d39007e4c3a238c4e908e23aac20d85ab1e0911c623883c90fe113a623883c909d21fc475544e988e20f24681854f07b20f5c1e5841d0832106c2038d3f1dee3af46c18f011e0a3b4c2e0942d08621e5c2f38dc5097e140438c86270db6180a238d5771b82154c2aa84e91d5600ec20e84190836101c6c18f011e0a3b4c2f383a11dce035424b84710e821f441cc85a91be113a6abb8dc10b5e4ce469f8df51b0655f477393d509d23bda3f8c39b0b663c1421192fb1b0513a62aa855102561234274957b0f021fc2abec423081a10847828ed31e02179ca1080110fad024e049809923cd55ee2a9855501aa11c2abcc7370ad555deabb89251d5555de20e841b1b060914782459f8d82167c2fd4f9184260b5c0f680030f0615ec7c8557588d211545fb55738cba1984a0045f386da19cc38c40a3814617caab5c0632ad555c62e985cf0b3555be39b860f0ae2069421f49cb939601ac52c556d94ea01a44f2556b8b9a0f0aab4c06f00da267aab3c679099d5596321828ea75b169c9d6556395be01a452555618c8a190438c555f8c7618e438c555d8206041405f4e5b99c60d2462c4e579cb6395c0de555b83f2208aaacc16d0ede1f0c1bb55578cde19b42cd531f839e0c3499b931e8ed30c5c3b454ad8bfa52b2aaac73506424feaaa9c6712aa30ec48fd81b3087d553e34786950606496437086050bee540a3b4c06901d61da4914536583924d92aa6c7692991552e2e885d5247d55261d8936caa8f008c201554583f20b9aaa1c671099d11ee23d850eaa831ccc278856aaa7f16242c8848300360f0aa54c5c90e3147fe9cc91fea2bb52a48ae553d83ce098aa9dc015003a01f2a9cc46708aa2fa2a9bc4a920d554d61a68353187d54ce0e7837ca3ff) (ReplayFast.packedGroup 6 0x69c1c985570a9e15540118c9d1916254c338860f2a4e1c62011c55308e2000400481350e6647dc0d384e90d72008c22d8a288d73155c2a9845b143d008e2a7860f2ac2008a09ac6b9026a329a35cc45b08b228ea25cc1a5020104d62308a1280470e5c94e839b1d3212946ce40098aa2154c0048ca50aa2154c78040098aa2154c00086b90aae154c2a88cbf0aaa336c30795528003155c2a985550aa2000409a800919b632fc01184b90872183c35cca3908c2339a011c001026a155c2a98551001232fc2aa8cdb00463b7440d4023887210ec38781b309a10026000800900461ae41f18765887210ec38481ad0a1d1ae600480010d7210e40048393026a13a42a8860f0a1211dc36fd4011322118442e45098aaa15442848ce08d730f8c01145098aaa15440cdc4611465008e0048001026a008c0cd860f072613a42a885651cce1d920cdc5550aa210e425c85028047008c0048135000213a42a8819b08de0e3c28491e708ea06b44ca86a70a1d142600484e90977183ca3f419b8aaa15446718c9f0d4e143c0d6845923ce183c6704023826a13cc000819b09d204d4004855108de0e3c011847507d7255c22d885c804704d400480010046066c38486330d6e15320cdc4e9000204d40048551072613cc25c84770872183c73394008047008c0cd84b909e5066e21c843b0e124d3a011c5070a121c249ac4009826a000427485570aaa154465c896312ca19c436f80090a0e14241d581ab0b821342004c47109d215542a88557026a32e435c84bb198a13bc36f8ac1191a0004269846b08ee066c1f580090956008c1e98d348337155c2a892c7189a32344b2896303362ccc96e86af2ae2504a0cdc53703351b7e2ab8551026a155465c86df08ee13fc6778551026a155c2aa8cb909de3234338896512c61ae400084e908e2153ca0985750e62261a0cdc0f3033533be2ab8551026a155465c84ef09d20e6a613c15925e1066e0cb819103361bc41a7949102da33bc93846df8aa204d42ab8555197212ec2778c8d12ca258c00084e90a9a504c31985cf075512ee09a86b9000213a4238945f0d4e12ec28793d502a615442ab8b33158215d40798e8d1b3a103408480451ab912ee2ab8551026a11c427480010d721b7ca2f8b330d4e155465c84bb08ee309c1f48ac10aea03cc7468d9d081a53746ae4c278aae15444b289630a9e32341cd9413072e1cac4c3d2b119f61c6236fc6a70a0e14340d785550aa2155c65c847709761a9c4b289630a9e1a4c36f93970e311f9e2a9855119a11ae609a85530aa2334409a85570aa232c42748001026a1ae42a887e708720e3c4b984748fcf183c2748001026a1ae43f385512a2e325a3f3c5570aa61544658897319a225d41d884750fce1d9623b94008d7304d425ec5550aa2332a09ac0010aaa13b427884bd0d7204d42ed46b98d721554651845b146d04d639984bd252a13b400084d30aae15543b281a1034606942b381d90a1a1424383870909021a5c8f382fd157a2cbc6358c27061a04d23b2c4f109da15543b28ab108b626b23b2c7330ae213b427884bd252a261c3b28697246d261e2aa8b2308b6271a3b2c4e909e20e6c28884ed000211c42aa876506aa318c22d8a068ecb03cc37a819703221bc43b28575130d33be1ec898788163a3225ec4f109da12f235cc72d0d711f6e74684191d911d0620384091d3d1ae629d94a528a119462058ea48aeb106424a841d080e12b46b244758872479c25c83bb035a0eac287446f8fce10e21d5c6ab0d5e166a000c0010832107c21083ab25a639b21d5cd5d1afa0fa4971400189d24f540008e9f0836107477d82451aed0e262308ce081b701a45d040a18d4e1b8a011c4ab093234fc75b400987d648146858dad07a612e46d040018046028400085570aaa15442788cb88003028423884e90ca213f41f793d507c60f241f985570aaa0fe40008e931a5a3ac4018804f07561f743c6841d1ad6340c3fb8dde800311c4050865109fa0f8c9b683f909d20fbc9ea83c90722154c2aa862f071200043ee87db0e9a1f7c3a0846f08ea125424c80050012033c06d8d231b3a38d435c80730ba207ac1f78d230b3615d434b8e09042e392235cc3f3019635747388e6c8aeb082c91e8281278d0e2674386b91a4d00062ab855507120eac2ba8001009e37ac69146b9806216946f546518142008c2a985550aa213c466d43fba47e4a92050c0230aa615542b283fb014115962aa85510a07327c22d8a3287f7140c27e83fb004613a423885570a9e15542b3839b0aca32b4644839719f63a1c74983d30932348c6ce92132509159601183fb09fa13a41cd84710a02159429d853d0ace15541fc86510c1e10d430186b91926116466646b98d72106c2118e931aba12646ce804528dd1ae675284951dc119462a7843f03721a1438c45db9926116c51343fb80460e442ab85550aa2176c27e85010ca2261c65c8c9f08620fec35c845919c11ae62aa855112fe13a42a795570d710fee27484710b824f543cb83fa930f140c27e802309d211c42a7856707361cfc21985c1286a1e5c0de83fb99f60fec0188cee8e7f17041df46518b120fe41df45db804612f62a985550143327404ec45b1461008e27485530a9e154439f8023097a02841fe84030022027427791e519f6194421f85db0ace)))) (q (q (q (ReplayFast.packedGroup 6 0x42d885b50713194476684071d49036e38784c70045002630786130c2e1c3c00a81e7290a1f5c004856b244247dc29d94a1034652bc26784311fe900260f3861b00021544477891911021a3c469830f03f237f2000c47109d2000400480db095e15d48fb81a50a122cb41c491e708760ec425d4b2d8a12036c000857523ee069c0d281a3001212bc274854f165a216642c88570aca2f0c387940108ee13325e1c3ab0e32479c33a83f90b352cb628480db000215d48fb81a5001215ac29d8511244212bc929846108b62cb45e1813519b24d2464d4bc398c24d2463b4b2d96424d2459f4135832e1bc409a450981b6002400085750ad614ec288922124a6155c0cb86f10a1231a465a8b2d026a286a284c0db000215d48fb81a3095e550c5e180db000215d48fb81a7001215ac25784e90a9e19c44bd84ff0f2e189c2844bc381b600042ba91f7034e068c004856b0a7612bc274854f0ce2550c4bd84ff0e3252bc284879787c20e6a284c47109d2000400480db0aea15ac28484fd193e1e5a3b2c46114351946205841b1d19190638086ff2aa115d639980da8acb162c2c783bb147512be06d87330aae15542578a1d08c2116c65d85d7191112be06d8009000215ac29d85112442494c0cb86f10aaa12bc5138b39199e04d463844af81b600048fb81a5001215ac29d84e908e212bc3cb91e70c26183c30185098aea194474644af873632dc1f0843a871332dc3cb40db8012000427484710aaa15442578565071233743cb8765072614241d883b312fe0eac06d91e728020ec42aa85510c1e1c043878797087a2f0c34c8ba12872190480f81f9186a28ce18f826a8c8315542a8860f19c22f0c5d087170a9e06443208c0528c60c8461a8c7d265a07e4aa78e5b1c0519062aa8551052e193c671945f0105036e2aa85510aca12bc28483b112fe0ecc3b2839319ba13a4238854f037210dc06d928d0c8228cc602864f24ba338a519c5650aaa15442578509076225fc3b28393086e153c0dc84e900120ecc1d5848124b20b3206dc4e90002002425785650eca0e4c5198cdd0a120ec423883e70aaa154473d80db15a114262b28471000200241c48cdd0f2e12bc21c843b0e1e183c0d991fb0a111d96238800100120e2466e87970aca1d94238800100120e2466e87970aca12bc27485550aa20e3c1d883b312fe0eac1fd91e70c1e066e0cd8ce099bb159425785550aa233746778565000215542a88ce699df1594004800109d215542a8839319e2159425785550aa233721c4c565095e002400084e90aaa15441c48cef19ba0e342aa855119e3332c23b8973147533be2aa855100021594257838907c2339e0118cca99bb0ec4665438999ba11c427480010012159465b838d095e0f8421c843b0e1e28cc0d991fb0aca183c2aa8551071128ce2aa855110ba28cc1d884771475337623884e90002327e96a8c9e996f1f5c0248de71b7213f464fcc9f094a126476c4c9f9b66122c6d64c8b82a600a24c3c67109911e5e3cb84a1093a122c74f84fd1d251e5e74c8495094e3b6427e8eec8acb15442ab84af1442175c2308cc2895f000427485570aa212bc6468a1f0b8215442ab84af191a155465c80010aca19c4a3545658786003ca12800109d211ac8f289871b060f6474c44af80120004274854f0aa212bc1c9856508ee1e5c4ab94011476130c1dd83ab0b360fe48f381b90e3228543988461195128eea008439087e0fe40d995670b351e5e00084e90f2e287e1cd8a1394263a641e58eb294270f441eb8e868f2f13a41cd8565077612bc2618009072613a450983d7130e12ec2ec8cfb0a9e1e5a509c565077612bc261800907260004274854f19fe3a641ec8d31097617643cbc7310e3254ec1d545038b821e5c4c844af8aaa154425785029323261c74c83d91a61261e1ee83d71a45132e0d581b327fe143a257c0090002008c257870f098f1c24218938d099912be000802307760e3c00484e90aa212bc1d5801512ae22048f2897309ca0e5c74c44af8002008c25784c70776153c0da871909d21cc42ec44af80021ae21fdc1ad0866143a011c4cb099206cc387843e8013002400085530aaa0fec01184af19bd25ee080867128ed008e000802312f613340d1810092fb4bfc1bd497b80021bfc2b5922107f6152a4b0d32506f51fa6aa3859a87f70004011872d23ee068c1fd86b98ce213321fdc00109d2154c2aa897d12f628c422d8461193a337435c83fa8047154c2aa800900461fa466f9263199211fc5a180130042038c5188acf016203cc0548d448fd300040048023095f1ccc0ced2530aaa154c63d922116860d540ce876f0f864b820cec5530aaa2b3c0cb819125863322011c0010012008c92985570aa6065c0c889910762130c6368caf033a330408087332712075c2b58abf06062cc428880f306aa55620cec5530aae008c23884e9000200244c38991076232bc4b0925318da130c23583930a9e065c0c8819d0de2498c396923f166215ac8fb8511143e069c38c8abf0152464c079932b0aea1dc43b9876f0fd21d5c3e184af019a04bc1bf49918202068caa149878b161ae48fb86ff08fa0edc97646b98aae154c2aa81a3034a4a8c65b83b30c2e10fa09ac355015208a2011c00900021ccc91080230a9615aa011c5530002002409a873323ee) (ReplayFast.packedGroup 6 0x155c2a880090aa632fc1f5853f198a32c4288814f098e25944b185551972000432686f50de20eac2cd863d0c66480c91d91ed18522b041dd92770d8e036c626882f0bb61f2c1de81910de20c341a4837a89771544004855707f211bc23a8c8d0aa632fc1f5853f198a144426380010c9a1be437a86f10b22199caaa8c6f0bae330c2fc86c7102a1882257c5570aa200240008553197e0fac29f84c70cce55546378555197219c41fc846f08ea323437c81912a0a4d8432885d7158230a4661830d2a0511d60048991285a284a237c0091bf6155c2a880090aaa0fee2778cb88777108c1dd43f98012155c2a885551972000427484ef098e00242ab85530aa232fc1f587d70086004400087d909d24ebc29f8cc512ca258c2e883ab1582066c2fb87790c6618f472e859b2aaa31bc2f48bb308de31320cdc19b07f2108c683812b1ae10fe6778812b1a710fae1f584c7238a00041f587d903110fae00080090aae154c2a88cbf07f6053c263896512c6155465c83f9097e0fac8ea8dfb09de4a8a237c0010c9a1bd40c886f10692067436443f9800200242ab85530aa232fc1fd814f098e155c2a8800912ca258c2a98cbf000212fc3a083eb0b1248ec3ed43eb875612ec28643bd84d231ba1ddc41b1ab904d69ab86ca81b712bc7788ee10fb212346de40098012000438287010dfa153c8fe40098002002409a84bd077618f431c80db0fce132c34684cc81b704d400485530aa2334400083bb0c7a12f409a80090aa20ef430780db19aa11642778c96877b18e431f854f0aa2557c9118e130fc90eee25e81350012154436f846f07d625cc263940108ea0fe42cd867907760ef21f5c0010b5a12f436f846f026a00242a7855112e60faa237c39307220e3c23743eba802159451d83ab0b360fe48f381b907d61c6236fc13500121f9a25ec135001212f22edc5b10c05142e18f93fa826b04d400485550a1633342308a268a17155400481350bae176a09ac4ed23ee068c0d292b510b2488492986df0a161444004855316423254630853b026a326a42cc45b0dbf002400085530a9e13b48fb81a3034a069c51485ad10b1142e2b584ed0012154c2aa8cc90012142c2aa8a268a1715c40d0935f0012069c0d280010a9e1554230896b199a176c307956f0b5a557c97491e68a0b0c6c39c43fb8c7618f4285419b800236f4211841b1a8a4ebc6ce409d82b21acc19f4009813a1544004855503362b420cec82f0f960df20cdc009013a154c2a8855519b600040ce8b4507f6301407a819b19c6477498e8cf30a09066e2aa809d0aa2002400083fb180a1b7c1a98c7d04d2066a36fc6b70aaa02742a8800900020fec26386670dbe183ca578ce10bf239fa36fc54f19f2557a1fdc5550aa206745a2897f1302193437a81910de21994331865f2aaa338ca008c7d07f61b7c41787cb101a0c5c5d046df8a661b2a1fdc5550aa225fc4c0855319b60fec72d419d8aaa15444bf89810aa6336c32686f5032e0644378819d180a1994331865f19c650042ba834f18b20fee1fd8bb2833b15542a8819d18fa0da4079815d0c9a1bd40cb81910de20a5c041850519c60d5c2ba45058aaa15444bf89810aa6336c2a786a72ae617cc38c8c350d060c246c9419d81e605742aa855112fe26042a98cdb0dea153c0cb81910de20dc42828ce30d4e55cc3318c0501060c4c6798d930d061c6204ec0090002154c0c886f10aaa027427892530ad6488428886df033a2b3c63d8b431462337c3318c03015205ce18981728dbf144400480010c9a1bd40cb86f10aaa14ec36f894114a22a944d6835526a64e424a0c00900021bd40cb81910de2155428289c708c2175c5a346df8aaa28dc23085d719c91416326857506ae0d541a7894117c224fc62086650cbe2ecca0083fb846e555c911409d813a002400084e90d1a4a54000864d0dea065c0c886f10aaa494c2b5853b07f6318c5918ab11946140e1aa857487f7140c509409d8012154c2aa8c9d0aa600242aa809c801300240d281b307f614142a9855114721b7c22d8ca48dbf19c427791fa87f700240d283fb0a0b13b48fb44c3883a35f21fdc6df001219c41dd43eb8e0e130c1fd43bb837206cc2a787190a0a0e3c1dd8433076215441f5847107551416268850508711b7e00481b300021c3c21b8435099e13441c9863d09da183c2a884710dbd14260d18182897f142425f481b93b211845d445758a6e4d4c961450988323aaa25fcdc11d3d0ef630b83bb087d002600480238d1a0002004c0010aa6154400485090e1e183c1de863d004613341d881a323ee12fa1dec70f28d2184c00092ed07620ef421885750b6a479400a95068aeb15d423894008a130024000854f23ce10fc28483b107760ef427485750b5a00041c8854f0b3617bc40d91f7034e47f240dc5530aa2206a2bac553002a254c03d899089d316d41cd44bb872216c46d340098002153c2a8800923ce10fc1c883f907620eec263839b09d212bc284859b097618a47334509aabe18f428444e98012131c20d84e88a1318e40da84cc89d3479c21f83b10736153c67d8e9909d23a4c26185050e3113a62a78cfb090e3a7c28086710e31131e2d68000897715ac27e897a895f3a94778848909363b8427e8efa801300042d6800101b618f438794690c26185c004859a88e3)) (q (ReplayFast.packedGroup 6 0x2446a441fba89a06f20f7c1ef1fa2101c7e941ef883a10348a741ed83d2091a0f2c41b07d5078624484a11ff502ae01a920b0ea202aa0efd15322c2125c81e41658846106c7f441198b2a161c30140d781463fd2045c1e92a79021e90191da801b4d84a1c9442801719cc17e400584fe0be2001ce6506d60dbc0018e231c1e090411f8e8b1d46105c6ad400389760a5c6e9807703c20dac1b68003064e38cc9d982c51d22022c01a838b000a3aa49048e790c7e391c6cd829504260354009801b03da077c3c1878b1a421cec3af805127263a1416e8e96800b000c1938e33058a374c01a836d06d64ecc74884bb052e01dc2d387f70c5e1e2c3c4875f0fbe1ecc3cc8d9b0586391c10980050ca60c62002cdd300060c9c71982c506da0dac9d98e91006a1fdc3c5875f0f32366c25d82970586391c03b82130f121f7c3c187950c5e169c1c5808b03c2194c002857d03fa08aa002c36f06d208945a840038976374c1b5836d000638cc9d982c51d2200d400282c32412035c6cd8ea90f161d7c3cc400586da0dac0018e3327663a441c58dd3058a00d404584bb052e01dc0f08cfb06be391c10981ed0f061e2c3c487950ea61ef4113822d049a092c2ef800503f60b6c16c800d010e033c14a863f1d52002c0b2819f0efe0dd435d835a80170d7405583590d76073c90840059ba601dc723821306d60db45b1400389760a5c6e9807700160014723821305ae07bc2bb8002800b002c25d8dd306de0da4002880f01ae00d46ad808d048a0b24751826b1d52177430f859e81af374c3fb868f1d51001625d82971ba61e9408c85770af6482c002827a801712ec14b8dd300ee1e0c3ca87a503ca391c08c80d70af609ec13b800b03f2089a0f2c2d71f2200140f240d78f06035c08cc7a50f2a12ec14b9279045a023400582c908e209ea06bc3030f061e943ca84bb052e33ec03b836b06be0da42bd85dd04f609dc005811901a6035c113824b16e212f452e81cb0e9d12f61b58ea3048a356c06589cc897712ec6e993bf0976374c03b836d274a391c10982d716a512ee6e9836b06da38cc70c93b3058a4d8c1478e91006a366c3168499057e4eb2257c07706d60db457e447586d60db4161828c88e318c475443eb883a106480143bda95a1b821ddc55d0abe0f8439f437b86f6493c76583bd07763a849a3837a877b102c77e43bb8abe0dec2ad8407248e3b2a1c4c0191d790dee6bc93f7081a3b2a160c2c1206a125481842c1895a125c89a419b8b664c5a0cbc26f265e03dc16087b8832314c40e39238826b144c9a693291049042e28f935081b71bb4375846d096a13dc3f987ec80470c8491b400986de186438c40018046036c76080db071211bc00485570aaa00041bd8b2e8003036c080810b000216d406d83890fae010c00a801109d24ebc28887d908de0fec1c692530012193437a85570a9e065c0c886f10342068c0d38569254604d40cd83ab0ef2143c31e859b0ce2178c38c4135949a26a45508ac506aa02a409a43898002042c2da80090aae154c1de93af0fae1f6402183890dba066c55f438980021bc40c881970aa6155c37a800901b6494c636864d0775042e06d92530012000432686f50aae154c0cb81910de2042c63683bd07120eee66083eb02010e2600480010dba0e2492383ba87d72afc0eb8b310a0632ba1decec101b5042e08580010b621604004847124760eea085c0db08de11d400485570aaa042c08081a3077a2cbc9518b1e877b036c1fd92530012000432686f50aae065c0c886f106f64a8c6438c9118be140c556437b81b60fec92980090002193437a8557032e0644378855507d5042e06d846f07f6494c00480010dea155c0cb81910de21554085837b18d60ef4597446f8a7a4e1a1deccbd195a19341de437b800218f44bd80da8217036c1fd92530012000432686f50aae065c0c886f10202075c0858969113e21dc49c850312bd042e2aa86f10322065c2ab86f50002002406d810b07260fec1d5837b0b350fee396853b0ad50dee2aa86f10322065c2ab86f50002002406d810b0202069c929864d0a9e1ccc2b584fd06f60e242f187190ce20fae6568c6b197a0ef62818abc86f7036c39981d7034e00242ab854f0aaa2cbc4e1867108c21c643058b34821704040eb81a124a61934085897b195a31ac65e8abd0a062cba085c53b0215036e00480010aae15542a88cb9098e036c1de83eb076e0f8c1f08ac10aae15446588b3312ca258c2a98cbf0c9a1bd40cb81910de203cc3478b9306f618f42cd83fb198a198c5fb8083062a364a1bdc5550aa2155c65c920318520dec7248e590912394a1fdc575069e313411b8bb287770eec2618ea482af055c64543f9807e1fc21f5c5510aae002464683eb004611d21f5c4e900010ef626385570aa200241de8c8d0046287a1dec00901b600041de83eb0aa2155c2aa8cb926c230a4560837b1666550c08f8cb101e60fe43478d9287f3012408443eb8aaa15442ab83fa877b154400485570aaa32e427784c70012155c2a98551197e25944b180db0ba20eac1f8855519724d84614800115820dec33885570aa22b0459985551972153c26781a3036606d465880f30d1e47f4a898d9286f70c3c5c940db8aaa15442ab800919720fe42378475191a036c2c583b7095d036e25d846f07f2) (ReplayFast.packedGroup 6 0x214243bc61b071e0e44063844090cf0e3c1c8860f088121668d9919f092a46fa415c38d072646cc8cf849720cd01ee43383c9003e0e3400b883f00f601ac41588591f0a125c79448598926123c790482b871a0e4c7928f9509523e020a7c14f26bd20963078438902b031c8e3480f84fa002a3fbc7290dc51fce15d908a8fe30e4c46588bd119a21a4468940511151fb6322847c8fcf0d540c247e5830a2c449e147db8fb60aec0b447db8fb6406c15290088fb70a8c15e908e8f731b6c36a871882ab0554a4c47b386924e523d2c5150a5e149c59d47998a5a149c5ce477f86260c245b2476b8bc6179438c4753883210847f446bb8b521aea3a8c461088e274a33ec67d29091d068359015055240ca386c2b5055a461a37cd43714aa03dc53f46f588ba11842238a208de752343798b0f06aa3172379c347169d1bc60c093868ddb1bb4857840721691bb620d94f2896f19ac08b9219096d1bae39992208dbf138c670411f823e1ae2364c65d0cc2166a363c50f0902002a35dc03d25f11966605845f13dd194e555834d1525194699f8651208a12848274651894612948bd463986ae311a319c11f09990fde39783f68c3f416c24e90568c33186483484a120dd186625184ad2381182e0f08ff9092a40022f4c4231f8511e6430844912cd0ede1c783b7023e133423c859a8bbf10747d745b7815a1f822cfc38b154515ee2d491ca8aef1b742ed456988a62b0a2b2c22f04c503ee96480fa8aaf19f4a2e43a3809a0e8a043c0872579131e02d84c6895f0e0413543a3842e344a1aec5ef0a02100a13dd5610905090e280952a845b13f424141b985520aec15f902c82d305a415382b9225905a682782a12069051e2c085910ccd00ce73a82430006069c0d781691b62051c0dc803302ce4ebc6b741b9a75e060a019c03303722bb403b836f15d207e456c41b982d236c415c8de2830b4e8c5888b1d1609051e0b48db100660dac1b6836f1dea0af46f180390b4e06e490587830f121e343ef81851dde1b044158bdb12122f3c5da8ed7276e38f40698631064e051a0c2c1691b623bd415e81b906ba06120dcc24300061c3438286e10b66471438687050dc21adc6f181691b623bd415e80330486000c1b581a7035e35bc0c1816715de36dc76b93b71c7a4ec41938e26830b05a46d8803306d6069c0d78369277235ba0b4cde30486000c3ec836b00660db49b18e3d05421c3438281a71dea05a42b78eeb0dc61b0c6008527181905a6121800302d23b5c0718ef50b4e0dac019836d26c638f431882a10e1a1c141b78e29277a3bbc3708d6f0d822f6c01a87f70aca24245e78bb504e21e0c3c68147828e389a0b4cef506d600cc1b693631c7a0a841218003036a1c34382871306de0da423584cd1c523bbc37086c117b62f9c6008c07068e11b40c28afb1812383c31940339cea08b477a81691c7a4edc76b82970486000c0198eef0d8209ec6d88de30c5e12640dc403380660d761219347000500ce1168ef502d238f49db8ed70486000c6b7835d1dde38a46d880330f321d743c487f71bc50d761168ef502d238f49db8ed70486000c2db8db104f74f4c2c192d4845b05a471e824300060dac1b685b50c7e0a5400992bf07463bbc2058ec48373169c01c93ab0cb105a66f18e7504da090c00184af1c4e05a40c28db105a600e49d78d6f011208b42bb815e830b090c0018e291bea091a0b4c1b91dd6069c73a84af1c4e0c9c1b581af06de36c40c2816904f506e612180030fb206e401780ef1dd6069c382856f1cea12bc713832704da1c341b583691dea0b3437186c30606311c62d8a9d0e4e0b620dcceeb034e1c142b78e75095e389c193829700ee06d4386836b037206bc7c88e5705923bd437186310fee169c361878918b61f7c3de86590a560d72257c36f06d6383c76282411dde09b41218003095e249416944af8486000c9d784171add09ee2578aea8487155c6f185691c7a00f42d4841b1dde39d412185df0b3e08b6150920b0f061e943ca8089064e08b40ff92730af63b5c762827b0c7a13f40678482848717a46f185691c7a39d4150841b1dde155c2d8803d0b520e5403b81b50372069c0d78d6f011a090c713832703fe3e4476b8e570c7a0b2433345e99bc615a471e8e750542155c01e85a908363bbc1ca8077036a06e40d381af0d6e1b742ef8d6f011a090c9058e270f120c9c3de81ff1f220d7476b8e5702ba038c16491c28bbf109c77545579dea10742ab459f8482389a2abcde31ade39d420d8eef0486389c2b48e3d0c620aa401e85a90fee0c9c3c1878903fe1e543ef8ed724e63b142f38dc50742155c9e78eea8ad30e5420e82c48acb4f0415087950f0607d22abc495094e3b5c27e8eea8a9f1574989450b8c860a52281c53524cd132e2c18602898f170c261c25b247912fe1b281150ed512f625e8ad5088e2b0225ec4451bd111c60d5833e84531c840a1852504510e2e238838a897713c492943318de60cc2238c4bb08e22b2225dc469135511c64d5846724a613c455743eb8e3a52da1c5c26915950dd62bf858b0ccd0d7e39a93fa86b31cd42854187829e14fc91a8245030d0c6627f847c85bb3e5ca7b42db8b121644149947485b304dc13bc1cb266d0936210841f1fd9092e206841d2151089e7e384951f9507f62f384028123))) (q (q (ReplayFast.packedGroup 6 0x7c2eb8017029e0e3c429401f90c6005e94d80170bae007c00b887b13a613c44a982df029e01ec4c18993110e19ac08d876901d6227c3b188f30f5a551200fc01700fe175c48e4017829e007c03f801700fa009c1b18910804f005c00f807d05be053c03f858d041e01ec1c8895b004e3d1c0fc826711d5009e43d8017003e01f44e9858d041e165c0138691071a227c42888eb064207e414888fb1ea23cbc1548f44871b21ec00b801f00fa01ec013838d0726239c0e78959121221d44a8894f184204e43358f2d0ec604243f58941129a25521c8c14f071f005c00f807d06c721ec4e9807b071a0e3c34b858485bf236442182df118e113c1b1414f829e0b7c2eb888700d2218a16fc5d711b1053e1c888690ffa21d203fc14f002e21ec00f82df00fe1a5c4e943918722214c03488c6872301bc035884285bf175c0a7831f10a20c741c7839305be21ec4438983120e045c514807b10f613c44bb899301ea514c914414f871e0e4c16f807b10f625b43408391110e260c08b84f509e225dc4c987271db64abc28885131162053c4c64391874e12d4920887725360e3c1c982df0bae1fc41c8859300de1ff6036883a8b2701ec1c6838f0b0b3d841e58f6287230e4443a43a7a5360e3c1c982df00f6165c2c285930b1a06cc43385d70fe20e4443e883b10f221d403683a687230e44037806910a50e4603d838d071e0e447b08f631eca0f2ca6547f1a53601ec1c788691086231c509806b1ec50e9e1d38f628d031a0442841358cd6253203dc07b026a1fc44b58879089e20ea3f8c135079213d62c2858d0bb10d8e4b588c8826b01ec43d801f002e04d443a84f100f2274a09ac07b10ea175c03d8883107611a4443407ba53621ec4e984f509e213bc03d830310f60e4c1b187f110a20c5c46188cd1196235460d8135111623440a791dd0a222a8446e47f186e21a0639a889f0d011c7e0d1923686c70c0c38f889f10a20d7c1b1471f861a0c5c45f436380f60d8c27a84f109de21ec51d871f061e243448a884b1226238c44b8555022e01a405a814101e63a7238fca3b06c621ec4618843119a232c46a88b91116155408b80b5028214ac07987430ec61db409980cb02d513d62c2858d09ea214413485d889eb13d4920830306e20c3418b826b1086231c45f84b50366219c227928689eb21dc44f8371062e4a1c421844f118d01ee03d830d062e22fc03d8313062e0c0c27a88bd101e09f40d5882689eb01ec1898317064a25c445e407b8606227c42884f50e3e01ec42180b511711c7e39a8681a46e068c92084b480f713d4181889f10a21a0439a93fb00f61ce445189751226045446a83930722309c46e887b106a234227ac303113e214439a93fb00f648dc0d1830f2482244c25ac67305fd084638f856280f70c0c340885107260e44613887b004e0e3400b810904221ce44c4854709ea01ec079906320ae125434692a880f721ec013801702121a041c98391184e214439c854709ea1cd491b81bf113e22d444788a9115a01ec41f945909de20043fe88a50fde1e6c2368117096a1bdc3358823112e07dc238421186061a0442883930722309c1c7821105be224c18a8027002e0424340885107260e4461387390a8e1fc2449c90b112623fc47e89730e72240a108c59706061a042c28667004e005c084889f003e0e342c683930522084481088f906120b5c44982c101e640ba47cc597004e0c0c34085850cce005c084838d0726248444b88f90c9e0d5c950468190a21cd444f887b0b2e009c35492370342068c1a0833f048228a492086e10d02198c77249899312144c29588a8931322b428f898880f7009c00b810900f525c692088c304fa25c2556c5291db52a8e8028ff7232a105c7f74aa186924a7a52ec1cb29912536236945a91cf214c2298469129a25ac4ad436386c60d9c4734a51a3aa0c0251dc1c1039220fa4b6c87b145125261aa822890f725244b68a3b10ea135c43d4a3b89b2137c4a7496d89a628ea4a4c96d09a625224b6c96d09a6165c2c285930b1a21f42728a3b12a129368c1848922f528ee1c6838f25360fc251cc6730d3105b60e2814302d925e634e87210d951ede3db932e905706c438c44f5871a0e4c27a882b092612a48cb45078c163fa227ac38d07220e4c82a905f20c2419c27a848f0a0d25c6181889d8ce60bea3c7c14d0675141e1c8839312e21e3c9af814f0a0e25e40d086fd0ade2272518c2bb057241aa3f3d16722a51f963f387e4943f3ffc50f8a31231d28de9298546906b1c7c41a4a1f8822287a518c4171fd128a694d89d2943f10a47f84a13919a0e9c46449d3871a0e3c8c589d288e309f417d82f90e0e11c24e9d4c11426274c4634a1387223e341c78f8b298216142c685d912d6532a4e9c85300d221d228bc5171c7d271e38386fd0d31270e39494c29323072c18b94c8930341ac24b91b692ff1c1c370497586ca0d9c4714851913e2144135493b89a65462428c96b10a224ea4b9c531038e1c7c26a92612652158a4b5c38f072220924b3c1b902d12596178820e92c707541c2489f84ca227a4afc3210e711e3e1c883930f1d227644e85370a6225d244ec8a30a5222b203dc8a300f62272428c44910a1254e27789498ce251a244fc267113d250629e814e921319c42769468913f21dc49d894908aa) (ReplayFast.packedGroup 6 0x224416f84f70a9607ac0f381e921be434c83e90eb03fe177404786c102be445c164902482d70d4c04582df03f209140b582df064a16640f5802503ce07a48859079219a43742d185dd0c6e120c883452583d20b6412344f7908a229a16cc5870b2a18a430140b98116041c0f581e9067605341148379031a20ec0fc82df064a079c1aa835701720b64123816b09ee14947d644f786ae07ac0f381e90eee3efc7de8fc509ee1784047879502be1e0c7d183e51c523f0a3bbc3550a4b02a442744f783ce07a47de92731f8912fe314826a85b309140ffc2df064a07ac2c381e703d241fc87090d502d6442c2f0808f24e6057c3ca90270f064b541f2910281730b7c0838355128614941ab818d03d607a419d814d107617dc360824703fe0b6405c41ff85be0c942cc81eb004a079c0f49071218e435c2d193af219600f40ff8483219d02e60f485f7048e0b7c0f380b921024ebc83b816b082241e20b5c0170b32161c2ca858f0fd102e600b85dd03d217dc12380a705be0c942cc81eb0b0e16540f3858f0b4602e487193af21b60f943c1879524e61fa486e40b985be041c4a1855303d607a419d813d067a1a6c192808b0c6e13dc3fc877702d6057c05c84bf10e518de31b93e503fd20ee487835511290de64628355111108a6083808b04520de40fc883a845307ac0f4833b029a0cf434d818d05be243c48b822911290de60f3818d020e20ec1bc8297060e0c8c872483b83d607a419d814d067a1a6c16f88c5119e2224114c1c50a4a08a442f930286f3041c16f81eb03d20cf434d833b029a079c09e85871076226c44888a70e420c2c1bc87c90f861efc4048845074e1b3496b864d08220b4c96a90f0908b1474450483b85be20ec29b852512dd20ee0f390f705be07ac0f4833b029a152a0cbc26f21b106360f581e703d20cf419d870728a9041e428884504d2041c4328469132d041e43387a904d22144422886910c2041c4c582df126607ac4168885120a01a418a834d1eb220ec137891a820f074404580b50aa207ac0f3882d110a24140348315020e3d1c44e81f91235041e482888501160d9c0f58025002a1a3c18f818d123603bc08381150e9e065c0a2893290d3214422e884490cf09a4428884510c7210423488d690bf17dc053824690ab079c0f490c9042a420a428c7390d2e494a422c995108a2144429c82d120121460f581e9069a0d5c498878f1155211642e801d03ce0054422883f109701e47a4483f90ba211400e8015107e01e479b484591a6210e0348880907f234c045801d002a07e41098215123201e441dc31f1ebd20d610b907a905b55540f58321106e0b2a40cc31d03d6079c44e47fd928a21cc26e893e8c4322ac1a3893088f3188440c8da485cb13b42a04169839e5322045c16904ce022c17284788fe31ccc2b847b589e24e1a3d4c01d002a01e23b6c3492a650b96223846110a9022e063861b011505a60b482e503db18a40f642e585ca5282281c5ff0663528412342e582d22114172845f11dd0b960eb845b0f5223a20dcd18921420aa4895419783d607a43c7416984d605a413488f105ca065c39181d911dd05a617c88e10a0606e40b488e503d644b413787f111bd0b96172888d066221ac17c88e1022a065c0ec88ef255e23b20cbc19711ea1a3c1c242e5832e23d4422886b0a0606e400e801512c622dc03c80690d1e3dea0cbc2f911c2140c0dc816911ca16640f585870d6e065c46f826f0cce44b20cbc2e5032e0cc617c88e110d60c3c45b41978eda0cc417c88e10a0606e40b488e5032e23b23b6c86b0a06007400a884500f222dc0348f5e85f30c7c0f581e705f60be437f871e8a0721ac281876d063e23823b6c16911ca1db446f801d002a01e445b884500d2140c0dc81eb04de1a3c7ae476d8642140e0b488e503d6140c46f82cb0eda23d41a782e48edb258c41b450382d223941a5834d111a258c47a41b983d619340dc8fe3059a237a0dcc1b906630c8446f4131839201a409841b983720aec1528845116e07ac00e801510d601e40348f32837306e446f81eb003a079c00a88b706620aa486c821500f23d62198c8b7108a007400a886b00f201a479b41b983720b96aaa888c837323b432687f111be05a4472886b0372070428141b98eda1ed43b887af11be05a4472814102ba009400a886b020e06e4181831f11c20454137833105c91fc60f58321059906e60f581e7113a0b4447088df061209bc078902a82d307ac0f481690676068419e86fd004505a60f581e90f1e22342cc858711be4acc19d88f5034206b40d8835703721fc433381eb02d242923f8c369002a47ba3f5d0fb214a08547bd41b9911a237c1ab81eb004a0054435810701e206e480642df82b20b7a30ac61504c51a0600b952724dd165e30d94888b2706042c6c09925dd16165fe846913d113d65b3882d127626021d3c7211b2e0de21c8d18b07ae0e421c9c0170d5a1ac4ab8439187ba0f447be438f8942122c8cc438d893a126c243919c86c7147c29b852b19d10d0e1a78be685bf07ac0f486b306850b660e281c3109d053e0a7835306a22d020a7cc0106aa2bd2075c461088e26a203fc5ab0c0501ee39282d8804f072caa6887e802f009c22c8016804f21ec514802709e2005c230845d10bd009e00b846110a5007e392931e802f)) (q (ReplayFast.packedGroup 6 0x2e209ec069019902e605c81eb03d201f4959884d08c224ca05cc573105a01f4047857312c602e40af88d7027a0d6448d413d811607ac0f3813c82bf15cc03e808f12c602e404581eb03ce118442082f9109204f613781f920e60aec34790e28173022c42380b5120a01f4047857312c60c0c45d82f9017223da083c08f24c601f2047c08f10a204f205dc72d261102e6919879d0f5e022c45d81f9003a005403c886d01720c9c17140b98116079c0f481f900d23d0a047c1eb03d201f4959808f017602e449881ff115502e622e80bb0172023c0f581e900fa4acc49988af0696077205dc0b90176251c22e8944817707ac0f4807d2566023c31080b901760d1c08340bb83d607a403e92b3011e188405c8228811f07b405d808f08be2122047c0bb03d607a403e92b3011e057c0e3892304d2041a0e3c1eb03d201f4959808b038e07e446041c783d607a403e92b30116213405a827082bf07ac0f4807d2566022c30385031265023e05d81c70aa2057c03e808b06ce07ac0f381e9011e4364196826f044a181c127822324fe1f240cf81150a062212111c0b9044508960f581e7011e4364137815f065e0cb404580bb038e15441b382d904e6094c3d082e1033e089408a826910e50b863d0879f033e0b8437d4273817601f404580b504e607a419842d9811e022c05d81e904e202d4198807d04e717fc22e886084e349fc9218252811f02ec138808f011607e403e82730bfe218a139c72703d2091c05388890a5e51f2138c08b03f209a443141c783a2071c41e42258e4e1c8c111c94703bb20b448240bb83da24640af808b03d607a403e92b31262088c16c83f5044a20e435b801d03ce005412288d303f2436483a90f904e609c4137884b0b46022c0fc81dd005e482c3c187870e7615f440880bb009e182433485fb24661e8c2dd43f58116079c7e081f911a50b66045858703ce005446981f9083a1f5c87841ed85f204f20afc13d04d2057c43188d282bf04f40f581e900fa4acc0af8931115607b40ffc34b10a507b60f381e9107e43220afc13d03d607a403e92b3020e007400a80790116079c0f481ed1e863cc47ab81f904263d5418f882d02bd07b604581eb03ce07a442a882d05f2057c0fc90c704de211c034886c82bf22541a588f6827b04f4045410788ba24ca047c08b03f2231203ec15f011e041c03e81ed118a236c46785251082073c205937483db01f40af808f07e6041c045824904d607b44c7886507ea116c22f816b12d225744ca89350c1e10e439b83e3244107b60458249020e09ac2cc83f3004a161c00a81ed080e0b641a48943109e0fd422d8939126e183c21c87a9076221cc3eb893d090607fc49f42d9880e0fcc2cc80250b0e0054497884d07ea116c49489270c1e10e43d483b110e21f5c241892b125a07fe034846d1f0107b6045824904d605ae205840703da09140b5933922f101f603e810701160924427826b08be2514a0c80b880fb041c045824900fa09aa0b5c4151ef101f603e862910ca07a412394a12832117c4ca407d811e057c0b5810703d21c843148247014e5284a0c818d06920b643e487c30eb2202403e84f708164e5203ec69f06921c84296939500fa1b2a0b5c1e911b6230442087210eda1f0c404816b048e17dc20487b282d72104a50941908be234a0afc08f020e022c124815f02d607fc462889b04d61ea40f682452832005c2cc85870b2a163c3f4863683ff13e400b8107126a022c12485990b0e16542c7826b03da07fc12287a90a4a18de2c381e7002a1f5c31b86cd042a53b47bf46cd8fc6106c8544637a216106c87e45e18c52091a27cc5e109f2230444c8017020e022c12485990b0e16540f3858f04d61ea4a0c87e921e6427410a8f728bc3005c083808b049216642c385950b1e0054459826b0c5250643eb87e90a4345c420d917e89f3041c045824904d602e400b87a90d3e1c842cc85870b2a079c2c794190fd243cc84e8f73042a233c42095330a421f2416fc7bf25d507fea0c87e882d7023c0ff84f902d626541a4893082d713e416f834902d515ce045824904d5149646d8349118114662718eda89f3041c27c41ff820e07fc27cc945020e117c42741ff83fe265416fc45f10c907fe39082d90f921f0c3ac880903fe0b7c29280a70a5a091427bc08b10ba02d40e780cd083e10560f3933286f30c5c185886e85bf14b446942d986fa49fca6741ff8e42023c083808b049207fc36686cb05b209ac42e845b0bae255a16cc1e90bee091c03e94a084531174457407d83d217dc123808b049209ac114807d08be2102114c64d03d60604169845f108e193c42b407d803a079c00a90f7214208547bb85d700f907fe34f818d926205ae22f884c82bf05740458107027b092413580b983d218a4198408f820e022c0f581e905be0cf419d818d0d361bf409e81a1029a023c4a588db123e263c459830b038a07e405c816b02be13e20b5c7f50ff21ebc3e59381245253244c28995132e13b42b940b98116023c46d818d123e07e4083894b061607ac0f4833b029a22cc09e82d9048e029c05c8351081607fa0afc5110a3215c44ca40b9838a079c1bb90f90f921dd420a816e811f07ac0f4833b029a0634083808b04520de441d81f90172226c185852502d609140f581e906760534083889b06a6) (q (ReplayFast.packedGroup 6 0xa846f9868f1b991cee13687b10e7637423d8c5190d1e391228cc7e30fca1a3428c87b08fcb1f8c2d683030e1606dc0d887110ff2064c17e82ff0c7e39e42e19343045114663f18d690a320c0c0db855d0e22157c3f2880f0ffa204415687f91ce60bfc25992bd1cd520463f18d690fca146440787fd056615742af8819257a36bc2598da2901f157c10b82131bc23444259942d1bb11f9628c8311062a0c0c381855d035248dc552423b84760d023f1c29710261f8c070934b0fc91ff66f084b31dbd1f9628c87fd056a08646a045198a321ff428c88108fc71f8c3f28e428a331a34181851901de1fd228cc3030e2206dc40782ff0b86064c2d682fd0c7e08a438581b10a32361c9a18e788a3315742af83030e2206dc40782ff257a0bf431f8297055a166c6b482970aba1fd473b8e6b1ce612cc28c8082901f203c6b4855d0abe1fe440c92bd24ae20ac6da8daf1b463434259812f14c920ae40787f91032495c1818d690aba0acc6f28de11dbe1db42598a649033362c1598dc6901f0c0c40787f49027204c6f982b71b0d204e15982b51b85203e1818711036e07dc17f87f9101e204615a82ad1d05203e3fc87fd9be60ac46e847f98606475c92d8dcb05323742155c2ab221d1fd63fa87f91b2a0ab46cc47f985660ae472247f59b9a361c1578dd08fd315742af83c68fcb0ad46e547e3853e0a6c6f943c78b820f1a3d9c7b3062a0c4454f47b394c20c4c5be47a38f4634cc1e78e9a8f6337941598db48f530f441e98d328e771cec74182a11c851e8e1ea83cd1a491e862e185d88f3f15742af873e81f700ec07d479d9c0a085468f43af89660eba39dc2a9057638c2377c55b0aba1bbc6a1873b1b5d1e5e2ae855f07c61cfa3bbc62f0c621ddc6f047878aba156c71c8d431d851dde6dd8dca8d931b24595476d825604b468d47599dd2398475f47558c5a18bc31892931c751d0e22a8cb08e773ba415f8de08ddf1bbc6e18d8705523642377d3f91c860a9c6f946e98dd2102437746e99a321ba2377c6ef08323a3a377c6ef08424d1c6b346fb8c5e18c474a8dbb1c6d1bbe20f84091d9d1ba62ad855f248e385c3748ea70856357a374c425084e35fa366c4830c7a1a8c37146178e1e1c0430b86130bf61a62364d49316251a865d88a4706922922334c66b28b518de26e84511cdd189e269862708a22b2c26a86b915a5189e2698abb09aa1ae455e462188a6115466a4609807e4cea0a2c7210a7202a40a245fb8cca197c11445e7a8724d822e2cbb3052916ee33886988b3716b4333459580c250422bec5d50ba208a20acc1590d6651c22a9c1590d664e2c240833e8a4b0a4c7f145198a4a4c748ee8b9f0aa62e043318b5d172e144c53283130a31154e2a985248ae7429415590868aa711741348ba28aa303140144525a4c62e82290c0af015a093a28ac63d288a4a2a281d439087a55aa27cc5e70b6617041f091e5001e00441e183c5080610c41fa83ab0c4e1c64394819a89ef099c70744b19f360f648d0447b8d4e1b8223ac5c303ce16b434491fd2abe17c41144163805a058a236c5c52951005e00b86c8882b005ca5643f9802e0fe21dec01707790eae00b83aa87eb005c75c4157802e055a0a5c01702950e3e00b954a86f3005ca934331802e555a197c0172ab90cb600b92f28657005cab94329802e55c218cc01728010be600b939685cb005c9bd42e3802e49ea170c01726810b7e00b92b085b3005c3744273802e204a138c01724b909be00b923e84a7005c8ef424f802e4782014c017005108a600b859a844b191427f84848447009400a810c83ff06bc41541ed893a0e3a0eec3710fc9074618e880e838f191418c40238e6a008a0cbc5af0f2d001608e8004831b13b44bd415382a611ea0b9c0e108e902fe00b8249011602fa0b5c4e50961057e1a79490829307049614145839605ca08dc5352a19041e252950081730d1458e408f8292527a03ec01700fa023c08392630e5602e42cc85870b2a163c0f485ff048e48d43f4811b11a647140b58520823701f4083872b011e17fc91a8269031a02e408d86a10a2a117c427884124fe1f240b582de8237117c42d41078236023c2b9818d0172022c0f581e711ae55544828145020e246a0a2c2f90ae5046e230818d011e15cc05c808b03d6079c420955505f2211c424810783f2065a05cc1dd0172023c03e845f038d02e60ee815f031a01f405c872b011e041c0ff890f0bfe48d44a18553028a046c49f845f05ca251208dc08b03f207b405a808f00fa0d9c08d93810f62067c0e89263128907fe0f581e70aae041c0af893f0aaa07b404581dd016a0634047807d06ce007400a887300f20724034811703fe1d0c3b1813909a615043fe41ff83d607a419583291ea507b6439830303d6079c187889d121d041e0f581e7020e0c0c44e8378820f041c22f81dc820f07740e7808b016a01f405c81e903da07fc0fc85ff048e029c083822310860332111c1cf0eaa1d5c3cd87c710461bbc1bf41ff811e01f4931891883db06341a28107103224020eec01702be063403e80b90e56023c04585990b0e16542c7884f068a211c2ff92350fd221040ee81f9103221220eec1eb03ce077419390e1081643720eec1e703d2433420590d4838f498c469418d811e07ac0f4807d2566498c0c6415f84d2) (ReplayFast.packedGroup 6 0x1564069855d0abe13cc2eb93e681a71c4402783030e061a64374837b0ab2156c07e80d301f21a3474d85451b1e060477984291ae503e671480491c2e37dc9f140d38dd20dec6b186e906f635a4027802d04320ebc2ac81a90362156c1d185a90a86151436e815d0306493c3d1812901a603e21d1c0fd0d1a3a6a07ec4d3009e04bc18186e906f61564388855b0fc6270c2a1402d809e0c0c374837b0e1615640d887110ab6344407e8de5025e00b46c386fb07461f8c6e889c3058e19942a3833f020a0f7c2448dd7077647942eb8dd9096636aa1efc59f159a0d2454b43a381fa01c602783030fc900b6688802d01fa37941ee804f025e0c0c1d7855d00e2378424693930eb61d1c1d187fd158d03f6688804f0dd20dec2af80fd025210bc1ef8e2b1c2e37646a58e1f1bb510be1d78dd70f2e1a346ec8df3079e1ddc32440fd9a220ebc6c386fb0f2e1a349028dd91be6375c3bb8495079e458a027c0fd0d2e013a0f9c1f3249e1ba41bd8e2b1d1e106c1228ece8557102c75341f38816101c374837b1c56091475340fd81fa10bc0f98e9b0dd20dec1558e2b1ae50aae2ad855f084610347798c151d8d07ce0f98d331bca0ebc1ca85a907e20e9470a91bb01960aac6b9442f8ab2157c6fd42ab8ab6157c20393f283e70f243cf87a91d6903f602780fd03e61a3c6a041f39a2207cc68684a500720aac318862f0ccd0aae68883af275907d61e482aa83e734442d3864d075e3634697862f0916195c410878d03ea34940f983d083eb34441d786e906f638ac7148d0903ea34ea1e8cd111a4a00f437742ab8f3e0f4469441f3872a0f3428c40fd809e07cc07e423b84aa091a0f9c3dd075e1c2c0d882ab063a10bc0f985790c5a1ddc318862f0ba21d243ac812b1022121471d8e1103d613eca05857d003608ec14a44858aba156c6dd8485260237e23acc55d0ab648b23a4cd8d058638ea217c2ab07ba1d243f4842f059237cc3ac876c8fd31d2409585d71bb91d26155874905921cec3acce171c524eea3a4c6e906f610bc095848d27e238ac6ba8e170abe1a3c3ac8e1f1da910be3478dc283e715742ad85d703e610bc24584a51c2e1d246d78da908fe102c00992bf1b7d1bee6f08d8d1b0d10be21789251b0e04ac6ee442f875e00bc9d641f38c9a0f741d7873b22c6375c01785a703e50aae1ee83af0d1e175c155802f085e1cec3b685a7101e1bec0f9c65710421e340f982152596382a3b6c3af26463ab239dd3f10e763ab46e184891b1a3ba239dd3f10942122c7408d9e885f0ebc374837b0abe0eec39d8ebf1c2e38ac76a8d85085e032c4f3473b8e761d761d785590aba2ff45fd84dd0fc51cee24584a51c2e1cec3a4cd8d1c524f6239dc5590aba157c6d18da90fc610bc27184d919710aae1ee83af1be61ddc1558d871b1a37842459163124a375a155c3af0ab2157c0958a7714fa114453f40fd87ba03f42ac855d0377535c0dbc4d509c62ac207ec5590aba01d664b8c9309ba2aba027c1bb036e06a40d88d1b009e0f247688e5707aa1e7c726404f835206dc39d81bb0aba06c40278ed11cae1f943b68d69156239543cf8f1c809f06a40db873b1a3637341d781bb0aba06c42ad804f0eda395c1f48e4b0d1a1fa4731404f805e0ebc0dd81b7035206c41558e4b009e1d243ae83e91cae01c472a80d5091a03f2038c7030e2235a434c404f805e01d46ff804f00e216bc06591c51aa90aae1d785a929ea39546b48dbb1cc60aac716473b9b9a346c0dd81b7035206c46ca873b0ff2395a408c02f042a20a23fccd951b1a395401783af0d1a1e5c9028e631c9a392c31783cf29dd1cee6c68e551b9a134c3fc8e4b09121cec407c3af26451fe670b8e291ca2102c72f42ab8b4a0aaa3facd411a5e125469247e98c9218b4317847d1ca91f9638187110d311f8e1d785590aba29e453e87b189aa29ea069c0d301aa1e1c2088ee28f47367c6d484111b7d1e7650089bd14311cee1e4879f0f46146475a46ef875e34949008d408ccf15742ad8d171a8634ba28cc3c90f3e34a41ed8e88875f0ebc3478518875f1cec14b8667075e37cc7218e830572370c07086ef1df24d2c6a0879d0f62249475647b189121aee1ed86ba8f3b0ebc6f98e830572370c39d8e430a320a5c38581b1042a1f8c70e46ef8d2e14621d7c519075e1bbc34b8e768ddf0ebc39d8e311ba20afc6cc80e1052e4d2c333848b075e1ba41bd855d1a3e1bbc73483bb1c5639ac6ac84b30196289a377c3af1ba2347c1ed866709161cec71885190f3a0ba4377479d875e374415f8d991a3e0f6c333848b0e7638c40708519052e0a44191858b04ca082c377c79d0d7501d6017804d042a01d21d7c66705761bbc6eb8495057a361c39d8dcb0a321f943f487cf0e7a0ebc6e38b55001e1ec23f4c5a50e76372c14b86e906f6157ca0a8d11008250b43d38dd903020f346a5803707310ebe15d82bd0fca199c3778d870f62134c00780410fd2376485983ae8fcb146434b8de48fc70ba494093eb26c51ec615d82bd1b0e1cec6e580e123591bbe15d82bd1b0e1cec6e580e1052e4daa333c6671bc23ba415d8e728ccf11ac6b48d8d0ddd146628c86671cc6391415d8dcc8ccf1fd42d685190e7638b431f81eb052e1c2c0db81b10e22475c73c82ff0682199c2e18237002d1cee28c873b054a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x102c7bf48b389fe150a458c6a7036122be0818105005122b64568219042e41d2456cf3704263d22455cf1f203a085480648a98836108c7ee48a780ee347410a8dce914b0f4c85348a3a1ce3d82450c21904263d3244fc1f704160b6603b82d891371cc431286870725179e2f3855691330eac2174897a3223faa144c28505120c8a44ad37f15c1224e0d580a504a52246169888f890213d2446c33701d20a5243ec34102a21dac19e409181220232125c24b10fa3eca445cb87061e307a28bcc7118ea167c63c851718e5222632485fa861b299c5c1830d16d51026210840908323f92443ca6d03f22a32441c883110b14bc2938ae091072e942918ae2910302641ae487d84963ed243dc419083a3f5a43cc36b035121de03e80170dc121d62898b4a90e7037ca3648718942509a437d4eb220521b62f8886b86da08a433b83d128e921a67cd8219217d219e5f7929f17b921962a2847b0a99218e3508a5690c315241e882d290bf191c166485d95722a7c52589491565207e0d991e68127024c40f485ba83e0edc9c248578d621ab42be47d196ee1a7c5d545a58b861c643e845a18b4a16a42d090c490ab19ec83646798e1e1c0434c44b18b82559a0dec36b036206f433c43d789620f741eb8f8690a70f741eb8f6090a314c458b484f880e3fca426c55925111be6a1b86f91595212e01683c490931c6410448478cee06c2422c7290965210e1868b6e90830b64107483f85e206c241ec4a90df520ee37d84ad25511d062f286798d5a08a22a7c54f0cf208a2153c741054e4b3c86040f981f2167c63884dd18e903e607c84e309b231f241cc0e7251120b641684a909564562416d155095a45b2415c4a7207d20a625684ab233d19ee25184a5093e469a33bc67b0cee08a2409c45d102520860048016903317bc0d8481388be28fa408c61923411a2e341868b0361203e1e891d88feb191c35a412f80fa09bc3f2412d825a04bc3fa47fd9ebe0f6489f47f9a3da3fd22e5c5cb12c904b678f812d1ee91fd609490488fd33d7ca62914485eb07dc03b83d105ea192411447e58cc61f8e39486e08fa3083c0a5825303511f3e0bf817903511d363a681628b0b16145ff47b9a2960afc81b428b851608a23d4c33103e91e8e15b90a48f3f0384014405980a601623cbc7970f3e267c07b89988f3f03cc07a89b88f2f26ac4f480f113891e1e712828f0f03047425a4405875610123bbc0a50051112e22589ec8edb0afc8c3476b87a20a423b0c62528fd10162f78404843b08741bf450d8756143219cc33904791d76353815a87270dac1c981b0854f1d0415f82a722711d6e0a880288eb316ac98b4755976603b22b9c9670ae640320b4c06903920c5c97a81688e930b8c39dc0bf04c51c6602f805b03511c460d6924523a2184c21f470b81b2091a381c02102191bee37d870320ca129c8294703891e124482d46fba99a41b2377c6a90dc5064634f834f032107c60e2831303e11ba60ea92c48dbb09cc03f45958b2a1b74097812b20151b7679a812d1e31165690e8f3c805b00b42ca4681805a4cea304c02d0c1111d6016847488db00b423644f9805a13e2333c02d0d01195e01695648c9300b43b5427b805a09ea321c02d0f7107ee01681fa8be700b4998455f805a47d2285c02d0a15002601680088abb00b4a68455b805a502204ac02d0129156601695608a9300b4aaf4519805a3802259c02d0be5125e01691ee890b00b4a0e442f805a49ba1e8c02d0c850eee016937281cf00b407342e1805a0b821d7c02d26790e8e016931a872b00b4988437b805a484a16cc02d25210aae01682d884e300b492c41f5805a09c20f9c02d23f906f6016922481bf00b406f41b1805a1c620d4c02d037903f60e2834712c24ae207ccaa709aa2a9206ad3b501aa2e6426e8b9681ab138ca6c4071807e01e2016c071083a03540388395005a07cc6a38d8d1ada35ec6b9868d1b0900b6038802d0ab215742af942d01f20f241e583d709e63ad207cc1a9101e01c206ac1f500e203e406a84071da903560d880d500e2125c07e803b075e1ba41bd841b080e3b3c2a481a902ba49b49be41b181f201c420d840703ea06c46b48ec281f301c407c840703ea0aac3c340f980e2169407e803b095a03e41cc42ab80e203f41d7942883eb01c420e841b1a32493c6bf41b18ab6157c7838c151da906a603884070836156c2af8ded182a376a07ec55f0aba00b41e48bb900e20f2c2ad841b080e3aec60a8eae81f31f543e887610fbe01c4256803b075e1ba41bd85590ab6481c71094e081a7138c602407180e24ce4016407181a601c4747840d048a357a069c07105563a3a038d24f1abe34642118ea6809f162c2c185d8805b034c01680711a4900b607e804f06061c0c3888699005a00f4069804f0352084c68a80fd1a6603e41d78d691a5e12249be87cf0faa1e043b0939f2726345c68682c70eb906a606980fd1a6603e401683af0dd20dec0d88d0900e234942bd8429035101c6374837b1ac603f403841b181a61ba41bd924f1a5606c47158d248363034c07e8d3301f200b41d786e906f60e542bd841103531cec6c78d3a81fb1a3476880f901a60ebc6a083e91a4a03f46c68dbb1a1a1d5432440fd81a6350407c8d2f0fea18bc1e840f987923b4406981f51a65034e027802d0432) (ReplayFast.packedGroup 6 0x2e40ee8c3e830f146403e8695030e01fc1c786e2830f00d419183e712c209ac1f683ef0d2a146477f883b0baa01f42e8822926da0904339890b0606144403f838f11aa1bd444784f50ca20c0423f81a3030e254a37ac6f50e8520ee03e82e904ba15cc4ac8950849b15cc47841e583ca09323b2c461296500d601a890b071201f41f3831d09de19c44c385d728ae09ac020803f0baa174434a8765048e250416947658a3252022e2d3dd122d093612691a508463faa102d4e529bd04be2238764806b0a5c1c4807d07ce0f2410284f10e661bac2eb826b0b8a4db41f685d50ba20e3c94c891d025e0ef444882450c5a092c01a9323275a3fbc20691948b8b0f9c18e820504d61ccc34385d126da0e242ea87cd09e204040d08ec10dd601f494c854b0756143c9b393b305a508162eb85c504d620ec39482d3255a4a6403e86810dce1b8c1208601040a09ba41dd33907ce0e24135936d123a171447f82d3253220ec204491d8bd6100247fc54d0d020b4a2e2c31d121623fc48e85ff063a23fc394890b25761b8c48e82c3071201f41f3826b048217f4300936d0b8a0cc432182e30c5a091414b83c92a2a092c01a83ef111e4c8c9d686f5234523fe2eb933907ce25b4135936d07120fbc2ea85d10d2a1a1c3e6896f0dea23fa4b7c64900fd25b6135936d063a242c1c486350a861204a0d82950b22191c200850e9283250412c83d0907b20f44b68a4108aa33124b6c45108d22892495c8d112564ea24b5cce309b22b5a4b4c11518591a06020817d02ee1a024b2c11b16791016202827092c313bc9b0495da16e405424c90c08c6f2d1426c8a528c4f1b7c31b862692b713bcaa149598ab215f24abcfa7081a411a4aac355189d254e5ec845d11b9254627a85849227289c51589ab09ba244a495c4511255253e4a782bb054244ba469cbdf17aa30045fe8af503ba1a7c29888d2929f42c415290889297252c858494d89163f9a4a5d0ad091642aa3edc4a1091645ca2b9c7db0ae5251e66b9249199d25168b8840d1fb9250e051843c8a1306ac28449418afa08dc14a493f860612d42dc48e3852651e42ad483d948633b42298cc681cb0394471483b807e05d40bd86808df720ec37d84ab107924f652d830514bd1dfe18a877e8dbf1b7ca27422da8421644116487981d2039443c828e9273206420145ef862a0c441838a848bd717ac2f782708a8f1aa42a34937955e2fac0788b20926b117c66a48b18e5e22c240cc5eb10311f36a4487cc92672ff476d8bde91f323e4230844713cd23e64f7844917f1206e40d845f08ba276a478d43f2aea279c22889ec8f6723c43d988f917b924c65fa8bfd08a22ffa2edc1470bb521164228322908312cc42046618cc207d2069c4d901a524be21d843926da06940d9809a925b0c4418a859e925711a450d492986da19cc32449278afe4f5a37ac4bd0dea28fca59844529f100d601e80349247247c03f484786da211a490c31706162a423e6c7cd0361171620083ff0b221712421c84311150cce19993db05290b9633982e4923f16242c085d88dbf1b7ca858ad48dbf136436f4035806a00e47d443b7829a0eda48ed2bb0fc9246e051809d1c1d123e24791b68b7316e446d8c1d061e167a48cc3551879245e5858b4106922c5248acb3d167213745274743a752244c23487429227281476d8a2a9223069c0c1490f863210fa0afc1c101e614dc0af490da4d20b62265c5910995242e009929691c309f419e43938e620e4a414c4a510511b762f286dc8d5b1ab447046ef8e5e1bba446c6471119054e3558152921313f42c084030042160c241490780fa08a216cc1f705b1241618b95588aeb07042ba45e38396483a28cc5e30a310b960c982e491eb05fc0bc860891af4de446b8b3c90ab0ae415d90428517106c203915e82a30544145467b8936215230fc8f50cf6187a47ad19f234612ac82a48ef91de40e4246915091cb23d44724903846e519a480d01f22092156250885491ff23f42038419235523f68d0841f233d23be24484a3207523b647688ef06a60d5457b48fb85760a9484641b789c206da47cc31714e923de641853318e9213e17e819304a51026204884e907b124c41e919c91eb106420f9156810f018c941808691e7006491e45df8bbe424a478c7b316b123be5f18357163123b65a68c8306a23032475cc7906ae2c52196c1930659237e1ea914c90f721ec46f84211fa123a62ac84cc91cf452420d913e851701f4145834091cb45ac20d915491c703a40d44897862e1a8444b48e1850a0cf22dcc5b914c5236e18b830b1511236646d88d891bf21ec8aa488b91162aaa44bc317112e2a72421c84314d5237646e88df17c60d2c62148dfa8060d445eb48dd9632500c58648dba97a0d541a38b7a91b32b9c56d8adc91af14d429c8cd691ab0a2419e48d3838a1c844be48d199ae314c1a48c74919f3ff420e919e919b1b9c23d85449197294c59384e516790a2e11b828b067d0d0e1a18bd08c7302e431c48c9849e1332463c347189523161bc8f049187230c78884111e29230e21484131f1d0ede04f823c804b00941db483ba55220ec95b86fa918334dca0a8f0281cf039c13d4897868e218a427c8972322213a45fc3d32299153e2a781b0917b0de413848bba88e0a3245cc719247922de31e82d2916b)) (q (ReplayFast.packedGroup 6 0x21b6123886d10bd15c6049868500fa18941c981a70d1a1cdc05380050ae20234217828b11022392002c68511d20b5400283d728d9202e20d904c8ae316dc405808302f615c247ec3bf079f3da41e7915291bf2dac5af830914cd20b6337898c8d8b4a2416e46c38d8a45bc361916a8ffb1ff418b830f18211ff6549830b15051eee4ee89cf06922732144c3350d6906d6398807d0726156a0d3c5d70c5206d446f82690c52069c3bf828927de000a144c269034e1dfc31487bb0e62175c0da86850d1a189403e83930ba6173c0fa865703620eaca918fe305121ff441680ad12720a2a416c82d08ca23b20d3c2690c4a01f431481b50d0a0e4c34685d70ba6173c0d388e911fa000ca918a8710860f6468e8d3d0d8234da47ec6250c5206d403e8685072623a42e785d30d1a069c39881b10756150c0f248e98d1a029c42f82cd058a157a42fc85f08ad237ea2184f2913310a47c248939e4e12b47ce43cf879e456a416d4a7297226fa415c82d207220ac821486991fa106420d91bc884f06cc44943c5878a21a4213842922d521a67ec84251fad218e15282bd2055214e5bf8edb1731207e8738f388f7718a4269809280cb08d419e8283068200a40d581ad00c9199e13394388c674fd48e1450d852a4ecc31943d7815e02b419643c5a2ae45542158fd0834f01f413792a48127175c2e985cf01264794007881f034d06ee44e877e834f024c0da85d70ba6479402481bb0e6e09a48fb81a3096a1dfc27482d48127024c0fb80770376173c2e985d7036a1cdc03e826704d21894a1c928123ee15ac91083910ce651d4259886b037e1444333839304da1abc2f88247014e214c42e831718c22c4c61e8c6701e61eea049c1bb0b9e175c0da873704d218948fb856b2442068c0d281a7096a2a1c1c883d70b7214341e2873f001e006400d91e701260424426835d03e624ea286c73723ee069c2e785d300fa19c444c850c903f099c91e41bb8376175c9e541bb836a1cdc8fb81a7034215ac31282690bae207c0dd9523051608fc04c88e706ba10bc0f98f05068226141f6450d8e6e47dc0d381a5034618942e985d700fa19c40c6850d07ea20648f3953e90a72e2c56f8b7d12922e421fac4b104520fd447448358ab211f240fc8530fcd196e32d82b5053e3cca32dcf5d05363d02270d18722ea12548c04457859a4f4416a43bf92ea237c7b0430d82060aaa0ddc1bb2a4606044724165a6c2196a049c1651a9a024c05841bb85161634a9141b58bae09a413385d30b9e0e6c0da87e703760efc1c89439078a018425a893f072e440422b830c877f175c13382690ba60e6c0da87e70066173c312862b00fa2a1c3d98673096621ac4e183ab1032263c2a1892110d106ee01985d30736173c312807d0ce200340fa842f150e16e41d583970a8623f20dac26704d2175c2e9839b0b9e1894315807d036a50e427081bb06da19cc43583bf05fe206440f44e184ce175c2e9839b036a50e4429883512ad06ee54385b909c2139418694e3154d06d61c880752a8606d42864075837601d2286c5cf0ba61894315807d0a1a218a4c2c67f05a91436aa181b50b22173c315807d0ce2550c9768985103206ac28649858ce2261c97684ff085d1dfe2f7877f16ad2546a97873e9243102c20f91aa90c708a41fa855909910a2e145952122ad1a86350886315560d1c54e488b80362612421c88b1242210a35ac5f10d690efeab583be8e1b1c344a8430596d22dfc1828b5a92c307a44b085fb12e5265e1dc80649097170442549958b820e424c9c43f018a4b924c0c981207212948ac48359e9e106c45145c9890a08a21e0c83521d10efea2183bf0782172417f498b8c36262a4c7c9d108be2e324c6c6710789262e063826293134c2c11449858032056c38c46bd801e1af24c1d4752501260625084a3208525de2be89618bda17c40f9493d92c225da450c1ad04c5196ea1e84ce8cab085487244d789ae2b222bcc65b0af219523bfc77f127917be2f788a114e60c2c53748a1862e0c3c5e34835914220d24becf6f12f743bc84c42dba5ca006c16d4977a3b650f4aa149738d1219fc4b9497587b60f347b1497383ea15242cd4971801a0824a1c820b0246559a4b6c5c10bb1255e5308b8d09c62e2241ac8351e79254e07483408e1b1c3484f82b121811ee63dc909092a342548a282bb22d1250607282929257118422e89ec8dd30da4374818311c606b4388843a923b142c14a8583295d245e59e8c75068e314a43ac3630a5221d247fcbd70692303247ac857067923ae20e91789123053c4758bde8cf7107400140358cf600d2433d3391fe919ee1b780810bae09aa2e2c67b0c3d11ce2e2891708e631e201ac035010120ee2a681e4869b310c1a68c8287db4e648ff8bf285132fcc5f6939910cd061e6308c9b06aa2c8201ac68f0bae09ac01a84f107da1bac1f3936d030e0e24a5a8890806b4ce41f3826b26da0e2448e803507ce044434a85d11dfe09ac9b6818706462584339890b071201f47fa803f00e24d5411f80bf28661854131888f0afa1c241448877016223d441d4891923a3fd241dc92b22f9061e2eb83e7006a0c8c4b0890b071209ac122824126da0fb41f781871dfe1de408081a11d821bac28c807f0a7649f423f84f511f21bd60978bd915962cfc07889568173) (ReplayFast.packedGroup 6 0x2ac1d482f90295040e39487f726321c242ad40a583a6090405281030f1e149c055c0ab069a0d4c1a28c5a8207020c2b989d2814b19cc12287f7029e09cc528407b8112091403d80a50586062408188d682cf24542988946823722545cc41038586062407cc7f70d4e1e944b240a580f6022434b86ef04820c0c16980a511ae040c082878f063a046c0b3894701f21b7c06a85610e422b246658c2f18a629742aa866b0f8a1f043d7879b27364e04913860503ee1cec5df4167848a475404486970dde1ba42b0807d0bee0c0c63a8cd51732234445385ab0a321a541fa860508f105565578b8900d22842052c6ef048209140aa80a4823709143a940a585a601ec04486970dde1ba403e82410d7a0c743fb86a7071e20cc3d288830236232c47690f480f7022434b807b0586187c253849b2a6d01ee16980a5063a02240b38527011201ec3de838c80f703bc04486ef060601ec4d4416784821bbc34b808902ce1e3c12291d503a61ba4aa191db0a4e07f424d849d131a4474897832716ed07f6019892080f723dc299807a82cf074c2938362814b02240b380a483a7074c24d849d22f5074e8c384a722e9059e3778241048a055684287f70e121b740a5c26304d502963fb86a70f4a26e2044c14b0d2e1bbc374824106060224191836d0ce602940dc88e905d60ba4266815502ce074c07c8353128d074e7cc90bd10a608548884167a30a3ddc85090f7042a03520aac2450e521fdc38486a90d4e156c2b88021031207f2052c93317fa29e426e84e712622feca8d8bea8113052c34b86ef0dd209041228303052e21640aa815d0312040c08282c30f1e059c1ef88d10112137405280f9128e0d24628416782aa0904122818905861e3c08191d502ba1ba434b814b052e2164377807d060618042fe816701121ca43fb83310d9a0e3c26685e682cf052c03e8cd50fee0e3c22c8c9682ab1ba434b814b052e21643778241048a0c0c0e982c30096080c2398489067a059c0aa88cf01f1055603e86b9130e19c446481b302aa0e1c2d585c10e810cf663a8b3d06aa335a101c2c300fa0c0c30085fd0406245c0b387f7063a0cc4351838f0a1a179a0b3cffd1db6419c0b38b1484071aa43fb41d383a6090418182d306b603bc23982031766122419e833b0e0e06ac26685171db6233e4a38355122921668c28f77214245dc1ed932286b717f430086b7060609040e982d301de080c14b807d048a23741ad87f7066209bc1c785c10992179e36f845900e9080e63a8cd5167a532439287c901fa1dd46298bb32566334466b835502d9052e2f3815d04821a5c0f6848914261bbc37482450606080c0a588e9037202ac04484e314e22a041a48a72815723fc5f140899f323ff488f919f217a3b6c89b80890b520c9c055938f1525052e12285e70406090434b81ed029609140c487bd89964a320a5c189020a07b407180a5a10a475403e95430b5612c42ec83b90052052c98b80a48d9b408c366435b9ffa447c85e91bf1db644dc77383270f121ef41ad45e784821a5c0f6848914261bbc122885904061a8427188ce84071a5c0f686ef00fa09043008985064623a43fb826f0d4e1fb410185e691bb0b4c07187290fee1a9c366485984821a5c0f6848914261bbc46e949689132ecc07689bc83db21640f691a7091246e2509d185231212848bb48dd8d2e1bbc4c280830fee237432849858482284c169831d1309284e2fe86010d2e01f419887f70d4609bc353838f0b824a74976885900ea07b41cb91a693a7149c29a8af6937b0cf419d86452889237635488dc9373146c29a8b4893532dac5338ba917060454013407b95ae33b4520806900f50d8ea4b8bb306c6263e5a6851d169123b648b8b3d1766046a446cb9908ba2e6a428ce1b11191d261418748829f1aa435387a511b902e605c88ed029e2ecc4288c788ddf0c84377498d893612744c4d0b11f120854882498585861d5437d48e991d203b2377c881063e0e0c1b486e900fa1a5c34385ab12de1b8c377838f0d4609bc353828f0b821fcc1c892ed00e923a65d991d2837323a40dc488d8416212444682d892eb3d041528f3292af27741a789cc927f03b4a0d91d2927711845cd46e9806a1ba4929808109e21ba2495c3210069248628c807e91f727c46078469181923a647d90c3054244ea3f9c8e912420a943f94921a2720a8486048e9a30e44a4154909e8a9f1c1c38787130a9d21e643c829091c34db48ed898a8dd300d418f86e8902b262c8ed88148dd31ba404048b78922465a3aac7552765120e07688b7090507f60fe85450811135623484d509c626b2374c03504ca242c1908eff07060e041b4807d048209141f386870d1e25bc1c787f70dd222962b988808dd31ba4a3d828c910324ac32c486d825e4ea2358c6b111c11d7610582d90d5207dc03b820b0412212416c801900361d72215d26b1f0e10ac787450f8756143a15bc41b081645c214fc86d056e0a7c816486da09e0a748964395872a26222dcc5b9114a3ce22dcc3cb07b23cea2b8c0e10ab5069e31f889c81273f6c20e9158800b18a42b881a70126175c134800506da000c2dc8397150d001639b80050b9e1a3434286251102174c133807d072621b421740058d0a1894440807d07261a3400248818efe0db444e84b5023a06d22b8c5712a45))) (q (q (ReplayFast.packedGroup 6 0x132c18e84028827493495e826288071f5c0098049289109365d9930b0a9606842b640ed83a613c400485b30fae010c0158011001e4b5416981d30e5a17f435b82970482091403e83fb23ee03b420181a1034649f4209826b087a15f45aa862d025e0934193c519064e22ac25287ea864f1d442ae84d914d109364ae84210aa9074e00492e30d2e1884004854f0336090403e85b30606180c26592d50fae004c12681d305260a4498581ad08720d120e9c245031209042fb91e90ae606140e988d2849b00242d987d70026153c30185e525aa132ca5786210336090412285e7064e0a4c8f3824c8c430c7412080090a9e066c044834483a709140c4857303a6188482584a5231118863f981d323091816302828e8c3b17941b591e90c0a21f2193c3270a9918161b682ed0c91153e2a7826a8bcf4dc4a3d45a7a0921db484f454f80fa153c1c787f68a9f00242d985fd00fa0cc41b786430c360d12125c54f049515be27884b923cd14662ae812f09b203ac28c44398872479ca398318887310f4a1c8438889b1134a9c9440889b279c22689ee8ac328b42268a1a8abb157423084491975157651a84471439145ea0785168aab46bc206900084c3419c8df849923650826130820888871164221845b14451546060843e8a9f153c4f784651815153e233846313d915161b5828c8a831f84a4a88c887f303041fc843a8a7f06948fb4531911648f2097c12f145a112465945198a322952296c52319d1149e707892e8a370cbc193451995362aa20e9c9d303a5145e8e6846108ba285223ec47d09e9144e2898c950a462c82289c51b0a6a2c9226ec7db14991316041865081fb1c8407e4031806200ec78c449d82ee1af224dc0ad015e00a2186c1f700ee0c3223ccbd317ba0d1c5794439887610e406294e8868b204c23c4327835a06940c142538212043412980e106010c9617582ed064e07fc0d440b98d9202e448c8325069e1b221a1cc6519560d5459441dd8ca60d141a98a9c830b0d0c0c281dd0c710d0e0ee83430309123e4e88b8f08d22e32244c46508c6276a23cc7651442111c51f40c181821542236d0f1042a3dc20a9c345160d0026347800880f7255c4db40098d2e054c03d800924a611b48e485ab0ec217643ac92de88db0da430086d50ec209c2209c54f0999092e5f889e508d22fba004c00904960c8a0a9c24b0012054c132832282af42dc24a90c082a7092c004869702a6494c19141538d2e092c004807b0dd20fc42d586950d0e17449ef851902a624849ef807d0f521eac257815682a701ec2a6807b0d0e1a5400486e9048a054c041804a870f138c3d841578c9201f412086010daa14fc32183872632541c21b88bb0aba192a0a9c64900fa090412286010c860e1c2a2843708620c641da815302ae1dda1fac5ab12d90f964ca85d88497092c1b6807b0b561d843398643124505de0be817703510e1e36a864308da1872125c36d001201ec28886e900fa09041228303079228cc132869707e216ac28c85c10cee08a434a862d071a49341c3898b04c60f1ca39800f0032006c090810d060223a444783e5244224843bc86f504950f9648986210e86189c65843878b561b741c3438d86da01f4901838d04ba25621c6c55706c723a4901410980221c0a004c3210011038e7ad90db042a4222004c0e300f601f400440e384d60dbc490826b06de042434b80e300f61b542a082710c3621b2084c3c90d2e038c14b807b0dd201f4120824507e2170418e86870d2a476c08484150c5a1ab4135898b049721b429d8c15049609e499193ad128a262449d8a05138a0d1c4fd40e380f601f4071800984d6248c30085fd0daa1ca419880090bb1038e07186870d2a04264b7836f04d5038e18e807b0dd201f412082450d6e18042fe86d506620fd434b84130afa0b0c32580e307e209ac124836f1316042429f838d098a353a084c07d0afa1ab431687e102121de4015836307ca25143a8911487cb1d4420e8407222a3f7a1b1c297049610844c483e50f061e541b182150efa3c5a210c5a71c1a482a1d3c349074d104e169875509e90e360be838c87eb07dc03b864307530974135438d82ee0d6c0d44387a3b60834423436386c612847e5841322190d8e88481e321a10d6e197826a84df01f4300826f0dc50d3684d9127055245ea19bc64726e10c9e0d48337128109ce129830084071a9c3f641fd967e119c4e241ed943211846554167921a48f203dc07b0d2e3b020a7c1a10add046e5ce8ae106ae2d6a081c5350a662b9a07cc14f03d902e64638c66814b1a8446c806f00d21e72044c81504d501ee122807b03fa02240c48173124209140c4817301c209040814089848201ec0fe88e9014a022434b86ef0dd2074c07c80b90406046c19182e92406059c87a42038172046c59e832301062b2417480f1115503e605280f9011107f612081fd0f1e09148ea80a500f6022434b86ef064619cc180820304e60c9c2b087f2867b54d463c834518ad0c9e2968c0084e72ff405584211f99080e13987f683fb029403d808903a6020c2b941d397fa14bc57a414f871a053c25388b6829f0e3424791a2814b1a5c04481d300f61bbc120832306da029447482e909ea020c0708103029e144c29481fd176633ac2348a3c83fb132c73e414f848a4214191807d0482) (ReplayFast.packedGroup 6 0xe3c28b46d782fe01f4931896304d608cc12c87a90ba2145a0d7c1af1221196e394807d0cb51b1e03e838f0fc90a469e5866112c605fc93183e1052209aa2e4c6d90da615242e4466180fa1ca434793cb0cb70e3c01586e08c9302bc3eb417f8bae05fa323c26725c903360e780cc88fb4bb423e417f82fe19062ff807d118905fe9e585ff0d1e05fa29fc23f24f905fe39592350a7e1c5c30886e50c1e18348c98ff502f305fc0bc88b90c12001229fc07d0bae0de42e780810fc6001433f853e8a0f16bc3d041e183c2141a31cd0fb20ea0aa486c4635a51203e2013caaf1932009c6304325864a21e230ec5830afe4c9a275c61d09d514fe0fb807703ce1982073c4ff01cd13ae27583b10c8214fc21f461d87621c0438784eb26b9047e6548edb18c904369ce811f0219185e18f80348c17185c21f45e98bd2440a301c19305f618fc1144601871e1f8a2efc7b725c116fe30085d90b7e1ca40d886d10d3116e61af826a8b6b14f49c1458f8bfe0022076c02b01d911e6178820a83c307842c78fee884318c4210412780c2049a144c3d1051206c216ec91f05ba16ac31189230662190a0abc47902ae252a0efc8ef03bd169e354872d0dc1163e305894c8a8b166c36981f288f3169c4a5415388f2180c1a881528673230c2a242b5a4be0c441838c1c83ff1aa43f1409f813e07fc2f88338853716e42c782b50cb60a6c1ec912e8b1f45742ef82a90796448a2c3c48105a10b762c785870bb1081616e9021042608122d0c5a124a112568a1914b092a44fa1cfc5b5073d181612e883e8c07527458945e792ea0a8415d8f5c8bbf22fc7b040e583520394199434d93b617e44ee41b9837210641a6409da4460bb404e45db833203322d8c8a90b6116ce45a8f868b6323ac7f045459f0e3dfc20b8f0e869b253c1a644458396073c4d543c78a8a1daa1cad40714910e2e32f857c84eb02ac19e426f98b2136454c41d383a61922113c1cf251e03320f7c33b04ea1d6a0bec17d14561124658417d888a117c50d414f822e1da2049c3c707e1010e3508069049900ae015868f0056010c13480090706090403e8321063e024c2e8838f04de38a425d85b30fae179c009828d1149024e021826900560e0c2658241064200242d994af0c0618743028e290ae612ec440404380861a3c0154043805618a4021402b83de01f42e8814f06d21cd40be814f0e6a48dc0d181a10e7207bcaaa826506d217442d58629052e0914120807d05aa0b34a638e2925321af4070802b25ca12d43aa83950d6e1054316881b044e024c21085de844f089c1c5830f186211844fa4227844e108440f8495083a3eda113c989083a089c1098fba872b52bc1ca891c829f174431481ef00fa09ac1b7814f0d1205f633f8888829f18a4135836f0ba216ac0f7807d029e17f43d494d30c3613c41a2414f83de0b5416680e11c5218a4135836f0ba216ac122824100fa132c98b94af0c0617942af814f02fa10220a7c6030e6624a448e8bb3261618e42a5814e887306b49b343a3a92e117c126417d859a0b542a686350bce0d6c0be83a308ad0ece278938883df07bc03e862907660da439a85db0bfa1b442428016876707bc2d8807d087217f436b8331076510e62ed81ee876701f42ed826b0bfa1b4441043638766243a0f7c62903de1ce439a93fb01061bba0f7c07d04d607bc2fe86010e520cc434c83e309e20a469b6834483df09140f7829103120ab4265826b06de0924120807d06c619e44e385d50afa4c5c4408733125221f43bf864686c713c4440429183de09141208e290996249c03e808323aa0a4473e800b0efe21ea148c5ab0c7107be3748759138e132c1358245048207bc1b18291103a1d6412483630efe10e415681850dd622021b1c9c70ce60d8c9c4854d0a8618d428486c683df1ba43ac8679124e09ac12282411c523bfc21e83f108260d8c3bf81ee8dd309ac278854328361ba4377c2ad11011ba62658e7d1fc62202055c0ab09c6077236ecabb159611544d546cd8092531a2e2c2ad1cfa3f8a297c4d30b89146e03e851a83a714bc0e94333813e0cca172c31d05c9031606293348413016c10446c986d222c2356c1eb0f3d16960f385a48cef18fc3c3466b8b06216a329c1c512090bd60f582f4877b01f41de464b8e5221da324cbb710ea263a323c185087118e63a093708c4f0ed42a84621850a1d22087c011021d0a461488953051d17de76d8a7c866f0384a1783370519169e25090ba8abb250c4c5455588be52aa2a7c291051e03a493e40a18e5a14ec05042ab83ee01dc15542ad8a9e0ab42aa87a32019155615882af2035153e3dc885521320af4805452d848a21ea28cd091264644fa156c2b3055a0ad482744c99ede3d8424a8f668873424481b911b22961fec8a0429f853e522a0a8c29102a20a3a1b1c3632419100e2d38a3128ca40521cdc0a914590e363d584c883a714e4296404383a6010c00485b307360c9e27886ea849b1c544fb89ff068e2722021c04301db4b8c004404380120fa402180090b66180c07681d30e6624a41914043801216cc3eb804300264b540e9872d0bfa03b4120807d0afa0e3c46a826b06460fec423861b071a11fc12e812f064e257412685a711f1093651888f881db074c278800901da074c12085b30c06093400485b301da)) (q (ReplayFast.packedGroup 6 0xaa4192904506d616bc96842a985524134205904686d73e9c154842320990da625383c6864b0aa440542d78b5e17041f085d8858b16bc3eb42a9855209147d342a984ee1074822427780564b8a0b8c1711966119c643417188aa05c20c4c60f08a620920b8c44f193104ce0e181710ee21dcc3b387570bb604ca048c1c92a9a4d92046c27710fd000e0018325279501de1fe94b1072900de019826a8007000c03b81f727c200ce17680048007000c0488037011a4e9414b86970d1e24ac0198def1a1e12841ed92010c5e18c46e44091881e0236046807706d60db41b4867b012236046ab82c51aa20aa40c48d53059a0b5c5768bc7178a0d240518bce831319ec04680911b02000c03b81890d2e3414019821509421aea0c4c369006902360538189011915de2e189828aa72cdc1a48b088927045c4b443cb838e13d20eac1d50305041e1e581070956124c8db45418c3e20a429784a9237d13e6ab189c086cf0d9c9e4923285df0bbc42444c3872201d2244c31d096908b648487d70022004c11644798d8215e2199c591091105ce0b9880e845717b4115401d803a11e20e6c529039901ce387807280b7016c26140e981d20cca032c07d00c913462d6897285b70b6c94041eb83d618821fcc8370a81094e01f83f88447088c129448d86e2225a244c5990cd511e60078626889b0f2422644538b822542225c4ef127910b603e88f4882b16b44b0440d88c2112464744058a7a154a108cbef17d2114c4f241cd839a138c10843fd8382070c0e289a487f722b4a8441f183960d44a8881f087db0c8413543eb956a269c2348ab687bb0934a4b846501710f66244848e8797041c13043c787b241bc1e583c687b30f2c82d8245083a3eaa1e5d3cb00560f2a1e9c26900690f2e83784231bea3eaa1e3c41b20b50eb60fb80771a9a016c02f87ce8733112c227846517ed0dbe3988698805302640144189a7c206242eb952c83131c14122818906de00cc38980a70006103c2d08699007a0e643ea878d24160a5c9d2439986d200d420d88c086df01dc0fb8111240a1a5c002418986de0da4347818904d601dc0fb80050bae0e7a0c4d29903120204015824702f605d430483258bae4f820c4c241047e06243ec81e483130624176c5d701010b66361914b228e1afc8a442c18a2225e45d3422b84b254720f1c3d1064906be29983ea833714e41f5418fa172123480b41638a9a1bea065c7070dfe0b6423c40738dfe0bb41e340518e6a0c7c51c404d80561b1a00ac07d0cc62312003c015225e16bc96a8006802b001c20c8407083a44ec89985931f9d001e81a8015000e3d7499c912f0946044489c4007802a40d40039133009a44bc2d793cb0fae0fa400880132272127c246913b045a44d2026d035058212a489d841b083a13f489e8dc51f9d001e0038407225d001e00390e3009a423c10a90352796065c1e483e9226243fc89c874d0fb900560288015226601cc7ae8163225e16bc1f091f9081a3f3a042c3e701010056028800721c6423c72080731eba08540268163225e16bc1f091f923ca3f3c00a80cb09f244f42d1921f07ba02120b1c00721c6423c10a83d90ae615ea039c05126720f9c987912f007e10747e74051800e438c8988051211e40d401c819b035e3d7410a83d303c644bc0c7878b0e9601cc0b180cb22724b4c7e7418fa11e18a489e85a3031d06be0cd8629227a4ce4268419ba26206bc897822b226240d484793391eba066c89282d102520acc52c419b87a6001c8718051206a423c72086972272058c3a287470e7a1e1487f83ad073244cc21685a30bd644f40cd83fd07f64f9a1ccd08f031f063c81a422b800e438c847821526723d720d7c3cb035d078e01c85a907321f543c6818e835f423c2b99322810b4f3489c400787da170c1338441227a001c28384d0800f170c1f68267088244f420a8f5d211e00bc2d180070f2a1e0c90585730836249489740078792170c1f68267088244f420a8f5d08463f3c12a91190bba423c2d1825d0492079c72081e3045644cc0038085035e40d420d93c5225e44942d783e126da10120d7c0450b1a05ec0ba81ae888300aca6d4415882a44f40158080882b4d5420a43ed87da11047e792e500360b4c2abc30d28d90fb6a1c913125ca017c9738f5d0b86082c0f383ec89a3106c89743ed9c82002c34b831f22720f54896826b0c4a22f42eb889b07d91106972805f001e170c1058423227a18a42d5800b0fae002220ac4231f9d0f168e985568523218ca47904282ff19cc1eb91d50969028e051824502fe0a449f085ad00fa498c347865d078a0b8c2dc43c580fa1b640f9414b847e052a182c6ff12fd0a4614882dd80fa1802148c17f24c6145a0d7c25b0b4906269f086808147028c2d585ad245e0a442d580d781ae091a051c189052205fc03e8729014617f42c7833100561764027947f27c212142df86a70bfa01f4931841505f24a742be85c10c8613cc8ea84d08147062412380a312c60994aaa868f02121f8c1fb86a50479028e0bf93e1048e0a4403e826b264208cc12a8259066207d42e080a30cc61a3c33b85c903760f12051c24704ae1ca491a80a3035d0ad615a8304835f528c22087f8831306bc0c4817f0dae17f42bb865b05b91b5e0bf86e5048e06bc36b46e580fa498c34787e30db3) (ReplayFast.packedGroup 6 0x17c089804901a600a453c8bff17d605a40928bfb09be4b941328bdf012227a2014c05f106647c421382cf0b72012408e8427005247c402785070d890b3e0248427005206cc0d18169024a13cc28384d70b061e820b4c05f1065034e213802900be47c416882f310650126213802900be47c42e192e5041e0bdc17983b304ca0b3c2e1805f041e0474092842723e200a417c86050226079c1c3858501a603cc0b4804915e105a624f8b5f181605a44f6449f9db6161424f82f8870f0be453c8a7d070e12ac24fc511093e0fa44154441887e23c2213c02900be47c42e194e7041e00ec17982ca8093126c28440298b86017c10792e504ba036406e91f10366068c0f38267088200a434482390af2109c02491ce8af3126c2bc402980be170c97282670882079c0d181b323e2037410782f30c12249401491ce8c13011424d82cd06f500a606e805f03ce00a449291f100be170c97282670882548a1dfc3c927420efa302c29700be4b9412e803b0b86083c17991f11fc500ee2e181e709a100c601e8030807300ec01c94308c0350dc2fec083055117de93483688be71a4c34283d48bd355a44e54129825204ac8b245e588b6116452141e3852e078c15645278f322eac2998b988a4b0ae415d83c6886b0a5c29240eb81d62b0c22489b287af4db42934233846609aa17cc3d71f4a0be46fa903887af0f5c17c827720710f5e211904085f310747d282450836410217ac64f078d04ee09d82d285cf136409a428983f2208c37b82e6847319fc25382f8841717942f48a4a836b170c2d582f482f31894315807d0606173c2e985f3072605e4133820b0a92189403e83930c5610d43c081b484170c0c134826728ea1dfa0bcc62500fa17cc1c9862b0362174c2e783030416099c0bc886b04724c320bcc5cf0606028c314862b0c4a174c2f9807d03620eac105828904ce199c91e8325001e173c2e982670bae18a412391e502f24c146fd4289913a0a241eb8246841717cc18185d70102174c2e786250c5217dc20a82670416001432482468bef189403e83930c56217c0d845f38bae020431583030e0e19cc33f826904ce1dfc44f80052a5a0b52255c5f714e5127e24f84ab22d117ae2409443031517a607980f714e9179607980f515e5157e23f8d430abe006c08e94e906011776015824680a7014c02a849c89af135c27a45db930e18f497645c9850a0b4a2a4c20b05b621aa1edd015095a43021eac1b1075615221ccd05d07320f6c1ea905080530114014402f805e52fa1e6c0af00950e6679083cd1e4508461cc82108b7f16b41b485d886cf006c1fe42df80fa0b7a171c24901160b8a000c00106cd16f6000874e833f00040cf45bb865612122a0c6ad109d14be229820e81d314bc30f854101d2419a0f1c1e30ae50be62d6838d0451046608c85bd00fa0be208cc119124e16ea2dec6d103e516ee17c85ad045217940f945b989da1ccc2dd42ef85de17a201bd33906060d7c01b44e79e123ce42148f3e89b7139c26d8ac68b53097413845a59eda108c78543b7867a2f7c5ea83491801060e11f83b70305122e50f8aa3082e10a4245918c8b471f2ca9945618ac22eec22d89de8ac3277c23085d717810dbe027866d06dd121e33794da84c32bd41a38bd4831f063c243849f2025041e130810729fe0f1a0b8c3c902e2158200fcbdf13d22ffc53c801f1791166608981a8892327945f4845517e109860838261078e1244830458f81e20aa2177c41d08363f22001c00305dd05e6001817881cf000c073457b800617220f1c00303c515e600188728513000c1444545800615122b8c0030c0914c60018530893b000c24e4177800605da2afc0031069156e00187ce89a3000c2684559800621322a7c0031095105600184148a93000c49c450b800617aa26bc003107112be00188e28953000c3e644a780062062251c0031081125e0018958891f000c430448580061a2a23ac0030f51114e0018718889f000c3044437800611d221ac0030cad09ee001827a8863000c321442f800617ca207c0030abd0ff6001850a87a3000c2ad4095800602521d7c0030ab10e36001854886f7000c24b436980061212175c003085d0b8600183d0854b000c17042a380060eba138c00304e107d600181f483e7000c0f940df8006037a0d8c003036106a600181a883f70974a8741e980ea07a427284df199507a626b8ad0829f284464b8c61155e324c03a814f171100b60018175115e05ec0164173800607a44bb40e989520da2072d289000651e42ac40c5891e0f644ec8467175102762a792b281370a8c15283c680e7000c07082c300e606d434a869703d2103c1bd809d045603142de804907fa026c0d185f28137000c257809b01c9031607082c300e606d434a840f095e03841618073036a02741158695081e0dec34b80c5086210d41f8809b009e476204ec0030d2a0b0c13885710d52027204dc2eb05d2512c04d409d80060b0c070807302e615c404e8288818b000c1618695081e0dec0708073036a1a5c0f485ed045609ac18f818b23b203a402780c507fa0e340fd41b5800618940da440f800608bc12c857086f7000c01a92ad0c2e0e04074837a87fb10dc060804907e10e560058832850f004c143884e86db1bcc230824c86d7128425183c6864b183c9b689928553)))) (q (q (q (ReplayFast.packedGroup 6 0x145c1f3936d25ce016401b814500560bbc40d82131f7100de02c83450a2e0f9c9b692e7267200fc1a2807d12160e2403c8245018252d402a80370ab6239202cc3450a2e0f9c03e803512160e0408682531a9a113c3888058821b00d41c083891216043499c8517005601f47fa81e50a160d749fe868f054a07541e741458056548a03fc91f022201fca6d81190e5219bc34c413793b62e6c53481c908c60d8c5b0813716da04541848e2f175205141a9816a828b118c5348b9b026e2db408a836316c20c247178ba913b607240a2816b970a05ac25d8b8e828b118c5348b9b026e2db408a836316c20c247178ba913b603d41b88721028a178c1918ae509a64e1c28882e6826f276c5cd8a6908c60d8c5b0840d170a051457293770f8a1d9c18981cd01ea0b0426984f10c0a04da160c1cd0e6629a4231836316c210345c293770f8620241ac8b9b0c9e4e1c2da82c0881b073418f873886b3118c1b18b6106ae0d4c5728359170907362318b9b06c62d845348ba9039a201c3e59377170a10341ab835915c91036534846306c62d845cd81cd100e1f2c9bb8b8506b218021b1ca69081a2db408a842b06c62b9423189db03922e6caaa8b85287620343e48803039a2ea4399845709a6488222bc46314d22e6c4ed81c9101a1f2440181cd17521c8497b83270c090b9e2318a691736276c0e4880d0f92200c0e68ba90f8620243e287ef228e14f45d389790c9a16e41738ba2881b2e6c231840d175210ac1b18ae514d255549b78b84815f02bc05682e4881b10ac23189db0a0a2e14390845716f21a7c08184e1060619cc26e864d081913764ed83b309b91386231869f0a0a2e1439089db14d2072440687c310121b2c326831d0ce61ccc1d98699022218147af44578a0a0d8c2708ae488570d8c572846308562e141a48b7908ae13862f8826a88af118c2158b85173650ec22b8ba923622ab222bc36315ca10ac2318b8506922de40a69345285629a45cd807d08ae13942be8b8e88af0d8c572832714d22db42158463170a1c844ed931f171d10ae1b1955515c90d8e231836306aa115c5c2436388c62e6c29b8a6913b610ac1b18ba9039a1ffc3b780a928c110ae5348b9b08c62e142158b790292050c5d384c3a83609aa215c46314d22e6c2158b8488c7130c5c28bad08c62b9453484e116c20d4430044e1975a276c02684dd88b62e3a261cbad08c62b9422bc36308ad118e93184579752117c4ed436382ba257c5b08a6906c62eb41ab860086c7257c0ae8a6916c21ce44ed807d06c618041a58b7908921aa42d385bb172910ae0a08148872b00a41ca40fd97222dcc56f80fd16f90e9e007801904020cb21bad43906490d6e03e868707250cde19b846508ce2b5219bc9b308c626c2164c4dd09c10ade8f5858685633c642568f40825b04b43f442a388ae0a3a14fc2970b89088e2e884d083731a7c1d341698dc20ac4371414f82d20a7a089c2b722fe101c8bc41038206028c08185110a4e044c29989dd0f6a116c5c8412789e215b2089c1030a4e14440eb856d09e22e244ea930508ce2e6a081c11302062b8429c8b9c8227221408985351732044c29a812713aa116c5c441278a2213c46f84113910a1444571954115be116c4db410d870600d2084d2e113fa4b6207cc42b0bc900b61ac8073066d009e3478045004e555434b939d25fa04243788181005a0114162402d81f206e42c240278d2e01f4016822302f605d422781090d2e1bc40c0804501de0c0c086811303660374217831d1bea049c1f88391009e01d431a8026821b1a1c022822302f605d422781090d2e1bc40c081a9029e04340bd8175035201f41ad414f8afe162c2e8928d2a5a0f9407c814e805b148403e817b008a550c04a86b9005a4e72111c17b008a0b2405183750d0610bc086c32300b6088a084c697008a04240868697021201f402286710b6e00b4a2b4109808a4bf403e817b054610bc0848269064619cc13985cf00b50a8e0ba817b05461a5c12286f102ea05ec2ff85d725f6153c26145ff80fa060402285ff0b6e00b22ffc5ff073a21a22ffcdf507e1179678988991f3d168e12386290011103636585a3105d0d8e2ff80ec8247048c4cb40038356000a148c45b0819039e37e80e682d305a414843338afe0d8a04bc675066500f60088096805f00f4017428780420a1a115c6250455007600d801c81570a5c0554275852e09d20f8c31303e1039e38480e68af716b42bd41bb860606ea0f7c07d03dd0d8e2c5836283db17940f6460594d2276c0358b8e8bd317a4ab68b5882934b841aa932502910c36057830d02f610ba2f8c14d04fa209a2f6c2e329d116262c484a70a1d025e01080970e7515e634f85748127480c04944d78bda17c413844cb830a12ae1178246893f260406944279022186482c84a523510f3e370854c877f020c0518146870f1844306860f11e652221c2d367045e22820cec721033a25e2159c2ad05aa092a029c05300f10a76154912105660a7484342f780560e140d282f70c460fd421f42f78e724722167c8ad0caa3d7a105c20b126d0ac601586db0daa0da431494da855f157412a88e082d30ac415783c68233046432e84ca81a705a406987e682d309147ea921501a7486c8e28fd504ee485a048c6af0d5615f2024c3bf079d00a602f86470c0a) (ReplayFast.packedGroup 6 0x18f40698029004a186c2ee811907c231149b482f903be03c208cc68d275e0fc2012c5ad0cfe092404580fd0ba202f4081859b0c7a1a340918025130d040e124808b0cbe0e2c0b98614804b03f41f0868d005609942d6867f0492022c2e880bd0d1e13440a3877f04b200942ee849b030a239a07ec68d010209942d685d90d1216fc3d0876101fa08bc3598263035a06cc41384b123ae350c08193cb0201040e34685ad150e4f2c1f240fd8d1a020413285ad009e03f48eb82952766004c1ce810107ca2a1a080c68f0d1a00a40ef805481fb1a3c346808104ca16b42ec85c1123e1a242df87a10ec20924045867f020200a406980fd014615ec33186a700aa176c2f4808304060a7417c82b9031d03f6346868f01a6020401482650b5a17642e087a10bee03f416582f90bd204ac0ee829c81fb03bc1cf88fd023216d40529509020603f208cd36d239104062d6868f0d1a2a1c0dd82cb073e0f92078c12b0db90336347800504ce15da05ec65d05c607d2058c07d06323bdc8f340398072403a01bd3a7059500a601b8f6d0b4a106c9d78f60802b00540148101017900a62c180cd014600a40588292805303342c185ab29460c1407880a30aee099c12a807f048e0f240148d4d106504062d582550b060334a51830501e2040408c861d0b56091c37394a30b5e028c01186330ae6076c39680bb0ace09ec27a85d517d5046605180b0820347c42d58255048e160c06694a3060a03c42e1805b014602c404a81a92946056c3538844817b16ac0668581017a1b9a078c5c30146099436492e5250214c400d805f07024d6a00ac01505a6028c05885ab0dce03342c080bd04aa51b412340bda5ca00641d693148053160c2c081e705fa00a42be87b2802b0334a1185ab060a160c05180b1052600544e186c7017902c62d580130042006c06c80b1048d03362d585810b861aa432540238792008c28383c901020f2401180cd16ea476ca1c80630a06049448f86e700fe1a5c35c83a10e1503361e480230e52247c2e181e707221a5c34280bd01e2003c00d94a30c9603342a886a9095e15da078d2e5019b0f2401183910d2e01fa05ec69701460b5435e807f25c902de0bc8028816b53b42d940b38a1a0b4a011c0230792174c3b0402380fa0de42e7872b00460ef404ec07d06f207ca011c58b0b22160c23a400180460004515845d011d00060008327011e008c22c8a1080471184047400192be000401184bb1641008e0fe8001811e0dc42cf80010f2e03c425d846717d5000639c808300020dc42cf808f0606008c154811b022a0274517813104ca1d8c2b0879b0c0e556a04ec2a9022a027409887630f361eb414480cc813b27141ab89e880470c7c57f8c3302322f22000c1d906e2167c39a808f24c6008c041873901da0c7c91582650ac21d7405982a9013a000457f80a913e90006076807d022a11844e289e913aa07040b0834b000227ec05e86a907ee16ec50d40b388c21e5a04ec2a908c227144f489d513ea0d2c0fc89fb1f4608fc04e408f81661cd409b80b5011e2ffc05b807d125a0304076810119b211ec05d86a7090a0cac43640b5816e2cfc66981430166023c5ff8137145a070c56586f9125a0304034831f186204541b285bd016a0332080c08f17fe02dc59f83570c022b2a066c2650ac1023e04780cd19a9023e09b8acb011e257c63b40b3816631da05bca2d016e03341938cd4819b117c51640c181061be417c40b3826e2b2c047ca2d126a03040598b3f145a01a418b81cf24c63364390837f0f8a1f243b387bf027211242698cb3011e065405a856124c633640eb846f0ada10f4669851107e64b5a047c317145a02cc59f926319b21c84034808f044d03065168117199a117c66a845b025e13ac64c40b3945a02a4059408f945a0e6c2248cb3062e073c59f926319b21c841bf87c50ece075c053807d100a334c066834906a631545ff92c5029a023c07781050182166409840cd839e108c9ba40b3862e28b40e780b30eae1f1c970837706fe33641a383510e3631545ff86630d5205a2059ca2d016602de22d8c98816728b40e7813d0ac201a406680b719664db40cc81f117fe02cc0fd807d06660ed4aa084f10a2204040d1820f18aa0d1c983932524c9083e0e8820f00b107ee034831719aa07ec3938227033202d405b87690ac232ccaa486de827b02d409e4243862e04da0fdccd508ca32620eaca9f0bbe2a52076c62901d9073617488508393009c041416b8656528a0aac9e1061e267a0a2ca7f061e2f3208cc3570b1d01fe08680a30e52528c3f186e708f61aa40a289c7279a013c132807f26da090c08c8255048e35349fa84350b3a0b541e88395089a1eca08cd36d0886046203fc07f0e7d05162dc886482333fd402793f5007a10d497782d509210436a6d8623123e19bc2e1843105ee09ac120824525c620c4204407f96ea1572035c0830f2e0be202cc22f131501560aa805500de01b44d5405593aa01ac531403f88b602e201bc62902310026004803f01020fbc01b925312160e2403c826b017e02c402a855b270d00261c4808107ce0fbc01b925304d64db402c805703f6002420083ff0d5e1ccc25140098012219a02cc00926723fd404083e707de00dc929826b26da165c8f684b904c500260159339001201fa01bd339068a)) (q (ReplayFast.packedGroup 6 0x33425680d281ab510c240889c8003081406a82d1000217ba06ac2d50bd5034e24f83ef1145033624f897b07de3dba063c8a3095a25f2062c20b055102f634a84d7092d02c665484e3023d0276339800d2711026e0f0848b233501c6a63808280a30ba41b384fa80770dac80784a5216100b607a82f4805309a403887390002003401682b2800301c4016800d0bae0004169814f0051000604d8071001a175c39a835f0e7200b401d802b00a2000443286fa80a34ecc02884ef0901026e038800d0cb617542e88735246e06841af8739005a00ec03e88570682240c2eb8163000101c601d800d005a1a5c18f832100e2175c04d80ed05ba12ec47d8001084e17e432c409b8ae6062c049c4f5000101c6190831f0d2e00b4006803b00e2062c27a82690001022e32882a701360dac00382bd205d01ee017920a80e30c84016800d0ae609a434b9253049501aea7d897a807b009c8e1402d801a00b41909555059a0384a36800d005a0c8413282cd2aaa257c01d803d048201ac3f2883a80d70cd43f0930c807b0c841348735246e06944af82470bba188c1fa843f239100b601e803b01da00b413281c9048e246c7fa403d86be020a016c02d010500ee134803b124a00f43478697063e0c8403585730316041c000406b807a0c8401d8817110100f601d881705ae249439a9237034a003415682d500d600f2025c04b00e20f1c15d8f1880e30ae415e8f4080970aa43f582bf1e6d00ee01d86970d1e03b449287350b5e4714929824709ae09941c0818310c900ee492873904d2003416b803b055a012c035c3e90565012e0068735246e06941348739007b19e4220403b801a249416a40298e722202012c1d51571005e118873a801b00342eb84e90cfe00342eb808100fa16b434486250b9e06f400b868f0d1a09a413382eb0756105404e86290066033433389711a860e441238101014e05e442e80b90259005e1cf8e790199004e2da8082801b1a3c0148739002e00344d8846115a9003600b80250d1200a4347923703421ce41af807d001a1934009803b061e0c5461b8b011796198c1c58c3900024d1438e8c1702820d3c2bc403b8d121a3c91b81a10e720d7c03e864d026e237c571866307162eac00093450e3a2ddc3e88141069e15d2009c017004a1a24014868f246e068c39c8013001a4a0434685ad0bb212c406280810d1e1a341878c23186a137c1e040178d1a004c34780290e721a2491b80170102068c1ec800d2502000401d83c0802f00a40008017007a009434480290d1e48dc0d281a10e720d7c03e800d0cfe1a3432684e300d6012c2be838b0c7618fc041833f08d21e5c154903300f60a640aa404b894e4d1402593e709c60c3c0388469137501c62288c2b0322304a035c64d026e0c3c18a8b03187605140c8838b268a306200bc02b0ba200f401280290d1e1ce41af807d001a19fc34685ad0d8e19740fa8017071e0efc000831902a2138c0358137062a0512035c4690f2e23c41548299206500f6012868900521a3c91b81a50346003434685ad007a0204a92809312b6022c00084d500521a3c2d6868906be48dc0df81a1034a00f404080010d1a003401295250126068c4ad808b00e201aa045c07d13662a3c1838a7f0c1615a201ec013001a4a0401e808b012704dc234899a81171a3c34683c080e314ac2e8807d0cfe1a242d687230ac620043f784691342266c4d683070cd204d44cf846b135e16242fd406b933211a452a403d8d1e00a439c803d0002135436f404b8c26479a01ec68900521a3c91b81a30e7219fc34685ad0962133c2ec83b10979009634480290d1e48dc0d181a10e72004c1af807d001a4a0433f868d0c9a034c0128663000200ec015838b094e4d1401e84cf07c20a2a01ec0d50dbe135431b826f12d6050438e834f0d3e43942ba888680771a342d685d9096200de0db81e8804b1a3c014873906be020c000806b01820be4234948701e603d457b400d802619fc3478193004a1744a3a863f0afa0034135867f0d1e1a2401b871f05fd00de33f86890d1e0b6c91b81a126890036344867f0d1e064c01280130ba251d431f857d094e05cc346800d0b5a198c358827f058e0adc014835f246e257c00081a1034606942ee850f096a074c51b935502ce003c05880371f263ca201bc4bd27ce04a42ca821905f100a6009826a804b1a3c33f80130d1216b43d082ff034648dc13540138cfe1a3c2d68025017a004c04087a1113a0bfc13281b304c6052c118822f065a39e49e5804a802700dc6fa8249011617442d6868f004a02f40f983ab0d1a00a401d80370cfe0e9c038803d0446004c0228483012502f6171825d034d00f601280370d1e1a3433f83a700e216b4124808b0ba200a40f983ab0076088c17280af00421f8401e8483010e0fc201dc0c723cd00de0128037005618fc0b98246806f1a3c015867f05f6097421b824680530924045867f0d121a3c2d68239094e097430140258492022c2d680fd004a215c0f982e304b249d2012c00901fa1a3c344802504ba10dc419838d00360a5401d85dd0aae0b2a012c5ad0cfe092404580fd0ba21a24347868d004a06cc063825704be07cc1c684d1075600a4266850d006d00a62ee841302310096347868d04ca16b433f8249011603f42e880bd020613442cd877f04b2) (ReplayFast.packedGroup 6 0x98c0d291f70129024e00f800d0cc2028c04f401f801a196c00f800d01461ca4088401f801a024c37393cb001a0284049801f01ad01f616f807c823f020c08f40d58a460352096c60f06b504a62eb8188804718a401141238c52249a084c5c30211044601088cc81f712b407d40cd805602de01080b70222048c06684be824709044c540b7816e13b45ba80cd022218a49b6826a823f1e5c154411988c22802088c6290056043622181230059024e3148092819b03b439c40b78042003431480ed0056121c9c4409591c24722049c0ed0219008631480208117022c84d408d8ce2033203ec2e304d501269b693e680730a343bd828e806721bc20d840b21f9008e34b802280632ae45c880691431008e0889205000a1a140118031008a170c0bd8175016e14bc04a84530a8100c635e8646804748147fa86970b9e174ca91803302f20e1c3f08118803f007c347801f24c6362497d93f5238614ec39681ff294609ec1e886970162024c27a80550ae602ec1308bde803f498c6c492fb27ea470c6a6853b0e5a02c401881ff0b7211fc011801f0d32024c27a882d0ce60ad40244023a4c61ce408f401f89a614ec93193f5006216e423f8d8925f6470c05881ff0e5a1ce4a5183d1029e008c2f4889d0376132400f40318d1a1b4c9318d8925f635343968369006200e41e183908073197403e854480631cb4931925323ee02340d0853f02a500be018802f0071048e1488447141d047e0a9808c8237116c22c89ee80fb01f40b540bd80fa02f208cc07d0be5024603e8090822f01f41ea411580fa126a084c07d0a91041e03e88ae820701f4139410180fa125a07ec07d113503de03e885681e301f41c940e980fa15f2073c07d0755039603e833081bf01f419740db80fa0ca2066c07d28ad031e03e824e818b1a3c0004071808a01c200ac7a1001a0052035c00d00d63dbc0668f4080d743bc03540c1801a16e201ec0df007902ee05d8f71018a02ec7b88629018210642038f771ee61d646e2853b0041030605d8f71083a3c3205dc0c11bea02ea062c41b1ef1030613b8f7880070954065826b06360e041c182090b8e000a05dc4231e1902c60068640811b020c062402d956e00b40468bf1016231941af80ba81630304655808f011a2fc43278ab7005a0c4c1a9800d229502360608cab005a473439c8c65156e023c03e8533018e075c046864d0cbe199405881b9189205349a282290662036c6128471050e526c103849b115e4b1206dcab703960304655872106fe1f143f791cd011e1bac26984ed1942101409a8ca6811b2adc01691cd0e7231940608cab0e42023c2dc8ca109b2045c121808d01de0b52060cab7239a00b40479263165203cc0728c650182198c2dc8ca1022e13640508ca70a26050c06d8243011903060728c65239a498c55b802d17e20c4c06040e5956e4734931802d12be2fc405dc0bb018102c655b8029016102ee18a81368163090c632402d81ca32ac0589263165203b405d8ca70286023c28f8ab701e600b44af86630fc6319409b86a90ca60d1c62440b181ca32ac55b802d01da0c0c04783210cc602c2072cab7005a0c0c04780e51952138c2948321023d039601680e512be3192072cab7018e0c0c0e5872106fe1f143d787670dd62adc016831d184a045418184d30d2213b443f8ca101de04ea016c0e516522fc40478ab70d1e00a463280e9195600b401380e681d303b4181808f24c602c637385110161039e0e5808f0c9e0d4c9b78ca9011e20149318ca7195614740ce40e597e203941a88c6506963124076835719560fdc3488bf101ca0d446328137070209945de8a1706ae32ac397808f01ee057407381cd1da62adc04080691e3607e418f8c2481cf2fc4072835118ca0d5c65580ed069631241fb928b0a2a06ac727940d156e023c26c86b9194103960478bf101ee05742fe40d5838a25240848355082e2eba063c1cb0e421adc1b8834306fa1f243ba8b29018e023c069c53728c1031e59480a9142d027e36682d4804b0094525408b811609dc851408b9bea108c7d84075804e1632029c12b055100de0f4803709b601d2020c04100a5021636084208007000c04f81a880af0cdc1f540218056145a00bc0210022005a004ca0113a20c5c4d340018012000481480850b86016c27a80e901161a5406382f126c2015c12e94e70abe006c27e843b01c9031e34a84f5250220cc12e801b00ae19c42ac408b8c5618943438056810b199c34a85cd00b6083403185cb23b6492c06381e709ea03a40d880e729e20e0404580850bd1031e0698f891e4212947c1408589ea03a40e3838f0762215c04281d711e102160c2865080130004088800880af13d407483af036213fc23e400980ae0dac042800921d9015e04289010013002407480570b86172c92b92e702ca0f2c3158570800307dc063821501aa03c400040f585da0022078c69701e20f4c00440f19f0653f44c440d5818e000407680d50836109a06ac0ed042a044406a84ad08363caa06ac41b1f4100060fb800081a70dac44940c7818e1a5c01d40c7a59a0be201dc03b07b642b2000c20501aa000406380f10102034c07a82131e9612b478d40f585623ce2069c0f101a62622078c219042e401a069c2b1019b084c7a840c7840a035400082f90102031a000c00105f2))) (q (q (ReplayFast.packedGroup 6 0x17411b80e880bb17745d980650302151a024c05d00ea01240058061020a037c0bb84f3018e0494118809480c3012400a854c80bb012400a869706be1532024c05d005201d49b6810c8017012402e804907c6002c041804909e613040bb93cd030201842198dfa80c300847fa400b81064f34030802103ca0124022823f02f6009c96091e3085e0374094835f001610cc044406180ba012634b806109e2020c024835f00e90126036801504ca004403f804926da0c44006812f1fc60d4c49f849502f901b61f48061810654b434b800d00c2020403f80b7009e0d7c03a806d0536038473e942f045e05fc155824680db028c05b813505b20d7c3d94061830201fc006804f0d2e00a414f8075019a12aa00ec9f9152a00745b9405d89da13c49d086bd00c201740eb849d0fe1019e036806f0165004609e8010803b01a407c40118022032c2308a088033047409081150a110046008801d003100ce2b28074803b116408c4019802200b422d80fc80030004061401180220c9c00a854b2a81004600e84f109d619c439980670022006401580f10baa174407384a90362021c019898708ee01f2019c0f5032e02d437682150065021e2e885d50896021c23b85ec80f3175407482e30be9019e00e82c509e2006403c81030ce20fe4060806701e200acaa0818d09fa023405a80691409023618180c480cf04240584019803a13c400780190772023200ec103002a03c400e80fd0162036c04f80a100d202a429c808f01e613640998005021d007600a801d08c2283200ec1090e6613c401580f10bf201d42308a070226019c2238a030c3615ac00e856f0a02128c50284d92225044e08481030bf21c742788113088e280a089c9bf00ea1ccc03b80f10c364db42b5801d0ade0e942808a05094612cc26c815f070a27cc3fe84b682131184059410383ae14f409340f1939e03ae230813681af08ec03a40d5859a3f8c03f40d385a601fa061c2ad05aa01fa059c0d30052030c4d780b3133203544d240c38166266400a89b5018601fc1ab81090e3a26ac01489a525c217e43e188090d9d030e0148015136a02cc4cc80c3134a4b843e0879b01d6268c5d981590442035a075c015136a02cc4cc89a525c21f0c40483550336042206bc9a102122674303899b03f20942061c0d30212030c22c89a68187030c4d880b31332042407585f90a72186c00e8265134a01dc1aa93030e661a6c34f84a300b2268a069c015136902ce059810908b20c9c4d340c388ba042202fc1d7029a209c9b385f1045e0a0c38480c30776098c02f943d022a048c12340c38186045428d40b3821211744d8407f816600a403f40b38226035c08d80f1002a02cc081835502761f243ba80a901a6023a09dc0150166046c08183550e4254cc07840d78226035a08dc13b064e044c08d802c81e3044c0784161801a271a089c46113d2044c00a89f082270584015813b09e20c9c4cf87970106044c2fc84eb20d213644f54161823627920adca2f011e115465a4005800a130a08dc0050235055600283a8809300140244095800a0252001c005000500b6002802c80af001402b408f800a023a09bc005026d054e00286dc82a30014119414f800a05c2075c00501d5052e002836c821b00140864147800a0fb20a2c0050295050e002834c827b00142aa413b800a220209cc0050f4104d600281ec81130014044412f800a20f2027c005009d04b6002888c825300141a24113800a23e2088c0051035043e00286f2821300144d94103800a2be207ec005141503c600289ee81b7001458d40d7800a29fa065c005190102e60028a8e8167001460740b1800a2aa2050c00518fd027e0028c8480eb0014135403985d200e201ec1db06f5001e150800680470064100823c800b175c00280230c524f2c7fa40058bae020403a80050cce0c9401e4075807a008c3148247025a13da002d3cb000900f601191ed0bc100de2f380ba80470bb42eb80230d2e00dc01e826728724bec1c8403d84ce09a401b83751bf600dc01180cb05d608fc31585c32872059494082e925ca006c007868f016255e48fb9221073a08940d0833b017100de134802301fa008c34385cf0ba61cc404f80b10c4a0bac03a8323007a142c0508037008a007e01387a7003d02861e29202806f008c3479531042200dc201403d81ce1a3c3fa867d060206ac0d181b30a9e00f421f81e3042101d60118687013e0bac31287310d1e02c46fa807501b61914247802707ba028203ac0230d1e37d418e809f0c4a1a1c39885910a1637ec03a8129004e02ca05cc0b90141027e011873725f64884058862501fa027c18e807580461a3c0588629007e4fd41fe82d300ea044a04fc0fd0d1e061405d84c500a9008e04f868d00461a1431280d705aa03c42e9873104ce042204fc09f01af00142eb92fa813f1cc413392810ce6003434c409381ea011e0498f6104ee3db420f840b0b4a3dac7b293af045a011c2c98f6f1ece057417c80bb0d8236dc79a409388363db405b841b00563db201fc03f04990006181800080ff01fc5f2846113c501fe4f185d708b62f7200fc10f02050056006801f002a1904026802900fe09aa00ac01f009a024c076801f001a1f8c35186a50d2e036c1f694a3002a1ca418e847b013e08fc15787f881430b2402a80ba813f) (ReplayFast.packedGroup 6 0x135c02640398baa1744024802b048e02340568153095204ac01c402f8d1e0124000801106c2001403a83cd0056168405183030792034c2ea808f088a53243e287c90f2201ac02d81f700ca00bc1ef8069002f28bc1a489fa800b1a3c32d8697000a0124000808f002e118404a4005802201dc34780490d2e000403a8015005616841b083030792023ca6487c50f921e4402d806b03ee00bc02180f7000a026402c8271046a505c03c402f804600bc21287750552001c3f5802300de02cc07d813f01a205bc064819e80df0aa49538022807301bc01c8411010500f614b803c80cb0194044807e80f301e40324019803201fa04ac297023d004e14b801280bf017c03f401f852e007a01dc09500c90006000803a80b30164032409f852e072204ec065052e132a04dc00109cd02662e4807e812300040ab408d93160192045d41b00c9021e12c8064810b0b0c03f40838002403a03ec31d00fd01ee118806480e7041403f406f80024062036c001212101ae000821e80c7000479c405d8002425a02dc0010435014e0008f4080a3000479f4047845e019201cc001202100de00090868067000485240318002427a017c0012145008e000808a803b00441888074803700047dc4017852e2242005c0010116428c2148fb0800f0004005909e80070f7c4c8808e80030334001800100d9000e34b800700fe0004001868f05a6009c03f80010b3a0b4a001c049000e01fc03a80f5048e09e40018321028e0054118822f04b2008c34782710b42482c3c587d3003600bc00e801701f20d7419c401d84e21a54347807f0642004407a93230062013c01681350d6a0d242fc85b5003a22cc8da40318d2a1a1c34785d50ba202f408b809a805f000407a80e3010e02144c4402381ea09e434785a12416052c3c587d3003703d405d807d21ea50543f5400f849a1154031400780ea000407a829700360724123868f09ae001c01b82150c72095406c85c323e2035c02d9281001e008c1c083bb06f5006e000868f12cd005e0338074800f000415d800680030124000400b80a602ea000c0750002019400b800b00ca0004066823b04b6003406180e1061a470a00bc001019a01fc0068017003601cc96d8246803703d429282a9057e1faa00bc0f5059e0aec035400b8c3a00e42d480f70271000607a800d001603b42d08297058601ec3c487df00ea005c00080650d2a006c1e485d1264600bc12e827101ee0142017c0f500fa262423c8086803701d4005832100220034161801700020c0c00d81f7011e111402a87250439006e00a800d00160b0c03a8017000203b414b80f500364c8c09a807d13121b04043401b80ea013c00583210d0e005401880f5001a03b42d08297058601ec3c5875f002e0004017806500ce02ec00d8059029d006e14a850d019e006c23993a102ba03fc1cc4031863a002a00bc6970017018400b80650016099400682d506de19e40b082a3297600cc012c6bd1065005e030827d00ea019407a800b04ca004400682d5052e09b400a86790ce602741d38021002e023410c8067008600c4012807126de146200bc26501c201bc00b8488801701740418075001a0b540058029002a011c54381350a5a0b62023c01101ea019c0238317061602cc23380b88107017413e8075001a0b54005829700ca03d40148011002a020c046821900ce029401884f90a3214dc8a3408d8176123402340838ce60e9c349800d05aa002c057817f0106091c12e81b4811308bc0f5408781ea3e1c10a910280fb03d42364075805201d202fc05f00c901d6075801513ba01f400881cb026e275403a808725561f0c4048089035e2732044c9dd2836050c9ba89d6810f00540088111010e01d44ee835301121eea043c07500fa004400a89dd136e072c4ea814900820504043408980be01fa043c9d72836273200cc27d03a206ac19d401780320bcc00b81068107095416a800b02fd01f607580b280e3020455a8a15171a01a418b804680cb00a403a406181ea0124030805d07e1018e4aa8552806701d421c803280bb018c02e800d00560124005807103c9018e030802900ea4db4193812880c3003406a8063064e00a403a83e302c252ec07a800d002a0174015804901c201bc032807f23a61c3403083b707f604b2032c029001a0f8c33c8063064e01d402e80df028a0192037c2ab0475018e1f18161005201d402e800d0baa00ac024806d010601bc031823b23b6011414086ad013201e2037c0e10cf2058403a838500de011405f814480df0054015824702a203941d983a30b6101b600680d480cb00341f1802900ba012403a8161297619e400a802b0476005c032810700fe1c3413a85b080cb0ed4094406181560b2202ec00d018501262d792d5001a030c01493cb00ea24946fa868f0056012403f8695048e15cc26b8259009b0b840744049a79624946fa802b0b5e1a542e88049120e135c123404980ea00ac1238259091d010697087c90f7e1dd41aa85370d3a06740b684990215005e00b807480171a5c014804909e20104005807504ba013420780910a85010600680d501c2012402093ed0bb90106020800d01aa01241f183d7045600a434985d10baa0544170890680830034024802b001601040228105048e08bc03a83f70a990106005800d01aa0a1402483e30082)) (q (ReplayFast.packedGroup 4 0x3434b8049000215cc1748055009500160768049000a002c013801a8017000c03e804f000a476400a8029006a003434b8049001e08fc02286bd001652540f7809108e5003e0768003002a00a401a800d0d2e091c023803f001702ec01980230062128402a4005800601f40028007047e00ea003c0ed0092006a002c6970dd603b400680d30092000c34b8001002a00a401a800b001e01640a9815b00aa0014003400f80aa11cc05d400b81da012434b800d000201d401480350d2a1a1c008830303ee035c09c81552496016c053942324460e443c9885d030e28443e39264800701840148002800b01443608052800700d4024802b0d1e0014008800f0146009c03a85a3010e011c26b807b0d2e1a5407481010122000c19e800a800718b40778303079201cc03e802f012e0f7c00184930f8a1d9c0988016801f0014343800f004a00dc022801f1c0d00de007868f0cb600ac04e800a804b003c002802b013e035a007c68f0cb61a5c0088005079202140128039047e0234216800f017600cc011803710e200c2007c00f021d00e603a868f0cb61a5c024802b0792091c043804709ae02f407480910c5a00bc021809a805f02ec01991630045009603e8024800b1a5c002807500921a3c000802f0ae6381c201867305d21a540258039010e) (q (ReplayFast.packedGroup 3 0x4d2002c029002a01d400080030022001c09a80050012024c036834906aa13e402f8a9500d227e2004c00700060024230802c800b000c00a8007026a00b40088001004201c400285f900b900160018004800f001c03a80110002019c04983170006020405d80150016017c1ef93cb072e018a005c01106e601d418b830b002a1a84023808b00322a2c4218a450082236a003c075002200040338093062e000c02b4005805a11a400440018d0e00a40028e070002002c0038027008a007c263803c80170004002809f000203b40018015000a1a540278697048e021c023827100261ad2000c003005200147038075006a) (ReplayFast.packedGroup 0 0x52001400080030022007400a806d06a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29945 : (runProg 6 (evenMask 217) (s29945,get4 s29945 0) p29945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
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
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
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
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6247 := (m.poolC false [18, 27] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h72 h76 h82 h84 h86 h88 h94 h104 h106 h116 h124
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29945 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3760,Z7030,(R u1 Z3 1)⟩,⟨Z960,(R Z4849 u72 72),Z960,Z960⟩,⟨(R Z1920 u102 102),(R Z5571 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u86 Z2797 86),(R Z6250 u94 94),(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R Z4106 u76 76),(R Z7187 u82 82),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1265,(R Z4978 u76 76),Z1265,Z1265⟩,⟨(R Z2133 u106 106),Z5747,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3100 124),(R Z6530 u94 94),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z485,Z4406,Z7357,Z485⟩,⟨Z1393,Z5123,Z1393,Z1393⟩,⟨Z2329,Z5947,Z2329,Z2329⟩,⟨(R u127 Z3250 127),Z6699,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z715,Z4680,(R Z7718 u94 94),Z715⟩,⟨(R u88 Z1649 88),(R Z5262 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2526 113),Z6098,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3467,Z6842,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3849,Z7062,(R u65 Z28 65)⟩,⟨Z1023,(R Z4879 u72 72),Z1023,Z1023⟩,⟨(R u40 (R u38 Z1939 38) 40),Z5611,(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6306 u94 94),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4162 u106 106),(R (R Z7244 u82 82) u94 94),(R u65 Z238 65)⟩,⟨Z1293,(R Z5004 u76 76),Z1293,Z1293⟩,⟨Z2150,Z5776,Z2150,Z2150⟩,⟨(R u63 Z3140 63),Z6556,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4468,(R Z7567 u94 94),(R u79 Z555 79)⟩,⟨(R u124 Z1433 124),(R Z5150 u106 106),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u38 Z2356 38),Z5990,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3268 63),Z6738,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4738 u72 72) u76 76),Z7761,(R u79 Z742 79)⟩,⟨(R Z1762 u106 106),(R Z5299 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2547 49),Z6135,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3542,Z6883,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3982 u72 72) u84 84),Z7116,(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4900 u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2029,Z5657,Z2029,Z2029⟩,⟨(R u113 Z2952 113),Z6446,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4206 u84 84),(R Z7286 u82 82),(R u79 Z341 79)⟩,⟨Z1311,(R Z5032 u76 76),Z1311,Z1311⟩,⟨Z2224,Z5831,Z2224,Z2224⟩,⟨Z3195,Z6607,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z621 15),Z4532,(R Z7635 u94 94),(R u15 Z621 15)⟩,⟨(R Z1497 u94 94),(R Z5177 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2390,Z6028,Z2390,Z2390⟩,⟨Z3324,(R Z6763 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z759 15),(R Z4758 u72 72),Z7848,(R u15 Z759 15)⟩,⟨Z1813,(R Z5491 u106 106),Z1813,Z1813⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6167,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3614,(R Z6921 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4038 u72 72),Z7158,(R u65 Z129 65)⟩,⟨Z1167,(R (R Z4927 u76 76) u84 84),Z1167,Z1167⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z5710 u106 106),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u124 Z3002 124),Z6490,(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4318,Z7330,(R u65 Z440 65)⟩,⟨Z1357,(R (R Z5066 u84 84) u106 106),Z1357,Z1357⟩,⟨Z2253,Z5857,Z2253,Z2253⟩,⟨(R Z3225 u94 94),Z6667,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z679,Z4630,Z7673,Z679⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5232 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u40 Z2465 40),Z6067,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3420,Z6819,Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4813 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u116 Z1847 116),Z5536,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u49 Z2719 49),(R Z6212 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3699,(R Z6990 u94 94),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R Z7040 u82 82),(R u1 Z9 1)⟩,⟨(R Z964 u84 84),(R Z4855 u72 72),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 (R u38 Z1926 38) 40),Z5580,(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u63 Z2824 63),Z6255,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4122 u84 84),(R Z7217 u82 82),(R u1 Z200 1)⟩,⟨Z1274,(R (R Z4984 u76 76) u106 106),Z1274,Z1274⟩,⟨Z2138,Z5762,Z2138,Z2138⟩,⟨(R u124 (R u116 Z3108 116) 124),Z6536,(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4419,Z7372,(R (R Z507 u76 76) u106 106)⟩,⟨Z1397,Z5130,Z1397,Z1397⟩,⟨Z2343,Z5956,Z2343,Z2343⟩,⟨(R u127 Z3254 127),(R Z6714 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4696,(R Z7729 u94 94),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5270 u84 84) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2530 113),Z6106,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3493,Z6847,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,Z7067,(R u65 Z34 65)⟩,⟨(R Z1045 u22 22),(R (R Z4884 u72 72) u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u38 Z1943 38),Z5628,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6334,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u38 Z262 38),Z4172,(R Z7249 u82 82),(R u38 Z262 38)⟩,⟨Z1297,(R Z5009 u76 76),Z1297,Z1297⟩,⟨Z2154,Z5783,Z2154,Z2154⟩,⟨(R u127 Z3154 127),Z6566,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z579,Z4482,(R Z7583 u94 94),Z579⟩,⟨Z1453,Z5154,Z1453,Z1453⟩,⟨Z2360,Z5996,Z2360,Z2360⟩,⟨(R u127 (R u124 Z3291 124) 127),Z6744,(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4743 u72 72) u76 76),Z7768,(R u79 Z746 79)⟩,⟨Z1786,(R Z5307 u84 84),Z1786,Z1786⟩,⟨(R u49 Z2551 49),Z6140,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3559,Z6891,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3998 u72 72),(R Z7123 u94 94),(R u65 Z70 65)⟩,⟨Z1129,(R Z4910 u76 76),Z1129,Z1129⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5669,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u113 Z2958 113),Z6455,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z354,(R Z4224 u84 84),(R Z7296 u94 94),Z354⟩,⟨Z1330,(R (R Z5038 u76 76) u106 106),Z1330,Z1330⟩,⟨Z2236,(R Z5838 u106 106),Z2236,Z2236⟩,⟨Z3199,Z6615,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z645 79),Z4544,(R Z7641 u94 94),(R u79 Z645 79)⟩,⟨Z1504,Z5183,Z1504,Z1504⟩,⟨(R Z2398 u102 102),(R Z6034 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3355,(R Z6768 u94 94),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z763 15),(R Z4767 u72 72),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1818,(R Z5514 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2634 113),(R Z6182 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3618,Z6930,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4056 u76 76) u84 84),Z7165,Z158⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z4934 u76 76) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R u40 Z2050 40),(R Z5725 u106 106),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u63 Z3036 63),(R Z6496 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4330,Z7338,(R u65 Z449 65)⟩,⟨Z1369,Z5088,Z1369,Z1369⟩,⟨Z2264,Z5865,Z2264,Z2264⟩,⟨(R Z3229 u94 94),Z6672,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z690,Z4646,Z7681,Z690⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5240 u84 84) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2496,Z6078,Z2496,Z2496⟩,⟨Z3437,Z6824,Z3437,Z3437⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4819 u72 72) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u116 Z1858 116),Z5543,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u113 Z2733 113),(R Z6226 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3710,Z6996,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R Z7045 u82 82),(R u65 Z20 65)⟩,⟨Z969,(R (R Z4861 u72 72) u106 106),Z969,Z969⟩,⟨(R u38 Z1930 38),Z5587,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2841 127),Z6272,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z218,Z4134,(R (R Z7227 u82 82) u94 94),Z218⟩,⟨Z1285,(R Z4990 u76 76),Z1285,Z1285⟩,⟨Z2142,Z5767,Z2142,Z2142⟩,⟨(R u124 Z3113 124),Z6546,(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4432,Z7388,(R (R Z511 u76 76) u106 106)⟩,⟨Z1405,Z5137,Z1405,Z1405⟩,⟨Z2348,(R Z5964 u82 82),Z2348,Z2348⟩,⟨(R u127 Z3258 127),Z6723,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4710,Z7744,(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5276 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2534 113),Z6120,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3510,Z6862,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,Z7101,(R u1 Z39 1)⟩,⟨(R u86 Z1052 86),(R Z4889 u72 72),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2015,(R Z5635 u106 106),Z2015,Z2015⟩,⟨(R u49 Z2921 49),(R Z6408 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4180,(R Z7256 u82 82),(R (R Z295 u72 72) u102 102)⟩,⟨Z1301,(R Z5015 u76 76),Z1301,Z1301⟩,⟨Z2162,(R Z5819 u106 106),Z2162,Z2162⟩,⟨(R u127 Z3165 127),Z6579,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z586,Z4498,Z7604,Z586⟩,⟨Z1470,Z5167,Z1470,Z1470⟩,⟨Z2364,Z6011,Z2364,Z2364⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z6749 u82 82),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4747 u72 72) u76 76),Z7817,(R u79 Z750 79)⟩,⟨Z1796,Z5420,Z1796,Z1796⟩,⟨(R u113 Z2572 113),Z6150,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3578,(R (R Z6906 u82 82) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4008 u72 72),Z7128,(R u1 Z104 1)⟩,⟨(R Z1151 u24 24),(R Z4915 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u40 Z2038 40),(R Z5687 u106 106),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z2986 u60 60),Z6464,(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4236 u84 84),Z7302,(R u1 Z408 1)⟩,⟨(R Z1338 u82 82),(R Z5043 u76 76),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2241,(R Z5843 u106 106),Z2241,Z2241⟩,⟨Z3208,Z6626,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z656 79),Z4568,Z7646,(R u79 Z656 79)⟩,⟨Z1512,(R Z5211 u84 84),Z1512,Z1512⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6050,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3375,Z6778,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4774 u72 72) u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u40 Z1823 40),Z5521,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u124 (R u116 Z2681 116) 124),(R (R Z6192 u82 82) u94 94),(R u124 (R u116 Z2681 116) 124),(R u124 (R u116 Z2681 116) 124)⟩,⟨Z3637,Z6972,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z163,(R Z4074 u76 76),(R Z7173 u82 82),Z163⟩,⟨Z1247,(R Z4967 u76 76),Z1247,Z1247⟩,⟨Z2105,(R Z5732 u106 106),Z2105,Z2105⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6511 u94 94),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨Z471,Z4358,(R Z7343 u94 94),Z471⟩,⟨Z1376,Z5104,Z1376,Z1376⟩,⟨(R u124 Z2285 124),Z5879,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u63 Z3235 63),Z6683,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z696,(R Z4656 u106 106),(R Z7689 u94 94),Z696⟩,⟨Z1606,(R Z5247 u84 84),Z1606,Z1606⟩,⟨(R Z2504 u104 104),Z6083,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3454,(R Z6829 u94 94),Z3454,Z3454⟩⟩,⟨⟨(R Z887 u22 22),(R Z4825 u72 72),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1866 u104 104),Z5548,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2744 113),(R Z6231 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3725,Z7011,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3832,(R Z7051 u82 82),(R u65 Z24 65)⟩,⟨Z984,(R Z4867 u72 72),Z984,Z984⟩,⟨(R u40 (R u38 Z1935 38) 40),Z5595,(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u127 Z2850 127),Z6286,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4142,(R Z7237 u82 82),(R u65 Z227 65)⟩,⟨Z1289,(R Z4998 u76 76),Z1289,Z1289⟩,⟨Z2146,(R Z5771 u106 106),Z2146,Z2146⟩,⟨(R u124 Z3120 124),Z6551,(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u15 Z524 15),Z4454,Z7422,(R u15 Z524 15)⟩,⟨(R Z1416 u60 60),Z5144,(R Z1416 u60 60),(R Z1416 u60 60)⟩,⟨Z2352,Z5982,Z2352,Z2352⟩,⟨(R u127 Z3263 127),(R Z6731 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4733 u72 72) u76 76),Z7755,(R u15 Z735 15)⟩,⟨Z1736,(R (R Z5294 u84 84) u106 106),Z1736,Z1736⟩,⟨(R u113 Z2538 113),(R Z6128 u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3522,Z6874,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3959,Z7108,(R u1 Z43 1)⟩,⟨(R u86 Z1059 86),(R Z4894 u72 72),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2024 u104 104),Z5649,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2940 113),Z6420,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4196 u84 84),(R Z7279 u82 82),(R u15 Z314 15)⟩,⟨Z1305,(R Z5020 u76 76),Z1305,Z1305⟩,⟨Z2217,Z5824,Z2217,Z2217⟩,⟨Z3186,Z6595,Z3186,Z3186⟩⟩,⟨⟨Z590,Z4522,Z7626,Z590⟩,⟨Z1493,(R Z5172 u106 106),Z1493,Z1493⟩,⟨(R u38 Z2368 38),Z6023,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3300 127),(R Z6754 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4754 u72 72),Z7839,(R u79 Z754 79)⟩,⟨Z1800,(R Z5457 u106 106),Z1800,Z1800⟩,⟨(R u49 Z2610 49),Z6155,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3593,(R Z6915 u82 82),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4024 u72 72) u106 106),Z7135,(R u65 Z118 65)⟩,⟨(R u88 Z1159 88),(R (R Z4923 u76 76) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u40 (R u38 Z2042 38) 40),Z5694,(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨Z2990,Z6475,Z2990,Z2990⟩⟩,⟨⟨(R u1 Z424 1),(R Z4244 u84 84),(R Z7321 u94 94),(R u1 Z424 1)⟩,⟨Z1349,(R Z5059 u84 84),Z1349,Z1349⟩,⟨Z2246,(R Z5851 u106 106),Z2246,Z2246⟩,⟨Z3215,Z6655,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z660 79),Z4576,Z7651,(R u79 Z660 79)⟩,⟨(R Z1521 u22 22),(R Z5225 u84 84),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6060 u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3397,(R Z6807 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4780 u72 72) u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u40 Z1831 40),Z5529,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u116 (R Z2696 u84 84) 116),(R Z6200 u82 82),(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,⟨Z3644,Z6980,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4092 u76 76),(R Z7180 u82 82),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1259,(R (R Z4972 u76 76) u106 106),Z1259,Z1259⟩,⟨Z2125,(R Z5737 u106 106),Z2125,Z2125⟩,⟨(R u127 Z3061 127),(R Z6518 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z480,Z4372,(R Z7351 u94 94),Z480⟩,⟨Z1388,Z5112,Z1388,Z1388⟩,⟨Z2319,(R Z5911 u94 94),Z2319,Z2319⟩,⟨(R u63 Z3244 63),Z6688,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z706,(R Z4672 u106 106),(R Z7695 u94 94),Z706⟩,⟨(R Z1628 u24 24),(R Z5255 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2511 49),Z6088,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3460,(R Z6837 u94 94),Z3460,Z3460⟩⟩,⟨⟨Z922,(R Z4839 u72 72),Z922,Z922⟩,⟨Z1911,Z5563,Z1911,Z1911⟩,⟨(R u38 Z2767 38),Z6244,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3741,Z7022,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,Z7032,(R u1 Z4 1)⟩,⟨Z961,(R Z4851 u72 72),Z961,Z961⟩,⟨(R Z1922 u102 102),Z5572,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2800 u102 102),(R Z6251 u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R Z4108 u76 76),(R (R Z7191 u82 82) u94 94),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1267,(R Z4979 u76 76),Z1267,Z1267⟩,⟨(R Z2134 u106 106),Z5749,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 Z3101 124),(R Z6532 u94 94),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z491,Z4408,Z7360,Z491⟩,⟨Z1394,Z5124,Z1394,Z1394⟩,⟨Z2330,Z5951,Z2330,Z2330⟩,⟨(R u127 Z3251 127),Z6710,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4684,(R Z7722 u94 94),(R Z718 u94 94)⟩,⟨(R u88 Z1650 88),(R Z5264 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2527 113),Z6099,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3488,Z6843,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3854,Z7063,(R u65 Z29 65)⟩,⟨Z1037,(R Z4880 u72 72),Z1037,Z1037⟩,⟨(R u40 (R u38 Z1940 38) 40),Z5613,(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R u116 Z2886 116),Z6310,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4164 u106 106),(R (R Z7246 u82 82) u94 94),(R u65 Z239 65)⟩,⟨Z1294,(R (R Z5005 u76 76) u106 106),Z1294,Z1294⟩,⟨Z2151,Z5778,Z2151,Z2151⟩,⟨(R u127 Z3151 127),Z6562,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4470,Z7569,(R u79 Z556 79)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5151,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u38 Z2357 38),Z5991,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3272 63),Z6739,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4739 u72 72) u76 76),Z7762,(R u79 Z743 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5300 u84 84),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2548 49),Z6136,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3543,Z6885,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3984 u72 72) u84 84),Z7117,(R u65 Z65 65)⟩,⟨(R u86 Z1112 86),(R Z4902 u72 72),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u40 (R u38 Z2031 38) 40),Z5659,(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨(R u113 Z2953 113),Z6448,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4208 u84 84),(R Z7289 u82 82),(R u79 Z343 79)⟩,⟨Z1317,(R Z5033 u76 76),Z1317,Z1317⟩,⟨Z2229,Z5832,Z2229,Z2229⟩,⟨Z3196,Z6608,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z622 15),Z4534,(R Z7637 u94 94),(R u15 Z622 15)⟩,⟨Z1499,Z5178,Z1499,Z1499⟩,⟨(R (R Z2395 u102 102) u106 106),Z6030,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3325,Z6764,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z760 15),(R Z4760 u72 72),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1814,Z5495,Z1814,Z1814⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6168,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3615,Z6922,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4040 u72 72),Z7159,(R u65 Z130 65)⟩,⟨Z1181,(R (R (R Z4930 u76 76) u84 84) u106 106),Z1181,Z1181⟩,⟨(R u40 Z2047 40),Z5711,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u124 Z3004 124),Z6492,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4320,Z7331,(R u65 Z441 65)⟩,⟨Z1362,(R Z5069 u84 84),Z1362,Z1362⟩,⟨Z2255,Z5859,Z2255,Z2255⟩,⟨(R Z3226 u94 94),Z6668,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z683,Z4634,Z7677,Z683⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5235 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2477,Z6070,Z2477,Z2477⟩,⟨Z3432,Z6820,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4815 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u116 Z1852 116),Z5538,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2727 113),(R Z6214 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3703,(R Z6991 u94 94),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3774,(R Z7041 u82 82),(R u1 Z12 1)⟩,⟨(R Z965 u84 84),(R Z4856 u72 72),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 (R u38 Z1927 38) 40),Z5581,(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u127 Z2834 127),Z6256,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4124 u84 84),(R Z7222 u82 82),(R u1 Z201 1)⟩,⟨Z1280,(R Z4986 u76 76),Z1280,Z1280⟩,⟨Z2139,Z5763,Z2139,Z2139⟩,⟨(R u124 Z3110 124),Z6538,(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4420,Z7375,(R (R Z508 u76 76) u106 106)⟩,⟨Z1399,(R Z5131 u106 106),Z1399,Z1399⟩,⟨Z2344,Z5959,Z2344,Z2344⟩,⟨(R u127 Z3255 127),Z6719,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z723 u94 94),Z4698,Z7736,(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5272 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2531 113),Z6108,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3495,Z6851,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z35,Z3874,Z7095,Z35⟩,⟨(R Z1046 u22 22),(R (R Z4885 u72 72) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u38 Z1944 38),Z5631,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6346,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R Z268 u22 22),Z4174,(R Z7251 u82 82),(R Z268 u22 22)⟩,⟨Z1298,(R Z5011 u76 76),Z1298,Z1298⟩,⟨Z2155,Z5787,Z2155,Z2155⟩,⟨(R u127 Z3162 127),Z6567,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z580,(R Z4486 u106 106),(R Z7584 u94 94),Z580⟩,⟨Z1455,Z5156,Z1455,Z1455⟩,⟨Z2361,Z6000,Z2361,Z2361⟩,⟨(R u127 Z3292 127),Z6746,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4744 u72 72) u76 76) u106 106),Z7808,(R u79 Z747 79)⟩,⟨Z1787,(R Z5309 u84 84),Z1787,Z1787⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6146,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3566,Z6900,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4000 u72 72),(R Z7124 u94 94),(R Z87 u82 82)⟩,⟨Z1141,(R Z4911 u76 76),Z1141,Z1141⟩,⟨(R u40 Z2035 40),Z5671,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z2961,Z6456,Z2961,Z2961⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4228 u84 84) u106 106),Z7297,(R u40 Z366 40)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z5039 u76 76) u106 106),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2237,(R Z5839 u106 106),Z2237,Z2237⟩,⟨Z3200,Z6616,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z646 79),Z4550,(R Z7642 u94 94),(R u79 Z646 79)⟩,⟨Z1506,Z5186,Z1506,Z1506⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6036 u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3357,Z6769,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4770 u72 72) u84 84),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1819 40),Z5517,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2635 113),(R Z6184 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3619,Z6931,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z159,(R Z4062 u76 76),Z7166,Z159⟩,⟨(R u88 (R (R Z1233 u72 72) u84 84) 88),(R (R Z4936 u76 76) u84 84),(R u88 (R (R Z1233 u72 72) u84 84) 88),(R u88 (R (R Z1233 u72 72) u84 84) 88)⟩,⟨Z2083,Z5726,Z2083,Z2083⟩,⟨(R u63 Z3037 63),(R Z6500 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4332,Z7339,(R u65 Z450 65)⟩,⟨Z1370,Z5090,Z1370,Z1370⟩,⟨Z2273,Z5867,Z2273,Z2273⟩,⟨(R u63 Z3232 63),Z6674,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z693,(R Z4650 u106 106),Z7683,Z693⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5243 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2501 u104 104),Z6079,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3446,Z6825,Z3446,Z3446⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4820 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1859,(R Z5544 u106 106),Z1859,Z1859⟩,⟨(R u113 Z2738 113),(R Z6227 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3716,Z6997,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R Z7047 u82 82),(R u65 Z21 65)⟩,⟨Z972,(R Z4863 u72 72),Z972,Z972⟩,⟨(R u38 Z1931 38),Z5590,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2846 127),Z6274,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4136,(R Z7228 u82 82),(R u65 Z221 65)⟩,⟨Z1286,(R Z4991 u76 76),Z1286,Z1286⟩,⟨Z2143,(R Z5768 u106 106),Z2143,Z2143⟩,⟨(R u124 (R u116 Z3114 116) 124),Z6547,(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩⟩,⟨⟨Z512,(R Z4444 u106 106),Z7390,Z512⟩,⟨Z1406,Z5138,Z1406,Z1406⟩,⟨Z2349,Z5966,Z2349,Z2349⟩,⟨(R u127 Z3259 127),Z6727,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4712,Z7746,(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5288 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2535 113),Z6123,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3512,Z6869,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,Z7102,(R u1 Z40 1)⟩,⟨(R u86 Z1053 86),(R Z4890 u72 72),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2016,(R Z5637 u106 106),Z2016,Z2016⟩,⟨(R u49 Z2927 49),Z6410,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z300,Z4186,(R Z7260 u82 82),Z300⟩,⟨Z1302,(R Z5016 u76 76),Z1302,Z1302⟩,⟨Z2191,(R Z5820 u106 106),Z2191,Z2191⟩,⟨(R u127 Z3166 127),Z6583,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z587,Z4502,Z7611,Z587⟩,⟨Z1490,Z5168,Z1490,Z1490⟩,⟨(R u38 Z2365 38),Z6012,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z6751 u82 82),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4748 u72 72) u76 76),Z7833,(R u79 Z751 79)⟩,⟨Z1797,(R Z5424 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2573 113),Z6151,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3585,(R Z6907 u82 82),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4012 u72 72),Z7131,(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),(R Z4917 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u40 Z2039 40),(R Z5689 u106 106),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z2987 u60 60),Z6471,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4238 u84 84),Z7303,(R u1 Z414 1)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5044 u76 76),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2242,(R Z5844 u106 106),Z2242,Z2242⟩,⟨Z3209,Z6627,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z657 79),Z4570,Z7647,(R u79 Z657 79)⟩,⟨Z1513,(R Z5222 u84 84),Z1513,Z1513⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6054,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3378,Z6780,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4776 u72 72) u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u40 Z1825 40),Z5522,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u124 (R u116 Z2684 116) 124),(R Z6194 u82 82),(R u124 (R u116 Z2684 116) 124),(R u124 (R u116 Z2684 116) 124)⟩,⟨Z3639,Z6974,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z164,(R Z4078 u76 76),(R Z7175 u82 82),Z164⟩,⟨Z1248,(R Z4968 u76 76),Z1248,Z1248⟩,⟨Z2107,(R Z5733 u106 106),Z2107,Z2107⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6512 u94 94),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨Z472,Z4360,(R Z7345 u94 94),Z472⟩,⟨Z1381,Z5105,Z1381,Z1381⟩,⟨(R (R Z2290 u76 76) u106 106),Z5883,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u63 Z3237 63),Z6684,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z697,(R Z4658 u106 106),(R Z7691 u94 94),Z697⟩,⟨Z1618,(R Z5248 u84 84),Z1618,Z1618⟩,⟨(R Z2505 u104 104),Z6084,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3455,(R Z6831 u94 94),Z3455,Z3455⟩⟩,⟨⟨Z888,(R Z4827 u72 72),Z888,Z888⟩,⟨Z1871,Z5550,Z1871,Z1871⟩,⟨(R u113 Z2745 113),(R Z6232 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3735,Z7012,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3842,(R Z7052 u82 82),(R u65 Z25 65)⟩,⟨(R (R Z992 u24 24) u52 52),(R (R Z4876 u72 72) u106 106),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R u40 (R u38 Z1936 38) 40),Z5598,(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u127 Z2852 127),Z6290,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4146,(R (R Z7238 u82 82) u94 94),(R u65 Z232 65)⟩,⟨Z1290,(R Z4999 u76 76),Z1290,Z1290⟩,⟨Z2147,(R Z5773 u106 106),Z2147,Z2147⟩,⟨Z3124,Z6552,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z531 15),Z4458,(R Z7423 u94 94),(R u15 Z531 15)⟩,⟨Z1421,Z5145,Z1421,Z1421⟩,⟨(R u38 Z2353 38),Z5984,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3264,Z6732,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z737 15),(R (R (R Z4734 u72 72) u76 76) u84 84),Z7757,(R u15 Z737 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5295 u84 84) u106 106),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2540 113),Z6130,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3536,Z6876,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3976 u72 72) u76 76),Z7112,(R u1 Z44 1)⟩,⟨Z1064,(R Z4895 u72 72),Z1064,Z1064⟩,⟨(R Z2025 u104 104),Z5651,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2943 113),Z6428,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4198 u84 84),(R Z7282 u82 82),(R u15 Z317 15)⟩,⟨Z1306,(R (R Z5029 u76 76) u106 106),Z1306,Z1306⟩,⟨Z2218,Z5825,Z2218,Z2218⟩,⟨Z3190,Z6596,Z3190,Z3190⟩⟩,⟨⟨Z591,Z4524,Z7629,Z591⟩,⟨(R Z1494 u94 94),(R Z5173 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2377,Z6024,Z2377,Z2377⟩,⟨Z3317,(R Z6755 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z755 79),(R Z4755 u72 72),Z7842,(R u79 Z755 79)⟩,⟨Z1808,(R Z5466 u106 106),Z1808,Z1808⟩,⟨(R Z2619 u52 52),Z6162,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3595,(R Z6916 u82 82),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4030 u72 72),Z7136,(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),(R (R Z4924 u76 76) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u40 (R u38 Z2043 38) 40),Z5704,(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R Z2991 u60 60),Z6476,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4250 u84 84),Z7322,(R u1 Z426 1)⟩,⟨Z1350,(R Z5061 u84 84),Z1350,Z1350⟩,⟨Z2247,Z5853,Z2247,Z2247⟩,⟨Z3217,Z6658,Z3217,Z3217⟩⟩,⟨⟨Z669,Z4580,Z7655,Z669⟩,⟨(R Z1522 u22 22),(R (R Z5228 u84 84) u106 106),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6062,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3413,Z6808,Z3413,Z3413⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z4781 u72 72) u84 84),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨Z1833,Z5531,Z1833,Z1833⟩,⟨Z2700,(R Z6204 u82 82),Z2700,Z2700⟩,⟨Z3647,Z6981,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z4096 u76 76) u106 106),(R Z7183 u82 82),(R (R Z189 u72 72) u76 76)⟩,⟨Z1260,(R Z4973 u76 76),Z1260,Z1260⟩,⟨Z2128,Z5738,Z2128,Z2128⟩,⟨(R u127 Z3062 127),(R Z6519 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z482,Z4384,(R Z7352 u94 94),Z482⟩,⟨Z1389,Z5114,Z1389,Z1389⟩,⟨Z2321,Z5915,Z2321,Z2321⟩,⟨(R u63 Z3247 63),Z6695,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z708,Z4674,(R Z7696 u94 94),Z708⟩,⟨Z1629,(R Z5257 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2518 49),Z6094,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3463,(R Z6838 u94 94),Z3463,Z3463⟩⟩,⟨⟨Z934,(R (R Z4842 u72 72) u106 106),Z934,Z934⟩,⟨Z1912,(R Z5566 u106 106),Z1912,Z1912⟩,⟨(R Z2775 u22 22),Z6246,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3756,Z7026,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,Z7036,(R u1 Z5 1)⟩,⟨Z962,(R (R Z4852 u72 72) u106 106),Z962,Z962⟩,⟨Z1923,Z5573,Z1923,Z1923⟩,⟨Z2806,(R Z6252 u94 94),Z2806,Z2806⟩⟩,⟨⟨Z194,(R Z4110 u76 76),(R Z7215 u82 82),Z194⟩,⟨Z1268,(R Z4980 u76 76),Z1268,Z1268⟩,⟨Z2135,Z5751,Z2135,Z2135⟩,⟨(R u124 (R u116 Z3105 116) 124),Z6534,(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩⟩,⟨⟨Z502,Z4410,Z7361,Z502⟩,⟨Z1395,Z5127,Z1395,Z1395⟩,⟨Z2338,Z5954,Z2338,Z2338⟩,⟨(R u127 Z3252 127),Z6711,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4690,(R Z7723 u94 94),(R Z720 u94 94)⟩,⟨(R Z1655 u94 94),(R Z5265 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2528 113),Z6100,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3489,Z6844,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,Z7064,(R u65 Z31 65)⟩,⟨Z1038,(R Z4882 u72 72),Z1038,Z1038⟩,⟨(R u38 Z1941 38),Z5614,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6326,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨Z244,Z4168,(R (R Z7247 u82 82) u94 94),Z244⟩,⟨Z1295,(R Z5006 u76 76),Z1295,Z1295⟩,⟨Z2152,Z5779,Z2152,Z2152⟩,⟨(R u127 Z3152 127),Z6563,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4472,Z7577,(R u79 Z557 79)⟩,⟨Z1447,Z5152,Z1447,Z1447⟩,⟨Z2358,Z5992,Z2358,Z2358⟩,⟨(R u63 Z3273 63),Z6742,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4740 u72 72) u76 76),Z7764,(R u79 Z744 79)⟩,⟨Z1765,(R Z5303 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2549 49),Z6138,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3553,Z6889,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3990 u72 72),(R Z7118 u94 94),(R u65 Z66 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4908 u76 76),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u40 (R u38 Z2032 38) 40),Z5660,(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u113 Z2955 113),(R Z6452 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4210 u84 84),(R Z7292 u82 82),(R u79 Z344 79)⟩,⟨Z1318,(R Z5035 u76 76),Z1318,Z1318⟩,⟨Z2230,Z5834,Z2230,Z2230⟩,⟨Z3197,Z6610,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z634 15),Z4538,(R Z7638 u94 94),(R u15 Z634 15)⟩,⟨Z1501,Z5179,Z1501,Z1501⟩,⟨(R (R Z2396 u102 102) u106 106),Z6031,(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3351,Z6766,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4761 u72 72) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1815,Z5509,Z1815,Z1815⟩,⟨(R u113 Z2632 113),(R Z6170 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3616,Z6924,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z139,(R Z4046 u72 72),Z7162,Z139⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R Z4931 u76 76) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R u40 Z2048 40),Z5714,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u124 Z3006 124),(R Z6494 u94 94),(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4322,(R Z7332 u94 94),(R u65 Z446 65)⟩,⟨Z1364,(R Z5070 u84 84),Z1364,Z1364⟩,⟨Z2257,Z5861,Z2257,Z2257⟩,⟨(R Z3227 u94 94),Z6670,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z685,Z4636,Z7678,Z685⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5236 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2492,Z6071,Z2492,Z2492⟩,⟨Z3433,Z6821,Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4816 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1853,Z5539,Z1853,Z1853⟩,⟨(R u113 Z2731 113),(R Z6216 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3706,Z6993,Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3792,(R (R Z7042 u82 82) u94 94),(R u1 Z18 1)⟩,⟨(R Z966 u84 84),(R Z4858 u72 72),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z5583,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u127 Z2837 127),Z6262,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4130,(R Z7223 u82 82),(R u1 Z211 1)⟩,⟨Z1282,(R Z4987 u76 76),Z1282,Z1282⟩,⟨Z2140,Z5764,Z2140,Z2140⟩,⟨(R u124 (R u116 Z3111 116) 124),Z6539,(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4424,Z7376,(R (R Z509 u76 76) u106 106)⟩,⟨Z1400,Z5134,Z1400,Z1400⟩,⟨Z2345,Z5960,Z2345,Z2345⟩,⟨(R u127 Z3256 127),(R Z6720 u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4700,Z7742,(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5273 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2532 113),Z6110,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3496,Z6858,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R Z7096 u94 94),(R u1 Z37 1)⟩,⟨(R Z1048 u22 22),(R (R Z4886 u72 72) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1977,(R Z5632 u106 106),Z1977,Z1977⟩,⟨Z2912,Z6404,Z2912,Z2912⟩⟩,⟨⟨(R u86 Z281 86),Z4176,(R Z7252 u82 82),(R u86 Z281 86)⟩,⟨Z1299,(R Z5013 u76 76),Z1299,Z1299⟩,⟨Z2156,(R Z5817 u106 106),Z2156,Z2156⟩,⟨(R u127 Z3163 127),Z6568,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z581,Z4490,(R Z7587 u94 94),Z581⟩,⟨Z1464,(R Z5165 u106 106),Z1464,Z1464⟩,⟨(R u38 Z2362 38),Z6007,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3293 127),Z6747,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4745 u72 72) u76 76),Z7810,(R u79 Z748 79)⟩,⟨Z1788,(R Z5311 u84 84),Z1788,Z1788⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6147,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3572,(R Z6901 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4002 u72 72),(R Z7126 u94 94),(R u1 Z91 1)⟩,⟨Z1142,(R Z4913 u76 76),Z1142,Z1142⟩,⟨(R u40 Z2036 40),Z5683,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z2965,Z6460,Z2965,Z2965⟩⟩,⟨⟨(R Z374 u24 24),(R Z4232 u84 84),Z7299,(R Z374 u24 24)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5041 u76 76) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2238,(R Z5840 u106 106),Z2238,Z2238⟩,⟨Z3201,Z6623,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z647 79),Z4560,Z7643,(R u79 Z647 79)⟩,⟨Z1507,Z5189,Z1507,Z1507⟩,⟨(R (R Z2400 u102 102) u106 106),Z6038,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨Z3359,Z6774,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4772 u72 72) u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1820,Z5518,Z1820,Z1820⟩,⟨(R u113 Z2636 113),(R Z6188 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3620,(R Z6960 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z160,(R Z4066 u76 76),Z7169,Z160⟩,⟨Z1235,(R Z4962 u76 76),Z1235,Z1235⟩,⟨Z2084,Z5727,Z2084,Z2084⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6503 u94 94),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4342 u106 106),Z7341,(R u65 Z452 65)⟩,⟨Z1371,Z5102,Z1371,Z1371⟩,⟨(R u124 Z2274 124),Z5870,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u63 Z3233 63),Z6675,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z694,(R Z4652 u106 106),Z7684,Z694⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5244 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2502 u104 104),Z6080,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3451,Z6827,Z3451,Z3451⟩⟩,⟨⟨(R Z885 u22 22),(R Z4822 u72 72),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u116 Z1860 116),Z5546,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u113 Z2739 113),(R Z6228 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3718,Z6999,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R Z7048 u82 82),(R u65 Z22 65)⟩,⟨Z973,(R Z4864 u72 72),Z973,Z973⟩,⟨(R u38 Z1932 38),(R Z5591 u106 106),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2847 127),Z6276,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4138,(R Z7233 u82 82),(R u65 Z225 65)⟩,⟨Z1287,(R Z4992 u76 76),Z1287,Z1287⟩,⟨Z2144,(R Z5769 u106 106),Z2144,Z2144⟩,⟨(R u124 (R u116 Z3115 116) 124),Z6548,(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩⟩,⟨⟨(R u15 Z518 15),Z4448,Z7391,(R u15 Z518 15)⟩,⟨Z1408,(R Z5141 u106 106),Z1408,Z1408⟩,⟨(R u38 Z2350 38),Z5968,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3260 127),Z6729,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4718,Z7747,(R u15 Z732 15)⟩,⟨Z1712,(R Z5289 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2536 113),Z6124,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3517,Z6870,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3884,Z7106,(R u1 Z41 1)⟩,⟨(R u86 Z1057 86),(R Z4891 u72 72),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2019,Z5639,Z2019,Z2019⟩,⟨(R u49 Z2930 49),Z6411,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z308 15),Z4188,(R Z7270 u82 82),(R u15 Z308 15)⟩,⟨Z1303,(R Z5017 u76 76),Z1303,Z1303⟩,⟨Z2212,(R Z5822 u106 106),Z2212,Z2212⟩,⟨Z3175,Z6584,Z3175,Z3175⟩⟩,⟨⟨Z588,Z4510,Z7622,Z588⟩,⟨Z1491,Z5169,Z1491,Z1491⟩,⟨(R u38 Z2366 38),Z6015,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z6752 u82 82),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4750 u72 72) u76 76),Z7835,(R u79 Z752 79)⟩,⟨Z1798,Z5430,Z1798,Z1798⟩,⟨(R u113 Z2575 113),Z6152,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3589,(R Z6909 u82 82),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4018 u72 72),Z7132,(R u65 Z116 65)⟩,⟨(R u88 Z1156 88),(R Z4918 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u40 Z2040 40),(R Z5690 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z2988 u60 60),Z6472,(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4240 u84 84),Z7305,(R u1 Z415 1)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5051 u76 76),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2243,(R Z5847 u106 106),Z2243,Z2243⟩,⟨Z3211,Z6628,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z658 79),Z4572,Z7648,(R u79 Z658 79)⟩,⟨Z1516,(R Z5223 u84 84),Z1516,Z1516⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6056,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3392,Z6781,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4777 u72 72) u84 84) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1827,(R Z5525 u106 106),Z1827,Z1827⟩,⟨(R u124 (R u116 Z2687 116) 124),(R Z6195 u82 82),(R u124 (R u116 Z2687 116) 124),(R u124 (R u116 Z2687 116) 124)⟩,⟨Z3641,Z6977,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z165,(R Z4084 u76 76),(R (R Z7177 u82 82) u94 94),Z165⟩,⟨Z1256,(R Z4969 u76 76),Z1256,Z1256⟩,⟨Z2109,(R Z5734 u106 106),Z2109,Z2109⟩,⟨(R u127 Z3056 127),(R Z6514 u94 94),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z475,Z4366,(R Z7348 u94 94),Z475⟩,⟨Z1382,(R Z5108 u106 106),Z1382,Z1382⟩,⟨Z2300,Z5895,Z2300,Z2300⟩,⟨(R u63 Z3239 63),Z6686,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z702,(R Z4660 u106 106),(R Z7692 u94 94),Z702⟩,⟨Z1619,(R (R Z5251 u84 84) u106 106),Z1619,Z1619⟩,⟨(R u49 Z2509 49),Z6086,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3456,(R Z6834 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R Z889 u22 22),(R (R Z4831 u72 72) u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u38 Z1873 38),(R Z5559 u106 106),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2750,Z6234,Z2750,Z2750⟩,⟨Z3737,Z7014,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3847,(R Z7057 u94 94),(R u65 Z26 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4877 u72 72),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5601 u106 106),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z2855,Z6292,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z233 65),Z4152,(R (R Z7240 u82 82) u94 94),(R u65 Z233 65)⟩,⟨Z1291,(R Z5001 u76 76),Z1291,Z1291⟩,⟨Z2148,Z5774,Z2148,Z2148⟩,⟨(R u63 Z3127 63),Z6554,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z550 79),Z4460,Z7452,(R u79 Z550 79)⟩,⟨(R u124 Z1424 124),Z5147,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2354,(R Z5986 u94 94),Z2354,Z2354⟩,⟨(R u63 Z3266 63),Z6735,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4736 u72 72) u76 76),Z7758,(R u15 Z739 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5297 u84 84) u106 106),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2541,Z6131,Z2541,Z2541⟩,⟨Z3539,Z6877,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3978 u72 72),Z7113,(R u1 Z45 1)⟩,⟨Z1075,(R Z4897 u72 72),Z1075,Z1075⟩,⟨(R Z2027 u104 104),Z5653,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2946 113),Z6430,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4200 u84 84),(R Z7283 u82 82),(R u15 Z320 15)⟩,⟨Z1307,(R Z5030 u76 76),Z1307,Z1307⟩,⟨Z2219,Z5827,Z2219,Z2219⟩,⟨Z3192,Z6599,Z3192,Z3192⟩⟩,⟨⟨Z618,(R Z4526 u106 106),Z7632,Z618⟩,⟨(R Z1495 u94 94),(R Z5174 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2378,Z6026,Z2378,Z2378⟩,⟨Z3318,(R Z6759 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z757 79),(R Z4756 u72 72),Z7844,(R u79 Z757 79)⟩,⟨Z1809,Z5470,Z1809,Z1809⟩,⟨(R u116 (R u113 Z2621 113) 116),Z6163,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3602,Z6917,Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4034 u72 72),Z7140,(R u65 Z127 65)⟩,⟨(R u88 Z1162 88),(R (R Z4925 u76 76) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u40 (R u38 Z2044 38) 40),Z5706,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u124 Z2992 124),Z6486,(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4252 u84 84),Z7324,(R u65 Z434 65)⟩,⟨Z1355,(R Z5062 u84 84),Z1355,Z1355⟩,⟨Z2249,Z5854,Z2249,Z2249⟩,⟨Z3220,Z6659,Z3220,Z3220⟩⟩,⟨⟨Z671,Z4586,Z7659,Z671⟩,⟨(R Z1525 u22 22),(R Z5229 u84 84),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6063,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3417,Z6817,Z3417,Z3417⟩⟩,⟨⟨Z811,(R (R Z4783 u72 72) u84 84),Z811,Z811⟩,⟨(R u40 Z1836 40),Z5532,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u49 Z2707 49),(R Z6210 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3651,(R Z6982 u94 94),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R Z4098 u76 76),(R Z7184 u82 82),(R (R Z190 u72 72) u84 84)⟩,⟨Z1262,(R Z4975 u76 76),Z1262,Z1262⟩,⟨(R Z2130 u106 106),Z5739,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),(R Z6526 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z483,Z4400,Z7354,Z483⟩,⟨Z1390,Z5115,Z1390,Z1390⟩,⟨Z2326,Z5931,Z2326,Z2326⟩,⟨(R u127 Z3248 127),Z6696,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z710,Z4676,(R Z7708 u94 94),Z710⟩,⟨(R Z1630 u24 24),(R Z5258 u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2524 49),Z6095,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3464,Z6839,Z3464,Z3464⟩⟩,⟨⟨Z935,(R Z4844 u72 72),Z935,Z935⟩,⟨(R Z1918 u102 102),(R Z5568 u106 106),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u86 Z2788 86),Z6247,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3758,Z7027,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R Z7037 u82 82),(R u1 Z8 1)⟩,⟨Z963,(R Z4853 u72 72),Z963,Z963⟩,⟨(R u40 (R u38 Z1925 38) 40),Z5576,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u63 Z2815 63),Z6254,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4112 u76 76),(R (R Z7216 u82 82) u94 94),(R u1 Z199 1)⟩,⟨Z1273,(R Z4981 u76 76),Z1273,Z1273⟩,⟨Z2137,(R Z5761 u106 106),Z2137,Z2137⟩,⟨(R u124 (R u116 Z3106 116) 124),Z6535,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩⟩,⟨⟨(R Z506 u76 76),Z4412,Z7371,(R Z506 u76 76)⟩,⟨Z1396,Z5128,Z1396,Z1396⟩,⟨Z2342,Z5955,Z2342,Z2342⟩,⟨(R u127 Z3253 127),Z6712,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4694,(R Z7726 u94 94),(R Z721 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5267 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2529 113),(R Z6104 u82 82),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3491,Z6846,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,Z7066,(R u65 Z32 65)⟩,⟨(R Z1044 u22 22),(R (R Z4883 u72 72) u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u38 Z1942 38),Z5626,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u116 Z2896 116),Z6330,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z247,Z4170,(R Z7248 u82 82),Z247⟩,⟨Z1296,(R Z5008 u76 76),Z1296,Z1296⟩,⟨Z2153,Z5780,Z2153,Z2153⟩,⟨(R u127 Z3153 127),Z6564,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4474,(R Z7578 u94 94),(R Z562 u76 76)⟩,⟨Z1452,Z5153,Z1452,Z1452⟩,⟨(R u38 Z2359 38),Z5995,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3274 63),Z6743,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4741 u72 72) u76 76),Z7765,(R u79 Z745 79)⟩,⟨Z1770,(R Z5304 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2550 49),Z6139,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3557,(R Z6890 u94 94),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3994 u72 72),(R Z7120 u94 94),(R u65 Z68 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4909 u76 76),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5662,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u113 Z2956 113),Z6454,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4216 u84 84),Z7294,(R u79 Z346 79)⟩,⟨Z1324,(R (R Z5036 u76 76) u106 106),Z1324,Z1324⟩,⟨Z2235,Z5836,Z2235,Z2235⟩,⟨Z3198,Z6612,Z3198,Z3198⟩⟩,⟨⟨Z643,Z4542,(R Z7639 u94 94),Z643⟩,⟨Z1503,Z5180,Z1503,Z1503⟩,⟨(R Z2397 u106 106),Z6032,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3352,Z6767,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z762 15),(R Z4762 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1817,Z5510,Z1817,Z1817⟩,⟨(R u113 Z2633 113),(R Z6172 u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3617,Z6926,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z141,(R Z4052 u76 76),Z7163,Z141⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R Z4933 u76 76) u84 84),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R u40 Z2049 40),Z5716,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R Z3016 u106 106),(R Z6495 u94 94),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),Z4324,Z7333,(R u65 Z447 65)⟩,⟨Z1366,(R Z5072 u84 84),Z1366,Z1366⟩,⟨Z2260,Z5863,Z2260,Z2260⟩,⟨(R Z3228 u94 94),Z6671,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z688,Z4638,Z7680,Z688⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5237 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2493,Z6072,Z2493,Z2493⟩,⟨Z3434,Z6823,Z3434,Z3434⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4818 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u116 Z1854 116),Z5541,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2732 113),(R Z6219 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3708,Z6995,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R Z7043 u82 82),(R u65 Z19 65)⟩,⟨(R Z967 u84 84),(R Z4860 u72 72),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1929 38),Z5585,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2840 127),Z6270,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4132,(R Z7226 u82 82),(R u1 Z213 1)⟩,⟨Z1283,(R Z4988 u76 76),Z1283,Z1283⟩,⟨Z2141,Z5765,Z2141,Z2141⟩,⟨(R u124 (R u116 Z3112 116) 124),Z6540,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩⟩,⟨⟨(R Z510 u106 106),Z4426,Z7387,(R Z510 u106 106)⟩,⟨Z1402,Z5135,Z1402,Z1402⟩,⟨Z2347,(R Z5962 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3257 127),Z6721,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4706,Z7743,(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5274 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2533 113),Z6118,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3498,Z6861,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3879,Z7097,(R u1 Z38 1)⟩,⟨(R u86 Z1051 86),(R (R Z4888 u72 72) u106 106),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u40 Z1978 40),(R Z5634 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2920 49),(R Z6406 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z290 86),Z4178,(R Z7255 u82 82),(R u86 Z290 86)⟩,⟨Z1300,(R (R Z5014 u76 76) u106 106),Z1300,Z1300⟩,⟨Z2158,(R Z5818 u106 106),Z2158,Z2158⟩,⟨(R u127 Z3164 127),Z6572,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z585,Z4494,Z7596,Z585⟩,⟨Z1465,Z5166,Z1465,Z1465⟩,⟨(R u38 Z2363 38),Z6008,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3294 127),(R Z6748 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4746 u72 72) u76 76),Z7811,(R u79 Z749 79)⟩,⟨Z1789,Z5419,Z1789,Z1789⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6148,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3575,(R Z6905 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4006 u72 72),(R Z7127 u94 94),(R u1 Z92 1)⟩,⟨Z1145,(R (R Z4914 u76 76) u106 106),Z1145,Z1145⟩,⟨(R u40 Z2037 40),Z5686,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨Z2984,Z6462,Z2984,Z2984⟩⟩,⟨⟨Z406,(R Z4234 u84 84),Z7301,Z406⟩,⟨(R Z1337 u94 94),(R Z5042 u76 76),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2240,(R Z5842 u106 106),Z2240,Z2240⟩,⟨Z3203,Z6624,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z648 79),(R Z4564 u106 106),Z7644,(R u79 Z648 79)⟩,⟨Z1510,Z5191,Z1510,Z1510⟩,⟨Z2401,Z6042,Z2401,Z2401⟩,⟨Z3366,Z6777,Z3366,Z3366⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4773 u72 72) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1822,Z5520,Z1822,Z1822⟩,⟨(R u124 (R u116 Z2678 116) 124),(R (R Z6190 u82 82) u94 94),(R u124 (R u116 Z2678 116) 124),(R u124 (R u116 Z2678 116) 124)⟩,⟨Z3632,Z6970,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z161,(R Z4070 u76 76),Z7172,Z161⟩,⟨Z1236,(R Z4966 u76 76),Z1236,Z1236⟩,⟨Z2104,Z5728,Z2104,Z2104⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6510 u94 94),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z459,Z4354,Z7342,Z459⟩,⟨Z1375,Z5103,Z1375,Z1375⟩,⟨(R u124 Z2276 124),Z5875,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u63 Z3234 63),Z6682,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z695,(R Z4654 u106 106),Z7687,Z695⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5246 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2503,Z6082,Z2503,Z2503⟩,⟨Z3452,Z6828,Z3452,Z3452⟩⟩,⟨⟨(R Z886 u22 22),(R Z4823 u72 72),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u116 Z1864 116),Z5547,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u113 Z2743 113),(R Z6230 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3719,Z7000,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,(R Z7049 u82 82),(R u65 Z23 65)⟩,⟨Z978,(R Z4865 u72 72),Z978,Z978⟩,⟨(R u38 Z1934 38),Z5594,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2849 127),Z6278,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4140,(R Z7236 u82 82),(R u65 Z226 65)⟩,⟨Z1288,(R (R Z4995 u76 76) u106 106),Z1288,Z1288⟩,⟨Z2145,(R Z5770 u106 106),Z2145,Z2145⟩,⟨(R u124 (R u116 Z3117 116) 124),Z6550,(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩⟩,⟨⟨(R u15 Z519 15),Z4450,Z7394,(R u15 Z519 15)⟩,⟨Z1411,Z5143,Z1411,Z1411⟩,⟨Z2351,Z5980,Z2351,Z2351⟩,⟨(R u127 Z3261 127),Z6730,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4726,Z7754,(R u15 Z734 15)⟩,⟨(R u38 Z1723 38),(R (R Z5292 u84 84) u106 106),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2537 113),(R Z6126 u94 94),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3521,Z6873,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3885,(R Z7107 u94 94),(R u1 Z42 1)⟩,⟨(R u86 Z1058 86),(R Z4893 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2022,Z5647,Z2022,Z2022⟩,⟨(R u49 Z2932 49),Z6412,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4194 u84 84),(R Z7278 u82 82),(R u15 Z309 15)⟩,⟨Z1304,(R Z5018 u76 76),Z1304,Z1304⟩,⟨Z2214,Z5823,Z2214,Z2214⟩,⟨Z3177,Z6587,Z3177,Z3177⟩⟩,⟨⟨Z589,Z4514,Z7623,Z589⟩,⟨Z1492,Z5171,Z1492,Z1492⟩,⟨Z2367,Z6022,Z2367,Z2367⟩,⟨(R u127 Z3298 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4751 u72 72) u84 84),Z7836,(R u79 Z753 79)⟩,⟨Z1799,(R Z5447 u106 106),Z1799,Z1799⟩,⟨Z2594,Z6154,Z2594,Z2594⟩,⟨Z3591,(R Z6911 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4022 u72 72) u106 106),Z7133,(R u65 Z117 65)⟩,⟨(R u88 Z1158 88),(R Z4920 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u40 (R u38 Z2041 38) 40),(R Z5692 u106 106),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R Z2989 u60 60),Z6474,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4242 u84 84),Z7306,(R u1 Z423 1)⟩,⟨Z1343,(R Z5053 u76 76),Z1343,Z1343⟩,⟨Z2244,(R Z5849 u106 106),Z2244,Z2244⟩,⟨Z3214,Z6654,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z659 79),Z4574,Z7650,(R u79 Z659 79)⟩,⟨Z1519,(R Z5224 u84 84),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6058 u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3395,(R Z6782 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4779 u72 72) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u40 Z1829 40),Z5528,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u124 (R u116 Z2690 116) 124),(R Z6196 u82 82),(R u124 (R u116 Z2690 116) 124),(R u124 (R u116 Z2690 116) 124)⟩,⟨Z3642,Z6978,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z167,(R Z4090 u76 76),(R Z7178 u82 82),Z167⟩,⟨Z1257,(R Z4971 u76 76),Z1257,Z1257⟩,⟨Z2121,(R Z5735 u106 106),Z2121,Z2121⟩,⟨(R u127 Z3057 127),(R Z6516 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z478,Z4370,(R Z7349 u94 94),Z478⟩,⟨Z1387,Z5111,Z1387,Z1387⟩,⟨Z2318,Z5903,Z2318,Z2318⟩,⟨(R u63 Z3241 63),Z6687,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z704,(R Z4664 u106 106),(R Z7693 u94 94),Z704⟩,⟨(R Z1627 u24 24),(R Z5254 u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2510 49),Z6087,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3458,(R Z6835 u94 94),Z3458,Z3458⟩⟩,⟨⟨Z917,(R Z4838 u72 72),Z917,Z917⟩,⟨(R u38 Z1881 38),Z5562,(R u38 Z1881 38),(R u38 Z1881 38)⟩,⟨Z2753,Z6242,Z2753,Z2753⟩,⟨Z3739,Z7015,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3848,Z7058,(R u65 Z27 65)⟩,⟨(R (R Z996 u24 24) u52 52),(R Z4878 u72 72),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨(R u40 (R u38 Z1938 38) 40),Z5607,(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨Z2859,Z6302,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z237 65),Z4158,(R (R Z7243 u82 82) u94 94),(R u65 Z237 65)⟩,⟨Z1292,(R Z5002 u76 76),Z1292,Z1292⟩,⟨Z2149,Z5775,Z2149,Z2149⟩,⟨(R u63 Z3128 63),Z6555,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4466,Z7479,(R u79 Z551 79)⟩,⟨(R u124 Z1427 124),Z5149,(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨Z2355,(R Z5988 u94 94),Z2355,Z2355⟩,⟨(R u63 Z3267 63),(R Z6737 u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4737 u72 72) u76 76),Z7759,(R u15 Z741 15)⟩,⟨(R Z1761 u102 102),(R Z5298 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2546 49),Z6132,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3540,Z6879,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3980 u72 72),Z7114,(R u65 Z62 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4898 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R Z2028 u104 104),(R Z5656 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2947 113),Z6442,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4204 u84 84),(R Z7285 u82 82),(R u79 Z340 79)⟩,⟨Z1308,(R Z5031 u76 76),Z1308,Z1308⟩,⟨Z2223,Z5828,Z2223,Z2223⟩,⟨Z3194,Z6600,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z619 15),Z4530,(R Z7633 u94 94),(R u15 Z619 15)⟩,⟨(R Z1496 u94 94),(R Z5175 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2384,Z6027,Z2384,Z2384⟩,⟨Z3320,(R Z6762 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z758,(R Z4757 u72 72),Z7845,Z758⟩,⟨Z1812,(R Z5490 u106 106),Z1812,Z1812⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6164,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3613,Z6919,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4036 u72 72),Z7147,(R u65 Z128 65)⟩,⟨(R u88 Z1165 88),(R (R Z4926 u76 76) u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u40 (R u38 Z2045 38) 40),Z5709,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u124 Z2995 124),Z6488,(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4314,Z7328,(R u65 Z437 65)⟩,⟨Z1356,(R Z5063 u84 84),Z1356,Z1356⟩,⟨Z2251,Z5856,Z2251,Z2251⟩,⟨Z3224,Z6666,Z3224,Z3224⟩⟩,⟨⟨Z677,(R Z4622 u106 106),Z7665,Z677⟩,⟨Z1553,(R Z5231 u84 84),Z1553,Z1553⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6064,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3418,(R Z6818 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4806 u72 72) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1846,(R Z5535 u106 106),Z1846,Z1846⟩,⟨(R u49 Z2718 49),(R Z6211 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3697,(R Z6984 u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4100 u76 76),(R Z7186 u82 82),(R (R Z191 u76 76) u84 84)⟩,⟨Z1264,(R Z4976 u76 76),Z1264,Z1264⟩,⟨(R Z2131 u106 106),Z5740,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R u116 Z3099 116) 124),(R Z6527 u94 94),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩⟩,⟨⟨Z484,Z4404,Z7356,Z484⟩,⟨Z1392,(R Z5120 u106 106),Z1392,Z1392⟩,⟨Z2327,Z5935,Z2327,Z2327⟩,⟨(R u127 Z3249 127),Z6698,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z712,Z4678,(R Z7710 u94 94),Z712⟩,⟨(R Z1631 u24 24),(R (R Z5261 u84 84) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2525 113),Z6096,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3465,Z6840,Z3465,Z3465⟩⟩,⟨⟨Z941,(R Z4848 u72 72),Z941,Z941⟩,⟨(R Z1919 u102 102),(R Z5569 u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u86 Z2794 86),Z6248,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3759,Z7029,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29945 ok29945)
