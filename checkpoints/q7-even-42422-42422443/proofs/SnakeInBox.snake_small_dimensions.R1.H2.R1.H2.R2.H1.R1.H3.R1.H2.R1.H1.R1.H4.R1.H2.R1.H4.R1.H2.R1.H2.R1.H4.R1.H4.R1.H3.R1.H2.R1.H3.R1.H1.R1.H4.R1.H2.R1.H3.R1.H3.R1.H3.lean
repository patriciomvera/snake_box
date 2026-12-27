import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s35468 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227975) (lf 9002902895471056437256) (lf 57349)) (node (lf 188431) (lf 113262784675918) (lf 8560136028093227171896) (lf 188431)) (node (lf 614467) (lf 918836590779252790) (lf 614467) (lf 614467)) (node (lf 1639371844329750628) (lf 1099000914557960212) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 22541129293829) (lf 3277173) (lf 990873288056274964) (lf 22541129293829)) (node (lf 31338833174537) (lf 1134986279256391696) (lf 9003056058540317540434) (lf 31338833174537)) (node (lf 112713499443340) (lf 927847082797678656) (lf 112713499443340) (lf 112713499443340)) (node (lf 8121147479) (lf 882810541734133802) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892968591) (lf 878304192388087836) (lf 945849385739436068) (lf 13892968591)) (node (lf 102816619585683) (lf 1080949679992406044) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961242) (lf 1080983764853276756) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1007735) (lf 1044957722250641476) (lf 1007735) (lf 1007735))) (node (node (lf 1220745) (lf 107214598307894) (lf 801732000385220646) (lf 1220745)) (node (lf 94905178124558541550600218) (lf 981886979388424232) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925315) (lf 105012488142856) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 6124985639985762959368) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204359) (lf 3162451) (lf 8117234002149041668108) (lf 1204359)) (node (lf 1826959) (lf 138551552344148) (lf 9002956965054864048184) (lf 1826959)) (node (lf 47834057990151) (lf 1135019268498227254) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194287) (lf 108858027065380) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885902347) (lf 3539325) (lf 9002812830075578630164) (lf 2885902347)) (node (lf 12550791339) (lf 9297996761853464100880) (lf 12550791339) (lf 12550791339)) (node (lf 7584096335) (lf 1080969471739166784) (lf 7584096335) (lf 7584096335)) (node (lf 13872528070710259515448) (lf 1004410480989077554) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3422724115) (lf 1134996726765027356) (lf 101162317971492) (lf 3422724115)) (node (lf 1098981675520901268) (lf 837755300651417628) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 53332555816989) (lf 1135026961187078234) (lf 53332555816989) (lf 53332555816989)) (node (lf 2023647) (lf 1098987168514957382) (lf 2023647) (lf 2023647))) (node (node (lf 14698111123) (lf 981886984287633466) (lf 7453367402570055188518) (lf 14698111123)) (node (lf 1423205656265465914) (lf 13690912808) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 16443580645) (lf 860290892316508172) (lf 16443580645) (lf 16443580645)) (node (lf 3309861) (lf 882780298319003656) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630618117) (lf 3539291) (lf 9002758782482003574796) (lf 4630618117)) (node (lf 352291) (lf 138549404860512) (lf 8117513251714218213436) (lf 352291)) (node (lf 1908933) (lf 864793388808405050) (lf 1908933) (lf 1908933)) (node (lf 140753663541480) (lf 14966161444) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9887580933094851559428) (lf 13691543619) (lf 8560172037099036901396) (lf 9887580933094851559428)) (node (lf 11142112669538808283150) (lf 1135019265948090384) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102158438020455122562727954) (lf 119860458373206) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315707) (lf 1044957721445335096) (lf 16846315707) (lf 16846315707))) (node (node (lf 1243008891726479364) (lf 10939531304) (lf 1098986069003108388) (lf 1243008891726479364)) (node (lf 93696104730989123407757334) (lf 927827290783072284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138553297944732) (lf 860264503768612872) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249050817) (lf 115455969452114) (lf 17249050817) (lf 17249050817))) (node (node (lf 85835946946058649289785356) (lf 105564055715904) (lf 7748434245155675324458) (lf 85835946946058649289785356)) (node (lf 12953559197) (lf 6443155496) (lf 12953559197) (lf 12953559197)) (node (lf 16577781959) (lf 1098983321835044876) (lf 16577781959) (lf 16577781959)) (node (lf 3227955) (lf 6936741458422261956616) (lf 3227955) (lf 3227955)))) (node (node (node (lf 2617434119) (lf 3539303) (lf 7748515293456293724172) (lf 2617434119)) (node (lf 56628540203047) (lf 702640713149677584) (lf 9002956971651933814852) (lf 56628540203047)) (node (lf 113813212455051) (lf 1135009369000935482) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846315699) (lf 1004413778718703654) (lf 16846315699) (lf 16846315699))) (node (node (lf 1171471) (lf 927831143100301328) (lf 1098959680724369428) (lf 1171471)) (node (lf 1974465) (lf 981863890047156240) (lf 1974465) (lf 1974465)) (node (lf 64327672045589) (lf 1135020364117213262) (lf 64327672045589) (lf 64327672045589)) (node (lf 114852675792889672121417788) (lf 103361341546556) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10256777044238822162438) (lf 981880387217866798) (lf 127550597431332) (lf 10256777044238822162438)) (node (lf 66524279136297) (lf 1134992876326617116) (lf 66524279136297) (lf 66524279136297)) (node (lf 876647) (lf 1004406080123928584) (lf 876647) (lf 876647)) (node (lf 3178761) (lf 134148204101727) (lf 3178761) (lf 3178761))) (node (node (lf 121506572181645) (lf 13691805780) (lf 8560280135584721895466) (lf 121506572181645)) (node (lf 1581121) (lf 927853685101936686) (lf 1581121) (lf 1581121)) (node (lf 7315742795) (lf 1004410478975811604) (lf 7315742795) (lf 7315742795)) (node (lf 3350935) (lf 9002839845076273135624) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548869) (lf 3195211) (lf 9002956938666584981512) (lf 548869)) (node (lf 1319063) (lf 1135020366734786638) (lf 7453367412465659838520) (lf 1319063)) (node (lf 1663171) (lf 837769594302578742) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 93464864047140) (lf 1957999) (lf 1957999))) (node (node (lf 1188972292462395396) (lf 3375481) (lf 6272640663966070390804) (lf 1188972292462395396)) (node (lf 57728185999397) (lf 6863008529720864587792) (lf 57728185999397) (lf 57728185999397)) (node (lf 1695823) (lf 105559559405632) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 945860936517435434) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973577) (lf 112163273539612) (lf 1098971775351734308) (lf 1140973577)) (node (lf 12685090995) (lf 783712103512260636) (lf 12685090995) (lf 12685090995)) (node (lf 138003542139083) (lf 8053850196) (lf 138003542139083) (lf 138003542139083)) (node (lf 974943) (lf 1098986074036666436) (lf 974943) (lf 974943))) (node (node (lf 1515681) (lf 1135007172595253302) (lf 7453313359374526644262) (lf 1515681)) (node (lf 138001260044443) (lf 1135009369000722472) (lf 138001260044443) (lf 138001260044443)) (node (lf 8929278100447367282850) (lf 1098953083654496264) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 7305577260705321746440) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3391829) (lf 828739301008506892) (lf 1335435)) (node (lf 6509830173) (lf 131954482479190) (lf 1044936275868319800) (lf 6509830173)) (node (lf 12027736546106338197510) (lf 1080963973643927606) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911023) (lf 122609103093796) (lf 16040911023) (lf 16040911023))) (node (node (lf 10403029131) (lf 3473791) (lf 7748461254658811691028) (lf 10403029131)) (node (lf 15772115115) (lf 864770299064221712) (lf 15772115115) (lf 15772115115)) (node (lf 184725470445646) (lf 113263388573774) (lf 184725470445646) (lf 184725470445646)) (node (lf 2056315) (lf 122607492759602) (lf 2056315) (lf 2056315))) (node (node (lf 5570453523) (lf 102265520603176) (lf 909830483788398628) (lf 5570453523)) (node (lf 1499191) (lf 864776896133988380) (lf 1499191) (lf 1499191)) (node (lf 68725987057749) (lf 138546787582048) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105473) (lf 1044946171204460618) (lf 2105473) (lf 2105473))) (node (node (lf 8043618171440365453450) (lf 1080966176089964602) (lf 882796793678037030) (lf 8043618171440365453450)) (node (lf 12953559227) (lf 138552156323880) (lf 12953559227) (lf 12953559227)) (node (lf 1892455) (lf 891817738975625228) (lf 1892455) (lf 1892455)) (node (lf 3424553) (lf 1044909887320260616) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 9002812825677532119052) (lf 9463472261)) (node (lf 1466531) (lf 131954482544752) (lf 1044938474891575356) (lf 1466531)) (node (lf 127556637982856) (lf 9298023806540972556346) (lf 127556637982856) (lf 127556637982856)) (node (lf 7986896979) (lf 860280998456541222) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731940491) (lf 10939531331) (lf 891794097328144404) (lf 9731940491)) (node (lf 91277957943849737030778894) (lf 927820694518611984) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 119860928987282) (lf 1080983771027472474) (lf 119860928987282) (lf 119860928987282)) (node (lf 9298289549712696230074) (lf 1099000916973879352) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537312403) (lf 10939727912) (lf 945866977925742628) (lf 10537312403)) (node (lf 101717107859607) (lf 8855364982673246896156) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 666607518017028104) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 1044956066809110620) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663780156267462668) (lf 981891934036115520) (lf 7453313361573549899818) (lf 85837127663780156267462668)) (node (lf 2072765) (lf 131948912312360) (lf 2072765) (lf 2072765)) (node (lf 1908841) (lf 81370236092436) (lf 1908841) (lf 1908841)) (node (lf 3359031) (lf 6789203534629336137736) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9597689991) (lf 3342697) (lf 8117513225325939146764) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 783705503087001616) (lf 9003056050843736145988) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 1135009369001033786) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867123) (lf 1004423674323501094) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154239499) (lf 89619862126608) (lf 846767993437601828) (lf 3154239499)) (node (lf 32439284424723) (lf 1134986279256850448) (lf 32439284424723) (lf 32439284424723)) (node (lf 12544308438262509764628) (lf 1135020364117229646) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141304224719037) (lf 1004411581708681284) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12282159251) (lf 1080959579020197934) (lf 6789167522324991524902) (lf 12282159251)) (node (lf 12953526455) (lf 95663149137960) (lf 12953526455) (lf 12953526455)) (node (lf 942147) (lf 1004410478170505224) (lf 942147) (lf 942147)) (node (lf 3326217) (lf 6124949611188743929864) (lf 3326217) (lf 3326217))) (node (node (lf 8117288054694580748428) (lf 13691543648) (lf 8117450195821876772914) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 927837186387722286) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255266891) (lf 1004413777510744084) (lf 8255266891) (lf 8255266891)) (node (lf 3473729) (lf 7748479262460251439112) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 548883) (lf 3342667) (lf 1044909887589253128) (lf 548883)) (node (lf 1269911) (lf 119859854393428) (lf 882806689282687032) (lf 1269911)) (node (lf 1459212463387459588) (lf 864791189650931766) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449960527) (lf 105015708942372) (lf 7449960527) (lf 7449960527))) (node (node (lf 1122439) (lf 3539321) (lf 8117315071340380995604) (lf 1122439)) (node (lf 10920940896786378424328) (lf 819734302790434832) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 131405532717255) (lf 105559559422016) (lf 131405532717255) (lf 131405532717255)) (node (lf 66528440393833) (lf 1044957720505810986) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 2214731785) (lf 107212853395484) (lf 97863783039012) (lf 2214731785)) (node (lf 16443220147) (lf 819740899725983772) (lf 16443220147) (lf 16443220147)) (node (lf 9224371956933029675210) (lf 138546787582036) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 1004413780866187334) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 112162669617210) (lf 9002839861568947552294) (lf 3959660571)) (node (lf 9224227824150619963546) (lf 105558888153128) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 105012755988492) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 8559955857719852957704) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 945832893064970252) (lf 7158066364012550996100)) (node (lf 1319069) (lf 119859854442586) (lf 8117450201319434911804) (lf 1319069)) (node (lf 15503777927) (lf 1080963973644025910) (lf 15503777927) (lf 15503777927)) (node (lf 62129856946281) (lf 120959097602084) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13624270987) (lf 89620667195420) (lf 9002839851673342902292) (lf 13624270987)) (node (lf 1548459) (lf 864770301345923088) (lf 1548459) (lf 1548459)) (node (lf 1728595) (lf 113263388852302) (lf 1728595) (lf 1728595)) (node (lf 8255332411) (lf 882810542673657912) (lf 8255332411) (lf 8255332411))) (node (node (lf 14161191059) (lf 13691543592) (lf 103361341259812) (lf 14161191059)) (node (lf 31339772698647) (lf 927853683893977116) (lf 31339772698647) (lf 31339772698647)) (node (lf 12839492374438441861204) (lf 105014501302310) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8658067521) (lf 1098989367538212938) (lf 8658067521) (lf 8658067521))) (node (node (lf 18143888187405) (lf 1135014320964337722) (lf 9002956955159259398182) (lf 18143888187405)) (node (lf 12685107357) (lf 1080977167783411752) (lf 12685107357) (lf 12685107357)) (node (lf 6912794663) (lf 945860934504169484) (lf 6912794663) (lf 6912794663)) (node (lf 3309867) (lf 6789149491433807593480) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 8117396131735627300876) (lf 13221601413)) (node (lf 10773348921001831055364) (lf 702640709391581200) (lf 9002902928456405270596) (lf 10773348921001831055364)) (node (lf 58829174300683) (lf 1080976073238118458) (lf 58829174300683) (lf 58829174300683)) (node (lf 7718199347) (lf 1004403883113906214) (lf 7718199347) (lf 7718199347))) (node (node (lf 9731940485) (lf 107212047712272) (lf 8117513229723985657876) (lf 9731940485)) (node (lf 11745419407) (lf 981863889644453904) (lf 11745419407) (lf 11745419407)) (node (lf 51132995625029) (lf 138552156323936) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926889558125) (lf 1004411581171810364) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1286293) (lf 819750800632234030) (lf 1098989367538040868) (lf 1286293)) (node (lf 7010591510958326464662) (lf 1080949679992766492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778319) (lf 122604673597448) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 1098999263142862940) (lf 3252619) (lf 3252619))) (node (node (lf 103914386186381) (lf 105564055994432) (lf 7231970447087142141994) (lf 103914386186381)) (node (lf 532543) (lf 1135039055815114792) (lf 532543) (lf 532543)) (node (lf 108807751488355205487820840) (lf 860280997248581652) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277113) (lf 9002812823478508863496) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11208351879) (lf 3260781) (lf 1044912086612508684) (lf 11208351879)) (node (lf 819750800901554310) (lf 112159850037264) (lf 9002956972751445442630) (lf 819750800901554310)) (node (lf 8634058123378647646346) (lf 112163071623232) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 112434676557187077582389332) (lf 105014501408806) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956875) (lf 107212048367632) (lf 990883183660941348) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 819740897712603164) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12617996332616565440534) (lf 113257751511118) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1153060609606975676) (lf 945863686705791044) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1237141) (lf 837769597188259894) (lf 8117333095634495160358) (lf 1237141)) (node (lf 1531963) (lf 112162400288808) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 1004413776705437704) (lf 1990885) (lf 1990885)) (node (lf 3260685) (lf 7231754255613330292744) (lf 3260685) (lf 3260685))) (node (node (lf 8117414157133615890572) (lf 131955087138928) (lf 9002920932959310135346) (lf 8117414157133615890572)) (node (lf 141300197728441) (lf 1080959575597416494) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040943787) (lf 1004423673115541524) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 9002857859474782650376) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 6789068428839538032652) (lf 1204357)) (node (lf 1237135) (lf 131948912214083) (lf 8560181064089500958776) (lf 1237135)) (node (lf 15369609413) (lf 927853685638807606) (lf 15369609413) (lf 15369609413)) (node (lf 7449731119) (lf 122608163455012) (lf 7449731119) (lf 7449731119))) (node (node (lf 1138699) (lf 3391869) (lf 6789167512429386874900) (lf 1138699)) (node (lf 10994520702000933650442) (lf 7084387473004291375120) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 999912930287337614) (lf 8855419045659984740416) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528306077753) (lf 1099000916034355242) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10805715085) (lf 107212853477404) (lf 909828284765110308) (lf 10805715085)) (node (lf 16443187349) (lf 7600896313666168111132) (lf 16443187349) (lf 16443187349)) (node (lf 9224371956382669815962) (lf 8053850198) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056431) (lf 1044943972181205062) (lf 2056431) (lf 2056431))) (node (node (lf 10537361547) (lf 102265520816186) (lf 8117414160427787976742) (lf 10537361547)) (node (lf 68723839311931) (lf 105561169854504) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693605) (lf 1004393985764278284) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 765686706262540296) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 6567788564747913576460) (lf 2483101701)) (node (lf 1581217) (lf 131952334995552) (lf 8560181066288524214332) (lf 1581217)) (node (lf 13356277897) (lf 1135007169977974838) (lf 13356277897) (lf 13356277897)) (node (lf 8657969261) (lf 127550328922148) (lf 8657969261) (lf 8657969261))) (node (node (lf 7453250302387237781643) (lf 95668450910254) (lf 8560136008302017871892) (lf 7453250302387237781643)) (node (lf 1433647) (lf 981896878617214992) (lf 1433647) (lf 1433647)) (node (lf 63228026216531) (lf 13690994772) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980599019) (lf 945860937456959544) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 10939449384) (lf 945863679390810148) (lf 14161240211)) (node (lf 65424633258023) (lf 112160655802396) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103053766813) (lf 122609640030271) (lf 139103053766813) (lf 139103053766813)) (node (lf 8657969249) (lf 1044950575089516626) (lf 8657969249) (lf 8657969249))) (node (node (lf 33537050976269) (lf 927848738507571264) (lf 1044926380263669798) (lf 33537050976269)) (node (lf 139100906021021) (lf 6443139112) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257863) (lf 1044957718492545036) (lf 15638257863) (lf 15638257863)) (node (lf 3457327) (lf 8560036922513145774088) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 8117414146134136815628) (lf 1006706695)) (node (lf 25841275035655) (lf 7600761199080276983824) (lf 9002920942854914785348) (lf 25841275035655)) (node (lf 12175328519691862294538) (lf 8855364999165921312826) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16443662515) (lf 1004410480183771174) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246853) (lf 864780748316999696) (lf 990873289130475540) (lf 10537246853)) (node (lf 1581231) (lf 1134986279256752144) (lf 1581231) (lf 1581231)) (node (lf 46734814781461) (lf 981897974504915022) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329366077) (lf 1044940129527726140) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838659603) (lf 112161864310830) (lf 1098993765584617508) (lf 5838659603)) (node (lf 9076653868811560468630) (lf 981870487116922908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12987084341976450695200) (lf 1004400582565707784) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3318163) (lf 1099005865245966440) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682645) (lf 113263388508227) (lf 846770195682263082) (lf 121506840682645)) (node (lf 1581247) (lf 837765196256067630) (lf 1581247) (lf 1581247)) (node (lf 16175145191) (lf 1004403881905946644) (lf 16175145191) (lf 16175145191)) (node (lf 3522875) (lf 7748461248061741924360) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3457393) (lf 882786895388770324) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 981863889644093456) (lf 9002956974950468698186) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 112163071918144) (lf 121509793849485) (lf 121509793849485)) (node (lf 16980549875) (lf 1099000915765919782) (lf 16980549875) (lf 16980549875))) (node (node (lf 11745222795) (lf 85766403588124) (lf 828755793682972708) (lf 11745222795)) (node (lf 16308953267) (lf 927827290380107804) (lf 16308953267) (lf 16308953267)) (node (lf 51133398278219) (lf 6443155540) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609204125884) (lf 990899676537126980) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10805747849) (lf 100066497560630) (lf 6936777503711955402790) (lf 10805747849)) (node (lf 32439015923739) (lf 1080963973643681832) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990887) (lf 990866691188293640) (lf 1990887) (lf 1990887)) (node (lf 3457297) (lf 8117197971152999383048) (lf 3457297) (lf 3457297))) (node (node (lf 778273) (lf 113262784577614) (lf 7305757431078695960632) (lf 778273)) (node (lf 9445602264933595545760) (lf 1080959575597514798) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1126030764498567338) (lf 81371108990996) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3293509) (lf 8117450172732132589576) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90117) (lf 3293511) (lf 9002920909869565952008) (lf 90117)) (node (lf 778263) (lf 1080977167783411747) (lf 846777892263657528) (lf 778263)) (node (lf 680003) (lf 837769591886659638) (lf 680003) (lf 680003)) (node (lf 1639378441600868458) (lf 105014500835364) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9740061023700435124228) (lf 3309941) (lf 1044916484390027284) (lf 9740061023700435124228)) (node (lf 57728185999399) (lf 918829991159250960) (lf 1044956067077619804) (lf 57728185999399)) (node (lf 120960038027404) (lf 8855365002464456196160) (lf 120960038027404) (lf 120960038027404)) (node (lf 8121147447) (lf 882798991828877354) (lf 8121147447) (lf 8121147447))) (node (node (lf 7600842263877932630150) (lf 864780749122306076) (lf 990885382684229668) (lf 7600842263877932630150)) (node (lf 133602945163411) (lf 85769960357916) (lf 133602945163411) (lf 133602945163411)) (node (lf 104576584825608357357895706) (lf 119854821228628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007727) (lf 107764958199876) (lf 1007727) (lf 1007727))) (node (node (lf 1515669) (lf 1080963977066709046) (lf 9002812839971183280166) (lf 1515669)) (node (lf 103916399648923) (lf 102261024309288) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925283) (lf 74774039224328) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 6789068426640514777096) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335431) (lf 3227987) (lf 8559955859918876213260) (lf 1335431)) (node (lf 8191210140627507527822) (lf 119859854393430) (lf 8560280143281303289912) (lf 8191210140627507527822)) (node (lf 56630687883271) (lf 927841584568451126) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943823) (lf 122608834625572) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033385995) (lf 3359103) (lf 6936804515414115024916) (lf 5033385995)) (node (lf 11745452171) (lf 918839886764048400) (lf 11745452171) (lf 11745452171)) (node (lf 6510206993) (lf 9298239982621621616704) (lf 6510206993) (lf 6510206993)) (node (lf 13872496543863466164280) (lf 1004411580500721714) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5570207763) (lf 1135014318951071772) (lf 1098979471933243428) (lf 5570207763)) (node (lf 134152768077972) (lf 918839887569354780) (lf 134152768077972) (lf 134152768077972)) (node (lf 68725718605909) (lf 9298239996915272777818) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958111) (lf 1099000917913403462) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 981891933633462330) (lf 7748515307749944885286) (lf 12550627467)) (node (lf 1423205656064114716) (lf 13690994728) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15638241477) (lf 882810539720867852) (lf 15638241477) (lf 15638241477)) (node (lf 3326245) (lf 909801896485879816) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483200005) (lf 3244381) (lf 6789167508031340363788) (lf 2483200005)) (node (lf 417827) (lf 138546787385411) (lf 8560280145480326545468) (lf 417827)) (node (lf 1613961) (lf 864793389479493690) (lf 1613961) (lf 1613961)) (node (lf 1990771) (lf 134153237332004) (lf 1990771) (lf 1990771))) (node (node (lf 1206973497100812292) (lf 13086916643) (lf 882786898073387028) (lf 1206973497100812292)) (node (lf 11142328850567594852390) (lf 927820693713305616) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102158438020456222074355730) (lf 13690994774) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846250203) (lf 105015709368376) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182981046450943836164) (lf 131948911853603) (lf 990900775847247908) (lf 10182981046450943836164)) (node (lf 101717107957927) (lf 927827290917290012) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135028616763637916) (lf 630578720997998600) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 17248952513) (lf 122609640243282) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127537679366701088780) (lf 105558888177728) (lf 9002812842170206535722) (lf 85837127537679366701088780)) (node (lf 16980123837) (lf 131948912230440) (lf 16980123837) (lf 16980123837)) (node (lf 16577781927) (lf 1098955282677751820) (lf 16577781927) (lf 16577781927)) (node (lf 3277107) (lf 7231889363602151653384) (lf 3277107) (lf 3277107)))) (node (node (node (lf 4764917767) (lf 3178857) (lf 9002893890470824935436) (lf 4764917767)) (node (lf 56628003266567) (lf 8855139796094808195088) (lf 8560280149878373056580) (lf 56628003266567)) (node (lf 129207314784459) (lf 102261024538682) (lf 129207314784459) (lf 129207314784459)) (node (lf 16309182643) (lf 945860936248999974) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973579) (lf 107212048072720) (lf 765703198936973348) (lf 1140973579)) (node (lf 1974417) (lf 8855419019271705673744) (lf 1974417) (lf 1974417)) (node (lf 64327135043605) (lf 981897974504931406) (lf 64327135043605) (lf 64327135043605)) (node (lf 139105067245789) (lf 1098983325056270396) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1237139) (lf 981891932828155950) (lf 1099005860212703268) (lf 1237139)) (node (lf 66524816023593) (lf 9298239962830412316700) (lf 66524816023593) (lf 66524816023593)) (node (lf 942183) (lf 882780298319224840) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 134155384815724) (lf 3211529) (lf 3211529))) (node (node (lf 121508719730837) (lf 13691805782) (lf 9003056036550084984874) (lf 121508719730837)) (node (lf 70922862567481) (lf 112161863663662) (lf 70922862567481) (lf 70922862567481)) (node (lf 7315742763) (lf 891794096455729172) (lf 7315742763) (lf 7315742763)) (node (lf 3375425) (lf 7231970428395444469768) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 90119) (lf 3244363) (lf 8560280116893024223240) (lf 90119)) (node (lf 1319055) (lf 1135020368882270286) (lf 7748515317645549535288) (lf 1319055)) (node (lf 1728707) (lf 9297996782744185028662) (lf 1728707) (lf 1728707)) (node (lf 7584211047) (lf 122606955348004) (lf 7584211047) (lf 7584211047))) (node (node (lf 1188972292932182022) (lf 3424633) (lf 6936723450620822208532) (lf 1188972292932182022)) (node (lf 57727112224777) (lf 7084369458605781860368) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302214727) (lf 1080969471202066496) (lf 5302214727) (lf 5302214727)) (node (lf 16577880247) (lf 1004418177033715754) (lf 16577880247) (lf 16577880247))) (node (node (lf 18143082815497) (lf 927831143905607708) (lf 846774590507466788) (lf 18143082815497)) (node (lf 12416606357) (lf 6863008536317934354460) (lf 12416606357) (lf 12416606357)) (node (lf 121510733373595) (lf 138546787385428) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138689183988937637950) (lf 1098986069003329604) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1515657) (lf 1135014320695902262) (lf 8117396146029278461990) (lf 1515657)) (node (lf 7010609527555859234970) (lf 112163071459368) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1876069) (lf 1099000913752653832) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 7453151213295266594824) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3424597) (lf 846753699786424332) (lf 1597579)) (node (lf 4362346513) (lf 138549404860502) (lf 9003056044246666379320) (lf 4362346513)) (node (lf 12027736550504384708614) (lf 100063611879478) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040714415) (lf 115461539381284) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476770955) (lf 3506559) (lf 8117396136133673811988) (lf 11476770955)) (node (lf 15771984011) (lf 8043645186436697161744) (lf 15771984011) (lf 15771984011)) (node (lf 184724396556304) (lf 981897982155374670) (lf 184724396556304) (lf 184724396556304)) (node (lf 8389615707) (lf 1098983324385181746) (lf 8389615707) (lf 8389615707))) (node (node (lf 10134659219) (lf 107214866432040) (lf 945859281344233508) (lf 10134659219)) (node (lf 31339772796967) (lf 864776896805077020) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555767837) (lf 1135039055815180400) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067577) (lf 1044957722653294666) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 1080971125435793466) (lf 9002893904764476096550) (lf 1286173)) (node (lf 106115557187741) (lf 113255335444520) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047274567) (lf 891789698409218060) (lf 7047274567) (lf 7047274567)) (node (lf 3162411) (lf 74774038741000) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3408225) (lf 6936804511016068513804) (lf 10000343173)) (node (lf 1315073083908046852) (lf 1135039058432458864) (lf 9003056046445689634876) (lf 1315073083908046852)) (node (lf 1663051) (lf 927853685907243066) (lf 1663051) (lf 1663051)) (node (lf 7986896947) (lf 860285396503117862) (lf 7986896947) (lf 7986896947))) (node (node (lf 112709673787531) (lf 734172510832263184) (lf 9002902902068126203924) (lf 112709673787531)) (node (lf 11745452199) (lf 8855364976076177129488) (lf 11745452199) (lf 11745452199)) (node (lf 133055068520594) (lf 1135026966556016730) (lf 133055068520594) (lf 133055068520594)) (node (lf 2072701) (lf 882810542942093372) (lf 2072701) (lf 2072701))) (node (node (lf 1220755) (lf 138549404860456) (lf 990902974870536228) (lf 1220755)) (node (lf 135802102669479) (lf 9298086840443081441308) (lf 135802102669479) (lf 135802102669479)) (node (lf 794719) (lf 1004384089891045384) (lf 794719) (lf 794719)) (node (lf 3195139) (lf 1044957723861254236) (lf 3195139) (lf 3195139))) (node (node (lf 85837127663781805736230924) (lf 105564055797824) (lf 8117396148228301717546) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 8053850152) (lf 16980091037) (lf 16980091037)) (node (lf 66527500754985) (lf 122605478903828) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424567) (lf 6936777487219280986120) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10134560903) (lf 3178861) (lf 8560235083095773691916) (lf 10134560903)) (node (lf 100617059360903) (lf 819734300642836496) (lf 1098986069003436100) (lf 100617059360903)) (node (lf 8634058124478226456770) (lf 9298239979323086733370) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 66528306159701) (lf 1044940128051331110) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5301723147) (lf 107212048171024) (lf 882796790993436708) (lf 5301723147)) (node (lf 63225878470707) (lf 1080943083460100112) (lf 63225878470707) (lf 63225878470707)) (node (lf 65426781003847) (lf 981897974907617358) (lf 65426781003847) (lf 65426781003847)) (node (lf 141304224522429) (lf 909834889686761540) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12282159239) (lf 95668451344430) (lf 6936741474914936373286) (lf 12282159239)) (node (lf 1515703) (lf 95663954444328) (lf 1515703) (lf 1515703)) (node (lf 106994141370981130044981282) (lf 891787499385962504) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 6272523563778688778248) (lf 3178765) (lf 3178765))) (node (node (lf 8117414157133615939732) (lf 13691805792) (lf 8560172053591711318066) (lf 8117414157133615939732)) (node (lf 11806492703664705601568) (lf 95663283666990) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8255266859) (lf 945860935041040404) (lf 8255266859) (lf 8255266859)) (node (lf 3506497) (lf 8117414143935113560072) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490127) (lf 9003056017858387312648) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 10939531348) (lf 9002893914660080746552) (lf 1269903)) (node (lf 1459221259480481796) (lf 864791190456238134) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7449960495) (lf 122607894986788) (lf 7449960495) (lf 7449960495))) (node (node (lf 9731907717) (lf 3187075) (lf 8560036929110215540756) (lf 9731907717)) (node (lf 1400875) (lf 819734303461523472) (lf 1400875) (lf 1400875)) (node (lf 113813078204559) (lf 1080969471202082880) (lf 113813078204559) (lf 113813078204559)) (node (lf 66528440393785) (lf 93465736896554) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10035172900632860393480) (lf 981874339434151964) (lf 1098976173398310948) (lf 10035172900632860393480)) (node (lf 16443138197) (lf 819740900531290140) (lf 16443138197) (lf 16443138197)) (node (lf 8191345281055680184474) (lf 119853210615894) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 1004418178912763974) (lf 2105567) (lf 2105567))) (node (node (lf 6107144219) (lf 112163273785402) (lf 7231970444888118886438) (lf 6107144219)) (node (lf 9224227823600260169882) (lf 981890277923356712) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 76972189581324) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 666607518889443336) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3424599) (lf 990868890009763852) (lf 1089541)) (node (lf 10805813393) (lf 1080983770423492698) (lf 8560172059089269456956) (lf 10805813393)) (node (lf 1035941177349128326) (lf 100063611977782) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211053) (lf 120952655151140) (lf 7584211053) (lf 7584211053))) (node (node (lf 11476885643) (lf 13086556195) (lf 7231970434992514236436) (lf 11476885643)) (node (lf 1400973) (lf 9298023783451228373008) (lf 1400973) (lf 1400973)) (node (lf 50033618231379) (lf 1135020369486250062) (lf 50033618231379) (lf 50033618231379)) (node (lf 8255266907) (lf 1004410481391730744) (lf 8255266907) (lf 8255266907))) (node (node (lf 12013723795) (lf 113262784528424) (lf 1098981670956531748) (lf 12013723795)) (node (lf 65424767508519) (lf 112160655704092) (lf 65424767508519) (lf 65424767508519)) (node (lf 12839492374438441861148) (lf 122607895044152) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8658034801) (lf 1099000918181838922) (lf 8658034801) (lf 8658034801))) (node (node (lf 33537319477269) (lf 112163072270400) (lf 8560280133385698639910) (lf 33537319477269)) (node (lf 16980091067) (lf 113257751363624) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563847118569510) (lf 1004418175020449804) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3326251) (lf 6936723444023752441864) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 8560117989505461846028) (lf 13221666949)) (node (lf 1315106069256880132) (lf 6862891436130552741904) (lf 7748542345840383574084) (lf 1315106069256880132)) (node (lf 12175328519692063694914) (lf 112162669264954) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577896691) (lf 860290894061338662) (lf 16577896691) (lf 16577896691))) (node (node (lf 10537279629) (lf 819744752043212816) (lf 8560235087493820203028) (lf 10537279629)) (node (lf 16040452263) (lf 79171280338960) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045651) (lf 131955086524528) (lf 64327672045651) (lf 64327672045651)) (node (lf 70926889558077) (lf 945860937725395004) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1220741) (lf 837765199141748782) (lf 990907372917112868) (lf 1220741)) (node (lf 9076653869361651925158) (lf 85769960718364) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827035) (lf 860278797419986952) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 1099000919389798492) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 107215269593152) (lf 7453331375972059414570) (lf 121506572230797)) (node (lf 516155) (lf 138546787581992) (lf 516155) (lf 516155)) (node (lf 13282160193960349040680) (lf 1004396185324437524) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359035) (lf 6936804508817045258248) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355835527) (lf 3309933) (lf 747678904554389524) (lf 13355835527)) (node (lf 1035927981531652258) (lf 927820693310341136) (lf 990900776921169990) (lf 1035927981531652258)) (node (lf 8634058124478159274122) (lf 112163071639616) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13724936103172250681444) (lf 122606687453222) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 9731956871) (lf 1134996725959720976) (lf 1044926379994693668) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 837755296490520604) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12618104422856248672278) (lf 1135020364117311566) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445872513900345000124) (lf 945863680263340100) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12416376969) (lf 864791194952532022) (lf 8560054953404329705510) (lf 12416376969)) (node (lf 33539064487979) (lf 927841584031383592) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876163) (lf 945860934235734024) (lf 1876163) (lf 1876163)) (node (lf 3293453) (lf 7305541231908302716936) (lf 3293453) (lf 3293453))) (node (node (lf 270363) (lf 13691805816) (lf 9003056040948131495986) (lf 270363)) (node (lf 12953526433) (lf 95665565368366) (lf 12953526433) (lf 12953526433)) (node (lf 16846250187) (lf 1044940126843371540) (lf 16846250187) (lf 16846250187)) (node (lf 3195205) (lf 7305793433487435923464) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 7231790286609372577804) (lf 1335429)) (node (lf 1564823) (lf 131954482479188) (lf 9002902921859335503928) (lf 1564823)) (node (lf 13758931077) (lf 112162400632886) (lf 13758931077) (lf 13758931077)) (node (lf 16175194347) (lf 107764957872164) (lf 16175194347) (lf 16175194347))) (node (node (lf 1812045835) (lf 3416479) (lf 6936741465019331723284) (lf 1812045835)) (node (lf 10994736881380318601250) (lf 918836588229115920) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1071978770998050958) (lf 1080969471202164800) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 70926621024313) (lf 1004403883919212594) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 720655664502898824) (lf 1080953531236483100) (lf 945857082320945188) (lf 720655664502898824)) (node (lf 16443220117) (lf 837755298235498524) (lf 16443220117) (lf 16443220117)) (node (lf 1810525) (lf 138546787385430) (lf 1810525) (lf 1810525)) (node (lf 2056415) (lf 1044957722384859206) (lf 2056415) (lf 2056415))) (node (node (lf 12550643867) (lf 107214866645050) (lf 8560136018197622521894) (lf 12550643867)) (node (lf 68723570860061) (lf 1135012667535654952) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 860285394758287372) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 801715503818375176) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 6789149493632830849036) (lf 4630585349)) (node (lf 1335331) (lf 131954482479200) (lf 891816087560699964) (lf 1335331)) (node (lf 1908935) (lf 918839889582620730) (lf 1908935) (lf 1908935)) (node (lf 13577380161132323242088) (lf 127558314950692) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1155085) (lf 100066497421366) (lf 846758101054357524) (lf 1155085)) (node (lf 25841409253391) (lf 112159850496016) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033618214931) (lf 131955086458964) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980599003) (lf 1004418177973239864) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 13086933032) (lf 990899676335603748) (lf 14161436819)) (node (lf 65424633258007) (lf 1080976071224852508) (lf 65424633258007) (lf 65424633258007)) (node (lf 139103053652125) (lf 120959097626716) (lf 139103053652125) (lf 139103053652125)) (node (lf 8657969217) (lf 1044950569250971730) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129237020685) (lf 105564055699520) (lf 9003056034351061729318) (lf 51129237020685)) (node (lf 1581245) (lf 131948912214056) (lf 1581245) (lf 1581245)) (node (lf 15638257831) (lf 105012756578316) (lf 15638257831) (lf 15638257831)) (node (lf 3506479) (lf 747672312182259720) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1543577607) (lf 3260771) (lf 8560136003903971360780) (lf 1543577607)) (node (lf 56628003282983) (lf 702640712344371216) (lf 8117513256112264724548) (lf 56628003282983)) (node (lf 99740291233317385788735498) (lf 9298086856935755857978) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577880275) (lf 891817740720455718) (lf 16577880275) (lf 16577880275))) (node (node (lf 13758472325) (lf 878307490117713936) (lf 9003001981259928535060) (lf 13758472325)) (node (lf 1433745) (lf 79171280355344) (lf 1433745) (lf 1433745)) (node (lf 64327135158293) (lf 113256140800078) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329235005) (lf 1044938474623066172) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3691175943) (lf 112163273687086) (lf 1044956066809085988) (lf 3691175943)) (node (lf 1515577) (lf 9298140883638609985564) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 860288693024784392) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 1099005860212703327) (lf 3326211) (lf 3326211))) (node (node (lf 103914654638221) (lf 113263389466702) (lf 7453367404769078444074) (lf 103914654638221)) (node (lf 1564859) (lf 918839888777314350) (lf 1564859) (lf 1564859)) (node (lf 16175145189) (lf 860290892853379092) (lf 16175145189) (lf 16175145189)) (node (lf 3244349) (lf 8117396129536604045320) (lf 3244349) (lf 3244349)))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 891794094777729044) (lf 7305658333200028598407)) (node (lf 31338833174565) (lf 79171279978512) (lf 9003002010946742485066) (lf 31338833174565)) (node (lf 121509793800333) (lf 1135019269169315904) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980549861) (lf 860288695306485802) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706443) (lf 783715955829489692) (lf 846770192460890148) (lf 13892706443)) (node (lf 12550824083) (lf 85767544438812) (lf 12550824083) (lf 12550824083)) (node (lf 51133398278171) (lf 131948912230484) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056891) (lf 1004423676336767044) (lf 1056891) (lf 1056891))) (node (node (lf 12416458901) (lf 107214598209590) (lf 7231925408891845099558) (lf 12416458901)) (node (lf 67623924949035) (lf 1135007169977434152) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892547) (lf 1004423672310235144) (lf 1892547) (lf 1892547)) (node (lf 3490065) (lf 8559919828922833928200) (lf 3490065) (lf 3490065))) (node (node (lf 221207) (lf 113262784593998) (lf 7453331383668640809016) (lf 221207)) (node (lf 1597507) (lf 95665565466670) (lf 1597507) (lf 1597507)) (node (lf 68727060930667) (lf 122605479493652) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342661) (lf 8560172030501967134728) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3342663) (lf 8117513223126915891208) (lf 155653)) (node (lf 86441664369572614215221262) (lf 1080977171206242382) (lf 9002857885863061717048) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 837769592691966006) (lf 1614019) (lf 1614019)) (node (lf 1639378441399517284) (lf 122606686879780) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1188959098322862084) (lf 3342709) (lf 81371108507668) (lf 1188959098322862084)) (node (lf 57727112241161) (lf 783705505637187600) (lf 9003056064037875679324) (lf 57727112241161)) (node (lf 990904631520952460) (lf 927847084408291392) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986896951) (lf 1004410480452206634) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187857) (lf 878307490923020316) (lf 1044928579017981988) (lf 1187857)) (node (lf 133603213598867) (lf 1134992876326158364) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439179) (lf 1135026961187029076) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007711) (lf 107759388057668) (lf 1007711) (lf 1007711))) (node (node (lf 12416458889) (lf 1080971125167358006) (lf 6936804525309719674918) (lf 12416458889)) (node (lf 102816351084699) (lf 1080966172666970152) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 122604674187272) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 6936642379230459625480) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597575) (lf 3277139) (lf 9002677717688710758412) (lf 1597575)) (node (lf 2214830097) (lf 10939531350) (lf 990893080339775544) (lf 2214830097)) (node (lf 12027736550504854511682) (lf 927841586850152502) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943791) (lf 111063492804644) (lf 16040943791) (lf 16040943791))) (node (node (lf 5033517067) (lf 3383707) (lf 7231952420594004721684) (lf 5033517067)) (node (lf 15772016811) (lf 7600923328666862616592) (lf 15772016811) (lf 15772016811)) (node (lf 7583948817) (lf 1135012667536113728) (lf 7583948817) (lf 7583948817)) (node (lf 13872528070710259417144) (lf 1004423675128807474) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3422740499) (lf 95668450738216) (lf 882808885621522468) (lf 3422740499)) (node (lf 134153036513428) (lf 7600923335263932383260) (lf 134153036513428) (lf 134153036513428)) (node (lf 51133398294557) (lf 131949449314400) (lf 51133398294557) (lf 51133398294557)) (node (lf 1958079) (lf 1004418179181199434) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 102265520914490) (lf 8117450189224807006246) (lf 14698111115)) (node (lf 1423205656265465884) (lf 131955086458920) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16443547845) (lf 882782499154460684) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 945830694041714696) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630683653) (lf 3277149) (lf 8560054939110678544396) (lf 4630683653)) (node (lf 1368227) (lf 138551552344160) (lf 990895279363031100) (lf 1368227)) (node (lf 15637979273) (lf 8855301948771138011194) (lf 15637979273) (lf 15637979273)) (node (lf 7852679251) (lf 134148203995172) (lf 7852679251) (lf 7852679251))) (node (node (lf 1206980094170578948) (lf 10939433027) (lf 9002893894868871446548) (lf 1206980094170578948)) (node (lf 11142328850567594852366) (lf 927820693847523344) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 133605361344659) (lf 131955086458966) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846250171) (lf 101162318291000) (lf 16846250171) (lf 16846250171))) (node (node (lf 1243039678052057092) (lf 131952334995496) (lf 1044943972181000228) (lf 1243039678052057092)) (node (lf 101717107957911) (lf 8043708243428550230044) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135028616763637916) (lf 1004379691844468744) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 141304157569216) (lf 1098993770618060882) (lf 141304157569216) (lf 141304157569216))) (node (node (lf 85837127663781805736280084) (lf 107215269314624) (lf 6936804527508742930474) (lf 85837127663781805736280084)) (node (lf 139101174472861) (lf 119853210615848) (lf 139101174472861) (lf 139101174472861)) (node (lf 15503777959) (lf 1099000914021089292) (lf 15503777959) (lf 15503777959)) (node (lf 3309875) (lf 8117333079141820743688) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4765048839) (lf 3211625) (lf 891789699281633292) (lf 4765048839)) (node (lf 56628540137479) (lf 702640714760290320) (lf 9003002007648207601732) (lf 56628540137479)) (node (lf 120410282221707) (lf 1080966172667281466) (lf 120410282221707) (lf 120410282221707)) (node (lf 9224480056519836713138) (lf 1004418176765280294) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154255887) (lf 107212048089104) (lf 801731996492808228) (lf 3154255887)) (node (lf 131954281660560) (lf 9298140877041540218896) (lf 131954281660560) (lf 131954281660560)) (node (lf 12544308438262509879364) (lf 113256140816462) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139105067245757) (lf 891820491177246788) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1237127) (lf 95668451147822) (lf 134148204101668) (lf 1237127)) (node (lf 1405158271937331240) (lf 1134992876326813724) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 843811) (lf 882810539452432392) (lf 843811) (lf 843811)) (node (lf 3227913) (lf 5460866824533992112136) (lf 3227913) (lf 3227913))) (node (node (lf 121508719730829) (lf 119860458971226) (lf 9002839868166017318962) (lf 121508719730829)) (node (lf 11806208975238779568160) (lf 112161863761966) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449960523) (lf 1004411578487455764) (lf 7449960523) (lf 7449960523)) (node (lf 3408193) (lf 7305757404690416893960) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155655) (lf 3260747) (lf 990866692060708872) (lf 155655)) (node (lf 1564833) (lf 13086933076) (lf 8117450199120411656248) (lf 1564833)) (node (lf 1613893) (lf 918839889314185270) (lf 1613893) (lf 1613893)) (node (lf 7584211023) (lf 105015306240036) (lf 7584211023) (lf 7584211023))) (node (node (lf 1188972292932182020) (lf 3449251) (lf 7231871355800711905300) (lf 1188972292932182020)) (node (lf 57728185999369) (lf 918834389205827600) (lf 57728185999369) (lf 57728185999369)) (node (lf 61028197556295) (lf 105561170018368) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781943) (lf 1004423674591936554) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140957193) (lf 89620667334684) (lf 882803388063301668) (lf 1140957193)) (node (lf 16443187379) (lf 7084369465202851627036) (lf 16443187379) (lf 16443187379)) (node (lf 120410684874907) (lf 131949449314388) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 1099000917779185732) (lf 2105595) (lf 2105595))) (node (node (lf 828750302433935496) (lf 864793393975787578) (lf 8560118003799113007142) (lf 828750302433935496)) (node (lf 9224227824150620029098) (lf 927847081589604392) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315726437) (lf 860268902083624972) (lf 7315726437) (lf 7315726437)) (node (lf 3440925) (lf 7748299118475156291592) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3490133) (lf 882782497342259212) (lf 1335443)) (node (lf 6509830161) (lf 138551552344150) (lf 1098979471933669432) (lf 6509830161)) (node (lf 15503843527) (lf 100062001283126) (lf 15503843527) (lf 15503843527)) (node (lf 8855513644349823500462) (lf 115455096930340) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624254603) (lf 3539327) (lf 8560117993903508357140) (lf 13624254603)) (node (lf 102816082649227) (lf 864770299735310352) (lf 102816082649227) (lf 102816082649227)) (node (lf 184725470298128) (lf 113263388655694) (lf 184725470298128) (lf 184725470298128)) (node (lf 8389615675) (lf 1099000916571226162) (lf 8389615675) (lf 8389615675))) (node (node (lf 10403094675) (lf 105564055535656) (lf 990895278289027108) (lf 10403094675)) (node (lf 31339772796951) (lf 8855301932278463594524) (lf 31339772796951) (lf 31339772796951)) (node (lf 68725987057693) (lf 122605479125012) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658067569) (lf 111057922941002) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537051025429) (lf 102265521111098) (lf 909818391442309158) (lf 33537051025429)) (node (lf 139101174472891) (lf 981897974504865832) (lf 139101174472891) (lf 139101174472891)) (node (lf 7047274535) (lf 1004411577950584844) (lf 7047274535) (lf 7047274535)) (node (lf 3244331) (lf 1098953083654012936) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 7231952416195958210572) (lf 13221568645)) (node (lf 1315106069458231330) (lf 1135039060579942512) (lf 7748524331441874059332) (lf 1315106069458231330)) (node (lf 58829979639883) (lf 112162668970042) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255332435) (lf 1004400584578973734) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537246859) (lf 878287698908119056) (lf 7748542319452104507412) (lf 10537246859)) (node (lf 11745452175) (lf 927820696129224720) (lf 11745452175) (lf 11745452175)) (node (lf 1089990970752647314) (lf 131955086458976) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727732084845) (lf 882808887433527356) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537312403) (lf 138546787147816) (lf 1044946171204288548) (lf 10537312403)) (node (lf 100617327796375) (lf 981870486714220572) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 105012487553032) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 120953527591004) (lf 3219847) (lf 3219847))) (node (node (lf 86322065875085) (lf 107215269396544) (lf 8560118005998136262698) (lf 86322065875085)) (node (lf 16980091037) (lf 138546787385384) (lf 16980091037) (lf 16980091037)) (node (lf 66528037642281) (lf 860278798225293332) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506487) (lf 7231925392399170682888) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208302727) (lf 3195245) (lf 9002956940865608237068) (lf 11208302727)) (node (lf 127005875364007) (lf 837748699420753936) (lf 9002920943954426413126) (lf 127005875364007)) (node (lf 8043708269824413548682) (lf 1135009369001230394) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 68727597867109) (lf 1044926379995160614) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 3154239495) (lf 1080953530431176720) (lf 909818389160312868) (lf 3154239495)) (node (lf 11289668611578869858322) (lf 9298239956233342550032) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 47834326425623) (lf 8855419053356566134862) (lf 47834326425623) (lf 47834326425623)) (node (lf 139104664395965) (lf 909834883244310596) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10134659209) (lf 1135002774548742190) (lf 7231889380094826070054) (lf 10134659209)) (node (lf 12953526455) (lf 837769590141796392) (lf 12953526455) (lf 12953526455)) (node (lf 1892581) (lf 1004411577682149384) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 6789032397843495747592) (lf 3195149) (lf 3195149))) (node (node (lf 8117414157133615939724) (lf 131955086876784) (lf 9002893911361545863218) (lf 8117414157133615939724)) (node (lf 11806492703664705568800) (lf 981880382318870574) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7181262891) (lf 1004418175557320724) (lf 7181262891) (lf 7181262891)) (node (lf 3522881) (lf 8560136001704948105224) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 666609713080860684) (lf 1106053)) (node (lf 1564827) (lf 13087014996) (lf 7748524324844804292664) (lf 1564827)) (node (lf 11953940565910645915652) (lf 8855301946572114755638) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927759) (lf 105015977410596) (lf 7449927759) (lf 7449927759))) (node (node (lf 1122437) (lf 3219847) (lf 747678909252026388) (lf 1122437)) (node (lf 32438747488267) (lf 819734305072136208) (lf 32438747488267) (lf 32438747488267)) (node (lf 131405532717199) (lf 1135012667535835200) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528440295481) (lf 122606955888682) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 9731956877) (lf 981891931620196380) (lf 846777889042399268) (lf 9731956877)) (node (lf 12685090965) (lf 819740902141902876) (lf 12685090965) (lf 12685090965)) (node (lf 9224371956933029675162) (lf 1080983764853276758) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105535) (lf 990900776048754758) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 927843788759089210) (lf 7305757421183091310630) (lf 6107389979)) (node (lf 1548349) (lf 105559559241768) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 122604942032908) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 9002677715489687502856) (lf 3440927) (lf 3440927)))) (node (node (node (lf 872488965) (lf 3490135) (lf 1044912086343516172) (lf 872488965)) (node (lf 12953329821) (lf 1135026963804553306) (lf 882808888305942588) (lf 12953329821)) (node (lf 1630405) (lf 1135007169977778230) (lf 1630405) (lf 1630405)) (node (lf 70926084186217) (lf 122610311200804) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 13624369291) (lf 10939293736) (lf 7305757411287486660628) (lf 13624369291)) (node (lf 1548429) (lf 927853683088670736) (lf 1548429) (lf 1548429)) (node (lf 63227757764691) (lf 13690912852) (lf 63227757764691) (lf 63227757764691)) (node (lf 8255135803) (lf 1004411580903374904) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 10939433000) (lf 891820483057057828) (lf 14161207443)) (node (lf 65424767508503) (lf 112160655720476) (lf 65424767508503) (lf 65424767508503)) (node (lf 139103053766861) (lf 107764958093380) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658034785) (lf 990907373118521426) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537319477261) (lf 112163273834560) (lf 990883184735125542) (lf 33537319477261)) (node (lf 12685107357) (lf 1135020364117164072) (lf 12685107357) (lf 12685107357)) (node (lf 16040927463) (lf 1004423672578670604) (lf 16040927463) (lf 16040927463)) (node (lf 3359023) (lf 7231871349203642138632) (lf 3359023) (lf 3359023)))) (node (node (node (lf 882786900221427845) (lf 3162467) (lf 828739304498331660) (lf 882786900221427845)) (node (lf 1368103) (lf 7084252365015470014480) (lf 8117477227315245695044) (lf 1368103)) (node (lf 12175256455500754599946) (lf 1135019268766662714) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846332147) (lf 882810541465698342) (lf 16846332147) (lf 16846332147))) (node (node (lf 112710479126669) (lf 837759150552727568) (lf 9002956945263654748180) (lf 112710479126669)) (node (lf 96218744414351) (lf 1080943082922999824) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995624981) (lf 1135039061183922288) (lf 51132995624981) (lf 51132995624981)) (node (lf 70926889492541) (lf 945859282216828988) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10537312389) (lf 864786796906020910) (lf 1044950569250865188) (lf 10537312389)) (node (lf 9076653869361651925142) (lf 1134992876326518812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 1004393985495842824) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 127550597431391) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730843) (lf 1135012670153392192) (lf 8117414162626811232298) (lf 121508719730843)) (node (lf 516151) (lf 6863008546213539004462) (lf 516151) (lf 516151)) (node (lf 13282196222757368004648) (lf 1004400583371014164) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3391803) (lf 7231952413996934955016) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208417415) (lf 3342701) (lf 828743699055018004) (lf 11208417415)) (node (lf 1035923583015338118) (lf 79170474672144) (lf 9003002008747719229510) (lf 1035923583015338118)) (node (lf 121509793849541) (lf 112163071721536) (lf 121509793849541) (lf 121509793849541)) (node (lf 13724918087124272316500) (lf 1098983323579875366) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745239183) (lf 1135014318145765392) (lf 91266713174052) (lf 11745239183)) (node (lf 12550856883) (lf 864776894657396764) (lf 12550856883) (lf 12550856883)) (node (lf 12618104422856248573974) (lf 1080977168320561230) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153060609606779068) (lf 1004418178778546244) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1237129) (lf 112162401181750) (lf 765703203366191142) (lf 1237129)) (node (lf 67624059232307) (lf 100061195714600) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876131) (lf 945830694914506760) (lf 1876131) (lf 1876131)) (node (lf 3326221) (lf 7453115184498247565320) (lf 3326221) (lf 3326221))) (node (node (lf 270359) (lf 138552156643452) (lf 1098976173398786098) (lf 270359)) (node (lf 17248559289) (lf 1135002771931168814) (lf 17248559289) (lf 17248559289)) (node (lf 16846250155) (lf 1044957719029415956) (lf 16846250155) (lf 16846250155)) (node (lf 3227973) (lf 7453367386077380771848) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 7305577262904345001996) (lf 1597573)) (node (lf 1826967) (lf 10939727956) (lf 8117477220718175928376) (lf 1826967)) (node (lf 1026932878448541828) (lf 1080976072969682998) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175194343) (lf 107758515421220) (lf 16175194343) (lf 16175194343))) (node (node (lf 2885787659) (lf 3441021) (lf 8560054943508725055508) (lf 2885787659)) (node (lf 10994736874783047434250) (lf 837748701971038224) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1071978770998018190) (lf 105561170116672) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13872528070710259515496) (lf 882810542271004722) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1204243) (lf 1080971123422527516) (lf 990893079265738788) (lf 1204243)) (node (lf 103366442500244) (lf 837755299040804892) (lf 103366442500244) (lf 103366442500244)) (node (lf 53332555817045) (lf 131949449314390) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056383) (lf 108858899685446) (lf 2056383) (lf 2056383))) (node (node (lf 14698127515) (lf 102265520832570) (lf 846767996659007526) (lf 14698127515)) (node (lf 68723839311901) (lf 113263388508200) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564517) (lf 860288693293219852) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 828737101985251336) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 6936723446222775697420) (lf 1409392645)) (node (lf 303139) (lf 10939727968) (lf 8117477222917199183932) (lf 303139)) (node (lf 1630345) (lf 7600923351756606799930) (lf 1630345) (lf 1630345)) (node (lf 16175194345) (lf 12818677796) (lf 16175194345) (lf 16175194345))) (node (node (lf 15944059559947) (lf 105564055560256) (lf 7748515297854340235284) (lf 15944059559947)) (node (lf 61026049810471) (lf 1080976070419546128) (lf 61026049810471) (lf 61026049810471)) (node (lf 102158438020456222141603906) (lf 13691191380) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980598971) (lf 1004423675531460664) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 119857706909736) (lf 1044942872669356068) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 112160655999004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138553297944780) (lf 127558314950719) (lf 138553297944780) (lf 138553297944780)) (node (lf 8657838145) (lf 1044957723190165586) (lf 8657838145) (lf 8657838145))) (node (node (lf 51131384569877) (lf 107215269298240) (lf 1098969576329019430) (lf 51131384569877)) (node (lf 12953559197) (lf 8053751848) (lf 12953559197) (lf 12953559197)) (node (lf 16040911047) (lf 76973062479884) (lf 16040911047) (lf 16040911047)) (node (lf 3522863) (lf 9002758780282980319240) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 9002857861673805905932) (lf 2617319431)) (node (lf 56628540153895) (lf 702640712478588944) (lf 8560235113882099269700) (lf 56628540153895)) (node (lf 120410416455883) (lf 102261024522298) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577880243) (lf 1004411579695415334) (lf 16577880243) (lf 16577880243))) (node (node (lf 13758603405) (lf 112161125957648) (lf 1044916484659019796) (lf 13758603405)) (node (lf 1974447) (lf 1080943082923016208) (lf 1974447) (lf 1974447)) (node (lf 64327672045637) (lf 1080977167783460942) (lf 64327672045637) (lf 64327672045637)) (node (lf 68726792364093) (lf 1044957721713770556) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838659591) (lf 95668451049518) (lf 120953527566372) (lf 5838659591)) (node (lf 35737953558569) (lf 1080949679992864796) (lf 35737953558569) (lf 35737953558569)) (node (lf 876645) (lf 1004403881100640264) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 1099005867393450088) (lf 3350935) (lf 3350935))) (node (node (lf 121506840682637) (lf 13690896419) (lf 8117450191423830261802) (lf 121506840682637)) (node (lf 1564855) (lf 864786791604420654) (lf 1564855) (lf 1564855)) (node (lf 131957033582820) (lf 882810540257738772) (lf 131957033582820) (lf 131957033582820)) (node (lf 3277117) (lf 8560117987306438590472) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1122313) (lf 3178869) (lf 909808493555646484) (lf 1122313)) (node (lf 22542605918217) (lf 1080943082922639376) (lf 8560280157574954451026) (lf 22542605918217)) (node (lf 120960038027460) (lf 927847081992372288) (lf 120960038027460) (lf 120960038027460)) (node (lf 138554908754148) (lf 1004403883382341674) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745222791) (lf 819744752848519196) (lf 882798990016725028) (lf 11745222791)) (node (lf 16308986035) (lf 981870486713860124) (lf 16308986035) (lf 16308986035)) (node (lf 67626206978123) (lf 138546787303508) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056887) (lf 1044942878508122180) (lf 1056887) (lf 1056887))) (node (node (lf 1319061) (lf 981884785264377910) (lf 7453286337776762372134) (lf 1319061)) (node (lf 67623924883483) (lf 864793387331960872) (lf 67623924883483) (lf 67623924883483)) (node (lf 1892515) (lf 1044909887320743944) (lf 1892515) (lf 1892515)) (node (lf 3178773) (lf 630578721870413832) (lf 3178773) (lf 3178773))) (node (node (lf 221199) (lf 981897981551394894) (lf 7748479288848530505784) (lf 221199)) (node (lf 565315) (lf 1135002771931267118) (lf 565315) (lf 565315)) (node (lf 13429788193594314408036) (lf 1098983322371915796) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162439) (lf 882780301003620360) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3162443) (lf 945830695786921992) (lf 286725)) (node (lf 1319067) (lf 113262784872526) (lf 7305793459875714990136) (lf 1319067)) (node (lf 1630403) (lf 8855274924974350483510) (lf 1630403) (lf 1630403)) (node (lf 1639378441600868452) (lf 105014769303588) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 9740061023700435124228) (lf 3252619) (lf 1098959680723779604) (lf 9740061023700435124228)) (node (lf 31338833158153) (lf 9297942718657935556624) (lf 1099005860212736104) (lf 31338833158153)) (node (lf 120960037978252) (lf 9298086860234290741312) (lf 120960037978252) (lf 120960037978252)) (node (lf 7986798647) (lf 1004411579963850794) (lf 7986798647) (lf 7986798647))) (node (node (lf 9346855575561) (lf 112161126055964) (lf 93465736462372) (lf 9346855575561)) (node (lf 8929061901273685835922) (lf 6862972507520915324956) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003542139091) (lf 131948912312404) (lf 138003542139091) (lf 138003542139091)) (node (lf 974959) (lf 122608700719172) (lf 974959) (lf 974959))) (node (node (lf 1319049) (lf 100066497855542) (lf 7231952430489609371686) (lf 1319049)) (node (lf 138001260109979) (lf 102262634922024) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 1098983321566609416) (lf 1990819) (lf 1990819)) (node (lf 3277079) (lf 7231790284410349322248) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3342675) (lf 747674506507878412) (lf 1204363)) (node (lf 4362346525) (lf 13087014998) (lf 9003002001051137835064) (lf 4362346525)) (node (lf 12027664488512300269574) (lf 100062001266742) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040911055) (lf 111057050353700) (lf 16040911055) (lf 16040911055))) (node (node (lf 9597722763) (lf 3408255) (lf 7305739396888977145876) (lf 9597722763)) (node (lf 12550758539) (lf 864770298930003984) (lf 12550758539) (lf 12550758539)) (node (lf 7584096273) (lf 113263388557390) (lf 7584096273) (lf 7584096273)) (node (lf 13872528070710125199416) (lf 1044957721042681906) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5570256915) (lf 100066497314856) (lf 891816085010481188) (lf 5570256915)) (node (lf 134153036562580) (lf 864776895999770652) (lf 134153036562580) (lf 134153036562580)) (node (lf 68725718605853) (lf 1135039055815114848) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 1004423676739420234) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 107214866743354) (lf 8560172046994641551398) (lf 14698373275)) (node (lf 12953559227) (lf 13691191336) (lf 12953559227) (lf 12953559227)) (node (lf 134155989721284) (lf 1004410478438940684) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326247) (lf 990866690986508296) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 6789203536828359393292) (lf 4630814725)) (node (lf 1400995) (lf 131952335061104) (lf 9003002003250161090620) (lf 1400995)) (node (lf 1908873) (lf 864793391090106426) (lf 1908873) (lf 1908873)) (node (lf 7852679219) (lf 134155384815652) (lf 7852679219) (lf 7852679219))) (node (node (lf 1206980094371930116) (lf 13087014947) (lf 7748524305053594992660) (lf 1206980094371930116)) (node (lf 11142328850567594819598) (lf 8043708236831480463376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133055538421954) (lf 119860458422362) (lf 133055538421954) (lf 133055538421954)) (node (lf 16846119099) (lf 122607895412792) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981046450943836164) (lf 131948912074792) (lf 1098987168514752548) (lf 10182981046450943836164)) (node (lf 135802102669491) (lf 927827291588378652) (lf 135802102669491) (lf 135802102669491)) (node (lf 138553297830044) (lf 860268901815189512) (lf 138553297830044) (lf 138553297830044)) (node (lf 3162371) (lf 1099000918718709842) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280076) (lf 981890282822516800) (lf 7231952432688632627242) (lf 85837127663781805736280076)) (node (lf 1548445) (lf 1080983764853276712) (lf 1548445) (lf 1548445)) (node (lf 9076870068535266164902) (lf 105013292859412) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326259) (lf 8560054936911655288840) (lf 3326259) (lf 3326259)))) (node (node (node (lf 79187223900077411688054791) (lf 3309929) (lf 9002920912068589207564) (lf 79187223900077411688054791)) (node (lf 88859811084653856798556166) (lf 9297861653864642740240) (lf 1044942872938086468) (lf 88859811084653856798556166)) (node (lf 129206375243915) (lf 102262635233338) (lf 129206375243915) (lf 129206375243915)) (node (lf 2007157) (lf 990896932522786854) (lf 2007157) (lf 2007157))) (node (node (lf 5301739535) (lf 981891930814890000) (lf 828753594659684388) (lf 5301739535)) (node (lf 1466419) (lf 79172891050000) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879316) (lf 1080977167783477326) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141304224719069) (lf 891820484734795844) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1499287) (lf 107214061436974) (lf 6567806593440074252326) (lf 1499287)) (node (lf 11511308769138242404392) (lf 864786790262095912) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 942187) (lf 882780300131205128) (lf 942187) (lf 942187)) (node (lf 3293449) (lf 630578717038575624) (lf 3293449) (lf 3293449))) (node (node (lf 6936696433977169445004) (lf 119860459233370) (lf 846774593728774194) (lf 6936696433977169445004)) (node (lf 11806492703664705601592) (lf 1080976072432812078) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449960491) (lf 909808494965243924) (lf 7449960491) (lf 7449960491)) (node (lf 3440961) (lf 7453331357280361742344) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155659) (lf 3293515) (lf 9003001974662858768392) (lf 155659)) (node (lf 1826977) (lf 119857706909780) (lf 8560172056890246201400) (lf 1826977)) (node (lf 1459221260487139394) (lf 7600923349557583544374) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7584210991) (lf 122607492284452) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731907719) (lf 3506553) (lf 7748380189865518874644) (lf 9731907719)) (node (lf 10920940896786378440740) (lf 819734302656217104) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 100949364644899552838074382) (lf 1135012667535818816) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 135805928259766) (lf 1044928579018416170) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 2214731789) (lf 107212853379100) (lf 1044932977064558628) (lf 2214731789)) (node (lf 12685041813) (lf 918834390011133980) (lf 12685041813) (lf 12685041813)) (node (lf 138003407855771) (lf 1135039055815114836) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105591) (lf 909835982755938374) (lf 2105591) (lf 2105591))) (node (node (lf 1269787) (lf 878307492936286266) (lf 828753598149492774) (lf 1269787)) (node (lf 9224227824150620029082) (lf 105558753935400) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852597349) (lf 1004384090159480844) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 8117233999950018412552) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3359063) (lf 891789696731217932) (lf 1597587)) (node (lf 6510092321) (lf 119857706958938) (lf 7748515319844572790844) (lf 6510092321)) (node (lf 13893165191) (lf 1080963973643943990) (lf 13893165191) (lf 13893165191)) (node (lf 1974385) (lf 122609640030244) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 89619861889040) (lf 828743702544842772) (lf 11476787339)) (node (lf 8633913991695749628042) (lf 8855301925681393827856) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1513271053890732048) (lf 1080977173957705806) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 8255332443) (lf 1004406083345154104) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013707411) (lf 105557613084712) (lf 1044938474622779428) (lf 12013707411)) (node (lf 65424767508531) (lf 864776898415689756) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718556701) (lf 12818571300) (lf 68725718556701) (lf 68725718556701)) (node (lf 8658067553) (lf 122609103372362) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129237069837) (lf 1135009371618508858) (lf 8560235097389424853030) (lf 51129237069837)) (node (lf 1548475) (lf 113256140750888) (lf 1548475) (lf 1548475)) (node (lf 7986798631) (lf 1004413776973873164) (lf 7986798631) (lf 7986798631)) (node (lf 3260715) (lf 6272640657369000624136) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3490145) (lf 7748461250260765179916) (lf 10000375941)) (node (lf 10773348921001831055364) (lf 138549404860536) (lf 891820485607211076) (lf 10773348921001831055364)) (node (lf 50033081278475) (lf 112162669068346) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255332403) (lf 860288695038050342) (lf 8255332403) (lf 8255332403))) (node (node (lf 13758472331) (lf 89619861667856) (lf 9002920916466635718676) (lf 13758472331)) (node (lf 16040452267) (lf 9298086833846011674640) (lf 16040452267) (lf 16040452267)) (node (lf 1089990970752647314) (lf 13691191392) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727732019261) (lf 1004410481660166204) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10537312389) (lf 138551552344104) (lf 111057922768932) (lf 10537312389)) (node (lf 135801968418983) (lf 85768350105628) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 74773166325768) (lf 778327) (lf 778327)) (node (lf 3227907) (lf 122610311331932) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230805) (lf 1080971125838446656) (lf 9002839863767970807850) (lf 121506572230805)) (node (lf 1564735) (lf 131949449314344) (lf 1564735) (lf 1564735)) (node (lf 13282196226605860044900) (lf 1004393986301149204) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522871) (lf 8560090965708674318344) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355786375) (lf 3244397) (lf 8560280119092047478796) (lf 13355786375)) (node (lf 127005875298439) (lf 864770297587630096) (lf 8117513257211776352326) (lf 127005875298439)) (node (lf 8634004080183119200394) (lf 927853686309896256) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727597867093) (lf 1044957720237375526) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301985295) (lf 89619862323216) (lf 945847186716147748) (lf 5301985295)) (node (lf 11289920815357227327522) (lf 1134986279257047056) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12618104422856248672326) (lf 1080977167783559246) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1153060609606975708) (lf 1004413780731969604) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12416376981) (lf 1135014320159031342) (lf 7748398214159633039398) (lf 12416376981)) (node (lf 1581241) (lf 864791188308672552) (lf 1581241) (lf 1581241)) (node (lf 1925349) (lf 909801897895477256) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 6936606350433440595976) (lf 3244301) (lf 3244301))) (node (node (lf 8117414155484147122316) (lf 131955086458947) (lf 9002902918560800620594) (lf 8117414155484147122316)) (node (lf 12953559225) (lf 95663954755630) (lf 12953559225) (lf 12953559225)) (node (lf 16040943819) (lf 990873288258060308) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 846751503984590856) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 6124985642184786214924) (lf 1138821)) (node (lf 1826971) (lf 131948912214051) (lf 8117459206319666413624) (lf 1826971)) (node (lf 11953940565910645915652) (lf 9298023804341949300790) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449927727) (lf 103360468844580) (lf 7449927727) (lf 7449927727))) (node (node (lf 1187977) (lf 3375485) (lf 9002758786880050085908) (lf 1187977)) (node (lf 58827831894059) (lf 9297978747454954586128) (lf 58827831894059) (lf 58827831894059)) (node (lf 1071978770998051014) (lf 981890278326222912) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 70926621122665) (lf 1098983323848310826) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 9731940489) (lf 89620667432988) (lf 882806686598234148) (lf 9731940489)) (node (lf 16443220153) (lf 918836589034422300) (lf 16443220153) (lf 16443220153)) (node (lf 9224371956933029609626) (lf 131948912312406) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056439) (lf 1004423676470984774) (lf 2056439) (lf 2056439))) (node (node (lf 10537361555) (lf 927848738104918074) (lf 7453331373773036159014) (lf 10537361555)) (node (lf 35738222026781) (lf 1080969471201902632) (lf 35738222026781) (lf 35738222026781)) (node (lf 7315693637) (lf 860278797688422412) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 747672307484622856) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3539287) (lf 76973061996556) (lf 1409359877)) (node (lf 1319057) (lf 1135026965952036954) (lf 8117459208518689669180) (lf 1319057)) (node (lf 15637995717) (lf 1080963974181027894) (lf 15637995717) (lf 15637995717)) (node (lf 7584194665) (lf 127556167467044) (lf 7584194665) (lf 7584194665))) (node (node (lf 13624500363) (lf 107214061027363) (lf 8117414150532183326740) (lf 13624500363)) (node (lf 12617859212) (lf 112159850397712) (lf 12617859212) (lf 12617859212)) (node (lf 63228026200147) (lf 119860458373204) (lf 63228026200147) (lf 63228026200147)) (node (lf 16980599027) (lf 1004413779926663224) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 13086916648) (lf 909834881834975268) (lf 12013756563)) (node (lf 30239992635415) (lf 981896879422521372) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733389981) (lf 122609103093823) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658034753) (lf 1004423677276291154) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129505521677) (lf 927847087293972544) (lf 9003001991155533185062) (lf 51129505521677)) (node (lf 16980091067) (lf 119852807913512) (lf 16980091067) (lf 16980091067)) (node (lf 16577798375) (lf 1044912086343999500) (lf 16577798375) (lf 16577798375)) (node (lf 3408175) (lf 8117315064743311228936) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1105927) (lf 3195235) (lf 9002839847275296391180) (lf 1105927)) (node (lf 30239724216359) (lf 918820095554453520) (lf 8560199085085080240196) (lf 30239724216359)) (node (lf 12175328513094792527882) (lf 927843784262795322) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16443662547) (lf 882796792805621798) (lf 16443662547) (lf 16443662547))) (node (node (lf 13758505101) (lf 878304191582781456) (lf 8560280123490093989908) (lf 13758505101)) (node (lf 8781505959233624260750) (lf 79172890951696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 138552156323960) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329366109) (lf 990895278490615868) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 878307492130979886) (lf 115455969345572) (lf 1237015)) (node (lf 9076653869361651826838) (lf 85768350122012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321697) (lf 1004396184519131144) (lf 6510321697) (lf 6510321697)) (node (lf 3293443) (lf 127558314983528) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 1135014321366990912) (lf 8560136020396645777450) (lf 88521223348365)) (node (lf 516143) (lf 7084387489496965791790) (lf 516143) (lf 516143)) (node (lf 13282196226605860028456) (lf 860288693830090772) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3506491) (lf 7453313342881852227592) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355901063) (lf 3285391) (lf 846758097832935444) (lf 13355901063)) (node (lf 1035927981061849222) (lf 79170608889872) (lf 8117513259410799607882) (lf 1035927981061849222)) (node (lf 112713566560397) (lf 1080976073640771648) (lf 112713566560397) (lf 112713566560397)) (node (lf 13724936101522781798484) (lf 1098969576328912934) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892722831) (lf 89620666974236) (lf 1098969576328445988) (lf 13892722831)) (node (lf 12282388627) (lf 112160655343644) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 9298239990318203011150) (lf 1794139) (lf 1794139)) (node (lf 1139548161054572732) (lf 990899682979577924) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1515671) (lf 112163273752630) (lf 9002776811174164250662) (lf 1515671)) (node (lf 67624059232299) (lf 100062001020968) (lf 67624059232299) (lf 67624059232299)) (node (lf 1925351) (lf 1004418174752014344) (lf 1925351) (lf 1925351)) (node (lf 3408145) (lf 7748263089678137262088) (lf 3408145) (lf 3408145))) (node (node (lf 270351) (lf 138552156905596) (lf 7231970454783723536440) (lf 270351)) (node (lf 17248559265) (lf 95663954772014) (lf 17248559265) (lf 17248559265)) (node (lf 15772246187) (lf 105013293449236) (lf 15772246187) (lf 15772246187)) (node (lf 3260741) (lf 7748515291257270468616) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138823) (lf 3342673) (lf 7748299120674179547148) (lf 1138823)) (node (lf 1564815) (lf 138549404860500) (lf 8117513249515194957880) (lf 1564815)) (node (lf 1630279) (lf 112162400829494) (lf 1630279) (lf 1630279)) (node (lf 16175194319) (lf 122608700391460) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033271307) (lf 3506557) (lf 9002776801278559600660) (lf 5033271307)) (node (lf 10994736881380117200906) (lf 837748703581650960) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8781650092016033906830) (lf 1135012667535917120) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 113643749955258445950943288) (lf 882803389875388466) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1543675923) (lf 89620667629596) (lf 1044936275599491108) (lf 1543675923)) (node (lf 134153036562610) (lf 8855274910680699322396) (lf 134153036562610) (lf 134153036562610)) (node (lf 68725987057755) (lf 1080983764853325914) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023663) (lf 122608834936902) (lf 2023663) (lf 2023663))) (node (node (lf 12550627475) (lf 107214866661434) (lf 9002857875967457067046) (lf 12550627475)) (node (lf 1423172670715281436) (lf 13690896424) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 6778560549) (lf 1004403881369075724) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 846751500763168776) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483134469) (lf 3490139) (lf 8560036924712169029644) (lf 2483134469)) (node (lf 319523) (lf 13087211616) (lf 8560199080687033729084) (lf 319523)) (node (lf 15637995657) (lf 864793388674187322) (lf 15637995657) (lf 15637995657)) (node (lf 17248952553) (lf 7248535588) (lf 17248952553) (lf 17248952553))) (node (node (lf 9887580933094851559428) (lf 13691805731) (lf 8117450179329202356244) (lf 9887580933094851559428)) (node (lf 61026049810447) (lf 112159850692624) (lf 61026049810447) (lf 61026049810447)) (node (lf 102158438002440724053245970) (lf 138552156323924) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315739) (lf 1044940129259290680) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 119859854393384) (lf 107759387836452) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 1135019266753396764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510666272924) (lf 12818677855) (lf 121510666272924) (lf 121510666272924)) (node (lf 17249050865) (lf 115461539594322) (lf 17249050865) (lf 17249050865))) (node (node (lf 51131384569869) (lf 105558888153123) (lf 7231925411090868355114) (lf 51131384569869)) (node (lf 16980123837) (lf 138546787287080) (lf 16980123837) (lf 16980123837)) (node (lf 16040911015) (lf 122604942622732) (lf 16040911015) (lf 16040911015)) (node (lf 3162419) (lf 6789167505832317108232) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 7305793435686459179020) (lf 4764803079)) (node (lf 30239724199943) (lf 8043483056850111528976) (lf 945863681135755332) (lf 30239724199943)) (node (lf 129206509478091) (lf 1080966172667183162) (lf 129206509478091) (lf 129206509478091)) (node (lf 16846315731) (lf 909832139229970470) (lf 16846315731) (lf 16846315731))) (node (node (lf 7526974222789667537028) (lf 112163273441296) (lf 9003056024455457079316) (lf 7526974222789667537028)) (node (lf 1581201) (lf 1134986279256768528) (lf 1581201) (lf 1581201)) (node (lf 51132995510293) (lf 113257751412814) (lf 51132995510293) (lf 51132995510293)) (node (lf 114852675792889672658288700) (lf 105015977803836) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838921751) (lf 107214061338670) (lf 1098999263142838308) (lf 5838921751)) (node (lf 66524816023607) (lf 85769960816668) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 860290892048072712) (lf 942181) (lf 942181)) (node (lf 3408135) (lf 134153237332076) (lf 3408135) (lf 3408135))) (node (node (lf 121508719763613) (lf 13691543636) (lf 8560172049193664806954) (lf 121508719763613)) (node (lf 1564847) (lf 864786792409727022) (lf 1564847) (lf 1564847)) (node (lf 1925227) (lf 882786897200971796) (lf 1925227) (lf 1925227)) (node (lf 3326269) (lf 828737105475076104) (lf 3326269) (lf 3326269)))) (node (node (node (lf 22541129293831) (lf 3228021) (lf 945837291111481364) (lf 22541129293831)) (node (lf 57727112241189) (lf 79172890591248) (lf 9003002015344788996178) (lf 57727112241189)) (node (lf 990904631520952460) (lf 927847082126590016) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023543) (lf 860290894329774122) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 837759151358033948) (lf 909820588183601188) (lf 13892706439)) (node (lf 16308920467) (lf 85768349745180) (lf 16308920467) (lf 16308920467)) (node (lf 104575551798932480008470554) (lf 119853210615892) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056879) (lf 1044942872669577284) (lf 1056879) (lf 1056879))) (node (node (lf 12416360585) (lf 100066497658934) (lf 8117369124431514189862) (lf 12416360585)) (node (lf 94905178124558541550665754) (lf 112162668757032) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990891) (lf 1044957718224109576) (lf 1990891) (lf 1990891)) (node (lf 3227925) (lf 666607514057605128) (lf 3227925) (lf 3227925))) (node (node (lf 778267) (lf 113260637192270) (lf 8117414170323392626744) (lf 778267)) (node (lf 581699) (lf 7084387493895012302902) (lf 581699) (lf 581699)) (node (lf 13429788193594314408036) (lf 1098959680724262932) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3211591) (lf 9002893888271801679880) (lf 3211591) (lf 3211591)))))))
set_option maxRecDepth 524288 in
private def p35468 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6949fac0f104454fce39a854f27de12cc41c883b114a226c42488310ab207d427953f18e6a14ac9ef822910a607143c8c7ef0f214f1611793c4a7df065435a84b30a014fb611b818ca7d71af41c653a7a74e44e483c84d522754fa630e861b0b114f9e1ee816706a14f96114852b27c7152c39a85590d3a4f86426888b911a222a9efc54b045214ac2ac53dd971e2e442598b92a7b73fb47bd81b91f214f5e9eb93db037a06fc7b253db9f1e06e47bc53d98b7617729ebcf851ede06ec7f553d5a1b6499426c927ea7a71c3c38b86eea7a30ff4022814526f61052265c66309954f3e0cc80cd03cd4f3639f86f0a363425c8d884d923554f2e7008f4709b23c32265c13b09954f262958ccea78f1cfc0f893b10b114f162a5873d0ab24cbc1f553c3832612cc27f53c1881217dc2c452e180a24b821c7c3db071d4efe103821103191ece3f087b2883b11d420e53bd841e08740c653bba75e4ee6118821103d54ede09884cc855b0c1c01882ad03460e429dac06d04ed4ece2a984c6a763170c2df872685e3090c17853af846206329d6c40b0262132a9d5c4d924814ea635e838ea74f4e9c83f84d121014e9e26f84d922a5314e63c8b3d072e314a0f8c73f03e14e963a083f8a747102c26553a190ce1d9e4238766a73f059c1ab5251a4a2122c92c539d848a16ec139539b87b208e41df83f8a7330394163475d8b5e192c19c856b04d21d7442f539784660ee429d939287230f6c1c8539587b61af41c85393833607b29c8c5910ba918a631486250b1110461fe8410a71f090404e829ea71b164420a538ba57e1daa9c4c72d0dbd4ad620085ed256a4e129c3c041082d4e1612080a5053d105e2cb8416a707165c2f183fd04820274020829f0f56105a3fcc8470ff14e06091804309b64b749bfd2d502891e0e4238782a6fb18fc31e8726a6f71fec3c2c7e10f094de6802900f09ae3fe29bbd37709c213548045377a00a136c80753758ade15c436452a78b8a4a9a9b9c7410de94dc630783d701ca0b129b7c73107d1075e06e80d3019a075c0388030a6db0ff42cb8412a6d7165401c92eaa6d3027498753678b2a1b6430253658b32178c120809d25fe0a7495f8798a6c7101c2aa8432a6c3029414e47bf91261efa9afc23726bb03dc08d535ba6b60a1c14090eaa6b7461c13e9116a4d74d6c2ce859924d54d6e89f85952281133e09d84ce867f0f5419f53598076104c04293578ec61fca995c3d126554d5601d841284eb091403c82d304e94d4e1a192a6860700c4956830306a94d46056846ca69f06740cc846ca69b129c2508ab4a6971f8c3dac8a50f694d26106821f02354d1e425878b91361e2a994c68326514d1635c86b70b114d0e2f7862ca683091413a533f815a11ba953c245254d4cf62d085dca6771aec29c86f4a673064c28153378c1e095c163449b8aaa040424d5335815a11c2999c53926630f3437b532f8fd6213e428884ea65b0f541ae932b845e0fb2994c3d504ae183c163820106814c9e35a819506fd4c961ed86c503e3186c39341ef83de081c0f853038ad64c0c30242518b260942991c27d2643093c98fc087263b1e6c3b1c8950ec54c6e02f8088a63318dc2ff53178ac2180298ad2f10f394c4e145824e8ea31e743a8876f261d4c4636b8604a61f00d4986c10d01854c2e3fa886f8c6e1d444378600a6131d243f853078c024c162b5930390d6224c42a53018dae138433b424d847a093297fc23d007e094a97ec63725f7178430052f9808e4baa97bc5e30c014bd6209860525e71fd4978c88710dd4bbe36c8676a5db16ac974c6370ba51eae97487aa8eab1d544408676a5d708f41294807900e4ba644987f0a5cf05e40b68222a5cb166c02284e3082d4b8e2c2857125c311ec20e52df89b6048c0a352dd8b3a094a96dc229040a15643c988a510914b6620186450246130296bc14725ab1e7c3c0c8770f014b4e0dd80c6a5a31a94967c7c9114a2222966c6bb0a294b1e20492c68c0f16ec1a4807504ed180e303855d0c054b2e0bd816f04454b262f08604a58f17dc05b846ea51f1b141c6412d8ac2174a095c12d0256088a24dc62b09351be62aa862b093d075e0e681d7019a088c095928e8def1bdc38686f8a51f091406f8031039a075c94752b98012000c95c52c582ce0dac0c652c38aaa126a3d3d2ab04451d763ae87a69007211c40152c19126201a3fec40508391d263a487fca55f101495750ff8bc6178487f52bf91261eaa95ec7ff1011001e00380030bc60a728edc5e30bc2476a412c75510494aee004800110cb16ac214474d8e9a21923e1c7550f851ffe3a687fea573178422b52b7856643f295ac4570f631d643d852b38c0a4ac6403889310d54abe2d2841c901f0ad489247598eb2203a3d2c8930f491eb63e088870f591de643d8778a55b05ac0b48030a55705940b18030a5531aec0ce8514a54f01e413b52a58aa6117424d52a38fa6229444b43eb87a20faa950c0af059a0aba94fc209042207b294ec199033a11c294dc7130e22101c204849ea5331c5438981cf03b2088a94bc20b042607b294ac4dd09a24882127c23d049d4a4e38a870d054e0e42948c4b313c54a3e03a8222a5170144945528da51a4a3c01a803920294a3e9468f7f007e3d92946c037007a010c7b3528b88ee1072944c22f07d1) (ReplayFast.packedGroup 6 0x1864162547b8e9a1e6aa3cd29d093d51de3ac8786a8eb06441cb81c6a88f0e74a23545987365162a39c6ad070151c639883eb0dc251be43087e4a8a3053ca28546d833a50faa35c74d10d951a612794678f461feaa32c2190319518e15285f8a8c34ab41ab545f8d8e1462a2ec0d1019200c2a2dc68902be13d2a2cc6ad03220f4c296872f0452152c424884b0fa61e2c430838106fe07140e386e10dbe4cb404e85e30c8e0484300886b257e1efc3ca829d05e21a1c30b8856a8af059c1aa5455809e037aa29c791114151460a48030a89f16eca26c06d2681512e3108640a89316ec9a054478e620faaa22c19d0a2d510e109811aa8831aac281543f88ba145aa1ec09726bd50ee2cc9439a84250de98a8604a86b118405c543388ba126aa18c45d034e1b1c28b542f8e760faaa16c77b0fd550ae39e83eaa8534d1c0e35427856a121aa04c0d7090d4fde3a387f0a7e7064c35584b30a014fbe30c82c6904b20943fb53c790c2212a9e1c7ef273f1fe43c35399890e120422e854080d701a40358222a71b1d5c3c35381827e06329b7c20510b14d8630f849ca6b3166ca0753558c3e190243dc6ab10f54ce6397852d28454cb636f85950dc1104e2c684128f4f03443d35329848a4f1a156c2490559075e02781d686070f7418152db8a964b6a97ac3fd25e94c8e34093f2a6230f749cf475d847e1d72980c3fd26b14b761b09328a5a700e499152b5848a5022944c54d2785156639a8558915b00f496948ab8b2a4c02454c59d25dd229e2ca9310914b154c9fb48a38a9a4fba44dc03b271907c635c81f09133029495a441d8812107244ac3d72731224e1e8936e911b08f49c0441787fa105a443c3fd26a922062f6936090f7153499c486587fe219243cc04325b921462ce92ea84a308f412848478e7a4cb2176c24305d9092e11e824a87db0f441f642c587ae0b1214dc24105350a7e120829e853b090414e445b8802116a212c3ff084910ae1ff842a86830f541a04269847e09a2133c23f04cd0b1e1eb82c685830f5c16044578802115a19ec3d506790b261eb82c885870f5c161429984820a62179c24305e50bbe12182ee907f0f4494443e987a20fa21f3c3d107cd0f961e883e48fdf0ff4209440f87fa103a25fc403097d109e1ff842688530ffc21444bd880612f2261c403098513fe2a684fe8a07153428147ed8fde1fb23ecc7ef0fb11f3e3f787ce8f7b1fbc3de420590a20812416c85110591e3e428878e9027214440947e190a220fa3bdc8510ef5004e3f080128fbf1f843ef47a38fc21e8a3bac7e10ee91da63f087688f8f1f843e34757908e1d5a40ec84710391dce423877290ef21ec43c47b990f61ee2415c88d105520ce446883290c3226c44c483b913620ea414c89b10511f5644d87d490af229442b475b914a1d6a41cc8a5107120be452882e8fa722943e947c9914a1f220b0c87702c1217e43b8880908b21dc42247dd90ee1f723e8c8770fa1210e44388429033221c40c480b910e202a3edc8870fb51dbe443876e902f225440b479591261e523a3c8930e8d208644988208e1722a4385485d915a1c2a42dc8a70e152166455870a90af228c38545b390c216ca2b5c85b0ad5215642c856a8f2f215c2b5479590aa15aa3c9c85f0ad51e1e42e856a840b1e5c102475f8f2a08123adc793040905863c3816080cf1d7c03340138eb6004a3abc75700251d4e3a980128e9f1d3c009474b8e96004a3a3c7470025094e11e859504a5509602987fc86ff0f4c1bf438187a60e02280c54d0a0113be2a784ee89e7153c27944f18a9e13c227ac54f09e9123e2a8848e88ab100422a445988021162229c40108a5130620184c0a847152c2ac5403845e500a9f5c3db27d54b362a992cca74b0f649d253b5848a4ed2970c40525c14f0612393c0a7530f6c9d4539781aa4e5a9dbc40b276d4e6e1b7939aa6a717149a9532b8e7a4caa9c2c5ed27094d3e204934ea6a310249a844cf8cc6133a99ac40926694b961fe92e4a843166497f532787a64c9a99fc409267d4b8e02892e2a51f0f6c94752a98a724aa216bc3df05ad127e2aa849ea517102494545118aa61442239c40908e511b6204846c88d7102423544998aaa126224bc555092d12762aa849c86a70f741a9435787ba0d5a1acc3dd06b1131e20584c687270f6c1c9438d87b60e321c5c3db071509de122827684e709141394279848a09e2950c2472541132620584c884e30914138435187ba0d421aac3dd06a90c1e1248306855f091c1574433880e10ca237c40908dd11c62048470899b102c26643f987b20fe2a0fc61f254914662a985188a2b154c28a45138aa6144a28bc5530a2d4a76204929ca80f101ca0353b388164eca303c2450c0d507602992aea837445c271912284eb171413a5419828e4dec20a541782464f423d4c88d0f5150561189410a8271f3441ac85110691f2e44687caa823066c0f3540f8cea503620a87f9110546c609093d0a11f423c8d8540b8f06220aa04c07101fa4d02a03c0790b8a10ca3d3c237019204543d340fd81fa03e4018441587fa1052a02c57b004a4d02a01c54b0e7a1562949c1a32525468e1cb94008997102c265508fa806423c27191a2a807136c26b908ca80314ac9e253ff844e0e5c9fec19103894fee26d925aa7f3138c26d925ca7ef)) (q (ReplayFast.packedGroup 6 0x115c06184a50c015506701953f8b3e54f602392eb2a771e843fc87eeaa3b511ca46d48d0389398e2d194249a63522c9754c498b561092161cd31058639d47389525189254f4735879d25e2380c2ce869a9c9f141499a46cf821a021a161cd312a76380c021813f043608341618e6709be395422186cf0f421e0c0a081bd1ca6392e18b818c858754ec7018043058631243cc87a10f7e1e0c0a08e631c9e0c5c1868e531c960e5c1ce82f30abe54fa731c5a51caa39c462487a10ff2380c021936c9c9f393c698813f2a3a395426c8e630cae54d418e86ed0cf954de05285ed08b1547662487a10ece380c02186950886365c6a982872a3934c6a9d8e0300864dfc6244c61872e0e746304c499c06010c975859f1caa1b3e70180430d9e164c2208e6a8d9f4bac70142c39ce2549470186cf1cd6164c161804325d621be437879c8d3718dc30046958b4a4b82161cdcd0306380c3678e6b0b260f6c1ef83d91c9e0a24126879d25e2312418d83131ca6392ca9b869b0d2a2df45b3837506e6054457a839b1c061b3c73585931a620f3c1618e712a4a17faa9bce030d9e39ac727828907be0f64aa0953716cd550670186cf1cd6393c14483db07b22df2a9bcc490626392c7278e030d9e39ac1448593049a1e7c3e88367065e0c6c729837506e6380c3678e6b0b26393c144824d0f3a4bc469883cf1ce2549430086350585312670186cf1cd6393c14483d91cea1a645cc46cf8d9e380c2cf8c488d9f1b3ca9b953f9c06010c975879d25e239c4a928604aa6f1b2ca9f86cf2a6e550473a55438cae19f2aa0c5a10cfa195c73184d9189154fe70186cf00864bac3d087832a76051236ac6470daa392aa9dc1230242398ca9a8e4aaa6f380c367804325d61e843c195371c960484a9d953d89c63122a9dce032a73010c0a255379c061b3ca9a888d1cc554d61ed83dd2a5704ec3318306aa230ad41934e4980a21ff236ac3db07ba190c32283070276398a367cdcd0d9e1b5415a8d968dab37343678e712a4a380c18d8e750b3a0c3c725839528421b543ce86d725e21804a8882b11c915446a1087a10ee61e6495f803f26ca4e3c04e952706f2183c0618225112a07143c787ba8d9f380c1ed83dd1ca61b3c7258313025e39d4183859d0c8654aca8892eb0f3e217ca9a95370ce954467018039008e54446a9552b87b60f7409783070cc6398c189952b1ce954de1ed83d90cde30fc1cd8151164d54d61ed83dd025e0c1c3318e630c86380c1898e750b3a19dca95c4d71893110472a46d5aa4a50e470146cf9ca6380c69883db079e0f741ef83d91ce216646248d97007e50843cc879d257e4bc4a9286052a4618049b386cf0daa39243178e7505ca0c640828e4f2a562ffc5eb832f058554962f195251c91312672983db07ba0f641598e4906e62ffc5be8c490632393c1b08c46989339c4729871d07b61c541ec8e750de21b646245533a5e217faa98c24b2a5f547c061552d8006001414f87ad05e554ae7018599284254943d0879d0ee64bc4063839b0c090b0e30782c32a271ef442e540b8c8e0484a89835f028a502c33a5529a9020312a93c09d018954961ed83df0bbe178415780b71cbd548e1b995218bc64e3aa8fc76f0f39504ea0994e6aa3b0434046551b8872354aa8cc5ab00be10aa96ac14525aa093aa8bc5ab2721545642f879eaa270bc43e28783028954462228e54aa1f05143c0879f25d554363238674aa171e8c97555098cae4edaa83c3dd07be54160368270aa070f4c3568856a97b082c10994bcaa03011ca7fd469081d1976330865c8dc31ab437054fd85fe04f432b8322a9f7010c12554f98efa0512a7bc0b1014e1202a7ac039050e1674a79c08929e34c74127441180ba00ec0449357082153be0d386c70a294f1e39793c6812703c40798030811f024c0478030a85b50b41f654ed83221ab41bf54eb876e4e52a74c68d06b1539e344815f0681539629681c6a9c714b45df54e18b3e1052a6fc7cf10a55376956803105ee0d52a6dc2fb071d536629385251a1550a611481930a4250a4a1154d78d060d02a6ac6810d41534e0cb81e6826b04e409a8222a9a30dbc0c654cf83360ec40f354cd87b6066c111549381fe187ca4954cb83360e4267accdf09462b5a575c4a319092b365668d2515d6128c67a4acd959a129c2528cf0959b2b9c2508acca99318ac080849ca86b03eca1a54b782be52daa63c7d50fc950ae117942aa987530c55f54c583364ea2a61cccf094e334aa44c19b29111f360af8689040a1f3419f54c180ba09a2a5fcccf0a5a2cf29c9c0dd076a4e4aa5ec0dd03cd4f1ea1193c70dbd52ee20584090a2552e60cd81eaa96f1a2419f54b188ba52c2a5ac15f0d124dbaa59c1a1044552c638687110a2e52be10992c2a95b514c0e347b78faa1edaa55c255112952a60c98500a94f084c28b54a58e9a1e5aa51c74d0fe5528636282a90721527e7f5919904fa44b2a1fc6bb287d52762178498a937467413e9130a93307ec0e35497834e0e3aa4ac8331099524e217849ca92320ec425548f87d6071ca46c78f0fd5522ea338414860309ac1808030a9130a849ca5473832251caa43c197033200c2a39c39b28e5521632b93aca9071c3c38b86f4a9031dd443a547f81ba4e4c0f686f503321ae4a3ec2af056d197632e8726858b) (q (ReplayFast.packedGroup 6 0x3c0a041d53505861744ac78ef7008e020c4468db11b1a048c26c8d471b820c34acd8d9c9a8f3bdcac785d1010622346c680472a6a36c4161823f2b2d22360239535058608fc6a3888d1e72565ca9a8f3909b2048c02382c31eb20c34acd8ebe911b011ca9a82c3111a13642718f450b421964186867d1d721b2c13d824f1e7e1e7497886050bbe178c0558e88911b22346f99500a5a7006401380de9be7011c16183df07b209ec1728ec3056618bc73d85e31bd710549798600911b011c44695772a1d22361ed83dd111a190c1838dd7823a4f42446c0472a6a0c244468ed31e7e22a4a8a82529b0f0e745be4d479be654d46f58d471bae0c346fe84d71a63011c6984d47aa6a37ac02382c304f60ad46ed824f0f3e217c6a38dfd09ae19144548df69a8f0b0c13d8659008e093c6fb82b31ba2178c2d0879d25e21814365867c8107563c0418d8d020a0b0c08b8d471ae7017496940838586361c13d81051dee011ca9a824f0f421e0c3b3808326fe5654ace84d9022e35caaced5770586011cacdc27b25a955de08e9576ab2b54d427181172afe35ca9bfc2c3008e09ec12787a10f0654d46d8812309b205126c3cef7008e563ca9a95951b0e36c46c68d9d26fe0c346e04d87820a011ca9a959d012e567c6c384e329fd361e18681052a6a0b0c7a2959b1b0d567e1618eb91ab6566e26c959aa6ff4dfc127559daa6a37ac6eb830d1bfa135c08282c3022e351cacdc05d2ae15656161827d2b2a363408b8d46ab2b0b0c0239535047e56546d88d9d061a3704acbd37f10f15656161827d2b2a045c6ad830d1b0d5656161827d008e54d4975811726fe35ca77bd58f2a6a0b0c6d18ef11bba010c77b959726fe093c13e9594a6ff136c091937eab2f041402182c31e120c34758827b049e1e843b380832b2b045c6b2408380ba020a77bcf031dee0ad47654ef7808654d477883db07ba4bac3cc87a10f3e1e7495f878310be4bc49778f090cb20c1c00c80272b2a06ac0de80df1dee11e477595972b330acc74055978bc618141cd9384ab2b048c0a052ef89b61914977558f85860c4cab2857f06160c3cac78da31d6202ac13d8e81049a1e749788ecb1e123c0c2f19366ab270e64339558f8302563a055c3db07be02aaac7c30b062654d416195952b1e0174023959329e5565602394ff2b270b0c13d827d1ab5563e6b984d71b0d19d634c86748ba3174402382c304fe5496a9d82508ba30b0c13f824d1b460f7c1ec87a10f3e1e743cd878310be4bc43a695251aca1744317811705c9174678195351de20b0c2d6827f07b60f742e8958f1e120c4c32c8ddd060e010c01381230092045c0a2814109aa06ac77b80df08f20acc8ed8600aa4b0b0c13f805d00725492ac7d5351de21a643228eb106120c2c765958f1bb956461ef83d905c9563e26d88a8ab1b178c453554b89f2116298ac7990f421e6c3a487670e9a16ac02f954a9cab4c5430046d580be559a161c6d505861c9438a8e550c820f7c1ec92bcab17031429392c8ab13021c9d085d2ab0f122c22b52bd81ae0b923a8c09d0ea14aee1b9952ca573122c95c92bd257556162d585d2ab0716342d586370ba651ac3005507a57a115a161c2c31caa541c392871507be0f649a4864105c953ee98e94faab03195c9d1557f82460512abec6d725e927be36e8e668dab0b0c36a89eeaaf7011c01d8d4caaf315fc157557782460f6c1ee9535060e19647a25575a6ae1052ab9c09d013e3a04a8d8eeaaae300ec20a9357010d55be4018786aadb0a3401d8d96aad700ec3f78d978ff61da404447ab8f561fba4f7cd9713de55ac2c985911c3555ae77e859f1c6d27be6cb89ef058555a61939565063d559e2458428aacb0f6c1ee9563825e0c1a615c35d1855558628284c6aabf138c8d85517808e545c127555b80be556aaaec043050e53caaadc28b29e5545e3cd874d2a2d555e1ed83dd07be555c1385559808e553aaabc021060e15e41395555aa82093aaa8c7a3284102ae05582aeaa7b027406149ef93de5544a9e95071ac9554e3f887eeaaa327bca838d4caa9f51a43f7554d8f421fe49b649ef80fa27bc224554180765502aa5c865010e12942e955498f46093aaa3c039049e550602f95258f421d9c044551b87b60f7c738c5f7016e0aba6cbc2c307ba0f7c6cb856d04e539ae01c82509cbf51ec2e94e5b8bc61e5272ac6d50585380e3c181469b9b17b422b4d9785860f741ef87fd002a09c26a9c7570f4127be1ee83df0b8a01e413c46d587ba0f7c9ce42c385863734aa08e551aa6014c3fe82c31b9a550472a8d53283a1b5438e87250e2a168c73586411ce21bbc31b89ef19a9354e7018e710b3254944f792b32a823954701951b007e365c738952508ee397c01c8d530006115c24584391cb5546e73895411caa380ca8d8d9708ee397c4f78e678b324bac98a92c893df1b5473382c31b9a1b5c4f7551baa4a380c2cc86d51cce0b0c6e694210f3a4bc430288a713df1b744f74e75803e037a729d50b0ff51b5670186d52a7e39524f7ce53063639d236ac2c31b9a39c4aa38e631cd618dca92941d1cea1b5439287150c8250942c58e03047a27bc300886b10ea1e543d185ab049a396c145951aaa8f380caa08e5508ea11ec7388e5f1b2e1664a92803f2842027caa2c7990f421e74960877325e2) (ReplayFast.packedGroup 6 0x190c2668f3caaef154c7ac42c581de0b12ab2c71b0e26078ca0e86f0aa97060caa28df4a6f74dec0a14add95ba32a639187130c812b7656e8cc315ba33142aa84a11951551627184d91eba54d696b8f3caa2b021406094f18ede1d9256ed4f10aaa339c68b951509462b72a8ac0d70442083c68a54f18aaa53c425084a7158a035ca8a552d879a1bd2a78c55519ca129456d80d729e15456110820f0aaa12842538d15158953c6110820f0aaa339468b84a515b6345604b811a99c7154c2aa8d131a2a1284671548f8e760f9aa37d46f0dbd522ea78808ca8871fec3b4931aa6ff154c95952f989c613646e28db325af195c9d952b3826213227acc40b099d36666d694071b313d165aa8b4d8a3e2d3279fc6c7034e0e426f5c5971bd53ce62a585290cde15649f086a09def0ecc9d44ee3a946174a76fc135274512fe103944284c7027caa540678f2a027412092bf271e0a7420188210e8e130425f815d01da098c21193270faa019a76cc09f0bc25512769c71f0c813afe25f800d08553ae6982869a9c9f12c428d8e4e9d1306e496f4e7f8d761442727c51109f232da71bc1b925ae4baa718c23d10f138ae2fb84709c4b1634976947b049d383616593409c071dd443a92fc818f04340634df3813e030a04dc403024e026c3a34ddb831205dc1114dc18a7a06742a34db18a7a151c6d4c19d0a313686005930e9b3b027c2f084569b3716ac02f84288dab16ac36a4d97868609da6c6c6bd0de1361e2d694c0904f209c3c281449a831c5c3878d318cf61bc2697c09f0bc24acc22b4c3f807e00e47b84bd9854e068c1c54b0782520bcc58392ea8abf30fc2af824d0f324afc3df8bd8987f0bbca9687c30f3e092a3d7c04306e6048414f87af257e1f0c3cc82f30abe4baa603c59f008e093a5ffc505276d2f6617782ed0ace003c14f464f8b3e4be2134c73707d206b435040a1814209a43274bd78b3a191c1278bd585e22c1e3df87988c9f0ad46d14269814202ac04182c3008e167c15a8d9b1b1a04843278d9d065609ec12787990f4a1efc178856304d201740328d41087a36a2327c64f09c62c1a327c64f160f0c5c6e0464f8b3e011c161823f291621e2209c227291d0a6e09486510981028605580a11d963684023859f25d61e843fc8edf082e0a6c1598e7e8537376c2718ee309b23b4c32b8edf008e167c975879d25e21e843fc83fd0bc61814365867d0b42104c76c40a181560284a9f8da2836704840a040a18156020ca9f8ddd00863a7469a8f030b324bac3cc87a10f3e1e7495f87bf0f064bc4acc87dd02420b0c1b985e301420bb414d8257160d028609082c3079e0dcc2f1829b053e0bcc1d083a305da17fc15e82bb0142192c327873b03660cdc9b74b0b801e0bca583c3db07b2361c0a0487f8b3e011c3f747db8b3e34c23d5c5e30c091dfe365860484b71e843c18140835b1fb444840ab8106386c6c8825b10fe02ac6e381831c2102ae70a8e0d041a085409f8121008a0c9405581ab03d605043bf81ad25e21f6c3658e3d180e381c1b983a2835b365c71e8597008a04841fe82c3047e0dcc2f181ad0cfa15bc2d08e370b5a1f143288e2b111a38943d59384911b11e472747c585e61f1c3c941ad808a0484321865705e638ac3e284d91c0502ae33380451c2a223426c8e2b0cae06b470380ab1c7a177c2b785970cfa1b2c97a41ad85860f6c1ee83df06e606b45838b0b04ae2bca0d6c37305860f6c1ee83df07b206cc0d68bff17aa2f5c5ec833918131cdc35088910fda0fb25ffce111a5e0b0c1ed83dd07b20aec61f8bff18121cdc0c583ed16da35343f3828511161a9a61fc2c3079e0cdc12b82050fd60f6c1ec8b7d170e300e39b83ec911b048444685670abe38f461f8e14911b38540908c031c0e0dcc02282f30f8e2232601c0ab1c7a177c2cb8c3e911b1fec20b8e3c90ff0ad46c8425b9b2221fc4468e0d05860cac1ad825b0f830ad418f425b9c7a300c7158651025213441788e310f8a1f043e181e10ece4bc412d831b1c2a302c1b98d979c0e02ac6a3c56f0afe19f2605c3db07ba0f645ff8c0b073a2c2a12dc59707fa0b0c11f83db07ba0f7c36586ed1c2a301c70385e306e615ac5ea952d04c6096c0c080891a99301e2cb80ab0bbe1812601ce3d0e3a1c5410a81310cae13346018e310a2e546c7038c0706361bd2603c3db07ba0c6c70a86dd06e6302a601c6570262133471e83db0e4a1c541ee81e10636385460085350cfa15bc2d080ab1c6e1904703863706e6301a600c3db07ba0f64588cb0f181a0e5c600488d86b60ad418e487f911a383443f8dc71622001400682c3030235341408d9708292c466e382c30656300c58882c30656191c1788db10f89300e0c0957a9623390c1ed83dd07b23044601831b02a238541cb8b1090ff46c47064083aa6a020c6a38e1b1b2238ac43f8e4306260c446e3957709b2371c70a82b31c0e38f42f18c3f808a0f6c1ec84150ff61fd43c292f1028e18141ce8883873630fa43fc0831c7a020ca9a8e2b1a8e364470d887f2aca220c6e3487f90fe38f26d8c7f9082921fe2bf80ab1c0e178ca9a8e2b09ae19146d88dc7061e385436c867710fe4bc49b34db1aa6a38ac441c4d70c8a36c444186770db20ad470a4db18ff24b926a3c0831c3622362cb8e3c8107020c2cf85d18b32)))) (q (q (ReplayFast.packedGroup 6 0x154c2aa8caa81d701042c884d1082a1fc43a4855501d6366c78894071cc20a1420840eb9a6e13442a480eb017611fc65c40eb8c2213ec35980410b22134420a87f710be1fec3ba87f110421d242b3851f0ce21a4434b8859102603ac247855709da393a075c0eb1b71155e2ab82049c9f159c2b08ebe9b7301042908db8995711fc6554dd7835636e625180c09a0720342108cc50082004c2c884d1082a1fc4410856709f213040068d031c8e36e40c08d8a9b731fec3b480411b71340e2b38421101a331426880410026164420a87f1104213e4260800d0bc21fcc3a685611a0606046eb8d850bab164414585d49baf164420a87fb0ed21a640c18d5d1b730a2c0444d038842203466284d109f2154c68180130d32060c7094cc580263bbc7868cc50d32060c7594d158aaa16b42d58cc99cb2501c77448ab836e042c45580c0998b3c349bf8ef509a613e4562c5531a0527762aa8e79280e3c8a406c80d26fe3cdc00987230e26154c7a786410c6e332466284b3197520369bf8f371e4e02ec110820f0aaa277477d8443086a046c40649dd8176103423f48118aaa16b42d584bb9cd2501c78b44218176004c4088db91bae2b1477d847f0082004c2c892d71e6e027c20085530aaa393c65a8cb7194e277420a84b9097611343f887470f2a015c2108d149c9f010400992d71e6e027c39187131e9e393c25986370c823312727c5e10b22116471dd2c12aa52b166eb809f0e3637d471d85910082393c56287ef0ff61dd40628e6f8aa614942958cc6958b4b5c5628f429c9f13447274e3ba5ae02ec38d820f042e154c77a84f91c9e331c294852b19962cdc1e681ec9beb02ec23f4dd7a5ae3c947938eef09a202ec38d87130aa6121465b8cb90a3e148465f952d166536e6a0e80bb090520366bd880d1e2d204696b8df11bd237b46fd85e104c620443d194211b9535fe2c992fe9a7b0fbc6ec4ac5808210543f887fb0fea4b043ba92f1158934562d493631e2d2b761b99384958b027c2f08459013e562a455d4f1010d2036086848b089e2b0a3bfc47926a11d7e03285b1085115962a98555091613e45a244eb8aa613249d980210af24d8a227c5530aaa2b142598ac682234f84352410990661d7a051c06f26c5004e7ab80131e02165c39187130aa6190405181110212113c79e937f0992375c6fa444f9eae004c780859715ba12ec25c844f1afe13ac3f8840e89d73d5c0098f010b2e1dfc79585e108021554960845709163c6ca03806f1cde4d8c11f85a90f29113e7ab80131e02165c3bf8f2b0bc210042aa803b110e1fc4960845709163c6ca038e6f047e01743a3410981463d5c0098f010b2e1dfc79585550016113c66d8cdd094e2b0c98080971afd028e7ab80131e02165c3bf8f2b0bc22b74aa595451d8237d49bf8f3d096606046bf803b110e568c3f887fb25821da422c800b0111004e00981090146108e38d87130aa611ec29e853f03ca1bc2051c7230e2619040518f3d15ba108c259877f1e560884107855509d6336c683848b094a3c6c2b28ad289d71c8c389864101463cf456e842309661dfc7958221041e13ac24584a109463c6c56a85658872046a275c221041e155466e84a71a2a2b0a211c10901463cf40098f5d0efe3cac39182210e26083c2a985550222136c6fa8181086a3c6c320848b195633ac676847b094e046c56341118aaa154c66c8cff0e461c4c320937a8213028c79e80131eba3d5c3bf8f2b0e361c4c2a98f4b0dde134c27c86d71a09028e9bf8df50efe3cac2a984c9276600842bc857126c63c6c051848b00263d747ab877f1e561c6c38985551b3a36e49708f4b0dde138436b8ce08147154c2648021276615e49b18f1b0ae200643fe80131eba4dfc6fa8405099e3a9c090864704863d5c2ca877f1e5617842008add101a1d64405885f0f0e22ac2118f4b08f636e404f803d0e9d004ea9a86670efe3cac2008add1a7a1c8c38985490aaa110c6bf8e3b1bea4ef4091803706b610d43208f1b09da13ac245805f2b4a204440487690ffe02142148105022204242b28acd00261a8c051888b0ebd56963bf8f2b086a3c6c2458f570bc2114c6ce84f91b721a547a54e3b888635fc7ab81831d8210d478d95a32b4a38ea3b2c7610eca1d2497884290ab61812ad2c5992a8d568e1438e3a8eab1d543fb537b8942340276ec10d09162b1a748c57f09991dfe2a9877f1e7a15547488473004e1322748c77f1e7a15fc9d9477f8aa615549bd8db926a23d5c23c84771e963c042cb84d10efe505c6fa477f8aaa154c9bd8db926a211dc23c8f4b1e0213447ab85972b363a442f181811afe00ec9b687f525e21dfc7ab80dd2b421b7436b8edd06363d72ad0c55316aa34142908d0aa6f738ec7ab959b1d224decacfc7732b3b1e84a10559b8aa61554abdc0b70bee11ca9bdc03f26f637d4a9e8181021a35fa9bdcf572af64decacd8f00ab1f11d4ac7559b827e02ec110820f042e110cac78d7f08ea3d2c0f4811b09aa56660868a5aa6f700f4091840309b24dec9c3557b8aa606ac0dd81b91e963b74abd8f5d2b2f1bb42a0557b83763d2c0d584db2b2e06ec7a581ab0aa614fc0dd8f4b08ea55ec78055978aa656563658540ab1f154c2aa846d08d6005c2b787fcaaf7154c022859b25ca1fec3fb878510be051433b811d0246) (ReplayFast.packedGroup 6 0x1e64127854305123614455c17f1d8d21be43788130bc60274060959b007e004c2c980bb0e461c4c34d864110d621cc43a92bf0ee61e8c15b829d2a7a093c15c8105051234f4172486f9026030445585530aaa11ac2bb846d003e004c2f1859310de178c01f8593049e150c144827f0d36027443592bf053a0ae49a08d5502fe3942455c8130bc600fc00985931156549c3ba88750d3522ae06088132b36004c05d82b71156178c04e803f0026164c39187130aa6190431b869b10d621cc43a92bf0ee61e8c14e953d049e0ae4082828905ca0f0c1f78ebd1592348c2908d269157178c01f8593047a4dfc25b847511562b1698587ee91573bd47868d150806191475c48138182566c05d8dd3056e566c01f8e9500262b145638e8d1156164c39187130c8218dc564860310ea1e8c12785430512204a564c5530a4e14b468f4ac78026164cacd937f096e3a2c74c8ac708ea3a1426b950105120a2c409c8131cf92b1e2a9853e915700fc2c9959b0aa61554563803f0b26093c14488ab1cf92b1601f85932b36154c2aa81ab158a0c5473e8289049e2b1e3d0879d0ee64bc4062809908e6177c34d4ac5835600fc2c980bb041e085c0f6959d2b361dcc3fc8ac508ea1fbc7424ac58aa615542368099018922ae01f8543102705fc6ab480d9cbe093a359c4431aa11a46245875e85df1efc17744fd8aa61a42247c58d13ba042e97e80eb891621ac9608d9c8183030407584fd0216178404f848f002616349bf80bb0e461c4c2a986710d6620343658d2f0c0a21cc3b98df3018a06ac29f86410902043424585570872388a406c0c101d613f4009858d091e042c04f85530a8206ac70180c48ce3154c3d0879d0ee619c2359d42109f9042e24784fd1c52508400987a10ff2042c6b886b308863bba359c58d0fdd042e3cd874d02161a5e2c6828b25d11a463fd87f50eea19c697880c50c0a17960d5959484cf16b402e828504cd1756a40930e8aaf16346b88d77013e178431b92fd10d621cc96087731b3a11646f984a31a0e12cc68b448f807e38a401f8035008213f40098e1f091e354227ec4fd007e39022a1c593262513f60c08d85002639041458593049e1e843b384ed011113ee2c887ee89db155402f805d09733c7ca038e72896f078c2a99596891f10e495c8e22889f1e8c6bf444d8b5a16ac210ce05280e388a208c22f0e7a0fb4131d32f280503ae0098de901d6098c6f0859100821fbc3f892c1091636746fd42638802004c0d787230e26154c2aa848b04c637ec320858d0bc218dc6ce8a0319da339c40492c10eb210643a6886b0f0e33742e785fd0c8612e433586cb276619f486a426384c6110c6a5426381760884107855500fa043408d8ab481d7379407584351bc103ae6f480eb0aaa3794a038dcf047e100400981af0b2201043f787f91bf6178420887870d96190c9d98ded096e098a208c7f525e216442f0931884c703046f480130082164420a87f12582027c22b87fb0eea103405d87230e26154c32084810c6e150c6eb8ccc81d737940758de10872352c05d80130e460884389820f0aa6046c6fd8641021a18dc57140eb8026027c2c880410fde1fc4960826308b103060098555084203046f88de91c02163c0758de10082137420a87fb0ed210446f29407087a373c6a5805d050a0222208ce011be2378426e858f008210543f892c1013e02ec107821703d210442458454882306bc26e858f008210543fb885f0fe21d242008d2d0a92154c27c84fd1bda102c2678dd50486191ca8686910d2e1e542f2844d10b220d420884ef09e6018c21444118aaa33942908b42835f15542d685ab1b9e501c6f240eb802603ac6f684f9035d098e2f08dfa835f02ec110820f0aa6155421a84431bca352c08d8edc81d7101404f84010aa6133c6ea93b30992090c2bc811d0042110c9b18d4b1bca00d4245805f0e961ffc6cd40c1884202ec110820f0aa6155440680c126fe03ac21a8443023606bc7898d77091604345618ac90a3a2b1a0d7c421101a030407581af09a602ec110820f086a110c791811b1b1606de245810d089d06be210880d01d613e4562880d08420304075937f0176004c110820f0aa615540c18181086a046c0d78f471b163c8c27c8edc835f154c2aa86991d763ad426984f9024f122c66c40eb80263ccc075869903063ada075cf3326fe3c9426980bb0442083c2aa8d090302046c67a40c1901a1084009937f198a0ff42c88041018203ac7928f3309a2191420a87f102161e5411e8e28821715542d685ab1cc2501c78840eb8082004c2c883fd26fe155404f810b1e8e03ac26e889b0ff61da4093931b1e26501c2088e64824f0a2c717410b808213441318807082903ae009859126fe3d1c6bb84dd087a105478987f12582561a060c80d08423314009937f0ac203ac7928f47013e17942f480c1018706046bb40c1a6fe043426e80c30082164420a87fb0eea042c3f9874d1a72152406081af1c5e0a2c2ea95710d221a5c02d936e818701042c884150ff61dd406140eb8ace15844068421198a01040098591017615242aa84d1082a1fc44108d031a6e3ccc0c08d7101d60a6c25e84c1001e0034093848f09da3984083d4070891030e08380c2821701040db810b018113b63f887a500820a146c38267115655b407787cc891f)) (q (ReplayFast.packedGroup 6 0x1c8c38985c9036e351432085571b0906de09f928d2b1e088410788031b2a38a40db8e2e9007164caad45639006158c26a8e2f1aee164c145803900be02243b4886925da3d0a2b1ce351af6164c14585630ed221a49768f4e902320447a984db1e6d204627084d51e8d200e2a9855525ae13249d980270afe11cc40884e11c8e362c4018f32902338d46bd8f2710070a2c2458e6b1b3619c640187a08ac735ec2adc037263512e6086848b0c6e2b2a0dbc11b036d028e0518420889b009c23944218aaa1082051c5c9089a0a6c051937f1a59028e2e4844d0182340c0518d2f0072164c11e81af080612e44ee86450ac6156c3ca87992625156e2ef8cff0ab63c422b1c555280e12e44ee86450806172422680c11a06164c11e81af1ce6158c3ca88631021158e2ef85e119fe398225cc403089a158c2e480c11a06204c3388ce7195210d40518d2f00720a2c2c985531e3e12e478884f90c6e3402409c44d0ac6028c697828b0b2606bc2aa889b0fe61d34408940725d23c7a408c0a31a5e0a2c2c981af25d239ca338c5551991158e2e4829b0b26028c69781af0aaa158ca0388111dd219c478f48118b920304681829b26fe34b42aa85930ac6501c4088403014634bc01c828b047a06bc2068ce709723c7c7888ca909f2178467192e9096a5292408c9dd09a6135c78b84231dd1158e2e4829b014634bc0d785631cb239cc338c1831686348a2b1c4351cb911360518d2f00720a2c2c985550ac6113469684db09b213544ee84b9280e10d472c44b99dd23c5c34a958f1a063c4478f824f013e1784338444d8972154c20584cf25ae13249d9844d13ba00842bc84e117ae138c9b18f1706523ba472e92e304f2340c15c82cb1e3e4d9474345638972028c69780390516164c96a44f1a82613c225cc1230242158c69686630899028e05184b91a05028e21e80a31da2388c2c98f1f05623a1c2f1869b089f113c43a40a3887a12e46818e23014615e42e48593102112e6409843d014615dc0d78cff1c463c442c98f1f25fa21d443687a30e9a174c25c804325d5204e21e86371e3d20464098563008606e42d4c25b25d5158e2a9811d02461334696455b8bc23c7a25cc5c905360a242ad40a38146388c05184b908863ba225cc563089a12e469182890b26011ca92456381463974036821d0e420b9c2b1835504ed158e0518e5d06d64ed22adc17f1a4512e60518d54889b155425c41af8b5616b42e481af031634bc6c385ab0b5a20444ee85a91a6e345421a8e5d035e156c2b18553006e113498987990f421efc3c18db91ada34b46e784c89adb048c26d8144902334dc68a85ab0b5a156c96b84431a5a34bc0918037102205143c0879f26261132408c5ab1a6e34542d684431a5e4b5c69688110516113269bc5ab0b5a36646b684e309b234dc4ee4d6d9b3216ac2d6855b0aaa35b4a0391b11c9a55dca0b8d2c9adb36642ad81af0b5616b46b689dd23620c347514dcf804209da6dcc32906863a8c09082f09adb3664022844d0ab6158c6b64d99835e17246c3c183053535b6a0784150b9651a26aace5d00da365a69bd2d71a5912e675194071c9906be0d78d3d0971204621a85ad0b5634bc01b855b09aa20442268695049e36b43d0810d0ece0232696c5551cca501c78944b9897234dc2e48313053512e62d685ab1a4606bc697828d13ba1a6422680391a5a12e269ec13f277934e6144824e835f34dcabb85ab087a3c4c0c081af1a7a34e4091855b028a1e043fb8443082a345269ec4d90886345269cc043089934de69b821d0e420d542d585ad0b524ef421e93b51cb934de10e872106aa16b42d58d230ab616a42268289030234bc01c824f0f421d9c69b8e5d0112015c13b4d37a6c6015c0444d2f8aaa35b4a038d549a5b156c127879b0e9a18dc2eb4d238aaa3ad4a038e509a3f0a2c7354d038aaa366266cc03900ba53ca3b0c7a50ec1331613f828b1aa911362aa844c99571da440247978302112214dcdfb0026372c2c980c11b1e154c2aa8cd9053638043cb8de926a2339c23c8de11be2011cabe47979b9608f414d80130b2603046c78cd9035e3804655840110aa4bc43cb874d0c6e173c2fe8cc50dae37842118df08537336414d4cff8aa61554056847299b317842f18de92b36374a14dc29b1b9603046c780130e461c4c2a9855519b2378434a8df119ce37a427c86410c6e33b424584351bc9339e2a9855508ee4d4266cc593008e2b12662c8550f0e4bc43fc85fd0cde103a655c5530c8a191c6f68f591ba92d0e146888729464ba2455c2410b1a396a437cf2f09f23d0a3e2c12909fb19443e240c18182204c6e5429ba5ae37b2060c86f10260304009959b1c1613f471a829b1c3e178c2c6869b10e61dcc9b486b28537178c04e858d07fa01044558e4726fe38bc26893870fe21fec3fa88210eea4bc418980c50c0a383c293829a95c7149c564c52d19fd13f6acd8e0b2b1e387c020858d0fde178c04e804109f92b1ea51939091570ff426e958d25e64e1a437ce411027004c409886f1bf612e4455937f1e8512e62aa85ad0b5612e2455c03f11563614276828b0a861b3e3d087670d9d22ae2a985550b262b1c3a4803f1156093c3d0879b0ee61fe43a6953d0fde174c78384391e3e1294253842519d612cc66d48ab851222aa563c03f0b26) (q (ReplayFast.packedGroup 6 0x4aac0c644cf8326123a25ac2290389123e11481c684a3089ca3a42439e66566c74c41278c8e0bc2061c5a51c91018e03181271e0e018c0938e1f0186028c2e482430182369c71292b91dde33fc2ef95828487018c0938e1f0b26028c06192ed10d21e8c0218250824f030c05187230e2615542e484b500be133c0858037024e163432092ed0c6e219c66e8d070ece128c0434127899e12d42d2844301864b5c085813f014608841078217024e046c2ab848b0486563c0f48dbf091e3d3a121c2431b5d155e0d785551b36336c5618749021a129c4318d950b26174a093c5530aaa4b846738f4f1e5e21bc09344cf814612d402f85a501864b5c2a985550b92030465484cf1c8236fc01c92e119ce3d3c797886f0916366c6758ced100a129c3b48086899f172406084b50186163405192ed10c621a43a487a31b36122c2ab84cf1b29155e2c68ce71c52133e01c824e896b169422192d70146154c2aa85c91aee12d40608d4525c2339c6548d851af635c431b848b09f233b225ac4430146042c2e48d85195218dc110820f0aaa3374683848b094635c456a8ce7023511465d58bb909422eea121c10d14e9050e7a28b4e8187018c06182430286114422184b5062e384a25ac28b062e3572228c0c31c3e0a2c2288d6884871724060829b0306367c25a8ec68287018c06192d70146083c10b813f0216050c1218e1f1c5e339c34a8e291c6a07ac2ab8564848704fc03192d70146083c10b828b0ad611446b48d6119ce1a546b88d7b03d606f42b241438286164c145804325ae090c2218ef51d9e369c0918e36848735dc09186428287083c10b813f03ce088470f8e191b2a110c0dc8d5102365662061c289051a1acc70f40638b921644061824300c6050c26782891c323654060803d0372042c0919418899f050c12180c30146133c2c8810b008a048c20a87fb0f0a1e8c1278630899f17240608d951b7e011c71241438186172426786490c6a19342678243018616440858045024610543fd87850f46093c0a1464d83020a6a324c0a30b22172401d8649018255546ca46498076028c2c8810b0f8518d62c885c91a8a3544060803d1005133e03182890486030c2c885c91b2a030401e810b024610543fd87850287050c2a981ab2b2e18d2031c063062e133a31acd95037638d2267c5c900c6060c14d80450b22042c20a87fb0f0a090c09184cf018618d4145818b0c87358471b8d448c6b048c02286319b2a190c70c40639c2617240618d9f018200f40518591021610543fa92f10ff61dd43f892bf0486048c69983ff035e152411e8e371d5e3b1c1588e7d1156178c04e93832a7a549c324864d0c020a743a38191036218d431880e500c64dba267c0c30b22172426780471022367c40180c09023133c02385910b92060c14d8803821653fa267c0c3099e36523e1d4430829133e2678e128c8706e40a344cf814616442e480c1007a042c20a87fb0ed2062c98d8d508487030c2c892d70b9236cc060803d021610543fd87a304863aec2678e2f0b92030401e824e899f4b5c717828b099d090e2e480c1007a164408584150ff61e8c12182891c5d090e01e824f1c5d030e051859125ae090c061810b008a10543fd87a30c8634e471746438146090c06180450b22042c20a87fb0f464b5c2b593131c5d15ae75d84cf831635da061c5910b920a6c9bf81831c5e3aec0238289049e550406142438486028c2c88713041e154c2e484cf0536060c18d83131c823b1c1fc8ea9008e0a249ee86510252093ca8b835f17a9158e39a9428848717241218183099e0a6a2abce35037a3862267c591099d090e2c885c9048612d4144828d1aa2060414d84cf8216505a25ac7230e2615542e48e130516357408b81810c820a6c31b810b0857337468384a315a9090e05185910b92090c215829b008a12d2215c42b0b2212d620a87f30e9a4bb2121c0a30b92042c14d8243085700ec02381811aa1090e2c883ff035e133caa9874908561e5411e82430626383a215c1af096a1944215805f062606046ac44cf8b22177c2f08cff1c52093caa081811ae1123e0dd959888471a5421144518886062c75941b7854253aa085c451036e010c2c9810b0146123c267955b1ad1133e96b80430b261364aad8d76891f114496b81b70086164c24784d903163aec144954e891f06dc02185930216062c7598289049e1e6c3a681af0ba618dc7834451836e010c2c9823d0216028c1ff81af0aa615542478e591e1a136c77a840b099e13249d98ea1023a009c01085790c8615fc2398eef08a235a49da832926820bc43e1856b059617b4742448f836e164c11e810b027e028c1ff81af0aa6155427193cb1cf2102c26784c927663ab408e8027004215e4321857f08e63ccc24782f1065209da228c593047a0ffc02f93130f321d243a3879508a2366a247c7c30ad617847b141b7821606dc70f84e31c8d06de0db92d71c5d06de08584d91c3d042e0db85710b4a4ecc0858e4709b638ba085c0a3036e15c49d985a51022108cac7810b09b6123a0dbc443036d042e2c98db31e4a042c7a1448f9e6637142478f62836f04fc0518221041e15542e4856325c2563c94681b725ae32a408d85571006365471484b91c81155e09f928d1aa235146b88d8b1b0a08f42c98ed910f106de09f928d2b1e) (ReplayFast.packedGroup 6 0x5726ae4912f050a43a2ae4c27d0516466a403c80708ad4fde120828500ba453489e908322aa1004052841502464fda92bd13920f2136c8a051eb84fa57228efd233227a430492b91eb23be17b4ade55cf8cf6573a698c7190e221bc469895cf8cf24fa2adcc3972b713cae7958bceab9b2e5457f8397170524d649a8941125a23dc8d18928ab97188c99a94f0a20b4414142828b21c54416882827d22e5572602e859926413afe443803b1d7d4d6602284e326b154c604e9530ab8f010c7c355c58b32093aae1c31d0dda0c8aa33c59724d5150e01d8cff28ce150a3e2c3730f8957061cb89a6ab7f135c3ed55bd814a1ebaa92c7190e221bc469886790c85503ea92940eab77148465b540f846e046cad6940eab73064420955b78e321c441d98f3f0a7e1bd20d6c737035a0fb2868c135099142fe86884d7217d12d60c98521096956d668b94b7186156ce39d83eca92f1a04a4b55b18b3e5562ad7c683067956b61048219023531a634084ee963b31a41cc839d163931a6634839716c156ae06b848098db0f2438c87110de2554c33c8628964331b41cc839d164131b65b2839718d94c7e0c7931eab53565c559552d8422086405c92aa8be31c9439185f1055e54b40578222ab4f07ec1bf55a58cde14a49e341ad835a1a8aad1c7d51b5d56761e687190e2214ec37a5597ab2e29541cd8a98aa671cdca9955998092037aacbc399073a294aac5c1ad29a9561e1d78390aafb066c1da838eaae3146429f55658e3252ccaa993e8aab705449d7555582a20c9aa1fc2f5287e0e3aaa9c3c91a61553e2538c76aa970f0c9b95545803600a406f5541885e01ea73ac0151ce954d61e3814d03cd54ce3958c9e97b30ebc17a8bd8a7eb1c9439194d127ea54b605994d0aa4b15f42c1862ca743101c9d055179656310c1cd8c9eaa1b543459f8b1787322c5aa86d2f5072e315262dc39718b553fe2de8432a74310249d094f181ee1262a76c3731131539639a873719350fa639b83e8a9b303cc03d532180724c82617c6810d0630baa68c5f1055d31166518b2d07363112a59c3c90cf24f32a52c01f055d528e63b8c75094231baa4bc6831859522e64894e718254e862bd93a0a91317bc23754758152029c1114ced99da29c2a36c433089151a62958e98a7e74aac9f98030a8a71a049c3544782be50a2a21c2f51dee50fe1088354a85314840c992daa82f102ca778a36995714b46558e4ea82708b4757540f831a052c0a98092a7e7052c0c646a786d61a9a9f8cf3f0a7d4f76113839d112606b43a953cb85fa525a9dad5030fc54ece1aa835302d64d023ebc7d706fd4c4e2979312a7431604316539b848a09241a95391a7c21a8a9c3d5030d5a0e6c44b86de8b6b16d42ee53838fd61e3c9ff46438c4e190a9bdc2fd071d1d4e395866f0d411bf617c83548d4f0be4a2b46a38d4e1bf4351416182c21d4a9b1c3990d5a4d1e33786dea66f040c111532f8452295298fc4b10a314c669d18518a6271b7ca2981c497c32f942518be0a61f009c0108102a617057c2794caba68e508a043c05f2a3232ac04352fd8e5e14a4a1152f58a5a0e7474c52ed85ea3bda974c21106b11d2e3b1874aa5ab145c28881a127453a5602f8e952b094b4601c948aa5531b7436c9226a51316842d18ffe8aaf15d42b98556a363069c0cf84cc9ebb00e468f805f263d3d5e01c803f1ef93d2ea99879c800f21ac43a92bf0f46001c1274f47a5a2539a7a2c22703e70e7444941cb90761f920e4c1c903e6072a698c7190e2234c279ec19127e13ce627187da9e572e5c1af8b789e37146c2434f0194fa29cc771c4a114f53b7e03a82769dbb14d43774ed1834e0e4a763c4190b4d3b0603c93409d7f4d5c0464eb980ba3a22641cc830946326a1f4c3e91d6b06b43524eaf8d063962756d0c11022437a753c0371f413a8e44488910f921fb41a081f507d13a66a01932f107d3a569d080869d171a0c3524e898076021c9ab88869d0f11e499f4e7d9dc61fba73cc5e11cc1051e0a38e73801e0312735c121024d365e2b8856d0686365c01083069cd3065c09e41d7848a075a3e2c4030f892c1e3288b069ccb4b5c76f47cd8a9e1f32180c24906010c0e2c283029cc3165c97a46758b1e19d2409c22b102513c60af84f09cbb16349744e5b80821fba72cc72b1e71031e01a80c68d37163434d4e4f845253923e1c2290f85133e29084ce9c9b00fc1274e378086093a70cc53b2ac9383601e8e889c0b16349764e038b2e4b22700c58d25f937ee29094d89baf08e4a684dd58a4a4fca6e7c525251115662a585589b730f5c99b4c3f808e30fa6d7c39b29d936661db94889ac3089ca234d598a6a50fa6aac53728d934e61fe938691030904440483f8e7a20fa69bc741273534ce2a992a89a2b345469989af072e2482699c399073a23fa68ac98d13aa0e6c4814cff8b22221a676cb9d09462e8a671c09d1993178c14e4ca98b3610525ebc50508e12d0e23080fb09312b2e2da85b70e4d226e2dd8e0c90f30a8479f486f833a1452421c211041207a2411c0730445204e1f2934b1129204626e84e321ad200e2aa80f704451f0e29094228d67210c411464d8a96153c68c46498bee02dc29d853908e1190e31185888c6b196433e46318aa652ca2b5c6bd05ea0ecc1c7821106a1159611a83f88aaf))))) (q (q (q (ReplayFast.packedGroup 6 0x591c3fe85a31eb618dc25488150e92153c22184351b1254647905649826200c2b23c5510a9e152cb22845d19c959162a6854f0a96344ab21c445086e59066c4963f9e42017c213563d8aa2153c722859f03023624b1e8f2100be109c3a487f1110d58ee2a8854b2c7558f672281811b1221fc3fd87a30876347c7ad563b90fe589c255563984fa56c266cc27d19b158de32882f0a66314ec99856358bc21162b19c7830ee639ce7398140aadb0174ab656318db216542ff42ef84f60cac125855f0f32159c1774e2b816e38aab17c65f0cb61c9a89cc4d3227158b626b9152ac5713742719080a59f4b3c3a956298b7609da951c72b0d5a51cc95186deac4f20643fa46538caa194c393558b84561cdcac583ecac4b05340aa80fcac470e3c09e86c70d82131a9f7c0ef27dd12d61ce84b4ac43186412b8894ac3f0ef42b2561d805211c2046c39d0825022e04680010115586e2e08726ac33053c0a483df01fa088c0cc9450ac2f091416b561584560faab09c3c702a207baa55c7b52955544e2a883d70c32544c163561182ce0632b07c04304b6093ab06c22b0359497693184d524b953f62c2858729fa00c2b05c657098d58263078856aab3556493456079d6a0fb2ad3c3bd06de159219fc7e70fc61f2c3e995a7067d581638c870d0c81580e11c83c3274958061e486f6abfb57f42ec9344abff04fc19255fd8e321c342ed8640abc7059c1ac406380c6004a6a9c23d04fa01746a9824a95e70e6457954db816e39c4a6d8030987b2c9461e839b190d54ce57a8b9b07362df25b1c39916c5545e58e9516aa4b2f145e6852715fd2bf62958afca5df165497753238a3a4c8aa72c2a72a4953162cf95e2a9671cd4a99547f8e66539235bc6b729651bf634586fca7971b1c9e54e4d8b323932353c68b0d4d3b062e28ec0983f0ee4a624c0d8a7651fa5b8cb71183e303463c4c1f86ba0d8c60f4c0d86c23032afdd2f3081d57e6141828921e146468c8827f224557de8c5922304fe4472afac247056d57c6af88af6abe731dc6288397167557c65bf8397171557965148a330966286aaecc0b3070a04dc0d44275812e09d2adec06d2bc156de05a850d0351418626d9060aab34a0426c90deaa4b068cac354eda9da576484354ed89ae138c83f4b9d973a2e929d0c3c9279909d6171827496eb0d7c5ba4ef7a7ae3bdc0df828b21fd3bdeae493db22ae06e4841827d21252e060c98191170109d613a82db1dee4e828efd1df06ba0d8c6194ef7879209d415b87190e221bc4186823705b63bda854c397189d3ede7db90a9051609f48d9540f8b7e09ca602c2a12b0d2c4e589839718094fde1af93f596da0e5c57853a1a7424d7ca07538d85ea4faa77bc17727ea12fc77b538b86d60c1a8e4c5e10bc647225b8cba717160d7c5b84fbb9f7644849c58faa9f774e349c5827b1f754e367ef827d231d4e2e143828121e92e765d184a117394ade9b4938b19c51e9e3d391b922c209f480847a78f4e3eac13f8fba8f4f0a2c3d351df993a0d8460951db972a2ddc1af8bcaa20308bc1148af49b9b02946e650fda21243f426b9100a343137426890089f6f3edc7d3827f2015455e81a827d207d2bf628e8afca29f0a1c13e9190a29b0a0487b510780ca4e327b4cf6904fe3dea87fd035050a409a854d15b050a43c273cd1532102136c8af4adda5564fb2407d31d049509d617182748f8b453414290ec8f4f43d4142916089fb429485884d7215109d613a871107921c6437a95532be216d406880d70ffa19e406980c905be1b2c08287250e461c7c08a811905660b6c22493a10b7a399429f95b709fa3ee449a95250b121e9c95593f32912177c9df835700ae0c4c4078add0f8a3e8256ec08b0ed221a456e95e31d7d2b76875913f227a16b472e480fa4ce39e49688f2b2ab23ff431b8ffa89fb1c441e487190dea1b2c3928723061a0c640bb82230a162b7440784892a4a468411d95e309fa3e947bf8f9b824613649e8480f95ba18b42ef880f27ee1f16af18f9f1f2e3ea47d28f9b1f3208fc2d687c4901f203c87591df227e4adc89c910d047e16b42c687c49cf3499c73c95591fa913f601d84fd229a453c876828521fe579227ec3fd09fa43fc73044fda20e44c48b09157210a43d488885ed024616b41b984fca343203c95b913729da443256ed26715ba54fc7c38ffd1fc63fd47e68fc323b656f256ec0391ae64bac3cc87a1257e1fe443f916d232645ec56e91a084eb554c2da80d101ae1ff413a55f1879257be38c87110de157b619395eb86860c92af4c039010a4c7497555e78de21a5437a51eb9ae647ac2ce92218b264a1a7dcd5e71f723ea47cb82831f393ee6910828904f63ee2910d2211fb9579eaf3828d05020a1c87953f780764fda13ac2750891579eaf390e7050a447aaf3c28b04fa46329fbd3f72bc7165c2c89160a7ef579488295e3050a4fdc8aad08309b24552af2ceb92bc7398487a52678b2616642cf9266abc316fc9a0522184fe3ec28c4d18909c613649105189a426136c9054e799ae600e48c791891cf2461aaefc53503515776aee8f871f1a135c7ca55ddabba138c26c9008abbb3ffc26d8ff6abb71a4483e55d989b24562aebc00d0109575689e90eb050a3e827d7cfc704fe3ebaae9c85f2ba3191433b55c9ab923fb47cf827f1f65) (ReplayFast.packedGroup 6 0x347c40286371d0e1df4028858b0aa2152c3cc87a10f3a1e6c3a48821103a4bc43a68c49095e175c2e981050ac212f421a8f0e897b15bc2c580ad111a037c0f285ff2c6219bc25e8ed49c6718dc71c8e330516347c3ce879b25e21d342e98561056a58c476b4e8f8ac217f2743c5510a96590c2548809902e202271cc6370aa2152c36b84a9102e21b43014ddf8c6e15442a584770952205440f92c10f46590c68f8e269adb026403788050c6e15442a58d6d1b6f31244008819095135b622184351ad5201671f858b088610d46c18f1d00720a2c62495491009021e2a78443086a360c78e80390516021a422c10d0516022e97f87a10ece022a3bec5510a961df471f8637095220543a48c49086a38823bec77d1b7a110c6a18039051657143cc8749189210d46d5477d8b164bfc29987990e92312478e877d08720a2c6c1477d8f321d246248f1d0f421d9c21c8d83021a022a299c5510a9618dc2549551103d026603785a3013236dc2d18e391eaa15442a594210f422074255810d088635f204cc06f0b463d542c587ff013211ec23b8f491e521b5cb2192c108ab21ac964409980de168c7aa858b0ffe02640d584550a663d2222ac54b03ca115476d86d919a114ce2a6854b0dae14cc4228871056618142f18e8e813301bc02885a31c723d542b687ff0aa215343be8099015a3ca42f0845b258221ac9b382b51db51df67aa85510a9e037c08282db022e35f49b591eb0f3239b43a493411d82015c78c4425a6d6359a037c42500de1ffc2a8854b1e0a377c743881510d612ac3be84791d251df6743887d10d61df46b68e939dda178415a93671d99370e79084bd01be136c6e14d6d820a15bc056888d1de63c846b680de9d0f15bc96088212c863bb4056888d1d0e11e42388ef30a163c2a6efc06f1bbe36926ffc1b92c65377e0378f050aa2152c6ef84ab103e1e8ca108e1c9bbf01bc74985a68d673b64a10442580de1ffc2a8854b1df21acc77f8e1d1bfe3694212887310ea20743d184ab1c6204346ef81811acd109678286d70b1615442a7854b0c0a158474984ab102a1d24212843b1dcd3a4e08684471acd37fe03787ff1df23c1436b8e1d0b1637fc6b382b31d06178c30288750f4638c40c08dde9bff01bc3ff8f051c3a162c01c8ef90dae0acc74182530bc650da6e1c04f1bbd1ace03787ff1df215c43598f048ce319c462446b38aa2152c31b86b309523bcc40d88451bfe13849d68dde9a9f15442a596529a9321fc20784dd1c6514c62a78cb488ab15342a58539198d109e2a8854d2a3101be3ff857100de14c43f887fb084e4b043d184551b06353cb2180471b8635bc6ba8505276e38c46a444558a361fcc40b87f1258215bc2c585510a9600ec41284552c8612ac0868def1b2638b44468e269bdf1fec3d1864e88ab15bc2a8854d1c7e58ec0868dbd1ea211540528d7985663a4a298c58b110e360c6a7804726d9109e3fb8845084e360c6bc84dd1bfd109e2b8858b0076209421384dd09c63cd49d68dee884f00ec3fb88450ff61e8c2138dff04a638ca213c54d0a9638fc7a6963b0a62043436d8dbd056a3b820a3c5051e52221c3f892c12c863d52037c7ff00de1fc443f92e503023722037c82100de135c25e406f830201bc96096431e6215bc2a8854b084e389c7168dc909c64b9402287fb0fee1fcc3c28775108a205c2548dff1c6622346c98f6125de385c0dc8146a5df011473082b10bc638227b0c62f257e1b6470b82b11c12338c15c8f5b87760b926ffc54d0a9637fa213c06f008e21fc3fd87a304a501be2c58e3f008e209443f87f10ff64b043d187491e8201bc2138e311bf1109e69f85750ae615442a68549009604c4018809908aa3d6c796406f8aa2153c02b806f084e3c7278cc4271e313d6e05a80b125cd209626b88249e6304142b88f3109c6135cb1d8dc9275a38b2798c1050b163cc2412c415104a12f27a8cf4d1b7a3cb44468f40897b15342a7864509793cc62a8854b0956589c2074f2183c207946ef92ef1d9935b6019804f1ada377a785c6451a6a15d42b9854d0a9e130c08e81231bbe013c0f0803101be05940be88028d6715342a7864509a63c2c35984bc9e1715342a586d709a614c2722c0ad0061370e2a6854f09ae19146e184169bff1b5c2984de389c606046f14dc3904a12f26c4c0a7015a4b0a3ffd63d1e161ffc6ff85510a9a59046c48f211eb658fc40a881f25821dd47b08dc3021a39147a895191e613d4623a88ad1ea13d867b096431e6211dc722d64f05163912b27c54f1741590e2a8854d0bc2114ab1fcf212caa3d6a790d63d1e16168c3ff8dff2c82362401b85510a9658fc40288010ed22064254862f27b210dc73b8f211c8a09f498d563fac823624b1e8f0b0aa2153cb1f5641ac7a3c2cb209643102a1d24b1e8f0b189210e47904c498aa2153c6245643ac7a3c2cb2a9641888a3d6ab1ed63d10fe3912b1ec5510a9e1fc43fd87490f4658f47ad843b088e5902b1ec5510a9e391468f8d89087a594271bc2891c6d546604f84548fff3d84b1e8f0b2c9e3d6ca8c8f310aa215342a785e108a620243ff9642ac7f10dcb1f564faa323cc4b2788152cab15442a58f612ca718dc254565198923c82b27c5510a9a4b0422985e11ec15936960964b90d63802a8cd63d1e16014c2a8854b1ec2)) (q (ReplayFast.packedGroup 6 0x1417942ed9c360b0c3cc87bf05da20ec75842ed86560bbc00282ec90771e64007855d1891003e3df92bf271e0a7c050800f063220ec1794c498f321efc2b382f302423774624817f1ac9312670d8cd905852fde1cc835f0ce52d5e1ed83dd2a560c3c77881231bb9223601e81b9018921a62cc8e551c9921961cd8c3a90c716b42e9483b8c8e3c22418c32b1d3920765998cbf0a5a32e211ec23d1c69201ea4095268e1308fc883423d900e004c2c98709047a18dc7a74807aa7e110477d423d847a54fc77d8ce71e4e06bc2e9886310d21d243d1824f1a3e00046bd84391e2e122c43247ff8b3e1c166f78886847b08f46bd8705088e1c22382c23d1af636d43828efb08723c5c7a78e4d0f361d342228e0500251d462538bae8e0b08f46bd8db5007e167c12787a10ff21c143a88f5325ae3cdc26c844701811d4627184d70ffe37c2382cd391e9d08f66da823d1e4e566c7468f4f0ea2508225dc2b9256d08f611e8f530b3a36d401f809f09761c2422088071df512ee25d86cf807e1b3c127423d847a12ee2aa805d00be12ea11ecdb5103a3c9cacd8e8d013a4b5c79b8403047a1c14094883b1be120766da8401013e207477d823d0e0a20c241dc3131d4908f601f823d0e9e1dbc9864831889637c4241941c903b00fc2cf8807910e1fec3ba930c900b201c43f47ffa6fe3cda382c12302421c12384c01305120a2c75e818b1af51c1675295771e6d19c623b805101bd19562968229278d193629188a28aaf1494a544425875a4ea20d2c83b106101be0378130834306940d041f9809239120a3c19d046207a2047d4ad0dbd01beb22808f03f21c44386806f0e12153c2a58425296211746aa86e7092e4b0c0a3867d0416086407d93ad19f22d5c68c8d1b274610f400c85571bae0d6c9ee8c908957169433e408f8a9612ac2a6808e895707e4037870d0e22195c0a3845d0849051e24b8147258507e60fc84aa8a930d7c9ee41f980de15342a7854b1a261ffc32681f916ae07fc33e85a51986117423e41ff8caa195c43741f98a9e152c68d85490a5e34ec0fc861f0ca6207433e41f98a9e152c2a68d130e0a07fc0fc8d171986346c333845d286219c46318657073619f440285a51be919362a7854b0ffe346c2a68d1300de199c38281ff03f219342d285a126aa345c661851b08ba14dc2408b57017620141ca839b18c620960d3853309962092402d4ad2711193628d864d00de1ffc2a7854b1a36153468986670e0a19f432a865719861174a1985370a3214cc5fb8b570426318ca0f839b1a2e4e2444e88970d4e1f2c3da8c2d25ba2f023ffc54d0a96153c68987ff100a15342a5854f1a261aec37a47ff8a9a152c2a78d130d7601bc37687ff25aa195c3384867834e2096363838e903f1fb41f5481d8b42190240dc86b25ed205e2ba85870cf920562d0867c8fff117466141a1834200c222dc4630a6a11f20a3c21309261462043d61d0b1101be2a6854f0a96344c22d806f0ffe04c40a38087092e126438c877d842614620a3c45b0262051c40a877c828f12ac03787ff087610d421e8eff1afa166c26e81471e9120562a7854b0d7e201629a8cc28efb12ac3ff854f0a96346c337864c8d7f125c24c8719294d19c628885130e3252ba299c1a728bd14c635f86c30b11130e30f92c2897b167426986db2ba1116eb2384258a9e152c66141318a9e15442a58ce4813303dc24e408f8a9e344a043c435087a10ec6be8eff1e7600ec2cd882480df14cc25e806f080e1ffc04381310a9a153c3388da501323bb423c80ad1a9e205440f881b10421e8c42f845b0a623bcc32284c3023a04a474f8249011e109470e46718a6601bc3ff8087026218dc2c785510a9612a440f8817103a1dd44368867087a359c9b48e83262e39741428e570baf0b2c7604533886a01ba25ec06f086a1ffc04381311df21ffc71c808680df021c31b806f0ffe15442a584a9102a205c3a4886d189212bc78a406f8ffe021c098806f0bae3b9c25e85331c41175e04386370aa2152c6db45319de63bb46d280ad1b8512f622192e10a6112be36b8602826318dc2c78d4f1d0e205440b87490fe63124972936d110e010425e84af081e135c44381310bae10f46ba45d79a92116e2a6854f08f22012098cde31ad5021e3ff808708b63c1425584dd09c6135c7a68df91e8204c42a7854b099214d468d866f1a3112ae2a7854b19f1116e04384ab1b7a11dc79684351e3a3124400880b08b512ae2218d830aa2152c08684ab102a1d2462484351e39116e22d8d788a63350c6d58d930ce2347a213c8191001021e213806f0ffe021c7a6853109c21ff40298df8810f109c03792e1088638fc0438dbd021a360a213c7ff0b1e15342a78f050efa010421388251e5a3d042eb8f4d100b1414660477d9e0a1ffc6de8d3f0b1e15242eb8f4d0a62138c6fc804f03c2060c0c0817d02e23b146c19475051a037c0828ebe8baf13742984427808238ec21344bd9b5610f46a144af895e35ba22dc5510a9a02942f6845a895f06046f34099ac9a590a037c06f0ade162c3ff854b01321df440286371ada377c7438e33097a389c99a888d1c5a0ad470b86d9095e078429c8dc909b6342a257ce871c4e02b402885510a96037c15981051c1212bc2f1881710da58c225ec58b0efa20147198ddf0516) (q (ReplayFast.packedGroup 6 0x14ec06a848692af255c42489b513ae009400e802f00560bc46d189c9139a26f44e9851d0ab1255e41c882f136a275c012801d005e00ac46d89cf05e2368c4e48dab12ae26e407789cd07ae26f44e9873509664c8c28e8c69131e4e5c482942903f6122c27f4da38a6a37224e7c407081253c246dc8db139a129c25189cf1be226e24dac9b51b6e273c4e68da3120a10142048df11372128c46d8ddd81aa12026dbc9cd1b6e101c20484a11bb936de25388da9b4727346fa89d30e5636dc6d5895707ae1024205854b045214b4a118849109e2164a818da29beb36ac4ab84070812182430c84971371375629682290e5e3754a4894229be3101c2048d7c9bbb53c44dc4dab85b636aa6e1cdc31bba248a2a8c54b0aa228026f3d0ff0516455a6f1c20707f1377e6ef8a3f0e7229226efc7330e6a28ea1e2c235078a4e926d5c2d91b5537765228521146d3726204840b1cfd370e6e185270a5a28c26e1c9190a3e24526decdbd0a5e14b450a4dbd921e14a448c4db78d0227126dac2f5063d36ae16e8d931372273c25288da9b4b0e6c37040c5880a101c06284489b2718ac6c94da3931e1aac29989c89b27101c2048101093d363693e84d921ad121606e84849b070674a5d4d79921e35e42028409090a27826bec61f092d1be6203840901ca039c37c4d7b846205440f546f993f21be44af4d7981ba27826bac197029a07aa6b7c65f098d35566aa8ba29adb08c4a664d6b8a5e2ce26b3c3992b492bf657e95249acb589c2564d5595ee4bd45d44d5386da4f9a6a7c0b508e5352697a8a509a8751d499b4d3f97322e1c1cc8bd298d70f1c0f74c4596a2322c68392f51a1d2d8e2828540963f31145b18b1f073a31aa5b1c39716c534ee5d884a3179134d60a68d17878e0c92689ce71075e536a673d267298a44fc2c6913c81f30f7c07c80b5044533963a08d8c886710cc2bb84729983503433b4c638c6a0c72624c0f701e211ba60bc041181716442d68e7c97ef29bc1af8a6a96cf2e541af8b7696170dcc585829e96af40d40dd9082958f167ca80494d8b7624ba499c53b090d24be0b38ede91f32b1c67f485184725842362c6c5072520ee2f9850908e120c673882b1071d20a6b1784cc8ebb141426646d383220e6c0e346d185163d720f6c0dd03d91ace23d94248c971dcc3d092ea8bd701042cb953b28410996a9192bf0f325082093c7bf047e191c09087950e8e099409345d18cba0c1a2b4c2d12681157e1d788788abb26e44998363140d141e025964889fb08441c743e3a84613a4414884a879f1cc40c9852708250e8e39a9446873f1b049bd42918f520a421b2c36326550cce38c87230e222b2c99e43318a0e131a125c59904950cae8c484fc85e326d44d9803085df04a4b1b42ed8e3e56f41ab42999eb2542418f425f8b3e164c907425b8b2e16442cd9286817f00fc975951f017d092e01f86b2836315dc2b785dc818b15ec2b985dc813715f42ba85dc81070f1c15b4067848e585a030c2f706a10046a4381e6801f0f641ee83cf058634d411f8e1b001e3b2c15882b5078e0f247408da31e0655cc01f85e328424d943cc87a1057a4afc3df829f00c23c2403380111d620c546ee8121024e0ce412f82570eae23e4497894d03620f9436893b48023178ca108799257e0a7c3ce92f10f3e1f443d087730f7e4d9415d82bd0b3200fc13d801080cf01847848e1b001e3b2c15a8da31e0650843cc859905623a042f1803f2ae60b0c11f83db07ba3a74a95830f16ae3bc46ee84030c8a136c6a980668023178c1bc837b0c8e0cac1788011001a04943ae80830136089c1b2409b817e08ac5864061801e3b2c1588e811e06178c15a8da32ae6386ca108799257e0a7c3ce92f10f3e1f443df82c326ca0aec15e8599007e0f2411f8d35079e0f741ec831106360c5c74e8ddd1d620de41bd812104f60cac17885690c961d1c03080830362583a041c2050fd621640418c17285e17fa041c7310e560d9a007ce1b05860f6c1ef800f1d0239c41598eeb1e06368c2f08599284255cc01f94390f421b2c36c87731e1222340628ddd03560e6c18c8313181620c4758400f9c360b0c1ed83dd001e0dcc74e952b01063bc401f809b1e120c341898eb11bba09ec0dc812304b6092a04dc00f06e63a740418e1b007e0f741ed952b1de20b0c2ce88510c8a1e643d0879f0f4a1e0c42f87d11c1a37741858eb104f6026c14c86991dfa111c21d8d651dca16c4a604299ab260d9a04dce1b001e0dcc74e808307ba0f6ca958ef1007e21443d087831c1a37741858eb1058609ec3cf885f0f324afc322859d080655cc11f8bf701361e54130829c81370f7c1ec829716cd003e70d83db07ba003c74e952b01063bc401f809b06160c341778ddd1e121e843c18e0c81370f741ed800f1d3a54ac77884031c36020c01f9573058608fc69a83cf1d6209ec12587990f421e7c95f87730fba0a6414f82bd057617ac176825f06660cc43ab809b023a0c1c32c8f09073e06d4102885907c61b4c1d0439f874602fc1cf86d304564dba176ce1b05863ac413d83db07ba2db2007ce1b05860bb40078eb104f60cac126855d0abd003e1768e1b07be0f64007886b05de00fc01c8da30142359408b83191e060b9478485e30c5e58c2177ce1b0ba24baa007ce1b0f7e003c2ae856725d6) (ReplayFast.packedGroup 6 0x123227ac4850b0a15cc33e8409081649e4268848d8a820dda242c5850ae619f401288f1080a101c204840b0a6626c4480866f0a5e49e426c89a7219e08a40c08449133e172434093e286ef1014204840b24aa49dc26b927a86431af41db93cc84f31a0c1af86a0824f0d8c208411f937227c2012c127004a23c408f8919121e07d417882e105be247425388cc824f047c13c8d83064228545188523024d0c8613c80251af2360c08f8529024d09e6204840b122209e429e8da90e1a23c408f89e113d607d4ad382f084f3146c29b812683eb1ab41178d66824f23c408f872b0d5a0f4c511812713e628545088a0d032a080c4fc81f510b218644af8dab07324f120fac84f106a1f84a11944103ea122c27a4203939e37c46e44127880e102c51188f1023e1cac35685850ae6244433e83d3081219bc0938a271c7228c432684b30fc249e49388859091a38345008df11475049e093811f0d5a16142b989110cfa23c410195a5045a08bc71688e484070dc410141279446047c2c28573122219f41b888f1024e080e1cc81510641049e99186810cde1cac35695a50dbe08b4117889711ce36aca8189cf12c618644fe411f9222291448888f11442047c51b93231459047e48880251246360c29b89f6805f12144fb40258b0a15cc488867d06e223c4017802500561604202857b0816064408f8a21024e291439a82292846212442588530f161fb410185511b560abc4b7860d060e262c13c8377038a04fc8478257129d0dde202840b06ee0dd48df91c309ae4702306c11f122215446d5896f05e223c452282290e6a288409394231092214c3f682030d52102420586b5146e146410982070f6a0da4306839506ee0fe494d82c5141518362a8811f122223c45108127148a08a439a942310961e2c0c885850ae619f41b881c5027e0c822a8c8f11222047c52282290e6a2884093942310a61fb41cb883f06c6253a101c2290e6a152c74183d310ae080c4b78dab072e0faa101c6190c1e282c6f88a4c824f14ac522411f835636f43a5811f0452285208fc11f0aa21d2c4fc89f3073623c43958957024e257c6d582030c1a184430a881f0e96230c1cd88f10e561ab41fd88a10dbe4cb46d28669260d080e1cd872b0d5a06441e9885d270e1e443f687d90cda071c7198f45139236ba093c39b0d5a06441e984050812186442e87911d26071a08fc74b13e60e6c478872b0d5a06441e983fb1b26273c6f8895f11c6286c11280e50c1e2274101885d270e1e443de87d90cda071c7199371058e36bc04e803d023e0a5c09394f8913b4b6c50a474b8b0a15cc488867d11e21d2c395839b0d5a19bc36f88a10fda22741ad836f1e8a0bc244ec39b0cde1cac35686df112e1f4c6d782e706451d2e2c28573122219f40c886ad11e21cac1cd866f25461b7c44b87d31b5e227c3c7889d111620ac32a813f262613a427381c927fe08940948dab05e20dbc0c08041013a09041fd8407145254c47d6914700be1d2c0424a2991e250147dc85c91c721a724abc91112ae1ab44fb49579222255c4fb852f13c1255e48888f113ee2784395839b0cde1b7c45087ed1ac20bc417089f112ae244447889f713c2278c395866f0a9e514a488c911081634cc6d189091222368c51f8a2913d528fe4888da313c127ce74f88f0922327cc48882e31462239c6f884a313f9244651f89111bbd24de1b289369bbf23c44f0932313c5292628e89e0947f27ac488c9f311e224440ca8371080a102423e84810a3637e429d80bb13721cdc70d8412922323c42028409122228cc48787c30a42212c3c58481017609444dc4a33880a10245194911880a10244888a338a7611f2488c8f126462444514cd37147d27ce47889f3143628ec5199323145127ce4f98a49146212844fe89cf094e239a524cddf07a623c42a686b5149238e450a8e0d10b21f8474e4ea589664c2a74ec405081211f4513851b114529262538a4909423a7274fc68114193a764e788f113f24c8c4fd4a4991e2238c99188e493e727cc4f589f1094e237a51fd1a305e127ce4e789db13d612844f848f191e227ca503c58d260523c651f8e9d1492129c47884a1139e281a74ecdf1140e28fc20284090946120406b88f09d2702ec2404e8d880e102420590cd0916431a743c405081256aa3e1c7350f853a0e3408a2c9d0351bc6b04e57875e0bd418e4e4586ca0bc2190c585005e36ac178940504720dbc1dd83f906421c3c98883069c7f0d8c97a4e3b8e86587a71cc681144d38d61d894b89447153c2a68a229c13039c0728e089c670e6c9fe4e2d85be0bc2713c5331361388606e8c6a9c3b0e741e74e1bab8224623d6c6510f59385e0af875a92cf0f441eb8dab12cd1be607086f89c1b18343078e099402364c4b34df9923214ec4f54df585420b926e4ca1b094e238a6dbd48d2c2932ae35587310dbd275ea638dae93a7085c39349cd9b56257a4e4c03d28151eb6094837305e61eb49c249c5894a4bea438d5d310e126f60cd838a90374afc40d49b985c20bc223fc0d708fd26d627c848513cd263e01c85991caa093a27ec72f19550d4e17a835306a21c5c27e495b8b2e221a4abc60f0c1a256c6c989da920b165c30092f3110d236e38b86f085e3273446d89b513ae00bc012802b003a0bc44c789050452255c4e2498f880a)))) (q (q (ReplayFast.packedGroup 6 0xf9a1d1c2b503d50dde14290ee85e316c438442c980763982101c5250a5e14ac69041fb8452089c1128aac82bb092412386c707250566113822511b1047e28c85130d76151a084cbb915f62e3c97a8bbe81ab12fc0f340c58d123a9205ed47708a500be38c86f280570e749e240258e5e508a00ec01d1d0e00bc00e8a33005e00746d18025005628444878521142900ae015851d0a562452015c9190a4a28c2012c02f003a368c478802b017a03144b38e3911d624645188e09144e064c112854d004a2604752815f021100961b5802f004a269c1d9802f004a269c2b5938d05965012062c7350ab24f7c11688cc817b23c4508890f0f862852015c02f003a368c47888530fda00ac08f80d5017a031450888e3121e285437c83a312f6056449b82f082b308e41b68158817b035401584b3017905663a083ad07f102f6478802f003a368c05e8a3081ab0354478411f805e00746d180251336268c259899e8057214c3f6802f004a23c401589a71a6e0bc41b2892a805723c401580d5944e214c3f6802f1a6e0bc41b2893a8057212441c884d111620ac419802f003a368c47883fb0d0213bc279815f005628544638919146226046e785570bd21bec35780d50d3a139c27285ab0b2201149e140d5805e199c1d9836b1b6900ae015802f003a368c47880bd90a61fb469b8e45127d00ae01580bd109a20cc478868109e607ec424883909fe1cd40af84ef11161014203811f0d4a17243cb80d4823f00bc69b88f105e20d8c24588d1005e101c20484a70aba37c424c898504264bb206ac667080a101c20585c90d3211240c5832a817b238c25384a3143637c44fc402b909220e4426883311e21a0427981fb0a021abc27f85e90e6a13bc44583fb0d3a16ac01588c3017a16449cf840e817b00bc36583fb080a102c503925e805723c4340884d11161cd441984ef0d3a16ac424883909e607ec28086af0e0613fc2f4820110a61fb43da882b07f6139c27280450b221fbc3f88795047e090416488b71b560d94459401d805e0094478802b07f6101400e84090816264c4f088bf13d603542998a4913c6080c340811f11be08b42ac884d106620ac1d884f3121214fc06f815902ba496c8348041017a1d3c3a383c90ede1fc492087ef111a166c273411f93c627ac06a8a49139e276c1bb83b1109a500c250811e876300944c9819b005e23c434080d513c220cc75292ed12ed0dde04b810511e2278c340820313d6035452487350816102401289930a66101420389090a7e1f0c937925b200a213402f93011116166c2c8869c8407278494880d5804a102420589930a66279a062c3d107ae2732017c025080a1024205802f13c2266c2998a15040627e425180c511c6150423f40c5881210142518ddd11c500be24683b109b20354062802f06ee16142b9867d004a23c420284070812102c2a085331202269c2bd89970916432c0c08449133e172434093e487630354062802f06ee16142b9867d004a101c204840b24e2122c2a08533134e265c6f894f10aa1035601788f10cde102c2048025136214cc2a080c591e2101420480c50cde11f44fb40c5805e16142b9867d01aa102c062927e81ab0094204840b1b8636f471340c5891a0ddc2c285730cfa035424580250812102c26880c5132e14cc24240c5880a102c9ea81811be2031206ac4070816035426e84d724dd0356203840b24e2134493a402f81aa1014204802f08fa27aa017c0d5005e0ec46c183770b0a15cc33e8025080e1024205852924ea49fc24584851be253c424c95e50416129c46f939311ad12164fd84b313f900be2028409005d0ec62c080d5891a009447884850a7a13d433784d709c626c4522819b076208c40a88e8d03ce282c06a864c89eb121429e848d06ee16142b9867d09ea1834203840b24e206ac06e906d013e4564022848b10fe20143f887fb0ac21d243c28429001a0502306c48d080e16142b9867d081613d493881ab06ee43540f0906d013e01040c09009021a017ca8a44f5890a14f424683770b0a15cc33e84d90c22101420384090916432c0f08480890b0094204840b090912360128409081613d4306848506ee23c42028407081618543378a37148a1234926848b1416273c326cdf111ea129c526448d8cde123230ac5850ae619f4202840b24c2102420392510c23185425986111be227ea308c9fb139e23943088a268c2b27f44e78df11462239c308c4a72bc9183627a83770b0a15cc33e84050812102c6c1858124ca26d4930458191e21014204866f005d13d61bb85850ae619f44788405081613d42c0860d0c2219bc49194170a4a123492d4611880a102c932926109f2245429794168c1b16142b9867d004a23c420289b1134619bc29192648b0316142b9867d004a23c420284070812102c29986bf1362265c337925089eb16142b9867d004a10142038409081613d492885410a66265c4d3857b939e37c42a8c8d7094e26aa27ac02511e21024205866f136214cc2a043778b0a15cc33e802511e21014204840b06ee494c92c866f136214cc51b848d896628b2242c5370a66264a1bbc5850ae619f4204848d090a102c93c84d106ee136486781e120ce101c93681812006043402f93010b3e4542246c4850812102c26b84e302a24332242c5850ae619f424284f509ba) (q (ReplayFast.packedGroup 6 0x14063c782470a022694281c5e91c9d1406046852d0a5e284a22ac1f30572091c95e82b6876b14bc4dd408d8e620644123808c810f139401681ab1a2a26bc043819109ca27541238a410e7a02362f48412810f252c0438a410a4228d44fa808d1412057625184a111e60b8c525408d88ba44a413e827f1fce111c91f4087848a13944ea9197148207cc290942b146a1f8c4fa87b508ba4fbc504402d89ca07cc124824702ba0e341c5860d0d52063c0cd808d13aa252c4c48a3512420d7412b802d010e15142814087907a1f2ca738a2a805b07cc046894b0c1a262412b8249048e0e2c0cd892102ba28d41b88575048a112c15b84550a8a021c01690f10a024afc4358e0321d61acc34a8324805b021c124824702ba0dc42c38575048a0ed48b8802d0cce0c9435993b722da56fc8b741cb83964e122a2c52114811156122824722d643a48ce83b5a70a16640e5d2bf08a9023612482470716066c0c7860d09ca07cc04686150c76095c1da890306ba57d40e58249048e0e3438c838b0336139448187310896057410985830c2207cc2a283ed0fc61ed49f792c3121515161158545119518461248245048e45fc8b890f12316021c2f180a50db21ebc8db83192121072e0ae8913122e147c42381cb2881160e30889128a03091412390e3270a43b21dac1f309ca0924123838b0336023430a860d0c76095c0ae839d138e149c1da82b7010f05741b882490aea091412390f5230245d48da8087235a17b405293850f5e4afc84a87990d66193c8d443b582ba13941ce89c70a4e091c36c82b7005a0ed40ac80d7136500b60ae83710b0e09240168245048e438c8b3917122ee166434a916d008e2c1c266916e876b139412382b702ba0dc412283b521e243dc34a90eb0b2e021c87693851366226495f95ab10d6271446c4087803a161c2ba85830afa021a1dac01d0bc6091c15b80bb02ba0dc42c382490aea160c122857d0b320ed48bf91830d2a45ec3278799257e4e148be808788f2021a1dac15d09ca271c12482470716063c1c686a906e2193428088410f22070c09f83b48c9b194495d8b068c7725cc1ce88fc8c2b24b41ce88f6811b13940f98615011a095c31d46158492091c1c5819b0c1a05744b9897d0c2a23f2046c4e5011a18ee12482470716066c0ae892d127a23dc30ac5e9079d0236272837102ba0924123838b033609148b5818f03e6023448189130e620d741f387eb0fc61f843da93ef0c222264a2046118a462432046c15d011a14bc2938a0e811b13940ae8249048e0e2c15b80bb031e18444e3873101191846122919909ca057412482470716066c15b86110176063c0e381590a8b035c2a2461181760f3c12382490716084c1c6871903e61e243da883927de21ec4db844b258518361248245048e0e341c5871725d1182e10483f88bf7233c25389448bd302ec15b45e7849209146a94585848a091c8b5827d21f5160611c93a48af70d749f3897e89cb09241b784e48a9b0dac19cc249048a4f9a19bc37b066e0ce49b741f383e60b742a645738e7e19022b5c917072e26922aec8d911aa0e5c465454d8a9a07cc033855d0ad627fc25288e88ad7129c25088e08abb07cc03388ed140a128c51c454d85b607ca277d18f245209fc89044e789de28bc273891689df13bc489851d121913be290852b141d139e2928a12896b110424044859bce3da47b343b5902e0c9212ec3992c29019e080862b00cd06960d288a283e7259412e84ef11f607cc2738955048e1cf41da896d091a1cfc4a982b7017656e428d85210dea1aec4b043b589ce255439e825d09de23ec1ce852d076a254c0ae8961079e11fe05d95f4876b0974273895509de23ecafa80bb2b71097612e83c912d9097627783af12a61ab447d819109ce255439881f3072a089c3178d610fd61f8c3f2878f0fa621841c0848504a251c4996881b19c507ce23f896d0a9a23ec1da82490aba07cc192831f096a25920f9c96d09ce25542a688fb044e15740f987e910ee1f8c3e987eb0f1e1f9c445839d076a25a439d88b9047609141d78953032236bca39856b06d6249404d895112d6173417482eb0d061a7c337866d0ae615ec305825d1cda540a2bdc7870f261e0c3d9829d000602740a281c08ae7179c2fd863a8ad7139c4aa822703e61fac3c78249064604fc24293fe8abb153447d896d076a09241ad831f06460ebc4a98191027e139c4aa839d044e2574297951c8a9b0ed412483c702a20c921dac4e712aa11fc4b6854d073a0e6447d83b512a515362a688fb09df0f1c277455782a20c722a6c47f12da199c27389550aba25842ab854c8abb139c4aa896908fe25b4333873b02ba254c35684851d01155e45087ed1ac115362938caa876b092412383b5137911fe1e482470a9a11fc15b455181ba57d22a6c4e705c913d606982b689df091c15b80dd12b1139e124824509ce354c4a844e786de24944b584e706c20b844b4809b0b9a0eec90044e786de0e5412484e5863e34dc40b415d834e057225ac52d045204fc123831506de25540f987eb0f1e38cc25a89531e7e2582246c249048e0ecc9f544858a5e257223fc0d705b62562207c7170e1e0e9c6f1838e8817333c65884a119a5102615a943c880f07840569454880b137c26c921e87f7082c109841d251607a21d8c73128de) (ReplayFast.packedGroup 6 0xf5c39e942b04c21fac3f180e501da1e3c42b8687233a09148748599038e09440ae802d0d9608ec98188b103822302130d42b26960b1a047c15d03e60a5c0e382510a9600b436583d7049208ec15e8261053e442c15f808f0e7a50ac3f182e903220df4458885723ce1a142cc930285d350ac3f187d303e6098412b837f0d620924885802d0d9608ec8f38599116a4c0a15fc1f304ae0b7c17085fa853f07cc12b82bb057a152c1eb8379066e1cf40fb82e112590946117822d0452240c16f88ca83ef1cd439c8a46838f055c4bf815d03e60924123802d27d6269414a847f038e0a5c46486cb047609144a0825722f243a48ce82eb05d216640fb8fb3022e23a469b89cb26060d7430b881283ef16640f9825704760a2c01c92eb0f321e743a3879525e203b402f86170d0e17fc6dc87bd0b65071e0f98245207a095c4a041578bce07dc4e5891713d20924512854f044e091c01693eb134a06440f982b70176035c47480e502ae1facb0a87371479055e01681f307ae0924122878f040a071c0ab829e83ef0924123802d27d607dc0c78251056e035c15f88ff1196065425189131ab2242a15fc18f0492091c01693eb0322064c46a89a1094635644ca42518492091c01693eb1322064448341f78bce07cc1ac80e503ee2364171837483ef07cc1ac80e50bce07dc46582e304a107de0f9815d06b250ac3f5878f0fc61cf415d80e901da03940fb854b038209140ae81f3057609248bc82bf048e00b49f583d713220dec42b867f2bc5070612290e9049245e401686cb0476091c15b919d0176035c2f18599038222bc302812100860ed6978874e86b3179c1248247005a4fac1ac88ff131a1cf44c882b701761154209873f09cd0d662a585e70492091401681f307ae0ae412383b508020b9439f82b70176551427383cf091e08a40e3875b0f16055c3f283592856520c4e0853513a2271c99189ba891f4f1448143cf8f121f8c24783ce89cf00b428d86f50d76139a200c2e30aea09142be8247056e045c2ee95c8879f50ac48143b5925a1cf488088f70a9600b40f983d704920914123942b0fd60adc10280bb02ae56e414fc3590a36520a0aec4e502b907264d484a711a905760ae81c913960a7c1bac45513650a7e4e882e3048e00b40f988d901ca18bc2a588bd125a1b2c1eb82490476091439a854d12e6095c341916b22ce45d487182c106ea0bac30185990f721c2c43586130c2e1e520e4c15d0492091c01693eb03e607241cb891711ee0a7c171855d01ca247c1b287e30f6a0b0412b824c853f05740e4839704a31154483424d8a9a23f20e4c24721f609148b585750afa072422a893104fe17748eb41c9848e43ec01686cb0c5e47642cc860310e621d43fc87a3049a091c87d824522d6161413f8fc123ae111443f91d082bb0924123802d27d626941248247005a4fac0ae898d0492091c01693eb125207cc46a80e511fe08a415b80bb04a20b0412b897103921fac3bd811304fa0a041b590f884a324a43da87e303930d944d6415d8492091c01693eb05c611544c8408f83e6095c496408da8565854474408790163732016c1c9005a13941718454805b072401684e50aa2345404389031242232c398822b07d61fac427891f122e18442ac4087805a07cc15c84e505ca07242a8857b048e0adc05d8d150c5e021c0ac808d135e23cc0c880e5011e057408985850c2a54dc958860282bb13944ea82490eee1de43c587e903820f9409f835b0639023e0f9808d11e6039401689af09ca27540ac8247056e02ec04781130eee1e2c2a28250811f00b404681f30572139417281c90aa215ec68a862f010e161430a860310d64b04520815d1b9902362728159005a07cc15c82e5039215442bd8247056e02ec68a8087011a26343568191053e023c4e8856313950a7e0f988d901ca26340ac8247056e02ec08987770f160ed4369408f8c5e161430a95372582274443589cb0e564bdc296866d011d02362728159005a07cc0e485510af6091c15b80bb1a2a021c6b083cf0fd61dec04688d501ca044c2c285ed014a54dc3d8829e811b35843f187d30fd61dec3c783cf09ca056420081f3047602340c88daf28e614b40e080a52a6e23a4090880b01ca044c040807f0e9d15ee2728d15125a252c49488f7011a14b44a041c9839213944d941c9805a072427281f305720b9412382b701a6139468a89f5132227a4483852d011907264fa802d05c6091c15b95450356160c4f483990c764f12043c02d010e15ec2728d15048e154415b89f507320722326c54d131115ee272864d1a29021e04384e50af6240c326c4e50bd3091c15b80dd136515ee043857b124257d406e89f48af7021c398857b0fca21842f495f50c2203744f4863b8a52277a30ac2452935184648b8529121918362a889308af7092412283e728560d6c2bd89408bd31cc401693c5134a28f49b18a128b07072447f450191fe0adc0e4c0dd1321021e01684e503e606ac68a80870a0207f40c8898d125226946b0852d0fd61f8c3f2878f0f6a21840e48703058e095c281c54d12e107263988249048e1b7c33382b7017657fc0e4450189ca00b40d58d15010e091c28087eb1ac224b44e5852d056e07cc122854d12e6095c8cb919908f226ca280c78f09ca00b40d58d15010e091c28085031395))) (q (ReplayFast.packedGroup 6 0xaee00e9328855b007415641d7803a075a14bc01d26890a5600e92ac847700749554031803a00c2100c01d0b11056e45686d70ee21dd442f88750cee159c45341258086543a076c00901da0c5c15d800901da0fbc1ad82b5024a0e541248245048e0f2418a815b21ee460c82091bd1cee45dc84b8043284204842cc85e30f321e843ce92bf0f064bc4a90814105d60dec0dd820113a20ec4527420183e608ec3418201117a27543ca872b0c2e4e1a100c009072a07cc1eb873707ce0ec43f196090bfd056e15d80ed00120fbc1d783c707920d6c15a8125072a07cc11d824505d20c0c4dd8a1d143e2664462890d0e6e0f9c341866d0cd21ab43f387e3067e1f2c3da87d302420d04a39820102b60a5414b82c70c2e1e1c3c187572a7200f4813430385d2002407683ef075e0f1c1e4835b09c20c0c337892113aa26bc8d18a40860727442088a3c85d3002407683ef062a0f1c1ad82b5024a0914123909520e6405c84485e328421e643ce92bf25e25484ac682e90662274448f938306050cc6337943a85d300241ca89bb143a243439b938307cd0aee15d82e8860700241ca948f07ca291c11582e311dd0aee00480ed056a0494122854d07920c5418b898906620aec18190f70cde25e215dc249048a409c81c901705764102198c249048a43d48c09095237a0aee09082bb1c610b069b494810c010aee3238bd481db049412282bb21ce0b0400482e906c60eec07642e98a9a261a15dc009024a091415d83310582463c2cc82b5207607cc15c94210f3a4bc47ad8245048e0ba48b442c180120d841ae83bb13a10aee00482b5024a0914123810505c6026c15d8289207e45cc16091b88577041415d4331867200241dd898700120ad4092824512e60d8c81d918f0607166401f800928420f241e383bb075e1e843ce898911fa25cc4b8877325e235843f187d328e60c0c082953c860707cc15c82e505d318bc97b42bb848a40ec873918f2b3e0aea160c03f2b3e54f215dc24521ce00fc123953d22d10966023954d0c9d058632787a10ff2396a092c1f304ae049400483c90c99049609282e1001207cc1e382570a9a25cc47e89871c7e25fa092c2e903e6096412b82b900120f241e383bb075e0b940b083150136153404b8973131223f44b8898305821cc41138d610322183c15d82950fd604943f141618aea15f42ee81f3057200241dd830305c904963568009072a1f4c1bf854d117607cc1eb823b251a01bc4c39503040a1a0409281608607091404b8fb885d30ad400442c1848a091c15fd1051f5e3e6215ed03b04fe414a14fc21513a5098611484fc84bb08ac1f642518e620972126c725066502362c3808c83fb197c19841f786da21420e4c5931c6d05a6056867080c305a403041c787664e3207ec01d057207cc07e41c1879a30320cac03f2a610576ae58098800f166400341578cae3992074c3d50f990236345830280ff065ca9a402d81fe5502004c1c113d2055c07481c1005a023439f800926760b8c1708247056e02ec4f286b5032a152c31786cb03e60f5c11d88dd1366230449880e5045a50ac3f587e30ef608143e98113264e0e04040807f0c2a049414a83b50c0502360ae808c81d303a40aec24709ea0022074c0090c1a03a400485e902ba0d6c00482490aad05760ab815d03e6071c99587e70fc61f2c3da81c9038215344ba41c981ca095c160889506e61c1c19e41c793d207062a8800882bb00242a888dc82af00240d58249048e00b49f5850081d30b84046c02d001202343a095a6811f060c192408d83e60ae4172400989ca02341ba8247056e0924123802d27d600242b5808d011e0e5c4d480e9094e1572074c249048e00b49f580d71321023e1248247005a4fac004856b011a023c48d408d811a00240ae8249048e00b49f581f305c20b8c2ae80e90ad6055c47f88f706e6095c1ae88470fce1f8c3e587b5067a1c1c44a415783e60e5c494825706ba211c3f387cb29ce2672074c2e3048e00b415b954505c218bc046800902ba09249f586cb03e600a412289cb12062634496837304ae4604872860310d621d496087a30c9e45ec338847b22fa45fc2909536811b023407482e112e60dac076c33912e503a604684e506e9023e253890701ae1572046c24d048e00b4004824927d60e5c28140098492091c01693eb02ae071c004897111fa02344b9873d011e1cfc15b80bb2b72146c29086f50d7625f2047c45512e9023616f82e111a6129c4c14009838e09440ae8249048e00b49f5800911fe0234047898d05be0b840e4408f8492091c01693eb03e6023c12b8928811f0924123802d27d607cca1582610fd626440fe80e501da03a43c781c0811b0924123802d27d623fc0e3815d03e6091437f860f0c320af44d4899505c20b8c4c682b7011a02ecaa287eb0f1e2264267919708ba2682004c15d005a1b2c0f982490476091414b808f22f243a417581f70c2e46742cc8605260621d4004950a83ef0924122808f22f205741bd837903e60a5c0e382510a960f5c14f82bf058e0ba439a81f705c22742174c7bb0f72081419d870a857f09140f9815d01de43a401686cb0052091c15b919d0b321814435887525821e8c6e6864f25d6465c8c980390ce2045c7d9429f84920914047917905d605741bd837903e60a5414b81c70a96) (q (ReplayFast.packedGroup 6 0x8f42a982650afa07842a086cb096e004c30586de896f00e421d95b11e0e3bbc77485e10916017c3b2931a84cb10841108287041e12e40f6823d096e0c4c240959b2b623a147678f071b4e099475044b9888219da107c20f043a08841ad818c8843354421080130876388c02f84b91b96110470f864d007607b411e85530dde36540f085411c821b2c3028e60897308841ad8d3c884308841ad821d041e06346a88221051a06bc2e481ed047a04fc0608d950846387c47c860b0d32391a110c1ed047a1c8c1108713041e155421085431aa236542e98e1f088210d4ac780131c4638a4720811b0c8212e22e9c4210a8636546a886150ba6004c21d8e2300be1bbc326c5971c81174e0c185d31b95150e30a86b30c9a1a5c35a854300251ad60c1859f08761ad402f86ef821a4c0235ac7db1bca138c26c8f2325ae3c4a34bc4210c2a19340c18d8f25f21f6a326c6150c9a361c22081831bc1193621086b30c9a369c6df8441086a004c6d6828b1a3e51ec702464d8d2e3c1c22084350026193478f4697807250843d087830ee61a5c0d58e728d2f50843cd874d0d6a110400981af0d2d1ad60f6823d0aa65654a10879d25e216643d5943b1d0a1784acd8eee8d6710840f6823d1a8a1acc6b4958f1ae2092c6c246b38dde10846a286b31bde1ad2377c6150306352a35acd391b091ace27184d91b164b5c6bb45d38b223e6c71792d72aee391c2c4c6711c1d1086210857d1ae238a40f6823d084615f43ff8eee8afb07b411e85530aaa1dfa210c1ed047a108c35a8013035e1bbc6a88e1f007615f42c887ef0fe21fcc960874d0d66129424585d30b121082377c5930dbe011c3f795b10fe20a2c2c492c11a5e122c6e682b31aad1b7e0d78d690516347c3cd874d1cba3c1a35ac1ed047a108c21d86b51ad2387c774803909163c1c2cc92eb0f324b046e682b31d091ad635a86d3aa7e354235ad53f0876388c720848b12b61fc496086b39b9a0acc705457d8b2206bc67f857d0fe23a243a4828b0b12559c21046518f361d34ac242f38ca20bca358c2cb056d1abe2b885dc8d533ccc6e2824b1ec51a1e4ee96391e19185610e820f27021852326c10d0da118567098d5d043a1c846ec864d1d66167c30a8ec90cee1684189835519b239449ec868585ba4e7233bc01300c6190e3218d1e8c9b07b411e8441084603046cf461583da08f49bf8ebb0c8a00e42a984d71952105c32687fb0d96348c3b4854100be078430a80848ce3166caaf466d89462e32334c3631641193ea2482dd27b10ff61fe83ff1dd1193601c94e126ae18ea321d31d0c7700e402e827d011118a6abb8e9a8c2b04346cf46139c5e55fc6e546119d2211ca306ceef2b363a12302c5e10bc638a4acd8e0a8bf7154c7548f591e8517a65338a5f0a3e29822b5c363185507b60f685e90ad6146c38d8713284e1bd22a6c54d19b5162612a8cc5050a35420f6c5890c0a07b42a984430882018c12a85fb03063ee457d8bb90a422eda2fdc5e90a361c6c38986f508861814107821d1c9516262fd84410c0a162426a871b0bd21c4c28d86f506360a6a2fdc58909a2135438d85e90e26146c37a8605063637822c4c60525ae17ec77a84df1bda060c75d81811aee1624305c01300c655b467f45fb8c0a4b5c2f485fb0e361c4c28d86f5063637b22fdc60503da17ec96b856b088635dc3058db308ee3c9424584351e25182e110820f0aa602ec0dd810d0236298428e8a5e8c0b1c4c38d851b0dde17a60f686050bd25682302c5530406181428e852316c118162a9820316b614a45ac45fb8bf614942a98555168a14ac67545fb8aa615545a3851d168917a60f685530bd22d345a745e98aa62b8a10bc4a318f907b61e3856b0a36083c10b81ec8bcf2b442948ae48b134dfc77a8e2f0b3e011c3f781830876111c3fd8ebb1e2635dc3b4805f050e02222b5c71b0ad61c4c28d86f50b1115ae2b583cd0b1116f665684a5199916ce09f80c08b13154c2c3c585198e33442918cb88b0b1614294851d1995161665f851f196d15ae2a9856b0b07160c29595ba8b072cdc28e8b328afb017402f80a28af719143238ef52aee3a822b5cb391cde32e22b1c0dd03dd1576344930a8aaf0e6474c440f86d2103ca1f83550e1a182a2a6c4a3094a341a20bc59f008e135c66041f38b36137436b8755082d056607681f3119e039400483c707920eec1d788f7129624b449481591ac206443f181f307ae153449389390a9e385a2a8c6bb1db9152e076893080ef01dc4114545834e1b1ca7784cb071d07a61da81e88a63067411881ea8a0f08c49df81e68a074f145c8450181fe00c227ec3cb033a14e46bd43b3845a56920a2c3b305523504100400d894a3b8a000c001001a051227ac2dd1ce1139eab7842889cb15f42dd85b900f600c2267c6bb0de1032e065811a891f0f340f7447f806e022222ac5bd2c3506960d280c4803b00746894413803a31b2200c01d0a0d07e600e81f8879f007429841a1803a0682008c01d00210ed600e948687030074b12437f803a58621bec01d28c10dee00e95fc86f3007456e4375803a573a1acc01d1a610d0600e952c867f0074ab2433d803a4fca19dc01d0c85024e00e809286730074a6e4337803a5142199c01d0c510c0600e830086630074a2e4303803a4ad2174c01d27d1) (ReplayFast.packedGroup 6 0x1cac69348058b36167ca3391648f0f054c19e416187b603040b087868fff1c5c2fc87268fef1b1c76847e98902121c23185408f9b067c051813307251f0e1fe93a288c3118496147bb8aa609c22a4c6830a911ee696a84c68f671c9c06047b180e209da336c66d14dd1ebe1b594568f2f08a41128a7a8bcb08e42f2479589c6420a3c9c793227613848a0479389be138c8af479189be13ea3c4c4fb09c64f523c3c6c104011e16100823b29f91dfe52d8aa715a64bd456c477d894631ba3b0c7610111179e2f3851d0a3e2b623bdcac309422b4a3bbc4d909c641b23b7c13527451d9680d902509ae407a3acc54716c612023abc75709be13849094757a41a138c913474f89ba42aa3a5cd091a2214b45a9474796ca14a45af472fa156489c26d921e8e4f1a3434582008e47068428b465d8be60302200c4010cb916ce10582190b660632390c23103cd11fe23f92028e3705c40be80a28e27002439f837b0de11a6e34d905a88ff11fc924470984ee0ed414a80a28e07084c37fc20b03d51bee0ee81d301451be617d8030884f366c21384ac8de72afc55b866f15810c1618282008ddf4a9c22446dfa252122c89346d38b2239f235ac18502e6028a359c05d0b5a5622354c175030e028a34dc69920b91a5e1da80a2823304bc01841158232045405146878ab2525463446778cee40dc2c690348cef164c2cc90708173119c05c4675879e194a339c1a10a2919c61e785108cbb54ac19146558b321674870429b816a02c414d460b8d06182a1c1c383070a0ada329c5f308e5193636e86028c53165436b8871095d0e261c482ae8c2b027c13246138342119405c41a38346067c018457b809e05b40bc84030af6037c0e6806a8c1b02d4238460b84ae0d847a346058126046a2fdc20b28c917961ee81670145174e79f8f588ba3498c221900a8b67052c0a980fc81eb08dc07a80a2893f11a4361877d093d16261b5955a881f0bd41d3840e8afb4f04240457b82b2100c027833701bd155629780628aa701d403880a28a87084c9a7929d0c46127223fd0bb1fde48ec23f87630f360724898447f80be0a3423f44fb89f6150c86a84dd2179150e26884d3218913ee85f90da89db04049b044eb8166028a25cc6ad0736195225bc46f08da17cc28a4077975a147c5da4013802601da22ac01308a903e600980f888af004c6a1443f802620a2214c0131ad9108e0098dda8843004c2e84417802643421bfc01306fd100e009947487fb004cb1742bb8026194a14dc01325cd090e0098aca847b004c9be422380261972110c013299904d6009813480d7004c03541f1802607c2107c013057507b600993b083af004c0eb416180264c92095c0132595042e009812a8183004c39340a38026088a031c72b268d004e0098063047a372a031c0c10b3e0584009820f00c606046c7406380260304107857d00c610fc11e8de91bca122c051887f0fe24b046e682b31ba5028e0098dca80c7004c11e829a8027083c22381ed0182011400984fb0fea4bc4051959b00c609fc06085911c1606bc72040638146112c0608045002613ec3fa92f10b22018c0858f63048606be31b92f68217004c08582210182011400984fb0fee217c34c86750c8a06ba110c0c1041e08840c586710c523aea0d7c0c1008a004c27d87f30e9a16440d785cf26b218dc32385fa8443030400985911f35028e0608045002613ec3f9874d0b2206bc10780a31e5e18dc2e7822100c63ccc34c818b1d6d088600980a303da09fc71440a3802607b41078221014609fc21e8e2284430304022801309f61fec3c287f10e9206bc348848b0216000421441ed818201140f6822109f6004a0f6c1ed0ff61e141fe80c1008a04fc72392d71c5e136430941ed81820ff42cd87f710be1fec3c281ed1c5e55dc2c443fdab62030211ec181041d07b606084e3008a07b411e855325be1794ae8421d99622afc2518cce8183087406040bf837202fa060c0c11e1a15ec107843d07fa3ba42018eef1e0e16542f0848b041e1c8c3898555088e004c32081af0c6e280c3c384e70eb2002c22b4403841e10f41fe80c11e1a15ecacd8e851e0e178c2238013035e22ac435869a84cb508401f952e8183088410e820f04ca3acc0098063050610f477480c11b4e3c1c2be8eef0e461c4c2aa8641091618dc5d842658316083a060c21d08060884060803d04c9100e04f809d0c19099696b821d1dea048c107843d1dd20884031806503163acc009823f08061d1c3cc81c91c3d0886223820e843b110c107c20f043a1b4c6b4421d841e08841ad81ed047a108c6a284410b664ef2107c22106b607b411e855304ca14f429f820f1c324ef2107c20f044210841438039082e301c3d08767043a4c6c343421d844210841438ac70aa609940f6823d0a7a1b2c10e84e3180e1e843b3859f0072336498d8d2d26fe13ac6f244178aa609940f6823d0a7a1b2c107822108420a1c01c8f0d0af6167412787a10f3e1d9c42f86730d32105a132c22108420a1cad882650072083c786859d049e1e843b386df082f004c21d931b1dd10996107842103da08f42118475086a1aa42108221050e00e42ce824f0f421d9ca7a8cd9263613b4681824b1e2108763228416841f154c0f6823d041e14fc110835b043a556a107c42104420a1c10784b903da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b1c15b4509890e12042848652931b315463d8397167d220e4e9898d1106323a4efc7f70562219a4eecf3f0a81185691f905b0c2a44ba4edcc5118ee0e6466a49d589aa48ba4e9cc611319274663a8c4f073233424e7c64126aa52224e6d4ed24ad272e2d6880c867f0cfc32049c997c22a0a10bcaa7042e32224aac95513922ba42528cf2939312842538ace926b51ac30140ed81da24d24e3c1a108d927166098c971922069462149c1890e184c2a049bb873a316a4dccb21165d26de4ce92ea936b38ac24d44ff832613fa4d9c8670a8126c6216845f0401254e108895283bf077c0ea80a2935f09ecad849ad834214620edc3cf0a2907460ed81d1014525565768d27094633da3c8c045283104ce09989548f1318742e344fb8f1213ec27087908ebb2f5c2bf875c935317bc23849818d7a1502408cead1022260248ac4cb0a291d7e3af887e8cbb1d0448a45ef8bde19722dec9a90b7926ae5dc8bbb094e29d20adc4e102b5132628284c893534d3455e84a3195d269e24c84972992082c10c85f0933b011c4ce48119d5a204426f92848f670f743d949a58a7207ba4d1c3852af20c1a2bec5770ade15fc2be49a196fe2e2c1cc8ba8933f1a34a2648cd808223324cec03f0086406a2dec5bd1575266e0cd8930932f265c73849999c56219c738475fa6121d7a4cbc8672af51abe2bc86ae932b0e645c14993971e2efc1ce8afa932332e455b84a71975263658d8b5507322c9a4c5caa708222b4a4c4c20d03cd261e25384a518ad1d465a48a6309462d72006cf011a763c040068750930b0cec24e4983974a29c42538ba2930349a4270926292ff2cec63b8ccd25ea33524becb3b0b9a2cf24bdc363159925e6af985cd18a525de2e68abe92e7314caf985cd2be1254e10481e6835f16340d74011801200421bfc23106fd206e2cc87aa84f31cdc13c40cb81e2032a209c97308251b0636089528e671ccc40d462384524ce224fc623093d03d61ef80f48b13059c2c446618e6a4f7a203c479080d0e1e330838692eb0b8c0ac497385b605624b8c50508ea15bc23880270ae213320f6c25503d9153e2a794b492df08946db496d8bc624124b5c19f2c4525a61cd92a286734e6c19c435980120d624b3caa30efa31d24b2cc7918f619bc6384305833e0c124b1ccb9194e128c55b46658eb2151c33287e9040118362fb860d003920ae1718159105515ae2b58c1106c232324b0c36b2621229e453848092bf2ee45df826115f5249632c892492bb0dac18f429586aa4e6c14a495b80120cdc390485190a209141a8479189aa1e449304959803e4d0246acc751672313c46a8cce86fb4e6c1be45ffa5e617fa4abcbbd16ea2e3a182c009060a0e424aac137014524b6496951692a70bf41c649519be6520497d494fa90237ca178c64705e1024e0048092928b2cbc1b08b0c925b54344964941928a25024a5cb7d16da0d7c5c34945aa660e741cb8b8892832c145798af4927f342c62e8399191124f637b84cf0a7d24ee0508858860b0aa4182838e927339c41cf93c090570ba441549378a5231ea498c0b3055d24b661d8b23073631ea495c6810d491e269ea878927f613ea494c81d0a5214ac59f49278e7e1bd2492c6570279248e310940e88db02d4236492182c20c1a48fc5532681247632b83249237176c10049199d82112248bc6bd2799245635d80c092271c6437a4911ac0a1bd2487c6810e6e3ad41f3490d9f3e54fc7f14281921a0a1c14090e8921b3e7c13d8fb29217242c486912f050e3fb2486c289051a3e7a485d201222a0a2c7e948f191e244548748283225d23c6478828904f6466a484c73707cd241e0a9814b006123ee16188fb050209ec6a649039f6a09ec7d049018d06095c7518e8a91ff165cafd86008f8f1f1c43a48fd90e61fe4443887f1f3923ee1618d5b04fa384247cd35b1fa923de7a592ea91eb53bc26587f691e7095413981ed858607b233ad341003e19d2478d18504fe4802477c1a10a2523b6a718afa870f0e1c09b830691d71b1c98c460d83421832077c0ef2a2523a619294cf060d239e7ed88e5a4460a2c88e44f184ae13c2471c4e10e5d238612b93ee91bf0bd43d748dd8a5614a458248d9a2022dbc5cd8eaf1731160e2c18cc71972149459c48d7972a2f2c5c18aff11ab1cdcadc48d388921154a3648d1857619f2467c0472051233602290149197461c88b827f241d2326141828921d5231e13d91ba857b0af481448c596e60d7c5c648c39aaa2e2a460ccbf021231c45998cbd1c7e32e245fc73f0c821c64af348bd96062bc41af8af48e2b1c543928640917742748f184e123c122e628e8b5a916f1c3c76948b588ee4cfa459c0470b5a09fc36948ab8b2600e445546b3850a1aca3e2c7c51f4522c605a850b08e522be2b685790cf922ae1458e94914f11cc2858486914702d40d08472914335949b6489f8b3e09f475c489d845e06b244cc5ed014a122ca83869090130f74100872704464eca178c3ff05e112b62458d9d101212b244bc24702de042c02980a300f602cc018488d8a7e133c2a3487b96f62e6c1af8bd290ef16dc3474871846e1e1c9f648598576088c19248518e4e0d52423c72728ad210622385fa907b306c60c84a3151920ae2fc82009053083410d818c90472e0c3568bcc903f1ccc352481b8e6a) (ReplayFast.packedGroup 6 0x515405380a90e2a1c6a17ec2e3055604fc28d80bb006622dc159931105c2033c15a8fb905fa063c19f8353117a284c43d8225073f070c3c5884b0c46476a1a9c0330c5e2b444ee894085fb00cc0be871505c605643c3801308910aae15a803305560e7c17182fd05570aac50d93bf017600cc23c9605116e4c441598fb9063a0e4419f88bd2a5621ec4a085191496476a155c03305560d4c1cfc0ad0a8e1cfc4e7435385c60bf696993bf0a8e14fc39f84cf0d76560428c42ab80663ee450d85fb277e146c171862f08f22b44b0284c305660e44ae684110cd9082610482aa815f004c05180af00610aae1e3810e841b08ec03d420982a201da0b0c7272621043e0a8850680ef0364066823b275d0186295841080670b8431f863d0c5e0184019807702a2052c08782b7145e28c418d8b211186298c3e1820c821f0184019807702a210ec2ed85d905c218fc31e82e3056228a424b810f16e24f9c9888353062628fc38b86f10fd1043e31e843b0c7e176403085db1452125c01982b100ee052c171862f164233b43e18a2b1f76293c47e92a90c5101de2ed85d905c218fc31e882900ee0adc1e483c70a8e205419184cb09f62cba03bc829277e0b8c0ac82b11452141c42c8327063a080446884cb0bea55c437a403380c210ec171803302fa05440b894551586100a019c2b5056602ec030843b0bb61764170863f0c7a0b8c0ac85fb1052544449d831d093a234410086cb06f6177c2fc8a3b164e13f4155803300ee293451f40778c7a10ec2fd849d2a22018431f82e30c5e293c67640618bb6176416e82e10c7e18f42e482e302b208240308151029601dc24384810a3628b42648161056e28bc1ca831b061e1504332845d0cfe043c9f382b7072a0b84171862f05fa28448ed42fd9f7615ac48185972a7e43f42f192f715ba21ca087c2e30c5e298c1068109160e2b8c508810f172a0fa45e5420d9f76281c47c8a1f09ae54fc4b68fa482c30ac49e0951b05760bf203bc20900c205c40a9814b02a210ec2ed85d905ba0b8431f863d05c6056431780bb05660ad406781610f0e524c03d821f0f8608349f393110ffe2024511831308c64f4c1cf87e9128201dc5dc8afd11ad1fa61408a332a2e1e163348af2873f18a44a08fbb255223f2106c5db0bb218fc31e82e302b2108418f82bb11a2285410040618bb6176431f863d031a4efc962882902c605941cf842100c20c8c18e8a1d090d082621d85db0bb20b741718159040e0824105820d046205f403d80610902015449c82b707921fa44e0878480c3176c2ec863f0c7a0b8c0ac80bb05660ad406780db2a2224ec01888d10402018450ac37b142a17e2275c0af09d52cde2d982d696672e4c5cc8b9126462df2597ccbd18e22e7c1b188c090e7519c30088730ff22cbc61f8a36965f40b44438f6685fb0adc18f8e7105fa4f02593c0a11276285236dd2a9245a1b6c9124b21801e54fc7084025845a009258dc5e3146d2c3653d8a6f1502155c5364b0794de29ec6a48a808eaf29bc528839d15011d3e3ab90a50e9e42c257dc0b108e12bd697987ee8da73ee43698f1b15e91b4e7dc82e30c5e1b4c5384af585c618bc3698a6f082229ea19fc2e302b21cfc19f4af3894630f2369caf30da604347ea8c171f611b4e7b6904d00761b4c81d4af39fba043482946d38b5a414c369904c959f48349118fdb159e462a571d04d09ae413a236d3951e7e11b256ed2f31cb52b469008fd323ee4614567c03b18152b2e88a920123ee22cc8c24ac7971e10445dc4ac385c6087c47d936119d9298e91691cf242625b47f0416185c605640b04a4f91f623f4365881482c3058438b8a46940f3eec50385e3143d29367dd8e6112074d6c4814a4b97020982524c03b008e3e7237cd4e50df20e32523d4e5071a0bec1c880310422084c03d4a45a41e3f54145911694830b747604a3f973e2e8c5c58af705ea468c5bf4a3d8806037a51dc2b326a220aa14bc2e302b20a5c9d04a39966631c41cb8c4c946f166472a92ea946b0ff4263481585762052519c6692b510aae15580de873f0b8c0ac83af073e05841a9868e8bff0c7cab18326855702b415585f8882b165c2ff841494630b845b893e7061e0ada517c3c9056d01de50880770946179a49cc2b1127118a690191fd23fe18a49024a2b9cc618bc0a88a2b0a8d28b62ec85db05c605641bd83cf0a8128ae36588fc8c53134c3144a29a78213d4715951b0446277a160c5e30581289e2cc92f6944b3d2c1274a2381b60acc06784790ffe0df2510d1f72b62445247ecfbb11f2180c2cb88fc943f43e48b4827d1f7d26e659089b893fb00844fe4a1d8dda2342364c5f50d91286e11c874307f1285610088770bdd284e5fb8a7e94234f14336443f879e10fa506ca0d1ed902e601880b90401283e13d8fb4941b414c1459028941751643114a09893a03fca244a079f7623fc47c4a0584860802501c5a327b12806315810105ad194e056865293ff030422a868e93fb007c0d4855293f700ec04249f982660c1a4fbc27d230927d68a7912293e7154ca2445278a4e2b824f8cfdb0dae3f7a2b2c7430ac927ae2f7846f0a1a125405149e98676125a4f3d037037242124f2cbcb094e29fa4f1d027037241ca4f0d5b307da51fc69248b9840614a445c49b99372311c1cd8ca493a7)) (q (ReplayFast.packedGroup 6 0x3cfc1d685408a4b1bdc9f595de834b2f0457f8b77178a2e0c29281a4989b483420290aa96f702d423748e796f6239a610c6bb25a927ee09983850841166e7e991f7240a166c4fd46c1a51e1b02587cc21183614b45874c4782ee04524fdc9fb007655d23aac27b234d18469218feb050a4662286c59b0ea904e609c80b50a1a18425fccbf92bed30f6214830903d6065c9c54c37986e45842ca9162986f164c2c7858d22c930c67db8b9c8d831b0410042f1a21e451417890f282b716540ad40ef81de31943568d268e3b1c743784c2f814604cc4754bf9a2b609ec8d940ef81de2fe2615c219027a140260cc37b2c09305e31f85ee947f2a8c2088aba8f271e4c83c4689947e320c253868898232b7c2518ce8926f31c449b8c74939719bcac5489592ae272a289d3ef112a2ad225bc4b70a2530362518bb49133452c87891031132450a1bbc3771f492d865a58b610946299a605c0a70205301e8378f79051640ca4e5c9cd0c46272c8474bf782a2151a5f0c01500421e2a5ebc4d524152f564aa866f08552b4e297938687d32b4c1f48bcc977f52fc66b4bb7886a12624c3c98718c928be3878a2e8ad722bcaa1856a975308aca168112974b05ec027816f02a228f25c9c14903ad2e4650e81ee971f3e1485c828b20ed2e2649488c4970328a40064b7d98c60c9a5bdc50720160a247d34a21921628825bac2dd134510b6216898493db02c44c249a388923b0401241f99cea07e21c0c009070111b6963846c91d702cc4d148bd81fe527216ac07105a919761ec865c875b0eb467241198492046244bc15905c627b2384c17f112d19d6122870889cf0ffc273401d848e0072246c2450ce9051624681448a9f0f542a7477ba3be476a2a6c1a711d5050e0a188b9117910ae215854d0ef52dce3158a2988c21e2e2178ae28ea31d443c584a714512d965ae81bf037a4062514c75114521e2a2a6c4a70a992d7e7dc800c96bb428c8ff81bb20952d6e94a921296b3036c02a49b5936a28025aad54f15452d4e31189cd05165772345c5790d164eca5a6c09100210dfe0b6809106fe0b920ebc2550586075a5a4c095012200c248cc9191f712d16116932e927724ec9bc4b3f86c60d845454b2fab52565c550839714cd03a682c810d1fd5039e07380e8964f136c8954b21a46e48f48ea88992331189e2168627092d2316462891c962b37043904afda9964fc24e2c9c519112a9624d8ec115492bd619d92c28bcf29ec53c932314d90b5616a82708a47179c291495792ae096c8a0858f22792b8e280849c88c300c42808460947f28fc55741f982b24b4c0fc43f187e21d124fec9fd2681269e73889a6947f28fc55646ff893a150c37f43818702298a106c20d00612b8625384a318b12b4e46e88ec8a47148c569474b97a62f2c2968b028a472ba42918ae08e8f1d2c3a3852b0a5e34a256ed4d906612b4601d80451efd2b3e6e0895b0a8d2b2e06680d900612b0e9d59230954b126424b80ff2bc1298e109820b03cd2966809827d2375293e145827f1f7929367c88a4b84fe3e0251fc4a1094e2a92344c4a5190103be6928cef18621a24399825701dd23a603f88e88a0303ec2804a3b861a4faa519d3d9123100be388802e946304cc2104a2f8e22171a516c1b9210528ae09e86049453128452c4689985e30dc3448d1c943b151c6e08a1c944707640e780a2943f3ed413f8ffa943b060c3904a1b954e2b641ce8a5a942b1044a5143b187320ec2508cc67193a0e5c5af4a07a292135c8a8496d837241ba4abc25b0b3a164c93447e992ae1fa44b649dd9dee3eda4e0c10d20551eb68f491dd24b61eb492a499595ee14bc5d4496da27245024abd15f2c5a44ea4a2d12d2a7e48c249dd1a11fee134c7ff42d785ae0b92476c8ed177124766448b4f073a342a488cbcd132a2e52481d53f234a09f47fc438b9e7e3d641c6838b0cbe46c247ed5172b912316a8b8f3f040622f65b0852316b1212eaab884a90e745047ff827d2355212e13987bb070e07b2404c1392b6d1ffe7d69163050a43da3f4c4dd09a245623c5c75114c212945a34777a9924a9c50045d38ba654aa266cf59123a13323b2d53f1ff50a367b3828d20691b4e17a88df0e2e0e32336cc7521522ce2332c5f3267d18a619b93ae8c032bd43004507850e0a348ad407780ee141a311d55927f2434c26b90c08ad70f3c28c402585c60564104802489fb1d943bb906120c5098613088bc899f15ac4ab40339e7e4f2c96384ce804b00cc19f8024899f069c43382fb11d50fa62978afe84c325141b1835d16290096130802505c20d4e5c58ba317522bdc5cf839d280109860198fb8804b0d4c01982e104c20b8c45b848709024c4428d854108ba3ee48ed8a13117a21ec01288530fda128c6b08b8c873f23145d9435380660b8413086d2855724a46b58cd084c300cc26780331f720aac15a835305c60acc09f82e1006602ec45b82612622063c43d88bd142608944ab852f073d0aae15a82b300660b84155862f07d23cfc3178acf15fa04221a9c03306a6133e39f82ab056a24421f4cfb912822b421a9c35300663ee49df82e101760acc15a82618066581445b8391262225044a5887b117a064413091da86a700cc9df82e105660ad47dc862f2c0a0e444a08aca85fb178c2f091d285570bf401982ab05c6) (q (ReplayFast.packedGroup 6 0xde4a0e844105be00cc37b80ed11ce242c2c189290a8a545a078c0ef01360b7c0048097046e0b8c08280f5019602ec06b80c901a208ec1bc80f101ee200c08582db031e1e1c02b88bd0f1610bc016871f0e2209d4224815d146627ac2a2858b0b42257c08a838901e724ec14387e881e303bc06580d1012e026c00480c906f208ec06b80f505be08dc17181050f0e052c02b80f305b60acc07889190d5e10ec27293ad29b217749ce85a10da61bdca51840b06c60456496859a81eb026c00482370196035c06480d10a7e08ec01988030a1622f40d040338136032c06b853f0176146c16f82e301e200cca5188d5024e102a078c0cb01ae03b61718b9c8197026c11b8097023603cc07795ad01e20024438409b81de025c11b80f501ae032c16f811b01e6026c20d83af01da0cf204dc09701de03d411b80d7023603ccad680cb08120b8c24085090c5a026c43840f5856a03bc04b8237023603c407985fb0a961e1a077c2df030605dc07780970012067c11b80f501ae106c30282e308824d7c16d84bf023625ac1b587bb251a0d6c08282b7026211d495085f1022a177c2bb857f0bea57243d384850d1e03043a286e70d9650ec3ff87c5129e4d9a098c2b7090655ec2a28e70822b146c0988451066214d40d28411166503d6077819f086a05dc0c1809701ea03443fe856d0b4a045410982db001208dc1b5832504e604cc56e40f5833e03bc2208183012e08dc17182db097e4d741b587bb13a609942d287fd0032560407a4265864a132c07ac11f0a7e11b2077c177012e08dc47d80f507e203bc06b809703064a34158819f05be106c0bb823711f6200c09880f5086a11041ad82e3020a0dac1d7831706120f240768605023a0cc415f84850f4e178ca9e809d0eea099443a87ff186e06bc178433182120cc446e873281df0b7c278819f012e23ec0bb823710060d1c07a844105c603ba278c09702ee08dc47d80f507e103be1ca835b06d60ebc1e488c31f6e24a449b8bbf161e03bc5f2873b0b9a2402236c58318610d1e0bb8237012e067c47d880301ea110462a8475068e0fc61b587ba868f035c04b8183251a0ac416f851b026205dc47d80f506b60b8c082836b075e0f242a084f706620afc24287a72a7a02743b58265258258d43e2433182121ccc20888d8849b166461b419f833e10ec17181b107e20d1c00481770306025c11b83311892046c99a842301a24cfc0d082db093a00b412695eb27390cc60cf817708da045416d8903012e0acc11b82e3033e1abc109876f01a210ec1f8834709e200240bb810529b206841988583026631443d6953f113111b6171819f03620fc400481770306025c11b811b00aa0adc302896b2541067e16f809708920fc41a384f10012060c1ad823705c6184410984bf0192034416d8ec1102211b4332842f03420cc420b8583033e3edc4a08ac68ccb1d1400489c70cca4cfca448431018215fc1b5868e88db204404b861105b6112476084bf0566034410983f1068e13c4004818306b608dc37b815708da10bc0d08a3b18b911b617186f70cce025c16d84491d820d6c2368b9d2b92528c2058979113a19b2408c0970c220b6c2248ec1097e0fc41a384f100120b8c1ad8105102223044528c511f6e25045ce819f085e0cc2452c583132a24a42a288fc9023025c30882db08923b0410983f1068e13c417182370dee055c73f85831f6e2e7413a92c28c2305dc08a8177046e028c1f883471006025c224801328da15dc62485790ada53fc07a8ec109e20b8c0c1835b114a1d1446888c312fe2304469881109f635bc363897312fa17349e48610914b00240bb8183046e1bdc610830d2c160154515434785c6025c11b80d701964d7c240850905b612fc16f862d0d5e06c42398c610e8a090c9a180c1056e21dc1a388308c5b025c11b80d7023603cc16f935f01960b8c22488d3086631843a244f18a360fc4004853f05be13c405d80d10c5a142c0d381a1117a2292481c36b27392296171835b142a2352316cc4709e314fc2a386bb02ee08dc45283f105c6025c16d84bf023613c40d88c490a32132c9d4947c89e3025c11b811b01e64d7425f82db0a7e151c35d82df0a360b8c0bb835b089251b420f8ec10aee312428c84b1099653a45ce8a1517ca306c2788cc287e30fc4a0483f102ee08dc04b88fb014603d4171818305be0ac431681b113e610ec62485c9072a0d6c1e488c3120624a449b8bbf121e330a481c903113118b62248ec1062e0d6c1e488c312fe23043d3863710210fc60bb8237012e23ec05180f301e2200c07a82e30306315406b84810a1201541f888d30d5e06c404d82432ac218b430280c1027a0d1c43b43f18dd60fc262ac3c90a8d23ee15a84be8157003c16183db07b204149a480bb056a23ec055859f1ae657c46af495f98aa257a4b5c2fb12d5318629a94089327429c90d84db2429257e4c9895e871332f41b18c70853f0a241438ffa816702cc14f85f5071131762c18fb72be22b1a62dc4cb0645316684991af09b2469a628d49f18a1315649d93210fd12016402926a904f209c96c49d589be27522cdc59b23fa481426b91f698a349149188feb0b2e3afa03cc24500f200c2569c5a50c691cce5b58b7717062f2c5e68bc915fe183c34187330cde2b4a563d0b7248248c426c8ac6989f) (ReplayFast.packedGroup 6 0xf761f88409072e00bc5518c53147210a41ee866d085e198416e867f0e0e21245ed94ab12c10f76af983f108120e5c01783dd154510a62148c5316221a0c217c389131a28e433383f118a619b49f285c9067d10a61f88409072e314c58886831472199c4b993e518e9102620495f3005e0f7454d440b8e6e0d8cb034409881217241ca8389131a314c1f88c3b044e1c4caf8866706c606b2204c389067e26321f8c3f1005e295a1f8cb2304560e244c6839500120fc419f95f118a61cdc1b183ed0fce222c60c85c9072a4f34333869f0cfe1a0c600823c87e357cc1f4cb39005e129c52b43dd894e19b21c4c389162e2c8a1c4c39d10c90de610e896706c633b2199c59919b1086e017817d02e228f204ed113043647cc04e918304fe16b41998fd11a3e47d43cd874d1cb90cce8fa83332226086c8f9803f2092010c850804723da00bc755857b08ee47c495c843923dd0cce889821b23e602748c1827f0b5a164c406821b23e618dc8fa4331821a227a10dc21b088e3f4210dc21b088247b210dc09d23060174889827d0b3e55aa04ec333043647cc04e82dd23ea0cc47e891130b32221c50191ec866747d41988fd1222600e42cc8e528663086c8f991f52226111412c91ec843747d410d8fd1013a0b2c8e182b92226347c3cc92bf0516164c2f1829d001603c210dd1f5013a0b2c8e182b9043606bc3e090488437027416582b902fe470c0d79049056a0c920d7cce3257e21ac0d741ff8b260a2c3288d1e813b444c04e91f31d8247bc0638fd1289a54142e187ae818f164c1459546813b027482485bb04e60ad44ae409da89e3f4488991f50b32031ca24809d00ae479414386ce818f47d415c82cb256e470a04ec02f222647d42cc809d018e0fbc15882e5238618bc2ea92f6818f02ec15b8ec123de51240108015005e47d4122814105ca18bc0638997021a12b48f841418b760db4139409da892008400a8ec10b7609cc122809f013a47c48e182b1132e031c1b682e4818f18f45714099821a026201bc037021a031c3b8876d0f021d8caeb8140839f165c30040ef8aa658a2064c6b928c5024e83a911709b2446a026c093009a1694107404d839e024c2d283cd001203bc0f78a6312a61ff415b8017009a19240ff8429079a032410a81ef0dce0adc10d80ef029a002410f85730b79087e19994d08437196415d8c1f059e53420ffc5a52586126c19d94d10cb2307a0e7c0930b4a05341e6941d01ba14ecace9483252e0c4c60f8483056e39c41658435093a171cabd81ff2781024e1e686f726620e24a12856f00a60cc415b95ef029a15cc0e78219043e4a8460f812f01260de20e7c3cd0dee0e240e783dd04361c6a1eec6f714464a6438e4389879a57bc1989331056e298c37b8649029a4b0c2b9837f805e16f2198c3cd2662034c0a688bf2bde4ccc107856f266a16f40ecc435092d05260a48e68829b05440a6416f8dfe4cfa0a6c3cd03b2053406980d902de56442d080cd001206c42da85dd27b209d422393b9066207ac105823505af0acc16b419b8e1e236a0b7c14d079a076406980dd266606c499a95ef0876125c2de414d805e066c1e6814d0b421bdc15b856f03b20024ac88379144605bc151814f047505be0cd83cd029a168437b81d92b2215bc15b837914460b940b783c486f30b341bc419b879a066c1a8c231012a2d320cdc3cd029a15bc4a98a63056e110402a8721033600241da8931059610ec03d414d86a205340bf81d9029a0d4401783cd00120f141bf414d83b20f340179591056e0d440c183c505ca0b3415183890b6a17740d8800904ea05540a6929f09c90e261e683c505ca0adc16695910dee05c45114379a5420eb41724351879a254c531844103b200242ee93d9088e16e402a807b076a1c821a3c4a71971085610a898885e31b9c37182430bb909d637386e305762812107c0dd01b21ff20ecc44103b20f34004837b0bb61764178857f088e09d418e80252aae083c1a7868484eb0f34004837b0bb2176c178861b0afe076439f827506d621dc06042f1879a002435b820083b31cfc1e6800905e20dec37a93cd0bb61764a1281d9039e0b74223835107ba23cc1a34351923e0d1a178c53b05e10d2eaee89cd04fa423a1a3c31900490bc61e680090e7e0bc2198c213032e1392178c37b0de909d610a80a101761c82132c599144908deafb95f917f108ce0aa805483c70b743a241a582de254a0cfd4930b92176421d84470d4a13b41ad934100490576906953f223904c64ce88cc82372f345c18aff022b275c6b041058e22244a07bc3e911d903d6337939125f903c601c94f281df14ec0f7406980d2040a076c2131855035e1a5827281ab2e5c2088bc881a314ec37b40cb88f61bda064c23301a902ae031809b8e021d4a04cc6370d65025e1e3895a805f025c017409383c6024c511402f805e054401780d3005e08dc08d83c714c500ce1a8899f28ad00be04b802f2692035c15a8033105202aca0e94250ae255a2019c02f012e4d2415a80d101ae02ec16182550e4a085417181830142110421a87fd013215bc2d288b504c900be04b823701de026c00482df01e2110421a80cb01ae0324068823b06f2507401980f7176e200c24e815d0566142c017835311ce2e24485403381e2032c06b80ef01a2025c04d80090192)))) (q (q (ReplayFast.packedGroup 6 0x5161e486a70da6051446f487197e200bc54284a717dd21a61b18b6890cb296c5a084a3169d217e67a8d088eab1d5493948298b3250dc12745d59ece06ec7d3446da6ee02742ea8f8e857b20a415e4245919611b4122485990b209ec14491b8905320a413d8289207d21668b0828321e920a681a8283204d209e81a8a2d225d1eb6a418105092e19743d643498cce1bda007c00f06911ad600786b4903b003c4fc41df801e077a2fac00f0be90a6e007829a8437003c10d44eb801e13aa13ac00f04e90bc600782f081df003c0774815801e2e92408c00f13f520360078c2e9007003c51e47fd801e27f23e6c00f14611f160078a348f87003c40a46fb801e1bea057c00f015d1f0600789fe8f77003c3e147ad801e26a2099c00f0265074600781d08bdf003c2f7461b801e186a3d5c00f11a11e4600788588e37003c38d46a9801e1aa23c5c00f0f7519d600786748027003c0094455801e115222bc00f08ad108e00784228843003c2104417801e105a201c00f08050ff600783fc8577003c15d4631801e18c2121c00f048508f6007823c82af003c0ab4223801e088a09ac00f026901ae007806a83e3003c0f8412b801e04aa085c00f0215030600780c08147003c051476f801e1dba3c3c2dd289d080e2a084791359050e0a18dfb04062b2468243df89be0f7a157c00f09d60aba3c0c96116e11dd658a81ee8ee30894113876d805e2a8a3b5c6790cf6080234bc00f04621a5a38acad71a1a129c684461393622bd22c1c231002115ee2718f9087b7187ca648a0886630f6c8598331088242e2198d0770af63e1468f85c90af62e3c85d90770c6e16643ce879b25e21d3497b8e0510c60cc22bdc3db088642ca26ec63711650f6e1ed907687bf137404e43db84b242ea1ecc5a30ff90cc684590b50bae426a16bc2e117b90b0e01780de826318ac172400f801e11040984215805e0b5a098c7150b05028623a8612801f003c0988e15026202841ed83df07b20adc7388481042a05441c4400faa7e003a098c00f0af604c405082c30ed636ec1988d812b6209ec0bf8ec28ed715ec12c800e8af7003c0508d9100820f7c1ec802f05ca0ac4317876a8263028400782c3056204c42bd8317005e5644317876d0ee22c6c4d78e7a8ee3003c16189af1d851db6007876b9c0e1db471e457b801e028409882b1005e5644317857b1b8e381c71e8e430bc6138c6f5457b801e028409882b10af61dac3b6c5e3039d1dae6e88f391d2d15ee7af8f391bed028605d857b014108561ec8395042a0e223b4c49d0ea11d8e37186e703d91d7683c908d031609f47c34755a19206ec83247338a0212622b0c5610b9d1c9eaf785728e4b48d423d92448e3b3a3c72e4717a4864a1436c92828e171c2c0de81bb20b51c2e4b692428247048c413470995c2261a1cccb4b07322c62383ca5b14a6297c5328a6126462972380c54109051bfe337960c8db7089c60146cf957a25dc538412182421e42286c50d19511ade08680350ed21dd4042cda101090dce36c85950bc61eac43592bf0f7e1ada0e5c37303951ade3238b0a8d6711d44cc44e789161784273434986921eea34fcec128921122163c60f058d1a162bc86a704ed19b642f88a88c2725c43fe801700321d72308c0b10a0211ba002c00525d510be1d78612805300a43084247801210ba10fc247043d18161ed87cc8047008c302414982c605222b4c0710ad104c620681308ccb04dc4754655845e00bc5a2465193ba5722324c009148d18b61ca88c48c4b4cac4f0460d848e183230dc17b0e1102be12380ae8c27002437c4611803e184a302c0150f15141e28388e48c03069c36395868be30804231882a8bbb0f5439586830e1511ae23889ed08d517562698f8c8b8f39e4281c503210e13548ac450389a6138483f443f8a062f0221bcb6516ba41440dc90aa855718dc4c742458eaa44f206bc2ab1039027604e90c52a7e421a04ec09d048a17747ca84372196017c843865501e1027612285dd1f2a035c12285dd0139091612284431f29091687090df048a409484383298516347c177c79b0e9a17c2122c2450b8e437a122d0df0566438484f90870bc60a2c4c740d7a1620a1c843409d9f2a027484b827d210d027604e82dd0ba9027687085d50b7609cc1a1809d0652512401080d7048a17747ca8dfd0c7a18fc11e90870072166497587990f421efc3fc82ef26da435486285a3087d17d660b81b08bab421c50185d48be3164c31b812d10d1177684384450bab54fc86245c78c6e438203ac255058639d403880750df516e65ab915a8b3f15ec02781e10435149e29685268b37166c5ad92268b37166c90f84d72419166e94a84d32415032631280c88b2f0d8c1ae8c388af715ec2c1c3df07b2154a2bdc715058609540c08441030600922a9c02f05c9142636d920523fe1b5c90144f1824206f426f879083bf08c40178159012a02440b981df03d113b60ac8b811305139612b8c26813f4bec04f9528897f0acc1c8446d9192232a228c9e321d110e62f1930525ed10be0d1939488533504393440985f21a2a1f8c3f11282220ca8b88b9046d0fc647880f712890a760058057053a0ae49a043dd8e2e1c3c0f680d687130fc42048397005e2a8c1c495f3094e31d21c4c3dd071226341ca93cd071226341ca80091831) (ReplayFast.packedGroup 6 0x306430f93550dea4f34121853b11522c0c22f83970bf20aa45c34337a78a2f2a098c4a7005e29fa08bcc1f05c601ac48b40a985c6110422188b72c0a02a430487110c3a187c3108ced043a27247dc825503da248c32f801527664abc28987b50fc6132c08b8727077e0e541bc890912cd045e6d885110b0e239a054c4410c821d0c2b98435088618bc44b80a929264d8407d85fb066e151c06b88e706a502a621a8441116e19043a1857308860b8c676821d06f2258c0988fb905ba02a4a0e81168153110422180a9115e045e90d922b1fc2031c89140a9888624bc9a08273275e00549d9854701ae4abc265872e814f045cacc80a701521aa23b1ce2b056d1cce1f5942f03b91cc60c8896e884b0eb418984248e47176448d46f38c7a22a2335d4f102b21cca32bc6570f71197e310861d0c3e2564a44464385c617241bc81ad043918a6a2495e10c811846a7b80b50145182e90b848b2439172e310861f261d15d642b884889833b04a07849c82f3002460c937282db241c0bc816d0981150e22f89e88a631d8c45744b7850e0d6c4858441121912560f793d707d10a0614089f71fa5114e00494bd0d2d101632a81fb16550e962298800868b18dc58d4099806a163404c43079036542c43a4249989a10145eb42358a2a050a110c04715a1011602280431d4d04de1ca81370639079642193ae83bb1cdc3988d2a839b010ca7d808882631bcc4b1866f1966128c668411f8a2221bc0b440df823e062c0bb8131015a014415a800901be10d411884031aea00c403d82131af504c615a811f01be01449578e490ada15a411880a3044207346cb8324823f037c02882b5255e555206fc02f00a2110421a816901be39d405480a71c92110c5db856d0b7a0b749a081dd08463ee2069c2492502138486940ad815a034c29f40ffa006122c80040d3815a013429e40ad823e034c056811f0a7207940f092e10aea15b402892af0a36110421a82b31e7e04c407f830703ba15a4ae48fb906b608d2183c5bd092e1ccc38c8da902760c9211ac2e11afa259c20889d083bb33b46be898282670fd43a240ff80a202b409880a7023e07941598f3f0a72078497085750ade162c2b692e3255e146c2208435107611bc30880a12992125407f813282df33542538cd0826704740538219035615a4314835b1196375c34782e5018218bc39481330f4e572415f82410bc6077436c963110ea1f7c1d2841102de24fa0eec09d0b521ffa0b7c6d92c6230d45218d291a362ff4978860b0b9619ac42a4133973e2684198960f164e190a098c0ad023e07940f08051255e4b8c0ee82b31e7e1bec193832502660d14183411f815a4b842ba92e300a200bc73a816925a606849d1811e815b0144056821b015a50942ba8571019a4eb40ce886f096e1c645f08336815b00bc15a800900a202b40988e7525a623bc391865f274504c615a8530815b0ad421a80ad02d2150c38181eb046a4a2c2b7846f02de4d8409848d1808627ba177c2ef1c99190e8cf8ff12266190c925480794262cfc40348cd8b3a16548ae48cba5a60bdc69a4885a992269a40cc2ff0649202e15282e4900f29fc558835d152917f624083e8829f053c2c144a9900e4bda042c4a9214a110425490a520ea42b48578637010a40642218f83056600e458d9098810b02147c184a908864292042d0af20ea043401a94210f421d9c3b98084895342bc12c907488a7178440c880b25e212a4229851f0bf917b611e86ae810f1b54245808710010aae2f6828b055517762ee8546811704342cc808a886f10dc1f4487d88820092205c6e30dce03021f4c3e9167a2bdc59a868105c6295c4428b23167221f42518b310c3e1044116840b0b9215cc494488585c20fa243ec87d07d30fa459d487d910a21f459e488585c22c8a43ec36315ed03ae0758e00904346449154645850643da27cc2b11401130627584bd88060ada002c59d0c8a12f427c887d110a20843d1800509810ba6171815905d22482464c1431f6d1966171815908c117a601c95c68bbb507c2a045278bd2149c572852115d1092626984d50139087e27581a883db07b49a0406b879a19ec035814d067d074e1a785c304ee0084210406b8cb209242ee853b0dce1b8c189830d11920f1411893cf043e074c06c82b300d600c417b82e50eee16f210fc231279e092453194cf056e207410f82e5054a1eca2eec5dd062607ba2eec659061a1772464c00900ed17760a882310796520c9dc87031c6a4eec201881d00920ce4036835680df01bc2ee48c580de4dba460c06f270d22fe0379502840b01bc102475b80de1d6a42ec06f10b9216e037885a90af01bc42b48b98dd21b9406048b58cf219ec19d48b380da4b1413943d582320a520afc06f02be0f54426884910661d6c98f855c9153168415d820083f3045c0fc48a587820b922b2c447078e0d6c4528565116e1e02452c02f05ca0f0411a835b07f21c3c98894c306c22a3460d84a71839227e340889d8456102a44cc2b10566266c0f34871a01e457c06392748b53010c2d44869878e4f3a0a7c02f02b2053c0b6869687b710ec22083db088e009216bc87105ae2fbc5f18869005e4cac3f5884f16d22a14115887117e6128c5f4861f17d61a042ac840b0a361724320857329622fd428f8bec90d321c416b886917e5)) (q (ReplayFast.packedGroup 6 0x168c2b8858b0b7605342e483b70a3e1bdc37582b30876111c01783b72bde15a424e86bd0dee147c3949293075a0c841728afd29d6063c1db86bd071a02ec37b851b075a0c8406d91b1048e0c0402b81c3061600342158689159a57744e681272bd2525c44e41c3864e04fc00687510d122b3411381c3024e0d8c3c6888b0745147e35e83b70de10ec600f807103521c6a0e8c1d10df61bda175c3c92bd9098e29b856284830bac996824084a333ec686802b07620d841318d0f0e5600bc56a825116a2089450b8a191a0e14b41da86f5188a282c33382e706de0eec62f89b30a110ec661483b1081e317c1318d0f04a22d4450b8a191416341a1d8c2631a1e147c1288b51191600ac686836318521cac0178ad5044a0ec462f83af1bea1b4a1d8cd610fca21843f187d30fd61e3c1ce86ad022a0ec4a398e331b4a4cb473587c725ed147e1288b510a5a341a131c263033d0946683819f078e004464585211a1e08c40a8851f01ba14dca088d0104a2317a290c6a5033d147e28f80111915147e0cf86a51a1e341c11883651a0209449c98c5e84a3147c0178ad50d761fac128436582a203740a342639a0e1a945a882630a42195a131cd071a6e322c1318d0d1a6e322c1b28d068d77213ca01436586ca00aa352c53b0d49195e32b8d008d4b054432fc0dd091d195e0cf802f0cae117421546578a6a39fc35d802f15aa128c66e94b10cae154229cc2e5289257842b944c185ca0fbc15b43cd82a2160a1d9ca5114f614b454043ab8c7e1bca1d1d4970d490d1e1508a00833f067c638802f05c226420cfc81b197210440cf851b01ae161c0a88231033a0e8c0a3419f997a00bc55b822b1036300c3f3888b0e6e0d1c65d8cb512c61a0430f819f0ae50e9e0178962829f024404a814e82c7084ca3c413d82c604f219bc27100e213020fac5250e4505162f1859081ab11dc24b402b977600ac5808bc901aa2f1c28e802f14fa08b40a88145172e0cdc5e881310ab207d4337884d170a222c13c865f16f10cde098802b160200bc0a282e51b322e145dd8bc901aa2f1c9918bc2828b00ac0088b0081ab00bc0158b01033a03546bd8537130503560158b0102a208c406a8bd1072a0cdc0a28b96866f0e545dd802b16022f240178a7d07562e1435683b3026105165dd802b16022f240a8823101aa0cdc5e840d5833a14e41e6402b9776251c4a1802b170a210c5e4402b97862eec0178a7d035603545e88bc91baa2f1c01583a70a8a215441240d5979234dc5dd852b028a3cac06a48558a8e11742518bb09087282c5e88d3723462e5a015cbbb0a5600ac5cb483b875e0a8436948219a120d8c5dc481b973e0d8c65e481797560d8c66f481595ae2a9c1b18a7482db02440b6411ba78a046a178c5a105e21d2a408d2bf2c952006356931127ce19fc17395a310b51f7e0c886ad11891ee62cc92208f133dfc2718fac8e9722bc99e472f8352004a375c63f0dd61d0401787278d620b92146c28d05120a1c7bd41258b2604921d8c6ad0761184e30989848deb52dca6f8558882b178c20a46c194b21ffa1e6c3cd03d51a3643d8af1073a2dba342c6e30a8101de0a880768ceb10d420c8789040112f615184bc8cbf0dac72b465986d60ce2324c64901ba31d2324c3c70cb20d44186864886a305444a98351275d19660a8832702a21c840f7851b046250441b5819d138919260a88a630e4206640ce81ef0a3608c4a0889c506d616243d793e7012a02442e186748c8b037c224456585620c9a1e0c8af04ed0ed6a6a93e10ab10526017898280230dbc0a8823107824f3c0178159078a0b641fc80770e22024421e809502ea00441da803108a6115c0f5853d092e14140a482f7005e05641e0815100ee02441188095076a07ac1e2817508a614f421e83f90e220b640088457092e1414223844305c254144c182450aca2644049d53f0125189638783f88c4321c494245ef8afe21dc2f7461d9fa647ec8e29201010e47e20a2c14511bd02b623d80ac8a27187c32c41d38e1e074a007c211001d10b61098512877315b42164029802e00a208bc3b9022d077639d81dc8bd3011c2f440238042008a2e5c2e30b9518264ea8ac28a4b00bc0ac40d181a214922f8c6fb187910e64ba85f08483090421c419f8882067a2d6c3af0c9116462c88ac48ad7205c2b5442987c21892004c009085113be42c84ee84eb168413a403382ce00ca289c2071021144600486c0885b15e4216421b809e086a268c02f1029019e0338b728393316c4ab8623139a423c34c85ad039202720e0c1c10506138c12242bd83720af21a9c32b0c460a244e642df88ba2a9216dc143046d070641081c105121912141c08505b60a24141907285b7420c13d909285530aa486b90c109a2434a154d25d09be36320e4c2891cbe0722121c6850cf9070646391628247136c091413197960704098874b17a62c0c121802b1731090e16f8a7f094e0b845e74131848604c45e7424383822c0c5de852b05c22e641218ba6828b1a340a241c183822f4c01789e5179e2e9c1708b99177a14a415483528383070416e8bcf05b627920e0c02f04621444172873f038114463a081c183822e9a1a9cbbd17960cde29493c48553090c5e983e1072a0e7469f8b0301ba0544a0a424397960cdc1ca873f05c629fc4a484a31766) (q (ReplayFast.packedGroup 6 0x18522d1c5990c9622b2245d12f0af616647f680390566475c9758799257e4b0424585a1805e373491f83b902d1122e2c4923f1102122c15c8ec12471162623b80de8af744bc2cc8fed0e0a48ca293c57b225d0a7602f829d0b8a48e21c1d12f1fda18bc9248599070648cc44387fb0fea4bc497b91d7056616221c1d12f24921664b028fed00720e0c2d082dd249218bc01782b320b604344a8923f09ea1accabe89df2486249c29345a1a49218bc8978fed00722c6c8eb4383a4923fb4897838320b60acc8eb862f00722c6a1c1d12f249216643178fed007202ec08682b712a248fc27a83830b4248042d195c906860b5421145a38176162a2d0d12f017612dc2c5459d8566475a2c5d12f2492416c2c5844301163fb22c5d12f2b6248ca2bdc57b04b3492412c92328b131adc82d457b8886060c485456f82b2012415986f88adb14ec32f455589ee58d22a8ccd11966128c560454b990e2acc2518c9e873f0e7c199c33306c20d8c607416d99222aa42518c7e80db05b403683c705c6056416e944d2a0a15b42bb884705ee02540a88acb0b0505b6223844319ce22dc1e38e3b03560b8c0ac816d012a08c40488175262221a418e84530062132c08e8b71010a16a488d8f9b222d14e639f855084a71d3cac081c68167185cb0a88130fc616bc45f40a384a602f43cf85670cd9003e00780b30145148635685548a3f0ebc36941e582a207920a3c151028d139eaee810d09f9021e04391d489c32ee45d584a314e9131e6068bcc87ff00bc0ac816c87bf16743dc423fa9920cda07fc61108e5019629c80ff00ca0f7a05ec6d9043d0196402827f04fa08fc12a818b0eba0d2c7fd88731ffa10ec2708ff31ff216c403280bd0d5e132cab08fcd09ce3fd205ec27d04fe3fec21d8ff30b620ffc7fe823f0c7a18fc1fe84cb098e55847e684f71fea191c2f0848b01790f7e07f82550a4103fe29c827f04fa095428f854b07be09f412a856f03160d2c35780fe8adf18f431f83df04fa09540c5834b07fa03fe21d80ff09c63e3c7c4875f091655847c540ffa002403c3af956101fd147e12a851e8a97062c2bd86c08a7309544e6854b031614e4142856f0b121e543604589831608842c5936d0fe21d2421d85888b17421427191648b1316242c584e32bb641ea2c5d1470d2245422c4c3df0b1616248af458bac56162628284c703fa196c2f6456f831614e4142805d100a273411f913d22821e4c89f843b226a16c42c486af0add162689a85b1227e08fc31e863f07fa15be2659561221a44dc273c64709cd152ea0d80848a731e247d0427b84f63ef2290c1c1088e23e228fc08509c607044fa84471fc109962a3826485e740dc145907084cb035c7db40f381e6166a096c58d025a0992094c12905e503f610980fd0f1511ae23a819e88cf00bc260445b86aa2144a418d46877f0d0c1f983f510950ee606e80de84f324243f3888b04f10ede017945484db1a244bd800c817309b417b80b883ff48ac7f0912303fe486a1d5c1431289026e04d8554851b0a3450643a3a90a132c18f437b8bd24baa1aed14d13e90d3610583f8866730941ae8c84860300e4407863a85e320541a6830084933fac8cc9245066644b2123c043163503b60769360843f166447b41c7849202120bcc6830d02308a022c04520f10536220814d02f2087c17881c6843f17640178159043e15fc1d5421f88820534017815902f21c8c159857c838f0acc243414d888e00bc2d081c70b6a4f643a5814d043e34dc1ad843b005e199c2e482e52992089c35188910fda1d4436d8688844f00bc566421f9a6e2cdc17241c7805e05642ec863d0c7e0eac3e182470c7a18fc3e18179005e05642ec83ab08b61ae42fc8467088e089c012856903e20aec3478589038e0bac10f95c2869b085c25188208603205c63e42eb8e36052c0d442478792091a113c63d0c7e1f0c01781590bb20eac0f886b90bf205e418b948308f20ada10fc5f30c7e08f41a785ee82f310ec113821f005e05e41bc94c907b60b920bcc2eb005e0c041a683bf02f1087e017830105d6056410f834d06f6552a1a6c74102b210ec2d0933d0b6a16f42db83b9117203ec3d6421f82b2089c175843b0b42199c1a6933d0b6a06c435785bd0b6e087a1a6c447088217241ed8025043a259c4a686432c1a556c32a8aba835b2afc0d68aa28603089c33385c90a360bc41ed82e305c208741bc834c85d71d2c31785d9112e351c1d5422785d61d2c175933d0b6e1abc0d885a10b6a152c21d802f044d0bae2a5843b0cce18f431f85d911520bac3e1851b05c60d6c2e48301043a0b841a6ca3f2c1a259a180c63d092e11a40a6853e85d718f42ec854b0c7e22a418b85a10f56091ea4181f0844f16f410fd4c905ca125c32e846a838704842208fd4824310340904141804a2534aad412786263f22090cf9d2a7e3f52068c4df024101d61e480d100ea1bdc29a832702fa0c7c2b881270bfe0d3417b85bb0ad205343fe80a3097a06a2068c5bb0ad21bdc093814d0c0e365c19280750a6a05ec051810b043e0adc06780d080eb070c18f807505b2050203ac1c3063e0c9437b81270ade00bc03a82cb09a20ada03ac539003e01d4a3e41c3824e365cb0181271b2e15c42ff82eb005e049c2b781c30e4e0adc16e94a51135070e0a6821a824f) (ReplayFast.packedGroup 6 0x50740ad89e710ab0fa43e4c04d00351b6e1698552805f34dc2ce82b30aa600bc0c5836b029a17a695386448b5f525c350888911221f243f6948b0db63024110c22b0b5d011611085e9008900be500837e801f00bc00745258a4a2d222c5c02f0b1515ee017857a8adf00bc2b7483d805e20f22a8c02f0aa1152e017854a82db00bc0b64851805e3042425c02f16bd138601784e08173149405c40ed8a4a03b2178c02f05e109b6017826c835b00bc0d643b3805e0eca40ac02f10291dae292876a841b149410646758a4a19d22a1c5250a8510160178404908f00bc987411f805e047a405c02f101521160178c0a80d700bc03548438a4a2b2a40dc02f114901de2928076902f149445a480f805e217a403c02f10c91c5601787148d2f149434b46138a4a184a101c52504050de601783788ed300bc3b44707805e1c1a367c02f0d9d068e29281a289db00bc2764803805e28fa13ac52504e91fee292890680d300bc03447f5805e2f523f8c02f16c11f1e0178b0c8d1300bc34447c38a4a28a2339c5250ce51efe0178b548a4700bc29147b9805e200a2f3c02f0bcd1ece2928ae288c3149423047ad805e5662280c5250a011e6e0178a1a8f2f00bc58347958a4a26c23c9c02f100d0826292820882c314940b04757805e1d5a3c6c52511451e2629289e88eff00bc4e4421d805e08723aec02f19d91d460178b2e842f00bc10b474b805e25523a4c02f13551cae29287b28e4f00bc3a8442b805e10aa391c02f13151c7601789668e0b00bc3cb46f98a4a211a0f4c52503d110062928400801b00bc00646f5805e1dfa338c5250ce1101e017840683f700bc0fd4457805e115a0b4c02f02d10f3e29283ce834314940d043758a4a0dd21a0c52506811bce0178e74867b149419e433b8a4a0cea11dc5250475040e01781028063149401846f1805e29da375c02f14d11b7e0178a708dab00bc53546d3805e294235ec02f14dd1aee0178a888d7300bc54f46b7805e2a72359c02f15311a8e0178aa08d2300bc53642018a4a0802336c02f150d198e0178a828cbf00bc539465d805e2b9a32bc02f15b5194e0178a748c9700bc56c4647805e2a3a321c02f15ad18ee0178aa68c2f00bc5574615805e2ad2303c02f151917ce0178aba8bdf00bc55f45ed805e29ea2e7c02f152517160178a808b7b00bc54b45b7805e2bba2dac02f151516c60178a548b5f00bc53045ab805e2bb22d4c02f1579168e0178aa889bb00bc55644b7805e2ac2257c02f15d111ae0178ade88b300bc55943f5805e2b021f9c02f14f10f760178aaa86d300bc55c435d9e7e050a194c04704b20a2c0ad42e5a2aa575216acbad15f22ed470e8b8c84f7448c145922a823703dc4a0811a80eb053403a42439eae093a0edcfb9029a076c7f0827b1f59076e8a7835c8037006c9578017002a037c2a383c7159d006e957801b002e16942218435283a550c6a388af048602a40ed429da1b20b547c741db805e17ec9df81db08e212642de4243853a0fa42d292af002a037c0a68443283a0d6c18b836f1186090c32842d5a1ae40841949080853b507406f8c6a835f17843f887f525824bc422c8e0309ee5652023c0471f3d04a63318bfe808f011c0948fe3035e3f4c0a68ff11e72060c19841af896e04a4ad88fe282531104023c259008e04a415980eb1edd04a67f78fe304b213747d9804705660a747b7404784b23f040948fe3008e05147f741299fde3f0412c86370bc604a44858183048e0cc2094c2592b0610d47f2400f85960f74172836907e60fd416a940f001d03ae01f85930b92110c2d182ef065218dc48595c9035e3f942d580eb1fce16a42f18fc1059639c41b892eb0f321e743cd87bf25e21d3430185cf0d9604a47f884af0cde11ac7f541298886169418695431f9604a47f445a98c6e00fc51b41af9d82175c15c81af1f81168e2c98443108a3fba2d0c6370f3a1e6c978874d0e390b8e16e878a82b30b8c0ac8c18831b110c0c6459d8b3a053419f459d867e0ad4389458b89c2217c10b889d131515ee39b827912121f9c44594d5185a2a442518c228a4f223c35144c188fa194c24343658a6e0d92134c66f0d0209a225dc5930b1a44c2245cf9d1fbe54fc31b824b1faa3f747eb84751cc50bce1798f7c884f050c2a08fb6877f18dc25643a5805e530a0adc4431f3e056c81580df08f611dc898912d086a110412c86370b1a44a489386df074a1b520add131077e110412c80bb08863e7c04c90e9084e44a423a815b056d109e220825908863e7c31b80bb138212b421a9126877f10d4220844301763e7c4e08259224e00d4898858d013218dc8748e95095a242c89482b705964b1c4cc8343066d0e0e0178a6682b70b2c8158e711382056c2eb912682b718dc2c685c9006a01f474a890b02b655ec244842682b744b4433830d061644cc0ad8330853b103405d82b70bae112212cd12f053a110c12c429da49215ec14e95c90b1616248978599053a57247f68039049e1e6496083830056162c8cd923f077e12946e6859c877f35cc897429d8af644bc2cc83831fda00e41df802b09160acc8eb85e3049e1e6495f92c1053a4c8425285a0891744bc045905a877f15ec1c1912f1fda00e4017890b0a4e0cc4245905b021a168c92183bf23ae12ec26043bf805e0b2c17283bf0d66))))) (q (q (q (ReplayFast.packedGroup 6 0x176c0fa843b0a85042630f8023003a025c0258b5908c220641e382b527310076223801c81f70af4478401d8c3e025400e843d0f65007630f801d087a125a076c80313a22ea41168c790d0e31ca00ec43d116e025407d8027012e062c1be806d26c2084c08e82dd2c0a187c2b982e10096008c08485a7003a10bc0768311056e1eb423c845d07e104964a0894481db22dc30f8573012e0b8402580ed063a2d8ca1380d70f020572084c18b26c2084c04a84890c5e042441880ed0726550c20041098316132c31a8109024a021414184cf039204c2092c0430382133c0929219241e1d7c8c641c183822252084cce7139a133c04293d1222d03ee01382dd116e187c04a80230cb2541204bc443012d03a64b28411199e19bc6684097809610d49b094c90bf6025c1b58336812f187c011804b03b2162421a9361251a03ec10984410ae618bc04b80e90832106c23a845d07f62322074c7a7090a002c132824d0356256c25482b1057d025e025843526c217ec1ad844101f6084c30f8573004607642c482e101d2025c46140e98262110421a861f0c8228bc02593610bf60d6c10c82132c0a22dc2b994c903b20b8401184190836118423a845f08ba19d41fd8143124a0424310866f127210bc5828bcd17362504a0040b58c5e40347d38b1b1f89012e30f815102a6078c074861f00460c8439f81e317ee02d43a1804b02a6054438680d7284a0f642b8825b0712068c1c78391025e0bd4156860d0a024b0a12dd059225a03ac12c41e382a6187c01181e2816b054c30f8023016a078e0a58512816b0c8439f815302a2187c5fb80b501d3362416140b586421cfc3a1804b02a60544386861f0046122412d80b501d20e2418981a3071d03a631790592462491402088a1030203a205ac61f00460c8439f825b0e86012c0a981e30169096e0a880d683c705441c4814b0346140438d40b58c5e41649189247248a18fc12d80410fde060c12c87f323fe16443a686990ac1012e30f8023062a012c30f80230ff603ec261861f00460c8439f874305621fec01381e30f663b046c48315016a0a6ca1a836981520092025c04b00a6009416e869e8643187c0618640848718f431f814d0312030c220843b0bb617640c58243079e0c842bf846308720acc24043218f2207d2121c63d0c7e1c4c170835b0f8a090c27d847d0ac6050c5ac832101da117c11181f48643172426082f38b1619fc11e42438e26150410fc2dd01ba0adc2be8898835b120430888a68187060c1ed80c30302110401285bb02fa05440a6814b02a60c0c38d818f035a07b40cf875d043e03cc20b876f0a1e196c11e421f82a20fa410e813f0a362fdc69b837907121c74401873712dd07b638d817d02e2054424084870c22142c17541ad834e0c849598541090e067c079875c8187060c0be8181088200942dd81510436176c061412daa2e1d443c289408187054416e827308120804159851f0ffa1b0c21c40bf817e030c42985b7095e192c33083bd070502fe25785b708b21cdc0618891106e16f405f8683072a3a64350846b0c96134c2ae40c38b7a02fc1ca87ed0186116441f84ae81871ef43e785bd0b6e0b842d582d90cda4b742e240bf8b6e0d842e240198d461adc35d86b91d5e0d7c1dd86b2802f327c694890f1a35002ea0e80df088210d400d8443255e1b2c9468015002e002c33b8019017e40d47bd90230f920fa4385830719b21b9c3719045207e0b2c0f640bfa83a037c22084350886005c0058019255e0054946801b0d9618dc05f8f731ece38941468485043e0c342f185e11ed63dd41658998817f1b2c05f80c3051a1214096800f056d04b639f944b0c51030e8178637126a381205fc6370d960a2c68f947b0259006633b928d048640da005c0170886507400c800b008e06b47c9400b85e6006400b8435283a0434061828b01d6164c99086d1001602fc86442f38032005c220941d04b243740d6c1b910a9006600b84430882037ca0e840d0cce067c00c82590f920fa441381b9037e4f6c04584e9021a0a1c41685270bdd006600d84410c6e006408685a906ea15ca00cc637002e006c3658443283a011c3e4860307d221d40dc87a31afe3dfa00bc01b0d96110c220941d081a199c376801705e600643e483e9035a18dc2278602835b06b42e881bb1f2106b6086808b050e0f0c3b881ac80330bcc00b801b0dda507406f8435088200641b490dd10be4a0a00cc01b0dda110ca0e900d1f26067c00c84d5200d0da608683690eaa0f2a1b4c8ab0c5e1b3a179c017283a037c221928d086a110433b8369048741948388f7d05e64c54121436981be110433b801700361bb43658443086a507425683bf20de3de46038368895b4a3480e8f6520460a2c71243bf833e037c2208677002e006c365844309aa00648358f7705160da62d08d1e80334abc00c9580802f006c37692af0032037ca0e8017206640540cf84d52b0240c200bc0c300361bb422180df283a005c0868f7f0baa0f2a00bc01b0dd21bb49578017086a11041b4915b228618dc25685a9139e452a1b4c19f00361ba437286ed255e005c21a844101be50741b489cf0b5218dc2dc83ca86d30da41f481bb0b7241f41df907a86d351142f9851d06d1030e43280c310b12196a0e908500361bb48ae885f83760f2e1e583e890b3) (ReplayFast.packedGroup 6 0x212c12a842b044e1c9c3338577115e14c437c8d3711ce51fc136852b0b5d02de07e83030aee1be2053c671035102860a6818301421124a03884a81430c6c1ff409f90f2154a020c041119d00f60018447000f000c0028007222e00f4908920f0c6e413401f809f05622c6c8e3409f800e445c01e825f2422483c31b904d007e027c1f491f703720604042409fa09a06ac04f84a92412471c1588e2b033a096a01ec0a700da0dfc00880e90aa5001e88b9211000e091401e904d090202848e382cb1ce254140c08e568143445c01f8345241d00f690786370566471c0c082470109001e9079211222e097c177904d0c6e0acc8e38a270bc6001c436958305721d3490388631d82461a00dc8e3010900162218003800a0ac40014005800a3db415a8002800b3e747ef8fbf0bc6006c002814d1fc227c4a1d40059f3a00fc7ef8fbf0bc63f7431b8a36800702847f08fdf007a3f5c2f0801b1fb6011c36e8f9d11a24d9c04280051cce21ac7ec80032582155414c40a19fbe00f47eb801b1fb6011c050808511a23e72050c1211faa006c01e80a11fbe05347ee858d1fae3f6c02386dd05663efc0e581268143120ca0e8494807b011c00d8fdb02423f547ef803d010a028423b8f6d03863f742c686370c9a21d43d192ff1f39028600d8fdb02423f547ef80470dba02a4a0e86f7022d00f60908fd5007a11047ee403d808e006c7ed81bd02423f547ef86dd0c6e00f423b8f6d0c9a21d43d18d7f1f3900f605483e9009a335200dc1211faa3f7c0508695029a16947b68fdd0b1a18dc1ba8085007a006c02381b90952027c7df8fd7016e17dc23a847107d226945be401b82423f5405086ed04963f5c23a801a849704847ea824b01410dd60908fd501421694029841d1fae092e34a8f6d1fbe092c7ce40a182423f541ba8f9d1eda00fc0908fd501423f7c7f0859504964bac2458fd70f3a11d497880a9033e180c3378cd281430e0c7b680851fc204847ea8fdf1f3a092c7eb847501423f6426d819e870704847ea837588f6037a1acc0d70a8e239a1a3c28b234d0c861a3855285871db41618c7485d302c435a42c38efa00743df42bd8b622cac25184a7164a007459642ad8d121c9c208839703c507060e083dc852f202c15b416f8e6a0ed20a7c16f029d09e61cd852081fb082c07e41d38e3e074a10dc1510435096e0a88720847f0e542ff42038406151a0efc15108a50746459934083330f3c21c416f82fe077a08bc16f07e90016269800480bf017caae40e786d608c40a881d1078e0c9407381170b3a1cfc1ac94d30841039e0a883c7064a132c1b5823306b6039c11f864904ca2d4c0cc825a84cb04c45b786bd28262e6a11fc233078e039c11f826502a20c94265835b0822096c0cc8b5302622f044e58bcc83330f1c1b5823102a210d405688e914c6534c3908a1d0af2066420d8583041a1ac4459425b82a2096a132c0e702a20f1c19284cb0a36096e0f783b909f508fe0a8832505ce0dac1ad823f0822146c2918249833a35ea11fc6570cba12bc2e79497259e52da073c151078e0c940e882e7003a05441b5835b042e08fc39081ef031e146c208872319b633e4613822b01cd08fe06e83a683a30f1c0a8832506d6154c0e886b10e420adc0ce82cf085a04cc99889b506fd07462a98151064a132c0bb82310772037411f81d10be21bec3a2822309f618ac215423f82020dfa119c23102a205341b582210d5e154c1e388e908760374a64837e84430dac0a6823102a2176400e85db0c7a18fc1e38d1705ba1e440bb868f11d217c442382e8843f0b7403442198462054410f8b908427015c07841fb85ba040a0f5c4910f8507a60a9805483b307ec0ec41e38e121ada0ecc655044210120e4c4cb1399070625985a2832f13fc1ee415d8c76129c6444125a54e08fa084c15b224903b61af827881d310f4a6440d988362d6204bd5ed2739012e223887c80475324006401d812e007406c8023004a0d6c02540d981b2176c2ec814d052d012e025802381b2176c30f80230c9d012e00e80d90212012c21d8d7d01d210ec9b0814d0bb61764170861f01da14f423481f5023a0c92076c2130e06035c07694a107120922076c21315f60c941e7891481d3036400e8097004a06240a6810905c2012c30f8023056a015407681e9033e230c06b80e900ca46da076c3c70a8d0366084801d012e0b8430f80230ae60b744d1869f06b603641e3812481b3007404b82dd13460d6c30f80230d3e15cc08482e10096036450e81ef0249036600e809705ba268c1ad8449083e05dc0c4861f00461a7c32087292c0a15cc08482e1009602ec1598045024a210c06c94cb032e1a5c0f580e10926146c6d884b109960c94333815d01da24445d081310f8e08b434340ed8c5e1e9c15f85e3163603b448295d482bb572421f86df0262562c5c5412584ca230a084c01d012e0b84025861f004618bc08485732c0a0b7422489a30d3e06240bb841f06b605740e080bb01ba036c1598461024a084c249839108fa146c10184b10392572409888d7087e195434341c9aa2e26e432a84110d0e270c4df8b291882282c64a4125ac0a187c2b992a50bba18140a18fb70249070630f8573273208cc229415d856a2d649cc848109261a5a08ec63f044504260a6811d0bb6176414b8108823b)) (q (ReplayFast.packedGroup 6 0x1a63ff8a4f0d8100f600b862f090a1e9c15f824d058229347bf401f85c20b0c00f873d0e6e333a00fc2dd007a0b84161835b002e007c04085f304ba1f8c3da836b00d102060a884110a36051c2478584803f0b7401e82e10586007c1ad81d907d20fb43f187b506d601a497a801d067e1542034c5f317462f9460d9621003a32b200fc441003e005c01e85c906b600743ae821d074e0b84119871d0bfa01842f9889f198500f61708069007a01b40ec8017003e02a42fe82c3003a0de410e8c030fd6213c03e8007030202141d3866109c617ccac58cc280d3111c01ec01d06f20da4054801d003e501c1d384490bb617644a6814d0186556c195874f0c7e18f40fe83fd111a0ac4415401f803a007c1b58017258e0adc1ca82dd07920ebc04182e106b6076416183e907ca1f9c3f187e50f961ed43e98861058618bc3ae877f107a08744708257296632b44ec86151966312cad7852d0d5a51cc05982410dc1007e00f82e1007a01a2020c10922563e6c198403d803e0de4020401fa58e007c1b485c9002e01f43ae821d056e0b841e494b3072a0de438e83e7007a1f9ca9f8290803f1e1c2ed8441003d010616e875d00fa005c0038041010218bc2ef8577039e5134277408188de2dec05886a880d30b7405489a280430ba4292401f829a0b7401285bb273a123411e834f01860c8a00bc017088e0ad400b801f00da0074024859d0122110c0c0818702ea5814201852505ba01a422b81350c6204dc10183aa803f062c00bc2e10042007400f814d0b920d6c2ce80bb0102028c06381d90186090c21d8189072a047c07a816b0a3611e40bc80650242005c1ad80f503b2049c15e80b7190252cc340866f1256494404e888f09b21e3c41a949909e5049e1ad826911261f9c3e594e7024d05e65e08b95026209a45e6416b86b6172408f80f503b2053423e84fb096204e40bc8bc1172a05ac5e64179829a0d6c2e4811f09f612c407a806502f103d60ec819901ea14a474c80b68333152ca3487f082f30d6c2e4811f0242005c0ec814d02d60af405b852f0cde0dac07791b682d70d6c13488930fce20cc2ae812786d630ca090c16d0242195c68c86ff1a35048674c852910a1047e40784e1100e085c37a889d0d0233f471f8cf8818f0374051c01f004208cc040801f056a00840a6801d0b3a13442a383a7064a132c27d408188820082021c7c10419008600f808109a20dac170859d0c5e028c010804301be37042a380450846039c45787b10f4e0acc88285e31636073caea404381020ad42ce80c7023d008600f808109a20b842ce802120223e447d4859900864bac3d087830242049c06b900a824f007c1708021010213447c88fa9008640442cc92eb0f421e0c090859d0a8d04867d480430356039c0d9830d1f9d0086051801f01020ad41b582e10b3a008413f80df018e047c6e085470846039c45787b12a7e3ed208fc0a30102007c1b585e91f6d031e28d80d70492161a010cfab0b1a007c04084d11efe007415a818901be3e847cd8fa509960c94ac0815700420b7442240a3803a02043ae4097a32a031c8744081803e0dac04b8081056a572419486ee8103037404b9605003a007c1b582e10b3a0e5406d82b301021d443cd8601071a10bc1c5854106160c3402b846d0b8e0f7caf44081872a0d6c0519517123a18b4300838d07161504185830d08da171c04083df05161c5c45d83072505028e0ec84a30146033605b8c0f190e3abc10b40a383b2104428d81430e8e23d40bc89bb110639643f8409781ba0074270801f06d60b841ad859d01ee025c05680a3179902b69e282648147007c1708131003a13841b58b7715fe15245ca4097803a138400f81312c0a0b842ce83950eae2504263809701b60acc33781a703460e341c5854100ae0c2c186846d0b8e073404e4097ac0a12fa00fc0a301be037404b88b7015a007c17082b3056a16740ec840d003a10d420c82f1019a04c407b80bd2966199c5be8313027e1ebc1f1877a819b242c473835d025902f609880f70c4219bc26385c481472dd404bc2dd056a053422080250186025a00fc01f0882028c00f800305c20acc15a859d017602f4b02864501ba11ec23b8d7d023e18744a08f3f019a182c16a411f8c8a11ec06e9605056a141c066c59d02860e8c08f40bd886a007a051c01f086a007c220800305c20acc15a859d015a037cb0280dd08ee18749df83910a2e25040a18506803f0b7415982b5004a007c5ba863d0c7e0534a2480a300421eec195401f804a0b742ce804f018602f4457827326820c4c00f88b7052902f60128a4105c20b7415982b50b4e02f42b4827326822e4c0b5801f076e1bf46da819905d502f65108025000618bc2bb85790b7e170c066801f004201c413781d7047e0e2c79f849d08e6049c2cd80bd0241049e2ce8540819b013c13883d5019e03345ec838882434844a9f9120817b472447f9213222e00e405e40a3808a18bc09080a32246445c87c91150db21052051c62f0fb6484c05191f6824348443ed9120822f0aec25540fd8c922caa05bcc9d15d612da053c37f0afa0ada050c0a1088602842d2831300a605440a6817103065214425814b063602dc38d80fd014e1be422d8d470d2a34dc14b40a78b4a0dfc13b8273003e0b2c15b85110d2a11dc05340fd801a) (q (ReplayFast.packedGroup 6 0x328a00fc0130aa5007639780308037004c58f9517094e1d4200cc0e501c6332200bc01300561bc42538bc08027008419f82e10026007c00b8019090e12042a0850b08ca0074012801b043e1aa2012c013003e005c00c8487004212042a0850b08ca00740c58423089201cc0fd401b80422dd200cc01303b2007c01088b7003a106400d851b08ea150400c86672a8618d4299802509c204c44a087af087e012c0b78178804b007c20c80130036150423a80190ad6084410395430a6600f4012831706360632012c0210049006600c80290026007c00d854108ea2092014c019004200f40ad825901d6009401e80170032417400d851b0042004c00e84e102621a6c01488d6807b006c28d8013003a04b4a8b875108222bca012c4430651006601088b7004a00643d7835b072a006c28d801d05ba01a410b84e105ae00f420884e480d30d6c1ca801b0a36004c0ec801d00d2066420880cd016e128c75785b480d3004c00d8541056218041ad83950a36076400e806907ca152c05b82bd1826310c5ef8c810cde52cc3418619118101a63f288610fc61ed43f3888b06b60e54009801b0a82146c158860100d201b404180ab179a238461a408382622384619406d8026007462b8b4719e209e467940698fca21843f3888b17fa2c2404d8bfa807b006c28d8013003a085c37a82d70822204c30c8cda805319bc0cc401985620094009802100360c8c21a8181116e1ebc09f83950a82146c0ec801d002e18bc3fb803d00d20a340ff8005021a02fc37a866f003202dc2ab865c804b007c01080130036150423a841b2c0a005c187830905620d040c682070996146200dc01b003e106420d80212c0a550c0148317063601b43398091004901b600d801f115e0b7420c86350cfa00a418b868b04e600841d786670026005c0a18081009600148c5922320a20264912404b80261dec130887b0972252a014c01f002e120c00d84190c6a007404e4025804258149df851480370b7400d801f002e120c00e8025061e0adcabd854509e9009600f8021004a006c09f80170906581445b801d28ae00a44cb838d009601a4002806d0106415482b904b20860dcc82340838026007428487f1021a06fc3258199095d01b601080170c5e488c8289225244e472c2c782c08097004c07b8941016647fa014c0210562006c1ca8025027e004c00b814b075e00a4a828ec1007a0a34473874700d20014025810d0de901a600e91df0f26128c199404b804218bc00281ff021a19bc05f403d8026076400e84e101ee012a014c025003604fc00f80170906004c0ec8021003a00f414d80b100523ee40a184e1009702cc0568178807b0084009801d0a4a3ee421a803c804b006c00f80170906007418583150139006e221801b003a10d41788021002602f400d835b277e0084b02801311ce050c62d85148037008445b801b004a10d402580690f5e0084b02801309960d0c9df823511cd01a601088b712c10096206802100fa0dac003401b888610d40108013003a005c0258025000a021419188e7051a09ec0dd84cb0036201a025c0130042007401ec0bd09c1009600f8189002e4a3421a84830836008400e803d053a301c7db806d0272012c27b81a7034213d402b80250c4204340919153119a57a2025c01f002e120c00e8d4f0aee031a01ec0170042004c00e87470096020c24280690f4e1b5c3f8865103760ac401e40838026050c00f8017090609540368083034e13d2041c0130286007c00b848303b2007447a88090146085c40386f518061f8c3da82dd0106128c71f8ce0814711b4145850280db062421182d10f15012e0098189003e005c2418021003a047c06984cb02720c9415882e30145009600b928d01690086012804b004207d400f8013002e17d40f88700804b0084012836b10ed012e01081f5003e005c23184b48043009400f801d002e15fc025817f088a02440b98095030a12043c686110d6a008423984c50b96047409e404b829a012c0548013004a0b840ec801f029a0d6c2e4801d002e030c1218441023e0e5424387592bba13f407a810d09ba12bc32b82690cb9012e2bf8025003e007400b844102ee062407f8480804b11042e48013003e007400b8481090e0b84223804b018605349df8025020e14d4282806c820f0b84223804b003e030c0a693bf004a18f431f8017090e146c2e48013003a15043e2815906560bca012c63d0c7e007c00b8487090217642ed8013003a0bc401281070a8255ec0ac8713047a1cac1ca834f0d8a04dc3e284e6826f007417880130e0e048409b80b72802197209bc01d06c605b426e81278d664c8c1ee41218262179c3784107879e118c395406d8656047a012c01d0ef61e4c251839e8027007c012806d0026106c00b810f2ab6079423a82b1068100961708025062e00941188151003e004c20d8017034a0f3453181ef031610d403d8531018f0b740e840258316039a009c01304420092009c01f004a005c240801d090e14dc49980c7089208c40bb86110866004c0ea8218818f007c00b8025090200741188091029e05cc30881fa804b00740368025020e01b40a040b38262133c3bd82611e7a252a054c539003d028e3d3824d002e4a3431784850f4e0afc58d85b90951027600b82dd132e0ada041c2d727de336a040c54105b5) (ReplayFast.packedGroup 6 0x24a041c14d0882020c0278155056e0a8400f83ad0a8e4e640494083829a0c7c097843b0302020c15382a1070a00c400f84250126059401640938302003407f81da81070adc30085ad03c2260203fc4a5175d01d61658fb880e70d6c5b394432b9901b614f8a4480d314d4b00403d80ea028a010c09300fe0264039806d01d603d40a3806d0cc22134419819900d2008404180c500790086353803d0cc221246ea80cb0042554c19d407f812601b4075807301ba0f1c03f835b06a101fe0368147013608b4352802125fa2134445807f0079024e06a80bb015a129c25b85cd01d61ce407a80930b6a0494341863b01be16c40a883c702e6098c04a40df82221982049c0d5017602b425384b70b9a1ce41b585a3000e18ec104892b0b62223c00f87e10125035605684a7096e03ac07a87930b4618ec00f94331076049a056cc9d01be0d6c3bd81670dfa007c6488681017603f416180ad0b9a03d4a64849b01aa1e5420c869d0cce10ec2d340df81fa327405680bb0b9a007c648892b01ab03d41618c912866325c315888902ba032e259882f107231a46e7841f0896125a05dcb950d7a02ae253802a814f1ac400f40a1820218ac08587c2812f02743d5404b900a56c40259210812b0f7425b86b30c764c8c2d140938a5603d4075849b2866112c0e081968123532421a9398811b1ec43e64087813a0aea040c5f90b4e080203fc6810ea501f628d834880df1a0c1b085cd103d017e426883328b6107c24c849701c21c640af40518d5a06441e98051066a0cbc10287d680a31ab41e9885d00a21f641968dae80bb001c0014051844a1f7a025d24f2186017c7fe404984ce01743b040338652056c02382590602025a013c5b305d5005e67183bb0349001e0038027056a012406e818702ea025400b818b087a111c074801f014e0fe4388849708ba02040198124804f062c0248443000e03a400f960300224e62003c04b0cce061c0488181002e062c0248443088e02dc05480072b02132cb058135004e277c08182d105b2091414193e701ea052426f857b046e14dc0b54007816e012c0c3809102ea02540c0801703160124221844700fa01bc003848100a218442924007816e037415a807f0292024c003407fac060fe4386820280df4e9c1548289038d01460c381810902121c03588af1a8e01fc3c680bf0d5204f42b4831101f60a0a025c181002e062c0248443088e5444240848700a20d4c05b4017801a062c024844301d20254048801700960f3405393988097007c09196032731005e15a80bb018e04c400b8187012205d404a80e9087a01245a1802b031601f400f80a703be0fe40c6870f0e1a1c44382856f092e127422e80e10bce129c089833916d62f344118b770ef2183c0374049816a062c024843d030202540ba80ab018603a406180330096007cb0180110776151c21b404b86c2306c02584a70c0d00ce01982ed05ee1eca030c741078a24f2024c04902ea061c3dc80c3002203a400f40518a0a5584264857f089900e6028836f0071014602880df08f611dc15a82b30832083c01c84350882110c03080d50c4e1afc3358719020a05b40a18305037501861ad80df016e02fc07a8061010e032c18693eb02de0e5c194800c810f02fc06681a3073a11dc23d840d010d00e606f82b5086a110422181b30071021e0ad804704b2475491e82ab0e4900e620c820f056611dc23d80870d96032c08280d5016e02fc07a80a1035214ac046815b08fe011c194803905fa20a2046c39702de4efca7540878832083c159847708f6023405f80cd034603d41ce923d246e011c0438258811b106410780cf056611dc23d805101aa189c35f866b0f1222f438c8143060a023413b81bb80362c820d9c0df0832083c15a84350882110c23b847b2c0606c406a84990e220d320d8c00d11ce068e0d180b68353239c00640ff81fe02a20d2c2b9003d068e05f852f01990666a19801e831b00ac57f8185894e1b4a0bfcb951782562c2f6406b8dda1b9c371806b08f2053433c867b08ea05fc2248455030905fe33c867b00d611e4376817f030b4f0415b417f8dce1b8c03584750a6a11542bb8d37030e05d430884732992007a053c18703164e9400f406b8dce1bb4035933b014e07e434a80c3102e11a420582750ed6170422440a78cf219ec03586e30dce1bb415b92c72782205c22a849d299222141058999061a0fe404f406b814e14fc0358407005e570a053c6ed0ec5004e00980a68143004c050409f8026027a0b9c013064105be00981e282db004c36d416b80260ab2011c0130045003e009800e82b3004cada414f8026212a0a4c01304d9051e00982508283004c233402b802600aa09cc0130e6504de00981dc8267004c099412d8026202a091c0131035047e0098714823b004c3b4410d802613b2083c013042903fe00987f481eb004c34440eb80261efa071c0130851034e00989da819b004c3a540c780261d22061c01306fd02fe0098726817b004c35740b7802610aa05ac01302910036009800c8167004c0d840b180262c7a056c01328fd02ae00983a48153004c11340a380264f6204ec0130e89026e00986168133004c596408380263052039c013194101b60098c9a80d3004c64c404b8026307201ec013192500a60098be6804b004c66640218026)))) (q (q (ReplayFast.packedGroup 6 0x13a004c9610012026a040c43b004500c6003803080e72804006406b809e001c0358ce706160dec3cc87a5061a0064040808301162d4c3ed807300a9022e09d84cd10f254aa041c00700d6339c185837b0f421fe402283430f4e4db402a4081809e031c186800706160ae4265808100e74d4c224406b812601ac04183130cce013c16c80210032001c9df807719ce031c098807300fa0bec602855f036e1a14129835f0d1901f601093f5128201f4ae640738056001c02380ed25a2129c5bb406b81260bd40418313009e0b6400c82e7000e00ac9df8077018e132c098809b00d6071c0459483259a01cc253812080d7104c205806b0192002204dc11b0041024ea9f805081070064193802712ae013c003808302e205f426584bd01e624ec10987fa81071f6c02880c68103423c31182672bb9015602a827d068d01560038a1e806300c41458a4a809f013c1b7801e809f013c00c800700ed013e00c801f0136001c189804f01020acc041939d017a17fc02f85d3189e015407987da8107007ca9f805100bd0206027801f01360c4c40283e10032001c61f82b725d619943cf87dd01024e7405e85ff06e2017c0038fbb03b6020c1404081809e007c00382390f163ee402f404f81360c4c00c801f000e103c04f80810b02132c049802701e6005600a804e81030acc17c840f062604bc00c85a702ce08e410d83f908061c3c38687110ff6258413783b10402118c040409f803e0adc04f80b3254224c42f2409f900a001c61f92eb0f421fe403f887f00a1026e00c809b000e0c9c00f8667277e08e43c581db00bd026e00381f7003d022e304833080330c3c18882b50031015600388f926b6283a00cc3090031012e15c8048803354fc00c8805136e005e3cc92bf002d006602a843b100a001c022824f0f421d9c02580190116027a00cc0550876001c0258045072a0b9c2b28fc300322c6a02ac09b100a336409880a300aa02d2051d1a723561a648c3409fa036156c82f4055800e169c02a84490902501c0f582ff0f29026e0038f711ffa0bbc7fd406d9ee23ff46718fc2802f01b4143904d24220ac400b91c680db001c7b88ffd002e0ac47e14051800e01b200cc805049e1e7c3e887a10ee61e6495f80070006358c7b88ffd1ffe3f0c31c8633060e0654a90952700321b341128daf022a01443ea83670d26216a04cc01f140202da04ac2d9005101fe00f805f8022063469b809300fe00a4114802b0e72183c00883d7026202ac2e283b30daa1a0c36f855910921ed445f88570d221aac1d483f31e7e0a4c162865f08ba017c3784093805601fc39c80290c1e00441eb840f0262024c11480ab0b8a0ecc34886f10ab21ab4340857481270614015407f80522f3403f816706da00ac39685ed01ca004457f860f04720f5c1dd840f07f22e0c387880106aa095417382c70f6e36ba03fc5ed00562f340088aff17461cb411280e50c1e2ddc1dd8095178a01fc5c188230322024a03fc5ed00564f2c43382fb0a9a117403f409580561cb42f6822501ca183c35581930127153c5e0407d845e1a0c1af8c0900fa104203ccc5905ca09f43b24031a106424c13e8f908053007c1b7801f04720eec1fc870d005202f40a68079000e0b5c01881f700e100c62208031275a03ca038c14d0646159442093bf2b0e2072014c00700523ee403c4029803e08e41dd80292c0601e4a82827104e61e2c0b280710af24efc01382d7115e4eb418f880d056e00e40794029803e580c11c8011005201e40b383bb081e0fe4387871106aa0d5c17b809303ee054c01388e70f86068a049d44d0aee0abc15b80cf0a4900a63318029094e2f9203ccb6b01561baa030cb1d016212844dd8398802b05342848147002a008440a84a7104100560a6850904720fe43878015262201845dc8d0906c2309a00ac239029a16ec2b4832702160b6411c83f90e22512476080150f6602da030c14d0a12051c25386530c8e0d84321404f828e342c253864a804f060404680270072013c2cf8407019e11240c1817d02960cf403c88bd029d009e01380b50306009c046818101260c4c7dc86b100c2007a049c027011a060415b8fb9063e175ca0e844880c301845fb4027856e004e0c18151004e02340498183030201d400f8fb90026103c0d386c711e60fdc3c540138a6a02340c1809303023ee42eb807502e205f415783a3093e02340c18093030201d400f828d12160a4c0a8851b027e05c40be82af07f21ca405b80cd01fe004c05f80a912d210340da83e302dd024e0c18151011a06040b8817d02a6052c15b8093004e209404a8435110a003204ac181011a05c40be815302960adc0498480804f05c40be84eb0302150469b801f0542009a049c5f708ea112405781eb116102360c1803081071b641d04031829a11040c080830b7615a401880b301460c7c097815102e205f40a984cb1a6e1c6c1fc85470a82142c38882df035a0acc40280b7021a03fc049953f140e0234052910881274a248a0828724250236a9f8a071f5a45940d788868063020c00f82d30b76053401e831f0d620274097804f03c2167c0678541006205f404f826b0119020e041814d063e04bc21d818101260adc027859f019e05f410680bd0b6617fc00f862506f9024e041814d017a024c2ff819b12c1024e21d8083110a) (q (ReplayFast.packedGroup 6 0x142d9800f02fa054c0b8871b001a002c13587fb034203e40a18541093606a2005c01f0562002a006cfb909f20032005c3950eee002a007c005003e16cc04e8323277e0b9c04d8fb906b20b4c06c80910446002c1358ec70171002e0108149006100160c5836f000a0d6c01286670016146c0108131082205fa005c02506320c3400d800b035607bc01c8ce7004e003c18c81ef061a004c31b8e21056600bc4de80d2804f0004084910b06620344896402581ce002a011c03b03e61b5c2b382c880370f1c0054013800244f4000908304b2443c278915a8017008c002836b030604c400b801f00160acc039400b85720adc94682a100fa004a002c01f0046002c00282b301ba280406140058016039c01181770312007c01984bd030600841ad82b729a60e0463582cf2b02146c208801b0ada01340cf800500f1006e0c1818903ce0674a6794d301ce0dac0998775012e021c06c93750085002e00080230f4e060c019801f00160acc01c82bf14020114aea85e300361b2c730401bab920084213887900c1002e0008033004657243d381890306007c15b848505420b3c16684230036002c0ab80250b1a0ddc01382851efe06e47cd95d5086a0472013c001090a11447cb803720e500960008fa92106209c01b400bab920c94b00800b2bb1008e00f803306d64a9c35880390891007600082590976010200cc04b003d004e0008259008e0124874401183b203dc0638559179a208c031400f800244fc888908509e24572005c5350711001601285cd199d00060058001000a0534191813f063e0e5400983c9075e0f1c1dd8021001e00ac39d86df033e0fa45bf89950e61003e00380050882002c000814d063e0ad461f880525d61e6495f82b1001e0ae4a9f800b000e01b4143801920990016002801d02a2054c0098011283a339c18d800b000e009c10d817102fa0adc275833d00ae03c402395b107d23dc40df8ff8803b0014005801100265074049400580160004002831c8023002c000831f000b0ad400782b9000a008a007c3bb003d002e01f802300260004007800b0072014a005c00100160534047400b80260144005801c801f00fc00782b70026000402a8151064a00bc008836b003e05b495382d10846351c0b180c280ab00fc00782b700261bcc02c802f06d60f02029c055029a014a02ad53f00a90166009800100a713441924051800e1e9c24285eb00a900fe1f78033803e0ac41b5835b072a00841e480318eee014a011c0130169005e1b7839507920f1c019400585620012009c00100260ad400b831f029a008ca9f803900a1008e0008013056a005c18e80db0061005e00b8013056a053400ec001011d005ea9f801d002e0154003836b0ddd007600982b300fe0dac03992a70045005e01c80138002001c00e8017063a0c7c0a680132a7e01440f48031829600c403f40138832106c000801d002e0c7c0a682b7000e00fc03a801f000e000418f814d1f72106418e81511a6e01bc009817108b60cda01fc001063e0c7415b800700fe0b6435882cd059e0a8c15280970ed6052c3fd84310419005e003803f187e007402c953f00a20534402801725d5016601f83c707924e64006403f88820ac400e803f07760694002403f88320ac4000807f05b20f2403982d3007e025c191403f8836052c018c0670019007600e805b056e003ca9f8001000e0dbc0f4801f025a0b34151823b007e0154018403f829a0c940bd80a1035a04aa018c007003a07a41b7805b056e007c151823b059e0b34150836b001e0d6c01880e72c260f3429d836502660aec03d86c90f8100c667380210262001c0ec80e30fce1f8c3e5805900fa011a00ec4190882016c15b800f000e0dbc00f82a1059a0b3c1518069003a57243d38485284200fc3d08dff030600c2034c36f01ce013409987aa803b0dbc20c801d012e19e4309800c803b0dbc20d84410002001c19283df02961fec0bd861b00ae0074078804700d2250202dc2b102820fbc0108395078e0f241b5835b0122014a02cccd907a204c407892d100b2016c11594d70eb62db40c88af080a702a407f857a806700ac1ad80c70f2e129c0ec8178800b001c146800500d6000a00cd1c719c64842000c019007200cc1b7800100660b6400c8007021e34dc569823907f21c4469b80190882001c1938053025e017c1ac87c300df1104003804f804e06c2019c01f0002013c15b82a1014e00841ad8007061a039c0ec80e30fce222c3e5836b003e0b3c1668001003211041738423085a04cc37b851b086a104401995cd14222c4c0378158809f013c189801900a6008400f800108820b9c00382b70d620f7c096807505420a8c08c815100ae04c400480f1008e4fdc001404f8032000419385a5003e110400382b70d6204b403a82a1021e058421a813100fa00ca002c00705120a1c7e393652021000600c844106120ad415883bb003e0ae4027800500d60c3c042831107be001c94692eb0f421d9c3c18089263610d4265800080d7001c146828b24524d948e6404f80320eec00f803d886a53240a440019326000200cc01906160204035814d009e02f421d94c906de0dac0c484cb10ee020c16980ef007a0e1c04e80c08107001c1a580b6803301ac0a6801901020c9c046804f000e10ec26594c901e602da040c06b0102) (ReplayFast.packedGroup 4 0xbc0138fb880570c94265802a805f0ae402f40298b6600a2016c4bd0051000600087e8805700044e6402785721e2a012d4c90051007e0009116803b000488e401b8002445200cc0012235004e000912080230004147400f8002448a005c26b00510026000911880070014005800700ee000c00f85b30022339c004817102fa1c6c0a9814b097a1fec02b800f0026086c03381488027007c00382b70d6204b4150802d035a0e22007c0011216011cab5810880130004008801f000a001c00185b30042002c03b93bf063a0c9c265801d001e06dc2098009020e074c20593a71042051c25388148013001c00293bf003e000c0058077063a132c00e800f036e0b9c15b86b100ea04b4098800900f9004600f803d0005003e010800f1cae09841ce859710f5003e01086691281000e0078001000a001c88f91210006445c1598a49028a43e2007c001003e0ae4002800b000e01dc88f912100060acc0b490f92232204444040038002001488f801f000e000c00582b70d6240a403a90e7006a0062005c0070792002a006c00103920c8a005c00500160e540108137078e007c0ec83eb0fca21843f5884f013a0ad41d788af001e3ee41ac82d3001a024408b826b28d9003e0088130801b007c16992a7022e1122005c01f05620ad41e383af072a))) (q (ReplayFast.packedGroup 3 0x1b640118e61003a159c2f0850d0012135c0948018800b00141e483af078e0ad40018441072a00440ec813f0042069409c80290fd61c6c0f6878f031e035c0e283e8800b000c0a68021075e0f1c1ca80030022110421d800d028e0764063942f0fce1ea408f80b706c62214002809880230dbc0c18003046600841ad81d901c61f9c3d4800308760694012814d0882004401580b68023000c21d8025029a0d6c22085c9002e004403280b6800b172412a8011018d000e0138151004e001400183bb07fd001600183bb000a08e41fc8711012a00bc0138153029634dc1ac87c3009d009e0038003012a001411c93bf2c22) (q (ReplayFast.packedGroup 2 0x2f4004814b000a4e8cb0183bb0882023400080148013000c05e800507760044001823903ee0fe43868070800b001c00280110006053418f800d02a6052c0048441034a00a421d808d02fa05c4265802d00021fec106800b099d00360a683268013000c008844100ba007c524814d0036004c007831f064e) (ReplayFast.packedGroup 0 0xe000c0a680110006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35468 : (runProg 6 (evenMask 217) (s35468,get4 s35468 0) p35468).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3914 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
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
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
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
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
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
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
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
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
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
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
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
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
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
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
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
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h76 h82 h84 h86 h88 h90 h100 h104 h106 h108 h118
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35468 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3645,Z6855,(R u1 Z3 1)⟩,⟨(R u15 Z735 15),(R Z4636 u112 112),Z7640,(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5589 u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6168,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z153,Z3847,(R Z7049 u82 82),Z153⟩,⟨Z978,(R Z4783 u84 84),Z7841,Z978⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5728 u112 112),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u63 Z3024 63),Z6310,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z346 79),Z4144,(R Z7196 u82 82),(R u79 Z346 79)⟩,⟨Z1273,(R Z5070 u84 84),Z1273,Z1273⟩,⟨Z2318,(R Z5844 u106 106),Z2318,Z2318⟩,⟨(R u63 Z3237 63),Z6560,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4456 u112 112),(R Z7330 u118 118),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1471,(R Z5253 u84 84),Z1471,Z1471⟩,⟨(R u113 Z2535 113),(R Z6022 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,Z6732,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3697,Z6897,(R u65 Z25 65)⟩,⟨(R u79 Z755 79),(R Z4672 u106 106),Z7677,(R u79 Z755 79)⟩,⟨Z1783,(R Z5624 u38 38),Z1783,Z1783⟩,⟨(R u127 Z2841 127),(R Z6199 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z211 1),Z3879,Z7106,(R u1 Z211 1)⟩,⟨(R u86 Z1051 86),Z4848,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u40 Z2038 40),(R Z5750 u124 124),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z3094 u44 44),Z6412,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z414 1),Z4186,(R (R Z7236 u82 82) u118 118),(R u1 Z414 1)⟩,⟨(R u90 Z1337 90),(R Z5136 u124 124),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2352,(R Z5865 u112 112),Z2352,Z2352⟩,⟨(R u127 Z3258 127),Z6599,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4494,Z7354,(R u79 Z657 79)⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R (R Z5279 u38 38) u84 84) u107 107),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2569 113),Z6058,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3495,(R Z6754 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3741,Z6931,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4718 u112 112),Z7719,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5657 u107 107),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6228 u82 82) u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3939 u38 38),Z7134,(R Z269 u38 38)⟩,⟨(R Z1150 u24 24),(R Z4875 u38 38),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2108,(R (R Z5802 u38 38) u107 107),Z2108,Z2108⟩,⟨(R u127 Z3163 127),Z6484,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z4238 u84 84) u112 112),(R Z7256 u82 82),(R (R Z480 u12 12) u26 26)⟩,⟨Z1366,(R Z5165 u106 106),Z1366,Z1366⟩,⟨(R (R Z2397 u106 106) u112 112),Z5954,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3294 127),(R Z6667 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z692,(R Z4530 u107 107),Z7417,Z692⟩,⟨(R u86 Z1540 86),(R (R (R Z5299 u84 84) u107 107) u112 112),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2634 113),Z6098,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3557,Z6782,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3792,Z6995,(R u1 Z102 1)⟩,⟨Z935,(R Z4764 u112 112),Z7758,Z935⟩,⟨Z1901,(R Z5692 u106 106),Z1901,Z1901⟩,⟨(R u113 Z2956 113),Z6264,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z300,Z4018,(R Z7172 u118 118),Z300⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4894 u112 112),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2155,(R Z5822 u106 106),Z2155,Z2155⟩,⟨Z3201,(R Z6527 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R Z536 u12 12),Z4350,(R (R Z7290 u82 82) u118 118),(R Z536 u12 12)⟩,⟨Z1403,(R Z5189 u112 112),Z1403,Z1403⟩,⟨(R u49 Z2514 49),Z5988,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3351,(R Z6711 u118 118),Z3351,Z3351⟩⟩,⟨⟨Z715,(R (R Z4596 u38 38) u106 106),Z7483,Z715⟩,⟨Z1606,(R Z5473 u38 38),Z1606,Z1606⟩,⟨(R u49 Z2706 49),Z6132,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3613,Z6828,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3663,Z6873,(R u1 Z7 1)⟩,⟨(R u79 Z743 79),Z4646,Z7644,(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5596 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2806,(R Z6175 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),Z3858,Z7053,(R (R Z165 u12 12) u36 36)⟩,⟨Z985,Z4826,Z985,Z985⟩,⟨Z1977,(R (R Z5734 u106 106) u112 112),Z1977,Z1977⟩,⟨(R u63 Z3037 63),Z6326,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4156 u38 38),(R Z7201 u82 82),(R u40 Z360 40)⟩,⟨(R u90 Z1315 90),(R Z5098 u112 112),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2329,(R (R (R Z5848 u106 106) u112 112) u124 124),Z2329,Z2329⟩,⟨(R u63 Z3242 63),Z6566,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z4466,Z7335,(R u108 (R u76 Z610 76) 108)⟩,⟨Z1493,(R Z5257 u84 84),Z1493,Z1493⟩,⟨(R u113 Z2540 113),Z6027,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,Z6739,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,(R Z6905 u82 82),(R u65 Z29 65)⟩,⟨(R u15 Z762 15),(R Z4684 u107 107),(R Z7685 u118 118),(R u15 Z762 15)⟩,⟨(R Z1788 u36 36),(R Z5635 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2850 127),(R Z6204 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3884,Z7112,(R u65 Z225 65)⟩,⟨(R u86 Z1058 86),(R Z4853 u107 107),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),(R (R Z5790 u38 38) u107 107),(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z3124,(R Z6444 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z426 1),(R Z4206 u84 84),(R Z7240 u82 82),(R u1 Z426 1)⟩,⟨Z1341,(R Z5142 u107 107),Z1341,Z1341⟩,⟨Z2360,(R (R Z5871 u112 112) u124 124),Z2360,Z2360⟩,⟨Z3264,Z6619,Z3264,Z3264⟩⟩,⟨⟨Z669,Z4502,(R Z7360 u118 118),Z669⟩,⟨(R u86 Z1528 86),(R (R Z5284 u38 38) u84 84),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2594,Z6066,Z2594,Z2594⟩,⟨Z3510,(R Z6761 u82 82),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,Z6970,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4724 u124 124),(R Z7730 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5662,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u49 Z2926 49),Z6234,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u86 Z276 86),(R Z3959 u112 112),(R Z7143 u118 118),(R u86 Z276 86)⟩,⟨Z1155,(R Z4879 u112 112),Z1155,Z1155⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5808 u38 38),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3175,Z6492,Z3175,Z3175⟩⟩,⟨⟨(R u76 Z486 76),(R (R Z4246 u84 84) u124 124),(R Z7266 u82 82),(R u76 Z486 76)⟩,⟨Z1375,Z5169,Z1375,Z1375⟩,⟨Z2401,Z5959,Z2401,Z2401⟩,⟨Z3318,Z6691,Z3318,Z3318⟩⟩,⟨⟨Z696,Z4536,Z7426,Z696⟩,⟨(R u90 (R u86 Z1544 86) 90),(R (R Z5307 u84 84) u112 112),(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨Z2647,(R Z6103 u82 82),Z2647,Z2647⟩,⟨Z3572,Z6806,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3800,Z7023,(R u65 Z115 65)⟩,⟨Z941,(R Z4769 u84 84),Z7767,Z941⟩,⟨Z1911,(R Z5704 u112 112),Z1911,Z1911⟩,⟨Z2966,Z6280,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z314 15),(R Z4034 u112 112),(R Z7177 u82 82),(R u15 Z314 15)⟩,⟨Z1247,(R Z4900 u112 112),Z1247,Z1247⟩,⟨(R Z2162 u44 44),(R Z5827 u107 107),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3216,Z6536,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z550 79),Z4358,Z7295,(R u79 Z550 79)⟩,⟨(R u90 Z1421 90),(R (R Z5215 u84 84) u106 106),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2521 49),Z5992,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3359,Z6715,Z3359,Z3359⟩⟩,⟨⟨Z719,(R (R Z4606 u38 38) u112 112),Z7593,Z719⟩,⟨Z1629,(R Z5481 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2717 49),Z6140,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3617,Z6833,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R Z6881 u118 118),(R u1 Z16 1)⟩,⟨(R u79 Z747 79),(R Z4656 u106 106),(R Z7650 u118 118),(R u79 Z747 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5601 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u63 Z2820 63),(R Z6186 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z3864,Z7064,(R u100 (R u76 Z176 76) 100)⟩,⟨(R Z996 u24 24),(R Z4832 u107 107),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2015,(R (R Z5739 u107 107) u112 112),Z2015,Z2015⟩,⟨Z3073,Z6340,Z3073,Z3073⟩⟩,⟨⟨(R u40 Z371 40),(R Z4168 u107 107),(R (R Z7225 u82 82) u118 118),(R u40 Z371 40)⟩,⟨(R u90 Z1321 90),(R Z5120 u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2342,(R (R Z5852 u106 106) u124 124),Z2342,Z2342⟩,⟨(R u127 Z3250 127),Z6572,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4478 u38 38),Z7342,(R u15 Z621 15)⟩,⟨Z1497,(R (R Z5262 u84 84) u107 107),Z1497,Z1497⟩,⟨(R u49 Z2544 49),(R Z6034 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,Z6745,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R Z6911 u82 82),(R u65 Z34 65)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4696 u112 112),Z7693,(R u79 (R u76 Z785 76) 79)⟩,⟨(R u100 Z1801 100),(R Z5647 u112 112),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨Z2860,(R Z6218 u82 82),Z2860,Z2860⟩⟩,⟨⟨(R u65 Z233 65),Z3903,Z7117,(R u65 Z233 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4857 u124 124),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2083,(R (R Z5794 u38 38) u124 124),Z2083,Z2083⟩,⟨(R u63 Z3137 63),Z6454,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4218 u38 38) u84 84),(R (R Z7246 u82 82) u118 118),(R u65 Z441 65)⟩,⟨Z1349,(R Z5157 u38 38),Z1349,Z1349⟩,⟨(R Z2369 u38 38),Z5891,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3268 63),Z6627,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z682,Z4512,Z7387,Z682⟩,⟨(R u90 Z1532 90),(R Z5289 u84 84),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2610 49),Z6078,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3524,Z6767,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,Z6978,(R u65 Z68 65)⟩,⟨(R Z888 u26 26),(R Z4751 u84 84),Z7740,(R Z888 u26 26)⟩,⟨Z1887,(R Z5677 u38 38),Z1887,Z1887⟩,⟨(R u49 Z2932 49),Z6248,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z285 86),(R Z3984 u84 84),Z7159,(R u86 Z285 86)⟩,⟨(R u88 Z1161 88),(R Z4884 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2141,(R (R Z5813 u38 38) u112 112),Z2141,Z2141⟩,⟨Z3188,Z6500,Z3188,Z3188⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4318,(R Z7271 u82 82),(R u90 (R u76 Z497 76) 90)⟩,⟨Z1388,(R Z5175 u106 106),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5964 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3322,Z6699,Z3322,Z3322⟩⟩,⟨⟨Z705,(R Z4546 u124 124),Z7434,Z705⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5311 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2669,Z6110,Z2669,Z2669⟩,⟨Z3585,Z6817,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3814,(R Z7034 u118 118),(R u65 Z126 65)⟩,⟨(R Z964 u84 84),(R (R Z4775 u38 38) u84 84),Z7786,(R Z964 u84 84)⟩,⟨Z1922,(R (R Z5718 u38 38) u106 106),Z1922,Z1922⟩,⟨Z2986,(R Z6286 u118 118),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z328 79),(R Z4044 u124 124),(R Z7184 u82 82),(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),(R Z5060 u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2211 u44 44),(R (R Z5833 u112 112) u124 124),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3225 u118 118),Z6546,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4422,Z7303,(R u108 (R u76 Z595 76) 108)⟩,⟨Z1447,(R (R Z5238 u38 38) u84 84),Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z6000,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3376,Z6721,Z3376,Z3376⟩⟩,⟨⟨Z723,(R Z4612 u38 38),Z7611,Z723⟩,⟨Z1645,(R Z5491 u106 106),Z1645,Z1645⟩,⟨(R u113 Z2739 113),Z6156,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3632,Z6838,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,Z6889,(R u65 Z21 65)⟩,⟨(R u79 Z751 79),(R Z4663 u106 106),Z7657,(R u79 Z751 79)⟩,⟨(R u100 Z1750 100),(R Z5617 u38 38),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u63 Z2826 63),(R Z6192 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z194,Z3874,Z7070,Z194⟩,⟨(R Z1044 u22 22),Z4838,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z2025 u104 104),Z5744,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3086,Z6348,Z3086,Z3086⟩⟩,⟨⟨(R u88 Z393 88),(R Z4176 u112 112),(R Z7230 u82 82),(R u88 Z393 88)⟩,⟨(R u90 Z1330 90),Z5130,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2347,(R (R (R Z5858 u107 107) u112 112) u124 124),Z2347,Z2347⟩,⟨(R u127 Z3254 127),Z6591,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4486 u106 106),Z7349,(R u79 Z646 79)⟩,⟨Z1504,(R (R Z5266 u84 84) u124 124),Z1504,Z1504⟩,⟨(R u49 Z2548 49),Z6040,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3488,(R Z6749 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,Z6919,(R u1 Z38 1)⟩,⟨(R u79 (R u76 Z790 76) 79),(R Z4710 u112 112),Z7702,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u100 Z1848 100),(R Z5652 u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u40 Z2873 40),(R Z6223 u82 82),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z244,Z3915,Z7125,Z244⟩,⟨Z1129,(R Z4871 u38 38),Z1129,Z1129⟩,⟨Z2095,(R (R (R Z5798 u38 38) u106 106) u112 112),Z2095,Z2095⟩,⟨(R u127 Z3152 127),Z6470,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4230 u84 84) u107 107),(R Z7251 u82 82),(R u65 Z450 65)⟩,⟨Z1356,(R (R Z5161 u38 38) u112 112),Z1356,Z1356⟩,⟨Z2384,Z5930,Z2384,Z2384⟩,⟨(R u63 Z3272 63),Z6662,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z688,Z4524,(R Z7395 u118 118),Z688⟩,⟨Z1536,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1536,Z1536⟩,⟨(R u113 Z2623 113),Z6092,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3540,Z6776,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,Z6988,(R u1 Z89 1)⟩,⟨Z923,Z4760,Z7747,Z923⟩,⟨(R Z1896 u38 38),Z5684,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2947 113),Z6256,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z290 86),Z4006,(R Z7168 u118 118),(R u86 Z290 86)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z4888 u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2145,(R Z5818 u106 106),Z2145,Z2145⟩,⟨Z3195,Z6522,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z525 15),(R Z4334 u38 38),(R Z7282 u82 82),(R u15 Z525 15)⟩,⟨Z1393,(R Z5183 u112 112),Z1393,Z1393⟩,⟨(R Z2477 u44 44),Z5980,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3326,Z6706,Z3326,Z3326⟩⟩,⟨⟨Z710,(R Z4591 u38 38),(R Z7442 u118 118),Z710⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5452 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u100 Z2679 100),Z6124,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3596,Z6823,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R Z7043 u82 82),(R u65 Z130 65)⟩,⟨Z969,(R Z4779 u84 84),Z7807,Z969⟩,⟨Z1959,(R (R Z5723 u38 38) u124 124),Z1959,Z1959⟩,⟨(R u90 Z2998 90),Z6292,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4123 u84 84),(R Z7190 u82 82),(R u79 Z340 79)⟩,⟨(R u90 Z1265 90),(R Z5065 u84 84),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2300,(R (R (R Z5839 u106 106) u107 107) u112 112),Z2300,Z2300⟩,⟨(R Z3229 u118 118),Z6555,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4442 u106 106),Z7321,(R u76 Z602 76)⟩,⟨Z1464,(R Z5244 u84 84),Z1464,Z1464⟩,⟨(R u113 Z2531 113),Z6015,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3395,Z6727,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z730 15),(R Z4624 u106 106),Z7634,(R u15 Z730 15)⟩,⟨Z1655,(R Z5503 u112 112),Z1655,Z1655⟩,⟨(R Z2750 u118 118),(R Z6163 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3639,Z6844,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3649,Z6862,(R u1 Z4 1)⟩,⟨(R u15 Z737 15),Z4637,(R Z7641 u118 118),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5591 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6170 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R Z162 u12 12),Z3848,(R Z7050 u82 82),(R Z162 u12 12)⟩,⟨Z979,(R Z4804 u38 38),(R Z7849 u118 118),Z979⟩,⟨(R (R Z1974 u104 104) u118 118),Z5729,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u63 Z3025 63),Z6311,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z349,Z4146,(R Z7198 u82 82),Z349⟩,⟨Z1277,(R (R Z5071 u84 84) u124 124),Z1277,Z1277⟩,⟨Z2319,(R (R Z5845 u106 106) u124 124),Z2319,Z2319⟩,⟨(R u63 Z3238 63),(R Z6562 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4458,Z7331,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1479,(R (R Z5254 u84 84) u112 112),Z1479,Z1479⟩,⟨(R u113 Z2536 113),(R Z6023 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,Z6736,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3701,Z6898,(R u65 Z26 65)⟩,⟨(R u79 Z757 79),(R Z4676 u107 107),Z7682,(R u79 Z757 79)⟩,⟨Z1785,(R Z5626 u107 107),Z1785,Z1785⟩,⟨(R u127 Z2846 127),(R Z6200 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3880,Z7107,(R u1 Z212 1)⟩,⟨(R u86 Z1052 86),(R Z4850 u38 38),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u40 Z2039 40),Z5751,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R Z3095 u44 44),Z6416,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u1 Z415 1),Z4188,(R Z7237 u82 82),(R u1 Z415 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5139 u38 38),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2354,Z5867,Z2354,Z2354⟩,⟨(R u127 Z3260 127),Z6600,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4496,Z7356,(R u79 Z658 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z5281 u38 38) u84 84) u112 112),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2570 113),Z6062,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3496,(R Z6756 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3745,Z6934,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4719 u112 112),Z7727,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5659 u112 112),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2912,(R Z6230 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z3946 u106 106),(R Z7135 u118 118),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1151 u24 24),(R Z4876 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2109,(R (R (R Z5803 u38 38) u107 107) u112 112),Z2109,Z2109⟩,⟨(R u127 Z3164 127),(R Z6486 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4241 u84 84),(R Z7261 u82 82),(R Z481 u12 12)⟩,⟨Z1369,(R Z5166 u107 107),Z1369,Z1369⟩,⟨(R Z2398 u112 112),Z5955,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u127 Z3299 127),(R Z6668 u118 118),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z693,(R Z4531 u107 107),Z7422,Z693⟩,⟨(R u86 Z1541 86),(R (R Z5300 u84 84) u107 107),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2635 113),Z6099,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3559,Z6783,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3793,Z7000,(R u1 Z103 1)⟩,⟨Z936,Z4765,Z7763,Z936⟩,⟨Z1905,(R (R Z5694 u107 107) u112 112),Z1905,Z1905⟩,⟨(R u113 Z2958 113),Z6270,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4024 u106 106),(R Z7173 u82 82),(R u15 Z302 15)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4895,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2156,(R Z5823 u107 107),Z2156,Z2156⟩,⟨Z3209,Z6530,Z3209,Z3209⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4352,(R Z7291 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1412,Z5191,Z1412,Z1412⟩,⟨(R u49 Z2515 49),Z5989,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3352,(R Z6712 u118 118),Z3352,Z3352⟩⟩,⟨⟨Z716,(R (R Z4600 u38 38) u107 107),Z7487,Z716⟩,⟨Z1619,(R (R Z5474 u38 38) u106 106),Z1619,Z1619⟩,⟨(R u49 Z2707 49),Z6135,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3614,Z6829,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3665,Z6878,(R u1 Z8 1)⟩,⟨(R u79 Z744 79),Z4648,Z7646,(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5597,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2811 63),(R Z6176 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),Z3860,Z7057,(R (R Z166 u12 12) u36 36)⟩,⟨Z986,Z4827,Z986,Z986⟩,⟨(R u40 Z1978 40),(R Z5735 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3057 127),Z6328,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z364,Z4158,(R Z7216 u82 82),Z364⟩,⟨(R u90 Z1317 90),Z5115,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2330,(R (R Z5849 u106 106) u112 112),Z2330,Z2330⟩,⟨(R u63 Z3247 63),Z6567,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4468,Z7339,(R u108 (R u76 Z611 76) 108)⟩,⟨Z1494,(R (R Z5259 u38 38) u84 84),Z1494,Z1494⟩,⟨Z2541,Z6028,Z2541,Z2541⟩,⟨Z3452,Z6740,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R Z6906 u82 82),(R u65 Z30 65)⟩,⟨(R u15 Z766 15),(R Z4690 u107 107),Z7686,(R u15 Z766 15)⟩,⟨(R Z1789 u36 36),(R (R Z5636 u106 106) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2852 127),(R Z6210 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3885,Z7114,(R u65 Z226 65)⟩,⟨(R u86 Z1059 86),Z4854,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),(R Z5791 u38 38),(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u63 Z3127 63),Z6446,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4208 u84 84),(R Z7242 u82 82),(R u65 Z434 65)⟩,⟨Z1343,(R Z5144 u112 112),Z1343,Z1343⟩,⟨Z2361,(R Z5872 u124 124),Z2361,Z2361⟩,⟨(R u63 Z3265 63),Z6620,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,Z4504,Z7361,Z671⟩,⟨Z1529,(R (R Z5285 u84 84) u106 106),Z1529,Z1529⟩,⟨(R u49 Z2597 49),Z6067,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3517,(R (R Z6762 u82 82) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3759,Z6971,(R u65 Z63 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4726,Z7731,(R (R Z885 u22 22) u26 26)⟩,⟨Z1871,(R Z5672 u38 38),Z1871,Z1871⟩,⟨(R u49 Z2927 49),Z6242,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z277,Z3978,Z7144,Z277⟩,⟨(R u88 Z1156 88),Z4880,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2133 u106 106) u107 107),(R Z5810 u38 38),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨Z3177,Z6494,Z3177,Z3177⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4250 u84 84),(R Z7268 u82 82),(R u90 (R u76 Z488 76) 90)⟩,⟨Z1376,Z5171,Z1376,Z1376⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5960,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3319,Z6692,Z3319,Z3319⟩⟩,⟨⟨Z697,(R Z4538 u112 112),Z7430,Z697⟩,⟨(R u90 Z1545 90),(R (R (R Z5308 u84 84) u112 112) u124 124),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2656,(R Z6104 u82 82),Z2656,Z2656⟩,⟨Z3575,Z6807,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3810,Z7024,(R u65 Z116 65)⟩,⟨Z960,(R Z4771 u84 84),(R Z7768 u118 118),Z960⟩,⟨Z1918,Z5706,Z1918,Z1918⟩,⟨Z2968,Z6282,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z315 15),(R Z4036 u112 112),(R Z7178 u82 82),(R u15 Z315 15)⟩,⟨Z1248,(R Z4901 u124 124),Z1248,Z1248⟩,⟨Z2203,(R Z5828 u112 112),Z2203,Z2203⟩,⟨Z3219,Z6538,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z555 79),(R Z4362 u124 124),Z7296,(R u79 Z555 79)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5218 u84 84) u112 112),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u49 Z2524 49),Z5995,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,Z6716,Z3372,Z3372⟩⟩,⟨⟨Z720,(R (R Z4608 u38 38) u112 112),Z7594,Z720⟩,⟨(R Z1630 u24 24),(R (R Z5488 u106 106) u107 107),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2718 49),Z6146,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3618,Z6835,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3686,Z6882,(R u1 Z18 1)⟩,⟨(R u79 Z748 79),(R (R Z4658 u106 106) u112 112),Z7651,(R u79 Z748 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5604 u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u63 Z2821 63),(R Z6188 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u76 Z178 76),Z3866,Z7065,(R u76 Z178 76)⟩,⟨Z1023,(R Z4834 u112 112),Z1023,Z1023⟩,⟨Z2016,(R Z5740 u107 107),Z2016,Z2016⟩,⟨Z3075,(R Z6343 u118 118),Z3075,Z3075⟩⟩,⟨⟨(R Z374 u24 24),Z4170,(R Z7226 u82 82),(R Z374 u24 24)⟩,⟨(R u90 Z1324 90),(R Z5123 u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2343,(R (R Z5853 u107 107) u112 112),Z2343,Z2343⟩,⟨(R u127 Z3251 127),Z6580,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4480 u38 38),Z7343,(R u15 Z622 15)⟩,⟨Z1499,(R Z5263 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2545 49),(R Z6035 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,(R Z6746 u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R Z6913 u82 82),Z35⟩,⟨(R u79 Z786 79),Z4700,Z7694,(R u79 Z786 79)⟩,⟨(R Z1817 u107 107),(R (R Z5648 u112 112) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u40 Z2862 40),(R Z6219 u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3906 u84 84),Z7118,(R u65 Z237 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4858,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2084,(R Z5795 u38 38),Z2084,Z2084⟩,⟨(R u63 Z3138 63),Z6456,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4224 u84 84),(R Z7247 u82 82),(R u65 Z446 65)⟩,⟨Z1350,(R (R Z5158 u38 38) u106 106),Z1350,Z1350⟩,⟨(R Z2372 u38 38),Z5906,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3269 63),Z6628,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z683,(R Z4518 u38 38),Z7392,Z683⟩,⟨(R u90 Z1533 90),(R (R Z5290 u84 84) u124 124),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2619,Z6080,Z2619,Z2619⟩,⟨Z3525,Z6768,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,Z6979,(R u65 Z70 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4756,Z7742,(R (R Z889 u22 22) u26 26)⟩,⟨(R Z1892 u38 38),(R (R Z5678 u38 38) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2940 113),Z6250,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3998,Z7160,(R u86 Z287 86)⟩,⟨(R u88 Z1162 88),(R (R Z4885 u106 106) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2142,(R (R Z5814 u38 38) u124 124),Z2142,Z2142⟩,⟨Z3190,Z6510,Z3190,Z3190⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),Z4322,(R Z7279 u82 82),(R u90 (R u76 Z499 76) 90)⟩,⟨Z1389,(R (R Z5176 u106 106) u124 124),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5966,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3323,Z6700,Z3323,Z3323⟩⟩,⟨⟨Z706,(R Z4548 u124 124),Z7436,Z706⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5312 u84 84) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2670 u36 36),Z6112,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3589,Z6818,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3816,(R Z7037 u82 82),(R u65 Z127 65)⟩,⟨(R Z965 u84 84),(R Z4776 u84 84),(R Z7792 u118 118),(R Z965 u84 84)⟩,⟨Z1923,(R (R Z5719 u38 38) u107 107),Z1923,Z1923⟩,⟨(R Z2987 u26 26),(R Z6288 u118 118),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z331 79),Z4046,(R Z7185 u82 82),(R u79 Z331 79)⟩,⟨(R Z1260 u26 26),(R Z5061 u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2212 u44 44),(R Z5834 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3226,Z6547,Z3226,Z3226⟩⟩,⟨⟨(R u76 Z599 76),Z4426,Z7304,(R u76 Z599 76)⟩,⟨Z1452,(R Z5239 u84 84),Z1452,Z1452⟩,⟨(R u113 Z2528 113),Z6006,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3378,Z6722,Z3378,Z3378⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4616 u38 38) u124 124),Z7631,(R u15 Z726 15)⟩,⟨(R u88 Z1649 88),(R (R Z5492 u106 106) u124 124),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2743 113),Z6158,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3633,Z6839,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,Z6891,(R u65 Z22 65)⟩,⟨(R u79 Z752 79),(R Z4664 u106 106),Z7659,(R u79 Z752 79)⟩,⟨(R u100 Z1751 100),(R (R Z5621 u38 38) u112 112),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u127 Z2834 127),(R Z6194 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z199 1),Z3875,Z7071,(R u1 Z199 1)⟩,⟨(R Z1045 u22 22),(R Z4840 u38 38),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2027 u104 104),(R Z5747 u112 112),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3089,Z6404,Z3089,Z3089⟩⟩,⟨⟨(R Z401 u104 104),Z4178,(R Z7232 u82 82),(R Z401 u104 104)⟩,⟨(R u90 Z1333 90),(R Z5131 u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2348,(R (R Z5859 u107 107) u112 112),Z2348,Z2348⟩,⟨(R u127 Z3255 127),Z6592,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4488 u106 106),Z7350,(R u79 Z647 79)⟩,⟨Z1510,(R Z5267 u84 84),Z1510,Z1510⟩,⟨(R u49 Z2549 49),Z6050,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3489,(R Z6751 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,Z6920,(R u1 Z39 1)⟩,⟨Z811,(R Z4712 u112 112),(R Z7703 u118 118),Z811⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5654 u38 38),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R Z2881 u24 24),(R Z6224 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z247,Z3923,(R Z7126 u118 118),Z247⟩,⟨Z1141,(R (R Z4872 u38 38) u112 112),Z1141,Z1141⟩,⟨Z2096,(R (R Z5799 u38 38) u106 106),Z2096,Z2096⟩,⟨(R u127 Z3153 127),Z6472,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4232 u84 84) u107 107),(R Z7253 u82 82),(R u65 Z452 65)⟩,⟨Z1357,(R Z5162 u38 38),Z1357,Z1357⟩,⟨Z2394,Z5939,Z2394,Z2394⟩,⟨(R u63 Z3273 63),Z6663,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z689,(R Z4526 u106 106),Z7396,Z689⟩,⟨(R u90 (R u86 Z1537 86) 90),(R (R Z5295 u84 84) u106 106),(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u113 Z2624 113),(R Z6094 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3542,(R Z6777 u118 118),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3771,Z6989,(R u1 Z90 1)⟩,⟨Z924,(R Z4761 u106 106),Z7755,Z924⟩,⟨Z1897,Z5686,Z1897,Z1897⟩,⟨(R u113 Z2952 113),Z6258,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z292 86),Z4008,Z7169,(R u86 Z292 86)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z4890 u107 107) u112 112),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2146,(R (R Z5819 u106 106) u112 112),Z2146,Z2146⟩,⟨Z3196,Z6523,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z529 15),(R Z4336 u38 38),(R Z7287 u82 82),(R u15 Z529 15)⟩,⟨Z1394,Z5186,Z1394,Z1394⟩,⟨(R u49 Z2509 49),Z5982,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,Z6707,Z3327,Z3327⟩⟩,⟨⟨Z711,(R Z4592 u38 38),Z7445,Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5455 u38 38),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2685 100),Z6126,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3601,Z6825,Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z139,Z3830,(R Z7044 u82 82),Z139⟩,⟨Z972,(R (R Z4780 u84 84) u112 112),Z7814,Z972⟩,⟨Z1968,(R Z5724 u38 38),Z1968,Z1968⟩,⟨(R u90 Z3009 90),Z6302,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z341 79),Z4130,(R Z7191 u82 82),(R u79 Z341 79)⟩,⟨(R u90 Z1267 90),(R (R Z5066 u84 84) u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2302,(R (R Z5840 u106 106) u107 107),Z2302,Z2302⟩,⟨(R u63 Z3232 63),Z6556,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z603 76),(R Z4444 u106 106),Z7322,(R u76 Z603 76)⟩,⟨Z1465,(R Z5246 u84 84),Z1465,Z1465⟩,⟨(R u113 Z2532 113),Z6016,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3397,Z6728,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z731 15),(R Z4628 u107 107),Z7635,(R u15 Z731 15)⟩,⟨Z1659,(R (R Z5504 u112 112) u124 124),Z1659,Z1659⟩,⟨Z2755,(R Z6164 u118 118),Z2755,Z2755⟩,⟨Z3641,Z6845,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3651,Z6870,(R u1 Z5 1)⟩,⟨(R u15 Z741 15),Z4638,Z7642,(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5594 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6172 u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z3849,(R (R Z7051 u82 82) u118 118),(R (R Z163 u12 12) u36 36)⟩,⟨Z980,(R Z4806 u106 106),Z7850,Z980⟩,⟨(R Z1975 u118 118),(R Z5730 u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u63 Z3031 63),Z6312,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z353,Z4148,(R Z7199 u82 82),Z353⟩,⟨Z1280,(R Z5072 u84 84),Z1280,Z1280⟩,⟨Z2326,(R Z5846 u106 106),Z2326,Z2326⟩,⟨(R u63 Z3239 63),(R Z6563 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u76 Z608 76),Z4460,Z7332,(R u76 Z608 76)⟩,⟨Z1490,(R Z5255 u84 84),Z1490,Z1490⟩,⟨(R u113 Z2537 113),(R Z6024 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,Z6737,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3703,Z6900,(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R (R Z4678 u107 107) u112 112),(R Z7683 u118 118),(R u15 Z760 15)⟩,⟨(R Z1786 u36 36),(R Z5630 u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2847 127),(R Z6202 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3881,Z7108,(R u1 Z213 1)⟩,⟨(R u86 Z1053 86),Z4851,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u40 Z2040 40),(R Z5752 u124 124),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3096 u44 44),Z6436,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4194 u84 84),(R Z7238 u82 82),(R u1 Z420 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z5140,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2355,(R (R Z5869 u112 112) u124 124),Z2355,Z2355⟩,⟨(R u127 Z3261 127),Z6608,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4498 u112 112),Z7358,(R u79 Z659 79)⟩,⟨(R (R Z1526 u22 22) u26 26),(R (R Z5282 u38 38) u84 84),(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2575 113),Z6063,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3498,(R Z6758 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3746,Z6943,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4720 u112 112),(R Z7728 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u100 Z1860 100),Z5660,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u49 Z2920 49),(R Z6231 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z3947 u106 106),Z7136,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1153 u24 24),(R Z4877 u107 107),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2128,(R (R Z5804 u38 38) u107 107),Z2128,Z2128⟩,⟨(R u127 Z3165 127),(R Z6487 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4242 u84 84),(R Z7262 u82 82),(R (R Z483 u12 12) u26 26)⟩,⟨Z1370,Z5167,Z1370,Z1370⟩,⟨(R Z2399 u106 106),Z5956,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R (R Z3316 u112 112) u124 124),Z6670,(R (R Z3316 u112 112) u124 124),(R (R Z3316 u112 112) u124 124)⟩⟩,⟨⟨Z694,(R Z4532 u107 107),Z7423,Z694⟩,⟨Z1542,(R (R Z5303 u84 84) u112 112),Z1542,Z1542⟩,⟨(R u113 Z2636 113),Z6100,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3560,Z6789,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3794,(R Z7007 u118 118),(R u1 Z104 1)⟩,⟨Z937,(R Z4766 u124 124),Z7765,Z937⟩,⟨Z1906,(R Z5702 u112 112),Z1906,Z1906⟩,⟨Z2961,Z6272,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z308 15),(R Z4028 u107 107),(R Z7175 u82 82),(R u15 Z308 15)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4897,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2157 u44 44),(R (R Z5824 u107 107) u112 112),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3210,Z6534,Z3210,Z3210⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4354 u112 112),(R (R Z7292 u82 82) u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z5192 u124 124),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u49 Z2517 49),Z5990,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3353,Z6713,Z3353,Z3353⟩⟩,⟨⟨Z717,(R Z4602 u38 38),Z7577,Z717⟩,⟨(R Z1627 u24 24),(R (R Z5477 u38 38) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2712 49),Z6136,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3615,Z6830,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3666,(R Z6879 u118 118),(R u1 Z9 1)⟩,⟨(R u79 Z745 79),(R (R Z4652 u106 106) u107 107),Z7648,(R u79 Z745 79)⟩,⟨Z1712,(R Z5599 u38 38),Z1712,Z1712⟩,⟨(R u63 Z2814 63),(R Z6182 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),Z3861,Z7058,(R (R Z167 u12 12) u36 36)⟩,⟨Z990,(R Z4829 u38 38),Z990,Z990⟩,⟨Z1989,(R (R Z5736 u106 106) u124 124),Z1989,Z1989⟩,⟨(R u127 Z3062 127),Z6336,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4162 u106 106),(R Z7217 u82 82),(R u40 Z366 40)⟩,⟨(R u90 Z1318 90),Z5116,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2339,(R (R Z5850 u106 106) u124 124),Z2339,Z2339⟩,⟨(R u127 Z3248 127),Z6568,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z612 76),Z4470,Z7340,(R u76 Z612 76)⟩,⟨Z1495,(R Z5260 u84 84),Z1495,Z1495⟩,⟨(R u49 Z2542 49),Z6030,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3454,Z6742,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3713,(R Z6907 u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z767 15),(R Z4692 u107 107),(R Z7687 u118 118),(R u15 Z767 15)⟩,⟨(R u100 Z1797 100),(R (R Z5639 u107 107) u112 112),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2855,(R Z6211 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z227 65),Z3886,Z7115,(R u65 Z227 65)⟩,⟨Z1063,(R Z4855 u112 112),Z1063,Z1063⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R (R Z5792 u38 38) u112 112),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u63 Z3128 63),Z6448,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4210 u84 84),(R Z7244 u82 82),(R u65 Z437 65)⟩,⟨Z1344,Z5145,Z1344,Z1344⟩,⟨Z2364,Z5882,Z2364,Z2364⟩,⟨(R u63 Z3266 63),(R Z6623 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z677,(R Z4506 u124 124),(R Z7375 u118 118),Z677⟩,⟨Z1530,(R Z5287 u84 84),Z1530,Z1530⟩,⟨(R u49 Z2598 49),Z6068,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3521,(R Z6763 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,Z6972,(R u65 Z65 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4728,Z7735,(R (R Z886 u22 22) u26 26)⟩,⟨Z1885,(R (R Z5673 u38 38) u106 106),Z1885,Z1885⟩,⟨(R u49 Z2929 49),Z6244,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u86 Z281 86),Z3980,Z7146,(R u86 Z281 86)⟩,⟨(R u88 Z1158 88),(R Z4881 u124 124),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2134 u106 106),(R (R Z5811 u38 38) u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3182,Z6495,Z3182,Z3182⟩⟩,⟨⟨(R u90 Z491 90),(R Z4251 u84 84),(R Z7269 u82 82),(R u90 Z491 90)⟩,⟨Z1381,(R Z5173 u106 106),Z1381,Z1381⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5962 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z6695 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z702,(R Z4540 u112 112),Z7431,Z702⟩,⟨(R u86 Z1546 86),(R (R Z5309 u84 84) u112 112),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2665,Z6106,Z2665,Z2665⟩,⟨Z3578,Z6808,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3811,Z7026,(R u65 Z117 65)⟩,⟨Z961,(R Z4772 u84 84),Z7775,Z961⟩,⟨Z1919,(R Z5707 u124 124),Z1919,Z1919⟩,⟨Z2976,Z6283,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z317 15),Z4038,(R Z7180 u82 82),(R u15 Z317 15)⟩,⟨(R Z1256 u26 26),Z4902,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2204,Z5829,Z2204,Z2204⟩,⟨Z3222,Z6539,Z3222,Z3222⟩⟩,⟨⟨(R u76 Z593 76),Z4366,Z7297,(R u76 Z593 76)⟩,⟨(R u76 Z1426 76),(R Z5235 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u113 Z2525 113),Z5996,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3373,Z6719,Z3373,Z3373⟩⟩,⟨⟨Z721,(R Z4610 u38 38),Z7596,Z721⟩,⟨(R Z1631 u24 24),(R Z5489 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2719 49),Z6148,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3619,Z6836,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R Z6884 u82 82),(R u65 Z19 65)⟩,⟨(R u79 Z749 79),(R (R Z4660 u106 106) u112 112),Z7654,(R u79 Z749 79)⟩,⟨(R Z1736 u36 36),Z5605,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u63 Z2823 63),(R Z6190 u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3868,(R Z7066 u118 118),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1037,(R Z4836 u124 124),Z1037,Z1037⟩,⟨Z2019,(R Z5742 u107 107),Z2019,Z2019⟩,⟨Z3080,(R Z6344 u118 118),Z3080,Z3080⟩⟩,⟨⟨(R u88 Z382 88),Z4172,(R Z7227 u82 82),(R u88 Z382 88)⟩,⟨(R u90 Z1326 90),(R Z5125 u124 124),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2344,(R Z5854 u107 107),Z2344,Z2344⟩,⟨(R u127 Z3252 127),Z6587,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4482,Z7344,(R u15 Z634 15)⟩,⟨Z1500,(R (R Z5264 u84 84) u112 112),Z1500,Z1500⟩,⟨(R u49 Z2546 49),(R Z6036 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3463,Z6747,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R Z6914 u82 82),(R u1 Z36 1)⟩,⟨(R u79 Z787 79),Z4706,(R Z7695 u118 118),(R u79 Z787 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5649 u112 112),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2870,(R Z6220 u82 82),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z238 65),(R Z3907 u84 84),Z7119,(R u65 Z238 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4868 u38 38),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2086,(R (R (R Z5796 u38 38) u106 106) u107 107),Z2086,Z2086⟩,⟨(R u63 Z3140 63),Z6460,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4226 u84 84) u106 106),(R Z7248 u82 82),(R u65 Z447 65)⟩,⟨Z1351,(R (R Z5159 u38 38) u107 107),Z1351,Z1351⟩,⟨Z2382,Z5915,Z2382,Z2382⟩,⟨(R u63 Z3270 63),Z6659,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z685,(R Z4520 u38 38),(R Z7393 u118 118),Z685⟩,⟨(R u86 Z1534 86),(R Z5291 u84 84),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2621 113),Z6088,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3536,Z6769,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3765,(R Z6980 u118 118),(R Z87 u82 82)⟩,⟨Z917,Z4757,Z7744,Z917⟩,⟨(R Z1893 u38 38),(R Z5679 u38 38),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2943 113),Z6254,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z288,Z4002,Z7162,Z288⟩,⟨Z1167,(R Z4886 u106 106),Z1167,Z1167⟩,⟨Z2143,(R Z5815 u38 38),Z2143,Z2143⟩,⟨Z3192,Z6511,Z3192,Z3192⟩⟩,⟨⟨(R u90 Z502 90),Z4326,(R Z7280 u82 82),(R u90 Z502 90)⟩,⟨Z1390,(R Z5177 u106 106),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5968,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,(R Z6703 u118 118),Z3324,Z3324⟩⟩,⟨⟨Z707,Z4550,Z7440,Z707⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5431,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2671 u36 36),Z6120,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3591,Z6819,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3817,(R Z7041 u82 82),(R u65 Z128 65)⟩,⟨(R Z966 u84 84),(R (R Z4777 u84 84) u106 106),Z7793,(R Z966 u84 84)⟩,⟨Z1955,(R (R Z5721 u38 38) u112 112),Z1955,Z1955⟩,⟨(R Z2989 u26 26),Z6290,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z334 79),Z4048,(R (R Z7186 u82 82) u118 118),(R u79 Z334 79)⟩,⟨(R u90 Z1262 90),(R Z5062 u84 84),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2214 u44 44),(R Z5835 u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3227 u118 118),Z6548,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4434 u38 38),(R Z7305 u118 118),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1454,(R (R Z5240 u84 84) u106 106),Z1454,Z1454⟩,⟨(R u113 Z2529 113),Z6007,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3380,Z6723,Z3380,Z3380⟩⟩,⟨⟨(R u15 Z727 15),(R Z4618 u38 38),(R Z7632 u118 118),(R u15 Z727 15)⟩,⟨(R u88 Z1650 88),(R Z5493 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2744 113),Z6160,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3635,Z6840,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,Z6892,(R u65 Z23 65)⟩,⟨(R u79 Z753 79),(R (R Z4666 u106 106) u124 124),Z7663,(R u79 Z753 79)⟩,⟨(R Z1763 u106 106),(R Z5622 u38 38),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 Z2837 127),(R Z6195 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z200 1),Z3876,Z7079,(R u1 Z200 1)⟩,⟨(R Z1046 u22 22),(R Z4845 u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2028 u104 104),(R (R Z5748 u112 112) u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3092 u44 44),Z6410,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z406,Z4180,(R Z7234 u82 82),Z406⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5134 u112 112),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2349,(R (R Z5860 u107 107) u124 124),Z2349,Z2349⟩,⟨(R u127 Z3256 127),(R Z6595 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4490 u107 107),(R Z7351 u118 118),(R u79 Z648 79)⟩,⟨Z1516,(R (R Z5277 u38 38) u84 84),Z1516,Z1516⟩,⟨(R u49 Z2550 49),Z6054,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3491,(R Z6752 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,Z6921,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4714 u112 112) u124 124),Z7708,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5655,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u88 Z2892 88),(R (R Z6226 u82 82) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z249,Z3931,Z7131,Z249⟩,⟨Z1142,(R Z4873 u38 38),Z1142,Z1142⟩,⟨Z2104,(R (R (R Z5800 u38 38) u106 106) u124 124),Z2104,Z2104⟩,⟨(R u127 Z3154 127),Z6480,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,(R Z4234 u84 84),(R Z7254 u82 82),Z455⟩,⟨Z1363,(R (R Z5163 u38 38) u124 124),Z1363,Z1363⟩,⟨(R (R Z2395 u106 106) u112 112),Z5942,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 Z3274 63),Z6664,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z690,(R Z4528 u106 106),(R Z7397 u118 118),Z690⟩,⟨(R u90 Z1538 90),(R (R (R Z5296 u84 84) u106 106) u124 124),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2632 113),(R Z6095 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3543,Z6778,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,Z6991,(R u1 Z91 1)⟩,⟨Z926,(R Z4762 u107 107),Z7756,Z926⟩,⟨Z1899,(R (R Z5689 u106 106) u112 112),Z1899,Z1899⟩,⟨(R u113 Z2953 113),Z6260,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4014 u38 38),(R Z7170 u118 118),(R u86 Z293 86)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4891 u107 107),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2153,(R Z5820 u106 106),Z2153,Z2153⟩,⟨Z3197,Z6524,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z530 15),(R Z4342 u106 106),(R (R Z7288 u82 82) u118 118),(R u15 Z530 15)⟩,⟨Z1399,(R Z5187 u112 112),Z1399,Z1399⟩,⟨(R u49 Z2510 49),Z5984,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,Z6708,Z3328,Z3328⟩⟩,⟨⟨Z712,(R (R Z4593 u38 38) u106 106),Z7449,Z712⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5457 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2695 u84 84) u124 124),Z6130,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3602,Z6826,Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z141,Z3842,(R Z7045 u82 82),Z141⟩,⟨Z973,(R Z4781 u84 84),Z7837,Z973⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5725 u106 106),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R Z3012 u106 106) u124 124),Z6304,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z343 79),Z4138,(R Z7192 u82 82),(R u79 Z343 79)⟩,⟨(R u90 Z1268 90),(R Z5068 u84 84),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2303,(R (R Z5842 u106 106) u107 107),Z2303,Z2303⟩,⟨(R u63 Z3233 63),Z6558,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4450,Z7324,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1467,(R Z5247 u84 84),Z1467,Z1467⟩,⟨(R u113 Z2533 113),Z6019,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3412,(R Z6729 u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z732 15),Z4632,Z7637,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5505 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2774 u38 38),Z6166,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3642,(R Z6846 u118 118),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3661,(R Z6872 u118 118),(R u1 Z6 1)⟩,⟨(R u79 Z742 79),(R Z4644 u124 124),Z7643,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5595,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6174 u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z164 u36 36),Z3854,(R Z7052 u82 82),(R Z164 u36 36)⟩,⟨Z984,Z4812,(R Z7852 u118 118),Z984⟩,⟨(R (R Z1976 u104 104) u118 118),Z5731,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u63 Z3036 63),Z6316,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z354,(R Z4154 u38 38),(R (R Z7200 u82 82) u118 118),Z354⟩,⟨Z1287,Z5090,Z1287,Z1287⟩,⟨Z2327,(R (R Z5847 u106 106) u112 112),Z2327,Z2327⟩,⟨(R u63 Z3241 63),(R Z6564 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4462 u124 124),Z7333,(R u108 (R u76 Z609 76) 108)⟩,⟨Z1492,(R (R Z5256 u84 84) u124 124),Z1492,Z1492⟩,⟨(R u113 Z2538 113),Z6026,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3427,Z6738,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3706,(R Z6901 u82 82),(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R (R Z4680 u107 107) u112 112),Z7684,(R u15 Z761 15)⟩,⟨(R Z1787 u36 36),(R (R Z5634 u106 106) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2849 127),(R Z6203 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3882,Z7109,(R u65 Z221 65)⟩,⟨(R u86 Z1057 86),(R Z4852 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 Z2050 40),(R (R Z5789 u38 38) u106 106),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R Z3097 u44 44),Z6440,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4202 u84 84),(R Z7239 u82 82),(R u1 Z424 1)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5141 u106 106),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2358,(R Z5870 u112 112),Z2358,Z2358⟩,⟨(R u127 Z3263 127),Z6616,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4500 u112 112),Z7359,(R u79 Z660 79)⟩,⟨(R u90 Z1527 90),(R (R (R Z5283 u38 38) u84 84) u124 124),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6064,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3506,(R Z6760 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,Z6959,(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4722 u124 124),Z7729,(R u113 (R u65 Z856 65) 113)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5661 u124 124),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u49 Z2921 49),(R Z6232 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z3958 u112 112),Z7139,(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1154 u24 24),Z4878,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z2130 u106 106) u107 107),(R (R Z5807 u38 38) u112 112),(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨(R u127 Z3166 127),(R Z6488 u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4243 u84 84),(R Z7264 u82 82),(R Z484 u26 26)⟩,⟨Z1371,(R Z5168 u112 112),Z1371,Z1371⟩,⟨(R (R Z2400 u106 106) u112 112),Z5958,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3317,Z6672,Z3317,Z3317⟩⟩,⟨⟨Z695,Z4534,Z7424,Z695⟩,⟨(R u90 (R u86 Z1543 86) 90),(R Z5304 u84 84),(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨Z2645,(R Z6102 u82 82),Z2645,Z2645⟩,⟨Z3561,Z6790,Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z113,Z3799,Z7015,Z113⟩,⟨Z940,Z4767,(R Z7766 u118 118),Z940⟩,⟨Z1907,(R (R Z5703 u112 112) u124 124),Z1907,Z1907⟩,⟨Z2965,Z6278,Z2965,Z2965⟩⟩,⟨⟨(R u15 Z309 15),Z4032,(R Z7176 u82 82),(R u15 Z309 15)⟩,⟨Z1235,(R (R Z4899 u112 112) u124 124),Z1235,Z1235⟩,⟨(R Z2159 u44 44),(R Z5825 u107 107),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3215,Z6535,Z3215,Z3215⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4356 u112 112),Z7294,(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1416 u26 26),(R Z5211 u84 84),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u49 Z2518 49),Z5991,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3357,(R Z6714 u82 82),Z3357,Z3357⟩⟩,⟨⟨Z718,(R Z4604 u38 38),(R Z7586 u118 118),Z718⟩,⟨(R Z1628 u24 24),(R Z5478 u38 38),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2713 49),Z6139,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3616,Z6831,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3668,Z6880,(R u1 Z12 1)⟩,⟨(R u79 Z746 79),(R Z4654 u106 106),Z7649,(R u79 Z746 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5600,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u63 Z2815 63),(R Z6184 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u76 Z172 76),Z3863,Z7062,(R u76 Z172 76)⟩,⟨(R Z992 u24 24),(R Z4831 u106 106),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2003,(R Z5737 u106 106),Z2003,Z2003⟩,⟨(R (R Z3068 u107 107) u124 124),Z6339,(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4164 u106 106),(R Z7224 u82 82),(R u40 Z368 40)⟩,⟨(R u90 Z1320 90),(R Z5118 u38 38),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2340,(R Z5851 u106 106),Z2340,Z2340⟩,⟨(R u127 Z3249 127),Z6571,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z618,Z4472,(R Z7341 u118 118),Z618⟩,⟨Z1496,(R (R Z5261 u84 84) u106 106),Z1496,Z1496⟩,⟨(R u49 Z2543 49),Z6032,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,Z6744,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R Z6908 u82 82),(R u65 Z32 65)⟩,⟨(R u15 Z768 15),(R Z4694 u112 112),Z7691,(R u15 Z768 15)⟩,⟨(R u100 Z1798 100),(R Z5640 u107 107),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2859,(R Z6212 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z232 65),Z3895,(R Z7116 u118 118),(R u65 Z232 65)⟩,⟨Z1075,Z4856,Z1075,Z1075⟩,⟨(R u40 (R Z2055 u36 36) 40),(R Z5793 u38 38),(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R u63 Z3136 63),Z6452,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4211 u84 84),(R Z7245 u82 82),(R u65 Z440 65)⟩,⟨Z1345,(R Z5146 u124 124),Z1345,Z1345⟩,⟨Z2367,(R Z5887 u82 82),Z2367,Z2367⟩,⟨(R u63 Z3267 63),(R Z6624 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z680,Z4510,Z7385,Z680⟩,⟨(R u90 (R u86 Z1531 86) 90),(R (R Z5288 u84 84) u112 112),(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2609 49),Z6072,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3522,Z6764,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3762,Z6976,(R u65 Z66 65)⟩,⟨(R Z887 u22 22),(R Z4730 u124 124),(R Z7739 u118 118),(R Z887 u22 22)⟩,⟨Z1886,(R (R Z5676 u38 38) u112 112),Z1886,Z1886⟩,⟨(R u49 Z2930 49),Z6246,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u86 Z283 86),(R Z3982 u84 84),Z7151,(R u86 Z283 86)⟩,⟨(R u88 Z1159 88),Z4882,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2135 u107 107),(R (R (R Z5812 u38 38) u112 112) u124 124),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3186,Z6496,Z3186,Z3186⟩⟩,⟨⟨(R u76 Z496 76),(R Z4252 u84 84),(R (R Z7270 u82 82) u118 118),(R u76 Z496 76)⟩,⟨Z1382,(R (R Z5174 u106 106) u112 112),Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5963 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3321,(R Z6696 u118 118),Z3321,Z3321⟩⟩,⟨⟨Z704,Z4544,Z7433,Z704⟩,⟨Z1553,(R (R Z5310 u84 84) u124 124),Z1553,Z1553⟩,⟨(R Z2668 u36 36),Z6108,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3579,Z6815,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3813,Z7031,(R u65 Z118 65)⟩,⟨Z963,(R Z4773 u84 84),Z7783,Z963⟩,⟨Z1920,(R Z5717 u38 38),Z1920,Z1920⟩,⟨Z2977,Z6284,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z320 15),(R Z4042 u124 124),(R Z7182 u82 82),(R u15 Z320 15)⟩,⟨(R Z1257 u26 26),(R Z4903 u124 124),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2210 u44 44),(R Z5832 u112 112),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3224 u118 118),Z6540,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u76 Z594 76),Z4368,Z7301,(R u76 Z594 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5236 u84 84),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u113 Z2526 113),Z5999,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,Z6720,Z3375,Z3375⟩⟩,⟨⟨Z722,(R Z4611 u38 38),Z7604,Z722⟩,⟨(R u88 Z1643 88),(R (R Z5490 u106 106) u112 112),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2738 113),Z6155,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3620,(R Z6837 u118 118),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,Z6885,(R u65 Z20 65)⟩,⟨(R u79 Z750 79),(R Z4661 u106 106),Z7656,(R u79 Z750 79)⟩,⟨(R Z1737 u38 38),Z5607,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2824 63),(R Z6191 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3873,Z7067,(R u100 (R u76 Z185 76) 100)⟩,⟨Z1038,Z4837,Z1038,Z1038⟩,⟨(R Z2024 u104 104),(R Z5743 u112 112),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3082,Z6346,Z3082,Z3082⟩⟩,⟨⟨(R u88 Z391 88),(R Z4174 u112 112),(R Z7228 u82 82),(R u88 Z391 88)⟩,⟨(R u90 Z1327 90),(R Z5129 u38 38),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2345,(R (R Z5857 u107 107) u112 112),Z2345,Z2345⟩,⟨(R u127 Z3253 127),Z6588,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4484,Z7345,(R u79 Z645 79)⟩,⟨Z1503,(R Z5265 u84 84),Z1503,Z1503⟩,⟨(R u49 Z2547 49),Z6038,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,(R Z6748 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3724,(R (R Z6915 u82 82) u118 118),(R u1 Z37 1)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4708,Z7701,(R u79 (R u76 Z789 76) 79)⟩,⟨(R u100 Z1847 100),(R Z5650 u124 124),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u40 Z2871 40),(R Z6222 u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u65 Z239 65),Z3914,Z7124,(R u65 Z239 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R Z4869 u38 38) u106 106),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2089,(R (R Z5797 u38 38) u106 106),Z2089,Z2089⟩,⟨(R u127 Z3151 127),Z6464,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4228 u84 84) u106 106),(R Z7249 u82 82),(R u65 Z449 65)⟩,⟨Z1355,(R Z5160 u38 38),Z1355,Z1355⟩,⟨Z2383,Z5922,Z2383,Z2383⟩,⟨(R u63 Z3271 63),Z6660,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z686,Z4522,Z7394,Z686⟩,⟨(R u86 Z1535 86),(R (R Z5293 u84 84) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2622 113),Z6091,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3538,Z6775,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z6981,Z88⟩,⟨Z922,(R Z4759 u38 38),Z7745,Z922⟩,⟨(R Z1894 u38 38),(R Z5683 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2946 113),Z6255,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z289 86),Z4004,Z7167,(R u86 Z289 86)⟩,⟨Z1181,(R (R Z4887 u106 106) u124 124),Z1181,Z1181⟩,⟨Z2144,(R (R Z5816 u38 38) u124 124),Z2144,Z2144⟩,⟨Z3194,Z6519,Z3194,Z3194⟩⟩,⟨⟨Z512,Z4328,(R (R Z7281 u82 82) u118 118),Z512⟩,⟨Z1392,(R (R Z5179 u107 107) u112 112),Z1392,Z1392⟩,⟨(R u40 Z2469 40),Z5972,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3325,(R Z6704 u118 118),Z3325,Z3325⟩⟩,⟨⟨Z708,Z4552,Z7441,Z708⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5443,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2673 u36 36),Z6122,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3595,Z6821,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3823,(R Z7042 u82 82),(R u65 Z129 65)⟩,⟨(R Z967 u84 84),(R (R Z4778 u84 84) u107 107),Z7804,(R Z967 u84 84)⟩,⟨Z1957,(R Z5722 u38 38),Z1957,Z1957⟩,⟨(R Z2990 u26 26),Z6291,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4122 u84 84),(R Z7187 u82 82),(R u79 Z335 79)⟩,⟨(R u90 Z1264 90),(R (R Z5064 u38 38) u84 84),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2295,Z5836,Z2295,Z2295⟩,⟨(R Z3228 u118 118),Z6554,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R Z4436 u38 38),Z7306,(R u108 (R u76 Z601 76) 108)⟩,⟨Z1456,(R (R Z5243 u84 84) u112 112),Z1456,Z1456⟩,⟨(R u113 Z2530 113),Z6008,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3393,Z6725,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z728 15),(R Z4620 u38 38),Z7633,(R u15 Z728 15)⟩,⟨(R u88 Z1652 88),(R (R Z5495 u107 107) u112 112),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2745 113),(R Z6162 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3637,Z6842,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3696,Z6895,(R u65 Z24 65)⟩,⟨(R u79 Z754 79),(R Z4670 u106 106),Z7674,(R u79 Z754 79)⟩,⟨Z1765,(R (R Z5623 u38 38) u124 124),Z1765,Z1765⟩,⟨(R u127 Z2840 127),(R Z6196 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3878,Z7081,(R u1 Z201 1)⟩,⟨(R Z1048 u22 22),(R Z4847 u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2029,(R Z5749 u112 112),Z2029,Z2029⟩,⟨Z3093,Z6411,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z408 1),(R Z4182 u124 124),(R Z7235 u82 82),(R u1 Z408 1)⟩,⟨(R u90 (R Z1336 u82 82) 90),Z5135,(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2351,(R Z5863 u112 112),Z2351,Z2351⟩,⟨(R u127 Z3257 127),(R Z6596 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4492 u107 107),Z7352,(R u79 Z656 79)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R (R Z5278 u38 38) u84 84) u106 106),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2551 49),Z6056,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3493,(R Z6753 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3739,Z6929,(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4716 u112 112) u124 124),Z7709,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1854 100),(R Z5656 u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u88 Z2903 88),(R (R Z6227 u82 82) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z268 u22 22),(R Z3938 u38 38),Z7133,(R Z268 u22 22)⟩,⟨Z1145,(R (R Z4874 u38 38) u124 124),Z1145,Z1145⟩,⟨Z2107,(R (R Z5801 u38 38) u106 106),Z2107,Z2107⟩,⟨(R u127 Z3162 127),Z6482,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,(R Z4236 u84 84),(R (R Z7255 u82 82) u118 118),Z459⟩,⟨Z1364,(R Z5164 u38 38),Z1364,Z1364⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z5947 u118 118),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3292 127),(R Z6666 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z691,(R Z4529 u107 107),Z7413,Z691⟩,⟨(R u90 Z1539 90),(R (R Z5297 u84 84) u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2633 113),(R Z6096 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3553,Z6781,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,Z6992,(R u1 Z92 1)⟩,⟨Z934,Z4763,(R Z7757 u118 118),Z934⟩,⟨Z1900,(R Z5690 u106 106),Z1900,Z1900⟩,⟨(R u113 Z2955 113),Z6262,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z295,(R Z4016 u38 38),Z7171,Z295⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4893 u107 107),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2154,(R (R Z5821 u106 106) u124 124),Z2154,Z2154⟩,⟨Z3200,(R Z6526 u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z531 15),(R Z4344 u106 106),(R Z7289 u82 82),(R u15 Z531 15)⟩,⟨Z1401,(R (R Z5188 u112 112) u124 124),Z1401,Z1401⟩,⟨(R u49 Z2511 49),Z5986,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3342,(R Z6710 u118 118),Z3342,Z3342⟩⟩,⟨⟨Z713,(R (R Z4594 u38 38) u106 106),Z7450,Z713⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5460 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2700,Z6131,Z2700,Z2700⟩,⟨Z3604,(R Z6827 u118 118),Z3604,Z3604⟩⟩⟩,⟨⟨⟨Z147,Z3845,(R Z7047 u82 82),Z147⟩,⟨Z974,(R (R Z4782 u84 84) u124 124),Z7839,Z974⟩,⟨(R Z1972 u104 104),(R Z5726 u107 107),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3018,Z6306,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z344 79),Z4142,(R Z7194 u82 82),(R u79 Z344 79)⟩,⟨(R u90 Z1271 90),(R (R Z5069 u84 84) u112 112),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2317,(R (R Z5843 u106 106) u112 112),Z2317,Z2317⟩,⟨(R u63 Z3234 63),Z6559,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4454 u112 112),Z7328,(R u76 Z605 76)⟩,⟨Z1470,(R (R Z5249 u38 38) u84 84),Z1470,Z1470⟩,⟨(R u113 Z2534 113),Z6020,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3415,(R Z6731 u82 82),Z3415,Z3415⟩⟩,⟨⟨(R u15 Z734 15),(R Z4634 u112 112),Z7639,(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5587,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2775 u22 22),Z6167,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3644,Z6847,Z3644,Z3644⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35468 ok35468)
