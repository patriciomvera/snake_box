import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1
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
private def s28221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080953531236483100) (lf 57349) (lf 57349)) (node (lf 90068884532266470469812234) (lf 1080966172666970156) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 51132995510293) (lf 1004423674591936554) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315284696) (lf 891806189405683748) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 13624369291) (lf 9663873040) (lf 13624369291) (lf 13624369291)) (node (lf 35737953558553) (lf 136352864600136) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956382669815962) (lf 1004418178912763974) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056383) (lf 6979780646) (lf 2056383) (lf 2056383))) (node (node (lf 10000416900) (lf 9298239956233342550032) (lf 10000416900) (lf 10000416900)) (node (lf 680003) (lf 1117005965339295822) (lf 680003) (lf 680003)) (node (lf 6912794663) (lf 1062926485121433612) (lf 6912794663) (lf 6912794663)) (node (lf 3391789) (lf 9003074055346641010738) (lf 3391789) (lf 3391789))) (node (node (lf 8117414157133615939724) (lf 927827290380140572) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15906463885) (lf 945860935041040404) (lf 15906463885) (lf 15906463885)) (node (lf 70926084186217) (lf 945837291111481364) (lf 70926084186217) (lf 70926084186217)) (node (lf 3195235) (lf 9002983988851651575868) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1335431) (lf 138549404860460) (lf 1335431) (lf 1335431)) (node (lf 59926403915789) (lf 1117005965339246636) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311441649815) (lf 1062972119552196658) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315707) (lf 120952453529636) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537246853) (lf 8855139796094808195088) (lf 10537246853) (lf 10537246853)) (node (lf 138001260109995) (lf 136355548954736) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553297944732) (lf 1099000918181838922) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056881) (lf 9002812842170206535722) (lf 1056881) (lf 1056881))) (node (node (lf 48932092846101) (lf 136347495268376) (lf 48932092846101) (lf 48932092846101)) (node (lf 98531217785703672605851654) (lf 9298239996915272777818) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7181262891) (lf 6936777489418304241676) (lf 7181262891) (lf 7181262891)) (node (lf 3277117) (lf 1062957271447273528) (lf 3277117) (lf 3277117))) (node (node (lf 1269911) (lf 7084369465202851627036) (lf 1269911) (lf 1269911)) (node (lf 131405532684431) (lf 122607492284452) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880275) (lf 909808493555810324) (lf 16577880275) (lf 16577880275)) (node (lf 3506545) (lf 9002956971651933814852) (lf 3506545) (lf 3506545)))) (node (node (node (lf 10000375941) (lf 900819991971561526) (lf 10000375941) (lf 10000375941)) (node (lf 1974447) (lf 9297978763947629002798) (lf 1974447) (lf 1974447)) (node (lf 48934106505241) (lf 882810542942093372) (lf 48934106505241) (lf 48934106505241)) (node (lf 139105067245757) (lf 972885277557686308) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 9731956877) (lf 105562780467216) (lf 9731956877) (lf 9731956877)) (node (lf 68723570745373) (lf 9150666024534118629430) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892581) (lf 122610311299164) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 8707709972986590625834) (lf 3326211) (lf 3326211))) (node (node (lf 12550627467) (lf 900825483422728216) (lf 12550627467) (lf 12550627467)) (node (lf 48933166964805) (lf 1004410478438940684) (lf 48933166964805) (lf 48933166964805)) (node (lf 13429788193594314408036) (lf 7748479264659274694668) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260743) (lf 118754235842616) (lf 3260743) (lf 3260743))) (node (node (lf 270353) (lf 9298059818845317169180) (lf 270353) (lf 270353)) (node (lf 50033618231379) (lf 12818645028) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863588) (lf 7969876226739257507860) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3359103) (lf 1062960569982451786) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1187973) (lf 1080969474624847936) (lf 1187973) (lf 1187973)) (node (lf 1089973376620322978) (lf 105565599039546) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16644776136) (lf 909834889686761540) (lf 16644776136) (lf 16644776136)) (node (lf 9445872513899808129212) (lf 118754235842596) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14161207443) (lf 7600959357463881646096) (lf 14161207443) (lf 14161207443)) (node (lf 516143) (lf 927851480038883400) (lf 516143) (lf 516143)) (node (lf 7047258181) (lf 7453151215494289850380) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 972875381952938034) (lf 3359007) (lf 3359007))) (node (node (lf 103914386186381) (lf 117653516222488) (lf 103914386186381) (lf 103914386186381)) (node (lf 12175328519692063694914) (lf 1099000914021089292) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449960495) (lf 7969939272735994298380) (lf 7449960495) (lf 7449960495)) (node (lf 3408215) (lf 891816087292264508) (lf 3408215) (lf 3408215))) (node (node (lf 1315106069256880132) (lf 12885426220) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 48933972369477) (lf 122609640030246) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880279) (lf 9002983966861419020308) (lf 16577880279) (lf 16577880279)) (node (lf 1080953530431176720) (lf 1098999263142936668) (lf 1080953530431176720) (lf 1080953530431176720))))) (node (node (node (node (lf 548869) (lf 548908) (lf 548869) (lf 548869)) (node (lf 1053944579064422562) (lf 1080969471201902636) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102762974726248130400632852) (lf 1099000916034355242) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140754200477912) (lf 1062942977795899428) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 24740957921293) (lf 927820693310210064) (lf 24740957921293) (lf 24740957921293)) (node (lf 1405189058732695606) (lf 131955220676686) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 6241869853) (lf 1004423676470984774) (lf 6241869853) (lf 6241869853)) (node (lf 1958111) (lf 945859281344233510) (lf 1958111) (lf 1958111))) (node (node (lf 3691192343) (lf 900805692213133336) (lf 3691192343) (lf 3691192343)) (node (lf 1728707) (lf 9298140911126400680014) (lf 1728707) (lf 1728707)) (node (lf 66527500755017) (lf 846753699786440716) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506479) (lf 945859281344233528) (lf 3506479) (lf 3506479))) (node (node (lf 270359) (lf 1080949679992438812) (lf 270359) (lf 270359)) (node (lf 15906611341) (lf 990896931314827284) (lf 15906611341) (lf 15906611341)) (node (lf 17248952557) (lf 1062930883167944724) (lf 17248952557) (lf 17248952557)) (node (lf 3342691) (lf 1062952873401057340) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1335443) (lf 12886237248) (lf 1335443) (lf 1335443)) (node (lf 1433647) (lf 131948912214060) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571270) (lf 122608163455032) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298289549712696230074) (lf 882808885621522468) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5301985295) (lf 819734300642869264) (lf 5301985295) (lf 5301985295)) (node (lf 9224227824150619963546) (lf 837769591886659638) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 761945) (lf 115461539561554) (lf 761945) (lf 761945)) (node (lf 17249050865) (lf 909820588183715882) (lf 17249050865) (lf 17249050865))) (node (node (lf 10330573028833030774804) (lf 12885426200) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 113812943986823) (lf 1004384090159480844) (lf 113812943986823) (lf 113812943986823)) (node (lf 15906726059) (lf 882782497342423052) (lf 15906726059) (lf 15906726059)) (node (lf 3440961) (lf 108858631045176) (lf 3440961) (lf 3440961))) (node (node (lf 1237135) (lf 7379535384781250838556) (lf 1237135) (lf 1237135)) (node (lf 1071978770998018190) (lf 122608163455012) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16309182643) (lf 81370840236052) (lf 16309182643) (lf 16309182643)) (node (lf 3375481) (lf 9002983993249698086980) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2617368583) (lf 927843788759089210) (lf 2617368583) (lf 2617368583)) (node (lf 16174817425) (lf 963865983540953134) (lf 16174817425) (lf 16174817425)) (node (lf 5973385241) (lf 1004418178241675324) (lf 5973385241) (lf 5973385241)) (node (lf 141304224719085) (lf 1098986069003108388) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319057) (lf 117657408552976) (lf 1319057) (lf 1319057)) (node (lf 139100906021021) (lf 8855301948771138011194) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876131) (lf 1099000919389798492) (lf 1876131) (lf 1876131)) (node (lf 3293453) (lf 882798992432857130) (lf 3293453) (lf 3293453))) (node (node (lf 1286173) (lf 927851479636181016) (lf 1286173) (lf 1286173)) (node (lf 57730333745223) (lf 1004413776973873164) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429788191944845590572) (lf 8707709956493916209164) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3195211) (lf 1062970465587003448) (lf 3195211) (lf 3195211))) (node (node (lf 12953329809) (lf 8855364982673246896156) (lf 12953329809) (lf 12953329809)) (node (lf 102158438002440724053245970) (lf 134153237332004) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138554908754148) (lf 9002893894868871446548) (lf 138554908754148) (lf 138554908754148)) (node (lf 3539327) (lf 9002984000946279481426) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1138699) (lf 963880282359513160) (lf 1138699) (lf 1138699)) (node (lf 1499191) (lf 138550948364346) (lf 1499191) (lf 1499191)) (node (lf 12765696388745191374922) (lf 972885284470063172) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 1056887) (lf 1062970465587003428) (lf 1056887) (lf 1056887))) (node (node (lf 7748434236364146507923) (lf 927820693713305616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564847) (lf 9150512912042392404040) (lf 1564847) (lf 1564847)) (node (lf 7315693605) (lf 666609717644263436) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 7231970451485188653106) (lf 3522847) (lf 3522847))) (node (node (lf 103914654638229) (lf 981902372551442456) (lf 103914654638229) (lf 103914654638229)) (node (lf 99740291233317385788735498) (lf 860280997248581652) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 972854492306014220) (lf 16175194319) (lf 16175194319)) (node (lf 3391835) (lf 8117477222917199183932) (lf 3391835) (lf 3391835))) (node (node (lf 56628003266567) (lf 14362001452) (lf 56628003266567) (lf 56628003266567)) (node (lf 64327672045651) (lf 129757338239014) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 1098959680724336660) (lf 16577650871) (lf 16577650871)) (lf 109962102112280)))) (node (node (node (node (lf 155659) (lf 109962102112300) (lf 155659) (lf 155659)) (node (lf 33538124898341) (lf 109956800512044) (lf 33538124898341) (lf 33538124898341)) (node (lf 48934106587159) (lf 1004410480989077554) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615675) (lf 972875381952888868) (lf 8389615675) (lf 8389615675))) (node (node (lf 9887652997286160605194) (lf 1116971880478343184) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 32439015923739) (lf 16107044948) (lf 32439015923739) (lf 32439015923739)) (node (lf 8389369941) (lf 1099000917913403462) (lf 8389369941) (lf 8389369941)) (node (lf 2105473) (lf 1098981670956531750) (lf 2105473) (lf 2105473))) (node (node (lf 14429642899) (lf 360472) (lf 14429642899) (lf 14429642899)) (node (lf 11953940559313576148996) (lf 1080981565829988436) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13282160193960349040712) (lf 765688906225369100) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3277107) (lf 1062952873400696888) (lf 3277107) (lf 3277107))) (node (node (lf 516123) (lf 100066027552796) (lf 516123) (lf 516123)) (node (lf 129757137682572) (lf 1062972117538930708) (lf 129757137682572) (lf 129757137682572)) (node (lf 7852679219) (lf 1098959680723795988) (lf 7852679219) (lf 7852679219)) (node (lf 3309929) (lf 891820485338775620) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2483134469) (lf 13826023502) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594852366) (lf 1135026961187029036) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798001593970114710) (lf 122609103093816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329235005) (lf 972880879511109668) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13892706443) (lf 79170474704912) (lf 13892706443) (lf 13892706443)) (node (lf 35738222026781) (lf 8855301946572114755638) (lf 35738222026781) (lf 35738222026781)) (node (lf 876645) (lf 990910678095855704) (lf 876645) (lf 876645)) (node (lf 17248952513) (lf 1062942977796014122) (lf 17248952513) (lf 17248952513))) (node (node (lf 3959644171) (lf 14362001432) (lf 3959644171) (lf 3959644171)) (node (lf 127007486173319) (lf 860280996711710732) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846250155) (lf 972854491232010252) (lf 16846250155) (lf 16846250155)) (node (lf 3195205) (lf 990902974870536248) (lf 3195205) (lf 3195205))) (node (node (lf 8191210140627507527822) (lf 7379562406379015110684) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 647185) (lf 111063492804644) (lf 647185) (lf 647185)) (node (lf 68727597867093) (lf 7305757411287486660628) (lf 68727597867093) (lf 68727597867093)) (node (lf 3187075) (lf 1062957271447568452) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1171591) (lf 1080966176089964602) (lf 1171591) (lf 1171591)) (node (lf 11289668611578869858322) (lf 1135002771931168814) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5973286937) (lf 105015977771068) (lf 5973286937) (lf 5973286937)) (node (lf 141304224522429) (lf 1098987168514752548) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3422740499) (lf 138548129792016) (lf 3422740499) (lf 3422740499)) (node (lf 1135012671898730652) (lf 7600959383852160712768) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990891) (lf 134155384815720) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 909820590197129258) (lf 3326229) (lf 3326229))) (node (node (lf 51131384569877) (lf 1117002666804314136) (lf 51131384569877) (lf 51131384569877)) (node (lf 7047159881) (lf 1004421473555382284) (lf 7047159881) (lf 7047159881)) (node (lf 16980484331) (lf 8117450174931155845132) (lf 16980484331) (lf 16980484331)) (node (lf 3244369) (lf 1099008059235991608) (lf 3244369) (lf 3244369))) (node (node (lf 319523) (lf 1134992876326518812) (lf 319523) (lf 319523)) (node (lf 133605092909203) (lf 12818251814) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147495) (lf 9002920916466635718676) (lf 8121147495) (lf 8121147495)) (node (lf 89619861700624) (lf 1098993765584797778) (lf 89619861700624) (lf 89619861700624)))) (node (node (node (lf 2885804043) (lf 1080977167783411747) (lf 2885804043) (lf 2885804043)) (node (lf 65424633258023) (lf 117660629778496) (lf 65424633258023) (lf 65424633258023)) (node (lf 121510733439179) (lf 107764958167108) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 1099008059235991588) (lf 2105595) (lf 2105595))) (node (node (lf 10182728842672787832836) (lf 9298086833846011674640) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11806492703664705601568) (lf 1135017065582329928) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16443613413) (lf 76969572335628) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 7969876243231931924530) (lf 3260709) (lf 3260709))) (node (node (lf 121508719763613) (lf 1080983764853276696) (lf 121508719763613) (lf 121508719763613)) (node (lf 15772377291) (lf 105013293023252) (lf 15772377291) (lf 15772377291)) (node (lf 16040911055) (lf 9003001976861882023948) (lf 16040911055) (lf 16040911055)) (node (lf 3318163) (lf 7969939299124273365052) (lf 3318163) (lf 3318163))) (node (node (lf 10847144912192639614982) (lf 16912449580) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 64327135158293) (lf 860290894329774122) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077785) (lf 103358119854116) (lf 66528306077785) (lf 66528306077785)) (lf 89620667007004)))) (node (node (node (node (lf 1204357) (lf 117658683621420) (lf 1204357) (lf 1204357)) (node (lf 59927477723179) (lf 1117002666804314156) (lf 59927477723179) (lf 59927477723179)) (node (lf 12618104419557713788950) (lf 1004423675128807474) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 16980599019) (lf 107756703383588) (lf 16980599019) (lf 16980599019))) (node (node (lf 9731940491) (lf 7600761199080276983824) (lf 9731940491) (lf 9731940491)) (node (lf 103916399648923) (lf 136353804124246) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353243) (lf 1004423676739420234) (lf 16980353243) (lf 16980353243)) (node (lf 8658067521) (lf 1062958370958917670) (lf 8658067521) (lf 8658067521))) (node (node (lf 963870385950048390) (lf 109955994976280) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13490495621) (lf 1135026961187029076) (lf 13490495621) (lf 13490495621)) (node (lf 1925227) (lf 7969759128750899150860) (lf 1925227) (lf 1925227)) (node (lf 3391803) (lf 945863679390810168) (lf 3391803) (lf 3391803))) (node (node (lf 1319063) (lf 10469670940) (lf 1319063) (lf 1319063)) (node (lf 5302214727) (lf 14965588004) (lf 5302214727) (lf 5302214727)) (node (lf 16577896691) (lf 9002776801278559600660) (lf 16577896691) (lf 16577896691)) (node (lf 3244397) (lf 7969939303522319876164) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630814725) (lf 16644333688) (lf 4630814725) (lf 4630814725)) (node (lf 131403384971407) (lf 6863008546213539004462) (lf 131403384971407) (lf 131403384971407)) (node (lf 48934106603545) (lf 122610311200824) (lf 48934106603545) (lf 48934106603545)) (node (lf 114852675792889672658288700) (lf 1098981670956531748) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7600842263877932630150) (lf 95667175669776) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570860061) (lf 8043708257722201391158) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 1062972122102333528) (lf 942187) (lf 942187)) (node (lf 3252619) (lf 7748479281151949111338) (lf 3252619) (lf 3252619))) (node (node (lf 12550643867) (lf 900819985864507416) (lf 12550643867) (lf 12550643867)) (node (lf 8486466154191170060422) (lf 105012756152332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930667) (lf 1098955282677432332) (lf 68727060930667) (lf 68727060930667)) (node (lf 3342661) (lf 972892974139195448) (lf 3342661) (lf 3342661))) (node (node (lf 270365) (lf 9298023790048298139676) (lf 270365) (lf 270365)) (node (lf 7583899665) (lf 118760074313764) (lf 7583899665) (lf 7583899665)) (node (lf 13724936101522781798484) (lf 846758100785922068) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3416479) (lf 972886378143219782) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13355901063) (lf 927847087293972544) (lf 13355901063) (lf 13355901063)) (node (lf 102816619585683) (lf 12214501430) (lf 102816619585683) (lf 102816619585683)) (node (lf 14564376776) (lf 1098983325056270396) (lf 14564376776) (lf 14564376776)) (node (lf 139104127525053) (lf 115455700910116) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10403094675) (lf 7379562399781945344016) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 9298059838636526469184) (lf 1564735) (lf 1564735)) (node (lf 8929278100447367282850) (lf 666609714423037964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375389) (lf 8707854088174666743850) (lf 3375389) (lf 3375389))) (node (node (lf 85837127663781805736280076) (lf 981897974504865816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14564270277) (lf 122604942589964) (lf 14564270277) (lf 14564270277)) (node (lf 16980484325) (lf 7969885229540465754124) (lf 16980484325) (lf 16980484325)) (node (lf 3391829) (lf 882808888037507132) (lf 3391829) (lf 3391829))) (node (node (lf 1466531) (lf 11677319212) (lf 1466531) (lf 1466531)) (node (lf 1089988771729391762) (lf 122608700391462) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130803) (lf 9002956945263654748180) (lf 16712130803) (lf 16712130803)) (node (lf 13087408144) (lf 9003002018643323879512) (lf 13087408144) (lf 13087408144)))) (node (node (node (lf 11476770955) (lf 1080983768276009050) (lf 11476770955) (lf 11476770955)) (node (lf 104465887019158) (lf 138551351017536) (lf 104465887019158) (lf 104465887019158)) (node (lf 9224371956933029675210) (lf 1098986069003108415) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105535) (lf 103358120001574) (lf 2105535) (lf 2105535))) (node (node (lf 10182981046451145187332) (lf 1116971880478834704) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1153027620231151776) (lf 9298239987019668127816) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274567) (lf 945832893064970252) (lf 7047274567) (lf 7047274567)) (node (lf 3211559) (lf 9002920932959310135346) (lf 3211559) (lf 3211559))) (node (node (lf 121508719730829) (lf 10469343260) (lf 121508719730829) (lf 121508719730829)) (node (lf 15906463941) (lf 1004410478975811604) (lf 15906463941) (lf 15906463941)) (node (lf 1974385) (lf 81367618846740) (lf 1974385) (lf 1974385)) (node (lf 3490145) (lf 9002956967253887303740) (lf 3490145) (lf 3490145))) (node (node (lf 58827026571307) (lf 100061195714604) (lf 58827026571307) (lf 58827026571307)) (node (lf 64327403610181) (lf 945860936517435434) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445950943320) (lf 129749620146212) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 900809546141335580))))) (node (node (node (node (node (lf 90117) (lf 1116982328255512604) (lf 90117) (lf 90117)) (node (lf 102816082649227) (lf 1135009369000722476) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045589) (lf 105014769811498) (lf 64327672045589) (lf 64327672045589)) (node (lf 140754200477940) (lf 972870983906312228) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 13624500363) (lf 819734300642705424) (lf 13624500363) (lf 13624500363)) (node (lf 66524816023607) (lf 138551887888456) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810525) (lf 972886383981690950) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 129749620293670) (lf 2023663) (lf 2023663))) (node (node (lf 85771907383428) (lf 85764859985944) (lf 85771907383428) (lf 85771907383428)) (node (lf 1614019) (lf 1135020364117213262) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 1098955282677268492) (lf 16040911047) (lf 16040911047)) (node (lf 3359023) (lf 882808885621522488) (lf 3359023) (lf 3359023))) (node (node (lf 8117414155484147122316) (lf 85767544471580) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15906611397) (lf 1004418175557320724) (lf 15906611397) (lf 15906611397)) (node (lf 7584194665) (lf 972858889278357524) (lf 7584194665) (lf 7584194665)) (node (lf 3228003) (lf 990895279094595644) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1204363) (lf 11678277678) (lf 1204363) (lf 1204363)) (node (lf 59927477723149) (lf 1135020364117164076) (lf 59927477723149) (lf 59927477723149)) (node (lf 135804116164807) (lf 1098983324385181746) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250203) (lf 6979780644) (lf 16846250203) (lf 16846250203))) (node (node (lf 702640716170477700) (lf 9150287701274697891856) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7010609527555859234970) (lf 138554572243056) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827035) (lf 972892981051457618) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 846770192461004842) (lf 8657969217) (lf 8657969217))) (node (node (lf 84628054252200188107210772) (lf 95663149137944) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 98531217821732469624815622) (lf 122605479125012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040960235) (lf 801717706465624076) (lf 16040960235) (lf 16040960235)) (node (lf 3350935) (lf 1098986069003108408) (lf 3350935) (lf 3350935))) (node (node (lf 1269903) (lf 7379517370382741323804) (lf 1269903) (lf 1269903)) (node (lf 1071978770998051014) (lf 12818251812) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880243) (lf 945837291111645204) (lf 16577880243) (lf 16577880243)) (node (lf 3277173) (lf 8117540277710028996676) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13221601413) (lf 1080963977066709046) (lf 13221601413) (lf 13221601413)) (node (lf 1581201) (lf 864786791604420654) (lf 1581201) (lf 1581201)) (node (lf 66526426882073) (lf 1004410481660166204) (lf 66526426882073) (lf 66526426882073)) (node (lf 139105067180253) (lf 990899676335603748) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1187983) (lf 109960827043856) (lf 1187983) (lf 1187983)) (node (lf 11658900734477227884572) (lf 7379562422871689527354) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1925349) (lf 1062970471157170268) (lf 1925349) (lf 1925349)) (node (lf 3178765) (lf 9002857878166480322602) (lf 3178765) (lf 3178765))) (node (node (lf 14698111115) (lf 927847081589604376) (lf 14698111115) (lf 14698111115)) (node (lf 57729259987013) (lf 891817738975625228) (lf 57729259987013) (lf 57729259987013)) (node (lf 110016824881924623630630956) (lf 7969840193544191967244) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3293511) (lf 1062968266563715128) (lf 3293511) (lf 3293511))) (node (node (lf 532513) (lf 927827290783072284) (lf 532513) (lf 532513)) (node (lf 63227623530515) (lf 14966128676) (lf 63227623530515) (lf 63227623530515)) (node (lf 1135043461982863588) (lf 8117450179329202356244) (lf 1135043461982863588) (lf 1135043461982863588)) (node (lf 3383707) (lf 9003074068540780544074) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1646725) (lf 1135012670153392192) (lf 1646725) (lf 1646725)) (node (lf 1089971177395601554) (lf 12482936890) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1794139) (lf 1004413780731969604) (lf 1794139) (lf 1794139)) (node (lf 9335178535360133824700) (lf 1062968266563715108) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12013756563) (lf 900799095949033488) (lf 12013756563) (lf 12013756563)) (node (lf 1581247) (lf 7896134315027861192776) (lf 1581247) (lf 1581247)) (node (lf 7047258149) (lf 7748299120674179547148) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 97863514652722) (lf 3408159) (lf 3408159))) (node (node (lf 121506572230797) (lf 131948912214040) (lf 121506572230797) (lf 121506572230797)) (node (lf 12175256455500754599946) (lf 105013292859412) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449731119) (lf 8117513225325939146764) (lf 7449731119) (lf 7449731119)) (node (lf 3424599) (lf 8707755018878469062716) (lf 3424599) (lf 3424599))) (node (node (lf 10773348923200854310916) (lf 13422362668) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 64327403610195) (lf 122610042732582) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880247) (lf 990873288862040084) (lf 16577880247) (lf 16577880247)) (node (lf 89620666875928) (lf 9003074078436385194076) (lf 89620666875928) (lf 89620666875928))))) (node (node (node (node (lf 90119) (lf 100066497314860) (lf 90119) (lf 90119)) (node (lf 1053937981793255562) (lf 1116998268757737516) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102762974726248130400518164) (lf 105015306289202) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140754200461528) (lf 846774590507466788) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 24740957888517) (lf 79170474541072) (lf 24740957888517) (lf 24740957888517)) (node (lf 1405189058262908952) (lf 136353267253326) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 68725718605909) (lf 108864469794886) (lf 68725718605909) (lf 68725718605909)) (node (lf 1958079) (lf 972880879511109670) (lf 1958079) (lf 1958079))) (node (node (lf 5838675991) (lf 85767544340504) (lf 5838675991) (lf 5838675991)) (node (lf 1613893) (lf 9150666037728258162766) (lf 1613893) (lf 1613893)) (node (lf 66528037642313) (lf 891789696731234316) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162419) (lf 972880879511109688) (lf 3162419) (lf 3162419))) (node (node (lf 270351) (lf 1116978477548273692) (lf 270351) (lf 270351)) (node (lf 129757137682628) (lf 1004423673115541524) (lf 129757137682628) (lf 129757137682628)) (node (lf 140753663541484) (lf 1098959680723779604) (lf 140753663541484) (lf 140753663541484)) (node (lf 3178857) (lf 1098981670956892220) (lf 3178857) (lf 3178857)))) (node (node (node (lf 7158066364012550996100) (lf 13423108168) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 136347495596076) (lf 25841409253391) (lf 25841409253391)) (node (lf 8191327264458147414166) (lf 107764957872184) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2072701) (lf 891816085010481188) (lf 2072701) (lf 2072701))) (node (node (lf 11745239183) (lf 864770297587662864) (lf 11745239183) (lf 11745239183)) (node (lf 9224227823600260169882) (lf 9297996782744185028662) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 729121) (lf 122609640210514) (lf 729121) (lf 729121)) (node (lf 17249050817) (lf 972870983906426922) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269787) (lf 13422362648) (lf 1269787) (lf 1269787)) (node (lf 127008023060679) (lf 105012755988492) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040943819) (lf 891789696731381772) (lf 16040943819) (lf 16040943819)) (node (lf 3506497) (lf 1062958370958917688) (lf 3506497) (lf 3506497))) (node (node (lf 1564823) (lf 837755298235498524) (lf 1564823) (lf 1564823)) (node (lf 8781650092016033906830) (lf 107764957872164) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9224480056519836713138) (lf 1062930883168108564) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3424633) (lf 990899677141106756) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2617434119) (lf 102265520816186) (lf 2617434119) (lf 2617434119)) (node (lf 131954281660560) (lf 981880382318870574) (lf 131954281660560) (lf 131954281660560)) (node (lf 48933972287513) (lf 972882535489667132) (lf 48933972287513) (lf 48933972287513)) (node (lf 141304224719037) (lf 972886377069330468) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1204243) (lf 119856431841296) (lf 1204243) (lf 1204243)) (node (lf 139101174472861) (lf 9298023806540972556346) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925351) (lf 129755190755432) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 8707746001783609655338) (lf 3326221) (lf 3326221))) (node (node (lf 51129505521677) (lf 109956800512024) (lf 51129505521677) (lf 51129505521677)) (node (lf 5973286981) (lf 945860934504169484) (lf 5973286981) (lf 5973286981)) (node (lf 13429788193594314358828) (lf 9002857861673805905932) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3244363) (lf 1098999263142838328) (lf 3244363) (lf 3244363))) (node (node (lf 105563922071696) (lf 981870486714220572) (lf 105563922071696) (lf 105563922071696)) (node (lf 102158438020455122562727954) (lf 134155384815652) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138555110105316) (lf 7969885233938512265236) (lf 138555110105316) (lf 138555110105316)) (node (lf 89620667195420) (lf 990907373722501202) (lf 89620667195420) (lf 89620667195420)))) (node (node (node (lf 1812045835) (lf 963880284506996808) (lf 1812045835) (lf 1812045835)) (node (lf 31339772796967) (lf 109964048269376) (lf 31339772796967) (lf 31339772796967)) (node (lf 12765561280206010400794) (lf 1004421477313478724) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 1007735) (lf 1098999263142838308) (lf 1007735) (lf 1007735))) (node (node (lf 1220629) (lf 8043708236831480463376) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 963880277192114248) (lf 1581121) (lf 1581121)) (node (lf 7852564549) (lf 9002677717688710758412) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 7969840214434912895026) (lf 3178789) (lf 3178789))) (node (node (lf 121506840682645) (lf 1080981565829988376) (lf 121506840682645) (lf 121506840682645)) (node (lf 14698537163) (lf 1004396185324437524) (lf 14698537163) (lf 14698537163)) (node (lf 16175194287) (lf 8707836057283482812428) (lf 16175194287) (lf 16175194287)) (node (lf 3440987) (lf 909830485801779260) (lf 3440987) (lf 3440987))) (node (node (lf 56628540137479) (lf 14630469676) (lf 56628540137479) (lf 56628540137479)) (node (lf 51132995624981) (lf 134155384815654) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 9003074038853966594068) (lf 2039929) (lf 2039929)) (lf 117658683621400)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109964249595948) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741897609229) (lf 963880277192015916) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106488855) (lf 945860937054306354) (lf 48934106488855) (lf 48934106488855)) (node (lf 8255332443) (lf 97863514603556) (lf 8255332443) (lf 8255332443))) (node (node (lf 9887652997285959254020) (lf 702640709660016656) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 67623924949035) (lf 16643981396) (lf 67623924949035) (lf 67623924949035)) (node (lf 6241820701) (lf 1004418179181199434) (lf 6241820701) (lf 6241820701)) (node (lf 8658067577) (lf 891820483057057830) (lf 8658067577) (lf 8658067577))) (node (node (lf 12282159239) (lf 100059182366744) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115941660810297348) (lf 1117010363385823316) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757368004680) (lf 6936741460621285212172) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3424567) (lf 1098981670956531768) (lf 3424567) (lf 3424567))) (node (node (lf 516111) (lf 102265050841116) (lf 516111) (lf 516111)) (node (lf 1062970471896088716) (lf 1098983322371915796) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7986896947) (lf 765693304271880212) (lf 7986896947) (lf 7986896947)) (node (lf 3342697) (lf 8707755023276515573828) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630618117) (lf 14631067738) (lf 4630618117) (lf 4630618117)) (node (lf 11745452175) (lf 11677630510) (lf 11745452175) (lf 11745452175)) (node (lf 1777753) (lf 118760074313784) (lf 1777753) (lf 1777753)) (node (lf 68726792364093) (lf 990895278289027108) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11745222791) (lf 1080943082922672144) (lf 11745222791) (lf 11745222791)) (node (lf 68723839311931) (lf 8855337975369133785142) (lf 68723839311931) (lf 68723839311931)) (node (lf 942181) (lf 1004423677678944344) (lf 942181) (lf 942181)) (node (lf 3162371) (lf 7231970447087142141994) (lf 3162371) (lf 3162371))) (node (node (lf 6107389979) (lf 14630469656) (lf 6107389979) (lf 6107389979)) (node (lf 8486466157489772093634) (lf 1004396184787566604) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772246187) (lf 990868890009927692) (lf 15772246187) (lf 15772246187)) (node (lf 3227973) (lf 111057654333496) (lf 3227973) (lf 3227973))) (node (node (lf 2214830105) (lf 864776895999770652) (lf 2214830105) (lf 2214830105)) (node (lf 7583948817) (lf 122609103093796) (lf 7583948817) (lf 7583948817)) (node (lf 112434676557187077582389332) (lf 7453331363877431509012) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3219847) (lf 1098986069003403332) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1237127) (lf 1116994973108994106) (lf 1237127) (lf 1237127)) (node (lf 11289920815357227327522) (lf 102266795671606) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8120901657) (lf 122608163815484) (lf 8120901657) (lf 8120901657)) (node (lf 139104664527069) (lf 972888576092618788) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3422773267) (lf 7084369458605781860368) (lf 3422773267) (lf 3422773267)) (node (lf 1135012671898730652) (lf 900825484228100160) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925283) (lf 1099008064269221996) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 8117540263416377835562) (lf 3375385) (lf 3375385))) (node (node (lf 51131384569869) (lf 1135017065582231576) (lf 51131384569869) (lf 51131384569869)) (node (lf 119310502125765) (lf 990896930777956364) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104396091621) (lf 882782499758440460) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162451) (lf 7305793462074738245692) (lf 3162451) (lf 3162451))) (node (node (lf 352291) (lf 8855419025868775440412) (lf 352291) (lf 352291)) (node (lf 133605361344659) (lf 14965735462) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147479) (lf 7969939277134040809492) (lf 8121147479) (lf 8121147479)) (node (lf 9663963152) (lf 9003074072938827055186) (lf 9663963152) (lf 9663963152)))) (node (node (node (lf 5033517067) (lf 1080977171206242382) (lf 5033517067) (lf 5033517067)) (node (lf 93696104730989123407855638) (lf 119859653066816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 122608700686404) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105591) (lf 846770192460890150) (lf 2105591) (lf 2105591))) (node (node (lf 10182981046451145187346) (lf 963849490866536464) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 11806492703664705568800) (lf 9150548940839411433544) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906676933) (lf 846753699786424332) (lf 15906676933) (lf 15906676933)) (node (lf 3309861) (lf 9002893911361545863218) (lf 3309861) (lf 3309861))) (node (node (lf 103914386137229) (lf 1135026961187029016) (lf 103914386137229) (lf 103914386137229)) (node (lf 14698504331) (lf 860290892853379092) (lf 14698504331) (lf 14698504331)) (node (lf 16040911023) (lf 1062926485121990668) (lf 16040911023) (lf 16040911023)) (node (lf 3375457) (lf 8117513251714218213436) (lf 3375457) (lf 3375457))) (node (node (lf 1400875) (lf 837769590141796396) (lf 1400875) (lf 1400875)) (node (lf 51133264076869) (lf 1004406082405629994) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306077753) (lf 107756703236132) (lf 66528306077753) (lf 66528306077753)) (lf 10940022812)))) (node (node (node (node (lf 1335429) (lf 119857706909740) (lf 1335429) (lf 1335429)) (node (lf 59926403964941) (lf 1135017065582231596) (lf 59926403964941) (lf 59926403964941)) (node (lf 12618104419557713690646) (lf 105015306682418) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 16980599003) (lf 108856349229092) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537246859) (lf 702640712344371216) (lf 10537246859) (lf 10537246859)) (node (lf 138001394393267) (lf 131956025983066) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853149) (lf 111063493050442) (lf 14832853149) (lf 14832853149)) (node (lf 8658034801) (lf 111057654333478) (lf 8658034801) (lf 8658034801))) (node (node (lf 31337759301653) (lf 113254932512792) (lf 31337759301653) (lf 31337759301653)) (node (lf 1026930679425286276) (lf 1117024657037197396) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742795) (lf 8117333081340843999244) (lf 7315742795) (lf 7315742795)) (node (lf 3473723) (lf 972885277557686328) (lf 3473723) (lf 3473723))) (node (node (lf 1319055) (lf 131951865233436) (lf 1319055) (lf 1319055)) (node (lf 131405532717255) (lf 105014769303588) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 846758097833099284) (lf 16846332147) (lf 16846332147)) (node (lf 3342701) (lf 8117513256112264724548) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1155205) (lf 16644595832) (lf 1155205) (lf 1155205)) (node (lf 1071961176664260750) (lf 7084369475098456277038) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5973401673) (lf 12818645048) (lf 5973401673) (lf 5973401673)) (node (lf 114852675792889672121417788) (lf 891820483057057828) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1187857) (lf 783705505637187600) (lf 1187857) (lf 1187857)) (node (lf 35738221912093) (lf 9150512902146787754038) (lf 35738221912093) (lf 35738221912093)) (node (lf 942147) (lf 1098997069152944216) (lf 942147) (lf 942147)) (node (lf 3285391) (lf 7969840210036866383914) (lf 3285391) (lf 3285391))) (node (node (lf 14698127515) (lf 927841584031383576) (lf 14698127515) (lf 14698127515)) (node (lf 8486466157489704943750) (lf 122604942196748) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930661) (lf 7231970430594467725324) (lf 68727060930661) (lf 68727060930661)) (node (lf 3162439) (lf 1062964968028782648) (lf 3162439) (lf 3162439))) (node (node (lf 4362346521) (lf 8043681221830785957916) (lf 4362346521) (lf 4362346521)) (node (lf 925713) (lf 122610042732580) (lf 925713) (lf 925713)) (node (lf 13724936103172250566740) (lf 8707709960891962720276) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3441021) (lf 8707836089169320017990) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1187975) (lf 105564055699520) (lf 1187975) (lf 1187975)) (node (lf 133603213631667) (lf 117659958689846) (lf 133603213631667) (lf 133603213631667)) (node (lf 16644776150) (lf 1099000917242314812) (lf 16644776150) (lf 16644776150)) (node (lf 9445872513900345131228) (lf 1062964968028782628) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12013707411) (lf 7600923328666862616592) (lf 12013707411) (lf 12013707411)) (node (lf 532543) (lf 9150512907644345892928) (lf 532543) (lf 532543)) (node (lf 1876069) (lf 6936642381429482881036) (lf 1876069) (lf 1876069)) (node (lf 3391773) (lf 9003001993354556440618) (lf 3391773) (lf 3391773))) (node (node (lf 86322065875085) (lf 1080977167783411736) (lf 86322065875085) (lf 86322065875085)) (node (lf 118760746303684) (lf 1062954524816015372) (lf 118760746303684) (lf 118760746303684)) (node (lf 1135039063399416036) (lf 891789699013197836) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3424597) (lf 9002893916859104002108) (lf 3424597) (lf 3424597))) (node (node (lf 1315075282931302404) (lf 864786790262095916) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1089990970752647314) (lf 108864469516326) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130791) (lf 8117540251321749930004) (lf 16712130791) (lf 16712130791)) (node (lf 837759150552727568) (lf 1062968266563846232) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 13624254603) (lf 1135026963804553306) (lf 13624254603) (lf 13624254603)) (node (lf 135252682399922) (lf 113263120072776) (lf 135252682399922) (lf 135252682399922)) (node (lf 8191345281055680184474) (lf 1098986074036666436) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2056439) (lf 107756703383590) (lf 2056439) (lf 2056439))) (node (node (lf 85771907383428) (lf 1134986279256752144) (lf 85771907383428) (lf 85771907383428)) (node (lf 565315) (lf 963883575726997582) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 972854491231846412) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 9002983983354093436978) (lf 3162411) (lf 3162411))) (node (node (lf 6936696433977169445004) (lf 819740897712635932) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13624713357) (lf 891817739512496148) (lf 13624713357) (lf 13624713357)) (node (lf 62129856946281) (lf 846758097832935444) (lf 62129856946281) (lf 62129856946281)) (node (lf 3514795) (lf 8117540273311982485564) (lf 3514795) (lf 3514795))) (node (node (lf 32438747488267) (lf 1116992771199516716) (lf 32438747488267) (lf 32438747488267)) (node (lf 48933972254741) (lf 1004418177033715754) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955258445950812216) (lf 93462246801444) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 927831143905607708))))) (node (node (node (node (node (lf 155653) (lf 1134996726765027356) (lf 155653) (lf 155653)) (node (lf 129204361715851) (lf 900825483422728236) (lf 129204361715851) (lf 129204361715851)) (node (lf 64327135043605) (lf 1062972119015325738) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284696) (lf 990885382684229668) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 7453250302387237781643) (lf 864770297587499024) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 66524279136281) (lf 13825114190) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869909) (lf 1004421477447696454) (lf 6241869909) (lf 6241869909)) (node (lf 2023647) (lf 882808885621522470) (lf 2023647) (lf 2023647))) (node (node (lf 10470203524) (lf 819740897712504856) (lf 10470203524) (lf 10470203524)) (node (lf 1630403) (lf 8855401038958056620110) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 765688905285812236) (lf 16577781959) (lf 16577781959)) (node (lf 3408175) (lf 891816085010481208) (lf 3408175) (lf 3408175))) (node (node (lf 8117414157133615890572) (lf 963856087935975452) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14832672909) (lf 972882532805312532) (lf 14832672909) (lf 14832672909)) (node (lf 13577380161132323242088) (lf 990873288056274964) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3260771) (lf 8707854098070271393852) (lf 3260771) (lf 3260771)))) (node (node (node (lf 1335435) (lf 12215148598) (lf 1335435) (lf 1335435)) (node (lf 11068532865973856059428) (lf 117653516222508) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 118211661586583) (lf 1099000916571226162) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846250171) (lf 129749620293668) (lf 16846250171) (lf 16846250171))) (node (node (lf 1171471) (lf 9297861653864642740240) (lf 1171471) (lf 1171471)) (node (lf 9224227824150620029098) (lf 138555109113976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1827031) (lf 1004421478253002834) (lf 1827031) (lf 1827031)) (node (lf 1056833) (lf 882798990016839722) (lf 1056833) (lf 1056833))) (node (node (lf 10330573028832560988180) (lf 1116988373152940056) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 118211393167559) (lf 14966128703) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846266603) (lf 9002812825677532119052) (lf 16846266603) (lf 16846266603)) (node (lf 3375425) (lf 972886377069330488) (lf 3375425) (lf 3375425))) (node (node (lf 1564827) (lf 9150404801462079504412) (lf 1564827) (lf 1564827)) (node (lf 999912930287337614) (lf 14965735460) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315731) (lf 972858889278521364) (lf 16846315731) (lf 16846315731)) (node (lf 3309941) (lf 972885278631592004) (lf 3309941) (lf 3309941)))) (node (node (node (lf 13221666949) (lf 864793393975787578) (lf 13221666949) (lf 13221666949)) (node (lf 1974465) (lf 900815588623450158) (lf 1974465) (lf 1974465)) (node (lf 5973385289) (lf 909832140706365500) (lf 5973385289) (lf 5973385289)) (node (lf 139105067180221) (lf 107759119400996) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1187981) (lf 113259361976336) (lf 1187981) (lf 1187981)) (node (lf 106115557187741) (lf 864793388674187322) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990885) (lf 1062972122370768988) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 7305793452179133595690) (lf 3244301) (lf 3244301))) (node (node (lf 14698373275) (lf 963875879145439256) (lf 14698373275) (lf 14698373275)) (node (lf 5973286983) (lf 1004411577950584844) (lf 5973286983) (lf 5973286983)) (node (lf 13429734148749317144620) (lf 8117414146134136815628) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3342663) (lf 1098997064119550008) (lf 3342663) (lf 3342663))) (node (node (lf 10805813393) (lf 7896134290838605381660) (lf 10805813393) (lf 10805813393)) (node (lf 63228026216531) (lf 129755190755364) (lf 63228026216531) (lf 63228026216531)) (node (lf 138555110105330) (lf 882786897804951572) (lf 138555110105330) (lf 138555110105330)) (node (lf 3441023) (lf 8117540285406610391122) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1646737) (lf 927851485340483656) (lf 1646737) (lf 1646737)) (node (lf 1089973376418857106) (lf 131953878499386) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133398278219) (lf 945863686705791044) (lf 51133398278219) (lf 51133398278219)) (node (lf 9445872510601273245884) (lf 1098997064119549988) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14161240211) (lf 8855337954478412857360) (lf 14161240211) (lf 14161240211)) (node (lf 1564859) (lf 8043708267617806041160) (lf 1564859) (lf 1564859)) (node (lf 7852630117) (lf 7969660049559096819724) (lf 7852630117) (lf 7852630117)) (node (lf 3473695) (lf 1062947375842525234) (lf 3473695) (lf 3473695))) (node (node (lf 121508719730843) (lf 136347495596056) (lf 121508719730843) (lf 121508719730843)) (node (lf 12175328513094792527882) (lf 122605478903828) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 945832894541742092) (lf 16175194347) (lf 16175194347)) (node (lf 3490135) (lf 7748542341442337062972) (lf 3490135) (lf 3490135))) (node (node (lf 30239724199943) (lf 13825065004) (lf 30239724199943) (lf 30239724199943)) (node (lf 48933972369429) (lf 122610311200806) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781975) (lf 9003001981259928535060) (lf 16577781975) (lf 16577781975)) (node (lf 10939105304) (lf 1099008059235991656) (lf 10939105304) (lf 10939105304))))) (node (node (node (node (lf 155655) (lf 102265520603180) (lf 155655) (lf 155655)) (node (lf 1053944578863022218) (lf 1135012667535654956) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1761367) (lf 860290894866645042) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 891810587452260388) (lf 2056315) (lf 2056315))) (node (node (lf 9887580933094851559428) (lf 963849490866044944) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1531963) (lf 138552290541646) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 122608834904134) (lf 51133398294557) (lf 51133398294557)) (node (lf 1827007) (lf 990895278289027110) (lf 1827007) (lf 1827007))) (node (node (lf 5838921751) (lf 1116978477548142616) (lf 5838921751) (lf 5838921751)) (node (lf 11953940565910847266882) (lf 9298239990318203011150) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 108807751488355205487820872) (lf 1062926485121449996) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3195187) (lf 990895278289027128) (lf 3195187) (lf 3195187))) (node (node (lf 221207) (lf 1134992876326191132) (lf 221207) (lf 221207)) (node (lf 120959836651660) (lf 105013293416468) (lf 120959836651660) (lf 120959836651660)) (node (lf 1990771) (lf 81367618863124) (lf 1990771) (lf 1990771)) (node (lf 3211625) (lf 9003074060844199149628) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1089541) (lf 13423370312) (lf 1089541) (lf 1089541)) (node (lf 61026049810471) (lf 1117010363385823276) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061571222) (lf 122608700391480) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727329366109) (lf 909830483788398628) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892722831) (lf 900799095143497744) (lf 13892722831) (lf 13892722831)) (node (lf 1548349) (lf 7379562420672666271798) (lf 1548349) (lf 1548349)) (node (lf 1585337443753328672) (lf 1062972121699680338) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 17249018097) (lf 990885382684344362) (lf 17249018097) (lf 17249018097))) (node (node (lf 3959660571) (lf 13825064984) (lf 3959660571) (lf 3959660571)) (node (lf 118210990497927) (lf 122604942032908) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040943787) (lf 909804095509299212) (lf 16040943787) (lf 16040943787)) (node (lf 3547567) (lf 1098987168514752568) (lf 3547567) (lf 3547567))) (node (node (lf 1826967) (lf 8855274910680699322396) (lf 1826967) (lf 1826967)) (node (lf 647241) (lf 122608700391460) (lf 647241) (lf 647241)) (node (lf 2007157) (lf 1098959680723943444) (lf 2007157) (lf 2007157)) (node (lf 3449251) (lf 8707854102468317904964) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4764917767) (lf 963872585778118714) (lf 4764917767) (lf 4764917767)) (node (lf 32439284424723) (lf 1080959575597416494) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526426865689) (lf 990896933999181884) (lf 66526426865689) (lf 66526426865689)) (node (lf 141304224653533) (lf 108858631045156) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3422724115) (lf 131951059927056) (lf 3422724115) (lf 3422724115)) (node (lf 105565801365660) (lf 981886979388637242) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990887) (lf 129757338239080) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 891806191687614506) (lf 3277077) (lf 3277077))) (node (node (lf 33537050976269) (lf 963880277192015896) (lf 33537050976269) (lf 33537050976269)) (node (lf 7047028805) (lf 1004418175020449804) (lf 7047028805) (lf 7047028805)) (node (lf 139104396091627) (lf 7305793435686459179020) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293515) (lf 129749620686904) (lf 3293515) (lf 3293515))) (node (node (lf 1335331) (lf 1080949679992766492) (lf 1335331) (lf 1335331)) (node (lf 102158438020456222074355730) (lf 122606955348006) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 9002902902068126203924) (lf 2023543) (lf 2023543)) (node (lf 119857706909763) (lf 9003002015344788996178) (lf 119857706909763) (lf 119857706909763)))) (node (node (node (lf 2885787659) (lf 981894680869027912) (lf 2885787659) (lf 2885787659)) (node (lf 31339772796951) (lf 113262583201856) (lf 31339772796951) (lf 31339772796951)) (node (lf 12765696388745191374874) (lf 990899682979577924) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1007727) (lf 129749620686884) (lf 1007727) (lf 1007727))) (node (node (lf 46731190542357) (lf 8855364976076177129488) (lf 46731190542357) (lf 46731190542357)) (node (lf 11806208975238779568160) (lf 981894675970031688) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852564517) (lf 76968364376076) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 8117414167024857743410) (lf 3195173) (lf 3195173))) (node (node (lf 103914654638221) (lf 1117010363385823256) (lf 103914654638221) (lf 103914654638221)) (node (lf 15772278987) (lf 860285395295158292) (lf 15772278987) (lf 15772278987)) (node (lf 16040943823) (lf 9002983962463372509196) (lf 16040943823) (lf 16040943823)) (node (lf 3490139) (lf 8707773033276978577468) (lf 3490139) (lf 3490139))) (node (node (lf 10847144912193109418018) (lf 16107044908) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 64327135158341) (lf 860285396771553322) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393833) (lf 93461307244580) (lf 66528440393833) (lf 66528440393833)) (lf 117660831105048)))) (node (node (node (node (lf 1106053) (lf 113260637044780) (lf 1106053) (lf 1106053)) (node (lf 59926403964965) (lf 981894675969933356) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104419557713788998) (lf 972882534818578482) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8255135803) (lf 1098976173398310948) (lf 8255135803) (lf 8255135803))) (node (node (lf 9887652997286160605188) (lf 85771570872336) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 94905178124558541550600218) (lf 16912449620) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369885) (lf 972888583004946506) (lf 8389369885) (lf 8389369885)) (node (lf 8658067569) (lf 972885277557686310) (lf 8658067569) (lf 8658067569))) (node (node (lf 14429642887) (lf 102258474057752) (lf 14429642887) (lf 14429642887)) (node (lf 11953940565910645915652) (lf 1080983764853276756) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044872) (lf 7231889365801174908940) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3277113) (lf 891820483057057848) (lf 3277113) (lf 3277113))) (node (node (lf 10551816850932691550222) (lf 105563585773596) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 129757137633420) (lf 1099000914557960212) (lf 129757137633420) (lf 129757137633420)) (node (lf 8255332403) (lf 6936741465019331723284) (lf 8255332403) (lf 8255332403)) (node (lf 3178861) (lf 7969903274725300846660) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2483200005) (lf 16107462768) (lf 2483200005) (lf 2483200005)) (node (lf 16040452267) (lf 131953073193006) (lf 16040452267) (lf 16040452267)) (node (lf 5973401685) (lf 122610042732600) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658419804) (lf 103361072824356) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13892706439) (lf 1116971880478507024) (lf 13892706439) (lf 13892706439)) (node (lf 33539064438813) (lf 9150485880549023481910) (lf 33539064438813) (lf 33539064438813)) (node (lf 876647) (lf 122610042863704) (lf 876647) (lf 876647)) (node (lf 3187075) (lf 7305757423382114566186) (lf 3187075) (lf 3187075))) (node (node (lf 10537361555) (lf 16107044888) (lf 10537361555) (lf 10537361555)) (node (lf 7896134315035445444742) (lf 860285394758287372) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9224444023324234301610) (lf 76972793724940) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260741) (lf 1062960569982206008) (lf 3260741) (lf 3260741))) (node (node (lf 2214830097) (lf 8855301932278463594524) (lf 2214830097) (lf 2214830097)) (node (lf 925769) (lf 115461539381284) (lf 925769) (lf 925769)) (node (lf 13724936103172250681428) (lf 7969840197942238478356) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3375485) (lf 9003074065242245660740) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1630343) (lf 1135009371618508858) (lf 1630343) (lf 1630343)) (node (lf 11289920813158002606098) (lf 105565330604086) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526426767385) (lf 1062954528037240892) (lf 66526426767385) (lf 66526426767385)) (node (lf 139104664527037) (lf 972892974139195428) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5570453523) (lf 819734302656217104) (lf 5570453523) (lf 5570453523)) (node (lf 138551150198940) (lf 8855337980866691924032) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990851) (lf 1099008066416705644) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 8707836073776157229098) (lf 3424537) (lf 3424537))) (node (node (lf 85837127537679366701088780) (lf 113255335444504) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13490512069) (lf 1004423672578670604) (lf 13490512069) (lf 13490512069)) (node (lf 16175177957) (lf 8707745985290935238668) (lf 16175177957) (lf 16175177957)) (node (lf 3227987) (lf 7969876248729490063420) (lf 3227987) (lf 3227987))) (node (node (lf 417827) (lf 9298140883638609985564) (lf 417827) (lf 417827)) (node (lf 1089990970954113218) (lf 122608163455014) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147447) (lf 8117513229723985657876) (lf 8121147447) (lf 8121147447)) (node (lf 10939924496) (lf 990910672257384536) (lf 10939924496) (lf 10939924496)))) (node (node (node (lf 9597722763) (lf 119857706909780) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407757334) (lf 131954281152576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 1062957277017636932) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105583) (lf 1062942977795899430) (lf 2105583) (lf 2105583))) (node (node (lf 10182981044251920580612) (lf 981863889644453904) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12953559201) (lf 8855419050058031251528) (lf 12953559201) (lf 12953559201)) (node (lf 16443547845) (lf 882782497342259212) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 9002902918560800620594) (lf 3326245) (lf 3326245))) (node (node (lf 121506572181645) (lf 1117024657037197336) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634058124478159274122) (lf 1004406080929234964) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040714415) (lf 1098955282677825548) (lf 16040714415) (lf 16040714415)) (node (lf 3408225) (lf 945859282820808764) (lf 3408225) (lf 3408225))) (node (node (lf 32438747504683) (lf 864791188308672556) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327672078421) (lf 882810541734133802) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528305946681) (lf 108856349081636) (lf 66528305946681) (lf 66528305946681)) (lf 837759151358033948)))) (node (node (node (node (lf 1138823) (lf 131952334995500) (lf 1138823) (lf 1138823)) (node (lf 33538124849165) (lf 113255335444524) (lf 33538124849165) (lf 33538124849165)) (node (lf 119311441748167) (lf 122607492726834) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980598971) (lf 111055640920100) (lf 16980598971) (lf 16980598971))) (node (node (lf 86321394720901) (lf 7895909104260166680592) (lf 86321394720901) (lf 86321394720901)) (node (lf 103916399583387) (lf 136354072559706) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 122609103339594) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056889) (lf 1099008059235991590) (lf 1056889) (lf 1056889))) (node (node (lf 48929945346069) (lf 5637505048) (lf 48929945346069) (lf 48929945346069)) (node (lf 1630279) (lf 1135039055815114836) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 765688909446594572) (lf 7315742763) (lf 7315742763)) (node (lf 3506491) (lf 990899676335603768) (lf 3506491) (lf 3506491))) (node (node (lf 1564833) (lf 136349911810076) (lf 1564833) (lf 1564833)) (node (lf 113813078204559) (lf 122606955348004) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662547) (lf 882786895388934164) (lf 16443662547) (lf 16443662547)) (node (lf 3285391) (lf 945863680867319876) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1220741) (lf 16912769148) (lf 1220741) (lf 1220741)) (node (lf 1581231) (lf 819750795330633774) (lf 1581231) (lf 1581231)) (node (lf 8120901719) (lf 129755190755384) (lf 8120901719) (lf 8120901719)) (node (lf 139105067245805) (lf 909834881834975268) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1140973581) (lf 100065222246416) (lf 1140973581) (lf 1140973581)) (node (lf 68723839311917) (lf 963870381587464246) (lf 68723839311917) (lf 68723839311917)) (node (lf 942115) (lf 1099000919121363032) (lf 942115) (lf 942115)) (node (lf 3293443) (lf 8117414162626811232298) (lf 3293443) (lf 3293443))) (node (node (lf 12550627475) (lf 100061195714584) (lf 12550627475) (lf 12550627475)) (node (lf 1646665) (lf 860290892316508172) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 7305757406889440149516) (lf 68727060930605) (lf 68727060930605)) (node (lf 3211591) (lf 1098993765584617528) (lf 3211591) (lf 3211591))) (node (node (lf 270361) (lf 8855337961075482624028) (lf 270361) (lf 270361)) (node (lf 1513271052682723344) (lf 120959097602084) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 139104933028083) (lf 9002857866071852417044) (lf 139104933028083) (lf 139104933028083)) (node (lf 3506557) (lf 9003074066341757288518) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13490069639) (lf 963875884313002048) (lf 13490069639) (lf 13490069639)) (node (lf 133602945163411) (lf 131953610063926) (lf 133602945163411) (lf 133602945163411)) (node (lf 136354006221000) (lf 891820491177246788) (lf 136354006221000) (lf 136354006221000)) (node (lf 9445872513900345131196) (lf 1098993765584617508) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161191059) (lf 864770298930003984) (lf 14161191059) (lf 14161191059)) (node (lf 516155) (lf 1135012667535818816) (lf 516155) (lf 516155)) (node (lf 7315726437) (lf 7231790286609372577804) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 1062942977796407338) (lf 3490077) (lf 3490077))) (node (node (lf 103914386186389) (lf 1117005965339246616) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663051) (lf 1062972117002059788) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 8707754992490189996044) (lf 1957999) (lf 1957999)) (node (lf 3490133) (lf 7748524327043827548220) (lf 3490133) (lf 3490133))) (node (node (lf 1315106069726666786) (lf 12214255660) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 8929206034056095482002) (lf 122608834625574) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 972858890352525332) (lf 16712130775) (lf 16712130775)) (node (lf 864780748316999696) (lf 9003074076237361938520) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 11476787339) (lf 1135039058432458864) (lf 11476787339) (lf 11476787339)) (node (lf 1107989974220161174) (lf 13422461000) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029675162) (lf 1099000917779185732) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056431) (lf 118753161838630) (lf 2056431) (lf 2056431))) (node (node (lf 85771907383428) (lf 9298140877041540218896) (lf 85771907383428) (lf 85771907383428)) (node (lf 581699) (lf 981897974504915022) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 990868890009763852) (lf 7449927719) (lf 7449927719)) (node (lf 3244331) (lf 1062947375842918450) (lf 3244331) (lf 3244331))) (node (node (lf 8117288054694580748428) (lf 864776894657429532) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15906611403) (lf 1004411578487455764) (lf 15906611403) (lf 15906611403)) (node (lf 7584211053) (lf 882786895388770324) (lf 7584211053) (lf 7584211053)) (node (lf 3539297) (lf 972880880585080892) (lf 3539297) (lf 3539297))) (node (node (lf 58827831894059) (lf 864793387331960876) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327403610133) (lf 972882534281707562) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775554777) (lf 846770192460890148) (lf 136905775554777) (lf 136905775554777)) (lf 963859940924637212))))) (node (node (node (node (node (lf 286725) (lf 1335340) (lf 286725) (lf 286725)) (node (lf 837765199679471754) (lf 927847081589604396) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102762974726248130400632900) (lf 1098983323848310826) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905708437720) (lf 93465468026916) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1155085) (lf 900799095143333904) (lf 1155085) (lf 1155085)) (node (lf 66524816023577) (lf 119860592590926) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389369947) (lf 990900782491205702) (lf 8389369947) (lf 8389369947)) (node (lf 2023615) (lf 891816085010481190) (lf 2023615) (lf 2023615))) (node (node (lf 1237015) (lf 864776894657298456) (lf 1237015) (lf 1237015)) (node (lf 1663171) (lf 8855419053356566134862) (lf 1663171) (lf 1663171)) (node (lf 135255904018630) (lf 76969572352012) (lf 135255904018630) (lf 135255904018630)) (node (lf 3457327) (lf 909830483788398648) (lf 3457327) (lf 3457327))) (node (node (lf 270363) (lf 981870486713892892) (lf 270363) (lf 270363)) (node (lf 15906414733) (lf 1004421474092253204) (lf 15906414733) (lf 15906414733)) (node (lf 16175194349) (lf 81370840072212) (lf 16175194349) (lf 16175194349)) (node (lf 3309923) (lf 9003002003250161090620) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1597579) (lf 12483584058) (lf 1597579) (lf 1597579)) (node (lf 11068532865973856059404) (lf 119852807913516) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 135804116066455) (lf 105015977410616) (lf 135804116066455) (lf 135804116066455)) (node (lf 16846119099) (lf 134148203675684) (lf 16846119099) (lf 16846119099))) (node (node (lf 3154255887) (lf 9664036880) (lf 3154255887) (lf 3154255887)) (node (lf 9224227824150620029082) (lf 7084387493895012302902) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827023) (lf 1004423677276291154) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 891806189405798442) (lf 17249050873) (lf 17249050873))) (node (node (lf 10330573028833030774806) (lf 12214255640) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 127007486189767) (lf 860268902083624972) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726091) (lf 846753699786588172) (lf 15906726091) (lf 15906726091)) (node (lf 3408193) (lf 990900775847247928) (lf 3408193) (lf 3408193))) (node (node (lf 1826971) (lf 7084387479601361141788) (lf 1826971) (lf 1826971)) (node (lf 1071978770998050958) (lf 105015977410596) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315699) (lf 990873288056438804) (lf 16846315699) (lf 16846315699)) (node (lf 3252619) (lf 8707836088069808390212) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 900822190994817082) (lf 1105927) (lf 1105927)) (node (lf 1974417) (lf 927837186387722286) (lf 1974417) (lf 1974417)) (node (lf 8120901717) (lf 945860937725395004) (lf 8120901717) (lf 8120901717)) (node (lf 139105067049149) (lf 1062957271447273508) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10805715085) (lf 9664364560) (lf 10805715085) (lf 10805715085)) (node (lf 139101174472891) (lf 8043645209526441345082) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876163) (lf 1098999268176199772) (lf 1876163) (lf 1876163)) (node (lf 3260685) (lf 7969876238833885413418) (lf 3260685) (lf 3260685))) (node (node (lf 8043618171440365453450) (lf 1080969471201902616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 7047028807) (lf 909832137485139980) (lf 7047028807) (lf 7047028807)) (node (lf 13429788193594314407980) (lf 846753702739410956) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3162443) (lf 120953259130936) (lf 3162443) (lf 3162443))) (node (node (lf 12953329821) (lf 8043708243428550230044) (lf 12953329821) (lf 12953329821)) (node (lf 102158438020456222141603906) (lf 129757338239012) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 136355885498596) (lf 8707745989688981749780) (lf 136355885498596) (lf 136355885498596)) (node (lf 3506559) (lf 8707836095766389784658) (lf 3506559) (lf 3506559)))) (node (node (node (lf 109960827551876) (lf 109962102210632) (lf 109960827551876) (lf 109960827551876)) (node (lf 8929061901273685835922) (lf 136351925076026) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626206978123) (lf 1004418178778546244) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056891) (lf 120953259130916) (lf 1056891) (lf 1056891))) (node (node (lf 14161436819) (lf 9150485859658302554128) (lf 14161436819) (lf 14161436819)) (node (lf 1564855) (lf 8855365006862502707272) (lf 1564855) (lf 1564855)) (node (lf 7315693637) (lf 8117234002149041668108) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 1098976173398360114) (lf 3490079) (lf 3490079))) (node (node (lf 88521223348365) (lf 138546787287064) (lf 88521223348365) (lf 88521223348365)) (node (lf 12175328519691862294538) (lf 122605478920212) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194343) (lf 8117540246923703418892) (lf 16175194343) (lf 16175194343)) (node (lf 3359067) (lf 7969903270327254335548) (lf 3359067) (lf 3359067))) (node (node (lf 56628540203047) (lf 688172) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132995625029) (lf 12818645030) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 1062930883168501780) (lf 16577781943) (lf 16577781943)) (lf 13086588952)))) (node (node (node (node (lf 548871) (lf 105564055535660) (lf 548871) (lf 548871)) (node (lf 8633913991695749628042) (lf 927851479636181036) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48934106587207) (lf 882810542271004722) (lf 48934106587207) (lf 48934106587207)) (node (lf 8389615707) (lf 945853783786012708) (lf 8389615707) (lf 8389615707))) (node (node (lf 9887652990688889487364) (lf 1080943082922508304) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33539064487979) (lf 14630469716) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 1062972120894373958) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445859000902036996286) (lf 1062952873400696870) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12282159251) (lf 95660598984728) (lf 12282159251) (lf 12282159251)) (node (lf 11953868501719538221060) (lf 981902372551442516) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13282196226605860044900) (lf 6567806579146423091212) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227955) (lf 103361072824376) (lf 3227955) (lf 3227955))) (node (node (lf 221199) (lf 6715398554930970476572) (lf 221199) (lf 221199)) (node (lf 129755929673868) (lf 122605479460884) (lf 129755929673868) (lf 129755929673868)) (node (lf 7852679251) (lf 846758097832951828) (lf 7852679251) (lf 7852679251)) (node (lf 3228009) (lf 7969885260326791331908) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1409392645) (lf 13825761358) (lf 1409392645) (lf 1409392645)) (node (lf 11142328850567594852390) (lf 1117012562409111596) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9076798002144061472918) (lf 111063492804664) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366077) (lf 945859281344233508) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 11745222795) (lf 927820693310373904) (lf 11745222795) (lf 11745222795)) (node (lf 35738222026797) (lf 7600923349557583544374) (lf 35738222026797) (lf 35738222026797)) (node (lf 843877) (lf 1099000918718709842) (lf 843877) (lf 843877)) (node (lf 17249018049) (lf 93465468141610) (lf 17249018049) (lf 17249018049))) (node (node (lf 6107144219) (lf 688152) (lf 6107144219) (lf 6107144219)) (node (lf 127008023109831) (lf 122604942049292) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 945832893065134092) (lf 16846250187) (lf 16846250187)) (node (lf 3178821) (lf 972888576092618808) (lf 3178821) (lf 3178821))) (node (node (lf 1564815) (lf 9297996768450533867548) (lf 1564815) (lf 1564815)) (node (lf 925775) (lf 122608834625572) (lf 925775) (lf 925775)) (node (lf 66528306159701) (lf 7231970434992514236436) (lf 66528306159701) (lf 66528306159701)) (node (lf 3506553) (lf 9003002007648207601732) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4765048839) (lf 981886984287633466) (lf 4765048839) (lf 4765048839)) (node (lf 63225878470707) (lf 1116988373153251374) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120901705) (lf 1004423675799896124) (lf 8120901705) (lf 8120901705)) (node (lf 141304224653501) (lf 1062958370958917668) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5570207763) (lf 136349106503696) (lf 5570207763) (lf 5570207763)) (node (lf 138551351550138) (lf 1135009369000935482) (lf 138551351550138) (lf 138551351550138)) (node (lf 1892515) (lf 134153237332072) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 8707755008982864412714) (lf 3293461) (lf 3293461))) (node (node (lf 51129237020685) (lf 1080973869248479256) (lf 51129237020685) (lf 51129237020685)) (node (lf 57730333745221) (lf 972882532268441612) (lf 57730333745221) (lf 57730333745221)) (node (lf 16175177963) (lf 7969876222341210996748) (lf 16175177963) (lf 16175177963)) (node (lf 3342667) (lf 134148204068920) (lf 3342667) (lf 3342667))) (node (node (lf 303139) (lf 1116978477548601372) (lf 303139) (lf 303139)) (node (lf 120410953375891) (lf 122607492284454) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147507) (lf 909808495569223700) (lf 8121147507) (lf 8121147507)) (node (lf 734172510832263184) (lf 1062964968028962898) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 5033271307) (lf 113260637093966) (lf 5033271307) (lf 5033271307)) (node (lf 30239992635415) (lf 12885590080) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696388745191309338) (lf 1004423676336767044) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14093889000144529899582) (lf 134148204068900) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 46731190509573) (lf 9150512881256066826256) (lf 46731190509573) (lf 46731190509573)) (node (lf 96718788228421268288241696) (lf 1117002666804412488) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6778560549) (lf 765688905285795852) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 8707709977384637136946) (lf 3227941) (lf 3227941))) (node (node (lf 121506840682637) (lf 1135024762163740696) (lf 121506840682637) (lf 121506840682637)) (node (lf 13893197963) (lf 1004400583371014164) (lf 13893197963) (lf 13893197963)) (node (lf 16040943791) (lf 990868890815528972) (lf 16040943791) (lf 16040943791)) (node (lf 3539291) (lf 9002920938456868274236) (lf 3539291) (lf 3539291))) (node (node (lf 10847144907794593103878) (lf 16643981356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 46734814781461) (lf 105014769418282) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926621122665) (lf 3758407716) (lf 70926621122665) (lf 70926621122665)) (lf 136350381572120)))) (node (node (node (node (lf 1138821) (lf 10939433004) (lf 1138821) (lf 1138821)) (node (lf 33538124898317) (lf 1080973869248479276) (lf 33538124898317) (lf 33538124898317)) (node (lf 12617969311018801217558) (lf 990896933328093234) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 16980599027) (lf 103358120001572) (lf 16980599027) (lf 16980599027))) (node (node (lf 86321394720907) (lf 6862891436130552741904) (lf 86321394720907) (lf 86321394720907)) (node (lf 103916399648939) (lf 131955757547606) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725718556701) (lf 1004421477716131914) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056893) (lf 107759119400998) (lf 1056893) (lf 1056893))) (node (node (lf 14429905047) (lf 105557411594264) (lf 14429905047) (lf 14429905047)) (node (lf 15369576645) (lf 1117012562409111636) (lf 15369576645) (lf 15369576645)) (node (lf 13282196226605860028488) (lf 7305676342096147333132) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3359035) (lf 909834881834975288) (lf 3359035) (lf 3359035))) (node (node (lf 1319067) (lf 109961632350236) (lf 1319067) (lf 1319067)) (node (lf 1695823) (lf 12818104356) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 765693307493105684) (lf 7718199347) (lf 7718199347)) (node (lf 3195245) (lf 909834883848290372) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4630683653) (lf 16107724912) (lf 4630683653) (lf 4630683653)) (node (lf 16040452239) (lf 136351119769646) (lf 16040452239) (lf 16040452239)) (node (lf 66526426882133) (lf 120959097602104) (lf 66526426882133) (lf 66526426882133)) (node (lf 114852675792889672658419772) (lf 1062952873400696868) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 13892968591) (lf 1134986279256424464) (lf 13892968591) (lf 13892968591)) (node (lf 68723570860077) (lf 9298059833138968330294) (lf 68723570860077) (lf 68723570860077)) (node (lf 942183) (lf 1062968272133914712) (lf 942183) (lf 942183)) (node (lf 3219847) (lf 7453331375972059414570) (lf 3219847) (lf 3219847))) (node (node (lf 10537361547) (lf 16643981336) (lf 10537361547) (lf 10537361547)) (node (lf 8486430125394151096454) (lf 1004400582834143244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 1062926485121597452) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 1098989367538040888) (lf 3293509) (lf 3293509))) (node (node (lf 4362346525) (lf 9150449837458353291292) (lf 4362346525) (lf 4362346525)) (node (lf 598033) (lf 122609640030244) (lf 598033) (lf 598033)) (node (lf 13724918087124272316500) (lf 8117414150532183326740) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3391869) (lf 8117540278809540624454) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13355835527) (lf 900825489529700416) (lf 13355835527) (lf 13355835527)) (node (lf 11289920815357025861650) (lf 109963377180726) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 136903762043081) (lf 1062972120223285308) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664395965) (lf 990907372917112868) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10134659219) (lf 9150404794865009737744) (lf 10134659219) (lf 10134659219)) (node (lf 138551351550108) (lf 9150485886046581620800) (lf 138551351550108) (lf 138551351550108)) (node (lf 1990819) (lf 666609713080860684) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 990885383489945642) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280084) (lf 963883575726948376) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14564270279) (lf 105012756545548) (lf 14564270279) (lf 14564270279)) (node (lf 16980517101) (lf 9002893890470824935436) (lf 16980517101) (lf 16980517101)) (node (lf 3277139) (lf 8117450201319434911804) (lf 3277139) (lf 3277139))) (node (node (lf 1400995) (lf 9298239962830412316700) (lf 1400995) (lf 1400995)) (node (lf 981902380672499858) (lf 107764957872166) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 8707809040083765051412) (lf 7986667575) (lf 7986667575)) (node (lf 9664225296) (lf 8707854113463434182744) (lf 9664225296) (lf 9664225296)))) (node (node (node (lf 10403029131) (lf 1117010366271782998) (lf 10403029131) (lf 10403029131)) (node (lf 135801968418967) (lf 136352327729216) (lf 135801968418967) (lf 135801968418967)) (node (lf 120410684874907) (lf 1062972120760156228) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105567) (lf 1098976173398310950) (lf 2105567) (lf 2105567))) (node (node (lf 10182981046450943836164) (lf 1080943082922999824) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 17248559293) (lf 9150666034429723279432) (lf 17248559293) (lf 17248559293)) (node (lf 134156258156740) (lf 891789696731217932) (lf 134156258156740) (lf 134156258156740)) (node (lf 3162407) (lf 909824988243640370) (lf 3162407) (lf 3162407))) (node (node (lf 121508719730837) (lf 1135043453861691416) (lf 121508719730837) (lf 121508719730837)) (node (lf 14832722117) (lf 882810540257738772) (lf 14832722117) (lf 14832722117)) (node (lf 8855513644349823500462) (lf 9003074034455920082956) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3440993) (lf 8707809062073997606972) (lf 3440993) (lf 3440993))) (node (node (lf 25841543503883) (lf 900819985864507436) (lf 25841543503883) (lf 25841543503883)) (node (lf 51133264076821) (lf 1004410480452206634) (lf 51133264076821) (lf 51133264076821)) (node (lf 66527500640313) (lf 115454224154660) (lf 66527500640313) (lf 66527500640313)) (lf 864780749122306076)))) (node (node (node (node (lf 1204359) (lf 136350381572140) (lf 1204359) (lf 1204359)) (node (lf 59927477723173) (lf 1080977167783411756) (lf 59927477723173) (lf 59927477723173)) (node (lf 119311441748119) (lf 1062954527366152242) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846315739) (lf 118753161838628) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537279629) (lf 8043483056850111528976) (lf 10537279629) (lf 10537279629)) (node (lf 138001394393259) (lf 138553095848026) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353181) (lf 1062972121162809418) (lf 16980353181) (lf 16980353181)) (node (lf 8658034753) (lf 6936777505910978658346) (lf 8658034753) (lf 8658034753))) (node (node (lf 31338296188949) (lf 117653515894808) (lf 31338296188949) (lf 31338296188949)) (node (lf 98531217821735768226848834) (lf 9150666042126304673878) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449960523) (lf 8707628891700623392780) (lf 7449960523) (lf 7449960523)) (node (lf 3522875) (lf 107759119401016) (lf 3522875) (lf 3522875))) (node (node (lf 1826977) (lf 138548935098396) (lf 1826977) (lf 1826977)) (node (lf 131405532717199) (lf 105015306240036) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443662515) (lf 891794094777892884) (lf 16443662515) (lf 16443662515)) (node (lf 3482023) (lf 8707809066472044118084) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1613957) (lf 864791194952532022) (lf 1613957) (lf 1613957)) (node (lf 1433745) (lf 8043600166933097791534) (lf 1433745) (lf 1433745)) (node (lf 5973401625) (lf 129757338239032) (lf 5973401625) (lf 5973401625)) (node (lf 139105067245789) (lf 945863679390810148) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 9731956877) (lf 102264245534736) (lf 9731956877) (lf 9731956877)) (node (lf 68723839311901) (lf 1080963973643927606) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 120959097700444) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 846770195413827626) (lf 3318163) (lf 3318163))) (node (node (lf 14698111123) (lf 1080963973643681816) (lf 14698111123) (lf 14698111123)) (node (lf 4899528773) (lf 882810539720867852) (lf 4899528773) (lf 4899528773)) (node (lf 68726792429613) (lf 7453331359479384997900) (lf 68726792429613) (lf 68726792429613)) (node (lf 3227975) (lf 990910671452045368) (lf 3227975) (lf 3227975))) (node (node (lf 4362346513) (lf 9150485866255372320796) (lf 4362346513) (lf 4362346513)) (node (lf 1728595) (lf 122610311200804) (lf 1728595) (lf 1728595)) (node (lf 139104933028069) (lf 7748515297854340235284) (lf 139104933028069) (lf 139104933028069)) (node (lf 3539325) (lf 990902975675990090) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1646727) (lf 981890282822516800) (lf 1646727) (lf 1646727)) (node (lf 837769598262853778) (lf 136351656640566) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136354006221000) (lf 1004411581708681284) (lf 136354006221000) (lf 136354006221000)) (node (lf 9445872513900345000124) (lf 990910671452045348) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12013723795) (lf 9150449830861283524624) (lf 12013723795) (lf 12013723795)) (node (lf 516151) (lf 9150666030031676768320) (lf 516151) (lf 516151)) (node (lf 7852597349) (lf 7305577262904345001996) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 9003074050948594499626) (lf 3522845) (lf 3522845))) (node (node (lf 121506572230805) (lf 1135020364117164056) (lf 121506572230805) (lf 121506572230805)) (node (lf 58829979639883) (lf 1098983321835044876) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584210991) (lf 909804097522712588) (lf 7584210991) (lf 7584210991)) (node (lf 3359063) (lf 7969885255928744820796) (lf 3359063) (lf 3359063))) (node (node (lf 10773348923200854310916) (lf 12482723884) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 51133264076883) (lf 122609103093798) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130743) (lf 8707836061681529323540) (lf 16712130743) (lf 16712130743)) (node (lf 927831143100301328) (lf 1062970465587101788) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 11476885643) (lf 79167790186512) (lf 11476885643) (lf 11476885643)) (node (lf 135252682399894) (lf 131954818023496) (lf 135252682399894) (lf 135252682399894)) (node (lf 9224371956933029609626) (lf 1004413780866187334) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056415) (lf 120952453529638) (lf 2056415) (lf 2056415))) (node (node (lf 10470203538) (lf 9150666003643397701648) (lf 10470203538) (lf 10470203538)) (node (lf 614467) (lf 1080977167783460942) (lf 614467) (lf 614467)) (node (lf 7986798631) (lf 76972793561100) (lf 7986798631) (lf 7986798631)) (node (lf 3309867) (lf 1098976173398753330) (lf 3309867) (lf 3309867))) (node (node (lf 8117414157133615939732) (lf 900805692213264412) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14832722061) (lf 1004413777510744084) (lf 14832722061) (lf 14832722061)) (node (lf 7584211049) (lf 891794094777729044) (lf 7584211049) (lf 7584211049)) (node (lf 3162467) (lf 8707836083671761879100) (lf 3162467) (lf 3162467))) (node (node (lf 90068884478223274941366282) (lf 900822184887795756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 64327672045637) (lf 990896932791222314) (lf 64327672045637) (lf 64327672045637)) (node (lf 141303956283609) (lf 882798990016725028) (lf 141303956283609) (lf 141303956283609)) (lf 981874339434151964))))))
set_option maxRecDepth 524288 in
private def p28221 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x139c28e82fb03a601b4019820120760c5239bc7710e6d1b3e3b886ce8da31c8c36850738996133431450718cfa19fc19283a2a0df111c256506d8d561982835c55f05c2029c118506985f6139c188506789ca18bc2a45065a06a1a9c3475063860a129c252833aa0b301cc0ff470b8f621c2a828d05109da13a47da50519c8e139472443dd81ce0f72139c2df04e53b8616d8ee0a09b10d421f896684bb00ac7ff825d04f9410e2528115005604d40d847038f861c0a81fc7750db71ee436d50358c32185c26c50338c36127433043a7894e02dc1d350098e561de63bd87789dc3070c179462585ca18943ccc5650d1d1bee25182e50c4e1a3a37bc5a901ce098a0c2c59909b2176c2e341838306065c0c246bf880a033407b46b789c6078235ac501009e0c8a013c0271e81182e2c185428c0f05cc07d44c78c1619cc30344bd8d52196a25dcfed0962108e82586ee817f18b42a44027a0863d1426484c7098a130461980bf003a008c0348027096e12e425e858f0b223ce477086b71e3613cc70f8f43206a12ec797808300f63aac6988031207e1bac35a86f70df608041468e7d04ce09a40f8804f1e4a0d5419c8425084609fa25dc0bf0d6e3c6c2798f431c3e40d48218f45004e163c79c84bb097201a401184db098e13141ed84630b060d9c80485448d6f0c2c35b904309ed009e01386b71e851aee32c82d28d6f136c8218f45017e13cc78d903720661cdc35f86f31c3e073c82c81e0804f387c29b80bf2086136c0e7903509ee1adc17f851b004e0d54792858309f2151435cc4bf0f2a1ec43bf40278a36009a35bcf2f1cfa02fc03d8d310062020c755851d0a6e410c27b9035039e007426d84c7098213ec7f686eb0d6a1dfc25f82fd1e4a0d541b78336817f410c7a284db0992131c35b8e1f039e414478d84f3007e3d0c01580bf1b4a00d48318e7d09f6413437586f10d6a1aec3bf87a30d723cfc3cc82ff0a3612fa831c58f0b223ce40738ee08d7318b420185b8817f39f48218f450d6e387c26484c720a23c6c01f802b01b63b840e7859109b613cc7a180bf0dd61ad406e8f390d720fa479f877f060213ec25f851b0f330ddc79740bf839e30cc61a81e31a62077410f80bf1e15078e0e780310442078a35cc6ef0de21ae435d87990f4616e43168f3f070a0ddc6988f2f20c3088482fc58320bb146c2a250519c3e00e417d81cf20863d1426d9051007a369482e9030a0a3387c01c81cf0d6e410c7a284db0992131c015905120bb1cdc35f86f303c1416e0e7821103c5414617d9031062a36941f680dd1e711cee28e821b0a8902fe80c8173201a02fc05146b78e76387c0188d310d6e4144785505989e6387c01c8f1a8d6f1cec73e81d109b6387c01c8f1b09e63d0c35b821f03b9415e051815b02ce06c282ac3110a92414e399904b8f4e1e6239dc73b2096387a828c05300a200546198c3520a140660b69018a0a30314051816d02c206c2825ce7d03a2412a826c1d109b6078470f473b9c3e007c02380551e4a1cec78d84f31e861bac35a877f0df61bdc73e81d109f20bf48218f4509b6132426281f104d24134755851d042a12fc2c88ee104ce0a34100806d00e6413e698837b1e5d1cee37986bf0e6e1bac35a873b09f20bf48218f4509b6131c262834306460c4c20683ed07b23ce2826c0551e4a13e473e86eb0d6a1bdc02381d103de08a426484c304151ade02a8f2509b60d1c35b478d8c5e16e235bc6ed0d6e1e3402a8f2509f2160c2885043a086413281dd03b0df5413670f84f51e3600e40e7904b89b60782824c2151fd9411e39b86bf208b1bcc7f650438de61afc39b8e1f09ea3c6c01c82fb09b60c4427a90371e35410635d87a30b7140fe26d8feca07b17a408b827c8e8f1d1c81dc7b10e5d40e62c18544a06f0d347a0402789e63d0c70f90351e82136c260806905fe160c013854520120d9281ac21504423aac03c8d30804f009c00e839707320cdc79241df8066074c10984ef03bd40ce17d90311b4a008c00b830d06220ffc0198f3f1a6205d407e503189d600dc2028314a05f17a408b842ca05b06e40ca84ad0dc21f0c3b9502b81ee40a637886cd8f3a1b32813c7470f621b0a2a5c6d70ef61eba082c61b08f903fe082801901fd151e03c80a28963152c2588546a04b146c2a45023896a144280cc0c70145403606c80d70361001e27d80070a26406437b43a78aea0e9a332c2191c09198e33186710cc93fd60ec8ff480130024001900ca043129c1d347438ee21d0a80fc7b10e8d407635a873a800f001c00084fb03dd406e39d90198f621e2a80bc7b10df5405639e87488eaf1aec3ab501380120004808c4f90641403e35b878c8e231aec388473d8d6e1cf2806c51b06c91ece181831a8df31be43d9870c8dff1d3437f500b8a9240263a387b10f29401e3d986f8a00b036c081474d8d7e1d32801c7b10ded1c3e38786fd8f4e1bf2800c0dd02050456088811500553ffe089810f00553ff630d813b08f93fee251836b074d064e0c9818f0c220a5431d8ff98e2e1f0c3da42f185b60bc22e5c05b00c200aa2e2c5cb098a17127fbc449088e10d44b64ff581b6167c1314ff3833206840c04ff18336068c0c04fef86a23d627f6c1cf03bd3fae33c867102720a9a7f4c04102053f9e1f083f31ba90c3e17d83fb061d) (q (ReplayFast.packedGroup 6 0x120c54cd099152643b421a83a3064a2a6288bc2f10c761e8c3934a37a0aa27bc1648a67221a0ab48888a9d048218540998a37222b07d414a51138d961ba2886d10d1541444630d910f8276438a886c3bb076a233c885c065150143fe8078796a0ab43fc82a8aa1048e1aa4467910987622a2c883c5570f8941561dd88cf04864152882c1e122071bd439c42ef85de1b5c09351019ffe09fa87fc2d721fb090c87dc245119e0eec55050f98c4e120287bc5d7021a106a87ac7670db143ce36d86e28f7f1b7c3df50f18266185414a50ef9a32088476a50cb8e061c5c8658230a1db0d741b58a9d0c1e11a431c83e3152543ae12c8278a1d32a7431390e28ad715ac2c550e78d320bc2872c13b08fd41d6307846ea0ab267483a8a77055a415484c50e386d611fa870c449126d437e27490dd8442078c2118548a1b70dbc04250d986d60e9a0c9c6110c76064c3da87030461435e1b590d5828a189c23f50d3864a0e92868c683085d415682a8936a19f06dc866c6a305e1432e3368294a1931a9417850afa07e0562850c0ad218d41d62498a928daf1b5c39547a18ef21e82837c60f08d9416e256863b20b31e8c3ba5057872a0e3c1b584a0a0ab1124549501982762a72808c07d010640823e4c05100a606c23e3c1950f111f162b4858a8f870c9421747c18d2e125425647b981ce16a41324103802a007c08147b78082415a12ec2e704b91ec617d90548f5b174c85747a7a16a42823ccc69d20dd02fe27280be8c3318643cc479f85f641d23bdc52120b11dc617e90108edb13b482d46b7839e1ada396c03b20311afe01b86be84a3075412841db839e076a179c2db05e508c617082308403074c10041ff83a607fa1b4c2ff06d10c7e17e831e86470bf4191427585be09d20f8c1d103e107b60e881ec83df07440f7436585fe0d92117c2e1045d07860e781e083bb073c0ee425783aa095a129c1d504a50bbe16d82ee85db0b6c176431185f60c42187c037061d0c3617d830c862b0bec18a43c986020f22190c2fd06410f1e18083c6879b0c041e646e18e5a1b8238fc72d0e3d06563bd81948ebb1dec3ae46dd8ef61b72391c77b0ed91b5e3bd86d680271c8c00946f58e461bd2365c7230d951af63b886bc8d931dc436447078f3e1c1a3adc7ad0eb51d8e3d687628f471ee43db47698f721da23acc7b90eb11c663dc87188e031ee438047858f861e12360c7c30d811d9e3e187668ebf1f0c3af47178f861c5a3cec79d0f451c863ce87208e2b1e7438a47518f4e1d423a5c7a70e951b163d386c48eff1ec43bf46b38f621aca3a9c7b10ea519be3e4866e8f131f1c33747878f8a19ba3c2c7c10cdd12fe3c284be8f071e0c25f47818f0212fa3bfc77f097d1ba63c484be8dcf1e1c25f41958dce0652372c6e503291b8637481948d831b840ca40138d82004a35ec6bd00251ace3598012852b0b7414a436385fe0d8a1b3c2ff06cd0d8617f836087970c041e54fe787f63f9a85ec1d7217942e60e190b8a1530b94854431b86060c6a082c4a3020942261719088a1170b9484550938612424a770c6a51dc141de290907687bb16a41ee503185f640c20f1c4e903c51ad617e86b49ffb12747fe423b85d208ea1d5c4a70755081e0eb82068417075c105420983ae082223cc4a308f10dd61838374874b129c1d243a3894e0e8a1d4c4a7075109ee173827a84ff0b9c13f43d586120f52155c2e505550a9617282a485470b94151420d83ae083212fc1d904bd098e0ec826287af0c241eb4339860a0ce2218c4a5086110be252842e885b1294216427985ce09e213ec2e704f9099e0ec826684c30764130426583b20992107c1d7041d0cee182833a866f0c1419b4333860a0cca19ac30506690f6e18483da88531294214442b894a10aa17cc2e305f1431e2b48ffa8903128c240447d894611f223dc4a308f511fe251847e945f0c24517508183ae4202817c4a5205d1bde0ec86f6a07b0b9c81e50c582ee03fa861c12321831ddc36ac7ad0da91b8e37181948ecb1dec3b247138f5a1c4a85fc5b706261cdc3d250bd846601f410550bb8a9a154c26c40b3816602bc015431385f60c4a85cc6a5095942de853858aa16b42d41f183fd07f236fa85ad0b507e20fb46e050b59ba610147cc43d986120f62859c2bb09264262858c3f11f3542be34e90ad07821d9c3b487c30f721dcc3b0906f031210623bec69d088e124c85181b90efa055c36fc72d0dbd42660e19098a15b04cc30a90ab878211b2854c61d05490c6e01f831aa14f159c2b284d8a14b1ddc3d5c7ad0f55428e0dc8493095942866e48fa907ca3e8284fcde51f5e0fbc7e6509d8ce619ec32d43d98b520f6284dc4a50bca0cac21743d981ce0f6284cc6a5095a40241785097825e0f0423550958082151a153c2e5054d424e06e83daa1230f941f78bbb06b22eb2847c4a508b528be25184a507a909560ea8254945b28b41e08a2ea11b0c2406e83d8a117187415347998d521e62844c6ab05f1421e18483d885530b94154508585ca1874154508382720602840c5330106083283fc4e10a2515be2b9856f09b140ee0e9806d0401297e10d903a924f249c83f8a55050e297a83fc281050a29da493c937124e0a0c494507d8cf619c4304507b8d2a18e283cc03320e941de0e98073040141d62738314a077) (ReplayFast.packedGroup 6 0x20c10748cf919e144a8f2d11b0a21478e28e877e8d9f1b3c07b51e18a420d928efc6b323bb1bac0f051bb89be46ea3a0c7570e814476271911d0d6d476e05481949107220c1418884a37716448dd51d98d7a1bca8ebc1730cbd47561aa831aa3a7441418a51d18a8a1e6c37a81dca39f1bac37986ef203e1b248258365011e0ecc2a25083a106055a8e6c06f23971bcc3648092a39310748e3c05506714716039852106cd2b3e15882bf159d470e32c91c182f20b4a8dfc17905ca0b8c8dec65705a546ee2f883fd0b6d46e615c89fca36f0b9417391b581ce16a413351b383b646c68d2808e95bf000c00282010e1e095a558cadf050a2ac28d7c2e505d246724fdca0b050227ea8d6c2e505d243a28d5c17305992f462cf8260972f2f445cb51a980da024a8d3c28f0a3a40ea8d2c6c50ddd468e0ba8fe8a343167432985c8a33f0b9417182cea33b01e4103519b89ea0c6a814d02903c1466630191930c11465e1a184f920fd46562c5918f85d20b8c125518d883a42325f3c59701aa0f225edc03d17af03740804bd185ce0b8c5e88927231a463c33c868717ce182435b86ed201e2f6c5eb919389ea46461ac831a97b70b9c17189270bd62f6c1a682e705c6295e52b892b050229aa5edc33d06ae41fc27c8bdaa31f19e4343802d00722f5c27a87b306b218228c6c2e705c62f448c5c927231319e43438602a30f16dc3ce86f0a30b16748495175888645d2472c2dd0c221e12470c8e507760ebc47048e591ca0ec457345a78072411c18643d187a210c22d1c5a70b45460e308863aa30300d40ed517f833640828bec09f038a06028bdc1450c4e11f231cc6970c7145e616081f5223145de24a8158a2eb042c2e98418a2e71bd437450af837204bc24490af0959299e0dc8a6684eb0a1408485d504e945ae8b58f4d0bea3f928b5c5f10bee3d428b2d16512ca11144a84af3a2d62bca8b8c15102a63392518d171146212244c65171890e12544c3516b88a245aa8b7c117086145b60de812695e745b45798453129945b621e843f12a145ae227843b12d945a609a817a92ef039407081b092df25dc21e896ea2cf11442248aeea2cb113c223894aa2c70b9409c81b0a28302d42b49140a2ab2c041d888f896171244224909891ff082c2b6915491df23bc47f83b1161523be1dd83af11dd45862ba80b70751436e09b80b121b5457e15790f183ea43c28aec3a7016e15d4840823aa2b705a48065139808a0402897c295225e0bc2864c1c303ea0abc30a8133219244c614a912f8e321c9a888c07922114436125910b838e0b2c84451098a52082a87ec2c9226143ee0e190c895d3126488848e795d223bc1d688e695d30edc1d88ae8a1c304e484550b38b3e171a51bc615146d299e096861509120a545338158a0eb00ec0515019a03204fc12f506b89e2170a80cc6f72032098282cc60f0c7540662d3847c954b00f40334aa1821e09e2545c491037a2a2a54ec0db04bd2a4e08b842e9517112431cc4ad20b218e20c9c1f5032528de0fa906b146e0a52540c36b0ce219d453bc47f034640823dfc7bf02b1299e36e871c946f1c6438249ef8082028a4cec12f08d924de0d1847e919f403c3c0483b811e1b2c39c4839a01e1cc204bca37107620e44ce8aa1221a24dc54988cf038a09245408a771516129c05689ef057a0abc5528a670d520b9404b4a9395262a745524a939526443254ed10d216624de886893715022a2c54e910715492a7649b8a81151602b4886856920420d744ce8aa1146e092453b81c321921cac39181c5013e431c0c09019153a04ac83a4a81933a07145508a37107620e41d68a80926f44344678937154a2a4e3549108926f233c0e090fd14ee43243958779126e2a4c248844921712a06540809f0306060401e805d226942ce4f782bd225d2a864ce849f154a42cc87d910b15420924870510b876a442a87dd0b3133a43ec89c512185ca448289cc49f154a438653b82bd13dd42ce54984832166267424f8aa509362a743078a930906438489c51599f0236d42028f54a1c31a5c87089ef126e14f40de905aa2af416425650b394ee438484c46d58daa1ca4179499d9526267487e8a7721c242cc4f751558a6640828a9c505067145463548557227d438e30d90e2a20f1aa4883514f8e4604bc3078195082211b28a6c329074943060dc844901da4304851514b8aae162a8a4c529047e082a8a3c0db228b00f40805143898613442e3514186520ea289fc661227b19f42c5513b81da055289cc245154144b6178815921071b74395409da2060c4a04bc139210618740d882a702fe025c04e912d0cbd44de09a81370b9543b609690eca26b04d409b802aa1db0ae487651338b3a4232898c139210944be1228a76a25b3ffc7fa50c1a18204a2895c393225313d42e351278ce619ec33051258d961e6a891c5e10d1d448631082a70b47168c347511f8ac608c288ec5132237403c3765019946e120c24390190301439e15f90e6a23304b4876c611052943a62948208a0ab13d43d94a37a21a091c51b4a998d32445a51bc8cf221a415415681c1076e0ec45408a8b048a29dc864872b0e4a1c9c39187170f462a64552849f146d2a66886824520aa18ac167813921da43a48868569048a29dc35282ad090e2a62876d10d0ad2091453b86a5055a))) (q (q (ReplayFast.packedGroup 6 0x7ee06684ef00720fbc20083fb080a2d2c5a98b4f16be167459c8b9704d6078437590030e16407c12a8251097212dc0f681f103f6011c0278b4306ae107419a83d5072e118c2388369168d150e17282e3177a150c5b68401080a305c5f68c228a872ef45b485430b0210045c64581977a2da42a18b8d197e10148df8cce8a8716044f98b8902f22dc45cb84fb09de00e413581e10dd6400c38581f1001a09542c8854293e72e5c27d84ef007206bc17482e307fe0f9c1f98b9317022e142ce8b7104d60784375900303e2011c0278b7b0c1703141ab841d066a092c86383d48b0313bc01c840107f610140f086eb2006150c0bc8cb1172e13ec61b826b03e200ec023804f190e03141ab80668a872e5c277803903c21bbc82582ad05ca0b9c17182d30c56182c32b8655186e330c13582150a3a150c4f989f512f616041488bff836e44b2305c2e305ca0b4c3158cc70cb2334c10a851d0c152da68d782e505c62da4200840517fe301c5f6c17923792ef6277803923a528f60fd8a3c955313bc9154a3d89de00e417d81d103ca477a4fcc2e505ce0ba45548a3d03ea27e25b9d02901ed079e06a81e6959b13bc01c8fec932308543bdc4ef051700e49148fec83cf165c1e5411b8d9e099c4c88c41167a00e427781e10de61cdc0f38c550f3e046c8d78bf082372dcc0f38c55007213bc60681e10dde412c10a851d0a9218ac28e8215080a316401c84ef03c21bbc82586f10e2a1bac80f90170dea0bec5cb81d105b20b9c17185c50bd62b346288c27188a13ec13580730ef641dc81286e914aa0a2c116829105260d9434c85930376046c8ed878883cf00e42778c0d16e6078437582fb23e22fc40f383ef080210146238c4d177a31625e4c653049f13c42e441e7972e074417282e705d229645318a33049e079a566c40106fe31324c8c267033a06945668b3502f62e5c4c88b9f84d62ce25b1c211043e2cc48d68b5a959b1b3c1338acd173e08445b14b9f84ce303c17291af15562fd25b1d1af17e92b3656682e505c6298c53782af13cd2b365668b6d080a308c1f78c130b3a100460b84ef0072078437786ed2096403c5b18211173e18ac3298c1f176b14742a44b9f972e17142e485eb09e2306c60f850f89f6160c2874b63a35e2fb2566cb9705ca0b9c1718acd16c60fbc2028401173e09ac5da4b9f979213bc01c82e505c62e7c61e821f0a363fb4377904b0a92277c5fcc2b313c12f268f88c0717f22ffc5dec4f123412e7e5f791e9185d2d8e8d78b68959b0b941088aab851e277a367c26717561b3c5d14aa78d3e0bca501c2bf1405289e2328a8e80e30744038804900251b3e5958a27154e2b3417282e315562d8c20086ce95570b94171817305a52a9e5668b9f172e09ac17282e705c62e9c8d78b9b051e2a9c55582bd13e52b365cf8acd174e2e5c13582e505ce0b8c5daca5314aa0abc4ee4acd97922ed417282e3159a2ef40bc82cc959b10045b1804115992f261f683e71792195c5de4c718e160952630c2e505c60b4a5d8c4c323ed264617282e705c6294c52a82b113212b360b99000958b03748d14a27973e2e5c13582e714b11a360f684b704a9099e1338c610d1a2caa3d2c2b915891e361f683148d9f47045de468da36e0b9417382e905c6097c54e82610196008c268859f041e2e6c36782cf176a2eac5b183ef0d020b94346867905d20b8c16681791ffa2ef432d8381176211945668a4b03ea289a367cbc9176a2eac5b1819d034a2e9c3c686cf178a0e245de817f0c6205444cf478d8d0219e432e83890cbd1b3e202803705ca0b8c317878d14d229e43d282b10d9d31861338bab09c22f02133d1ff18e248b4630922f171a099c01c81e10de61cdc8184267a36e32a41f7803905ca0b9c667859f04ce006400f81e10de61cdc189833d00cd48ce28e8544a4630c548298544a45f31840628b5698e33184638478d87e2163c3c641e783ce07f43bf522d85ce0b9454e4c6185ca0b9c54e8c60a44b0fb42f985b698c331848db82e505ce48b45c08b27244a0fb45e88b92a44b00e45cb84fb069a0c4c398900f244948ae01c86b70de61cdc915522d98c200e435b86f30e6e46dc917922d169548be01c86b70dda403c5cb84fb069a48969128510a45b0fbc915c34d062548a63798737062931868db8c6506022cfc5cb84fb03a20b9417382e904be2a74130802316ee16342688035041e1adc5fa86eb0efe14742908c7507023182913c05500cd48962bc922385d20b8c062824aa3e30b94174852923e148861108fec817f147405f521f88ca0d9a90ec34d0621486e2118544a43313e42c183470a21485e59f821317e948562fb8512a02b048407a4c9b8a3a146c60191e9193500261cc8009202a404a8cac68b0cf24652909cb3123d22d1a908c4f90a21483e28e920d89ba13e41a385830a2243fc2a2520ba02a0d92904c59d210d1ec631687b091530a04454520783c2440e8818310a40b2ab41428ad6a40701b40378bf523d231823a1c7430dcd4806142828713e947fe8ff84e309c22eaa8ffcc7109de2f028fec17705a547ee807850e8247152c09151f3807247cc0f051f98be6025a8fbc4d10b8547d600a801f020147ce376900f232d027604e81e0a3e301e410751ef80da023a8f6d00f0a2147ae37a8feca3d30b9417491e78a66) (ReplayFast.packedGroup 6 0x1c463986bf0b6632d434286770c021dac64e8377095233023b5c335191a223425284a707322c042218afa8b6712942d946e1894a128c1eb8a2f003e133483146bf99a212943708b8f07fa1afa38fc74b168d1b8666884a5225a32ac1f186bf996a16ce1ac845880e3334463d8070878f19dc342911680e301c413ac039178501c644680710bd6423c2298cb480e33344038858f09d60c5439a879d0b6d01c61e38cd109d60c5439a879d0e5e1c2c39c888d164a12942518cab06120f7460e904d0b221b4427582fb0d7e03342dc85b7036604bc2ca825704aa123c23682b902121dac3b787130e3e1b8413a807122310f1e66884eb062a1cd43ce87390da2129425183c719560c241ee8c1d0b2216cc660912d171e1afc24a85b88b67334439a879d0e721b4427585b30c561294251830907ba307489684a1171e052435f45b399a21294251830907ba30742c885b30bd62c3c22d91c2878f334427583150e5e1d4c2c783c70cee1a1488b91c28eab146c3aa87570e961cd41b380030f3d477e02a906298f710141f68c7b171d476e23291d38c5a2c6219ac4a5094e0cd28e7c9710682323258ac3af16290cd602a83550669470e25186770d0a32d4300843d162d41368968b8e817f086c05f40f581ea1ce2818c4a313a2122458c49738946129c4afc0830a660dd24acc59f04c9254e32b84a0926718ac250490b803a028a446c953196a129422c888d193a40c41ab8c8c911b22344858cab12b224cc344867709460df42c589730782257a818c88d121632ac1cc89598946129c4ac83c112a9242e499912d171e242c5ac8385209a331c639490b894628bc25283d7225a2e3c2ce8cd101961314499890b0c5612840a48953196a00bc07886cd0e6a40c48c88c7292a710cc33b86850c12254a826c9330d1219dc1c4858b12e531ee8968caa92e312942538c7a92bf0ebc4b8490b921624cc3448677094e257c5c7858b12e6331c6398377193a24b41cc8c8d111a10d41d783ad196a0d4c4a74973894e259e4aa83af12c5257e44684a3225a32ac4af89730782259a4afd04d1265254e44684a508b632d47fb895e921724cc4858953209b127c07f490b92162e3a4afc43d12c9242e4998383071231cc5ac8953093e19646638c53029a242a4a9c93306fa327444684a712be0e641d68c8d12a60d5c8268cb4a3830a5c16751bf894a128c81551bd894a128c2538333066a132c00e8374a3470a5c166511f81b60402499ccc1094624cc242892ea00302a488f488d894a129c4ab90010762091c44651a18946088410e8ccd18a6194c805516f86ae31a2800c4a5094e255c1d7896a998f10141f78cd1217e32aa643cb5920022d448b7900116a246846618c8716b1330e1f0912d1699321e66184e1190e1e4439b8cc7062546865ac9001165200dc66184e116a20fec1898731201e321c5a8916f8bee2cea800d00116b144b625284a32149445e301908ea17f167451750a581ba0f5a822c4a5217e40ee2f5845aa0570c241ee50298cb2402e0bb84a0a003330c66384e106221cc48078c8719a717ac8474cc780722cb2661c4a5094e0cf41a18c691689321e27084a5094e465c5a28b2f09f6144c63dc33d18d3015419a4c5d93a2316624389ca989b189c0a282a8988f1a643079116988b146c27392308b2b165430882568f3312442d88799214a17ea61bc6ad0c1130be41c851098470d3c2709214983f0a3410641ef809e07ba60bc06f243d304e037851b239d2db610e8b6c981b1b2482244bb8c5a12ea603c6830b152fb61e4800d06452e7e1108b6897131ae481c4b81843a3fb25bdc61b08f12dc62718fec96db05348158fec96d3137490c911b1fd92d8e037808e96a711845a586ad0d1d2d2e23085dd08b12d1e037851b06c92d0e28e821b207503d636880f496630f242db8b27881a17ac22e4adf8bd245ba513c055067527e6037851b20160d92346c0d504ae1a347f649f393f212cc0ee86eb202e1c2c4f949f984a62b7c38886f103b5160659a89f9167a28f45a984ef00722e5c5139213164e2d2c2ce858107e62d3c8c68b39168609ac280804f03c207c480386ec8b030b941738a5914c609342c04b2787ce03542c04a2796a61a040d2835d08fe46145a583e7144d28f617282e302ee46f24fccb63007213bc7f686eb202e1c2c4fc9213203e400c5cb8b3904d628f412a84b9096e16342cb81f11696002c849846306cd28f65cb800d03e213ec5ab49f9972e0a3c5cf89f293eb1674238909293e7094c12884b900220802305c4ef0a8700e40f041fb85ca0b8c8e1411b8d9e099c08d81fb181e2cfc5bb8035019a150c63489f30c161bac8ff81e08c172e5c0d782e905c6400c3858255096e16342cb81f118ca011c027860b18b91be6276859103c20954346c70b0dd507b634686eb03c212cc25782550df207b2346d0030e161a324f9c267181e2e5c49ec26b1855150e59f8267181e150c5bb82e505c60ff41fb8c7b17da31b22a1cb77172e0b9c615826b127907ee08d86cf04ce2e5c173803909de150c59a8b27019a07ec5988b3904d6078437590030e16095425b858d0b2e07c45a58047009e2d0c4f98b4f07f624f6090893c93e70b941748357083a0ce484384cb0046083a0fdc1fb16722e5c13589f88b032e5c17282e705d229645318a3d1465)) (q (ReplayFast.packedGroup 6 0x11345884b2589ba4872516d12d192601c426e8ca10b1e01c433b84a50d0a128c61886030be63fb4516918696471ce439986cb1267412c0498549029224ca28fc031176600c401985ef00e2147c5d645ef8bde00c45e345ef80e217bc3758b71178d17be801870b164601c40d68685187e09fc5f485ef1fea13ec0f8826b18412c8e8968cad035a1a140068c3f04fe2fa42f78ff51842165c1358254962f138490e45af86c601341af85af218a315c10e8bc6938b05dc25189528bdf30fc03886770d0a335430191f88b5f08845d9822106c6021c03885af071e17b619a8bae8b5f13741cc8b470e92403c90c451f866a2ebc004c34700110d8e1af804d070616bc1b1803112ad0d8e2519029138a147c8968bb700e20e0c2f78ba9042e2e742f6836317961cd41f6858f0f3a16dc2f585f1211e2eea2f6c5290cfe069c32984f10bda156c15382410411147e4e28071070617bc2518213043a147c32984f1094205dc90e8bf30e620d34294900f0ab62f542bc8b0f89f6144228fc21d138a01c41c185ef225a128c1b1851f2052316a28fc7350f3a01c41c185ef225a2c3c624851f18512c3e2519028938b0e0c2518bad043a40a462145ef89c627122d7c04d06be0e0c03885af12ae17bc4e2c4e11759255e0198bac8bdf01341af85af12ae1ce403886cb138a0e0c89685ee939f14a410649c58946194c2508149012601bc5d949578b5e0e0c038921d175916be1c1912d00e2128c27180310b5e194c250814912ae1ce490e8c6300de024c8d28b5892af00c43c6c4e323d516be018807109c60e0c2d7904706c516be03885af0706319c60880d50b2e2d64375870b04aa2f641358c2c86c701c433b84a50d0a0d8c1888601067a11623b2c4fb173116be2f691bf070601c42d785ef894e2eb45e58bb71766138401983ed00de0c5450e87390d960ec404745af8bda0e0c2d745ed8b3e2f222d7c07109c600c47f686f10f3a1bcc39b91bf0cee1a1430183630b5d147e2c7922486c7147c1888c8d06c516be27184a5094631f46338c2d0b1e17cc51685b68a3f0d3c18843c583861a94179900921710d8e6358cbd0f1a32921afc04d00e22dfc1af836316f21384019834306221cbc80e83990ed62d9a1b1c2ff00e22dd43448677094a128c2538399068e0e0c5c8858b09ba146c2c18b4715ce21c45838b050e92407c3a68317201e1e543738aff0a1a15042c683c50b5e17ac3158a2f0b8237621afcb7d06be01345bf8b7d00de01c428f83631721147e01984e112e20c44398900f0e721b2c5ba84a30a22147c25081490776023228fc97109c200cc1888731201e2dd428985eb0ca62e542f8908f170d119e2c1854086c70c2c0438537071d0d7e19a8b78809b021c038819f034e255c5878b8b16fe05f459289cf009a331c5be404d972a2e2c5bc83ff09be00cc18a872f203e01bc043819f034e05f4219804d07320d8a026cb7507fe137c01983150e6a1e74397901d05fe2c8c25284a308ca119c5c1830907ba2dbc0ea8591162e17b42f7877f0a3e0d7c3c48765138a105420c8343009a0c824e2c4a5094e12244e24b7589f62d9a58bc5910b6d273e5ca8b8b16f20ffc03886770d0a128c5c386010be2273c58b4b25972a01c433b8685164a2e1c30085f107ea32ac4e7c489139d2c965928b8308ca0d64572833516f92b9625184a7068e0e645724b25945e13148c84b0f92ae2c945ba8bc3161e16cc64e48eb890a23aa64ed12d0cee1a1430084a9094632f465283e919392c3e592895716ea2f0c8968cd3094a128c8058cbd195e0f7c587500b80e217c465283e918392f0e5e18087232213cc1c84cd189f62f7a666c5eb232d2fb625c84b517d9331e25284a722dd33062f98c2c996b13ec5ec4cab89462c5a587c465087a2c3a64ec465162d2c964ab8b24991b129419e845e964b33240438391225a329c64c8c8d18de13cc592919119652c961f18b24991b021c185838c939713ec5f249579396255c5ba4c7b8a52156a5bac0870719255e85f80870722464c5e18b751966329c5928cb3089210d463984a5094e0e644ab4b25894a129c19a8b25191131ce19a8c8896eb42fc5ba84a91949314e19a8c8096eb13d402287b30946129c2328c1d07be2dd419a8c85073212441dd8b090aae2c1a5bac08700ca124c5ba4c1d88ca128c2538afd09520e6419a8c849787325c2548c9896eb067c0d384a3113e0604248865511f9272e85f8087033e069c2518b8b16fe05f45c1846516ea2f0c4e54b7596fe2e2c85f8b8308ca021c251815316ea307424a8b190caa0e4260ed0bf17062f0e1f383df16f2464c5c34b5989c622360188fec8f5711940f346bf8b3e036c13242758bf21eac3c340718d7e32d403890bf1956223433b868504ea33041ef8609171d09d644686bf196a01c413a8c73217e32ac1bb8c9d16b20cd46464b59881e0e645ac4b8f88a6129421f8b1296b31294253844915f52c96207839915f51afe13a8c73232601c213ac071217e32ac2518275198e0f9c5c78cc10d7e314c32b900a8d7f2f0c27780390d7e2c94666821f0edd2c965e184ef007201c485f8cab04ea0f9c6608cc7171e1afc1c48b5923421dbe8818fec84eb2c9413a876e964b13bc5e1476f8d7e0c4c39c86f503c22f0a3b5c04f0a020c8235fc4a5067a473c22c8cb480e3) (ReplayFast.packedGroup 6 0x25cc5ef906117d219542ad85790a1a17dc5e941df83be2f3207bc467019e407c01b84e116462f7c07b8bcd0a4201cc1b3846517ca0e245f4821520bd03de03c9075029203da5c3c70d067a0cd45ec8cc717c62dd459d84cb01d644b4026851f17c22cbc5cc8be907c22c8c01c858317be311410a821f179a2f545bfc079018a2df60b989ee96eb19dc3428beb17ba331c19a8be30c022f642f883f916112dbe01a81e096d7033c1f290148b6f0fc42db4b6787de0c5259dd1df17b92cde38581d50efe095c28c8c1e964305cc07f4af58d1219dc2c54ae58e66272e825854092db13ec5728be312da01345978af517c22c841ef83e113960e1465a4b2189f62f4c5728be30bee1a1433b860916132e3c4b24b0780720d3c04e4af592da44b4233496d95ca13ec5f18bd302421a1433b86090bee12944b6843512c92b9627d84f9198e2f7255cd12d17c1275e02081008f5700e404e451f88ce0134038912d0a3e2edc5968381070e0e245d98bad177e13841f3830d0e5e1d4c3d589d71741297e03c820a93af119c7fa81ad0d0a09fa388c04d13ae2d52386c4a5094e31a2303c0410cfe069c06d86bf005601e430382a88a3f119c89684f1009a01c4386851f1572275c5a08b4d16aa01141bc87b31692119452f83990e222d1255cc5eb225a0e041c3838918c6319c637846514be0e046318465196a138c1cc8c5f0a261e2c3c9901f0ea61bd40f08003000a0d9c25c8cc707960f7c6354a5f8946129c54347b195fa1244584451f8a3e01c2386c07109c62d64233912d09e2013403887b10e1a01141c18379070e2d543d98b49169a1c461a98b5107be3072386c4e3225a06b43428cb518ce2f6413f8c2d1fea30442cb80d504d609543868711200e1bc40f8800103c125c621e8a5e8f63119c896804d12e21e043d88c6694bf114c498497188ce44b4278804d035a1a1425184a707060de41c38b5521662d245978b45169a0e6459b827d08ca2cec1358ab88f6301c41c0838718c6317c1c48c6f08ca2b94847835a8f03321c5a04467809a01c4594846717221ec44b887808f6301345948467172201c45b2851f0f030e1c5bc451f89c62d62233c07116ca138c0268b29160e147c5ca846716fe25cc1bd8b6b06fe2de410a8b8b069a00e43d844678a3e2e5452f8b0700e22d9427181cf16ea013459482ff0f06412c3c0897116f20e145c5862d08cd1e065b281cf0a3e01c4271804d16522c1c5ba8b9514be0bfc3c1904b0f02403c2c1850d0a822c843168b79070a2e2a28fc04d165201c428f897115ea13d45bc451f960e01c45b284e30a3e13d45bc8b598072481a592c6f503c12c8e25184a700f60dd2583c51b0a3a2dfc4b98b6a95eb0cf44b88b790b1b010c3d9451f8a3e14dc5b2804d165201c434486770946129c2c68b79070a2e2c1bd8b7f08ca162c2c18b0715ea0e642548b7d06a62e1a2c6c1cf09c62dd4180803906221cbc3bf858d0e62403c83f85eb0b8d2c863c186e720961cdc2a085b10619297e25284a30b1e16445c1902b16dd27164e2830c945b1e2c28649f9966625cc5a449d7990e0e0c5a0495783a613748f1476582e60b5a2d3cc9f08ca32b205fc9f913ad0236123855a809b01342d380bf06f22d944ab84a3094e149c1ba806906f201c45d68b170e721cc4365900f0eca02340a484a3094e149c1ba8a238046005c07e4765869a13841dd87650a211b7e1d88a228bdf085c0a98092817f02fc2d38b648a3f42fc5c140bf8bde169c02680710a3e2efc05f84a9177502fe0388973173a147c5df80bf0b662eb205fc51d043601b426e82fb006602fc5e5912d176e0f9c83c8a5f0e5e1ce4399828d0ea61b2c82586bf012615245d0848f03cd147e4b98b9d06ee147c5d6466f8dbe19ba28fc03309ba487428e821b00da00cc28f49c5907241fa05fc2fb07fe02fc82990788bdf2f1c2d3c04d00e217bc2d389c5145a13ec5f44a2d89c625cc4998a2d00623fb437986ed0d92403c8f783bb0a2128b619e91bd068e323a4b8c97106862df24e2c04d0bde27142d349f989122c824e2c0710a3a25cc49984e3207200c427189c48b4f01344b985ef126601c4344867f0cee069c5b58c05145a169c1548bf30b16160c4c48a01057212c421181e28b4f25cc0188933180a01c42d38c0113f2138c2c18495096227163cd86f52441169e03884e312e644b44e28bfb18120ddc5fb83ed069a169a4fcc03109c6128c25389f8945b00c427184a3094e05244fccfed0de61bbc364904b012601a41ba8519207124ce1108213180917be018807109c601344b983790bde084c5fb921d0e721e3637a86b68bdf00c403884e30f1a1ce490e85ee8f1b00c43c680708bdf128c02684a70a4e0dd40348379006201c42718c0d196a00c4271808f07760edc8f28fec8bdb0e643b545af8e16094a28fc4a316450d8e1cc835f8f2a407c5a3404d809a0d7c1b185af0bde28b428d806f0a3e01c426e808712662c945ac862b13f20e3c1cc85ec96b301341af83630b5e17bc03884dd0a3e28b403784a30942052404986cb0f36417a499c4a30de61bbc3648932964b01c42f7851f09ba4882516c51f00e217bc26e8bb3145a48840388cd1225a324c26e86890cee129437986ed0e6e403c01e8b2518c60cd427a919318fe1ecc64b858b067a103c2c1896b0a1a)))) (q (q (q (ReplayFast.packedGroup 6 0x372c1a18ddc826f008c09b8a2ea02b068413e447988fe11e409f9086a017174c20d500989f24472588c43f1621401e224845314553ff619285769bc7038c0d84cd3828a04f41ed454b824e152c2fd4cd1822e09fa666c01f00cd32d616486608edf00e43b741ef8a0207ba14cc0e3053132ae0188c0d23dd1efe0188c0d000519be09787bf20b1062601a8fec825319bc5f44125825206240924409877e102264fc4050ef5327624084a0963f25d421f8b1e991b2a241d888cc990f04f42e54c7f8d3e0bba62dc09711020a1445e4c57812e2974142893485df06ec1774c2380ee308a624c4990cb52c6e621897508922c6a622c1450555310e229844712c530fe02c842106710a6614c8264985b11442298af6979f2f3c8b24c299b8a25bc6f4490b802a242a611c1610145302600b8c0892270a0c4894c21889e246260fc0db04c502562f98fdc8123008c0514003812a000c0484a1f8762287a60ec139054d302600e8066980b037c1314bfb80aa0cda5f9c0cd04ad2fb661783108d1b13a48e844d58b2e1a3212ec4d504b916061338580973f00c45cf45ef80da17ba5b3c03716cd2c1e2708b068f331a4c3cc4beb89ba40e25f4c1b922ed2a2e34b8a8a8f5b10f43d644ab891212aa5f1c0c520e9077e27881de97c313ec6114bdf80660c525eec4dd24312f66273902497ab137482f4bd38432469a5e7c45322cd2f362469096971313bc5c441ff843607fa089c11304fd0f462f083d0979706dc8734bc38932438a5d4c49b221d2e4617d9078971f128c7fe4b8980720c425c3c82f075a20aa5bac347069a38ea5b9c815075a20425b6c1d903ae2cee16782d702720aaa145c4ef08020a2a0ffc06d0a3a07fa597c36f01620e92591c03d09ea0d543d9454389c2150a549c5e915251e66223879884e7175413948e191da2382580c13b08f92b8e0d0819902f914ae295837491db0edc1da83ad11d92b8624d83da9573140c19b4a2f820205f24b7c3ff080a378a4b4c0cd0359251645383b113c924a65cb8c3b1806306c108828f04d627ca2c0c581167d23de2d182648fdb129c05681b08fd71fac3f684d890ef10fc43b486b932a29bc076892890d30f042468dd48e6b15b426c470d80f20832303c6a70c01170e0e382f8895704bc25541578372055a255c1b902b10f762c88254878f160c1cc840f16090c262cf85c2835b00d45b940f782e6425204ecaff076223da023c0f705fa25b40d68685061201342338b2f173244b40e784e317c202741e3827f1fea2f3c2cb804717b20d0c1ee851f03c22fa437584ab0efd011e184804717c6119c0268b2f225a2f8404e9193078f2fac1f683e912d22f6204ec04717c60c24233804d165e2e648968be109c603dc04e8beb0b1e0f1c5ec834307ba41121e3cbeb225a2f8433f867709460dec1c2838717be2f945f4865b23b502765cc84e301ee0f1c5ec834307ba02721e3c04723262f8a184c35f01ee0c245ec834307ba13841898731201e011c5f18ccd211d0c260238be323260c245f0835f008e2f8c07b84a717d6137c2c78347078e2f7c1cc835915c10f1e07b82fd12da25cc1bd8bcd165e0de40e98be9043614745c44309808e2f8c85f83c6808f03dc1a4870d008e2f644a284a5094e01342338b2f225a0dec5f08bdf081e0e6457140478e1a03dc1a4896d09c20f74184804d08ce2cbc5cc81cf15720bf4252840f07c221a443583130e5e40743a98bed06461dfc023858f0b2e2fac3038bce86130f74270870d01ee0d24252835f06261cd43ce830917c2103c5754309894a128c18443dd80722e62184c30907ba42fc5e791bb17d51c3638680f7063a10cc1ad470d8e1a2cbc2548969870a2f92386c9690e1a0e0c5f4470d809a0d7c4b78bdf01ee129429b870d217e2f8457a840f0b062c42386c0f7086619dc34284a70c021c341cc8b0092df03dc219831d12d20ddc1ad496989522f924a2c03f06be03dc1a484330cee1a1482a860115de1c365f585f117c50d7e4b490bf0e1a138c07b84a506be0fec1f7894519490d7e4b490bf0e1a00d4271835f01ee319c1f28c6b03c2334c376900f09c625b41a3851292d30d7c5ec870d09c603dc252840507f632f44a2d03b23e51c361af870d175a10145e5470d8e1a42fc5db470d86be0fbc5d6435f86be131427a8a2f0e1a2f2c1f88bb68e1b03dc1af84c5145e13d44a284f3070a0ddc4b783f117d50d7e07b919106361c341c1838506ee25a41af83fd07ca25bc85f8bea86bf138c64b8b5106be32e24b7c4e3169a324c656835f87320d7c8304969a1222eec5db83fd217e2f2a4a2c94519920fc4653494588060fac657470d8e1a42fc4a28cc907fa32ca4a2c40307ee32f2386c70d0e670fdc1f58ca48e1b329c1f28cb28957146428d8b2317bd03de07b8bdc849347940f041df8caa156a07bcb9916ea42fc4b6833517b2331c5f18b8708ce0fec386833d09c200dc1898731201e1ccc825872f0ea62dd459d84cb09822f8406780f7018a2cbc5b68bd503be2fa411085832072143425c843d0791077e4b684a5094614dc32a855b0af2092428685eb095610f422984a912de25a4623894481ef2e1c2338be1019e25b419a8bd9198e2f8c1fd870d067a138401b83130e62403c399904b0e721bd4368872f16ea2cec26584c101ee2cbc5b68bd503be) (ReplayFast.packedGroup 6 0x29f494bc5b1012d4a562d285a10d1d4a4e2f0868f0b4a10c271fc3e91c7d4a461f68e569ff33fe414a528f8b361664347528d836a0b040448158a517187415552898c1e122c31a5287857a0bc261ac2a701d2189c31083d4986730d461981b09dc3042c1438ee0a50b176c2ec84d8a5072d2c3014f458d5a42ec2ec85bd0c053ce679c8f4507da3c6a940c5dd24ff0c943e181a907513b868b686d71dc1402e0858443201545768ae824aa4fb1a9c32d527b864a458293cc42500b20ce293bc5dd085d0f4e1e98480a4eb132c26883db003e0cda939c52706e949c6282868ea4df0e441c6924f89e61eca7e8c3e707fe3f428fbc1bf05e1476627891f70ab544be2ce83d4a19b278c5fcca6b057a2a0a409c811102600aa38cc4c10996156a199c2191c69015e199833900ae4082382c9df17f227c2337c1b505820224337418b8a4a156a07cc2af03ea1a8c2af80f90462062c0c7912e81f31c1438187190e4a0a540c390cc808f011c03840f381f2001407951c3a3b2076a1e1c30106ca1d3c3a6801307861b9a8d9c493090a274a486c90d1e3e0cfc79447ad890a1eb2870c4ef249d27fe29b89fe99a3177c66845fb8c3617ea7fbc5e919a10f4608883d0944b0b248704965844237ea43bc03123651fbe7fb8a2512c91fae3f588770fdd1fae229843d0fd5289622991c2940333bc500491d923a10fc512491f886a112448f4d159a2a088410d8dfe9a2b345410a8cf499df33bc93752439cda490c6b94cef8446086410f8ceea4df498c67982151a25498e1109262a4db3df41a68f549573015455c526b8f4e42d41fd83e11bb1498671a8d4704263afa92dc33f069a3d82176c4f30635049e09386d705d911de281839b17f5051e0408477028d2d662778b58a1df496c108821d1a291d5687787551b1543be1f684051b012c46877926092d72c444b1843512d52c462248b10a4d3146c28e8ea88883284448e84411449499e10e8d1ea4cb389469b82131d61498e10d82231bf943be8778e03043633ea930ced51ad6084c73151e180e6478292fc3e507ee3f326eac3fd07ea0f8c6ea525d935a282292dcdff042e33d292ccd431c62084c75d525789d639ba92acd9d1b5a0fb46d1525389c63f92928c3ef0359493e27384e11cd9493627184e909de3ec2925c03922394926924840507de3cf2924cf2307e23c623aac3ef1cb9079e3aa81e68b7316442dc47478e8e0d92923ce3f1afa0fc47245245876a2072557c2b1155d24ee141893aa487084c76e50ef842a43ba4aac43f12a949061088f7e91bf076446f48d78b52235a8d9c06d042646ca561c4ef195527fe273905093f73a9410a8e18935326a44d88a05056a2b0a48bc9fb122d26a64d482bb056227fa4d4c97f055e26a2557c12d17fd24861428aae922727ec4898920a47f3d7c7be8f7f1a862e7c718523d9e9a0884711490d869a0d1c78a4123850a048a482c905121948ee6a382211c6928066a48ec1042638da4d6ca0113120abc4d64905850e241291ccdd507da370a0abc12f0912055a91bc4e3195544ee244886c8edf13bc3b741b3836644ea589c763082d2596589843f12c9022e045923589f6447288cc36b0749280615d82b1140132ae1098caaa11742a488c908aa46346f47ea522f8426397a90ccbcf2431378e307812f091e11b24d2c67d027a378c155490d934a0a04486430989e20c227fec5031ff9469e2d88447092218e2889c8c5075a230a568c3b115a1174602781f08b9f173c2e89112a1db469c876509ba1361362915c32508610cb61968430a44b0d34270876e958f183c56348df9bc600aa46bc0e707b5234e04b88c1050e2202448c03b00cd220e4488883050e0a14469489191be224414088d6858718cc1615221a236077290fc343242124164838283120948766c1803119c9425e24a90969bc71a2c34480df1bc5321e0a08c86a43311840134b1f963e114c21e896a9583167c1314947815a0e9249fc93f0506251a558cac11561481e0e181b9037a241a900c927004d47ce244849315d947c6143892aa3d71a7c3518af6a3c701dc03a81b0a3bf010c05151db8a5a082a8e8c3d308f9473e03f81b0a38710f44b051bd8be63f628ddc1d703b2217c62288449517184415b8a8aa34f3fe48c1503f820e09f2816c489025e40b25f4c495207e2fa28d2c52d041146860298118a32f0d641c5477d81da1df2513ca2706b5461e409881109b145de1db88aea2df13342688576824704242ea8122a2cf25e415889dea23305041055007a232401c49050c38212430a8b2c32508511e660de87989843148c2ad4a2b83b209ea39ac5710e6911566eb83e11b8d112e22a8a191242112c5154455984211542268a10a2af281414089f693f748044fd5119888e401c48e47e78fca1f9c26c50c3889206f407690c3214541368268910a22f16742e3510f893211fa457c8af075a22b2881c2c90cb9439e03e820aa1c7042c17746e38e321b8a84bd157230542464f08287122141fe24f8660a0f304ec24d847e8bf712748724123824617ea831c29704114186011801f0171417e0868418a0b3266c0768a90a09b25e407689e6a08f19d43418602a08b0eec1d788aea07f40fc256503b80aa0e9281cc33f1c8940ae1638264a0531a5c24884aca04b0f0420c4ac1850e0a045604a2f9b82)) (q (ReplayFast.packedGroup 6 0x24c36186c70d961c2c80f877f0d661b3438a879b04a20d9c5a386130b26012c02480f117b204cc2b1811f05121f1a0f4c2e905ca479c0f38b85019a46bc5a782ad09fa32ec29b830b172e140464183930cae26440f581e90a91264617482e523ce325403780330a36139c17d8b9703a2004c39c874f16ce0c441b38b4719460cf4231839724ea08222a4c48305ca0b9c17482e31472290451d8611038618e20f3cc9509fa32ec34081a5147a11fc6589185194611941f381e689fb0b941748bb909fa2ff48f391af192a243c5a744fd977200e44c88405170a0ffc65883ed194646dc60a859109ce0bec5cb81d105b2147410a8fed0dd61bcc377870b0efe1b2482584fd17220f7495680d305262b145a791a9001e15225c8cb97035606bc0ce81a504d630ca4c8c99117fa46bc5a78b910e721bd40f18bb8932326445dc4be5894a448a5d5c42706752e06806810096ef13b45c04b3f87ce2cfa5aacab112e92cfe2778bde965700f484d440b895a102c3acc7590ee92a7634c812f091e2ffa529c2b1219e04b48984a3f8c3a41b24fec4c1099a17224edc6af0b85258e4b182431115258e12283bb12c52766103807d239d11ce23983d4921f13a448746d5a4924952092c12503761b522c0c5811655263e68082111a3d24f61c692730729245e1118cf09227244c48b491589c2495a487c03104424b1a404cf5f07323d9a3c4c1d704751ba6110831489ff44d40bd40d19a2a3b2c72382131aa9003e01881db0dd6405c0ff822b0a3a13a4377904b0e16400c37a81d1195648cc0da869501a207c4007804b17ca1ba2068c4b709fe09543c480d103290a2634c8693051109365d582e7122a24f44c79203006220245bb824d181e243c4ee424d972e0b9c12648099756263c0189203127a24545cb82e505ce2a74607824d93b227740e8824d03ca20248e149d985d227624c7c91505ca0b8c59f8267023646bc6078bf5051e46ac620493d922a2eac34081a505ce0ba46008c1918822cfc08d8173235e24f45fa821503ea31d44c78b5503f631b423f8489147d243e17382e5236a31941808bab172e099c0189203019e074417482e303b61bac35981e513b630ac140890e922b294c172893d05c627f46158281122924f65cb8c1904ce24f46074c199756021c1109217235a31d2529c2e505ce294a600cbab043e084463a91ad17e92f962c987c6977f00bc0a68092971713a490d81e296ab0e0459f491385d6244a35ec0c5112111568069144862b0c546ef8fa707de3f1a18ac45507f60f947cf41d389f609ac289878b20061c2c0f8800d04a9001e0038bbe8013074c03686b2800f2f946378c7300e20c545f28c6f06f632640038387198a00245b4431596aa0c54637833519121af464c8379198a078c376900f17ba01c235ec6bd09c601c235ecb5500de0c546378031000e073c7f686f3066a322417e804d25be1af40278046862b2d54018800709de3fb43798737062a2e2c66490bf194e0fbc0264b8b880a0fb49728b8a800f001c5f28c6e966f0d340384007966e001c0388351232632ca59bc007166e331410f8221042a313c5aa8c0100f20dec64c90bf194e1294253833523262f8c6448cb302e60e642078b8b07ca2bea59bc007217e329c18081cf070e2d540188213043a300462789730a52077c64c857900e2011c026806f09c625b428892df0f162cdc3594007800e300410a8213198a30645aa47478e8e2e2260cd2e317cb12942538b59067a0cfc6348c88800f33242768973193230e401a800716aa01bc5f28c6f080a44145ef4be5806a4b7c27681cf23ba25cc64c82ff0d662f9459bc04f18e5001e6648c3925be001c4b98c9905fe4b84276807925d2306497592e7166d4bae01a84ed23b94ba603c803512e6326417f92e109da073c14b820d0a324b9c3bf91dca5cf25b403852e5a25a329a61cc007171601345bf8b54800f33242768c4f043a087c5aa8cc5222208a45f2807112da4b9461c85f3000e4472972c34d25c70e1c63752df819e033496f52e18b22163c96fcc19237e329a1e5c58f07954b7624a81b90c712676246899ca5b7177421446698cd2199c1e0841908da4b3e3b487608ae70ba42b9868e8287050c96752ab80764aaa964c46108b60c94964439d87460e7481052c9a5920ea2966c32525994b5e0a290f907b24b5a96cc14525af189c153404380860c9c3d947c38bba115c3e152d595be235c81e52d389e2162a968c2f904954aee18384f1257549fe33a867324fd4b3e09f802a873b068c1ce8480a59b10ac21481a90d060ea2965c3a3074a1a0c964c1a9086124de1d183a50cfa24da963cc1303c543e60a290f88c47187c31184d8a58b15a481052c3815a0ea2960c0450f654afe341839b08614af602a8890a577149c26c47518ea21cfa95cc5870d1d47261ab91c8a56f15a495ac6ad0b154ace2ee8600945b40745165067843e419a958c41d098a1304843801f06ae0ce2957c41d07a94ab62c88252a55701ec01552a980ea01ec810509b81ba00aa181c303062e426a953c7510f1d4a961f3877aa023146c1b349f38ad2404488445af84d6076c4f986eb097216ba8d2d1a523ce4082951c5bd0b7e1cd2950c2e70bbe1a3a94fc5dd0c0535660cd83a89a9f353c6ac83431ad14a762f2842ea537168c13052999506) (ReplayFast.packedGroup 6 0x1e241dd83af0fbd2016402880110fa2a7443c48058d464124402887b025e2ffa824c53d0fe22a7440d502da05a1fc4158880ca05b0abc15d87f490c7203c43182b7108940ae40e8861055e214280bc01b09921eca3c4c0b70aea1e227fcd2cf21593f1e12380a298671a546194f5b828a3d6a7dcc2a7054614c452f4dbd827236f41544fb7860a1ab485b4f9f8bfa17fc3474f9b8776231a627c5db0a0d312e53e83b7118d1e9e85a87a71896313a7c8c3f907c63e6a7c7c3f507e60f7c7d04f5b83b2075c31382aa9e3306dc0da87dc9aab125431d4c41a4fe1f1241bce1f1e86085475545d78bae3552418c6ad0c0520b633e865e8fb31abc356824a860b20dc3ec830510621f641d68065105918e62d68638906f0ec44188c41077620da76cc5df04fd3b2e34b84ac9cd3029c879928c9cc30b142e14e4b83920be220cc3c10832063483747998baa1e626dec6710b85061e0c38ff88f330a143cc4d558782417a6a8cd511ac60fb46b84d1fa056422268ac3e51f3533261ef8dbe8e431c841fc83e11e791c3e2cb870e998b0d447c84cbba10647da65bc2db229e1cac5e54cb381122ffa658c2211c61329e1108d309947177c13d470f81aa0a3c12b870f20ed326609c82a2992b3d7c1a18f7c99130cfc1a68fb886d3004c3a7836899073e3c1a38fa498eb073c274851b22e63fb2639ce41067e392a637cfa31f6e0d0c7ea4c6d8d2e40b25f4c69717d131962ef8c3698c311948e245d18a021742627cde107de3f22183c6030cf61972182c305060e251a625c43324d5064e15b819298830c141838c0e987311645a58430986714f48c14c2b834206640bf4c199f8a3e8c1f68fd8982b19947c28ebd042a38ca332cc150cca39a260ac211043e3b62607c56907453006120820a97fb066413f410592b21ee4071810497eb1a3c23a820097bf113c229892a97a70df48104bb984fe2e4628285e9238d2e161599182810302041ba4b778a0a17748e34ab98ad22ae2291c5230a4a1a3a5b3c45302120a148b64b4f8b3a1722534c3bb113d297682c8934948319c42d54a3d8d4e182250fca1f116528ee52e8935050229d251cc3fb09f927d62ce83da93231a0c33a860892b749348708e4709ba391241dc5bd0b7e13623d5ce610be6399204ac0951fb51db68ac876d1b5e0fe46de476d87f60ff47ad47219e320f8c79147159b920fd46e146cd8d9a377c1fc8dea8d9b0fec2028fdc8d9714c415346c780660c42340c0331075184e2ee842c8bdf00dc18845af89c213ec5f645639c4617c471345498b3a4aea27ec4ef0f5513561d8895a872702b49624367893e0e520e9c59103a50b6623888d685a30c9496142c389f64852148c22903dd0a2604185330415080694a83da83ff167423883da83f70ac486741eb8d560b2c83f41e9840e02c48d241e7898613442e4411f94d229e415789f080970b9c1718912801f003c5a78bb9023e32dc8d68bfd0426012a08fcbb9001e2d3c110804a801f003c025c1ab035e19e40ce81a505ce1a1c1718c330c12244a007d1af17fa2ee4007824d042a0e1c65b400f801e32dc025811f0caa467a025c11f1772012c60a803909de003c65b8c4b03d2079c0f5821d1fda1bac385901700da0a3c10084d520ee12e46518c9504ae167423880cb07b507a65dc804b182a312c0078cb700722e5c0d581af033a06941748b4f22222ff414782110b5e30ca0f3ccb11772047c01c84ef0d02069410e8fed254a0a2c3798ca3170a1b248c285ef08fe47a45fe411f977232ec08f81e91896003c65b81e703d746b45fe41e789de00e45bb86f30e6e079c65886eb202e08740258c15001e32dc147907706fa32520f4ccbb007213bc0078cb705ca0b8c8d68bfd04263fb4379873703ce32c432c81e9080a47f45c241e9801e32dc8d68bfd04261dea0f3c3ff17bd047e5dc803909de003c65b8b4f023e312c0fd8cb10c160ffc914411f801e32dc174911117fa012c60a803904221db414786eb202e41dc1c08c94809701241858267001e32dc0d581af0cf206740d282e70d0e0b8c8d68bfd18661814109891280930b941738bd0801f0b9417384fd1976003c5e88c14801f2ee400790170dd601245fe84e700724122007cbb9001e021c0248bfd09ce0c2c01c821502363fb43788721009605240b98175189632c414782c2809701245fe821509ce00e47f686ef2096003c043830b023613f465d8bb5042a18ac6308c4b051e18cc26a90771962328c4fa8c94801f01245fe84e7169e00cc10d8bb9001e052460691a8801f01245fe8b4f1772012c625806d043600cc28e84e7172e06ac0d782d9033a069408f9017168607fc1488293045a078c86e86f30d92024c619826b001d047e17282e30f2a2ed431582d080972f4c80b86eb03c501260248033235e2d3a024c04918960ba417291e7192a13f465d84e7009646bc5a78bb900de088c28d81e321ba1bac379901f0d920d9c04984630572461426a8ca28097012462582e905ca479c64a8b85235e139c5a7822300de053404986c90de63fb45dc404985d20b948f384fd197614dc18591af0092318432b8392809313f465d82e905ca479c64a8b97235e2d3c0f38b8503d20ab40d581af05b206740d2814902fa195c619826b0a9201241108bb8809309ac066806f0066146c27382fb03a2))) (q (q (ReplayFast.packedGroup 6 0x3a3a07cc0d303b2075c04690a90f12009400d81f501f2073405187db140207941dd885083cb155c04641cd848e07640eb808d2152073207cc1d903ae0234854878903ea1fd4012801b0576084410b8219108a090c05187db1a020eec2ab885081a703e40698243048a04c63e883bb103903e607c80d303b2075c04690a90f120794123880f0fe220748168a5303f6183430a872510361c0c8008815018a04c20f2c1d903ae02348548789101e1fc43e8902d025a029c87d90cb0e4906de3c48229049503e606981d903ae0234854880c81a707640eb808d215203e40db884501a6091c0e6c851076a019442341b783b2075c04690a904861f6c1dd824510a103e607c82430fe603e4062882903ae0ad4123812d011a1e2487d90c90e4a1c5c14a860d036e04c443c83b500ca21b2098cd13093204c475e814f1b2906de3c490fb0e4a1c0c800824710e60ed4032886482631264540836b128e197c591838c81f3075c04680250036028c67780f90f9e0eec40081310aae061e0eb92671c1104c604681d70aae280207cc1d7056a344c04487d481a7006c01280a303b2075c04690a90f1208a4175902d1402155c125408d8f12076401281cd03ae006c82f8807107a218c04680f9030e09c40518cef025206dc0fb84630d3242dc0fa906d0c221c943938e9f1bfa344c38187170f4600c48009179052a18dc3e587fb031e034c09886f906d608c40f28eb70ac20da20fbc4950fe906de24a87f6830f132426981b70ab6091c3c48807072607d40eb88630992134c0db855b01f2120c41e905f09ae161c0fb81f9090e12a442f8ebb0276061a0fcc1f703ae218c3c48807072607d46fe84d3036e3afc27184c90ab614dc0ec8e9f107a184483680f90906073434c90fb0e4a1c9c38b87010f46457c14a82270c6e034c098808700621be47f881e103ca431c37587cd0d6507de82f88070f120e4c0fa8863107a03e40fb90fb0e4a1c0c800849110dd07de3ee83b110b106de82f87890452075c40388631402027c1c981f5049603e4241883d09ae06dc3ee848709520ec442f8ebb10b204ec2b48186836f1e24403839303ea075c431905f0452280404f824b107a03e4308848309ae43ec39287030e2e40048af8295031e04ac118855d092212a475d886f10ea061e863836b0746066c23d918d02fd03e60468863107a201c82f87890452075c07c8187108a06dc29b853d19de214404f87db21320ec41db84331092211c62087c5109a1f6421e8852836f1e24403826f03ee07e482f808d030e211407c8863107a06dc7198f85042635147c183870702027c7ab8f690fb60d341d8874684df417c0468187108a03e4431883d03ae3af40dbc49b109e070c623418781f2218c41e88070f12132426981d703ea41b46fe8ebd030e3b042ad83830af23acc2778ebf09f60d346178b88830f075c4318789100e07d46fe81d91d3e052441e84d7005233bc29f81751b2a03341c28ae11d66494475c40f9811a218c41e880720be1e2401281d7003606dc3fb87f503ea184407c8801030e3f1c67741878c221a645c28187153106de0db808d10c620f4403905f0f1211bc42281f5025a45e438e871b0e2e1b7438387b5251a30cc3ee8861214209ba237c8070f1220f45e587250e2e45e41c9c08d104d09c643188070992134c0eb82470ab6031450041b7a0be201c41e8863011a06dc3c487f70ffe1fd430781f522be04cc07c871d0e361c5c40087230e0e1c942379001216e0d741c987fa836f0234431883d100e417c3c481d7036e217c427869903ea43b455782211bf906de0468863107a201c82f87890c1e04bc0db884503ea45e438e871b0e2e1b7439187070f6a4a342378c330fba0d74430839304df400442c41b7825e218c41e880703ae1a640db8bff24c6311a046c1d903ae0a8c09c8f5b107a0234094c49504dd02360ec81d7054604e4046808704e204a441e869902560a943068f5b10c62ffc31d8247100918ee54c81bb0fc502360468271900e04a441e869903b2075c15182a50c1a04e47ad8863004a006c05190b719de1c9c3d1863b1aaa09be24387fe825307640eb82a3025604e480a8f5b10c620f4403905f0f120b84012801b10be20fc3fb848f02521f740518f19011239a4684826f1a4104a682f81d903ae0a8c09c87f7107a3d6c42f848f202a20fc152860d10c6201c046812920fe218c41e880720be075c1388ec10a7a091c4304271a0be1e24431883d100e0b840ec822d048e218434a853d0c763bbc85a87b4825307640eb82a30272021c82f87f7107a3d6c42f848f202a20fc09582a50c1a218c3c482e107123bb475e8e8d04e208b434b8128811b218c40384c909a6075c0468a0090c720f4403905f03b2075c15e82c110c632643fb50cf8c1a183c30891baa16f1a648fb8bcb0f9d42d61388784a07f173481f485590aa121c427509b8ba61e12841c1d9194540560ec81d7054a0a8c33d9014a0ff39cc6f882151d1d41b63c481d703ea0adc739505f8486091441a83bb0fa9208e0ec827b04f219cc0cc82f88fd7201c15788268fc3201c41382b50fe51f7e0ec903d09ae132426984cf19461faa3c4c823047e1f7c3c483b104821f82824c48510b51e263c4824110e51f1e149826f04e21f1a54ec447205121f694582cc90f71aa48a547df9046) (ReplayFast.packedGroup 6 0x27c253853f950a0ec44634517806a4472175c4a50946032c06783d7195d09b6136853f225a05cc07584830cfe19dc251804d0c1a0bac28b866709ea13cc32d8b6123a62d72333d19109522d42175c48305d5183689680eb009a2d341ef83e907ce2d445b091931681158600b80230201145e28b856108ca120c02682eb06f22d222d3c3ff18cd15860268b4c8a7f279c251848513d509b61368483034e45f4253853f090a121c58183b111f514fe25184a70a7e0ec43d8453f91ea124447e426d8906067c0d3817f030245f433f8677094e19842ab838711da09b228fc4a3094e2c5457e45178a3e145c4b98933178e086c5ce45178b4e088428b451f96ba2cb45a6821508ca27e228bcbb308ca2eda20cc6e322290bae0cf81a702fa1e04075804c84db19fc33b80eb009a147c8eb878083f3163c2c88c67237e30420dfc447214506de3de87230f761d8c20c41958b124ae2095c54f0aaa1362094c5510ab21f9a069c0d31246114c52740d3888e112449240298dee43e200dc7d5005220bc3c482e1011a076401281d70036029c403883d025620a416382cb01a6209c3f980a3025a06d404481291a1e0654688810704da09e4412412b8d4a0bac403808d055a47dc39587250dba1c5c09587f3059a02247ad84ab106504ae4038789011a0b24413915f15d220ca094c78903ea023415687090e3a0436118866d222900a63ea8029048a0eec41a40298c5620bc046810d00520b4c7ad8128805300a47ad856080530edc095862b092200a40fc88548053120c26b802906d604ec5d4851708f504ae2488866821b06dc417810d0256126c1b58a8102762ea423d860d037e0edc29f41bf905e023415681bf109a2a6229fc4d70052215c28bd071210d04ae4148833037e02341568c470a6e04aa247c0290042009400d88130a7e211a095c84b0f89043641785690c56023415682d303823d6c08687f70ffe311c84c8537076e10cc3fc92b51882200c21e87fc821b023431582d31eb60ab40ec81d7021a199c30690cf0c1e0aac40d812b19650436046862b05a63d6c0e082ad0f120b8440c8089109e217c34b90af025e0edc24784330fbe145c7348537107e0434620885c909f070404682ad03b2075c34c8a99196614dc09582ab0ce21f1240cc08d0c560b4c7ad81c10f12029c15680290042009400d880f10362a6484c8537076e10cc65b881318822062426c5370f89212e35886710d520da2424c61b18911b0e36191a8908b398412548438886438a41dcddb1fce370a417c7d5076220ba411c3411ab5207e12282d68cdf247c48e448f891e19ba40ec7fb02f9205e338913c902b02d4015480d8382469a3a1c7430641145e04682ad0ff2215c89d8bfe8a2b01145eb44af8a2e12bc28a480b8a0649c22ebcff90bad0c16182883a900b0c145954801860a4aaa311c3050c45050e182814289ff0c1427f47fb860a44d23fac3051e891f9e18292848fc70c1488047e1860a4a8a3eec30511bd1f6e1828c868fa30c1489b4735860a1cd22b7c3050add1f3e18290ba8f9b0c1485347cb860a41923e3c3052085061618281848f470c1481a4727860a3ffa08ac3050229172e18285ca80570c1401544d9860a136238dc62d09611be61a686c68ccb08541108d048c7733b410d8dec8c6f39d41098d0c824f06ec0934561890e20ca2aec5dd08ae30da29fc78910ae4324436447383f2212a115c1b9045511be0dc8be888c70fd47c843d3815a2f4a1c9c45725010da65b6808c830f135c0c342958a0a2eaa149c5a508e509c630d910e84df13bc48a425d89c62dba116c13f07a502ce18282290f1202ca115c697212d07f6175890483f70cf48bb41cd850e31fa0c3c5e304b904c61fe925e81f3139c2a040d38f12209c0fa8806811b02340c388070f1207340fa81d70262076474f8e7301a603e40328ea304d6210c1da884083f31e2443a885b2192205a069c0f901a6027c069808d03b2127c7f9827883cb04cc51b41878d520794069849f227d04c60698131013e04c40fc81fb0486061a0fdc08d026207640eb90a9108e0ed41238850830f07e40fd808d03b2075c854878903ea0abc0c388570aae0ed481541fb83f2023426b84c909a6133c5b99187220e49120fcc0650261061e0eb8cef030d07de05690208263073409882af100d04c6098808d01f21aa406981f710be155c81941f7826203e440780d3011a075c2ab849f209219920e6c1d903ae023485488268263091407cc08d01a6442c0db40d381a607640eb808d21521f82069c0f90fe206e40ec81d7011a42a4406812d01a61e2417081311be2382c116822b03ee207435087c71016208c0e641f783b2075c04690a9101a382c14987891be208ac11681f7101607e43c482e103b21a9487d872b0e4a065481f878483ef1e24115822d05c207ea098c0f903ee04c20e4c1c9211107de26b84c909a6133c123881d076a01948c341cd83b240f440c878905c2135c26484d3099e203c87d872b032a042c3f3413181f21fc40dc81d903ae0234854880d025a034c3c481fd004a006c05181310af207340fb8d210aae2e2c77741f78f1208b43e880a705c20a4c0fb880b03f71f1c35281f9848a203a0fbc78905c2076481e8819048a203c35290fb21061c9484d881e839b15e400d80250146023468485571716)) (q (ReplayFast.packedGroup 6 0xbfc272858f0d724172008c4e50a360bfc232858f0f0612fc3a5875700211ede10f87b1843a35aa3c0ccf71c9e086c700474f94fe0ebc53d474d842a386a3a1c495090e26ea3a0c141027a00aa399d00f095d109e21391528e2317ac94b844709223f62175c24313c102ce059823a80bb014c02e805105d51c2606480708dcf056c03846b3885a0444080468f8d1e1acc6ec83ff1b7d1ace1f383e91b911a3e91c8de48cbf1874163865e8d1301fc03846858c220ae496e467f89e2093c0f385990b3606542ad46778bba115c30446678d0614140fb83368c4b13a40ee4007800e202a0cac007032918660038f9e8c1b001c94d4523800e148a300c00717e9080600382008b67001c5c045a3800e27622b9c0070ae5115600384548b2f001c94944b7800e23da253c00723c51296003929488cf001c94743e3800e4a821ebc00716a50f0e00385a286bf001c8ad4335800e458a190c00712ed0c3600391208603001c3e442eb800e1eda0fcc0070c31075600387ca83a3001c31241b1800e40320cfc0070d1d01c600381b080df1f9c302404d874e23fa023c031005e35e2009c5a104f9001e023804d008e004c25281d1000e2ca46618b51211e11642f5833d00e225b49258b2c800f1ccc023801305f6067c00384a500e2119c270817507123fa406d806f17661c245e38ba103aa165c66384590c1a2eba0eac04700261c241f08bba83a3004c0ea81d1155201c20e8c01303a2138403841d19732004c038834d061a1cc4807872f203a1ccc5d9896d03a107565968047033e07543888b5c83ab004c18585370ef608545998973071d069e25c84b706ca002c1904047802600dc0238b1700e1011e398900f0e5e407403781a70026067c003807112da13842888583178e011c1be8bb303a317b45d78cc7177648545d241a7966e004a037c013166e2d64009c19f000e07441c181f903a2067c003838506ee004c3a08bba8027004c03783e303f2069c33b868500e218042f88b0880df004c0e8819f000e0ddc19a81a70d1219dc25284a719223354650840f073201c42c585831609004e0e8819f000e0ddc1c28335034e0f0c6488cd516c2328465782fd073201bc89691bf168e0c045ca8c2505d61d3c01781d500e2004c027835e878707e40d386770d0a0f0c896807108ce18042f883fd16110f0e0e8819f000e0ddc1c28cad19262d344878bb683f316cc0e8c3c318d6331c62f81d1068e01c20e8cbad033e001c0e8838916821c44017807112da069c63e8cc1223907461e18c6b198e317c1eb8c630732199c0d38c7d03f231dc272860d03a105e60bc8be283a31a2433b84a700e2162c1a381d08c1b146c1cc86890cee129c19e80710b1625b42c188710dce1d0c3a6800b06c90f5e1e18c6b198e199c0d38c7d03f2067c003897306fa1ccc5fb8c771682086c28e807112da255c3ca8bea878f00c48d843c3834e10cc3064301894a129c4aa8afa83a3160c57341a78786069c5a0873318c6067c00384a50cfe31ac1c4908f198e116463b85eb18be01c4023833d09ba25b4289901b0bd9069e0e883c318d612940d387ee83a30f0c180804d005e0742180c06f00da0f5a0e8d0bf0786319c0678cc718be011c027807103a20c0435986eb04ba2eb21e1c19f000e42fc2539193066a00fc1c284f507061ecc1bb833d00e2011c57a896d03a20f1c026802f0f621e046428cb9192e013c28d84dd0b0601bc1cc83c315fd1ec66298c93195a1c7e2f683990e3e1cfa3c0c19f000e0cd41c1807115ea12943c08c8f0b0625aa3c0c19f000e42fc8c98335070a00fc1c184f506ee01c43d98af5078e01340678301005e011c0e8833d0796013c3a280130da201bc5b58c30878f12942538b5116ba2d245a683c716891d0665c8c97121e2d42399c19f06fe001a12bc59704ad1c265db912d16c91b8e21a844912991b86575843f129519fe33b84a50d0a10cc30487ee8cdb10d4498466785f60bf462f460d8cee129434286010fdd16e6110876e8b4f0d0c3b7430f807a401207ac121006e03d4187451f881e0f2c3a08be681f700f407d43cb881e1ad2008d01100220f2a251c4ed0b710f5e631897317ed09b64528487113d069e33b86850c11067e0d3826d0b4e147c1ef83d7033e128c0388af5232632e42c191b28b4f147c1f383eb033e03fc5bc451f84da42fc0cf851f18ce10042d3451f84da42fc0cf851f0b4f03fc5c1451f84da42fc8c9873287af199c2ab819f0dc6128c1d791b284db199c241867f0cee129425184a70cb61834939837900460f5c136851f195e0f9c63e451f87d2169a136c6770cfe120c333865b0aae147c0cf86770cfe120c333865b0aae12241364667833e19b433390308cdb1214251849309222752306c19f0c1a19b437183990dc2121424984a3075a26ea371c6e3091a1c22336cca107d219b2384c4a3094e124c4e346e18dc20fa41ef83e7192232f41a98c7c8cdb324c896866c8dc31b841fa83ff0cda44b46528c8106a6319a370ccaf0dc23242371c4a3094e12144e3466d8806119a306c19f0cce18348184667833e128c24a8c588c1b155c30684890a3d18362ab819f04db129c4e683af1385069e0cf84a3151e12244cc419f8c1a120c0d3819f04da05f404f84a3090a232c24284a3094e0ec4543460d8906069c0cf826d02fa) (ReplayFast.packedGroup 6 0xe32450c9c9076222825d0c73507512e7633d867d0a0d2e667d984031f552e561e7845a90871a7c4214b8ba43a00bc67d4a1d91620ec450e4b89833205ea405c34d1015017600e805c90870a1c42141b7891606da27fc08d09fd0abe157916690eb0ff443a40138b52004a3e0c1b90f812e1608790ea8cbf1aac32f41bf8d3a06fa095cb8502550a5602c8294845b187c1164b85848e006a5c1c06300be019400d802a836b06d465d4b81827a30d25bcc2c51b792dd61108b8a96e7110c770451789f6145a529c7cd0a0d0cd68ce8289066a05bc1c5487187e6294a38acb7310e21c525b9cfa31f52100c6e04a5387f2294a5a6c59f1699111622286e2945709f45158726927f0fac49f8fa096db09e413f81d90bc51f8e51587e296d7038c0384b659e060cfc7824b6396c6449482e420f8fb6083a5b0c11508592d7603085cb022a0c84218420f80fe083a499d09f126642c43474b558bba28f25a9d091012d2d46230800e924b24940cf42bf93e20afc4f0422b857208aa5a7c6a90cc12d362ce80e894071f9c037863d033d0ac61588a02857f0afc4bc4b498cfa19825a3ca1b057e25fa43ec87d05ad0bfe17f8c74968b02340c08183007a1fea5a0ccfd042e381259bc21d0422346a599cf0b1c3e0874698499f834202143934995932a0af44cf4b09a35a2c22596c2b513292cae1ec87a69327309c5f7821117450abe15782bb13252ca66938e1704263a8a591cebd1a8a084c71945818b02046a58bd259162e34641088cfa962f085c10e8e02962b0d5c6274b09974e2cf41098bf08d2f1a5c82d49f39ab6084c76641278212049a413c301104d0cee4f99109003a0cea582c4670b812c0e5818c8919052c0e1a583451989165e2cb929d09b12bfe01b8cd695fb3b241098d5295eb0d2c81b4aeb8bca141a574c4d9120b17944824ae79da648bc6b34ae185ca01c256dc08d060a1972199c333043e0ccc10a8ebe93831d0c8f989c095a319e4345858a93ab12144ea4acb9d46385c10a8f108c6f18dc6fc4ac98ce6301a55dc0390b5d280610a82211a390cce1998e06931f28044c78217043a382255ac221044638aa3dbccfb0f6e350a558d2411da91d462f683990ea12abe7418f2b1e6a2a0629080730732482c2f649b99d62084478849af867e03424d3ca81135e269c15b89b88f633dfc3d88e629553087469b4a99843e08846934a8999fe086c7034965a4ca2a2410d8964951333c410a8d10950f3d0c6538e1e935f0abc15e89ae95030aec16082b515952546354865c92732a044a8893905062502542c259059d2a069028281050e2ad24ffc045249d13ae27584ef13fe39c252dc4670b8d294e4388de493a701ec29a40bf817e125424389d28c0b1a0c33a86048c430b940cf81d183a2188251bc687035610ba4bac67b12e9218643085a2941f195427889f98a46156a4eccb7707510a7e298829e92eb14d42f1444f985a25d4227894e939f189c62249c796ea40e472646778d5e19da4e1c5590aa2178a4ddc13d00e2037c15547cf88ce41aa269c4d30992156a2f0c007067217843e7429f853e08224dac36f204125de6b485f31ad925ce044899a8ca307140be46478c8e194223cc47907a925b62f1819e92ab1334843494d9c360e6470e486790ce3f8a49fc4010d1d24ce3478405213d149629286218c421362492cbe50bca13620e9cfa91e363bc47d281d31d29247e4608881050222f2411c8231a9a0d246a94823869e208a48ec91d1c760d24722491d869e0d047264915a5061182482c32b0a0d22160de888491ef0c1482348e98a7a234246fc3af11d102568b5809491b70c8484346518ca2067a46ccd310be234d2457d16112bd2296452840108063c8a452cf1d080a3d2a43cc3ff1b4d21d620284031f4521ce22988f890e30fec1fe83f71f5d21be00383368bc7179c2f184d888ff050c23f486d8d9a3e9a433c40508063eb242cc8591a69219629484d890c739046c184011cbd0a7614e807f139d218614e807090bf1914327819e884f0164213485d80fa02e242dc9b5056a2b2226fc4df10b63e2c2fa8f7c90b717cc2fb8f8090b30d34694485590aa3d641a48f5290ab0d041a78f6090a71084038485193961e3a427c59d255d21363f3860289bf3c4c78785f11e15074e2f984df03a5212e03c8fb9040d211e03b80a2907f20942ad43ad875a236a41ec1a3033605fa419c67b0ce2180a40cc833103226c2419c2bd05762702417c16f02c601c2414cf9b15211dfe80e901f034e1dfa3a8c7510779209e08c8070902713e440948258fce075240dce2d073238aa40cc2c115b1204e2708bec9017138461786c688db34fc1cc8d3c882f30dc26384f10fcd031e06d802a8183031c0608070882b1ddc3b987630ece105420b866b031a11b2403c0512075200e27a8b4e8fff231c44080ed11291ff63d1865a83f707ec45747f9822a10c223ec14308f9076e8e581da8fef2ac449f8b548fe72b6c1408aba83f707ec1d88a0e89db13b45b747df86ee36823eac1e308461c6a3ddc031181a1eea3e5ca7112620a0452d442b822a10aa3e4c52920c51eee0188b628f07088428d8b8a8f030f0c131474f8e9e0eb43a783b515111d5e3c087571aba084c7674757842a088468b452f8a5e0dd235cc6330961139656888d8897f188c23f44658a36))))) (q (q (q (q (ReplayFast.packedGroup 6 0x92a141c28317a52cde59b8b2288a731d4229892e99f7389c3b78f22993319cc64c45258a4a0aa2633cc671e5d17c67a58f3f0be23d1a677ca75050e24d25f3c59717ce3ff44924ced96d6097a66ecce51ada0fc46b041af835e1a2c8104cd7864e15c41d14cd5a0420e942b8833899a716a40738ccc8cdb33043368a7e900f201c0334ccd902a29ce39a902094e30a640be4a5587ca0ff47bc45d794c229cc52a85d714e1329e6ed8fd907e23f1264ad0a50276329a42ac855192a3d520b4c16902ba0c02664c01919992fd65fa8cb6938b13844e245a58b4a10a2663c1c71689331640a83a899870ed405f454b8baa04242a54cc1876a0edc4664cbd85ca097a240c143090126d60158815136932ee28191c6997311540bd4caf995e060a65bc8d1112a08ac45f402980520982659c8950776266a658c1c709fd114e2298096995f040406c8180995b057c0814ca7a11a429426684be97eb0eec05f49d1809e002240ac0b1102920b633a882c8e1f2744387876f17e922661d78898992f01b45df466d8776230a116c22d04bd05ae224866c82bf05ac0af8070810b021408a4be78cfa2f9a1f3cc9707ce32b2501cfd1194d0a9650182a4995b38fc7244ca79f3a0fa47d94c979cd64a447214c4d9fc23eac1f68fca98332a542438a8e94073e3c50183ff192d280e7c78a031f512a7e2428491153d051e339814688c740bc3f742a3989a235c15142a59832118c7d783e11f990a8e15282a30b4a334a652c13b08f5051e33d868312490396072814687cf0ffc1f38e5c8e1f39547018e530e1e3842650ce2d23c237f264cc67b0d061a1c4924c9787d23e62649c097125a0a1c5364c8399061512648c51b0dc512063118480991f17d42fb8d748bf31a742fc4283812e29bc1418a58991b1e8c32e46898482297a03ec07d0d1132261268b590d9d18960488fe8884712c421186249397272c377409180320242643d0e710c1318e2cf8ca2968f20645a3486f88b221bc2184aef876e23024dbc01f01722daa2b2c247003615942b388f693430c9c197845891530af4585487f915221fa150c2a118c522a645488aa9303455c48c494b91260ec44c0490783823b2a452c51d0dc51e7e53591f1012d03e607c879e90f322946ce88791b5907f604481fd1342241c14289b692932bbc4a5828715a5221e1438949110d321644183b71271320e8298310933f06a44cf48b5915622d4143887e86570cac29289249903090414447a98f5217e207cd05301f131fe4fd8f209597386c6fd8def1502387248bcf1d16b2388210cc91704322b2a63ecb591e052b962738ae520d131de7518f071cf22a0478247218e423ce2371c4e924363fb21eac4a507a91b8637186e0897713a425d4c75888e025a639cf1b0ede387a635c0b90361319e79985f11e6d318e298862898bf48f469a421b9b2a336c10d8dba98b3217c8444205840a08ea622cc4511690fe61fc8d9d07fa3c8a629c583095d31262f1827e988f442458b429584f60a5413c4bff8aea2ffa619c0cd04a1109e13d842704f12ac66198ab1043e085475d4c339866398a5ffc0b7047525261d889489553178c13d42198432087c6fd4a9989c2139c7a643f987f20fec6d649b982ee288a48bc9b91c4916ee2dd8bff155238922ddcbff1532245a2dac07b071512ce2dd84b30b6931161d88a2091b3236469c4c3582564ad2127c7a5049d08d603c823523b530ce70182191c6130c639a81f6926324c421a892e985f091c4614c2d8bba30da614c089095502ae05590e6984b2dac1324bff9a4e385c1108f1097571cd41d149d5892612444ea483b9fce20ec1fb8cc890773f9c68a883a90e321c438a4afd843a35ca56ed23b1f112b3e6a98e4504423ec23dbcd4d04263b1219fc347067e2bf23d2c4d117550ace56782b30f4a2b721a5d26d06963fba3d8c7b117fe1eda608cf7f0b063df2567cacf05651d563aa92469203116c1ad48f192020ebc1dd88f0957b042455e4c0d9caa360c1f88e64980f115c93b4bff844632c24c7ccef131d2fde80e876a97eb3bc47cc8f950e1e3b1a5f8cd7b07f638a25f6c6490c7a25b25c4c3b1140d05c60d08b8882cb05c40b280709113050c24044d591120eec26a4803898e177496d8a3d10052fae0ec87fa82c305b40b08070961b0b9c5b58aa092eb1a0c4ba44b784ca45bc25b490192020ec4586442d822a10b41ab843096d7037c5b549ad884a107c1ad485b935a216c92e4be9a05e0d5c56f4be7920a1e8a49fc12b0a0f159c28349338d0e19e4304468f92661a3c201893e923b24746394ae189e2148c31e855a81c72b042cf80e301be2b841304be58d4e180a5ccc6830cea46624b7cc2912de2e624e6c9cd0776226a297c52f0a560f8a5e9c3c514dd231664683bb075e2312340c6810d8d29e663491c70ae207da514c287012d223e16082bb14f1222644783af111122c651488b08b2f43442cb4baf80722eba4b7cc2912de10047f04bc78d4e21325a3cb4714092eee51b892492db0b9c4b64bb79ace05346ed4bb3a10e1e9a57fc03315fd2ebe018803519b926ce046808313664202514c3bb14512eb61d485ab8d0619f42d587349703479c1c74a0387ce3f224e8cf550ede38c24d9cb81005526ae3538a02856726ac4e882b313652eae262855a974b084c3b749c9a576) (ReplayFast.packedGroup 6 0x474097812d13d6277c31392d906d60e74607832507b1047635282db038206d4360811d122102f60c780bd02b119a658b86688fe3084c75745638ac617dc2fa8e6e8f0f421c1524769857e137a334c183176e08aa311c583069a320a2e6c6f722f6406220dc10b0cd10b4609790aa8457173412388930fe2106c115894b06320b448a089b50122188a3b0c6030b1617662ec85db025506462e9860f078245d43b087630ed21e1c0c8906e9127224c2e6c5cd1311224e1238569129517361dd8893048e01946aa441b92fe35541db8d6085a3106c1b589870b9a08ac4c486a10776224c96182d112060c744c281bd087e12b420a83c1130517361b5898706da0ddc1bd8379130617341a992c311260eec4c492b510f61f144c5898d0d62183c15f880c8b9b260c48184491ace3f5c1aa83a92586458487388931da60eec28e8b751cbd106e0fb83a311260c740e083b7077625fc4c48325045626141a9898310f610d44c68ecb0eee1d8c87b897b1206402c632898a8457091c44983b71206091c4a5889312fe08ac6b48623083508ae4bf8433048e252c2e68325045626122e6c569048a25f443d83a306d628c415f90988457091c4a58569048a25f4193822b16e6262a115c87b08661fc461a92b50d5a13142ec85370c4208aa20dc24506b625f418e8325130a10fc08590b90eee1d8c20d900b0b9a30dc4c54d698ad202ec95490748c47120c2b487f11ad20dac1c68a7719ae0c5c3114d69930e12144c14d61848e224a623cc470f61356e1c78b498512259257fcbaf15fd26be4d787568ff317743fc44198cea2d2216ec2dd014e1062210c401177907fe19081fe80b3108402c4d59893e060a456ca17077622b2074c1a301d10b7e16f82db15593456210845e983b127c3314a418ce629025a3cb471a2a26a2298c20b040e14c460e4bb79ab245c45db4d599b6a350c0a78f7a9a3710cc8038d1b0cdd35564bf83b5131134e61c383850cc533be32786450aa2249208cccef1fbd016602c81189987330c4e04d1b8bba181a68cc2710e3212fa506c41f11b50a861e182a1033d1b2e8dc8a0c83e313ec0f8465d8cea19f432e45a3a1ce1b2c2d14a3d898e28f42e44d13800e0ce2687d29713e1214626e858310a22f72275c4eb20a10fb67848f1307da3c0a677ce67042a3b5a65ec4f525811496046852499630afc196909913c1325684c8a74911f326421842bf911e0afa1a0c75716220d040684c73847e0a22570c67b0ce22b82544c5f7237928061118cfe932b490c5448a01248522160e1888481d306a40748814916f159c48246df8dbe22da447c88f132931ae1928baa910b07044424781997a1e024bcc3c513c108ae4f889790456277a03ac075017131768778e289287179c2b9493b9276250a5ddc8f10b6202722d2cc990b4a2eea626c08524ed18d63498634983304045eb8d0e97eb1f9c4184be79f023dc41f88db49407280c62648a191420272595c0cf07d606b256dc4e32442144a54fca2318d603f2490ca9f18311fce49087f290e310cc438483b886620ea05ac0b52299275604d90da840b1a6494340af815e081211cc52d0471031e0ec80c690cb075c43248358036091c41a4335a2220cd22f0c6730bc100461f4801081eb0fec07a48df8d4e2b6a093c281024d20b64ea8c5c813b02741dd88de8547287c6638b32826b20b41c384f3054604d4595823d1a262d06874865f18f52cae416837917e9218e19489b4905b04d4151833d105a2cac07f845310c620a2595d10b012e34643888828905b092c595838110592cae09a833d1682114c5954b4196a6401c6394b2b99de2cca46aceb3042634ea431c86316b21c52387cc95098a4232151cb41047a04d417183830712006c02f8063054615442ac86ab2216422407f84530332025c68b8c4917ce2c5c59988d516562cb2151c135067a1c3c04b84df19660a8c68b470f8f4a0b8c1c4838306fa170c0e3849b1a3632c433984550986424c08086b3217a036c3f78b170e1d348662d83bb18ad346e63d83891a27114c58b8d1696830df45fa499f933e312259bcf311e4e3ab45408e7e92430a1c49043298652331250fd045143d2c8e1c6835307452afe59b8b41164502160d081a90109228644c849711e1226645083bb11322282534d1b30926121453448d592c60a1455f83bb11a9076e01881da998f220c1dd87f6996f279c4cc82c1152930ae3fd818082ff08ec1254135826a05fc07f4bf5849620b61d388c482ff05fc8858d12865b27c424a897885470b0468c417f826a03fc09a82a300820e0422d8bd702fd0a8e151845b118a49ec125805f198d0a8e3d2813506fa126c22d909302ff231419292ca826b04d41c1835306f205fc41683a3118905fe09a837906a613cc00d87a51756231209acd131a42116c11e81350702346a09ac01b026a10cc29b88c51052345c1c6832506d61a3c14482a317ea20b46ac9088826b060c88580a11856071c2e187a502fe19cc09a813b0ff60f6c1964bf5996632dc68c8bf501120b046a24d219a260df422d8d1b918a434c192819b074619d417c4d1995460eec4684d1793da0eec4534d158aa2422a689c45b049649ec4624cef812e234c1dd8cee9a1f035c2184b2d8a52422c87442af855e298459689e09a1b34a427e8cf0847308e48734d05846e)) (q (ReplayFast.packedGroup 6 0x7dc33e82a70cea0194597805b0cce02b466a8023002e46b4121808d134228c412d8bf90ab23332518c0650e120164304893913c32f3c59949a180ca3fdc52b8e16810b090c02d808d0a0a02b40328c5d0df60d3403089a1136a172c33a867d0d160dbc4ea8b2f1a26021440c8bb911a9268603080c900ca2c3446a8819168a127c5fc4819811a20644f089a891ab295c59447f18fe243bc108821d069a34723f8d261069a23520c9c69503251bee67f8e07042e498234ec7f11c45141603282470e9d117601f835900cd0cc634e86a515ad0a4e6d78283869a36e20d7c0bd0ae20e8c28284cd0982268451e40bd8ae20e8c19881f719ae02f444884c106360e3a05ec57107460e9c0d781f72042066c28284cb098202f42ad8c59049502f62608cd7063615c41d181af19ae07dc19885050aae06542c488910ae20e8c1d38cd703ee0cc419790210346066c0d480b1048a130426584cd099e1414624838d08ba2bcc24185c1052602f437d81770f4e0a0a37dcaa502f502f625086fb05a6311c05e445d8ae20e8c1978cd708b9010e09d836b071612fc1c88043126d214e278855a8eff027424888f08e7b04c4653443d9c460d1c70d43c9879228c46e443cda3c2409c4f543c994c628cc3bf80bb079a37ac04383c91ba237a46c584e3172632ac6cc80c30192075c2948a71068e0d446e68de114f208fc1078852879b0f246e88d8b006237a4271822118262dc21e4c3791bd60f241bb8de4879337a42c18d8b0442138c01f81e3173e2dd437586ef0dda373425a84b90a3a1d4c825900f00aa0d542888d9909620d440eb80831bc200ac065831b0982471c8e4840d1bb20f3424583c8863f13e439e900f063e10f42864a3194620d346f44a8f89c6160c8118b7494e3362c67580311bd20d746c88a531b9a29c43bf8b591b9129c66d68a33048629e47fb8a5694a7138c5294a6399d603143bfca331bd2362c27181cf1306373417e84f9068e298c675838706f637ac6e8851b17ba0e643bf878a94c737a46e6803f1b162e7c9278dea94670cf45198dc906b20d546f08dcd14c61e2c80e90031b5a364435a83cb0ba210341168dd894c737a45198dc906aa373427c8d8b067a0d646f084e30a2617dc6d64a61867a2d62529c97b0bd928ce19e8a3196b2362a116c3d904d60922014c6f7005243e411649879c320d3471146978c1e121c34b4933876e444a0bec1a3033605f2447d17f1039045608a888e90631554529812a8ff319f4580852a8e0b2abc758442fa24e10640ea415d82ba488a007c1ab0d0e003c3f78bcf06aa10ba0aec08715a205741c3826682bb091c3828a3102b91c161738ff50e0a24cc0aed1af05ca0b9c171815d124e302c6138bef13262aaa382c705067a464c0438c888e0b010406282b7999204020aed1af034a0b8c0b9887c8273326c66540fd81fa04e41ac809f038a464426484c102ba01545fd8c3f0fa22d143f68377035d05761ac803d1696306422c413981fa0d648c884c123362d2c230845902ba071401e9145183204445fd91890fd903f601e8359199203f4604898723221324262919b1696118422c88330ff220c41ed8ba911c1047e08f862b0e0a0adc15e8a6081c704e40714239874608e41d240e381c60aaa47dcb1d077623ea518c6871062463a186c08d0e820c324f5c031042647ba4d5c991135527a62c18e2293cb00c411091b103c5056604b815913d127863a090848327157c29e8192815f13642b780ae93bf395c1f28d84931b195c5f2498b8cfa2c5483e4415886a0f042428415217126264f385b113e116de2c785b6885313a4109803105721bbc7f64147828e10a219bc023002e080c0594249866e3bfc124834d068e3bcc77a8983807e261a124ce15049200e40188ef31a4a260c70a82490062349401c8ef3005a0cdc73b8eff09f6138c2c185110f1640744c38ef50bda0dec77c498780aa0d5403342499cee3bfc27d8e1509c6261c78085830491261e4c38d251c2a0e1c5ac8ef2930f385477f8e7709f6138c1248eff0b063c047738e771dfe13ec70a84e30d6e447437985f70e6e3bec3638ef30d8b13cc8c843379cee3bfc70a84e3066e3bd41a386c50d6e1bac37986ed018a407439b900f1a4a17b43638bdd1df23bcc1bc8f008d8b385401880c51a490cde36283371de51b1670a8eff077b0d345ac4337866e0cf405d80c5047e090c6928ee7077a109c49343bd9c2a3bfc27190470d8a0a246558ea0866f02ec73b8eff09f63854271805523aa0d5426084f3066e3c041cb85830a224a9c1de498584520a224c1c3871e0125fe2ef8be48e13030c38446fd83c62dd437684b523f51b1602a803f0636130419b81f700cd0ae603686fd0d8a412c5a1809305722ed24bec4dd0a2243fc39d497b964a1d124a5c9251a25240e4f183b7114d224e01b803319d51ff64978097050e29ba3b0c6a90b151d363f7845b004d1c96753874d1e5514b630e8cb4873b29c40c1432d8996130c8a187fc85d715bc12541e593ce231c5198a8f1522079453142db941a01c2106c20d040e132c29682e903a906d6419865a831f00c48e6888c82b324440ac89ed0776229c5b982ea82b309144888b7313c104763568760817b27c44f08247114e0704115832d057e32c416b8bcb0e561c941d883b70dba27944f18569017a) (ReplayFast.packedGroup 6 0x36ec2c1819d06ee0e146d9878319b506766db82511b5e06741ac84a91b6906760d58dbb04a236bc6db825319b60dec6d9851b04aa0f24316819d10a2260c6d8425584a2466c6d74253835636ec2c18d7b09d209446d7803104423fb45ba86ef0dda12d4825900f0e3614441e48351232636d2128c2831af6363c0d58dbb1b7209362c18aba84470854919421b87fe0f220cec065035636ec0ce80c519b608846bd419d8436091c0d58dbb018a36e466d84dd0b06285c1a88db5232635ec1e4819d0df9086e6dc80c5048e0a4c0d58dbb0b06285c10d8c73071d07b645683b5116506ae6bd81ab067a07b45ac8dae83db06ac19e8d7b03da336c0188db906aa0de46d88db314a6363a0d5c2ed035507b61c381ab852636e46bd84e31b5e00e418887390dea150a0cec5f31b3505ee4f18a6b0576265a0aec15d02f638e41108f8c82f708741118e7082bb340c6bb821f1a9501f6007807c8237163c1f880cf166101262b187ab1c3d003e02486790d0e4664007811a82730974378879d0be6100c31684b282372f3c5a840cd8de21e742db408f8fe624ec4ae400f80920d6433c86872332003a025c055154900ce27780331fda16e4377904b0e7632aa024c17b0092046c0ae8b56809305ec5e08b9700922e349168c1b187609ac0258ccb04420b9c4ee404b82f62e5c0248b8d1876012c9168c1b04d609345e0860b0dd6400c2e88c8b00aa1bcc39b86c9006647fc0d5819d05d22164601806d04261b1c047833d01762a92024c17b00962f0412681ab05ca067417482e300922164601806d04260a2c0ed8cbf02921aea024c24d006605ec0258bc1055a2e5c66581390442327c66780491836033456686e30516437c37586950e16165461d907b04d61ed40f6825504a2157c2c988e482f7094c0bd82531746093413386231879099e1298ba3009609340d5819d05d221645f782132449094e17382e3124e462402582e5059e19548ca82e705c6091c0d2c06514760ed452b404b857246b4025824d18762e8c4c9803916e21bcc39b86f902f7046c0ae8b38809747fc15c824d05ca06740d282e305f631446018bc1042200e47f686eb0de61c2c39b8253236e32a41338b3f010e012c65f91890d7e194c5c6817b07de0aca129cc03172e306c494826b051e12e412942fb85f602ec12684e7231216045cb84fb231e15e440544e785ce0b8c49342fb857214dc27382fb049a164417382e310fd164617382e300ca0d344c044e785ce0b8c2c0918a85f7021c44e868a85730ae417d808709ce22745e244e7844608845d342fb8d9e046c0ae8b3d043e2d6a15ccb97057213ec12682fb09ce099c2c086cf023600e45b8815d0dd61bbc5af8b3d166a2d6c825862f0b222f644ab921289cf093401982b909ce2f145b886f30e6e1be627086f889cf0ae412682e505d2139c28c851d04122e6c311c34d0b71139e12680330572138431142b9849a0b941748c51199604e42738bc10072087c7f686ef2096419c6678581010e0ae45c08c028b0316040ae811a913f0334078489d843a2c2462a473b87721cea44dc4f1082e1f3430c4897883a48222b5c6ad0ad5205640a83a48dff148483b86ff182d05460a88f868f5b226c44b889f11461eb444e473d82162af2098c73d0262100c1f58fc890eb1c5443a887108023f620a8c151029a35c2457d08105124b6445741b3825e06ca303d09d0c0d0d2627c83490a2528ce9589190905f19f41bf91d10a5502be0b78a0d105d009601280ae891b138490f42d1891a0b424ddc2e513750ca6010832880bb057402e4085892202124f0c2c7147d27561858afe80ff091c03f49a18082028c373c16702ba1b9a437cb4b10dd0cae172832a8bc31a1c2f0498789ea296a2cbca370b2d0ca600a832892f30234615420f83b2334a0ebc1d7041d23fe0468c8c903313c45f644698c1e121c23445298ad21ab4233884c860b33c43b78d2881570c1493e409994f61d3c1d88c2e810b06f42248eca80fb01f4105407f815631ec03f80610cb201948a48099010649ba03fc0ab18f6072403f8819098e01940eb852909060e241c1837d179e14141e983a70e6a43a4596825b010a249c4bc452980c20194062823f051249ba055c07f1032131c294824300ca02ac02d9149010623fc4c389392431261e2638bcf1462009a47fc0651fee3354282407f847e23fc38c8529041601fc14491ad00ca1c2461f82390a0923fe03284610a52082c03f8819004646b4353897f253e468438448d599321f9c22f48598a5246b4643481980ca13c429480c518f6194c11f820b0512005c93747f183ea0ad4533468b931e2c2436782171735199e3f88c5d069a1bea042c667010a090c02d8505015a019406480610d16008c58688ff10322d64126481983622dac27f8b4711a91a2e12180610192199c02d808d0a0a019412389b50b9619d433e868b0ada15c45978d131fee206482388f7049d206604689b50d1624e442c8b2913aa206242cc939165e01f402c89e08ccf0214121805b0a0a02b403282470fe246b488482890192008c5978cd503ee199c03e8ff70cea0164304834b043a28c442c40858486016c28280ad00ca091c04291ad22120a24011807f165e33540fb86670cea26843848ff7130e01643048a31876a1fda4d0c08521d2442403f85050512))) (q (q (ReplayFast.packedGroup 6 0x76417540258c96190405c859f040e0b1c04882630546092c4a1823b09ea00948ef423b81720244485865703b208ea151c59f01720244485865703b22b2441887cd09ea08ee400838a840f167c05c809104c9043e325864107c61f8429740b98b3e076409d82a30596192c32b82c9020a09941308023003e043c103823b02c202e44188ac922ba0e3211dc2a30592081c2cf82650046195c082864b0276076411d838d865a0dd211dc2a305960b2435f859f0cae0e740cd810504ca008c1038237210208ec125864b0f8908de2cf81d9072a14ac27a8734817308dc05c8d04840f167c15182c904c20994087827f05460b242cf826500460984087838d02c2081c32b81d912ea13d41c542078466081a1c6c2a30b3e195c09d912a8547167c151826504c2043c24f912704fd0c562198462817315a405c42a3a1fa0a8c27a84c30276167c0ec910b228e0e34101831504c61bdc493801919921d34217842c862b13045c28ff71706421c22d87c724322d4c3cf87fd10aa247410f8314871b43f452f8d58854704ec859417f82fe1954329917d011a1f420bfc63d0c9205fc32a8195054618f4324817f033e06542ba88c48547170c125417f871a194c32a85fb1fe2155c2cc8683011a13c431e813b0aa210c464c845b02fe0de41d485e482ff04ec32a86530bf613c404685511932116c2cc863d0862270c1c68ff102fe155c34183ab22160a8a1c6c6530caa17ec0c1856f0b321a0c046863d038a06042a88431258601940408cbd071917ee04f83870702155c2cc86830caa0234278863d027615442188c990746116c2f2c35b11c115be2cc8655011a194c2fd8b8f257617948998381030505fe09d8655011a13c42a88c990fdd04ee2df817f0c7a1954046813b0a9a1f9c0ca413b82fe1954046863d0d4e04ec094c129033d04ee0bf8655011a194c2de85bf041a1f8488681c5013e35648be8caf026e04ec022893c8a5b091c00d87cc82ff16fc2de852d0d0605fc51e452d82ea20c456482c9059614b420cc065083114b6336874f015a276220cd15d118905fe0ba86410b7a16fc2338565041a4434062817e841b08a43c4856e82ff05d432b9193072904de00b813682eb1a9c0ba849f0a5905d60ba8d59085e05d4885808d0b7e1584106849f08323fc41ca8cbd00ca4ad40bf442f893e449a0bac08d0b7e1a9c38681750cc210bc0ad898b0e291c3638680c5093e106441e823b0b164432386c08d0b7e1c34265849f085d20c63258641033d20b60638a2a836b1a9c0da41ed83da0edc45648278c3a440a412c05315491fce09a84608fdb3d242c18f468e2b47d401e914500ce035c35d421b90e21c5443a821b1bb51f3e21984c7179d1f1e5c191c68b170ffc3568247003616f42df87cd0b151b2e31e86ca87ff091c00d83ff0bb3153c20b43ff8f8e091c00d86ad0bb217f41ff86cb025620c44c592bc8f8f17642fe859b8b3606523dac2db08b1176641985d9032910c627886490aa2001c26c43f18bba17fc1f884308f57308423391d88dcf194c233906a86270d3c27083128947014c02886e6891b403c24644518c222b1a21dc451087625821fac62d07ea128a38dc19d14aa2f9a23ec8170979034e8b0824a801f1c6c45d80d30f120eec1d8847d149a291c2a785550aae15a40078bf513fa30d223ec0d30e3622ec1dd83b1149a4adc52340d38f6a11f43da87ab01a6248c3e38a4f0e3622ec1d88a470ad221ec5b983c514a22924243832514960dac60747c78f6a293c491828708f91ed6526871b077622ea3d5ca450e360edc45d473b80aa331223ec24514850f3e01583cf08f91c6e11f871a85030a0449744b391ee12ca140c28114b11c6e0328a45048e0ed45264709883e01c237fcb8911551be6457898e8a53277c1ef83f71b0104c629481311baa0f220fec1fd11051b8e1ac8c088d9f364c6d38da319b21bfc6d045298262329c1e483e91ba506be0d791c7181d003e00785288d97003c44d40af801e02ba363c00f135510be007842e82d3003c0b446c3801e252a35dc00f0e11051e00781468d17003c6774687801e344a0ffc00f03fd168e00785a28cff003c50642a1801e0a8233cc00f19d9191e0078a9e8c5f003c65c4623801e32b20afc00f02bd0f5600783d48c33003c437460d801e261a300c00f184916de0078b6a82cb003c0b245b3801e27e22cac00f15c1164e00788da82c3003c0b04591801e283a2c7c00f10bd16060078b5c8a87003c4924523801e218227ec00f1609139e007882689cb003c32344b7801e1f3a259c00f1049129e007883e8183003c06044a5801e19fa003c00f000d0656007819488cf003c30c4455801e18321ffc00f0a450fc600786008403003c10043d7801e16ca1e1c00f08a90eb600784a686bf003c2524321801e119a180c00f0fd90bee00783d685d3003c1e142e7801e0d7a172c00f06410b8e007830083f3003c0fc41d5801e075216dc00f0f8d06c600781b0833f003c0cf4071801e01c215cc00f05b50ace15983ad09c90ace1db84e4856312841bf8888852720b42448493092a2c6210dc40104350a3e00784b7004626da141ca11142621a450a4267869e28e212ac9a704560ac436541d18cf60742004c0090d85094e1468bf284a30f8427e41aba2c20a2411c419d9b7235ec1288daf0356) (ReplayFast.packedGroup 6 0x9e01385a51e35009e70f82390af23d0401384e3053a0dec1c38f2f070a3d0c79f858d23aa0cf41e38f24853b3d040138d31053a3d0c18d8355173e3c9214ec03f004e1ecc11c80311e82138c14e83551e4a13e417e833d0af22e0c12085110196442473e878b13a23aaa14ec2390af20f347a08c0913060cf479284f91c3e138c288878b203a106414e8e7d0bda0de479744199c3e39f41e689831e4a302419e82390af23d042718b0f0f161e4c80e86f50bda2234827429d950e01e441b4239804e00fc3d983cd1e820cf41aa8f25053a287c70f84e304723d0c543858306f60e147978f3f078f0e640238e7d0e7e17b211cc027079a0a7450f8e1f04720e1c6988b3304260224755889918f60b248858418853b0d540d58eab053a387c41b8213070e34c214ec35503563aac792833d053a3d0c1bc8f2f150239f214ed20f1e8108e67a085a51e360f1c70f84e306f23cbc1c38d310f76169478d803f004e1ecc2f28027078e387c1e685a51e360e1c69882131d56006c599829d06f20e0c68c8f3f1e5e0d547928239013a0e6447545e58bce3cbc2bc83c70b4a3c6c01f80271cfa179492745e7878e16941bc8f1a878f169478d83c706f63cbc7a08f430b06009c73e858d0bcb475419e87511e490f1e70f8f411e86160c26e83cd1a622a1c4598b75078e32ac28c806918023aaa2d2ce1f206e2d621e6cf410176031470f8d310b4a138c03f8eab042601b41e68f1b206e1a021e6c5a500fe3aac0628d311c3e02ec1bc8f2f079a0e5c28245a59c3e0314698803101763d047a184dd0b062a1c5b18f2f047e32ac2d245cd876648da2d2c2891d5515de82c80ff03390f1e1e381e284c309847e984031bad15be40d8ca08a6b071440e452f8982471a295c215114912ee0f1911b151d12d62ca8649064210c2259c769012d125638c87a5139111964828c990c410fae1ea835f15d10cb628d832c83eb199431b418f89d208840c741d9868616ba008c1d919b207d46ce83871b5236ac26e858303b233640fa8d9d07d613d41e4837b070a36846d3851b0c5a15043cb900f1af236a46d584dd0b0607d46ce80111b190fae0fa8d9d1b52076466c837b070a0fac2c6401180222c3a0eccd7903ea36740ec8dab1b5213742c181e316ea363437684b5002247b21f5cda71b5636841c583eb06aa367a1f5c5830a360cf426e8399008e1cfc3b8800b06b20d946d28361863e1d22023c51b0e96412c1b084870a8100466d484fb1b56160c1a383511b3e369451991931b460f240e7801119b2011c11084bb08ca1f7c6d34011870a0dec6d380111b4109361a6824c87d319240cf41f583ea35e20eccd7903b236740facb59069a36a20ecc2ed06b236941c184a91b4d06962f59218825b0fa41f589088217288448d8287140d02861d8808e813f042c81240218042027c2a8813b0ab2028400d8bc68143027c2ac8551004204ec5e3809f0aae008488581d91946069204fc49f004204ec0da4021825a127c01080a10136027c00d8727026e07d4893909d004a09e20fac0a101361f8a09bc01b13861f8a010c12d026e1a0c2f485e703ea270c010801b00ca0ce4244d2c30a0907d609b849f213a1a0c339860d072904de096849f03ea09fc0cc813683eb04b424f827f0fc600f4571412da216249a086c12d03ea0432231c7f50a9a154c26686cb178d0d8e1b18bd488830f647fb86f6885f15642a884b2885b1fcc357891487d703b449543e981da265a1d5cedb1ae2084c735439d80a2014c311439b93c62a0c29e8a7e871b466c263434198122094552805113410cb627484ed0c5a272a187c247003626d2175c6f109724102141c24700360b3c0e88b3a84db09b424a848911f909861f483eb079108ee604803b1122308c39682e2840f169426c409992660262087c5bb0432041603c9074804b08ec01240c1820a171a012c59f021e00942df80c1020b177c51e40c1804a16fc09d86570c821954087859f0532192c7fa8c0517a2098c37b85cd0c260a5c00c801f0d0e1ecc0828cc9018208ac8268a2f050503060608b10820b00942df86570c8219542cf826300321ecc5e8864b003e043c37b8c050c261a1c14b8ff5053220ec22081050dc203041a041058b3e33241314025821e167c0128bd1058e2f3c90085c6804b043c2cf82990cae19541038105106209dc85984f50d7602e40128bb9061e2bcc1ec84c304c2278c5888297234642f417a860084c324746a78c6f145e053c4cc86e90455041632a810504860984087859f03b2141439a84f524322c0c3cf42619976081e08786570c961954320859f03b217a48178a931062039c3dc8007065a0f6c86a839b040e091c11f8576840f195c2cf86550b8e13d4103410f8476118411d810f19a2116211dc0650caa0412103c0250729043e32a8105040e167c08786550cae171c11bc4f50729081e5e8859f04c6043c32a8297040e259401182c9051a195c2e686f71fea1904233904d046e1b3a103cbd1058e192c2cf8263003e1bdc602864103b2249c2df84670e6a019430c410f8b3e301414c865501820092082c105004a195c1ca4105804a195c2cf81d909ea081c1328261020a008c2e3810f0721081e27a859f03b2081c3e684f5256a171a103c29709ea19040ec82071062061429a836d1189081e2cf82c709ea)) (q (ReplayFast.packedGroup 6 0x1be202ecd3d17ba1e2c80f901d09f20bf426e8d3f08da146c0d388ce808f1ccc3cb400581de013402e837b070a068c0b8803f02420d54032833d000a056c60a8167042a011a0b3c4dd1c56206c2b7858306c1011e26e8eb51d6e160c1cc804682b7023484a807902b6059c063802b109608cc0d841a3831e05c4090804d06aa0cf471b8f111ec6352427185f706920dec3c58f6d203a17b4747418f82e204840268355067a063c71b8f111ec600c42fb9008831f021c0b88121009a0d5419e84dd0b0600144c785bb04422ad42fb84f90a1a1e2c8018df10e3e07bc4c28e2c82e33e240b8923b000905c60268f0f01de01941c2837b00be18947c1808d013600840ad880508f624820a8c3df0a3d0486026835506b23df47bf84dd18223d7c91f838506f63dec7b38809008f2f74023878e81df01341aa803f02420e0c1ac807d09ea0ddc1c280ef02e20544046818f033a019429f83e50f620012090c04d06b20d5401f807d01de13d42e2808d0242063c1bc837b224e05c48b287ef247d063e5d583a50b3a167c0744121809a03bc1ac807d024205d603288c482e313d488b4121a2a21712077c04d06aa0d64046899102e203bc1c38379074617640c740ef809a0d540ce835902e200fc26384f51322019495a81a306f60e8c077817509aa1dfc78681211ef5068e4c892b5098e02341c8818f075233141b681a303521f9c5a68a3c831f060c0ce80ef80ca03ba0b8c04d06b2131c4c8819d06aa01941c1838506ee4ad41d1818f093605c4603912f02a202741f2923e831f0e0c0ce8005009a0d541ac899106ee0e8c1c192b500ca043c0c782ff870a1ec2002c04d06aa0d6401f800481df0274076c89901da1352060c991189d0016060911f000a02345eb8561085619ba002c0271d163d7c7be8f7f1c623bac0778bdd16d209ac25c878b000a31c20c7c12109a905461b18d4082730db45d540ef9ebe3df49068f7e818301f40ce8317067a03bc2f58991256a200c060818f027205420c7c9db2099030663180c082a3385c78785171cf104e651d87cb182210fc49840ef811a445c8a1814702b101f626384df012d013601f919b249e1ecc26084c306020674026813901de471c06280c9048608fc4c78ff70b7601f44938c3f098d04e609c804d007e493c062898f0356141209cc04d0602067401f80ef8192031402d84ff20990136180819d007e493c02685eb130603bc7b18e371f1213e401a8347223903be026898301de0ddc8cd9047027238d4715881b07460d1c53d4139a336131c1c281391a8e243c7b54139870a00fc2f58301033a1ecc26d825d0dda403c2c18bdd0dfa161469e40ef860206748cd804d106600fc3d984c30982493c46f84db0bd603bc0a88f831e1a04e471941518c5a100c54a41398602067401a919b007e493c3d984db009a17ac07786b7027203343758f731d1a11041ee8eec81df3e347c58e3904ba1bb4807850f1d210136180919b033a00fc927809709be03bc1bd83850dc641d441e818f1f1a38e40a882151d86013404c418fa33600fc9278301033a03bc1bd83851a72025c4c49299031e0bfc1dc88e885ff0bfc8fc8e171e0e0cb478642ff9c6a3dac1968f8282a33e347c58e391ede160c01a8c9081df466c01f924f0602025c0a880ee831f3e248fc8f1082a305742dd85f315b903be0ce89e313ce0bfc4c489f11a963e3471c80ef031e08ac7b78377030503be077849702a10bfe32e876103d905467c681511f1638e41bb85090a161a347b784b905fd0c0607f85a5038a0c040d483c28603169404687d1038a0c0428245a5807e0ada1b1cf771eea3d747178f6504420d8a2c2d1931a9628cc6a08585019b03342764585833a03f407f45539a8e349c19e855306b20d546a18d3d0bee13e456d4553867a1dbc69d43dd8e16400c13583dd001a07c22a4cadd0a922bf47364549843e2802012c59f004a17221f4c045223d0ebe2f99008846308843bd41978dca1c1c11840d3965e45840d5865502fe192432985590aa2006c0699089032e06640cd8bc3210a0ea41d28ba10ae223dc1bc83810a9203fc1d792bf08b62bcc5818bb70f5a0eec4de43afa5a205fc07f819703322d345c143378c7a0fa2189c34f058620e418941c9912a234445f92970d09065638889f0811f008c19b826480df0ebc2a985590aa2190c32c808d0c9a07244e18383032a194c22c806f02261a1c581808f047a1e7a047c659011a07244e18557011e092c5fe90888aa73fdc0e4442d90b60ed44d441c98712155c04786590ca607241d7823d085a1f3c0f68c09188d0ebe32c85570ab21544047808d0c9a194c426813486731a8425687a10b0907262ab85590aa2023c0ca8659011a194c5e38cc6811f01942a98653098e15442ac81950cb2072404683390d06178c04743398706019432c81c9032a1934321879f124e2c0c08980071fee0ce2047c2470fee0f4c1d7808e825b04b453e4195832a1964046864d0ca615442ac884d0b4a04d403285a58ca619342a88659011a15644268461179e009a2c6c7cf004d154e3268653122906562c6854d0aa619640468643032a3264231845a8b1b009c2a685530cb2023432181951932118c3f7451181fe21ac0084419804e2bd41a88f1e879b413407f8010878f03fc8268b5300210a762e292970791) (ReplayFast.packedGroup 6 0x7c01f83c9019e3f8c1bb8fc3074e2dbc375901f23c23b7c033815d83ae1aea067c3cb00a628cc7e983c9019e35dc130814f0359014e7f283bd1f69014600f822d0d79007e00f83c9006a3a7402a8fbd079608b42808fe5084a0d1c4bd911d164e1ad200fc01f1f6a007411b80551f7a05742d38fe4803b0144029801d018a268200fc01f22710f2e7ee8fe506a239c41e58d7700623f9404a92351d390f2e1e5842b018a3a7473884251fca3f747a882c30f160dec80e8fc30bda260c7de442b9fca0d447ee43cb9fca3f747da834f1ce200e427583110e62403c74e8be11ea108b6738822d14c23ed2116cf5100ca0cf41ac89831fba02547de8fe5084a0d243c5901d20063a7435a83cb0ba210341168fd2884b13a492943e785522e7429243d18fde0e4e3fe8026861f1fbc01342b78486249a142c247089d09b65188938833713c440c855a819b126c86b40a5850a152a016c2c513b5003e13e81ab030e006c597838106d60df402f80631706003c40280c7014a00b42f5833d124220a448b83e7140609b45ac9235061d0296550833d1242348448b400f830e09f4293806300be0df41b583810ab6136c8b081ab00360adc1d4819b103a092c1e882f7001e0cf4149882912de21e48fc826c801f0ea40d480a506b610cc8b085eb07263b6414983d50d1e258c007873d05c2273445888fb019a022463688f487a30be43578134856f09f45978b8300c6017c1be838122c206ac00d8425073e0adc17a824a856f20744d282d484fb061c1d280b100c62e0c1d1904706b619f405a801b04fa2e54444427d8746411c1ad8683074a06a413e88d72456116a13ec3a30d060e940d481ab067a09f469082b6830f006c2798379074a0e8c5d580b10d0619d418c801b016a00ac1e881870c061fbc22d8d21004d10968238134881f138c0e743f985a219ac04f43dd8c7e128208ed04702390f5e3878ca48787105c12740cd99fa35c467380cd1ac502568b58095004d0ebe07f87ff033a230445382bb11290c3e74b83af1d25027e21c809e844715a418741d189d2088a082c67103a103860708104834727540d140b982fe02e2171c1a905c50ca600f8328871b2d9463b431f868e0c7a189c1030c8d010e24d80428323122c0c840718b4601c2180c67b0bc10b9e2ac868a85c7066433f42b795962d647528f151cf62a0478b426d9cd635c476d8ba51f5d08de0b4810283cb16642cd40bf84da27041dc80be839f479412e41a78ca61e942ca86e682b727a47124105884a255493c407980f2477a050c0a1110503de01d810501ee128c0ad415f89c20c4a094c8231a9d036653a8a291269035e1fc8026816f21b43668dc707fa3ed2055c5db0a0d00be3538128805b02ac05b835700ca0d64016802f0202035c1d4819b0746036c06e80d90046458407f815f1066069c88482ab039e0474016836b06fa32bc156892103ca0f9c0188d50839f006c231910c834f057c01780ab016e01941ac8357005a040406b80db01ba13dc1d1806500360db44268a410855057e01780ab016e03fc1ab806506b2006c06b83a30bfe04ec23381a7064227f426c92d306d6019407f835722c2211431440d7805e00b400d81010ad215b482387e110a603fc06b839f071d035e06b815f072902de26380ab00be019400d802f005a073c07f911f020204ec3fd899120fa129495a82b7218a0b9c05b87d90c1208dc0c242b793b60a9c8ae41cf805e069e07f813b03cd02ae017802d015602b407f81c507ad02ae017802d056d00be4ea81a3034e0f0c8c9802f06ee411c05581f713060e8a055c1cf13aa068c0d383c32326411c95a83590e9d00be0e789d50346069c1e18359232600b48c884c1098613248238833015600bc1c892b505c60dac3a742e3a32213241ac82930e9e0b8c00f873a85c726d429a8cc8805f00bc01a803119cd00be67e802f1b09073e4ea81a3034e1b141e141a7886627540d1838d098e00b40e7838300ca13d44c8907d087e0d540d3801b06f20e8c18083dd05c614a420788f307622bea1eec59d08f10c062ae8b5518f631320e7c9d5034610cc1c684c709ea10fc0e78355034e13e4032801b067a00042f5830107ba13742c1859d0a1a3edc3c5901d064610344b5443f887e0e3621989d5071a068a21fc035006210cc4ea81a3000217ac19e806506aa006c66f8991098e33a427c84f509c6144c3c5901d0646404c206840f0732338c670859d225e0dc4215cc4f09b10f7600081cf05c60c040d3840f09ba160c27c8a2d06450f0e90e803517150d8e15f82d700090d861aa91c6865b13d42cf852c860334040178d8885c736040178cf8839f361c0178cfe834f33dc0178d7e83472ebc67a802f1af9043638187170219063e2ef87e2802b007400a872d018a308c1714113815a044c0308ff70fc60dbc66a417188c2009a0b3c69f0d362822090cd0f13cd03be93086fb0422087468e405d959230da026c3a3102a036c2d54005800a0de40268383070e0d541ac833d00ba0de41c3833d01de351c6798d271a7a34fc68484e30bda406c16140ef867a03bc2548f8281df03bc2548e3281df00c407784a91e1903be2fb923520123a1a02ecf5f1efa350c7b38e310062294c7454005824203bc0268355067a00fc0b8818f034600146798d27039e17dc2a9805d223e)))) (q (q (q (ReplayFast.packedGroup 6 0x9c3f788b7040d01164cf829f12d9009617684f3004a23148ea8186804b013447089ff01d20e0c082838706f213cc610818b18f607b453b8045017e009455f4105870613cc610804d070e0de44ff817d20422382026c04d0e3213cc2ad8c2106f2006c082834d06c20e8a082c387070613cc63d818b1842006c04e88f1143e2264022849723b2119c0f38abe809b13cc6108319070e0e0c1bc801b049e011450f8863053a036c026404586f213cc1c18105070e3084462902102fa011488f804c820b0e0c279818b18420de4082829314ee2282082c4f306f231ec1c18387009a041461083ab007e493c107809d05f62c8c26387ef15cd083e1c3838309e630841bc924f043a2c8c1078130843b2eec4778359098d04160229004809b02ac28a8237020a006c02284f3056e0d4c1bc804d118a153c08e856104390ade11b80ab098e1454082838306f20f2446282fb0fde009c07f8021056d0f261bc80ab098e14541c18557056f025c07f8453194a009c4909230846f27fc0554105815601944ff40ab81d208dc08280ab09e60de42a882b7012e411c5e381f7170d0ade1bc82b701d2041411b85eb0156155c1218bdf09e61d3c4a381f70792142c36280d9004d0f26415879f0b560bfc20e8026856f03a41bc8237020a155c1c380ab056e1d3c1e489ed076a278a1e4c07f07910ade69a82b70e9d0f2615b869c846f03a408285570cd90616466897313d90416082837900ca02ac462835504f904162ab80e981d216240c2835900be02ac07484c7012e091c1bc8355181e00fc2bc883509e6161c12283630ff6041426589050a0e178c4b880a1004d04161ac8579106a091c2798105000a0b3c141862110ca0e0c2d08236820b0ab408f8105054d0616074817586f2091c04c8983181d03a61bc84f309a61e94074817518621d3a0bac66d01d30e0c27987a50316134c1bc80ab00ca0c6446282fb08f203a2055c17505da02ac032818506aa034a0c2c0650036214c1aa81ac82eb0bb40ba80ab85da019400d84f30b0e162419083c906a606140f280ab025506162a6818487930bb4032801b0a9e155c20b81e48787091c17f824519090ee623184a517e90ade0fb8683208e09ec15b439da5862e6407d416589ca059425042ff95e6117c01341678d46059c50541f58c6e07d431d41e589e617040f291d884af090c41440d581aa095a07bc0c501ed087608a845a83cf195406385c4826b019409a40e981d229ca0cacbcf240105662ca84f10f55048e32a84a481bb009c00883e507fa3cf2063c1e707850106263804101ba03fc8fa8561008a14542e180c7047a19cc29886b318ea05646238387079103762638c75012e010411e80dd070e0dec1c28663032a0e741dc90d51241037611e8243048a03743d88d1681bb13cc1c18b410cd102de63a81310e3640bc6068159043a33741c382fe808302dc1218245098e03fc8fa85612216170c11e86910ce60374416804118ea311c68b40dd8ac203fc07583f101ba1bdc4eb8531012e31d458b88a70242277448881c102450fc66908720816f090c122876d07e202dc263809704860914024821f1a2d0fc626381350cd90f2e2e391430b3a051a1e4cab116422c421dece8b1d0a0f8474443b9956246743d8439d9ef6397c10f8fd6869b13441b68c6a8687385c5de8f0281f303e44fd433f80624b1a10dc787054a037410d432380de197a183c32506d624da0c2c185066d061e069818685f70c9413e42a98e820aa214ec0b5111d0a1e75e8e3310ee3512137c62b053909863538306849303fc3ff8010846f04c429f422d8d621f12079c801232d03c601f8806801b00dc36880f1001a03cc202889f0dea03ac185860b04c208b41248755080a0f64206841d04de39bc11b8e50845b1bd430582870da203cc1f78037113e383c2cf8e59045a395c5e480371cb60d342c185af1bed0a1e13086f50c1600dc36880f10196003444f9209112e10342208e131c1a138411bc34309f208dc19142618da203cc01b889f07f60fbc37a860b1caa11047084237a03a1cbc2f7422d880203ca109c487120d07ee47c888b050e23720ebc877077222920e7c39d154906b626184d10a4e2eaa07dc33d1606038c07d9161199206b42b483a90352303c17d845908c20fc441940fb83ae090407d80e3067a073c1448c0922120e3a0e7c33d01c6271c07d81fb067e073a0d6c1ad01c6092a0ebc33d0e9d073e4f9834d0f6d06b612280fb01c60cf447681ed035626bc33382f716060cf45a585910c06118207dc33d01c619b419e80e301f61ab41ff81698f8a02620aec1031549038e19e82470e9e091c96185710ada038c07d904709e2077c080c55b011a10ba071d2c30ada15c433e8683128e032406180c5121a2c0c19e806100b6090c0d589af22320dbc089839512260404823867d0942116416d80e3104211cc40787e50fd62c2a080c98d11bd03ee19e84611605033e1d88a6c80cf3324552816901f5014e62b8b1f004d01460808bb2803f39c402884251fca08b400f8d770062014c7de834709f23a74529897b1f861dac0338aa50792073c1d988c280cf091c11f82891dbe084c2e689ec80a710946bb822d003e014c1e591910982130c61f8067154a02ec6558edf047e0572033c22d00a60f2c212919109822fec1cb8c3f0986) (ReplayFast.packedGroup 6 0x10041fd8f751f063df42ce849b02de058c05782e311ae08cc038416982c200ec01980071f120ccc00a854682c300ec002803302560cf491380fa825738d4002876f1eb104860ce80051eb210145de8e34804b001c0124033800a3d6405d80c51a8e00cc03f8ebf158638d2019c0c51a8e032406181211eb23e241ca8e350a9208c4019819d193e0fbc7c581ff1ee9048671a8f5909de02ec0628d47071e32ac03f8ebe82230e0400388e11ed600147ac8397074e444475f852100e6044495e925a82231d1c71a40ef822203ba019ce351f1215246a381211d7e00cc0028f58824303dc6a38e351f12078c27485490062304c7b58289000a3d641ca85b9067a08fc0e741119c6a001c03f80251eb22d64025c33d009603ea067c18f176102c600d803b0a8e0aa200ac01500ce001c123805d01622b2412288d3124e017c031827b04fe0ec406f8223192502c600a805d08a6009a00ac245002a019c0038ac906ae0d6419e8579019e0e5c2b492b722c20ea40d580b100c61f8c4938d5b04321c940a38173002200dc09588130e5e2fdc74040cf848e048406781111452234c1d8892c8223048422d8067002a0d640038247048205a46ad90610222058419a8218819f091c0674121848e221409080cf819e2302090c007256a15941238121151a0ec4468412180ce018c02f8015040a1cac3bc8699048e006c3fd8067000e4ad42b58359086612b48148483232e0e540798289013601d4417818f0ff20ae4140816d043100560038247002a4adc4a24015848a019c0038ac9102e04840ba81f9093e2d3c00a845a82eb0484123888516a605d2090cb5300ce001c1ac833d0ad21d8409085c519f5042e45a83b1021505d637f8c45143a1b7c553872b0ef22a72068c1a301a105a6033800704822e0c04d8d5a802b0d64123801b000e465c1ca807b007600541e78374828f001c63f412b953217ba094ce131a46088477e411f800e4ad2087c00712c9019e08f8bcf023e091c1228067021e009c0b4879e821f047c2304067848e043c1a0811f000e118403387b0821f047c12382451812001c2bc810f047604ac3cf8c851fee051c22f8af312b6068c0b48b111802132c8e3891d0252078411086ed1f763f6c2468fa682d30edc45a4147848e091408f812b190a3024003803f15921f8a095c11f02e2047c5e7410f821e091c6048cc9023e0914003824702560bfc4818ff70432098c2688c008257091c095410f823e091c122810f02571e7c1db88d2821f091c1208c09000e240c08785310431047e12380070d5a05a202ec00700b9045e222843b0dc10416003881681a3001c4ca80070af203443ab81d903e903a600387c4817f001c12385b516f902f600d847f21ca242a05bc6ad233101f61708196805300a417680290caa05fc324800701f601f406988e080fb392c07f812d02f60672014c00700ca034c4624007800e00a405b824700fa02f4013801b0a9e105c4738245110e0aca014c0bd016e155c2aa807d048e006c2a784170b12161c0148537181e0ea40d5836b06f20e041be81a90b2e12dc1ea82a515e2284457688e30382121c34b8ed3042e359a05ec07d048e006c2a78417179d02de014817501f501f62c3807d00521184356811d064224fa03ec54f0aaa091c00d88d4805301f401483570b12245203ec5570949015e010830e8053001c123801b0b0e1624014852f0aae153c20b8057238e31a426681af06fa13f410d8c4a80af091c00d854f082e00a42c3837900ae02f46344029848a30b47fb81950b0e1624123855700520914616831b1fee13f403e90cd190a1062009c117002640ba014c007005101365428aa08053015455c804d05da00a2026c24700360c042c74029809a30b42c48ab9048a0154123801b0aaa153c36184fd005101362c480550d0e31a48e3864520fa06bc1b590730536109c1e140298aae0b5c08e80290cfa19c40038247009a02dc074817708c208043d380be81d30474123867d0ce2118410082a5017f25241db81fa816f155c31382ce809b0474022c4610b1900a600382471991001e2a78555048e006c1dc85890b0e155c25b8029048a018c02282e902562414003804d0bc631243f1893f034206640d483570966026c317404d8aaa155c2a780290b0e1624122824700360ee425b804505d204ac482800700c6017c22a86f70f02249c60f874100461b5460083e7064e14fa003c2cf0536001c48040458052018c02f854f0aaa091c00d83b90b12161c2ab84b7048a2aa4493804d06b602dc26c8045059e119422d404586be0c3408f83ed008902de2c3804d15d600a41ad854f0aaa091c00d83b908b501362a78555048e006c1dc82451552249c2c38357004e013448287ee809b0d5c031805f0a9e1554123801b077216242c38557096e00a4122824109b20d7c3908045061a0cac19d8282808b0b3c08f83428053153c123801b00520d6420b40298aae07941ac8045070e0e0c2ab83790a9e091c00d804d21aa0014014824504aa43947f983d70c3e0c0a014c37921aa060c0748029196e1ee405b404586f2091c022404d86320e1c2ab83790a9e155412385870b1209141aa8c0f06b20d5400d83eb028e1fbc01380a10bc6267c1508aa8808b0d6401284f3007e153c00d8417070e0d5460785870b12091412080450142)) (q (ReplayFast.packedGroup 6 0xf4189400188662f6c038802b000a0d440008f0904a23c0a000c4e30bee00e474282c3246a1e2c000900303e209a41358ff51dd100e601c8b07246a0ef2038c02b000a38a47178df1069e0f8427d8e170bee271201bc02b000a06740388e1717e200da038c19d0056001427180711e060974376900f1d0a0d441614071833a099c01540379c5200dc0af8df08027019c03b8015093201c44a9811d002a01dc123849900e2254c1c2800709ee1d8429682350ace1aa40748625067a0dfc315857900fe289c00982450142004401380d71a3645540a3916b006e49a4572407f92a6116c12382350c4a0cf41c2837f000e15e412281cb02f20d5c1d68ff7083e028400887050daa2b2c9348a1d006a03e2038c007102e25442c5807f002a091c03b8007102e254419e83850122242c35480e906b602c44ac8245052a0f1c157892700e101fe03b8015048e024424c8007102e25444fa838506fe242c22d8761046a02c41ab8be9048a249c157838c80f3001c23e4077800e1aa412388170ec211f41228661046a0a8c00a887d00ee41d2039c09b03960eb2038c007048e086470b807918f901960038ac880c3019c53f405b851221f202cca25059202e433140559c7a0a246ff404b850229ba022d19b071d00ce06280330486019428280ad019208fc02284891ff607dc5bb836f0512044c0258833098e2f94219805500b6172c02c808d02ca405c1ca405b836216dc59d898f22d232c202ac03300ca01142448b7700962f94419823f0a0a07dc144836f015a3fec06480c50486016c030824701760f4c38c84d3238e172c16d89bb05a60a4c21682868097141402281f706da00cc032848916ee0314123804b06f2077c1e98337011a1252025c50500ca00cc022848916ee044c11f81f705120dbc0568ffb01920314121805b00c2012c2e582e500aa18248cc819f072a1ed41ee40558bfe2d8408b82471622009c4f683b51301012e2828065006601142448b77015a3fec0628243011a20c4025867106d1012e267808d16ee18248cc8c3f02ca0e52022c23f0192141405680c50066090c02d806100ca091c34186750cfa2644823856d0ae24664022838f072a11dc1b5836f051207fc1ce87dd187211640d085810556123a022c59109e20402019c50500aa01c4019849f00aa090c06480c500ca012c17f8ff700e200cc039823f00b601844bc82c903d225940bf804480e7019448c8811140a112c4fb81270fa2127c1568180806700cc02a804b018a019417f8ff7047e090c03980a300ca0314123894112120aec6ad807f0aa22ca40ef8044814701941989207014626c44df89a305e61b5c5b340a380ca0cc486080a501463432052c06515a5028e5e783c5029e0492039c06504860cc4062804b00662464502844b045604941e2814f060901c6025803300ca118420c404b848600cc032879f01c6141402580a280ab1414056803300ca091c02a80fb091206ac4a3868301920314121879f05fe3fdc052896509a60dbc2c0405580ca091c062824300e6028c02a80a500e22bdc4a78ad515662be41428109057a0732038c0c500e215fc0328bcf0486019416f8331004e345435d8bf9015e030c055812715ad030e02d806100ca2ab44208ab7078a1f440a18742815f016c0308065048e1fa44a087d10286330c1e240ab8baa016c030806516ce049c369885715b21e143ed814308a102961988919140a28642258a1b13ee06f41e280a50c62049a02ac06500aa028e123826c80e71414032804b9722044a019c243009600cc12383b501b100ce02580650065012e062824300960156123805500e20ed44f640719a6a1a7403f8c5e80ab01941a8817080970154062804a80ab01943cf824701860324062823f00aa06c442b8a050b9601c45e7823880e31b142dd89b900e1015606180c9036208fc0758065048e47ac02a8027024a1b143f489190b7601c44dc85ca80ab01945e7404b80b601943cf804b0022091c02a814900e6285c4088a051432059c3e8831b09b613d4032891903760bc439487131086284c35d8ff7020e27dc1778273089a25a42b1407380e6071411f800500ca1e7c12380c312ca148c083831b098613d410482c907362a0c53f892b14d6025c34a916b05dd01ce01f80ab07062fac328405580ca1e7c02a407196920e4202ac12d0021012e02d80c9055a00fc03284ff02f500ce121879e805700147ac8e35006606740908f8b00562d6400380051eb238d41a580fb177a0fbc2008f751f06472428181a6805700147ac802b1a8e00cc0908f8b033a38d401c8f890a920e541c7804b067a0d2c07d805504620fbc7ba81d7112e107416c80e11d7e00644d9404b80563e240028f591a8e16e471a4033800a3d640158d471c6a00cc02580710b723e22025c005009501c601580ef025500ae71a80051eb200cc01d816900e23e241c08f6b0056028c1c4854700d23e0c75f81110a420cf43a3839707323d841ab8f7d07e60272015c0711f120e047b580af1d7e148403980051eb23c3c01d8e35007213bc019808d0712026c7c18111067a0c443a3872f0732407c7b08c6100aa0d5c7ba802b1efa201406580f5033902be0388f89070205a40028f591c6a00cc88883a711da2d62038c161007600147ac8e3500660ccc2a380f7033a04845de8f8b07de) (ReplayFast.packedGroup 6 0x5bc079403b827602742df85bd022e008c0009193005f04445f183948003264400085bd0b7e28f4092907d027600bc01d8be301f2274a017c87b000216f42df8a3d024a012c09d80b323aa03fc017817901da11240e240b3813a00041ca409d8b7a16fc04e852d022e05b204ec4990c7e0274353813b048a067c2ee8467009644bc0b580b3018e0f0405c83bb152d031e05183bb153502ce07f8dd3025a0eec52e409d8276195c0fa863f0d4e067c2ee846707c6012c04e816b004d02761dd887b1475012e06386a7013a02cc1f1813b009607dc1dd887b152102762df85bd022e14b404e40c781ae19f41dd811f152102ce1228256811f003c1b3402f898600ba037c00f104d01660038b4e80af003c60e4053800e12f2028c00f03d50136007805880930ad408640378d260642017c4d1027100a627481e305d6437a012c19d02fa059200cc2bf05ae00aa007c029001e006400380f5004600dc0008559065e04042ba802f03ce069c0ec40198052003c2a88559004600dc19780ad0032000401285bd08c100960148025001d00de014800f000e008c8b080f501a60096355929f0052009400cc00f0aa215640ba806f004600040038457064a49ec00c80f503f60c1c191813522164b542c782f5009219e40eb80e50e11003e011800704320c940074029806e00a2024c007073e0e840f84037804600dc22d8000806f15642a881df035d00a610c80010046001c1ab800e804b11840004023800e05b200cc02902b10006012800106b60862000c219067a001c00084c7012e01245ac801906aa074c0b6832512e100060918219094a0004003859509e200643558551211206ec0cc823d04f2008c0b48ffd02cd00062788019094a05fc32a8551037601341578197124e009c0008036809b129410c800701ea18f432a801921520a9c101813d1705006600c804d04c6131426884cd1582001c0288605028d014600c804d04c62b0412f86f7000e1e94037865f124e03d410c8135052e0b2407f8bff000e037404e404d8306001c02684c70b2a264401780c6809b088c06d80190dee001c0268927004e037406c83bb1635013600c8007026a1bdc17a85b7000e08f40f692cd0047014c3f780270776044a00cc0070432013411e808f0166014400c802304b2039c06d818f0fc61714339813505ea0754007800706aa1e9c0b240518432001c0478ff700ae13c4279806300a2059202bc007009a023c13280b318f62de407f808f0432013400380b304ca033c76c8309026a0a6463d8b790316110410e8056819f001c63d8719034209dc29282f70b6502ce2ac855116da066406f8d1e811f013400387a50b3e16a4037910b01fe015e0988164809b0864026800701ea13c42cf820d00c6023c0cd8137019d01360038ff701ea131c09a816300ae1e940d6804d043613cc18c8c210165086e10d81770fde2ecc1c9421b84360f420b1c2cd05ae096c30e85590aa2058c32785730159088e27890b2843b0df464e4219800e061a10bc8d9191e25da103c5f115123f842fa8fd4835b1f2411e91c082b3001c0ac400f801e06b442941df800e16f431e81df01a50816096826e81b3081406c41c59b0633946ef8dcb173e37720bec17d000e08b42b48761256e00540e28027040e2d4c107c015000e0b5c3d84207a5522f8a0e2c007256e05f462087ee82fb001c95b817d038a116c192837f181d07160e2817d06a60ddc60741c5802a001c2b4876120ad05f600385690652018c1ab81c5002a05f4048839480e7005416b4033806601ca02cc03300b100960198024821700cc08541858066061205ec033017903b601980ec840b00cc439401b80360f2a100c01b0699031e00d80c683ff00cc53441fd806634820d6c01b0359073e01981ce83f700cc17d40f3803603ca078c03301e107de0198248814300cc05041f580660eba0f8c03304f9066e00d819a82bb00cc0ae400f8066003a017c01b005d04e600d813883db00cc83041c9806607220f4c0331a2d079e00d84b481a700cc0694075806601d209bc033026d0266019809883cb00cc0fe41e180360f3a0efc01b0861076601987f283af006c5d641d580660a3a0e6c01b0561072e019877e838b00cc22e41bd80662a920ddc01b0d8d010e00d8042822b006c08a41b18066260a0d7c01b178d069e00d82e6833b00cc29f419780362aa20cac0331965061e019866c830700cc6644181806633020bec01b198905ee00d848082f300cc26a4175803632620b9c03310b90246019809082e300cc577416f8066242a0b6c03311890276019809c82d3006c2cb41678036150a0b2c0331051058e00d89c282c3006c25f415f8066247a0a3c01b094d050e0198846825b00cc3ff412b80362012093c01b0285049600d87e6824300cc469411780361cd2089c03318b504460198c08821300cc4f7410780360752080c01b0f4503e6019854681eb00cc12540ef80661f5a071c0330fa5038601981ca81b300cc44540d78066231a064c033117d031601988d0818700cc46040bb806622f205cc033119102c60198880815f00cc45340ad80361362055c0331171029601988cc814700cc465401b8066006a04dc35d08d102361498b3680ff0b147f58e6080ef0f1428840719e66160c79a403d9fee164c1ec84d1098a135c55440398066))) (q (q (ReplayFast.packedGroup 6 0x379c8c086f30d92006c64b8d7280374604377904b000e0dec1bf801b05163f7a018c007006235cc03d8015021100c60038c811dba084403681db02a63f7c1bb8fb1007e2d62008c00700623f04640804706f601940058245000e00447a64047800e00c47e08fb1008e379c5de8b5908020fec1f784051fbe3f6c7e78fe508e2213c07d40478062001c7d88fc11902011c005876f072a00fe19e81ce806315e40188c81001200fc023800b008a074428e879b16ea1bd45668d52808f0dfc05f404580123204764876f067a00540ae403f80120914640857906f60194082800b007e147468e81e30dde412c1f484b10c562cea01fc2450af22dd469a8011816e2d4a004cc810af200241bb837b0016004428e868c8023002c76b8d971a3a053c00a822a80133204274857900220dfc00581a31fda1bbc82592331d9200243b74011800e15e400882150232365c2108ec8802313a401f81d10f361bd45668010807f3b5c6cb828b1d9100c62748f330062088410a8d5f1da209048ce8b7f051a0a5c6e78ef716de1bac3858c3304d63a6a018c4e90af200c46e7803516de1a3429586eb09721464768870b0482418c10482531ded00c60188fbf0af205dc122803f1abe2dd428c851d1da2288c60040318062373c1228483000e0e4401fc0130ec900c62748579006a2dbc346852b0de6146476886c90d12357c0a78093005301a4600401d8af248cc82e85450d72146400e837f0d123b4200ec6891dad006e0038fb112b615e4919905d1d9232047cb401183123712005c0071329002619e8066800b002400e800500360dec035801b06ee002c01f90550021002e00d8027067a0d5402f83770052388c70d800b17b900a60148d351a5634cc2c18bdd00ee1e3a014c1e309761bac7948047203a15e4740876b0d6a0e5c221843712cd0046013803f0ac6085c10381e309761bc47a7879d00520fd4008911f1dc5006e0278031001e011402785eb004e0d5418b801b0061013e01f8385009e041400a801301f202f4033833d06aa0232027c385004e003c62184a90fd900c60138563042e243c633400580120014013803f001e00c402780711e660d4462984bb00c21e3c696904b00f2005407c81d11d5101e61aa800f00e2009c58d84c7000226441c283a303963cc2027c00906f6013c018802706ee01ac030805f008e314c25d878f1a6601de82581d11a22020c299807718022a4203bc3f707be00440958d2e808f003c62f8d3516ea146428e80471d5d01ae013835100d5013e0188027001e160c62f8377009e01ae1a281b11e51013e013800f0fda160c7408d3503c61bac80e86f30d92400c2be84e903623ca435a81ef0ed6104c05483b313d627943df806b029601f2018c005004e3874711835118a6002e3c59003001e056c711835100c20d5470d800b0a3a37ec28c8030808f020c60089ec8063020c105822903de37ba005ce23001e48341bd89651bde0a441444005804e003c28d800502b6388c26e8351008e0d441ae894d1c3613e418f850d0e921e2c1b2901d00161dc2002c027001e00c4110800518be160c1a88c530f16341c80e85ed1a56011e1aa8060800b00c410f8005004e13a4027858306a212bc3c986f516422dbc0084031804e00c40238d35009f0e142548f46808f13a419f40318b060d440238bd4803b00740188359009e388c1bd83771a6a3d1c0148011037a03f408140298c5a00a2027c0310b060d64030834706f60ddc0d8843d1a563c9c11087d48063464c7a7858300620d1c0d88f2c80630d64030401d86b2019c078874e8013003c00e8f350012003c712837b1a6e00c48c883591e9a06c47958347034a4022004c00f1c4a00240d8800f1d063cac01f905500ed002602f800f06aa3cac7a6802706a2007479a8e25007e3a0c03b8079002200d400483970ed61e343a240099c4a004401a8f4d09c60ddc1bd8f491a6e053c0048b2b1e7500261bd8d371e563a0c02782fd004e1674044895f07b63ac44b280cb001102262ce84f506ee0dcc1b88475015a078406087ee80f3003c741803f06ee447c7a48ee502a23cec8c28373025501de0078f4d004e0d4427184c7012a0d243c5901d0d6a10343f7401d803a06c40078e831e9a009c1a8835d1c4a3cac2f687450dea01dc35b401b80361fba03bc00f006a00c40088d3701ee1c1200ec00f06ba464c00f801d001e389400883591e9a138c27686eb0de240743a9879d00ee3cac519811b1e7501de0078f4d068e17b4741401d86b200fc0e781bd003a49ba014c403005100de34985d3013e00dc0db92890ebe15ec3d4406f801e181a01dc17114d6030c1d883bb14da05f453a402f8002131a012c6a7004a061c0748098804b115c219800f00460ab400086a7004a0b2c12282c704ae065442481e9007601bc017403b825a02e406480a302ae18541e090f5133900be0ca82ad01120eec0638935152e04bc20d90ae804b00bc012803b00df003c00086a70906196c03c861b03fd00ee000897f005e10cc01182ad007621ec64a80770776057a01dc001208d00be22b843300021a9c0378021001e25fc0da8483093a2f4c1e285d6804700040078260800316fc00085fd0046041c233898b000204ec01185fd066e464c04e802e804704ec04e85bf0b7a045c000803b0046464c025c3950122) (ReplayFast.packedGroup 6 0xb7438e87790e46084c8378029004b10cc1df8411259a004200fc015175219ec01e8491101a025c83e84330c72180a003c1c100020052001c2ad0006001a006c005003612ac0044007807643ec39586dd003a0004010802b002a4364614800880070ab401d90fb0e561de40038097001a0b3c22986a5038612b40018021001603342438008801b0034003c007004a00ba003c2ad0076000487d872b0ef2002c0098085007900061dd80d70006025c007801f018a00043538025000e212424f86a1014600ac01392b30171009e21a90a30eee1dcc3b1876707f202c200fc01f014600a4001809700420dac01387c30352434a013c01f0146008486c80ab0abe12441b58029067a000c05c8435004e032406690f925ae00ac1ec82ad03721f044e780330ee61dd40f9853d0e061c041178227044a022c19c4027803e028c01090d9092202ac0c980ae803f0084245860f0052000c04b8045010a1dcc3b3801f004e02e416890ad005600b4064402788ae1f0c966832503520efc04d83a4803f011401d88a9015d000e1dd80290d3617ac06b84470086028c242800306160c6418b801f018a183c94b80270172174c1e081b7080e18d43ae85830f5e17e2013c02100520c941008b2f022a0efc02284070eb2021200fc029062e0c2c2f5800d004217ac06b802b037e1dcc3b3803f06ba0e9c0148cd70eea1b6c0978485088e003c00e86ab003e009c3be80b0804f06e4156814d11fe16b4205401f837204bc027400d8042003c026804b008d000e1dd8051003e000c02580c48007000c1dd80d70086028c2428447004200a42f59297008a00dc042879901721ddc05d83250eb6102456f4003803e0d7402881490776010c05180d7088e009c00780ef01c61a6c2f58053011e1714062860f252e01542c1857d0a7a14ec29c800d18f2355c13a85cf00050036075889307de41a423487390ece00343b9808480ab183c2428fb50c6a0fbc3de872308d1014e00f80510776035c02180a3090a003c2f5837f0066012c2e280c50a7a219a00fc0510776035c00785eb0716127c01985c5018a14f494b801e80a30eec06b804301461214007869b0bd600ac0df812f03721dcc3ba87670db600fc1ae838f010e013e0968154807f04bc242802100522f3423580b9077e0c9456f8045007e430c05d40438776035c2238021001e17ac1b58043071e0e2c24d8499018a072487c8ac50409010e014802106d602d466b8447001e17ac1858319062e049c021816102f609c40158483077e03140df92970eee1d6c203404d8596014424f80570c2e012c894838a806b00d4137800a8097442c026804b0041013624f804d2101012e5ff801c808f0e9c00e404581620eec0094005800a061201fc00503f900f60028a90807300144f64035800a2972019c00503d100c60028576805700140ca4029800a061a013c00503010086002816c803b001407a401b800a266a00cc00514c9005e0028a34802b00140524013800a24d2008c005152d002e0028aa28013001454d4007800201ba002c245000a00541b18241000a019c004801100ca30dc0be80070026401c3f7800b1ab5004e61b820f0216009a008c067002a038402f806302fa0014082800704822f8c048814300ea01ec1d6838b039a26b4008400980ce05f40028105000e0904004801500c6017c1ac8be3012203840a18075009600cc0e6841f002300f4273400980ce05f419e8007048200242bc801506b20d5c0708011002613e440580171c8e37cc4be871f00a9005e2bc800909f2202c003840f097600e46e340138012001c0098e3b09763e4a009c009000e15e440584fb1bea16e474c401180ce0d5c1ac8009000e004467b8d0b1aba09346a64011800e019c1ac895b067a00242bc9211071e019c00a80e106ae0d640be833d04820a243c986f50f221cdc003895b002a09040048039034603441888b7119e9001643d856500ca21ec08286a901d207e40098007048200141c8839500a60164196801500b60b340a28080800b004435480e90026001c24c801712be00141c74017893e004c08783cc80231aa4074801680130024033817d048a388c00a8011002f04841d88c92802304740008018801705f42ae8ff70141002600b800900160044003801b00ce0d647ed805d200d002600b800906ba001c1c78067002a001c00880171ae63d340be805f06b209047ed805d02e6091480381e5062a038401e401b802e001c004835d071d005e1228015002e004c16b4017802a004c0158245057d004600a8017002615e40048011103e00aa00bc5790012146c008802b0f0613a4122801719d22dbc377904b0a8218ac03940178af2002428d868d000e0044015800b0f0634d412280170252090414f84e906ba006c31580210a820b343ca879b051a1c2c37a80d50c16359428a8ace80370b5c0bb9079124235ba00bd1a3052e008416740118a36087c34640098af20044015801b001200740148d5f16ea10a412085191da2082410580170282447c08282a680533204008802b0036087c2bc868d08461474319804506ee3b5a00ec0110056006c10f84e903ba1bbc825801c80130044015801b043e13a42bc80091b9e077401a868d0de61bbc29585190d92412c768801d0056357c0148bbe8037004401580071f82320476e82110062)) (q (ReplayFast.packedGroup 3 0x3404b80030042001c0e3803d0b8a16c45458019019a0be403f80410ce619d446b92c8800f00040018006801b000400180230d5e002c00985c3000f006c16080308007000401080070292001400a81b900060bdc156823d002e0b840538029003e0024006812f0fe21b6436d86c100321d9c3ba82c70016378c0128212803f05240028015055a003c1b5803d0926007c16a800b21f20efc013801107b210d44e7846f120e06ac0c68777063a2c4a013c03d0cee03fc01a401f86d62f0c424849916f604fc1839208800f000400a80030036442c00582ad058a0064308800700420bdc11e8017003e0024243813321e2) (ReplayFast.packedGroup 2 0x401c8003003a00ec0008029004243648b0927b00120c7400884150079000e0008013001a025c0008015047a005c053800f00060014026801b000e1dcc3ba80490db600644f08483093200240d9803c800f06fc01e4005a2160012001c0010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28221 : (runProg 6 (evenMask 217) (s28221,get4 s28221 0) p28221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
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
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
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
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h40 h48 h68 h76 h84 h86 h88 h90 h102 h104 h106 h112 h116
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u82 := (R u88 (R u84 (R u68 Z1008 68) 84) 88)
  have u92 := (R u88 (R u84 (R u68 Z1013 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s28221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4178,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1048,(R Z5360 u86 86),Z1048,Z1048⟩,⟨Z2154,Z6336,Z2154,Z2154⟩,⟨(R Z3118 u116 116),(R Z7193 u82 82),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4737 u26 26) u76 76) u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1400,(R (R Z5549 u26 26) u90 90),Z1400,Z1400⟩,⟨Z2347,Z6580,Z2347,Z2347⟩,⟨(R u127 Z3256 127),(R (R (R Z7340 u83 83) u92 92) u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),Z4902,(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5821 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2610 49),(R Z6915 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3528,Z7632,Z3528,Z3528⟩⟩,⟨⟨Z721,(R Z5080 u86 86),Z721,Z721⟩,⟨(R u102 Z1960 102),Z6146,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2870,(R Z7047 u82 82),Z2870,Z2870⟩,⟨Z3767,Z7726,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4310 u86 86),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R Z5395 u86 86),Z1095,Z1095⟩,⟨Z2224,Z6444,Z2224,Z2224⟩,⟨(R u127 Z3163 127),(R (R Z7234 u82 82) u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4765,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1491,(R (R Z5584 u26 26) u90 90),Z1491,Z1491⟩,⟨(R (R Z2397 u106 106) u112 112),Z6628,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7422,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z581,(R (R Z4950 u76 76) u86 86),Z581,Z581⟩,⟨Z1788,Z5867,Z1788,Z1788⟩,⟨(R u49 Z2719 49),Z6960,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3602,(R Z7650 u92 92),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z747 79),Z5116,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2022,(R Z6184 u82 82),Z2022,Z2022⟩,⟨(R u113 Z2952 113),(R Z7110 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3831,Z7758,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4430,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5442,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2251,Z6494,Z2251,Z2251⟩,⟨Z3210,(R Z7252 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4815 u26 26) u90 90),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1520,Z5650,Z1520,Z1520⟩,⟨(R u113 Z2525 113),(R Z6692 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,Z7442,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z658 79),(R Z5002 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1820,Z6064,Z1820,Z1820⟩,⟨(R Z2774 u38 38),Z6986,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3647,(R (R Z7679 u92 92) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5156,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z2084,(R (R Z6222 u82 82) u116 116),Z2084,Z2084⟩,⟨(R Z3012 u106 106),Z7132,(R Z3012 u106 106),(R Z3012 u106 106)⟩,⟨Z3880,(R Z7815 u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4542,(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨(R Z1283 u90 90),(R (R Z5521 u26 26) u90 90),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z6538,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3227,(R (R Z7284 u82 82) u116 116),Z3227,Z3227⟩⟩,⟨⟨(R u65 Z447 65),Z4860,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5761 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2544 49),Z6893,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3460,(R Z7573 u92 92),Z3460,Z3460⟩⟩,⟨⟨Z705,(R (R Z5036 u76 76) u106 106),Z705,Z705⟩,⟨(R Z1892 u38 38),Z6100,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u63 Z2821 63),Z7022,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3718,(R Z7702 u116 116),Z3718,Z3718⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5329 u26 26) u86 86) u90 90),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2138,(R Z6272 u83 83),Z2138,Z2138⟩,⟨(R u127 Z3056 127),Z7166,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4038,(R Z7850 u116 116),Z4038,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4259 u26 26) u86 86) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1071 u86 86),(R Z5370 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2159,Z6348,Z2159,Z2159⟩,⟨(R (R Z3122 u92 92) u116 116),(R Z7200 u82 82),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z261,(R Z4743 u76 76),Z261,Z261⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5563 u26 26) u90 90),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u48 Z2352 48),Z6588,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3260 127),(R Z7347 u83 83),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4911 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5831,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2655,(R Z6921 u83 83),Z2655,Z2655⟩,⟨Z3542,(R Z7637 u92 92),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z727 15),(R Z5085 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1970 102),Z6154,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u88 Z2900 88),(R Z7051 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3774,(R Z7730 u116 116),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4378 u26 26) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,(R (R Z5400 u86 86) u106 106),Z1129,Z1129⟩,⟨Z2236,(R Z6452 u92 92),Z2236,Z2236⟩,⟨Z3175,(R Z7238 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z320 15),(R Z4786 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1497,(R Z5591 u106 106),Z1497,Z1497⟩,⟨(R u48 (R u40 Z2465 40) 48),(R Z6662 u116 116),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3292 127),(R Z7426 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z591 u4 4),(R (R (R Z4968 u26 26) u76 76) u90 90),(R Z591 u4 4),(R Z591 u4 4)⟩,⟨Z1798,Z6032,Z1798,Z1798⟩,⟨(R u113 Z2733 113),(R Z6972 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3616,(R (R Z7657 u92 92) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z751 79),Z5128,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2028 u104 104),(R Z6192 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z7115 u92 92) u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3858,Z7762,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4482,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1228 88),(R Z5488 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u48 Z2255 48),Z6512,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3214,(R Z7256 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),(R (R Z4820 u26 26) u90 90),(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1536,Z5660,Z1536,Z1536⟩,⟨(R u113 Z2529 113),Z6700,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3378,(R Z7450 u116 116),Z3378,Z3378⟩⟩,⟨⟨Z671,(R Z5013 u76 76),Z671,Z671⟩,⟨Z1826,Z6072,Z1826,Z1826⟩,⟨(R Z2778 u38 38),Z6990,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3663,(R Z7683 u92 92),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z792 79),Z5169,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2107,(R Z6230 u82 82),Z2107,Z2107⟩,⟨(R (R Z3016 u90 90) u106 106),Z7136,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩,⟨Z3886,Z7836,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z194,Z4566,Z194,Z194⟩,⟨Z1341,(R (R Z5531 u26 26) u90 90),Z1341,Z1341⟩,⟨(R Z2316 u47 47),Z6550,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨(R u63 Z3233 63),(R Z7288 u82 82),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z455,(R Z4876 u106 106),Z455,Z455⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5766,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6898 u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,Z7578,Z3467,Z3467⟩⟩,⟨⟨Z709,(R Z5042 u76 76),Z709,Z709⟩,⟨Z1897,Z6110,Z1897,Z1897⟩,⟨(R u127 Z2840 127),(R Z7028 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3735,Z7708,Z3735,Z3735⟩⟩,⟨⟨Z936,(R (R (R Z5334 u26 26) u86 86) u90 90),Z936,Z936⟩,⟨Z2142,(R Z6288 u83 83),Z2142,Z2142⟩,⟨(R u127 Z3063 127),(R Z7171 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4082 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4274 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1081,(R (R Z5375 u86 86) u106 106),Z1081,Z1081⟩,⟨Z2193,Z6412,Z2193,Z2193⟩,⟨(R u63 Z3128 63),(R Z7222 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4749 u76 76),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1464,(R (R (R Z5569 u26 26) u90 90) u106 106),Z1464,Z1464⟩,⟨(R u48 Z2360 48),Z6600,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3264,(R Z7352 u83 83),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R (R Z4938 u26 26) u76 76) u86 86) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1735 u38 38),(R Z5840 u106 106),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2670 u20 20),(R Z6934 u92 92),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3559,(R Z7641 u92 92),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z5102 u26 26) u90 90),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R (R u102 Z1974 102) u104 104),Z6164,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u49 Z2921 49),(R Z7067 u83 83),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3799,(R Z7738 u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4392 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1153 u24 24),(R Z5411 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2241,(R Z6464 u92 92),Z2241,Z2241⟩,⟨Z3196,(R Z7243 u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4792 u86 86) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1503,Z5605,Z1503,Z1503⟩,⟨(R u49 Z2510 49),Z6674,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3299 127),(R Z7432 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R (R Z4973 u26 26) u76 76) u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1810,Z6042,Z1810,Z1810⟩,⟨(R u113 Z2744 113),(R Z6977 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3633,(R Z7663 u92 92),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z757 79),Z5138,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z6202 u82 82),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2977,Z7119,Z2977,Z2977⟩,⟨Z3866,(R Z7766 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4502,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1256 u26 26),(R Z5493 u106 106),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u48 Z2260 48),(R Z6522 u116 116),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3219,(R Z7264 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4825 u26 26) u90 90),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1549 u90 90),Z5709,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2534 113),(R Z6708 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R Z7465 u116 116),Z3420,Z3420⟩⟩,⟨⟨Z690,(R Z5019 u76 76),Z690,Z690⟩,⟨(R u40 Z1835 40),Z6084,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u102 Z2787 102),Z6997,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3691,(R Z7687 u92 92),Z3691,Z3691⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5177 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2125,(R (R Z6246 u83 83) u92 92),Z2125,Z2125⟩,⟨(R u63 Z3023 63),Z7151,(R u63 Z3023 63),(R u63 Z3023 63)⟩,⟨(R Z3986 u86 86),(R Z7841 u116 116),(R Z3986 u86 86),(R Z3986 u86 86)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4637,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1356,(R (R Z5536 u26 26) u90 90),Z1356,Z1356⟩,⟨Z2326,(R Z6558 u116 116),Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R Z7292 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4882,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1630 u24 24),(R Z5773 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2572 113),(R (R Z6905 u82 82) u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3493,Z7592,Z3493,Z3493⟩⟩,⟨⟨Z713,(R Z5048 u76 76),Z713,Z713⟩,⟨(R u102 Z1905 102),(R Z6122 u92 92),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2849 127),Z7033,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3756,Z7718,Z3756,Z3756⟩⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5339 u26 26) u86 86) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2146,Z6306,Z2146,Z2146⟩,⟨Z3085,(R (R Z7177 u82 82) u83 83),Z3085,Z3085⟩,(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4290 u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1085,(R Z5380 u86 86),Z1085,Z1085⟩,⟨(R Z2212 u47 47),Z6436,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u127 Z3152 127),(R (R Z7228 u82 82) u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u102 Z277 102),Z4760,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1479,(R (R Z5575 u26 26) u90 90),Z1479,Z1479⟩,⟨(R u102 Z2382 102),Z6616,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3268 63),(R Z7368 u83 83),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4942 u76 76) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u102 Z1751 102),(R Z5846 u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2700,Z6941,Z2700,Z2700⟩,⟨Z3591,(R Z7646 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5108 u26 26) u90 90) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1978 40),(R (R Z6172 u82 82) u83 83),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u113 Z2940 113),Z7081,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3813,Z7754,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4414 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1171,Z5431,Z1171,Z1171⟩,⟨Z2246,(R Z6480 u92 92),Z2246,Z2246⟩,⟨Z3200,(R Z7247 u82 82),Z3200,Z3200⟩⟩,⟨⟨Z349,(R (R Z4799 u26 26) u90 90),Z349,Z349⟩,⟨Z1510,Z5627,Z1510,Z1510⟩,⟨(R u49 Z2518 49),Z6684,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3322,Z7438,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z647 79),(R Z4981 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1815,(R Z6054 u92 92),Z1815,Z1815⟩,⟨Z2755,(R Z6981 u92 92),Z2755,Z2755⟩,⟨Z3641,(R Z7673 u92 92),Z3641,Z3641⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5147,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u40 Z2049 40),(R Z6214 u82 82),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R Z2990 u26 26),(R Z7125 u116 116),(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3875,(R Z7788 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4522,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1273,(R (R (R Z5514 u26 26) u90 90) u106 106),Z1273,Z1273⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6530,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3223,(R (R Z7280 u82 82) u116 116),Z3223,Z3223⟩⟩,⟨⟨(R u65 Z437 65),Z4849,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1553,Z5716,Z1553,Z1553⟩,⟨(R u113 Z2540 113),(R Z6889 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3451,Z7484,Z3451,Z3451⟩⟩,⟨⟨Z695,(R Z5031 u76 76),Z695,Z695⟩,⟨(R u68 Z1859 68),(R Z6092 u116 116),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u102 Z2796 102),Z7004,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3708,(R Z7694 u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5313 u26 26) u86 86) u90 90),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2133 u106 106),(R Z6256 u83 83),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3045 127),Z7162,(R u127 Z3045 127),(R u127 Z3045 127)⟩,⟨(R (R Z3996 u26 26) u90 90),Z7845,(R (R Z3996 u26 26) u90 90),(R (R Z3996 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4698,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5541 u26 26) u90 90),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2342,Z6565,Z2342,Z2342⟩,⟨(R u127 Z3252 127),(R (R Z7332 u83 83) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4887 u106 106),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R Z1655 u92 92),Z5787,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2597 49),(R Z6911 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3500,Z7611,Z3500,Z3500⟩⟩,⟨⟨Z717,(R (R (R Z5074 u26 26) u86 86) u90 90),Z717,Z717⟩,⟨(R u102 Z1956 102),Z6132,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2859,(R (R Z7041 u82 82) u92 92),Z2859,Z2859⟩,⟨Z3762,Z7722,Z3762,Z3762⟩⟩,⟨⟨Z1027,(R (R Z5345 u86 86) u106 106),Z1027,Z1027⟩,⟨Z2150,Z6326,Z2150,Z2150⟩,⟨Z3092,(R (R Z7186 u82 82) u83 83),Z3092,Z3092⟩,Z4150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4182,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1063,(R Z5362 u86 86),Z1063,Z1063⟩,⟨Z2155,(R Z6338 u116 116),Z2155,Z2155⟩,⟨(R (R Z3119 u92 92) u116 116),(R Z7197 u82 82),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4738 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1401,(R (R Z5550 u26 26) u90 90),Z1401,Z1401⟩,⟨Z2348,Z6582,Z2348,Z2348⟩,⟨(R u127 Z3257 127),(R (R Z7341 u83 83) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4905 u76 76) u86 86),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5822 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2632 113),(R Z6916 u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3536,(R Z7633 u92 92),Z3536,Z3536⟩⟩,⟨⟨Z722,(R (R Z5081 u86 86) u106 106),Z722,Z722⟩,⟨(R u102 Z1967 102),Z6148,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u40 Z2871 40),(R Z7048 u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3769,(R Z7727 u116 116),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4314 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1096,(R Z5396 u86 86),Z1096,Z1096⟩,⟨Z2229,Z6446,Z2229,Z2229⟩,⟨(R u127 Z3164 127),(R (R (R Z7235 u82 82) u92 92) u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4766,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1494,(R (R Z5585 u26 26) u90 90),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6654,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),(R Z7423 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z588,(R (R Z4959 u76 76) u106 106),Z588,Z588⟩,⟨Z1789,Z5882,Z1789,Z1789⟩,⟨(R u113 Z2727 113),(R Z6968 u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3613,(R Z7651 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z748 79),Z5117,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z2024 u104 104),(R (R Z6186 u82 82) u92 92),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2953 113),(R Z7112 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3847,Z7759,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4458,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5457 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2252,Z6496,Z2252,Z2252⟩,⟨Z3211,(R Z7253 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),(R (R Z4816 u26 26) u90 90),(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨(R Z1525 u26 26),Z5653,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2526 113),Z6694,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3372,Z7443,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z659 79),(R Z5004 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1821,Z6066,Z1821,Z1821⟩,⟨Z2775,Z6987,Z2775,Z2775⟩,⟨Z3649,(R Z7680 u92 92),Z3649,Z3649⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5165 u106 106),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2093,(R (R Z6224 u82 82) u116 116),Z2093,Z2093⟩,⟨(R Z3013 u90 90),Z7133,(R Z3013 u90 90),(R Z3013 u90 90)⟩,⟨Z3881,Z7817,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4550,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨(R Z1285 u90 90),(R (R (R Z5525 u26 26) u90 90) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2295,Z6540,Z2295,Z2295⟩,⟨Z3228,(R Z7285 u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u65 Z449 65),(R Z4861 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5762,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2545 49),Z6895,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3462,(R (R Z7575 u92 92) u116 116),Z3462,Z3462⟩⟩,⟨⟨Z706,(R (R Z5039 u76 76) u106 106),Z706,Z706⟩,⟨(R Z1893 u38 38),(R Z6102 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2826 63),Z7023,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3719,Z7703,Z3719,Z3719⟩⟩,⟨⟨(R Z889 u26 26),(R (R (R Z5330 u26 26) u86 86) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2139,(R Z6276 u83 83),Z2139,Z2139⟩,⟨(R u127 Z3057 127),(R Z7167 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R Z4050 u76 76),Z7851,(R Z4050 u76 76),(R Z4050 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4262 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1072 u86 86),(R Z5371 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2162,(R Z6402 u92 92),Z2162,Z2162⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z7216 u82 82),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z264,(R (R Z4744 u76 76) u106 106),Z264,Z264⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R Z5564 u26 26) u90 90),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2354,(R Z6590 u116 116),Z2354,Z2354⟩,⟨(R u127 Z3261 127),(R Z7348 u83 83),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4914 u76 76) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1712,Z5835,Z1712,Z1712⟩,⟨Z2664,(R Z6923 u83 83),Z2664,Z2664⟩,⟨Z3553,(R Z7638 u92 92),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z728 15),(R Z5086 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R u102 Z1971 102) u104 104),Z6156,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7052 u82 82),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3793,(R Z7731 u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4382 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1141,(R (R Z5401 u86 86) u106 106),Z1141,Z1141⟩,⟨Z2237,(R Z6454 u92 92),Z2237,Z2237⟩,⟨Z3177,(R Z7239 u82 82),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z334 79),(R Z4788 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1499,Z5597,Z1499,Z1499⟩,⟨(R u48 (R u40 Z2472 40) 48),(R Z6664 u116 116),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,⟨(R u127 Z3294 127),(R Z7429 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z618,(R (R (R Z4969 u26 26) u76 76) u90 90),Z618,Z618⟩,⟨Z1799,(R Z6034 u82 82),Z1799,Z1799⟩,⟨(R u113 Z2738 113),(R Z6973 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3618,(R Z7658 u92 92),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z752 79),(R Z5131 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2029,(R Z6194 u82 82),Z2029,Z2029⟩,⟨Z2961,(R Z7116 u92 92),Z2961,Z2961⟩,⟨Z3860,(R Z7763 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4486 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5489 u106 106),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2257,Z6514,Z2257,Z2257⟩,⟨Z3216,(R Z7260 u82 82),Z3216,Z3216⟩⟩,⟨⟨Z406,(R (R Z4821 u26 26) u90 90),Z406,Z406⟩,⟨Z1542,Z5662,Z1542,Z1542⟩,⟨(R u113 Z2530 113),(R Z6702 u116 116),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,Z7451,Z3380,Z3380⟩⟩,⟨⟨Z686,(R (R Z5014 u76 76) u106 106),Z686,Z686⟩,⟨(R u40 Z1829 40),Z6078,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2779 u38 38),Z6991,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3665,(R Z7684 u92 92),Z3665,Z3665⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5173 u106 106),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z2108,(R Z6232 u82 82),Z2108,Z2108⟩,⟨(R (R Z3017 u90 90) u106 106),Z7140,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩,⟨Z3903,(R Z7837 u116 116),Z3903,Z3903⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4568,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1343,(R (R Z5532 u26 26) u90 90),Z1343,Z1343⟩,⟨(R Z2317 u47 47),Z6552,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R u63 Z3237 63),(R Z7289 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z459,Z4878,Z459,Z459⟩,⟨Z1606,(R Z5768 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2549 49),Z6900,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,Z7583,Z3488,Z3488⟩⟩,⟨⟨Z710,(R Z5044 u76 76),Z710,Z710⟩,⟨(R u102 Z1899 102),Z6112,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2841 127),Z7029,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3737,(R Z7709 u116 116),Z3737,Z3737⟩⟩,⟨⟨Z937,(R (R (R Z5335 u26 26) u86 86) u90 90),Z937,Z937⟩,⟨Z2143,(R Z6292 u83 83),Z2143,Z2143⟩,⟨Z3071,Z7172,Z3071,Z3071⟩,(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4276 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1082,(R Z5376 u86 86),Z1082,Z1082⟩,⟨Z2198,Z6426,Z2198,Z2198⟩,⟨(R u63 Z3136 63),(R (R Z7224 u82 82) u116 116),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4752 u86 86),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1465,(R (R (R Z5570 u26 26) u90 90) u106 106),Z1465,Z1465⟩,⟨(R u48 Z2361 48),Z6608,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3265 63),(R Z7353 u83 83),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4939 u76 76) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1736,(R Z5841 u106 106),Z1736,Z1736⟩,⟨(R Z2671 u20 20),Z6935,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3575,(R Z7642 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z5103 u26 26) u90 90),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u102 Z1975 102),Z6166,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2927 49),(R Z7070 u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3800,Z7739,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4402 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1158 88),(R (R (R Z5424 u26 26) u90 90) u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2242,(R Z6474 u92 92),Z2242,Z2242⟩,⟨Z3197,(R Z7244 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z343 79),(R Z4796 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1504,Z5614,Z1504,Z1504⟩,⟨(R u49 Z2511 49),Z6676,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3317,Z7434,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4974 u26 26) u76 76) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1812,Z6044,Z1812,Z1812⟩,⟨(R u113 Z2745 113),(R Z6978 u92 92),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3635,(R (R Z7664 u92 92) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z759 15),(R Z5141 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z2040 40),(R Z6204 u82 82),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2986,Z7120,Z2986,Z2986⟩,⟨Z3868,(R Z7767 u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4506,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1257 u26 26),(R (R Z5509 u26 26) u90 90),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u48 Z2261 48),(R Z6524 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3220,(R Z7267 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u1 Z423 1),Z4827,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1550 u86 86),(R Z5710 u106 106),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2536 113),Z6710,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3432,Z7479,Z3432,Z3432⟩⟩,⟨⟨Z691,(R Z5020 u76 76),Z691,Z691⟩,⟨Z1846,Z6086,Z1846,Z1846⟩,⟨Z2790,(R Z6998 u116 116),Z2790,Z2790⟩,⟨Z3697,Z7688,Z3697,Z3697⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5184,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2128,(R (R Z6248 u83 83) u92 92),Z2128,Z2128⟩,⟨(R u63 Z3024 63),Z7158,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨(R (R Z3993 u26 26) u90 90),Z7842,(R (R Z3993 u26 26) u90 90),(R (R Z3993 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4638,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1364,(R (R Z5537 u26 26) u90 90),Z1364,Z1364⟩,⟨Z2327,(R Z6560 u116 116),Z2327,Z2327⟩,⟨(R u127 Z3249 127),(R Z7296 u83 83),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4883 u106 106),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R Z1631 u24 24),Z5777,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2573 113),(R Z6906 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3495,Z7596,Z3495,Z3495⟩⟩,⟨⟨Z714,(R Z5050 u76 76),Z714,Z714⟩,⟨(R u102 Z1906 102),Z6126,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2850 127),(R Z7034 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3758,Z7719,Z3758,Z3758⟩⟩,⟨⟨Z1023,(R Z5340 u86 86),Z1023,Z1023⟩,⟨Z2147,Z6308,Z2147,Z2147⟩,⟨Z3086,(R (R Z7178 u82 82) u83 83),Z3086,Z3086⟩,(R (R Z4134 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4294 u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1086,(R Z5381 u86 86),Z1086,Z1086⟩,⟨(R Z2214 u47 47),(R Z6438 u116 116),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u127 Z3153 127),(R (R Z7229 u82 82) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4761 u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1480,(R (R Z5578 u26 26) u90 90),Z1480,Z1480⟩,⟨(R u102 Z2383 102),(R Z6618 u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3269 63),(R (R Z7374 u83 83) u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z568,(R (R Z4944 u76 76) u86 86),Z568,Z568⟩,⟨(R Z1762 u106 106),(R Z5850 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2706 49),Z6942,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3594,(R Z7647 u92 92),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5112 u26 26) u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2015,(R Z6174 u82 82),Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R Z7107 u92 92),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3817,Z7755,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4416 u26 26) u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1181 u83 83),Z5432,(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u48 Z2247 48),(R (R Z6482 u92 92) u116 116),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3201,(R Z7248 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z353,(R Z4806 u106 106),Z353,Z353⟩,⟨Z1514,Z5630,Z1514,Z1514⟩,⟨(R u49 Z2521 49),Z6686,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3324,Z7439,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z648 79),(R Z4983 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1817,(R Z6056 u92 92),Z1817,Z1817⟩,⟨Z2764,Z6982,Z2764,Z2764⟩,⟨Z3642,(R Z7676 u92 92),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z764 15),Z5152,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z6216 u82 82),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R Z2991 u26 26),Z7126,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3876,Z7789,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),(R Z4526 u106 106),(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨Z1274,(R (R Z5515 u26 26) u90 90),Z1274,Z1274⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z6532,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3224,(R Z7281 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z440 65),Z4851,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5730,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2541,Z6890,Z2541,Z2541⟩,⟨Z3452,Z7485,Z3452,Z3452⟩⟩,⟨⟨Z702,(R Z5033 u76 76),Z702,Z702⟩,⟨(R (R Z1865 u104 104) u116 116),Z6094,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2801 u86 86),(R Z7006 u116 116),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3710,Z7696,Z3710,Z3710⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5316 u86 86),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z2134 u106 106),(R Z6258 u83 83),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3049 127),Z7163,(R u127 Z3049 127),(R u127 Z3049 127)⟩,⟨Z4002,(R Z7846 u116 116),Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4706,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5543 u26 26) u90 90),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2343,Z6566,Z2343,Z2343⟩,⟨(R u127 Z3253 127),(R (R Z7333 u83 83) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4888 u106 106),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5817 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),(R Z6912 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3517,Z7626,Z3517,Z3517⟩⟩,⟨⟨Z718,(R Z5075 u86 86),Z718,Z718⟩,⟨(R u102 Z1957 102),Z6134,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2860,(R Z7042 u82 82),Z2860,Z2860⟩,⟨Z3763,Z7723,Z3763,Z3763⟩⟩,⟨⟨Z1037,(R Z5350 u86 86),Z1037,Z1037⟩,⟨Z2151,Z6328,Z2151,Z2151⟩,⟨Z3094,(R (R Z7190 u82 82) u92 92),Z3094,Z3094⟩,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4186,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1065,(R Z5363 u86 86),Z1065,Z1065⟩,⟨Z2156,Z6344,Z2156,Z2156⟩,⟨(R Z3120 u92 92),(R Z7198 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z244,(R Z4740 u76 76),Z244,Z244⟩,⟨Z1404,(R (R (R Z5559 u26 26) u90 90) u106 106),Z1404,Z1404⟩,⟨(R u48 Z2349 48),Z6584,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3258 127),(R Z7343 u83 83),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4908 u76 76),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5825,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2634 113),(R Z6917 u83 83),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3538,(R Z7634 u92 92),Z3538,Z3538⟩⟩,⟨⟨Z723,(R Z5082 u86 86),Z723,Z723⟩,⟨(R u102 Z1968 102),Z6150,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z2881 u24 24),(R Z7049 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3771,Z7728,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4370 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1098 u24 24),(R (R Z5397 u86 86) u106 106),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2230,Z6448,Z2230,Z2230⟩,⟨(R u127 Z3165 127),(R (R Z7236 u82 82) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z300,Z4767,Z300,Z300⟩,⟨Z1495,(R (R Z5586 u26 26) u90 90),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6656,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7424 u92 92),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R Z589 u4 4),(R Z4964 u76 76),(R Z589 u4 4),(R Z589 u4 4)⟩,⟨Z1796,(R Z5942 u116 116),Z1796,Z1796⟩,⟨(R u113 Z2731 113),Z6970,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3614,(R Z7655 u92 92),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z749 79),Z5125,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z2025 u104 104),(R (R Z6188 u82 82) u92 92),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2955 113),(R Z7113 u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3848,(R Z7760 u116 116),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4470,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5466 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u48 Z2253 48),Z6502,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3212,(R (R Z7254 u82 82) u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),(R (R Z4818 u26 26) u90 90),(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1529,(R Z5656 u106 106),Z1529,Z1529⟩,⟨(R u113 Z2527 113),Z6696,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3375,Z7444,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z660 79),(R Z5006 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u40 Z1823 40),Z6068,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R Z2776 u38 38),Z6988,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3651,(R Z7681 u92 92),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z786 79),Z5166,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2095,(R Z6226 u82 82),Z2095,Z2095⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z7134 u116 116),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩,⟨Z3883,Z7833,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z4558,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨(R Z1286 u90 90),(R (R Z5529 u26 26) u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2300,Z6546,Z2300,Z2300⟩,⟨Z3229,(R Z7286 u82 82),Z3229,Z3229⟩⟩,⟨⟨(R u65 Z450 65),Z4865,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5763,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2546 49),Z6896,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3464,(R Z7576 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z707,(R (R Z5040 u76 76) u106 106),Z707,Z707⟩,⟨(R Z1894 u38 38),(R Z6104 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2834 127),(R Z7024 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3722,Z7706,Z3722,Z3722⟩⟩,⟨⟨Z934,(R (R (R Z5332 u26 26) u86 86) u90 90),Z934,Z934⟩,⟨Z2140,(R Z6280 u83 83),Z2140,Z2140⟩,⟨(R u127 Z3061 127),Z7169,(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R (R Z4058 u76 76) u86 86),(R Z7852 u116 116),(R (R Z4058 u76 76) u86 86),(R (R Z4058 u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4266 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1074 u86 86),(R Z5372 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2189,Z6406,Z2189,Z2189⟩,⟨Z3124,(R Z7218 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z269 u38 38),(R Z4745 u76 76),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1447,(R (R Z5565 u26 26) u90 90),Z1447,Z1447⟩,⟨Z2355,(R Z6592 u116 116),Z2355,Z2355⟩,⟨(R u127 Z3262 127),(R Z7349 u83 83),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4919 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1733 u38 38),Z5836,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2668,(R Z6930 u83 83),Z2668,Z2668⟩,⟨Z3555,(R Z7639 u92 92),Z3555,Z3555⟩⟩,⟨⟨(R u15 Z731 15),(R Z5087 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6158 u116 116),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2912,(R (R Z7056 u83 83) u92 92),Z2912,Z2912⟩,⟨Z3794,Z7732,Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4384 u26 26) u90 90),Z35,Z35⟩,⟨Z1142,(R Z5406 u86 86),Z1142,Z1142⟩,⟨Z2238,(R Z6456 u92 92),Z2238,Z2238⟩,⟨Z3194,(R Z7240 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z335 79),(R Z4789 u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1500,Z5598,Z1500,Z1500⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6668,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3295 127),(R Z7430 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4971 u26 26) u76 76) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1800,(R Z6036 u82 82),Z1800,Z1800⟩,⟨(R u113 Z2739 113),(R Z6974 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3620,(R Z7659 u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z753 79),Z5135,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z6196 u82 82),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨Z2965,(R Z7117 u92 92),Z2965,Z2965⟩,⟨Z3861,Z7764,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4490,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1247,(R Z5491 u106 106),Z1247,Z1247⟩,⟨Z2258,Z6518,Z2258,Z2258⟩,⟨Z3217,(R (R Z7262 u82 82) u116 116),Z3217,Z3217⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4823 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5688 u106 106),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u113 Z2531 113),(R Z6704 u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,(R Z7458 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z688,(R Z5015 u76 76),Z688,Z688⟩,⟨(R u40 Z1830 40),Z6080,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2781,Z6992,Z2781,Z2781⟩,⟨Z3668,(R (R Z7685 u92 92) u116 116),Z3668,Z3668⟩⟩,⟨⟨Z811,(R Z5175 u106 106),Z811,Z811⟩,⟨Z2109,(R Z6236 u83 83),Z2109,Z2109⟩,⟨Z3018,Z7144,Z3018,Z3018⟩,⟨Z3955,Z7839,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4570,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1344,(R (R Z5534 u26 26) u90 90),Z1344,Z1344⟩,⟨(R Z2318 u47 47),Z6554,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u63 Z3238 63),(R (R Z7290 u82 82) u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z472,Z4880,Z472,Z472⟩,⟨(R Z1627 u24 24),(R Z5769 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2550 49),(R (R Z6901 u82 82) u83 83),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,Z7584,Z3489,Z3489⟩⟩,⟨⟨Z711,(R Z5045 u76 76),Z711,Z711⟩,⟨(R u102 Z1900 102),Z6118,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2846 127),Z7030,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3739,Z7710,Z3739,Z3739⟩⟩,⟨⟨(R Z939 u20 20),(R (R (R Z5337 u26 26) u86 86) u90 90),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2144,Z6298,Z2144,Z2144⟩,⟨Z3073,(R (R Z7173 u82 82) u83 83),Z3073,Z3073⟩,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4282 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1083,(R Z5377 u86 86),Z1083,Z1083⟩,⟨(R Z2210 u47 47),Z6430,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u63 Z3140 63),(R Z7226 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z4754 u26 26) u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1471,(R (R (R Z5571 u26 26) u90 90) u106 106),Z1471,Z1471⟩,⟨(R u48 Z2364 48),Z6610,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3266 63),(R Z7357 u83 83),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4940 u76 76) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1737 u38 38),(R Z5844 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2672 u20 20),Z6936,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3585,(R Z7643 u92 92),Z3585,Z3585⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R Z5104 u26 26) u90 90),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R (R u102 Z1976 102) u104 104),Z6168,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u49 Z2930 49),Z7071,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3810,Z7743,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4410 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1159 88),(R (R Z5428 u26 26) u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u48 Z2243 48),(R Z6476 u92 92),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3198,(R (R Z7245 u82 82) u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z344 79),(R Z4797 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1508,Z5615,Z1508,Z1508⟩,⟨(R u49 Z2514 49),(R Z6680 u116 116),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3318,Z7435,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4976 u26 26) u76 76) u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1813,Z6050,Z1813,Z1813⟩,⟨Z2750,(R (R Z6979 u92 92) u116 116),Z2750,Z2750⟩,⟨Z3637,(R Z7665 u92 92),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z760 15),Z5145,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z6210 u82 82),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R Z2988 u26 26),Z7123,(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3873,Z7768,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4510,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1259 u26 26),(R (R Z5510 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2262,Z6526,Z2262,Z2262⟩,⟨Z3221,(R Z7278 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u1 Z426 1),(R Z4831 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5714,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2537 113),Z6712,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3434,Z7481,Z3434,Z3434⟩⟩,⟨⟨Z693,(R (R Z5029 u76 76) u106 106),Z693,Z693⟩,⟨(R u68 Z1848 68),Z6088,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u102 Z2791 102),Z6999,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3701,Z7692,Z3701,Z3701⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5186,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2130 u106 106),(R Z6252 u83 83),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3025 63),Z7159,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨(R (R Z3994 u26 26) u90 90),(R Z7843 u116 116),(R (R Z3994 u26 26) u90 90),(R (R Z3994 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4654 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1366,(R (R Z5539 u26 26) u90 90),Z1366,Z1366⟩,⟨Z2338,Z6562,Z2338,Z2338⟩,⟨(R u127 Z3250 127),(R Z7305 u83 83),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4884 u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u88 Z1646 88),Z5780,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2575 113),(R Z6907 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3496,Z7604,Z3496,Z3496⟩⟩,⟨⟨Z715,(R Z5054 u76 76),Z715,Z715⟩,⟨Z1923,Z6128,Z1923,Z1923⟩,⟨(R u127 Z2852 127),(R Z7035 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3759,(R Z7720 u116 116),Z3759,Z3759⟩⟩,⟨⟨Z1025,(R Z5341 u86 86),Z1025,Z1025⟩,⟨Z2148,Z6310,Z2148,Z2148⟩,⟨Z3087,(R (R Z7179 u82 82) u83 83),Z3087,Z3087⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4302 u86 86),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1093,(R (R Z5390 u86 86) u106 106),Z1093,Z1093⟩,⟨Z2217,(R Z6440 u116 116),Z2217,Z2217⟩,⟨(R u127 Z3154 127),(R (R Z7230 u82 82) u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z284,Z4762,Z284,Z284⟩,⟨Z1481,(R (R Z5579 u26 26) u90 90),Z1481,Z1481⟩,⟨Z2384,(R Z6620 u116 116),Z2384,Z2384⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7397 u83 83),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z569,(R (R (R Z4945 u76 76) u86 86) u106 106),Z569,Z569⟩,⟨Z1765,(R Z5851 u106 106),Z1765,Z1765⟩,⟨(R u49 Z2707 49),(R Z6943 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3595,(R Z7648 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5113 u26 26) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2016,(R Z6176 u82 82),Z2016,Z2016⟩,⟨(R u113 Z2946 113),(R Z7108 u92 92),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3823,(R Z7756 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4418 u26 26) u90 90),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5436 u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u48 Z2248 48),(R Z6486 u92 92),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3208,(R Z7249 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R u40 Z357 40),(R (R Z4813 u26 26) u90 90),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1515,(R Z5632 u106 106),Z1515,Z1515⟩,⟨(R u49 Z2522 49),Z6688,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3325,Z7440,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4984 u76 76) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1818,Z6058,Z1818,Z1818⟩,⟨Z2768,Z6983,Z2768,Z2768⟩,⟨Z3644,(R Z7677 u92 92),Z3644,Z3644⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),Z5154,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u40 (R Z2053 u38 38) 40),(R Z6218 u82 82),(R u40 (R Z2053 u38 38) 40),(R u40 (R Z2053 u38 38) 40)⟩,⟨Z2992,Z7127,Z2992,Z2992⟩,⟨Z3878,Z7796,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4530,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1277,(R (R Z5518 u26 26) u90 90),Z1277,Z1277⟩,⟨(R (R Z2292 u76 76) u106 106),Z6534,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3225,(R Z7282 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u65 Z441 65),(R Z4852 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5737 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2542 49),Z6891,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,(R Z7486 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z703,(R Z5034 u76 76),Z703,Z703⟩,⟨Z1871,Z6096,Z1871,Z1871⟩,⟨Z2806,Z7007,Z2806,Z2806⟩,⟨Z3713,Z7699,Z3713,Z3713⟩⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R (R (R Z5327 u26 26) u86 86) u90 90),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2135,(R Z6260 u83 83),Z2135,Z2135⟩,⟨(R u127 Z3050 127),(R Z7164 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩,⟨Z4006,Z7848,Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4726,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1390 u92 92),(R (R (R Z5544 u26 26) u90 90) u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2344,Z6568,Z2344,Z2344⟩,⟨(R u127 Z3254 127),(R (R Z7338 u83 83) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4897,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5818 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2607 49),(R Z6913 u82 82),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3521,(R Z7630 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z719,(R Z5077 u86 86),Z719,Z719⟩,⟨(R u102 Z1958 102),Z6136,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u40 Z2862 40),(R Z7043 u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3764,(R Z7724 u116 116),Z3764,Z3764⟩⟩,⟨⟨Z1038,(R Z5352 u86 86),Z1038,Z1038⟩,⟨Z2152,Z6330,Z2152,Z2152⟩,⟨Z3100,(R Z7191 u82 82),Z3100,Z3100⟩,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4258 u26 26) u86 86) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1070 u86 86),(R Z5365 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2157,Z6346,Z2157,Z2157⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z7199 u82 82) u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z247,(R Z4741 u76 76),Z247,Z247⟩,⟨Z1413,(R (R Z5561 u26 26) u90 90),Z1413,Z1413⟩,⟨(R u48 Z2351 48),Z6586,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3259 127),(R Z7344 u83 83),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z512,(R Z4910 u76 76),Z512,Z512⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5829,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2645 u83 83) u116 116),(R (R Z6920 u83 83) u92 92),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3540,(R Z7635 u92 92),Z3540,Z3540⟩⟩,⟨⟨(R u15 Z726 15),(R Z5083 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1969 102),Z6152,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u88 Z2889 88),(R (R Z7050 u82 82) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3773,Z7729,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4374 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1100 u24 24),(R (R Z5398 u86 86) u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2235,(R Z6450 u92 92),Z2235,Z2235⟩,⟨(R u127 Z3166 127),(R (R Z7237 u82 82) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4785 u26 26) u86 86) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1496,Z5587,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6660,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7425 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z590 u4 4),(R (R (R Z4966 u26 26) u76 76) u90 90),(R Z590 u4 4),(R Z590 u4 4)⟩,⟨Z1797,Z6030,Z1797,Z1797⟩,⟨(R u113 Z2732 113),(R Z6971 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3615,(R Z7656 u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z750 79),Z5127,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2027 u104 104),(R Z6190 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2956 113),(R Z7114 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3854,Z7761,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z88,Z4474,Z88,Z88⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5481 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u48 Z2254 48),Z6510,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3213,(R Z7255 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4819 u26 26) u90 90) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1530,Z5658,Z1530,Z1530⟩,⟨(R u113 Z2528 113),Z6698,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3376,Z7448,Z3376,Z3376⟩⟩,⟨⟨Z669,(R Z5009 u76 76),Z669,Z669⟩,⟨(R u40 Z1824 40),Z6070,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R Z2777 u38 38),(R Z6989 u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3661,(R (R Z7682 u92 92) u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u79 Z787 79),Z5167,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2104,(R Z6228 u82 82),Z2104,Z2104⟩,⟨(R (R Z3015 u90 90) u106 106),Z7135,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,⟨Z3885,Z7835,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u76 76),(R Z4562 u106 106),(R (R u68 Z189 68) u76 76),(R (R u68 Z189 68) u76 76)⟩,⟨Z1287,(R (R Z5530 u26 26) u90 90),Z1287,Z1287⟩,⟨Z2303,Z6548,Z2303,Z2303⟩,⟨(R u63 Z3232 63),(R (R Z7287 u82 82) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4866,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5765,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2547 49),Z6897,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,(R Z7577 u92 92),Z3465,Z3465⟩⟩,⟨⟨Z708,(R (R Z5041 u76 76) u106 106),Z708,Z708⟩,⟨(R Z1896 u38 38),(R Z6108 u83 83),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2837 127),Z7027,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3733,Z7707,Z3733,Z3733⟩⟩,⟨⟨Z935,(R (R (R (R Z5333 u26 26) u86 86) u90 90) u106 106),Z935,Z935⟩,⟨Z2141,(R (R Z6282 u83 83) u116 116),Z2141,Z2141⟩,⟨(R u127 Z3062 127),(R Z7170 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4060 u76 76) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4270 u86 86),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1075,(R Z5374 u86 86),Z1075,Z1075⟩,⟨Z2191,Z6410,Z2191,Z2191⟩,⟨(R u63 Z3127 63),(R Z7221 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4748 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1452,(R (R (R Z5567 u26 26) u90 90) u106 106),Z1452,Z1452⟩,⟨Z2358,Z6596,Z2358,Z2358⟩,⟨(R u127 Z3263 127),(R Z7351 u83 83),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4937 u76 76) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1734 u38 38),(R Z5838 u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2669 u20 20),Z6933,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3557,(R (R Z7640 u92 92) u116 116),Z3557,Z3557⟩⟩,⟨⟨(R u15 Z732 15),Z5089,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z6160 u116 116),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2920 49),(R Z7057 u83 83),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3795,Z7736,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4390 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1151 u24 24),(R Z5410 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2240,(R Z6462 u92 92),Z2240,Z2240⟩,⟨Z3195,(R Z7242 u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z340 79),(R Z4791 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1502,Z5600,Z1502,Z1502⟩,⟨(R u49 Z2509 49),Z6672,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3297 127),(R (R Z7431 u92 92) u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R (R Z4972 u26 26) u76 76) u90 90) u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1808,(R Z6040 u83 83),Z1808,Z1808⟩,⟨(R u113 Z2743 113),(R Z6976 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3632,(R Z7662 u92 92),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z754 79),Z5137,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z6200 u82 82),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z2968,Z7118,Z2968,Z2968⟩,⟨Z3863,Z7765,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4494,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1248,(R Z5492 u106 106),Z1248,Z1248⟩,⟨(R u48 Z2259 48),Z6520,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3218,(R Z7263 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4824 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5692 u106 106),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2533 113),(R Z6706 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,Z7459,Z3418,Z3418⟩⟩,⟨⟨Z689,(R Z5018 u76 76),Z689,Z689⟩,⟨Z1832,Z6082,Z1832,Z1832⟩,⟨(R u102 Z2782 102),Z6996,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3670,(R (R Z7686 u92 92) u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5176 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2122,(R Z6244 u83 83),Z2122,Z2122⟩,⟨(R u63 Z3019 63),(R Z7149 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,⟨Z3978,(R Z7840 u116 116),Z3978,Z3978⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4622 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1355,(R (R (R Z5535 u26 26) u90 90) u106 106),Z1355,Z1355⟩,⟨(R Z2319 u47 47),Z6556,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z7291 u82 82) u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z477,Z4881,Z477,Z477⟩,⟨Z1629,(R Z5772 u106 106),Z1629,Z1629⟩,⟨(R u49 Z2551 49),(R Z6902 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,Z7586,Z3491,Z3491⟩⟩,⟨⟨Z712,(R Z5046 u76 76),Z712,Z712⟩,⟨(R u102 Z1901 102),Z6120,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2847 127),(R Z7031 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3741,Z7711,Z3741,Z3741⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5338 u26 26) u86 86) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2145,(R Z6302 u92 92),Z2145,Z2145⟩,⟨Z3082,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3082,Z3082⟩,(R Z4114 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4286 u86 86) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1084,(R Z5379 u86 86),Z1084,Z1084⟩,⟨(R Z2211 u47 47),Z6434,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u127 Z3151 127),(R (R Z7227 u82 82) u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z275,Z4756,Z275,Z275⟩,⟨Z1478,(R (R Z5574 u26 26) u90 90),Z1478,Z1478⟩,⟨Z2367,Z6612,Z2367,Z2367⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7359 u83 83) u116 116),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4941 u76 76) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1750 102),(R Z5845 u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2673 u20 20),Z6937,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3589,(R Z7644 u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5105 u26 26) u90 90),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1977,(R (R Z6170 u82 82) u83 83),Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R Z7079 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3811,(R Z7745 u116 116),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4412 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1165 88),(R (R Z5429 u26 26) u90 90),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2245,(R Z6478 u92 92),Z2245,Z2245⟩,⟨Z3199,(R Z7246 u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z346 79),(R Z4798 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1509,Z5616,Z1509,Z1509⟩,⟨(R u49 Z2515 49),Z6682,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3320,Z7436,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4977 u26 26) u76 76) u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1814,Z6052,Z1814,Z1814⟩,⟨Z2753,(R Z6980 u92 92),Z2753,Z2753⟩,⟨Z3639,(R Z7666 u92 92),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z761 15),Z5146,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z6212 u82 82),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R Z2989 u26 26),Z7124,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3874,Z7787,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4514,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1260 u26 26),(R (R Z5511 u26 26) u90 90),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2276,Z6528,Z2276,Z2276⟩,⟨Z3222,(R Z7279 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z434 65),Z4836,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5715,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2538 113),(R Z6884 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3437,(R Z7483 u116 116),Z3437,Z3437⟩⟩,⟨⟨Z694,(R Z5030 u76 76),Z694,Z694⟩,⟨(R u68 Z1853 68),(R Z6090 u116 116),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u102 Z2793 102),Z7000,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3703,Z7693,Z3703,Z3703⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5191,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2131 u106 106),(R Z6254 u83 83),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3037 63),Z7161,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨(R (R Z3995 u26 26) u90 90),Z7844,(R (R Z3995 u26 26) u90 90),(R (R Z3995 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4686,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1383,(R (R Z5540 u26 26) u90 90),Z1383,Z1383⟩,⟨Z2339,Z6564,Z2339,Z2339⟩,⟨(R u127 Z3251 127),(R Z7331 u83 83),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4886 u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u88 Z1647 88),Z5786,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6908 u82 82),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3498,(R Z7609 u116 116),Z3498,Z3498⟩⟩,⟨⟨Z716,(R Z5056 u76 76),Z716,Z716⟩,⟨(R u102 Z1955 102),Z6130,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2855,Z7036,Z2855,Z2855⟩,⟨Z3760,Z7721,Z3760,Z3760⟩⟩,⟨⟨Z1026,(R Z5342 u86 86),Z1026,Z1026⟩,⟨Z2149,Z6312,Z2149,Z2149⟩,⟨Z3091,(R (R Z7182 u82 82) u83 83),Z3091,Z3091⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4306 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1094,(R Z5394 u86 86),Z1094,Z1094⟩,⟨Z2219,Z6442,Z2219,Z2219⟩,⟨(R u127 Z3162 127),(R (R Z7233 u82 82) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4763,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1482,(R (R Z5580 u26 26) u90 90),Z1482,Z1482⟩,⟨(R u102 Z2394 102),Z6624,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3271 63),Z7412,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z577,(R (R Z4946 u76 76) u86 86),Z577,Z577⟩,⟨Z1786,Z5860,Z1786,Z1786⟩,⟨(R u49 Z2712 49),Z6944,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3596,(R (R Z7649 u92 92) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5114 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2019,(R Z6182 u82 82),Z2019,Z2019⟩,⟨(R u113 Z2947 113),(R Z7109 u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3830,Z7757,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4426,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5438,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u48 Z2249 48),(R Z6488 u92 92),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3209,(R Z7251 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u68 Z380 68),(R (R Z4814 u26 26) u90 90),(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1516,(R Z5635 u106 106),Z1516,Z1516⟩,⟨(R u49 Z2524 49),(R Z6690 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R Z7441 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z657 79),(R Z4988 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u40 Z1819 40),Z6062,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2771,Z6984,Z2771,Z2771⟩,⟨Z3645,(R Z7678 u92 92),Z3645,Z3645⟩⟩,⟨⟨(R u15 Z766 15),Z5155,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2083,(R Z6220 u82 82),Z2083,Z2083⟩,⟨Z3002,Z7131,Z3002,Z3002⟩,⟨Z3879,(R Z7812 u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4534,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨(R Z1282 u90 90),(R (R Z5519 u26 26) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6536,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3226,(R Z7283 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u65 Z446 65),Z4857,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5750,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2543 49),Z6892,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,Z7488,Z3458,Z3458⟩⟩,⟨⟨Z704,(R Z5035 u76 76),Z704,Z704⟩,⟨Z1885,Z6098,Z1885,Z1885⟩,⟨(R u63 Z2815 63),(R Z7013 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3716,Z7700,Z3716,Z3716⟩⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5328 u26 26) u86 86) u90 90),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2137,(R Z6264 u83 83),Z2137,Z2137⟩,⟨(R u127 Z3051 127),Z7165,(R u127 Z3051 127),(R u127 Z3051 127)⟩,⟨Z4018,(R Z7849 u116 116),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4735 u76 76) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5548 u26 26) u90 90),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2345,Z6572,Z2345,Z2345⟩,⟨(R u127 Z3255 127),(R (R Z7339 u83 83) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4901,(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5820 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2609 49),(R (R Z6914 u82 82) u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3524,(R Z7631 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z720,(R Z5078 u86 86),Z720,Z720⟩,⟨(R u102 Z1959 102),Z6140,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u40 Z2865 40),(R Z7044 u82 82),(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3765,Z7725,Z3765,Z3765⟩⟩,⟨⟨Z1046,(R Z5353 u86 86),Z1046,Z1046⟩,⟨Z2153,Z6334,Z2153,Z2153⟩,⟨Z3109,(R Z7192 u82 82),Z3109,Z3109⟩,Z4170⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28221 ok28221)
