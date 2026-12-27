import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s30899 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522875) (lf 8117513256112264724548) (lf 90117)) (node (lf 1335331) (lf 1080949679992307736) (lf 1335331) (lf 1335331)) (node (lf 7047159877) (lf 76972189384712) (lf 7047159877) (lf 7047159877)) (node (lf 16040943791) (lf 8707601870102859120652) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 11142328850567594852366) (lf 1116978477548273692) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1089990970752647314) (lf 105014501376038) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2039929) (lf 6936741465019331723284) (lf 2039929) (lf 2039929))) (node (node (lf 7748434236364146507923) (lf 819750800632234030) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 1135012667535654956) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126020867820175514) (lf 1062926485121237000) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 139104664527069) (lf 882795693897973796) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 51131384569869) (lf 8855139796094808195088) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953559227) (lf 9150449853951027707962) (lf 12953559227) (lf 12953559227)) (node (lf 1099008066820014244) (lf 990893079265738760) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3260685) (lf 8707836073776157229098) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335443) (lf 3457353) (lf 990900776652734534) (lf 1335443)) (node (lf 1876133) (lf 927837185984806936) (lf 1876133) (lf 1876133)) (node (lf 13893197963) (lf 115455096930312) (lf 13893197963) (lf 13893197963)) (node (lf 7852679219) (lf 6936777489418304241676) (lf 7852679219) (lf 7852679219))) (node (node (lf 86321394720901) (lf 3359103) (lf 86321394720901) (lf 86321394720901)) (node (lf 1974417) (lf 864776895999770652) (lf 1974417) (lf 1974417)) (node (lf 64327403610133) (lf 945857083193573432) (lf 64327403610133) (lf 64327403610133)) (node (lf 136905775554777) (lf 8707745989688981749780) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1677910023) (lf 102265520816186) (lf 1677910023) (lf 1677910023)) (node (lf 1405189058262908952) (lf 1117012562409111596) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 16980353181) (lf 1098959680723648520) (lf 16980353181) (lf 16980353181)) (node (lf 1007711) (lf 1062939679261524004) (lf 1007711) (lf 1007711))) (node (node (lf 121506840682637) (lf 8855220860888101011472) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564859) (lf 981890277923520576) (lf 1564859) (lf 1564859)) (node (lf 13282196226605860044900) (lf 972885277557686280) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375389) (lf 9003074055346641010738) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3490135) (lf 9003074072938827055186) (lf 13221666949)) (node (lf 1400875) (lf 105558753935384) (lf 1400875) (lf 1400875)) (node (lf 129757137682628) (lf 860290892316508172) (lf 129757137682628) (lf 129757137682628)) (node (lf 68727597867093) (lf 7748515293456293724172) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706443) (lf 107212048072720) (lf 13892706443) (lf 13892706443)) (node (lf 12416606373) (lf 8855419025868775440412) (lf 12416606373) (lf 12416606373)) (node (lf 135804116066455) (lf 107759119622212) (lf 135804116066455) (lf 135804116066455)) (node (lf 8255135803) (lf 1098959680724336660) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759285257) (lf 119857706909780) (lf 31337759285257) (lf 31337759285257)) (node (lf 67623924949035) (lf 1135002771931168814) (lf 67623924949035) (lf 67623924949035)) (node (lf 942183) (lf 945847186716147720) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 9002893904764476096550) (lf 2105473) (lf 2105473))) (node (node (lf 221199) (lf 7600923328666862616592) (lf 221199) (lf 221199)) (node (lf 680003) (lf 8043744299713359953998) (lf 680003) (lf 680003)) (node (lf 16846250155) (lf 1062960569982205960) (lf 16846250155) (lf 16846250155)) (node (lf 3326245) (lf 990893080071340088) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271623) (lf 3260777) (lf 13745036271623) (lf 13745036271623)) (node (lf 33538124898341) (lf 1117010363385823256) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071970524325265550) (lf 860278799299035172) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121147507) (lf 9003001976861882023948) (lf 8121147507) (lf 8121147507))) (node (node (lf 1812111379) (lf 927831143905607708) (lf 1812111379) (lf 1812111379)) (node (lf 16443023509) (lf 100061195714604) (lf 16443023509) (lf 16443023509)) (node (lf 16711885015) (lf 1098999268176199772) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366077) (lf 801730900605157412) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10537361547) (lf 819734300642705424) (lf 10537361547) (lf 10537361547)) (node (lf 9224227824150619963546) (lf 9150512902146787754038) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7315726437) (lf 828760191729549320) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 7231970447087142141994) (lf 3162371) (lf 3162371))) (node (node (lf 1564823) (lf 8043744265628499492880) (lf 1564823) (lf 1564823)) (node (lf 1035945575865442498) (lf 1135043453861691476) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175177963) (lf 6051198665889813790732) (lf 16175177963) (lf 16175177963)) (node (lf 3522863) (lf 9002956967253887303740) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155659) (lf 3375425) (lf 8117540277710028996676) (lf 155659)) (node (lf 417827) (lf 100059182366744) (lf 417827) (lf 417827)) (node (lf 729097) (lf 90166329114632) (lf 729097) (lf 729097)) (node (lf 8855513644349823500462) (lf 747674510937079820) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 16040452267) (lf 7084369465202851627036) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369429) (lf 828755796300333098) (lf 48933972369429) (lf 48933972369429)) (node (lf 70926621122665) (lf 801722104512135188) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 46731190509587) (lf 927837191689322542) (lf 46731190509587) (lf 46731190509587)) (node (lf 7010591510958326464662) (lf 1080977167783411756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294557) (lf 765693303332175880) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131228) (lf 8707755005684329529380) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 85837127663781805736280076) (lf 837748699420786704) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980091067) (lf 1080966172667183162) (lf 16980091067) (lf 16980091067)) (node (lf 7047274567) (lf 882808885621522440) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 1098971775352242218) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409359877) (lf 3293515) (lf 945866979402203210) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 1116988373152940056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314800843) (lf 120959097602056) (lf 129207314800843) (lf 129207314800843)) (node (lf 7718199347) (lf 7231952416195958210572) (lf 7718199347) (lf 7718199347))) (node (node (lf 702640716170477700) (lf 3506559) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289668611578869858322) (lf 9298023790048298139676) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 64327135043605) (lf 882810542942093372) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303956283577) (lf 909808495569223700) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3691175943) (lf 1135009371618508858) (lf 3691175943) (lf 3691175943)) (node (lf 16711622839) (lf 819750795330633774) (lf 16711622839) (lf 16711622839)) (node (lf 17248788697) (lf 828752495148040200) (lf 17248788697) (lf 17248788697)) (node (lf 115457138689183988937637950) (lf 6789167522324991524902) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719730829) (lf 7600878292670588829712) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806208975238779568160) (lf 8043744292016778559552) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7315742795) (lf 1098986069003108360) (lf 7315742795) (lf 7315742795)) (node (lf 3490077) (lf 9002857885863061717048) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1006706695) (lf 3539291) (lf 1098997064119681112) (lf 1006706695)) (node (lf 32438747488267) (lf 1135012667535654936) (lf 32438747488267) (lf 32438747488267)) (node (lf 129757137633420) (lf 945860934504169484) (lf 129757137633420) (lf 129757137633420)) (node (lf 13724918087124272316500) (lf 9002893890470824935436) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 7600842263877932630150) (lf 1116982327450206224) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685041813) (lf 9298239962830412316700) (lf 12685041813) (lf 12685041813)) (node (lf 1108003719927611542) (lf 108864469794886) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16980598971) (lf 747687705076613156) (lf 16980598971) (lf 16980598971))) (node (node (lf 84626873552489231146975240) (lf 981902377450422358) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916399648939) (lf 9150666020136072118318) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925349) (lf 801734195516096520) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 8707836071577133973542) (lf 8658034801) (lf 8658034801))) (node (node (lf 778263) (lf 8855301925681393827856) (lf 778263) (lf 778263)) (node (lf 1728707) (lf 9150566958536455831630) (lf 1728707) (lf 1728707)) (node (lf 68727060930667) (lf 1062964968028782600) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162411) (lf 1098979471933636664) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1138699) (lf 3309933) (lf 1138699) (lf 1138699)) (node (lf 59927477723179) (lf 1117024657037197336) (lf 59927477723179) (lf 59927477723179)) (node (lf 925713) (lf 90166933577764) (lf 925713) (lf 925713)) (node (lf 7986798679) (lf 6272631656766815633428) (lf 7986798679) (lf 7986798679))) (node (node (lf 3422773267) (lf 1134996726765027356) (lf 3422773267) (lf 3422773267)) (node (lf 1098979476094877844) (lf 1135007169977434156) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 67626072694859) (lf 134148204068959) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672658419772) (lf 8117396144929766834212) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111123) (lf 79170474541072) (lf 14698111123) (lf 14698111123)) (node (lf 35738222026781) (lf 1116992771199762486) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 945853783786012680) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 846770195413827626) (lf 3227907) (lf 3227907))) (node (node (lf 2214830105) (lf 9298140877041540218896) (lf 2214830105) (lf 2214830105)) (node (lf 8486466157489704943750) (lf 9150666044325327929434) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980517101) (lf 8117234002149041668108) (lf 16980517101) (lf 16980517101)) (node (lf 3309875) (lf 990895279094595644) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 990899677141106756) (lf 1204357)) (node (lf 1466531) (lf 5637505048) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 105015708942344) (lf 1663051) (lf 1663051)) (node (lf 7584194665) (lf 6936741460621285212172) (lf 7584194665) (lf 7584194665))) (node (node (lf 9887580933094851559428) (lf 3219847) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403384971431) (lf 9297978754052024352796) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327135158341) (lf 105014769811498) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528305946681) (lf 9002839851673342902292) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10182981046451145187346) (lf 981880387217866798) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 9076653868811560468630) (lf 119852807913516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567303803656110108) (lf 882786895388639240) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 9335178535360133824700) (lf 8707809048879858073636) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 103914386186389) (lf 981863889644126224) (lf 103914386186389) (lf 103914386186389)) (node (lf 16980091037) (lf 9150566947541339553850) (lf 16980091037) (lf 16980091037)) (node (lf 16040911015) (lf 972880879511109640) (lf 16040911015) (lf 16040911015)) (node (lf 3293461) (lf 8707709977384637136946) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483134469) (lf 3277139) (lf 1098989367538286666) (lf 2483134469)) (node (lf 15503581351) (lf 100061195714584) (lf 15503581351) (lf 15503581351)) (node (lf 13624713357) (lf 129755190755336) (lf 13624713357) (lf 13624713357)) (node (lf 16443662515) (lf 828739304229896204) (lf 16443662515) (lf 16443662515))) (node (node (lf 3154239499) (lf 89619861536784) (lf 3154239499) (lf 3154239499)) (node (lf 12550856883) (lf 8855364982673246896156) (lf 12550856883) (lf 12550856883)) (node (lf 103366625961301253300994070) (lf 103361073111100) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153058410315284664) (lf 9002956945263654748180) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429642899) (lf 963877535526600768) (lf 14429642899) (lf 14429642899)) (node (lf 1581241) (lf 864786791604420654) (lf 1581241) (lf 1581241)) (node (lf 14765719712) (lf 909817289648668680) (lf 14765719712) (lf 14765719712)) (node (lf 2105535) (lf 8707664934791293583398) (lf 2105535) (lf 2105535))) (node (node (lf 8117414157133615939724) (lf 9150404794865009737744) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11806492703664705568800) (lf 9150666030031676768320) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7181262891) (lf 990900775847247880) (lf 7181262891) (lf 7181262891)) (node (lf 3440927) (lf 8707746009480191049784) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4764917767) (lf 3318163) (lf 9003074078436385194076) (lf 4764917767)) (node (lf 102816082649227) (lf 1080977167783411736) (lf 102816082649227) (lf 102816082649227)) (node (lf 5302214671) (lf 1062954524816015372) (lf 5302214671) (lf 5302214671)) (node (lf 16712114419) (lf 909804097522712588) (lf 16712114419) (lf 16712114419))) (node (node (lf 1140957193) (lf 95668450738200) (lf 1140957193) (lf 1140957193)) (node (lf 16443138197) (lf 95663149137964) (lf 16443138197) (lf 16443138197)) (node (lf 48934106603545) (lf 990907379560972370) (lf 48934106603545) (lf 48934106603545)) (node (lf 16846250171) (lf 7231889378995314442276) (lf 16846250171) (lf 16846250171))) (node (node (lf 84628054252200188107210760) (lf 1080983764853276739) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001394393259) (lf 837769591886659638) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990887) (lf 891806189405683720) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 801734199140040746) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319067) (lf 7896134284241535614992) (lf 1319067) (lf 1319067)) (node (lf 125357547602052) (lf 9298276019115222040654) (lf 125357547602052) (lf 125357547602052)) (node (lf 68726792429613) (lf 1062968266563715080) (lf 68726792429613) (lf 68726792429613)) (node (lf 3391789) (lf 7969876248729490063420) (lf 3391789) (lf 3391789)))) (node (node (node (lf 5033271307) (lf 3408241) (lf 5033271307) (lf 5033271307)) (node (lf 59926403915789) (lf 819740897712635932) (lf 59926403915789) (lf 59926403915789)) (node (lf 102158438002440724053245970) (lf 860288695038050342) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130775) (lf 738671709728833556) (lf 16712130775) (lf 16712130775))) (node (node (lf 10403094675) (lf 105564055535660) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 1116994970222805036) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733439179) (lf 828739301008310280) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792886373586534460) (lf 7231970443788607258660) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 8043618171440365453450) (lf 1116971880478343184) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570860061) (lf 9150566945342316298294) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 1062947375842476040) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 8707746001783609655338) (lf 3318163) (lf 3318163))) (node (node (lf 4362346521) (lf 85764859985944) (lf 4362346521) (lf 4362346521)) (node (lf 729159) (lf 105013293342740) (lf 729159) (lf 729159)) (node (lf 7584211023) (lf 6272631652368769122316) (lf 7584211023) (lf 7584211023)) (node (lf 3506487) (lf 7969885260326791331908) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1204359) (lf 3260741) (lf 9003074065242245660740) (lf 1204359)) (node (lf 10773348923200854310916) (lf 136347495268376) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12175328519691862294538) (lf 108864469516296) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 17248952557) (lf 765688909446594572) (lf 17248952557) (lf 17248952557))) (node (node (lf 9887652997286160605188) (lf 3441021) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1433745) (lf 8855274910680699322396) (lf 1433745) (lf 1433745)) (node (lf 64327672078421) (lf 97863514972210) (lf 64327672078421) (lf 64327672078421)) (node (lf 113643749955258445950812216) (lf 7748515297854340235284) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537312403) (lf 864791194952532022) (lf 10537312403) (lf 10537312403)) (node (lf 66524279136281) (lf 981902372551442476) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980353243) (lf 972858889278226440) (lf 16980353243) (lf 16980353243)) (node (lf 1056879) (lf 9002983975657512042532) (lf 1056879) (lf 1056879))) (node (node (lf 88521223348365) (lf 6862972500923845558288) (lf 88521223348365) (lf 88521223348365)) (node (lf 516155) (lf 8043708263219759530048) (lf 516155) (lf 516155)) (node (lf 1108016365720617126) (lf 1098981670956531720) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3424537) (lf 909824988243640370) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630814725) (lf 3539285) (lf 990907373722501202) (lf 4630814725)) (node (lf 1368229) (lf 864793387331960856) (lf 1368229) (lf 1368229)) (node (lf 15906611397) (lf 860268902083624972) (lf 15906611397) (lf 15906611397)) (node (lf 16846315699) (lf 7969840193544191967244) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 819744752043212816) (lf 9731956871) (lf 9731956871)) (node (lf 16308986035) (lf 1080949679992766492) (lf 16308986035) (lf 16308986035)) (node (lf 135804250415315) (lf 909834883244310596) (lf 135804250415315) (lf 135804250415315)) (node (lf 1153058410180837560) (lf 9002983966861419020308) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 963870385950048390) (lf 1135012670153392192) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1531963) (lf 8855364992568851546158) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 90166933094408) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 8707709970787567370278) (lf 2023663) (lf 2023663))) (node (node (lf 270359) (lf 837748701165731856) (lf 270359) (lf 270359)) (node (lf 9445602264933595545760) (lf 981897974504915022) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906726059) (lf 945866977925742600) (lf 15906726059) (lf 15906726059)) (node (lf 3195173) (lf 909828286778523704) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 11208417415) (lf 11208417415)) (node (lf 1053944579064422562) (lf 119852807913496) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 130855776895174) (lf 846758100181942292) (lf 130855776895174) (lf 130855776895174)) (node (lf 16712114405) (lf 972854492306014220) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805715085) (lf 85766403620892) (lf 10805715085) (lf 10805715085)) (node (lf 16443187349) (lf 1116988373152940076) (lf 16443187349) (lf 16443187349)) (node (lf 8120901717) (lf 1098993770618060882) (lf 8120901717) (lf 8120901717)) (node (lf 68727732084845) (lf 8117333094534983532580) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 3959660571) (lf 1135039058432458864) (lf 3959660571) (lf 3959660571)) (node (lf 138001260044443) (lf 864791189650931766) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990851) (lf 990885382684229640) (lf 1990851) (lf 1990851)) (node (lf 2105593) (lf 8117396148228301717546) (lf 2105593) (lf 2105593))) (node (node (lf 1269911) (lf 981863889644453904) (lf 1269911) (lf 1269911)) (node (lf 6912794631) (lf 1080983764853276756) (lf 6912794631) (lf 6912794631)) (node (lf 13429788193594314407980) (lf 1098999263142838280) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3359023) (lf 7969885255928744820796) (lf 3359023) (lf 3359023)))) (node (node (node (lf 5033517067) (lf 3228021) (lf 5033517067) (lf 5033517067)) (node (lf 11068532865973856010252) (lf 85767544471580) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 120410953375891) (lf 909832139229970470) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 7748380189865518874644) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 131952334995500) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 963875879145439276) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003407855771) (lf 945832893064773640) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067180221) (lf 8707709969688055742500) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51129505521677) (lf 6862891436130552741904) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723570745373) (lf 9298276005921082507318) (lf 68723570745373) (lf 68723570745373)) (node (lf 15906676901) (lf 891813885987192840) (lf 15906676901) (lf 15906676901)) (node (lf 3227913) (lf 8707755008982864412714) (lf 3227913) (lf 3227913))) (node (node (lf 1319069) (lf 864776894657298456) (lf 1319069) (lf 1319069)) (node (lf 7047012361) (lf 105015709261880) (lf 7047012361) (lf 7047012361)) (node (lf 16175194343) (lf 7305649320498383061004) (lf 16175194343) (lf 16175194343)) (node (lf 3359035) (lf 9002902928456405270596) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3244349) (lf 945863680867319876) (lf 155653)) (node (lf 303139) (lf 1116978477548142616) (lf 303139) (lf 303139)) (node (lf 5973254153) (lf 105013292728328) (lf 5973254153) (lf 5973254153)) (node (lf 16040911055) (lf 9002749775282748817420) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476787339) (lf 3375481) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594819598) (lf 1134992876326191132) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076883) (lf 1062954526560845862) (lf 51133264076883) (lf 51133264076883)) (node (lf 66528440393833) (lf 7231889370199221420052) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1220629) (lf 837765199141748782) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 113255335444524) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126020317460381850) (lf 1098955282677071880) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 139104664527037) (lf 8707745998485074772004) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85835946946058649289785356) (lf 9297861653864642740240) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 106115557187741) (lf 9298023806540972556346) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892455) (lf 101162049536008) (lf 1892455) (lf 1892455)) (node (lf 3293453) (lf 990885383489945642) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 8707854103567829532742) (lf 7158066364012550996100)) (node (lf 1368103) (lf 95663149137944) (lf 1368103) (lf 1368103)) (node (lf 15772377291) (lf 118753161895944) (lf 15772377291) (lf 15772377291)) (node (lf 7986896947) (lf 801717706465624076) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731940485) (lf 3383707) (lf 9731940485) (lf 9731940485)) (node (lf 131954281660560) (lf 8043645193033766928412) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045637) (lf 990893079467360312) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554745) (lf 9002893894868871446548) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 3691192343) (lf 981886984287633466) (lf 3691192343) (lf 3691192343)) (node (lf 1405189058732695576) (lf 1117024657037197356) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 778331) (lf 747687700647411720) (lf 778331) (lf 778331)) (node (lf 974959) (lf 1098968476817358884) (lf 974959) (lf 974959))) (node (node (lf 103914386137229) (lf 9150368766067990708240) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564855) (lf 1080969471202066496) (lf 1564855) (lf 1564855)) (node (lf 1925227) (lf 990899676335603720) (lf 1925227) (lf 1925227)) (node (lf 3391773) (lf 7969840217733447778360) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221798021) (lf 3359067) (lf 990910672257384536) (lf 13221798021)) (node (lf 32438747504683) (lf 981890277923356696) (lf 32438747504683) (lf 32438747504683)) (node (lf 120959836651660) (lf 882782499154460684) (lf 120959836651660) (lf 120959836651660)) (node (lf 112434676557187077582389332) (lf 7969876222341210996748) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11745222791) (lf 963859940119330832) (lf 11745222791) (lf 11745222791)) (node (lf 12416606357) (lf 9150566931048665137180) (lf 12416606357) (lf 12416606357)) (node (lf 1108004270019068102) (lf 1098986074036666436) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16980599027) (lf 9003074038853966594068) (lf 16980599027) (lf 16980599027))) (node (node (lf 48929945329673) (lf 131948912214051) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178124558541550665770) (lf 8043744282121173909550) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942187) (lf 990883183660941320) (lf 942187) (lf 942187)) (node (lf 8658067577) (lf 909818391173873702) (lf 8658067577) (lf 8658067577))) (node (node (lf 516123) (lf 864770298930003984) (lf 516123) (lf 516123)) (node (lf 1614019) (lf 8855401038958056620110) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 1098989367538040840) (lf 15772246187) (lf 15772246187)) (node (lf 3162407) (lf 8707854095871248138296) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13745036271621) (lf 3178861) (lf 13745036271621) (lf 13745036271621)) (node (lf 24741897609229) (lf 1080983764853276696) (lf 24741897609229) (lf 24741897609229)) (node (lf 925775) (lf 860290893927120932) (lf 925775) (lf 925775)) (node (lf 8121147495) (lf 1062926485121990668) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422724115) (lf 89620667334684) (lf 3422724115) (lf 3422724115)) (node (lf 846777896962130068) (lf 981884780365135916) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 16644776150) (lf 129755190755432) (lf 16644776150) (lf 16644776150)) (node (lf 68727329235005) (lf 6936804524210208047140) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550643867) (lf 837748699420622864) (lf 12550643867) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 9298086854736732602422) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852597349) (lf 882803388063301640) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 7748479281151949111338) (lf 3187075) (lf 3187075))) (node (node (lf 1564815) (lf 9298122862643030704144) (lf 1564815) (lf 1564815)) (node (lf 963883583311200390) (lf 8855419057754612645974) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16980484331) (lf 6272559594774731063308) (lf 16980484331) (lf 16980484331)) (node (lf 3162419) (lf 972880880585080892) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 972885278631592004) (lf 77978150488493595035746308)) (node (lf 1351843) (lf 102258474057752) (lf 1351843) (lf 1351843)) (node (lf 860169) (lf 105014500835336) (lf 860169) (lf 860169)) (node (lf 1974385) (lf 8707610877302113878028) (lf 1974385) (lf 1974385))) (node (node (lf 24740957921293) (lf 3506553) (lf 24740957921293) (lf 24740957921293)) (node (lf 11745419407) (lf 8043600157037493141532) (lf 11745419407) (lf 11745419407)) (node (lf 51132995625029) (lf 860290894329774122) (lf 51132995625029) (lf 51132995625029)) (node (lf 70926621122617) (lf 7231952420594004721684) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 46731190542357) (lf 95663149137955) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925158) (lf 1117005965339246636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 801722100888010760) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131196) (lf 909817291662245924) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85837127663780156267462668) (lf 864770297587662864) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 1135009369000935482) (lf 12953559197) (lf 12953559197)) (node (lf 7047274535) (lf 891816085010481160) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 9003074050948594499626) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483101701) (lf 3342667) (lf 972888577166475338) (lf 2483101701)) (node (lf 10847144912192639614982) (lf 1135002771930857496) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058124478159274122) (lf 120952655151112) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577896691) (lf 7748461250260765179916) (lf 16577896691) (lf 16577896691))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 11289920815357227327522) (lf 927827290783072284) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 102762974726248130400632852) (lf 990895278490615868) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641107641) (lf 7969939277134040809492) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5838659591) (lf 927847087293972544) (lf 5838659591) (lf 5838659591)) (node (lf 12953526455) (lf 9297978763947629002798) (lf 12953526455) (lf 12953526455)) (node (lf 14832836769) (lf 846766893925957640) (lf 14832836769) (lf 14832836769)) (node (lf 2105595) (lf 6936741474914936373286) (lf 2105595) (lf 2105595))) (node (node (lf 6936696433977169445004) (lf 819734302656217104) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11806492703664705601592) (lf 8855419045659984740416) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742763) (lf 909835981346619400) (lf 7315742763) (lf 7315742763)) (node (lf 3522845) (lf 7305793459875714990136) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543577607) (lf 3244381) (lf 9003074076237361938520) (lf 1543577607)) (node (lf 58827831894059) (lf 113255335444504) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 76972793782284) (lf 1695823) (lf 1695823)) (node (lf 13724936101522781798484) (lf 8117459182130410602508) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1187857) (lf 1134996725959720976) (lf 1187857) (lf 1187857)) (node (lf 16443220147) (lf 9298275991627431346204) (lf 16443220147) (lf 16443220147)) (node (lf 1777753) (lf 108858631249990) (lf 1777753) (lf 1777753)) (node (lf 16846315739) (lf 6567806592340562624548) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054144109948558278664) (lf 981902379597906006) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 103916399648923) (lf 9298239972726016966702) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990885) (lf 828755793682972680) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 1062940778773151782) (lf 8658034753) (lf 8658034753))) (node (node (lf 516111) (lf 9150449830861283524624) (lf 516111) (lf 516111)) (node (lf 1613893) (lf 9298140911126400680014) (lf 1613893) (lf 1613893)) (node (lf 68726792478765) (lf 1098993765584617480) (lf 68726792478765) (lf 68726792478765)) (node (lf 3244331) (lf 9003074058645175894072) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1006739467) (lf 3342701) (lf 1006739467) (lf 1006739467)) (node (lf 59926403964941) (lf 1135039055815114776) (lf 59926403964941) (lf 59926403964941)) (node (lf 1728595) (lf 860280998456541222) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 7231862348601457147924) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570256915) (lf 95668450738220) (lf 5570256915) (lf 5570256915)) (node (lf 1098981675118133396) (lf 864793387331960876) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 104576584825608357357961290) (lf 666609712007053320) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 114852675792889672658288700) (lf 828752498369429540) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 963849490866044944) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311931) (lf 1135007169977679926) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 972875381952888840) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 8707709972986590625834) (lf 3260675) (lf 3260675))) (node (node (lf 2214830097) (lf 9150666003643397701648) (lf 2214830097) (lf 2214830097)) (node (lf 581701) (lf 9298239996915272777818) (lf 581701) (lf 581701)) (node (lf 16980484325) (lf 666609717644263436) (lf 16980484325) (lf 16980484325)) (node (lf 3326259) (lf 8707854098070271393852) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 9003002007648207601732) (lf 1335429)) (node (lf 1351717) (lf 117653515894808) (lf 1351717) (lf 1351717)) (node (lf 12175328519692063694914) (lf 105015977410568) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 8657969261) (lf 7231889365801174908940) (lf 8657969261) (lf 8657969261))) (node (node (lf 9887652990688889487364) (lf 3375485) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 131403384971407) (lf 7084387479601361141788) (lf 131403384971407) (lf 131403384971407)) (node (lf 46734814781461) (lf 93465468461098) (lf 46734814781461) (lf 46734814781461)) (node (lf 66527500640313) (lf 846758100785922068) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10182981044251920580612) (lf 1080959579020197934) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1515577) (lf 131948912214060) (lf 1515577) (lf 1515577)) (node (lf 1810651) (lf 891794094777597960) (lf 1810651) (lf 1810651)) (node (lf 9445872510601273245884) (lf 9002956954059747770404) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 121506572230805) (lf 1080943082922672144) (lf 121506572230805) (lf 121506572230805)) (node (lf 1135012671898730652) (lf 9298239979323086733370) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577781959) (lf 990895278289027080) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 882803390479368242) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 9003074068540780544074) (lf 4630618117)) (node (lf 12282290311) (lf 981884780365135896) (lf 12282290311) (lf 12282290311)) (node (lf 15906611403) (lf 129749620613128) (lf 15906611403) (lf 15906611403)) (node (lf 16577880275) (lf 8707691942095406694412) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239495) (lf 734172510832263184) (lf 3154239495) (lf 3154239495)) (node (lf 12282388627) (lf 9150512887853136592924) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 1062954528037240892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812229816) (lf 8117540251321749930004) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 12282159239) (lf 981890282822516800) (lf 12282159239) (lf 12282159239)) (node (lf 16711688377) (lf 9150449847353957941294) (lf 16711688377) (lf 16711688377)) (node (lf 140752254075040) (lf 945846087204503560) (lf 140752254075040) (lf 140752254075040)) (node (lf 2056439) (lf 6936804525309719674918) (lf 2056439) (lf 2056439))) (node (node (lf 8117414155484147122316) (lf 9297978747454954586128) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559225) (lf 9298239982621621616704) (lf 12953559225) (lf 12953559225)) (node (lf 16040960235) (lf 108858631045128) (lf 16040960235) (lf 16040960235)) (node (lf 3473695) (lf 9002893914660080746552) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 1099008059235991656) (lf 4765048839)) (node (lf 129205167055019) (lf 1117005965339246616) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532717255) (lf 1098983321835044876) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549875) (lf 8117513225325939146764) (lf 16980549875) (lf 16980549875))) (node (node (lf 2214731789) (lf 138549404860440) (lf 2214731789) (lf 2214731789)) (node (lf 12685090965) (lf 963865983540641836) (lf 12685090965) (lf 12685090965)) (node (lf 8120901719) (lf 990907373118521426) (lf 8120901719) (lf 8120901719)) (node (lf 16846119099) (lf 7305676355290286866468) (lf 16846119099) (lf 16846119099))) (node (node (lf 84628054252200188107194376) (lf 1117012562409111587) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 102816351084699) (lf 8855274924974350483510) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892515) (lf 909820588183601160) (lf 1892515) (lf 1892515)) (node (lf 2105597) (lf 8707664936990316838954) (lf 2105597) (lf 2105597))) (node (node (lf 1319063) (lf 8855364976076177129488) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 981902372551442516) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 1098997064119549960) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440941) (lf 882808888037507132) (lf 3440941) (lf 3440941)))) (node (node (node (lf 5033287691) (lf 3482023) (lf 5033287691) (lf 5033287691)) (node (lf 59927477723149) (lf 837755296490553372) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438020455122562727954) (lf 860290894061338662) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130743) (lf 8707601874500905631764) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013707411) (lf 10939433004) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796951) (lf 1135009369000722476) (lf 31339772796951) (lf 31339772796951)) (node (lf 138003542139091) (lf 846753699786227720) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067245805) (lf 7969840206738331500580) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1286173) (lf 1134986279256260624) (lf 1286173) (lf 1286173)) (node (lf 35738221912093) (lf 9298140897932261146678) (lf 35738221912093) (lf 35738221912093)) (node (lf 6778560549) (lf 1098976173398310920) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 9002893906963499352106) (lf 3326211) (lf 3326211))) (node (node (lf 4362346513) (lf 783712100156669976) (lf 4362346513) (lf 4362346513)) (node (lf 860231) (lf 105014501302310) (lf 860231) (lf 860231)) (node (lf 7584210991) (lf 6789140486433576091660) (lf 7584210991) (lf 7584210991)) (node (lf 3178809) (lf 8117459212916736180292) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335431) (lf 3293509) (lf 945864780378947654) (lf 1335431)) (node (lf 1315106069256880132) (lf 138546786959384) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 99740291233317385788735498) (lf 111063492804616) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140753663541484) (lf 8707628891700623392780) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 86321394720907) (lf 3473789) (lf 86321394720907) (lf 86321394720907)) (node (lf 1974447) (lf 9150422815860589019164) (lf 1974447) (lf 1974447)) (node (lf 51133264076821) (lf 882810542673657912) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643491687329514818043960) (lf 7969876226739257507860) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10537312389) (lf 1135007172595253302) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023577) (lf 1080981565829988396) (lf 66524816023577) (lf 66524816023577)) (node (lf 14832853149) (lf 990873288056143880) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 990882084955062308) (lf 1056863) (lf 1056863))) (node (node (lf 103914654638229) (lf 7600842263873569800208) (lf 103914654638229) (lf 103914654638229)) (node (lf 516151) (lf 8855365002464456196160) (lf 516151) (lf 516151)) (node (lf 8121032807) (lf 891820483057057800) (lf 8121032807) (lf 8121032807)) (node (lf 3473689) (lf 972875383026942002) (lf 3473689) (lf 3473689)))) (node (node (node (lf 10000375941) (lf 3359063) (lf 9003002015344788996178) (lf 10000375941)) (node (lf 1515687) (lf 1116994970222805016) (lf 1515687) (lf 1515687)) (node (lf 14832672909) (lf 860278797688422412) (lf 14832672909) (lf 14832672909)) (node (lf 16309182643) (lf 846753702739410956) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 837759150552727568) (lf 11745239183) (lf 11745239183)) (node (lf 102816619585683) (lf 1116978477548601372) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748119) (lf 945863680263340100) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056315) (lf 990873288862040084) (lf 2056315) (lf 2056315))) (node (node (lf 13745439023113) (lf 113255335444515) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064487979) (lf 981880382318870574) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 1062939679260966920) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 7748515307749944885286) (lf 2023615) (lf 2023615))) (node (node (lf 270351) (lf 8855274904083629555728) (lf 270351) (lf 270351)) (node (lf 565315) (lf 1080977167783460942) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 972888576092618760) (lf 16040943819) (lf 16040943819)) (node (lf 3227941) (lf 8117513249515194957880) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 13355901063) (lf 13355901063)) (node (lf 1053937981793255562) (lf 131948912214040) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 113813011087502) (lf 882810540257738772) (lf 113813011087502) (lf 113813011087502)) (node (lf 16980549861) (lf 8707836057283482812428) (lf 16980549861) (lf 16980549861))) (node (node (lf 87970662170764) (lf 783715955829489692) (lf 87970662170764) (lf 87970662170764)) (node (lf 12684927125) (lf 1135002771930857516) (lf 12684927125) (lf 12684927125)) (node (lf 5973385241) (lf 118754235899992) (lf 5973385241) (lf 5973385241)) (node (lf 68727732019261) (lf 765702103586127908) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6107144219) (lf 1135043456478969976) (lf 6107144219) (lf 6107144219)) (node (lf 7010609527555859234970) (lf 8043645207327418089526) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990819) (lf 93465468026888) (lf 1990819) (lf 1990819)) (node (lf 17249018049) (lf 828755796904312874) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269903) (lf 1080943082922999824) (lf 1269903) (lf 1269903)) (node (lf 98531217821735768159698950) (lf 1117012562409111636) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788191944845590572) (lf 129749620686856) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3408175) (lf 891816087292264508) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9597722763) (lf 3277173) (lf 9597722763) (lf 9597722763)) (node (lf 1433647) (lf 963856087935975452) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113218) (lf 945860936248999974) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781943) (lf 8117315071340380995604) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 131948912074796) (lf 12013756563) (lf 12013756563)) (node (lf 65424633258023) (lf 981890277923356716) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126020867820241098) (lf 972854491231649800) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 141304224719085) (lf 7305793448880598712356) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 33537050976269) (lf 7084252365015470014480) (lf 33537050976269) (lf 33537050976269)) (node (lf 11658630518499585654812) (lf 7600923351756606799930) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 16443547845) (lf 909828284765110280) (lf 16443547845) (lf 16443547845)) (node (lf 3178765) (lf 909820590197129258) (lf 3178765) (lf 3178765))) (node (node (lf 12953329809) (lf 927827290380009496) (lf 12953329809) (lf 12953329809)) (node (lf 729157) (lf 115461539487826) (lf 729157) (lf 729157)) (node (lf 16175194319) (lf 7748371178268217606156) (lf 16175194319) (lf 16175194319)) (node (lf 3391803) (lf 909834883848290372) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90119) (lf 3277117) (lf 8707809066472044118084) (lf 90119)) (node (lf 319523) (lf 1134992876326060056) (lf 319523) (lf 319523)) (node (lf 7046995977) (lf 81370235961352) (lf 7046995977) (lf 7046995977)) (node (lf 16040911023) (lf 6936723446222775697420) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476885643) (lf 3408249) (lf 11476885643) (lf 11476885643)) (node (lf 11745452199) (lf 783712102706954268) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369477) (lf 1098983323579875366) (lf 48933972369477) (lf 48933972369477)) (node (lf 66528440393785) (lf 765693307493105684) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15944596496403) (lf 864786796906020910) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968418983) (lf 963883575726948396) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 738671705165299720) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 9002893903664964468772) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127537679366701088780) (lf 783705503087034384) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 139101174472891) (lf 927843783457488954) (lf 139101174472891) (lf 139101174472891)) (node (lf 7449944167) (lf 1062950674377408520) (lf 7449944167) (lf 7449944167)) (node (lf 3326221) (lf 8707854088174666743850) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3244363) (lf 1062958370959196230) (lf 1089541)) (node (lf 30239724199943) (lf 981880382318559256) (lf 30239724199943) (lf 30239724199943)) (node (lf 14698504331) (lf 118753631862792) (lf 14698504331) (lf 14698504331)) (node (lf 8255332435) (lf 8707664920497642422284) (lf 8255332435) (lf 8255332435))) (node (node (lf 10537279629) (lf 3408255) (lf 10537279629) (lf 10537279629)) (node (lf 1466419) (lf 8855301932278463594524) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 105015709335608) (lf 51132995510293) (lf 51132995510293)) (node (lf 136905775325369) (lf 891794097059708948) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5838675991) (lf 1080966176089964602) (lf 5838675991) (lf 5838675991)) (node (lf 12953526455) (lf 1135039055815114796) (lf 12953526455) (lf 12953526455)) (node (lf 778327) (lf 765702099425329160) (lf 778327) (lf 778327)) (node (lf 974943) (lf 9003074047650059616292) (lf 974943) (lf 974943))) (node (node (lf 121506572181645) (lf 9297942718657935556624) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564847) (lf 1116998268757901376) (lf 1564847) (lf 1564847)) (node (lf 7449976939) (lf 107759119400968) (lf 7449976939) (lf 7449976939)) (node (lf 3440925) (lf 846777891995222072) (lf 3440925) (lf 3440925)))) (node (node (node (lf 882795696851353733) (lf 3391835) (lf 9003002018643323879512) (lf 882795696851353733)) (node (lf 32438613270539) (lf 1080969471201902616) (lf 32438613270539) (lf 32438613270539)) (node (lf 129755929673868) (lf 891789698409218060) (lf 129755929673868) (lf 129755929673868)) (node (lf 13724936103172250681444) (lf 882782499758440460) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706439) (lf 981874338628845584) (lf 13892706439) (lf 13892706439)) (node (lf 16443187379) (lf 9298140883638609985564) (lf 16443187379) (lf 16443187379)) (node (lf 1108004270019068054) (lf 909835989198389318) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 16980599019) (lf 6272640672762163413028) (lf 16980599019) (lf 16980599019))) (node (node (lf 48932092846101) (lf 131952334995540) (lf 48932092846101) (lf 48932092846101)) (node (lf 94905178124558541550665754) (lf 8855419035764380090414) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 91266444738568) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 9002956955159259398182) (lf 8658067569) (lf 8658067569))) (node (node (lf 778267) (lf 7896071233846752313360) (lf 778267) (lf 778267)) (node (lf 1630403) (lf 9298122896727891165262) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 990907372917112840) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3211559) (lf 9003002001051137835064) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1677860873) (lf 3244397) (lf 1677860873) (lf 1677860873)) (node (lf 59926403964965) (lf 1117012562409111576) (lf 59926403964965) (lf 59926403964965)) (node (lf 647185) (lf 882810541331480612) (lf 647185) (lf 647185)) (node (lf 8121147479) (lf 1098955282677825548) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570207763) (lf 981874339434151964) (lf 5570207763) (lf 5570207763)) (node (lf 1098981675520901284) (lf 1080963973643681836) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1794139) (lf 129749620686943) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 7305739405685070168100) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698127515) (lf 864770297587499024) (lf 14698127515) (lf 14698127515)) (node (lf 1548349) (lf 981884780365381686) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 891810587452260360) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 7969840210036866383914) (lf 3195139) (lf 3195139))) (node (node (lf 855771900466610318) (lf 8855419019271705673744) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 1035941177349128326) (lf 9150566962934502342742) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104396091621) (lf 7231790286609372577804) (lf 139104396091621) (lf 139104396091621)) (node (lf 3195187) (lf 8707836083671761879100) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 8707836088069808390212) (lf 1106053)) (node (lf 1368227) (lf 105557411594264) (lf 1368227) (lf 1368227)) (node (lf 7047159817) (lf 105014769303560) (lf 7047159817) (lf 7047159817)) (node (lf 62129856946281) (lf 6567806579146423091212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 24740957888517) (lf 3539321) (lf 24740957888517) (lf 24740957888517)) (node (lf 16040452263) (lf 8855256896282189807644) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045651) (lf 882798991828877354) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306077785) (lf 8117396136133673811988) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 46730922074117) (lf 95668451049518) (lf 46730922074117) (lf 46730922074117)) (node (lf 9076653869361651925142) (lf 1135020364117164076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718556701) (lf 828743699054886920) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345000124) (lf 8117513238520078680100) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 85837127663781805736230924) (lf 927820693310373904) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980123837) (lf 8043744288718243676218) (lf 16980123837) (lf 16980123837)) (node (lf 6912794663) (lf 909830483788398600) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 6936804531906789441586) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3162451) (lf 990902975675990090) (lf 4630585349)) (node (lf 12282355879) (lf 837769590141796376) (lf 12282355879) (lf 12282355879)) (node (lf 14832722117) (lf 12818645000) (lf 14832722117) (lf 14832722117)) (node (lf 16846332147) (lf 7969822179145682452492) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 89619861889040) (lf 3154255887) (lf 3154255887)) (node (lf 11289920813158002606098) (lf 7896134290838605381660) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1761367) (lf 103361072848956) (lf 1761367) (lf 1761367)) (node (lf 141303956054201) (lf 8117513229723985657876) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 5838921751) (lf 105564055699520) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184567) (lf 837765193840148526) (lf 136902151184567) (lf 136902151184567)) (node (lf 17248755873) (lf 882795691481792520) (lf 17248755873) (lf 17248755873)) (node (lf 2105591) (lf 765703203097755686) (lf 2105591) (lf 2105591))) (node (node (lf 8117288054694580748428) (lf 8043600150440423374864) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268288241696) (lf 9150566950839874437184) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7449960523) (lf 945864778902454280) (lf 7449960523) (lf 7449960523)) (node (lf 3359007) (lf 8117450199120411656248) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617319431) (lf 3277149) (lf 1062970465587101788) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 963883575726948376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5302214727) (lf 105012756545548) (lf 5302214727) (lf 5302214727)) (node (lf 13724936103172250566740) (lf 891789699013197836) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1140973581) (lf 89620666875928) (lf 1140973581) (lf 1140973581)) (node (lf 12013838485) (lf 819750793317302316) (lf 12013838485) (lf 12013838485)) (node (lf 5973401685) (lf 111063493050442) (lf 5973401685) (lf 5973401685)) (node (lf 16846315707) (lf 6789167521225479897124) (lf 16846315707) (lf 16846315707))) (node (node (lf 84628054252200188107210772) (lf 1080983764853276707) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001394393267) (lf 9298276001523035996206) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876131) (lf 846770192460890120) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 6789203553321033809962) (lf 8657969217) (lf 8657969217))) (node (node (lf 778255) (lf 9298023783451228373008) (lf 778255) (lf 778255)) (node (lf 11953940565910645915652) (lf 9150666037728258162766) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930661) (lf 990910671452045320) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309867) (lf 7305793462074738245692) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1812045835) (lf 3285391) (lf 1812045835) (lf 1812045835)) (node (lf 33538124849165) (lf 1135043453861691416) (lf 33538124849165) (lf 33538124849165)) (node (lf 50033618231379) (lf 765703202493775910) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130803) (lf 7748371182666264117268) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 100066497314860) (lf 5570453523) (lf 5570453523)) (node (lf 1098981675520786580) (lf 927843783054671916) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 104576584825608357357961242) (lf 738667307118723080) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 8707691955289546227748) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 981863889643962384) (lf 14698111115) (lf 14698111115)) (node (lf 33539064438813) (lf 8043744286519220420662) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315693605) (lf 990889780730806280) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 7305793452179133595690) (lf 3285391) (lf 3285391))) (node (node (lf 4362346525) (lf 9298239956233342550032) (lf 4362346525) (lf 4362346525)) (node (lf 7047012421) (lf 9298276025712291807322) (lf 7047012421) (lf 7047012421)) (node (lf 1135039063399416036) (lf 8707529812508821061644) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359031) (lf 1062952873401057340) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1062957271447568452) (lf 1597573)) (node (lf 1315075282931302404) (lf 119852807585816) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 12175256455500754599946) (lf 107764957872136) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13577380161132323242088) (lf 7305676342096147333132) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887652997286160605194) (lf 3391869) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 8781505959233624260750) (lf 7600896313666168111132) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158293) (lf 882803389875388466) (lf 64327135158293) (lf 64327135158293)) (node (lf 113643749955258445950943320) (lf 9002857866071852417044) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10182981046450943836164) (lf 1116988376039227438) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737953558553) (lf 136347495596076) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353243) (lf 909808493555515400) (lf 16980353243) (lf 16980353243)) (node (lf 1056891) (lf 972867686445547556) (lf 1056891) (lf 1056891))) (node (node (lf 103914386186381) (lf 1116971880478507024) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564735) (lf 927847081992372288) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 103361072824328) (lf 16577781927) (lf 16577781927)) (node (lf 3375385) (lf 8707746006181656166450) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483200005) (lf 3342675) (lf 8117540285406610391122) (lf 2483200005)) (node (lf 15503646887) (lf 1080963973643681816) (lf 15503646887) (lf 15503646887)) (node (lf 14832722061) (lf 134153237331976) (lf 14832722061) (lf 14832722061)) (node (lf 16577880243) (lf 9002839847275296391180) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 89619861700624) (lf 5301985295) (lf 5301985295)) (node (lf 16308953267) (lf 9298086840443081441308) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215052822) (lf 1098983325056270396) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1121531563521802424) (lf 972858890352525332) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14429642887) (lf 1080969474624847936) (lf 14429642887) (lf 14429642887)) (node (lf 2039993) (lf 9298023799943902789678) (lf 2039993) (lf 2039993)) (node (lf 17181671584) (lf 972867685371379720) (lf 17181671584) (lf 17181671584)) (node (lf 2056431) (lf 8117414160427787976742) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615890572) (lf 7084387473004291375120) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953559201) (lf 9298276011418640646208) (lf 12953559201) (lf 12953559201)) (node (lf 16846266603) (lf 1062958370958917640) (lf 16846266603) (lf 16846266603)) (node (lf 3490079) (lf 891813888269008952) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 11208351879) (lf 11208351879)) (node (lf 129204361715851) (lf 1135020364117164056) (lf 129204361715851) (lf 129204361715851)) (node (lf 113813078204559) (lf 860277698713649172) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104933028069) (lf 945832894541742092) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10035172900632860393480) (lf 85764860043292) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16443220153) (lf 981880382318559276) (lf 16443220153) (lf 16443220153)) (node (lf 5973401625) (lf 115461539561554) (lf 5973401625) (lf 5973401625)) (node (lf 9298289549712696230074) (lf 7748398213060121411620) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269787) (lf 1117012562409111619) (lf 1269787) (lf 1269787)) (node (lf 138001260109995) (lf 9150422830154240180278) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990891) (lf 945849385739436040) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 6936804527508742930474) (lf 17249050817) (lf 17249050817))) (node (node (lf 1319055) (lf 9150512881256066826256) (lf 1319055) (lf 1319055)) (node (lf 5839118407) (lf 1080981565829988436) (lf 5839118407) (lf 5839118407)) (node (lf 110016824881924623630630956) (lf 120953259130888) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3457325) (lf 8707746011679214305340) (lf 3457325) (lf 3457325)))) (node (node (node (lf 2885902347) (lf 3539313) (lf 2885902347) (lf 2885902347)) (node (lf 11068316684945203691532) (lf 864776894657429532) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 102158438020456222074355730) (lf 882810541465698342) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880279) (lf 9002749779680795328532) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161191059) (lf 117658683621420) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508531) (lf 927847081589604396) (lf 65424767508531) (lf 65424767508531)) (node (lf 138003542139083) (lf 882782497342062600) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245789) (lf 8117414159328276348964) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 15944730714125) (lf 702640709660016656) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723839311917) (lf 9150666024534118629430) (lf 68723839311917) (lf 68723839311917)) (node (lf 16443613413) (lf 846777889042399240) (lf 16443613413) (lf 16443613413)) (node (lf 3178761) (lf 8117459198623085019178) (lf 3178761) (lf 3178761))) (node (node (lf 10805813393) (lf 819740897712504856) (lf 10805813393) (lf 10805813393)) (node (lf 581641) (lf 105014769737770) (lf 581641) (lf 581641)) (node (lf 7449731119) (lf 6936714439023520940044) (lf 7449731119) (lf 7449731119)) (node (lf 3211577) (lf 891820485338775620) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1204363) (lf 3342661) (lf 972886378143219782) (lf 1204363)) (node (lf 10773348923200854310916) (lf 819750793317302296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14698537163) (lf 111057050353672) (lf 14698537163) (lf 14698537163)) (node (lf 1990771) (lf 9002776796880513089548) (lf 1990771) (lf 1990771))) (node (node (lf 9731940491) (lf 3506557) (lf 9731940491) (lf 9731940491)) (node (lf 1581201) (lf 9297996768450533867548) (lf 1581201) (lf 1581201)) (node (lf 64327403610181) (lf 882806688410271800) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445145505848) (lf 8117450179329202356244) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 85771907383428) (lf 864793393975787578) (lf 85771907383428) (lf 85771907383428)) (node (lf 1405158271937331224) (lf 1135024762163740716) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 2072797) (lf 81370839941128) (lf 2072797) (lf 2072797)) (node (lf 1007735) (lf 8707854084876131860516) (lf 1007735) (lf 1007735))) (node (node (lf 121506840682645) (lf 783705505637187600) (lf 121506840682645) (lf 121506840682645)) (node (lf 516143) (lf 9150512907644345892928) (lf 516143) (lf 516143)) (node (lf 8121032805) (lf 909834881834975240) (lf 8121032805) (lf 8121032805)) (node (lf 3490073) (lf 990889781536456754) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11074117765) (lf 3408215) (lf 1062964968028962898) (lf 11074117765)) (node (lf 1515685) (lf 1135009369000722456) (lf 1515685) (lf 1515685)) (node (lf 15906414733) (lf 860280996711710732) (lf 15906414733) (lf 15906414733)) (node (lf 9224480056519836713138) (lf 8707709956493916209164) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 864780748316999696) (lf 13892722831) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 1134992876326518812) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804250415303) (lf 972885278027612228) (lf 135804250415303) (lf 135804250415303)) (node (lf 8389615707) (lf 9003001981259928535060) (lf 8389615707) (lf 8389615707))) (node (node (lf 18143619751945) (lf 963883580894396494) (lf 18143619751945) (lf 18143619751945)) (node (lf 67624059232307) (lf 1080959575597416494) (lf 67624059232307) (lf 67624059232307)) (node (lf 942181) (lf 1098968476816801800) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 882796793409601574) (lf 1958079) (lf 1958079))) (node (node (lf 778273) (lf 9150422809263519252496) (lf 778273) (lf 778273)) (node (lf 581699) (lf 1117005965339295822) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 990902974870536200) (lf 16040943787) (lf 16040943787)) (node (lf 3260709) (lf 945857083797553208) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 13356032135) (lf 13356032135)) (node (lf 1053944578863022218) (lf 136347495596056) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 130855776895118) (lf 105013293416468) (lf 130855776895118) (lf 130855776895118)) (node (lf 1135043461982863588) (lf 9002983962463372509196) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1204243) (lf 837759151358033948) (lf 1204243) (lf 1204243)) (node (lf 16443220133) (lf 864791188308672556) (lf 16443220133) (lf 16443220133)) (node (lf 66526426865689) (lf 120959097700444) (lf 66526426865689) (lf 66526426865689)) (node (lf 70926889558125) (lf 8707628904894762926116) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 6107389979) (lf 702640708586242064) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150620029098) (lf 8855301946572114755638) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8929278100447367282850) (lf 1062942977795899400) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105585) (lf 8707691958588081111082) (lf 2105585) (lf 2105585))) (node (node (lf 1564827) (lf 1116971880478834704) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 1117024657037197396) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429788193594314358828) (lf 134148204068872) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3457327) (lf 909830485801779260) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10403029131) (lf 3309941) (lf 10403029131) (lf 10403029131)) (node (lf 61026049810471) (lf 981870486713892892) (lf 61026049810471) (lf 61026049810471)) (node (lf 981902380672499858) (lf 972882534013272102) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577650871) (lf 747678908983590932) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 136350381572140) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 1080969471201902636) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 990912328639266970) (lf 990868890009567240) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 141304224719037) (lf 7748515306650433257508) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129237020685) (lf 702640712344371216) (lf 51129237020685) (lf 51129237020685)) (node (lf 11658900734477227884572) (lf 864793388674187322) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16443547813) (lf 945857082320945160) (lf 16443547813) (lf 16443547813)) (node (lf 3195149) (lf 8707809052178392956970) (lf 3195149) (lf 3195149))) (node (node (lf 1319057) (lf 963856087935844376) (lf 1319057) (lf 1319057)) (node (lf 860229) (lf 12818645087) (lf 860229) (lf 860229)) (node (lf 16175194287) (lf 7969732107153134878732) (lf 16175194287) (lf 16175194287)) (node (lf 3473723) (lf 8707773037675025088580) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 9002956971651933814852) (lf 155655)) (node (lf 352291) (lf 95660598984728) (lf 352291) (lf 352291)) (node (lf 860249) (lf 105014366601224) (lf 860249) (lf 860249)) (node (lf 16040714415) (lf 8117315066942334484492) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 3424633) (lf 13624500363) (lf 13624500363)) (node (lf 11745452175) (lf 8855220867485170778140) (lf 11745452175) (lf 11745452175)) (node (lf 64327403610195) (lf 801734198536060970) (lf 64327403610195) (lf 64327403610195)) (node (lf 66528440295481) (lf 8707628896098669903892) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 46730922074131) (lf 864786790463569966) (lf 46730922074131) (lf 46730922074131)) (node (lf 135801968320663) (lf 981897974504865836) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725718605909) (lf 747678904554258440) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104127525053) (lf 891802893152731172) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663781805736280084) (lf 819734300642869264) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107357) (lf 981886979388637242) (lf 12685107357) (lf 12685107357)) (node (lf 7986815079) (lf 1098979471933243400) (lf 7986815079) (lf 7986815079)) (node (lf 3375377) (lf 1062942977796407338) (lf 3375377) (lf 3375377)))) (node (node (node (lf 872488965) (lf 3260747) (lf 1098987168515031110) (lf 872488965)) (node (lf 56628540137479) (lf 1080959575597105176) (lf 56628540137479) (lf 56628540137479)) (node (lf 15772246155) (lf 120952453586952) (lf 15772246155) (lf 15772246155)) (node (lf 8255332403) (lf 6936804511016068513804) (lf 8255332403) (lf 8255332403))) (node (node (lf 10537246853) (lf 3441023) (lf 10537246853) (lf 10537246853)) (node (lf 32439284424723) (lf 9150449837458353291292) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327672045589) (lf 1098983324787834936) (lf 64327672045589) (lf 64327672045589)) (node (lf 141303956283609) (lf 8707754996888236507156) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 3691175955) (lf 1116994973108994106) (lf 3691175955) (lf 3691175955)) (node (lf 1515703) (lf 1135043453861691436) (lf 1515703) (lf 1515703)) (node (lf 778319) (lf 801730896981164040) (lf 778319) (lf 778319)) (node (lf 909407) (lf 6567806593440074252326) (lf 909407) (lf 909407))) (node (node (lf 121508719730837) (lf 7084369458605781860368) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581121) (lf 1135012667535818816) (lf 1581121) (lf 1581121)) (node (lf 8255283307) (lf 1062957271447273480) (lf 8255283307) (lf 8255283307)) (node (lf 3473693) (lf 8707709980683172020280) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1105927) (lf 3490139) (lf 1062968266563846232) (lf 1105927)) (node (lf 58827831877675) (lf 1116998268757737496) (lf 58827831877675) (lf 58827831877675)) (node (lf 129757137682572) (lf 909832137485139980) (lf 129757137682572) (lf 129757137682572)) (node (lf 13724936103172250681428) (lf 8707745985290935238668) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 13892968591) (lf 1080953530431176720) (lf 13892968591) (lf 13892968591)) (node (lf 12685041829) (lf 9150666010240467468316) (lf 12685041829) (lf 12685041829)) (node (lf 1108004270018969750) (lf 990900776048754758) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16980599003) (lf 6936723459416915230756) (lf 16980599003) (lf 16980599003))) (node (node (lf 48932092846089) (lf 138549404860500) (lf 48932092846089) (lf 48932092846089)) (node (lf 94905178124558541550600218) (lf 9150566940944269787182) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 1062940778772611080) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 972868785957175334) (lf 8658067521) (lf 8658067521))) (node (node (lf 188431) (lf 8043645186436697161744) (lf 188431) (lf 188431)) (node (lf 1663171) (lf 8855419053356566134862) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 115455700910088) (lf 1941613) (lf 1941613)) (node (lf 3309863) (lf 1062950674377801784) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9739988966106397196292) (lf 3260781) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538124898317) (lf 1135026961187029016) (lf 33538124898317) (lf 33538124898317)) (node (lf 7583948817) (lf 105014367158308) (lf 7583948817) (lf 7583948817)) (node (lf 8121147447) (lf 9003074034455920082956) (lf 8121147447) (lf 8121147447))) (node (node (lf 3422740499) (lf 1080953531236483100) (lf 3422740499) (lf 3422740499)) (node (lf 1098981675520901268) (lf 1116992771199516716) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 51133398278219) (lf 134153237332072) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 7969822192339821985828) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 927820693310210064) (lf 12550627475) (lf 12550627475)) (node (lf 35738222026797) (lf 1080963973643927606) (lf 35738222026797) (lf 35738222026797)) (node (lf 7047258149) (lf 909824986230177800) (lf 7047258149) (lf 7047258149)) (node (lf 3219847) (lf 8117414162626811232298) (lf 3219847) (lf 3219847))) (node (node (lf 1318945) (lf 9150566924451595370512) (lf 1318945) (lf 1318945)) (node (lf 1035945575395639430) (lf 9298140915524447191126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16175177957) (lf 7748299120674179547148) (lf 16175177957) (lf 16175177957)) (node (lf 3277107) (lf 9002983988851651575868) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 9002983993249698086980) (lf 1138821)) (node (lf 1400995) (lf 113254932512792) (lf 1400995) (lf 1400995)) (node (lf 12101532535097922191368) (lf 105015306240008) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 7584211053) (lf 6789167508031340363788) (lf 7584211053) (lf 7584211053))) (node (node (lf 80999653353768227677749252) (lf 3187075) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 9150404801462079504412) (lf 96218744414351) (lf 96218744414351)) (node (lf 51132995624981) (lf 990896932791222314) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528306077753) (lf 828743702276407316) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10182728842672787832836) (lf 963865988708352046) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 117653516222508) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846287716436) (lf 846758097832804360) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 9445872513899808129212) (lf 945846088681275428) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 86322065875085) (lf 79170474704912) (lf 86322065875085) (lf 86322065875085)) (node (lf 139101174472861) (lf 8855419042361449857082) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911047) (lf 945859281344233480) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 846774593460338738) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409392645) (lf 3227987) (lf 1062960569982451786) (lf 1409392645)) (node (lf 11745419399) (lf 927841584031383576) (lf 11745419399) (lf 11745419399)) (node (lf 15906463941) (lf 6980100104) (lf 15906463941) (lf 15906463941)) (node (lf 16443662547) (lf 8117396131735627300876) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 10939293740) (lf 5301739535) (lf 5301739535)) (node (lf 11289920815357025861650) (lf 8043708243428550230044) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 65426781003799) (lf 105015977771068) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410315284696) (lf 945837292588253204) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12282159251) (lf 963875884313002048) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 8855274920576303972398) (lf 16711622839) (lf 16711622839)) (node (lf 17181671640) (lf 891802890870751240) (lf 17181671640) (lf 17181671640)) (node (lf 2105583) (lf 8707628905994274553894) (lf 2105583) (lf 2105583))) (node (node (lf 8117414157133615939732) (lf 8855256889685120040976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 11806492703664705601568) (lf 9298140903429819285568) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8255266891) (lf 972886377069330440) (lf 8255266891) (lf 8255266891)) (node (lf 3408159) (lf 882806689014251576) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3293533) (lf 1098999263142936668) (lf 4764852231)) (node (lf 90068884532266470469812234) (lf 981897974504865816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7449731147) (lf 76972794044428) (lf 7449731147) (lf 7449731147)) (node (lf 139104933028083) (lf 8707754992490189996044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 18143082815497) (lf 10939105304) (lf 18143082815497) (lf 18143082815497)) (node (lf 16443138213) (lf 864786790262095916) (lf 16443138213) (lf 16443138213)) (node (lf 66526426882133) (lf 111057654505546) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846250203) (lf 6936741473815424745508) (lf 16846250203) (lf 16846250203))) (node (node (lf 84628054252196339615170568) (lf 1080983768276009050) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 103916399583387) (lf 7084387493895012302902) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925351) (lf 882798990016725000) (lf 1925351) (lf 1925351)) (node (lf 17249050873) (lf 6936777505910978658346) (lf 17249050873) (lf 17249050873))) (node (node (lf 86441664369572614215221262) (lf 927820693713305616) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15369543813) (lf 9298239990318203011150) (lf 15369543813) (lf 15369543813)) (node (lf 68727060930605) (lf 118754235842568) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375405) (lf 7748515319844572790844) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2885787659) (lf 3375473) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723173) (lf 783712100156801052) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438020456222141603906) (lf 860285396503117862) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712130791) (lf 8117306064141126238228) (lf 16712130791) (lf 16712130791))) (node (node (lf 10134659219) (lf 102265520603180) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1080966172666970156) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357895706) (lf 765688905285599240) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852565098911132447113276) (lf 9002839860469435924516) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14698373275) (lf 1080943082922508304) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860077) (lf 8855419040162426601526) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852564549) (lf 97863514603528) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 882798992432857130) (lf 3293443) (lf 3293443))) (node (node (lf 2214797329) (lf 9298275985030361579536) (lf 2214797329) (lf 2214797329)) (node (lf 4765294601) (lf 9298276037806919712880) (lf 4765294601) (lf 4765294601)) (node (lf 1957999) (lf 9002677717688710758412) (lf 1957999) (lf 1957999)) (node (lf 3424567) (lf 1098981670956892220) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3178821) (lf 1098986069003403332) (lf 1138823)) (node (lf 1315106069726666786) (lf 131948911886360) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 12175328513094792527882) (lf 107758515421192) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194349) (lf 7969759128750899150860) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887652997285959254020) (lf 3416479) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1581231) (lf 837755298235498524) (lf 1581231) (lf 1581231)) (node (lf 51133264076869) (lf 105015306682418) (lf 51133264076869) (lf 51133264076869)) (node (lf 113643749955258445950943288) (lf 7305793440084505690132) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182981046451145187332) (lf 1135002774548742190) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 66524816023607) (lf 138546787287084) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853149) (lf 945837291111350280) (lf 14832853149) (lf 14832853149)) (node (lf 1056887) (lf 8707836070477622345764) (lf 1056887) (lf 1056887))) (node (node (lf 121506572230797) (lf 1134986279256424464) (lf 121506572230797) (lf 121506572230797)) (node (lf 532543) (lf 7896134310629814681664) (lf 532543) (lf 532543)) (node (lf 15503777959) (lf 1062952873400696840) (lf 15503777959) (lf 15503777959)) (node (lf 3408153) (lf 891810589734125618) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 9002984000946279481426) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1135007169977434136) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15906463885) (lf 134148203995144) (lf 15906463885) (lf 15906463885)) (node (lf 16846315731) (lf 7231970430594467725324) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 783715955024183312) (lf 9731956875) (lf 9731956875)) (node (lf 12550824083) (lf 981870486714220572) (lf 12550824083) (lf 12550824083)) (node (lf 119311441748167) (lf 891820484734795844) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315055288) (lf 8707836061681529323540) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 14429905047) (lf 1116998271643877440) (lf 14429905047) (lf 14429905047)) (node (lf 16711688377) (lf 927837186387722286) (lf 16711688377) (lf 16711688377)) (node (lf 17181638816) (lf 990882084149297160) (lf 17181638816) (lf 17181638816)) (node (lf 2056383) (lf 846767996390572070) (lf 2056383) (lf 2056383))) (node (node (lf 270363) (lf 7600896307069098344464) (lf 270363) (lf 270363)) (node (lf 17248559293) (lf 963883575726997582) (lf 17248559293) (lf 17248559293)) (node (lf 15906726091) (lf 1098987168514752520) (lf 15906726091) (lf 15906726091)) (node (lf 3178789) (lf 8707755016679445807160) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355835527) (lf 3228003) (lf 13355835527) (lf 13355835527)) (node (lf 837765199679471754) (lf 117653516222488) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532684431) (lf 860278798225293332) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980582645) (lf 9002956940865608237068) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956877) (lf 89620667007004) (lf 9731956877) (lf 9731956877)) (node (lf 12416491669) (lf 1080959575597105196) (lf 12416491669) (lf 12416491669)) (node (lf 66526426882073) (lf 115455701016658) (lf 66526426882073) (lf 66526426882073)) (node (lf 2072701) (lf 7969759141945038684196) (lf 2072701) (lf 2072701))) (node (node (lf 1946378251) (lf 1135026963804553306) (lf 1946378251) (lf 1946378251)) (node (lf 138001260109979) (lf 7600923349557583544374) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925283) (lf 972870983906312200) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 7305739408983605051434) (lf 17249018097) (lf 17249018097))) (node (node (lf 1564833) (lf 9298086833846011674640) (lf 1564833) (lf 1564833)) (node (lf 5839052807) (lf 1117010363385823316) (lf 5839052807) (lf 5839052807)) (node (lf 13429734148749317144620) (lf 1062970465587003400) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3506477) (lf 9002893916859104002108) (lf 3506477) (lf 3506477)))) (node (node (node (lf 5033385995) (lf 3178869) (lf 5033385995) (lf 5033385995)) (node (lf 11068532865973856059404) (lf 927827290380140572) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 133605361377491) (lf 891817740720455718) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 7231871355800711905300) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013723795) (lf 119857706909740) (lf 12013723795) (lf 12013723795)) (node (lf 31339772698647) (lf 105558753935404) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003407855819) (lf 891789696731021320) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067245757) (lf 846766896878944292) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 18143888187405) (lf 6420169578360718196752) (lf 18143888187405) (lf 18143888187405)) (node (lf 68723839311901) (lf 9298239977124063477814) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676933) (lf 882806686598234120) (lf 15906676933) (lf 15906676933)) (node (lf 3211529) (lf 891806191687614506) (lf 3211529) (lf 3211529))) (node (node (lf 12953329821) (lf 837755296490422296) (lf 12953329821) (lf 12953329821)) (node (lf 5973270537) (lf 105015306608690) (lf 5973270537) (lf 5973270537)) (node (lf 16175194347) (lf 7231862344203410636812) (lf 16175194347) (lf 16175194347)) (node (lf 3277113) (lf 8707755023276515573828) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1335435) (lf 3162439) (lf 8707836089169320017990) (lf 1335435)) (node (lf 1351813) (lf 864786790262095896) (lf 1351813) (lf 1351813)) (node (lf 15772278987) (lf 115461539381256) (lf 15772278987) (lf 15772278987)) (node (lf 7852679251) (lf 6789203536828359393292) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246859) (lf 3539325) (lf 10537246859) (lf 10537246859)) (node (lf 1974465) (lf 7600923335263932383260) (lf 1974465) (lf 1974465)) (node (lf 48933972254741) (lf 945860937456959544) (lf 48933972254741) (lf 48933972254741)) (node (lf 113643749955257345633878072) (lf 882786897804951572) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1237015) (lf 927843788759089210) (lf 1237015) (lf 1237015)) (node (lf 1405189058732695606) (lf 1080983764853276716) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1810589) (lf 1062930883167813640) (lf 1810589) (lf 1810589)) (node (lf 1007727) (lf 9003001990056021557284) (lf 1007727) (lf 1007727))) (node (node (lf 103914654638221) (lf 8043564121643404345360) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581247) (lf 9298086860234290741312) (lf 1581247) (lf 1581247)) (node (lf 8121098345) (lf 945863679390810120) (lf 8121098345) (lf 8121098345)) (node (lf 3522841) (lf 1062947375842918450) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13221601413) (lf 3424599) (lf 1098993765584797778) (lf 13221601413)) (node (lf 12349391012) (lf 927847081589604376) (lf 12349391012) (lf 12349391012)) (node (lf 15906611341) (lf 860285394758287372) (lf 15906611341) (lf 15906611341)) (node (lf 2007157) (lf 7305793435686459179020) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 89619862028304) (lf 11745222795) (lf 11745222795)) (node (lf 12685090995) (lf 8043744272225569259548) (lf 12685090995) (lf 12685090995)) (node (lf 119311441649815) (lf 107764958167108) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615675) (lf 1062930883168501780) (lf 8389615675) (lf 8389615675))) (node (node (lf 31338296188949) (lf 963883583041880142) (lf 31338296188949) (lf 31338296188949)) (node (lf 32439015923739) (lf 1116988373153251374) (lf 32439015923739) (lf 32439015923739)) (node (lf 876647) (lf 882796790993436680) (lf 876647) (lf 876647)) (node (lf 1153058960071049406) (lf 8707745999584586399782) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 221207) (lf 9297996761853464100880) (lf 221207) (lf 221207)) (node (lf 614467) (lf 1135020364117213262) (lf 614467) (lf 614467)) (node (lf 16846250187) (lf 111057654333448) (lf 16846250187) (lf 16846250187)) (node (lf 3309861) (lf 972878681561825336) (lf 3309861) (lf 3309861)))) (node (node (node (lf 891803995751956615) (lf 3211625) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 8633913991695749628042) (lf 981902372551442456) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130855776862350) (lf 81370840555540) (lf 130855776862350) (lf 130855776862350)) (node (lf 2023543) (lf 990868890815528972) (lf 2023543) (lf 2023543))) (node (node (lf 1543675923) (lf 864780749122306076) (lf 1543675923) (lf 1543675923)) (node (lf 16443220117) (lf 927841584031383596) (lf 16443220117) (lf 16443220117)) (node (lf 8120901657) (lf 120953259155548) (lf 8120901657) (lf 8120901657)) (node (lf 68727329366109) (lf 9002776810074652622884) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361555) (lf 79167790186512) (lf 10537361555) (lf 10537361555)) (node (lf 9224227824150620029082) (lf 9298023804341949300790) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876069) (lf 1098971775351734280) (lf 1876069) (lf 1876069)) (node (lf 2105537) (lf 9002839863767970807850) (lf 2105537) (lf 2105537))) (node (node (lf 1237135) (lf 1134986279256752144) (lf 1237135) (lf 1237135)) (node (lf 118211393151111) (lf 1135039055815114836) (lf 118211393151111) (lf 118211393151111)) (node (lf 139104396091627) (lf 1099008059235991560) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506479) (lf 945859282820808764) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11476770955) (lf 3342709) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594852390) (lf 1080949679992438812) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089988771729391762) (lf 990896932522786854) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9150697582724241866934) (lf 9002758786880050085908) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161436819) (lf 138549404860460) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 1116998268757737516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126020867820241050) (lf 76972793364488) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 141304224653501) (lf 7969876235535350530084) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 51131384569877) (lf 8043483056850111528976) (lf 51131384569877) (lf 51131384569877)) (node (lf 11658900736126696652828) (lf 8855301948771138011194) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 15369543845) (lf 972878680487821320) (lf 15369543845) (lf 15369543845)) (node (lf 3244301) (lf 972870984980430890) (lf 3244301) (lf 3244301))) (node (node (lf 1581217) (lf 981870486713761816) (lf 1581217) (lf 1581217)) (node (lf 565257) (lf 105012755791880) (lf 565257) (lf 565257)) (node (lf 16040943823) (lf 738667311682322444) (lf 16040943823) (lf 16040943823)) (node (lf 3506491) (lf 7969939303522319876164) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p30899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f0640387c08f0b201c3c247eb900e1faa3b7c8510edd213e428884e8f0721443c1483390a220ca410c87310411f7643987dc8fab21cc3ea483f911220fa43dc8971129211644b88448ff7225c3fd47d1912e1f4242cc8a310b11dce45187729087228c421483b914620ea3fcc8a30ff11fb645187ec90db21b443d484d90da2132402c86d10091fde43687f690972204425482591022092401c88110051dfe440877e8feb22443fa4855911e21523b0c88f0ec120b6447882c8e5322ac39448a1914a1ca242ec8a90e51216e453872890b32284394454590b2151242bc8570a89215642a85448f6b21742a247b390b615120e7c7b5039d1ec63d981ce8f5b1ec40e747738f5a073a005c77300151dbe3b7800a8ed71dac00547698ed2002a3b2c76500151d863b0800a843b080c2b4821c868b0e641a2434787320d1a276c52309d912ce29284b28963149425844b58a4a12d220ac3bf082910661df841888270efc2094473878211ca88ec20f223944361d0910ca1fb0e7c87e4f35841e3cd287fc3a121fd441e1e49106a1d716c4875508b8776422a850c56d214142ce1cc90b2852b0e9414a4257841e095a12dc20f04b50966107825888570f1c215430b87460c2a187c3a3061d0c461d1831088f70f2423d436387420d8a1aec3a106b90d6e1d0835a846f083411b425d841e097282dc08320b511f61e4847c87cf0f141f3430987460c22186c3a306190af610882bc84bf083c12f43e9878a0fa21f2c3c507c90f861e283e087c70f141f14481879212021dcc39f077141862fd9060a1eb083c87a5091874642423ccc8890f311ebe3d781ce9083214c42047ef91121fba88fc05503c939fe73b8e7ea23b0a1c041825aa2371e4443e51198b2a1ac2361c2110d921b0c15e4f3b818602fc0114e799cf2121c250849d1d3139e673c849509223a6a73cceab09523ffa23fc3c908fd39de73b8e7909523cea73bc495092239da88bc1ed06d244560ac8186a227125480051118952125480147ab902a1eaa887c18704e60612886c6c906b9442e2fc85f70ab9221e4448886a213365467f817b1a393f867f0910902fe060467551099a3605ec67e4fe19a1e33cc0be8d929faf0a1412c4f459d46403c24490069e833af4809849320752bc639687330e1111fe31d847e95372bc45538a9b06ce2a0273fce7f1e8a124c7a04e959d2a3f842498fd688ff03fc23f5103948e28ec1b38a189e6b0f1c2e1855c95e3440c57f836915e139ee01d85dc9c0f39ec703817b1e690d7e1d0835ea20f03d424051058b2a164439f42ad84120ab2881c36d06e62e02880c3c901ea11fa87fc6c906bd43f63aa83b8a1f70f2423f50f9815a0a0a1b0c3a106c143de0b181b0a1eb170c043825c9ffb16ac2d88ffca1e71814300855ca1e3081c037824e9fe343c480583f91fe143c620283ef20392c865908ac30116279a877c7330e561ada876c7450dd541ae1df85b120d643ae1038079049d206e428881aa1d3039401a8495210e439e84181128f2321443c84793900e1e4a872c1f90e56438e28f8534a1c337146ec84911b45437e86f84a7091e372a86fcdc5092a376286ec54f0aa21b5286dc0bd08b943661cf875f03fe0ee286bc75f0a6943562f9839d015a0a02869c895112e21c2868c7470759433e03790a6a19b15a437085daa19715b42d5820700de428412690c98f921eda861c75f2185431e0a184a10225431603c824c8fc7223c3f150c383fe14da860c0bd01b542fe85f85710ada406285fcf030ad23c1217fc39b05fd42f6833802302be07923ecc8a30fb142ee0eb81e301b51e8e44b87a2a1731b14361855ca16f056c2774ed9818e3b6285ac03b20e2008a859c6c102ba0d120dac3a10da217dc39f41b3836607440da50b18ace086a6bfc7b90eef22443bb421d84de087235ccd7f1f7d1ad635c872d0d6935fe2058d7ea15f0864856c5d9215721943dd50a98dbe176a853c02701a2024a852c54510c6223c42a50a38dbe129c32550a1840600c4138821ca13f16a42eb509d8406098410e509b8b5609ac2eb5099869e0792432c88110c9425e0cf819503c94256370864a8ee3206c3b890938f7e08623b6c76d10f6192a848c67d026e0c32847c6110bad42360d2811ca11715bc01b84a90799422624a80e50229421e2b8821ca10b0454841c7bd0f1f21b43c748239046223c3bd508182fa026283fc1250cca41f60a8907b8d3a41e63ce8853111541de36384fe8bbb01fc05445d98bba14ec2ec50758b52176a839c07f050a096a838c0f101de0792837c7e3111e21da76cc60708b9217e30384608e2709a476c47118e221cac389481f911e208a3b1c763103d1f2644787c886431fcc19048318eda20c23b3c76710bd1f9e3b687e6a0db2094440882e87a30f0c1e8506b882e20a43e650699046223c43147c591221f12414c77110511f0e44787c28f9722043e5478990e61e22833c131026a008a832c133025e008a831c16509fd418620e845c8397072c0e086bf068e1bb482fc7f91146224a1d7c397075d417604580d4a0b708341478256833b074c0ec81b08327064c0ce81e49fa3416c7e884071fa5416e1ff83fd1b2908661018218a0b31cc4395816306bd415e02a805903c9415682a9057004e00ac6f05057a0aa34140188ceaa0ab00a4017803519d9) (ReplayFast.packedGroup 6 0x31c41d0873107461cec1cf8c811452315c17082cd05b632143588c6f18e61a3c19d8b5517020c548814a29a442489c635823d18e20e841d1839f245628a416782dd18de31cc19d8c0b028228b4505831706ea440c32b8a3c94533204910922718d608f463883a10e621cec1d28c850d621a3c6058141145228641218a3aa45748849138c6b047a31c41d083a5073e302c0a08a39143e090c506522787420e9490a5221847a31c4398873b073e489c16d82dd18ae32149108c810d621a3c6058141148d48866408c3b244e0b6c62b802f05ba32141638c6f047a31c42b19221095231d4914c0430afe0f42913cc3b047a31c41d081d703ba0e8c1cf8c732452489c1708c57035605ec5388a7314ea0c5c1b58a9b0cae2a0a913cc73190a30ec914823d18e21cc439d8c810d621a3c9138a18a45309cc1339224a44f0e8c1cf8ae795fe0c545735225990631ac911c3a1074a459a910c62101c6488415687e90fc61e4443b811306361922910c317062a487e089911b0c9148760378096a4370e841d285a30b52097c0438c78a4330cec2d590f0a42f1dfc3dd521580fe095a909c17d022948462eb853f0b41483e25b83f918ed483601a81132417420c10d52098c36481e1d2839f0545440625b9100a40b18a40768470a4071cc439d86b0a40321b43de51ff990609c461d51fd867631aa8fdc6210c9147e63179106a3bb135c8ee51f787321afc42c51f58fda202231ac6390c6947ce35f86eca3e300d410a51ef8eba44ba8f6c66509a61a528f5c0a503ea06c28f4cd7f0435479e0b786d309fd479605b80b90045462e3a9918aa3c7056435f8344a3c307fc86b453383f214ca8efc1fd0a6d45b61bc824322d9477609286650965476e15291d98c7e0baa8a5c3712295475e36f8fe8a3ab419401182b3061942d603f820f21692d4e2cf8b52a3a70c640918667060147468e88fc70d22414a8e8c68d0d263f2a8e7c5cf0de1473609b84c8907303f407c81e4906f1af428390ec895712ac41b883910861e7c27681bf0295472e1d0816303c9472628b8534979b058c1b049d593aa11942348bcc93ab27ac23189d4a38f05942118500a30301948c051c5845a0a528cac25b0bfe46528e1c607018e117a8e0c3670486451a8dfc347075e46f63fd880aa37701fc8dcc5b904b546de121836704ee1f3c3ea87d9101e0a0438c83aea1ab07cc86a874d0fb220241d8519f8d82467a8dac04d045546ce0328150a363170412e51af8d7a1bb28d6d1a1030d072e12181caa3570f241e384fca33f090c86a919f068d46a60b181ae884b10940b68500a34f1074395872f0a02076c22e51a5912643b28d1d149031146863d487fea33f1fec3ed514b82b21afc8a581888f5b1e643d65081809a162c840519da2921baa8cdc03b015146660fc9168a32f1e6440683b0a32b170c22e51938b260f9a8c8c5e90c35463e0b285170361453e12d82570b86453a8c6c7350c35462e28e8534a31308f41dc5187887e14d28c2c1f90a3e45a2275c46d09d5460e1d7818922d71ea4408416182b245aa0afc15f02c2008a8b5c37122d546060918150a2ff1cb4187517d8e5a1ccc387517b8f0a21aa8bcc7530d921c3a8bbc6750e7d18d631a873ea2eb17d4140517390521eca8b8c6c70a2a1c3a8b7c7610f6e08628a0c377228145b60ac916b8d7e0d1a8b4c75d0a69459e2dc8258a2cb15ec1e851638e8e45861d7915f8dda457643d880aa2b7090c1a345218ea614828acc7530a3a44ba8abc7c1103945561d690cf02a1454e085814c825b19ac09684b4a2a31044223514f82de14028a6c7a30f5d452e37691498f56227a8a3c15d0d820d1a70bce1704e23e028a2c2651bad450e0928150a2831d1c1d7452183f2148429a50e383f2438a89fc1650a0144f62cb83e6a277076c06d513982b6142c89bc6bd09dd44d6403889ca26715b413890a1226342ac2ed512f83fa14d2865c86f0fb21fe4865828083971afc37681cb11261f64140512d883a44ae0b786d30a0144a608581869093052c3cf8848a24f07b4892c74d075d448e2f78280a2430ebc13c87d5101d43e640583aea1d302f483050d18e2a0eba43ac81310e9433e3ce8810a19707041a350c782b61af4862c46d09d942de67a90b187fa33fa854c6bd09d9428e05281aca13b020c043845ca10f141429a50818ede1eca83fc1cf10b941ce2fd861aa0d71bac2b486eca0bb135c83f4f459cf23d127ebc029218d22ae0179080915315a485148a78ad242a2452c1eb20b9228e03c906a912f08347eb4895873a43e2448c39721a1223e10190e8911309c486548818b624312439c26b219d214e29190b690a300d484348478ae2427240ac2032161106e1079072855308241544215840608521d8c39707610a061ce8280849f081c127424d840e093220bc3bf08350c061cd8300845708141154229840a08a2141c39d05050f361df841685fb0e6c17e434387320d0a13fc39d04fd086e101821a842f080c10b42af84120aba155c20905550eb61cb83ac87570e5c1d543a9872e0ea21ddc3bb079911c61e0847087b70ef41ed446f878211ba23ac3c108e913be29184ee89d7148c2754813902a204a400c81510011f8640a87e08f3f20543cf41cf90a6073a3d4c8530f51201e42988468f17214c3c5479d90a61e72005c8070015)) (q (ReplayFast.packedGroup 6 0x153c00b8236825328a463081290056302a094c7f118ea04a4641843d085e30ec63c8b3318762b3c514821518c12cce56780710f7e1e0c04980d118152b3e5148c6123fe098c63541298fe231d45148c61166630ec2188c7902520dec8ff826518d50dee2b68219215641d2094c37b18fe04a462b86df159d2cce90d8a2918c215b41bd8c7f0252315c13890a10f7621942ed88a7159f1b945674aeb8f82086a567cc7305be32122eac5d710d61f0410b437b86f628a463087f118ea10e4216843b190631e461d856d243600c485080710b0f1edc3df87bb103e1e0c43283cd0126119c2eb44f1a2d6061a125c071048b1efc3c18096825309140948c85095231d460584a718fe10ec61d824b0f7e1e0c1bd858682531cc40eb85350252092c3db881f048a0e841d285d518ea124c63d862f19020fb463b84b708f643ec27284f1003a006463c83e70a9e097c635862380f216c420c45d584961efc3c1837b0876175461d4129a47e04a45148c61006a092c3df8791021e0914398873b18fa127c2448c7518f610ec2bd862f187605ec63982d50e0a1adc32e45d59816161e2168c79067b01c48534129825231f40a18c0a82530cf416a8c73244a0b146378245021628a463087370e621aac8f887bd100a04a463f84a5091e31d463d857b0c5e197436b870f23fa0df2094cc81067a1aac5148c6105aa31cc91291f10f6e302c2c387bb10ca1f8c1628c6f048a48fc09485d518f618a4157836b0c46124c641843918e9188e5148c610ace486c2ed45d58c5e483c32e851508f5161e2bd8c81080a31d219ecc710282302a122d23f1452318401a81290746091463f824b0f6e1efc3de87e30f2221b408a8113067a2bac64285d518e61c1416a8c71062a0c6c5b486590b0d1756599923f048a31fc12587b70fc61ef44368a2918c200d43df8791022a044c19e8aeb190a2b3c641921b0f7621941bd812917e60e841ca83a506d20ddc2ea874d16a231c41628c6f0552189c311812306021fbc59685f310b52d4691f824b1452318401a87bf0f22044c09483a107460c545a84b33a47e091463f824b0f6e1f8c3de886d1452318401a87bf0f220454089833d15d632145678c8324361eec432837b02522ccc63983770bb52cce09482d5059631c4637831505592bae09481ed246e192c32483770e8e0c6c63983ad18e2203415f87ef18de474c1564acf848a31fc2ba87010b0d241e1b483771715161e2c38c0a8fe30ff464045879452318401a923f04961efc3c88113022a1edc3f181290282050c6388c7d05aa0b143558c7318de19741b4861d055d0dee5148c6107420e7c91291ff18e631ac1328263190630ec38381a9072509165148c61006a09146428571043609146429237145231842b8923f006a1efc3de879110da0dea122d23f1452318401a8c0b04961efc3c88115022605fc0a08244849728a4630803504960cf65148c610ace3202125ca2904363182122cc7305aa31c2094c33d18e604a464282d5248d04a61258c7f1452318464085670252091401a82190f7a21b43df8791247e48dc253837b822a192c36b92408497092c1bd843b18e90dee1bd8c8502520914254923486f70cf4639824b03520e841cf87050725092e1bd824b18ea10e461d8129048a040c0eb81dd073e31fc0d6817d14e90dee1bd8c828b0b1a34250864886f7486c5148c611902159c0948245006a0d0610c87bb10ca423a125cc3b1452318464085670252091401a82190f7e1e0c3dd8865067a31cc1bd8c6b07420e7c57583a5159e092c1a08c831036422c90e8c8502e61c0c1c9434187420e7c2ed834124390dee19e8c731452318464085670252091401a82190f7621943df878307420e941cf922304b2095c64185a300d2025c2ed834182e648e219ec129048a040c0eb81dd073e0d9419e8c3b035605ec53a433d867a31bc0949220867b28a419e8c85058a08fa19ec3651452318464085670252091401a82190f7a21b43df879102060e841cf863f246e0bac91e8c7b21121254325827f86e22baa122c12914523184640856717e60e841ca83a5073e315c923831305a60b641618c73190a31bc10b87bd100a091434686830d120d0419e833b18d648849168acf04b230ec64185a304fe48aa1a0c3a107460e7c5a78a3906f6474c09181e9067f1fc43ce814c848b04a492383350489091e3de886d0c8909161cf8afe825332041d087310e760e941cf922523fe31cc635812918ae0b4c16f8c71190a1ac43478b8104862cca094d23f1452318401a91ff18d648946398c810ace080c5f98395074a0e7c605821b0f6e1f8c92382d5057e32146379237055e0ab419f8341048a090c1238907066a21543b08a1f166616142c38049025204f4344907ea48f28a411f51ff94523184913922323fd49060b983a1073e05fc9205245872229d2921c62f0cb949061c98c72a46f188491b8c6ea47f03940718c7b18de48f61d083a3247703fc31d82bca4731b5c1c9523787420e8c30e861f057a03fc63d5235873e2bda919c3191491486e2d5921b18d548c610a922fa42e024a916d22507420e7c57591fda44647f2912ca2918c209bc1309224a45728a46308bb1a1421eec432856d0bad1f865d8831916b909fe2f9827f0fc21ca2910c3a1073e2bac91391fc945348849138c6b047a) (ReplayFast.packedGroup 6 0x10c012800f0c3e12541ec842f0872151410186dd02fa190c844878d0f1e1f8c3de885104da098c6c68d530b72097419c8349055e359a36ec571092a187c0728793106a21fc238864910a6044c447878d04da098c3f186dd1b25214e34084ad09ae138c6e647938406187c07287930fd61f0492e88511b26098c36ecd590b72097419c8349055e35b2321c4950c3e03940be84e721121626239882d0f1915160728d311a6e05f42738473105e212c28843d98682125430f80e500860f041ec85830b1234ec2b4864308e220bc418882d104a21dc4548d37085a34c42d4924b0a8a11341028d2f0b2e348a321c4950c3e03940218025001a12b4321887710fa207c3c8908902fa34dc21686dc8c8712b42b48043004a003445486431a6e1e34216881f0dbb34c4925844b089a0f8c6974643895a1924089868109ae215a2c4c583092a187c07280250782080c2b885892482428491b87b70f7e1ef441688550f2221b423884730b4a16a42d390891152192c324852510a61b7426b8665100e308c42e4589804a16221ecc341008600941ec8d3b0b1315c42c487bd0435162624a861f01ca21b43c788310c92044c238868109ae12b42718dd087b30d0424a861f01ca00942b483d904e2490485092370f6e1ef43dd882d10da219423888a90c92135c6e78dcd085a493c6dd43d9808634e40128569068231d469583cf007e003c006846b0c220f642168d370dbe190c43385d904d616246924643892a187c072886d1062190c23886810d1a12b442bc4e31a690f662b48d310b52215c9258827103e218c927826b07b2349242bc44b089a0f9469743d99a6201c42b48c751a56125430f80e507821f9c4188471095a0f9c697844d249620ac414885704ae3b6449d800b07b21eca42bc33906920abc6934589888e170c79a825d04b60d441a482890c7a162433a83e6868301041a08d1c8b13447412e845f23ce10aa1a0c0411a42187c0218d050ae2080c01f8025001e00341e083411a3e10bc21c8d151a3601c4273848d211e499c20c8825105e215c23785830b1212b41f38d12a4cf187c2d185b11a12097419c83491a1603b41578cd524bf20cc3f4508f9a1e3f8492f43418082348402180411a0a09c430f8571040600941e086110682423c2d48d15085a346c857c6df215d0d0613885710a7e0d02932c7390c35423e852908ea4c709b410c52618692097292fc57104da091410c525d82f6422292dc567043149660bd9085043136de1f98db6a4af440c157408f80c2023a92ac0d10131494e038809281d70f04075806d0ec149463a9870aa49f16a4847524d8b1601341144ea787f23a9a925c0710b520f3263acc7502f621f43c89088a1e316ac13590f0a03f0fe480f47658f8a1d92924c3f51c99491e1fa8f06a483187c072820304e221443db87bd105a21b491fc4710c9212b434084e2a4730fd47525237a1ce428291ac793022548b632d870aa39b19f48e6480384320df440187baa45700c40158cf4a44b03b41579103043148862b980390435482e1d68cbf0d31460e2b8862104360ab4881c7e30f6d42568a0908d8ee6202282ec1ed23053386905811499ab03b466a4cd98ae600e410c47718ee20eea66ac62908e533461ff8c12998700241574cbf90262232654c2af0fd61ed2652c74b19371a644468813076132063a583b095e70ddc5794c65807603d607a811c98b715245fec5550cb90e562a082ac85830e541608b7d98ca0ffc603484786e22df2160c2cf072a0b0442383fd19cd0b065fe82c0982b1f0c1144a9b8d1e2a6a5fec3fd07fe30b2160c63f07421cc439d839f059a0b1c1608c5b1952326c65f86b1182a1a3c0a09102908f31941678cc2872b084c6408c8f108e483c91e8c5d19aa329424980e517fa00e410d8cd10729329691e8cd50926039401c8ce7058a329410d8cd18f7e1e440898141185932be2d585d696b30c6418d8b58991f483c65f43958436187c24a80e5078204a410283950f6e1efc3de882d0f2221b423884732112044c324864b09ae199409286bd0a16056c0f487430d3a4174445804d100e073c3b0807309dd31f6026814100cd31d624a861f2129211e9078cbf0072211c575caeb10fd211e01c82d1247a211c6248c530922336410d4847859231f42aa861d01e60b4491e803b19a231d4673864b108e322c371908d191d211e6578039108e33663df881b077531d61d083a518e9334601d8cd900761244251908d19a1336666c848b211a338264fc491193d486e3478648a41f0ff42058c14a41316ac4534cc989ce1062638c5d7183331c4435412999920fcc6648129159e102c60c4cc9985a04a456783f5199148062d585a9192231bc66651ff8e7a1cc49044c3b806a30ec60151fd8c5e43ea8b5c6e506f535fe18a898684bf155412f4c8586320c6c56e4c8387420e8c1d287f184b21fc412b4c819902159c2b28c64990332fc2b98c6698ff1d9c2d04c7d87420e8c07982bc98f741e40a64c798aea1c0432e4c7790da192263ac07f04bd31ce037809298e31f0410c4c6f87420e94635c5c3010e097a630d2011151315e2d5885498ab16c41e64c3b805600a462a45858ac61612605c57104352fce6bf821892c3258418b89648b0b18842c24b518ae2339a599c76f0f7d2b3e1d183a51453165c02e82368fe3))) (q (q (ReplayFast.packedGroup 6 0xc3204cc31701311a7e78383ef1e011a6e34f87170d354d760b28480a6b71904375535981920792098c4c70262130a9abc08304b54d563759149a292061a95cc7fb0f5d3fe695c901707e63fe29a9c0a508914b9e19a92e6a6a30c9c9a3534f82ca146c280534d8ff245b29a5cc7b0d314d261a48258a68f0ac48485345826e0c429a1c1ff23154d0638391e0a67f1cbc39c83330d610cb619686b0a67b11b4259533b89be136c5ee4b7586360c545ba41318262120263ac2b118e94ce61588c75266f076418842ff82460bfa99ac6650969221643d8884a667048c0a653318a2a1402997c37715d13bee20283f91df547a68f48066a65b00e41dd532b85d20adc1c95329a0e204e2993d28f1f0d4c9633383190d394c8e3d6814ca64303ec0f2531f88163da298ec16f02ce120298dc15120f21a6298cc137061d1ade27086b6a62f0ffc6ed4c15982a1eda98ac02b00623402989c4d90c821a7a988cddb202a0fbc81247938b1a1e4a987c1d30a6d4c36234846313194c2e422880aa61300c43218c72a4af00c43218094a45b056c8d191ae831b188492b418b831606dc0c641b9806a08620a9c7350e5e48b20a7c1530372053a983c1bf030d3f5e0718fd6a60b0d241c953038e96455252bcf211a76101478144d389a6136452b4fb19f8e36142028fb0a2ab07c48aa52ef80fa4bba980c1a908814bfe28c87089dff3bfc20483fb1a593bfe69a83ff1dfd4bf60b78362a0f7199c83d9180a5d71d2c0f892eaa5f707c497cc3ad25ef32fc34e52f580b612fc1f352f18e6a1cbc97852f39d3e4aec76052f18a3a1c2292ec00d24b94bbe0ca80a8a5db1a1442c52eba3a647d41d652e9862e2822973c72f0e72196435847ed805234b2180c883111a1fb4409830103720eb2972c34f04b90f561ea84b49fef0fe42028ff6a0971a3c82552e3803a02a2970c22d061d0266333869c812b02640008094a4d349a434e52df86763e7a96ec2910c114b6e0fa81aaa5b3188496bc0e3055d4b5608a8009012d4b4e071929a97e700ac5f9528787824a1a93ac20924e917562b685d4a44b18a4912521b8ac6486a927c56d249d44ee269913aa4ab009c92a51cf8e8a473a8c0c1ef230136ce1ff8db28ee315cc3b8478184061e02967c033077549161c69244a43309a490c50c78a12431a95ec26b259d496e09992bca24f0dcc893522b8056496a8f1c039245547261b891e29877084c61d51c783f247228c7c51b238d45060f69140a1af07e48c741fb83f6435a00ac013002a442a968c573094a1dc2967c06f049b16ac126408f877e01c4047876085ff199c17f52cd8a2e4662965c1f90a61406e80d840b07e636b280dd01b07ea371a964c05b07c53fc67f88daf07d63682963c1d903a606b2962c5bb08554b0e28d8480a583163c1f252bf80ae079295ec233061d4aee25184a91d753fd67fa92bb1b660fcc6d252bba5763fd61ff8ff4a57736cc6cd52b987d60ff481352b781c633827fac40b07ea3fd26d9c3fd07d636ca5f9cbf300cd4ad605e81e4a56707c40a652b1841a0f142cb90b8a55f07b40f981f112b94ab6425882ea55711b42848eaca55317fc2ae52a78a2610748d3d1a70a6a07440ea85010e6a1172952c6310cb94a8e03f825ca5431cbc39a8708a53f07d405290c0a53b07dc1dc529b8c420ab294cc0e52419338601a8ce0a193068c73d48818aea16e494c43d989ce0f643c74851840621448648880a5331c0c2f6524f84e2493a94bc1a323354a5601a821aa5271254324529190ca174a947c07f04b54a362dc841aa51700fc1e848618c9221842d04c57840e158462b528985321772943c0ed0c5232a2942c2a10bd94a0e00e800f02394a062ec90ab214149fe151823b052949f607682aea4f718a417882aca4f316e412e5277889a105293ac3bf19aa03b43b552738b7217b2938c56724df00c410c4cd589ce3352936c33b21d549ae34a9269910e216a3b5c8310ed51da63b488252495499e135921c809f013c3b052618b52139c209523587660e4a904c26b2411207691a881ca4bb005c0545259a2ba1ba23b8c0390ee1446e88d864aa46f0c3418782b522eb08d42ae5161816a45d289ec74d075521864368860a2771994092874b06360ec44068799107e221c0a89093896a0fe434e508f8da605bc1b0508586ee0dc451c4dbb8e8e1af48b046278c4e1afc1574cc980ba44f263ac38921fd308e3ab86b6927720e487d485783a244ea429c759225d1e4e02982288f1f01c4664478184e221422a2c2631ab90f662a184728683010c012846b06820f6469e854521be10e42168ddf1b8609c42b685898432161e03885a90b0d151602183d91a7a0d040728025001e162429e86291ae61e3c6cc87930f0215146e1479384e2098c6ef8d5f0b7249823c0c07107b200941a080431a7a162429e85430f0205f46ec843910a6377a3c0c071004a0d0407287808f1f09b492c4781812e045436ec78f0f0116261ec86dd1b86010c69e834101ca00943c982711bbe10e46ec817d09ce162408a479387b21b746e180710682039401288571bb205f42738793012d215e6e18071008634f401284391bbe15b42d488538b0e42823c9c473105a1dea36ec04307b234f41a080e5004a1516217842d1bbe37640be85448c871e0c8494545a10a42821ecc34101ca) (ReplayFast.packedGroup 6 0x512e14a82a2a8933cec15154478c620af2a22c5470a9e17b2a21c2691ded4bde97b83b0a88307ac1bc808b245950fe2da85eca37f0cc486c41bb86ce090c3a685f3287e0a040dd81c1237d50fe3ed87d90ff620241a381b722494a663ac8536822f15cc24992988223045c0018110a87b080c0268b3396660852a1cc3c528713eae7d58faf07d63ed263ec02918f94b762de92dca82b15cca0a4c65834a31929fac5c727e94c863649320a77f07bc9df53318d8e4cc29afc67726bd0ad633b82b485ff0c6417f53198cfa4c628c7c6cf231d023e013808ea48312549204ca9841232a2a1dc2e30e060ba2a1cc58f0ab93b361388ecca46300c49184e3d9bea38f2709ce1304e209ac7684e139c2609946fb4df5a87237d29ffcf2127fe398aa1cc27304d209bc6f84df5a85637d41328e10a85709c4a1554379e8a39e424f84851d6150d677b8e3b04c63da2a19d0f50885433e0a890cf0751390624a8e40a86340fc2498ec0a81f50c4a078e74a86312442548e6ca85305f408a80090121214613188509c2f385ca144b0f961e3bb2a17c2b122194b762c892dca85b3bac1328f5a961f3b341358df29423284426a84db161d431e7b782651e013d7608590c69ddb3bb471982631eb950ae13582731d9d500ea1594029c2f385c76b826b1bf950ae13582711a4950a67c08e5b04c63c5aa13c0bb01b50eee25183baa84b33dc1f68cfea27707c489d4c5580f23152244c489093640ea756c4a10932121c75653b5a79e2bf23e6d3b50f99508e1308ceea843128c2458dca9e3f099c6924f0d80de05f40484e6f9e1a39bc24a8f1ea83f15bc791541d88761c229ecc2ed27b20b92a0dc43b0e1d50662b39052a82f124c67054158ad6159479054138ace15b42b99014a82350446888d1709223482a08d4110952124c6e554119b5212546cf540f89263c4aa06c6210c95502e30f864a9dfb3bf473584951e092fce0268bf2a813196c329910aa7d70da49f554079d3e0ffc68e53d5a7aa353c1fe8d5aa7ab102c9ea5405a80a36541fe8d88a80b102c1ff8fd2a80733bc1328ceca8030c5c51753ff84c63e1a2a2cd010a8a34ea70bc2651c2d4ff6823840b1ba10a4614893a4a7f73c0c7b882611fa918ee1308fe481ff18ec07f523180de098c91853f9806a34429fbc56d04354fd62b590bea7e7365c7f684051fa94fc66a582651a514fb632d858082a71cd4397870b02a64fb29f7cae714194fb632992a8a7d7056482e53e98416087c01153e786322d5a974cae725d22862990c38906c13eae1fe83f31f55280e9908a02a7cb1ff43ee91609df338ec1388ef69c7b38f47b582631df14f0e3a593c307614f3e9e78a7f06ce2a62990c31b26414f8e1219160a7c307f406d53df9d5a124474e53dd8ace4c229edc74d07610bf633382fca7b303cc08e53d787de39329eac3ff1edd43060fe90c0a7973bfc13693caa7a71d3430a53d18cae1ac29e7c37306d22bba9e6c09d0146419291bc32726e248da8bac32726e204dc98c935f22e94c261319308a6f344349bc90fea79739649e4c40b19f54f1e0e981df01b52a3e35f8159151d452635e815b0a1613b2547d1490dd9280e547831514052d5628591ae947728ec18a8b5496f329b418a8b78a78b147422453c3997e1a6a9e0c4df2301014e029822aa25314348945395a72a05829dfc1f103d225ea9cec11d05c5447e1f284c894c31cf4530911f046d03fe07f848093630ac49ce835e934f199c18b8dae92c326c44b0831b0632269a4d8c9cb12e20c544d853bd88ca2a7a9ddc1d10a694ee61ef805ea76f07e429b527d8c4249f29dac78301254c864fc831713e94bee51c831714594be607b9320a03b1d2c1d64daf8e964be25bac0b900bd28d651a831714891f865ba87e097af1d2c97d4a6180b24e82269c4d308160fcc6d744d39b9e0fd480e44cd899a135426f84db17ad13362698a5d099a29829d9c58f07c14ec600d8017001a08cc832805ea7431cf439a872f27414ebe81083ef20214eb603e807b03c94eae01f80a8a7531cf49c6935721314e9e02b83e4a74b16f412d53a3810a07929d0d105046d4e7e1638362a73b0764186539b880a33ea9bfc31926fd4e66107821112664bf448e50938636424a9cbc31b27154e4e18d9392a72b417c8f9539389ba4e029c8c5e925e14e3e00b83e4a71b16f412c538b86e6042c28490c698f731ec34e537f8e8607a426e810b0c824dfa9c4c03d0bb94e1e23b851909fd4e1600d83e4a70707b41bb8891197e284a8aac5510aaa1822849c1250cca137c0f8874b06ee22448aa880d107e221c84950c783d2431c1d65381821607c41bb850d1122431e40688110f321ea4863537f8246199c9a5537d84820d8a9bdc1d309894de60b5825aa6ab14349aa528784124a1a9bbc10b26954dd62d985eca6e7058c1c382b106bd4dc6106821106154c1e2de928ea18f4c1c0a648a18a4a431c35e884511414dbe286936da3920dc40ac91aca553180c954536b85720d7a9b4ca7f06ee2c92509c7430c821a62508ca11099a284a9b3c31515d14d9628f912ea6c71cf49b0d071023941e683c92b289b3136450c84db1629136626f84d914210ad6193822d0569321601d811c856b0ad418544c3898a130c09a83e48c4f189c3254ae7990a2b9a1e4c211079218ec2ae535f856a)) (q (ReplayFast.packedGroup 6 0x43e2562c523037a149419983b907020d945c68b19048646b2418c38d07711e5e3a98c088f03061461b87810a26148c2928be50a3a2f4c3208be68f030614207846f234e061402183db186e149c2928830830b010c1ed8c37170a1e6c62f8c3707b6010c265846f09c22e1466f85230a0a144c28f878121b606143208cd314ce2b140858c7b06360a7c5d741858a4607140de81c914ca2b0c4f3810b00ca052c3cb87a31642061262fcc3707b6010c26584e1170a337c291872f21c61e6c29585130f0217ec6698be914ca2b0c234810b13ce317c05e93630076036a669c043186e148c3208a6717d6334c2348baf053a27a23c0c5270a461e0266fc51d0f35302628a93bb26612e165c285231812144c14e829f0d9f27642348bd88d971b2c367855c98132e1427080430a2633025c2c4e10086149c8f08cc1170a4a9c5de4b858086132c27091e108de330489587250a4e06f49538b9514962e1418d8c091b5e01941b589cf22b22efa426c5fb08b920862b8848d0dc6502a237c84d00860f6c61b85270a4a208420e846f10631e6c5db446f88de208420e884d00860f6c61b852709c21e6c5de446f9042107442684cb00860f6c61b852719be47843cd8b95149611bc4184ccb862a45d45b84c7b8e4a06f40e4871b18f5330626587250a4606f438d8bdb14b22e8418d92f69043213420791e11042132c02183db186e148c66f879b17b611bc52c8ba11063335c18d84b718120fd4665446f808630dc956846f19ca20c4217843710323304627856f259d334e39281bd0e360c6c34e8cbf27b5311605e845e90432134270840e8f37337c25184a71982527462f440f8996010c61b85270a4606f40e48525178231145f191ef2332522c2fd875d13c22afc1e9853503ae297c5e980650216052c3cd8821081e12442518cd320f318cc23d4c458a4a148c8f08ba90996010c61b8c4517ca2f4c29185250e4a072438d864117ce148452f8abf02160c6c83c869c988b148c292885308d22782617d0d917510fae66583eb1981302639281bd03921c6c83e4c018e72114c264487d8a4e148c5dc484d808621341ff8c2e909b010c2168cc0904f004c010811c8f032f243208bca808731144268827186e158c1ed843b07a210b40128041008630042058c1d180a302413885870f012136622924f08160f6c61b884d094e4a02426cc370ac6209c30886df29462134427886710fa174c2a1864aa95b1d4c30d54a7807a02a265bc3f3196d209e1fe8827294d31161fe94a6904f311421e8439085e0f6c4138c37249e129c2059281a93a3012927c40b1855209e61b882708de20bc412924f1801209e4138c0188163002413c827249f527c2058c1c904f209c426840b184230ac291851102e605f4602804101e9336e3ac852e8b6f16dc2ae4cc78c2e1cfa658c5270a4601e42d8841698d317ec86d43db986e52a42bb83db19ca31162058c3287b731141ed876399b6102461743db8afe311463485770a9615242af85270a4a32c4218842d189e337c1388031255a1b7c66b90a10f6e1efc3dd87630f06213c43294a30bb61764253853f08d2317c0499101000a0f6c6654cb1999e16a4209882b104e207c3e08831109a218ca578cb1198e335c9278cdf088e1b7ca519075094e099462f8c93220e44ac951524f887642846274cc78a46149430f846f08ea12540768c5f05923262622c40b188a18442bf855f181230742098cc7103e1b7c4318c2b249e10ec6004cc78b52104c83485d2988b101c20583f3086252dc2a3857f1812152c2168611188a331c20e94ac998f0f8461284b7184131166228cc704e21b7c94054ad984a52b461054b788164ab42168c2aa96b00d440a54b38eae186a357c6710d5d52c600c811ca95f09bc86654ad896e11eaa4fc5270a46527aa55c6210555528e29194a288df148c292861f08dd52a6a5483ff07fa30baa54ccc1294f102c60b52ad8a46149430f848d294e4ab423754a78a461b7c246850ea94b006487d54a38dbe143aa50c07b01021172209c5270a4616a4209549f80e21052a4ec04107a1526e3ae852e99d31d748394c37986e102c67454998b52106284ec5fb213a46e2a4bd38d18d61172a4ac51523c1524e1d186730e7d41ee26f907aa64b137c992548d80ba5232a48c6710d61523e397845ea9171d742fd853503aa117a7b6d057046d3bee7b68f6f07f2353a34fd48b1df61a7aa46c59707c9522e69c8d2d07da34baa44c679098d46c61a891b0900320041a351ad82b246b40b046338c6e18cc39f5487a0be0d1aa42c62d0c561cfaa41c1eb06f2022c0c454818d7a141c373547f83e651f61ba83aea8f7046408d8f3a868746f41a154798cde19b42ae518183e60c548cb9180a8ef16e495154758eb60ccca375473a4a6208c9255471824a19943a583b1101a1e6441f88872566477424a8698a66b049426b9334a8b30a8c063860728b151be1c5929ca36707bc8d9546d8e9e1c22a35c5d922f60252a34c54f0aaa120400c83e4a8cf16dc215546587c24ecca31c5930e7d5186223844328bf15dc1e8545d8916128c81f545b841a0a52a2cced921ea0a52a2bc05707c551568f082a2a8a707cc1d74e839d4209947415451806a086c841810ea89f4044247900297fb15d45fe85eca86350c480b544d8a3e4b2a9c2c5532709) (ReplayFast.packedGroup 6 0xc6c18b8a328ceb290c18c8b5a885304c43a987590086078431f8631030a1d7c26585030dea1c9429181bd03921c6c34c888b0f3a10a4521934b2366042c4e3929f1545140e3928523037a1c6c2928be717522f9433a893124150786098875f0eb206140f085028ceb148c292836506ee0dac55f90591719140e292852317ca2ea452f89310a4a148c28184dd17a5140e02184298c7e1c940de871b1935078609880430c5e1cbc39684c503a6077c298845d085a2b120c2c1310e561cbc021862f083a1164281845c82a747c401a80e321cd04c621481530262010c29181850196078427092a70a3a1b3c37a839f12a107869538153030a14dc0e980cb0262010c29186cf0bf614740f0882f110a19720c2c1310086148c497853723be074c0ea81d713b219d40c2492f8262148c95389d9053a1bd629184e117b6296426580430c7e1c940de81c90e362e84660831b08164c6a0a9c1310a4644bc0a992a713b1054e214852f09c2132c8f08131008618fc3928523037a072438d92a7174229645ed806502a510a609885230a4a4a9c5e9415386364c6a098c131135a14844aa81310dea26b459080430c7e10a439a81530a6a47840e88949235613fc31790fb00424aa42bd892e92931c9429181bd03921c6c292893126ee297a0a9c429135a04c402185230a4a14543808705129625240a94429935a1bd4098804308520c4c5b685150e0a43644984b6d82621bd43408b4389c614ba498c5230a4a2ea418d8a5e925f010c2be892e885310a44d680430afa15ec497c57527d910a64d69343135a04c402185230a4a2d0c5d48931125e14543cb894d085214d4315855d03aa164c22f4b438e4a1bd438d80430c7e04c44d68b210d32223440981bd07612c86291852509961374297851514bd2c6618b9382935b438c0988955254e26b2545c10b07d64d2c1b2831321b126b602186f5026218fc3908523038a06f438d852517ce26b45d48a5f26fe0fac5b6836513c30c9486c49ada726297a4aac5230a4a4a9c55f49538c5a18bc83149518bf65214417865c913f227c40983ae8deb4a9c37a494d8d8e145439f88c183ae14d245fc37707d51bd609885230a4a2f9452f88bf23be1bd44f048bf8a4604c42928a5f008618fc39081c5037a1c6c35586f513c2438c8ac8abf17ce0fac1b28377185d1bd609880430c7e1c8429181c5037a1c6c292846917c6438c2fd861b157e17a45f383eb06f22c62098c0430a4604c40ea81e3017a4a9c37a853709c214d44f3846917d217eca428c790c3522163388043098a12040089165158920be2ba861a8deb1a0409881d5008614d437a882f0af610b428e924307b520be11286f58262075429b85350d02078c0218457097a521439f86f5104b19742bd94a88d2f0ec465f86968fd715342ad865c82634a9c098476b910a1a522ced31b08162f5a1f5c50d233a44a2098c3dd008604c41f5845d08b617fc1e294a908eb15ec1e880130ab9104e25b822487d7010c09883dd081e52a21eec60307ba117a112c3eb07fa32da098c1310826138429180430c5e18c430e8525104a254c4aa8a650b3a52141d283a3074204a46378bfb17ee2fd43f58b4716e22e4411280ed08ea0434124876a8b3b148c021862f0bf630045f481d308d214d42ce89e6904b1c6c0e481bd0a461c94021862f0c62132c31f88250fd652142fd8453180247340e98535105e4d2c531859f085a0faa417c82f06360c645ad8b6f053a11a44d647eb8c5e18c430e85230a4a04a45fd8bf717e203b423a82d9106a2fe43f5927a904b148c02186310996209441780430c5e22fc392852321c627fc3298a6727060cc452148bf9942124c2478c9d085a328a417c313212228cc18b8a43053a0a7c4b6846914c52096291810b104a0c4c18d831921222d6ca378a8a904b010c31f87250a46072438d869911161e748d990e312fe44bc2cec4352181104e0988ed908ba17ec4128523117e25344a884e117d2102c2ce859b105e187460e85a922e6104a417c825081620bc6194825808618bc318861d104920be021862f0c62155430e83fd081620ba45fc0430c5e18c42aa861d104a18441fe840b186620be4608c95105e22fa460c62f0a960f4421c8c21008230ac2478c04917f148c2928cb91976310c076847520da527a417c5230a4a4a3c21e8cb919763234076847520da32c2412c5230a4a333c64c8cd701da11d44178825082632c4a4f8ce5192646ec627413180864a9c45f8739026218bc98784c482631ce42ff804302622b142bd83d1002650e245fc04308ba117c0f083dd158a103e1e3857b07a2004c20745b7878e15d42db41e1a90a18bc31581e109891d8e02186758af62b120c2c8c1117e061433a8739255211dc26246758d961cfc22e8675085215720c2c5510aa60f74590416982d2008a021c18500861d8a590d2a908b2117c21481df29121572562cac5197a0ffc6124ac588120fec60b450383b61154281479b863241ea3c0d2990ce24dea1d6d15f0759103e20f855c87b7116422d873903be13220c2c5270a4a061420783db254e2eda1edc04307b630dc3c0852b0f351e0620787810eb211be2898534881f1e043ac818508de149c29181c5037a1c6c2928bc117a6297c76c8b43081e147c282852b0a3a2afc5f3810b158a2ea41bb91290f46)))) (q (q (q (ReplayFast.packedGroup 6 0x4534a414c9b8ce61ac20dfc46d096606fc8544c998cce0c5c34c4c95836e521a649c4fb191b074439585348f371d242cf879a8f5b048c18c87ad278131ee3a5831b1eb931e68ac80a898e3368c6d883ed1ba90e0e1c18c2498df0e1c8d44c5f86e2445262cc38d21f9313e1bb894c89e313c4a294c4383da056c0c34c378d7a1d1c3754c3381164172617c2711de530ae339830a984b058c1ad4c2181ca5142027c073009d3076101803100e245ba60bc45908b61cbc0ea8536982b00ac604c56d18e12546158830b06121ccc4a8458d87024362029c58d00a5301675c8493206d3006265943697f70dbc0e54bf98b9e47ca1c7c5cf1dd907de0fb838f21f92fde19990d897eb33cca118cec97e30ac41724be783b2074c0d74be5a072124c75d4be3a06a402424890448e272f8c3898f1c97c709841378f8497af123c2458d1097a70fe47f9485f818e217a382c2b10e092f2614d825a978f0ca49a343438d7e0d0a27bc73f09ee297a5e2c37127292f0e32c86b497830dac8f94bbd83fa4a625dbc5b30b6a1cfa5d7d3ad26b12eb61b98982975306949654b978eb24eda5c8c62f09011956a0994151e061584780464f8c9e19542ae4b8d9e2a1a3c78c4b85a096411a5b6cea309323a725adc25b04ae2d5e2e0835e968f164c33883e89643497c1574b198c420aba575ceeb0d1a3bba520c7530a3a14ba49ec93d14812b1619d8cc3049d2afe3ac84e123bd1b9e3738ab3a1a61852556c67d26892a8e2cb823b212208da545c0870b86096a52fc633090129660ac83710311293e285922c949b095c0609496949706bc21d81aa85cf08f41734a3380e2060404b4a2fa4321f243db90a0844f1f8c102862101c621543b08227253527ee31a82bc93a3187c072921e935b0d2c15e49558ae2498a4a9c7e114d125460ec835e929b1d1c0ad850b20b9252e3e887da927b24f414e846912d12526366936a927f14148f0493d853e296a498c257125f020c9d148bf864a4c62279c4f308f51c862b68720910b03fc8e6414f829e21f60f891969063159c10b482fa6520792412ce0104c2386a3b1c44328ce1122367c0ff23f20b922b5c6cf27dd15962b585650ade414a392c565283d1c8601882710b111c6e107945a8e0b19cc18642b385660c2237ace131ee23c0c1318e468dbb00bc0bd80968d9f0e9c97446978b56176a2cec6dd022508960689308839315c4575940a838b039424a861f08e506f660a8218830b1c5c38a846d096613b4422883c82630ccc4184043874a181439f40158a4a1c6c0e481bd038a148c29387210e4a010c31f8131030a132c00a8bc110fa13845278bc9044a2abc34b831306362e648f08a8b21b21c145e542258a4e00540988523044a2e64209c38b237d08960c285250a4604c42938015178213840218bc9149e132c31f8725037a072438d86ce802b144c8f081850262010c31f87250a4e06f40e4871b0dea138400a8a3f173a2e541128a9f0d2e042c189831916ae42449a382cb05a22dec62c836d15e9089628981850dea13840218521238e05944a9872b09fe197425b8224802b061437a84e10a264784021801503f24b3429091c702ca254c3f5872b0e6246ac27f865d08f212ec2bd857503ca112405380a5289100560c286f509c2144c8f08131008618fc39287210a4e07140de81c90e3600542ce8bbd1566104c529459d830a144c2658131008618fc3928527037a072438d859d13f61b3e18d931b08164f0a2cec18509c247842658131008618fc3928527037a072438d86cf14962efc18d83770b391b3e31f87250e42149c0e281bd03921c6c2098a5506ee4e0c58c850d062628bc655847585964242209c8bf0d9d08962bd8224878f11a45dd4015830a1bd43a9918b03a2109425c894d0086196c36393870f2e108c1e391590a26478400a8185231607442098424802b0f4423a80150c0a0a8a37ac51323c2061409880430c7e1c8429381c5037a1c6c292893f127a2edc5cb84e30eb2214c8718a4d13a22ab423488bf17862f14a0491908d9f2efc5e88b9f06361a5a0c2c043158a061428985198d9e15ec298852f03a21d649218518830b010c0c2871b037a071429185270e4204c45dc90c3173218fc28e851f17962abc45f8a4e830b149c098852321862e64021863f0e4206f438d92cb0a5e293c55787590eba1d4c5e48bc7030a2f2a367c7530a2a14ba28cc4ff0e5614ba212c51520ed05b628c842482d305b40b44697821613749a54559913e1ba2281c2cf06bd07868d186ea82634a9c09841cd8af619720c2c31b06ee078492c901c826304c43a981cd0d020614412804283c3010c31f8725037a1c6c3088696839b04c43af81e10626140c39387210a4607140e687590ea62fb45d68a65062a2dc48489319268e0a94111822d17222d1c1b583450ffa1f7414141e182620784281c5230a4a1d645f241e18262148c3ac8a65175a061409880430eb21d4c0f087630cb910a60fe853083c304c43ac85230eba2fa43a98bed030a010c26585290dea197423493810af615d44f3935315850616098872d008618fc29185550a96156431881850eb21d743a9875f03c2132c28186f508522fb45f48a65175a11a466589e727024a7c561442983c2010c31f81310c6206143ac87530ebe132c281852308520c4c84886758cea) (ReplayFast.packedGroup 6 0x46fc108820f06ea0de438a8c2511bd05360a491bf0422083c49c814d06ce0dcc4948c2511d105368df8939041623f41898327066a246c469895b03e21d2c80e880d029a13744a348fd8422083c1c1814911fa090c494835b02c600841058013273923f68df8939042208341078f2b1e9e3d54178891b1c16256c18d88d291e71aec35e86bf273122be3a39453228222ca3f5c1f90a3e09263ac8534829346fc108820b11e223fc3a389050292235c0f69141101621ec12482e305ca040c31f838f11ee330447786bf02b24d544794249a28220340f687470626082c193833511da233c47e84df029905268df88ff120a23c43a3820b02920c4c1d5880d064e0cd447688cf11fa07c40a684dd11e5052673c88ef237e23fc48288f10e8e22bc1c182110416083410782e305ca040c46787eb03e230ac1d788ed101a0c5409187991f1a3b8c7998f5502920a9c1248e9d805650f273cc211041e3092482c8f10422083c482837706b6058c46b4e2785f62162712c2110416062c377810323b1382e108820d065e30aa482c90511e125063a289409243143449048e38a0e238a63cc211041a083c1ae835b0e664cda559cf2b1d8e099479c4959848623f24a6c211041a0cac18583090e5a074c1dc4941956646ba48bc8dd011622ea48ac51323c1209e41382e292270844106811f05f223b4488c3270611243e3a3947e921b1d448c84909917a22ec1b488b290eb4f4c43a913c920b0dac47749039206239c4ac894d129d240e3a6890311d2255c0ad905c9207173c46b894d11ed240648088d706d223ba480c36706e62372475c1f327b51c56478893906de24721c1c7150705236e4a088e311e624b44a3808b12992346289842a8e2b1c5445bd3851fea004c2a683d08e370daca294715818e181c38d46f182164aaa1c1c6f10706456415186f118f2153400985e907a24f12378c91711b6244466089030d7e0e0c37887150a3605944828747120223441d7880b10f6202463c88eb072e082c2a68557041e46140fc8e25254e244c2f681ad116e24242e78e1305a6214c29385f11dda4bb448a48db922e236c283890c91b7245c1c189051202234438a88eb1b76173c4874715922e1bc41c188db072633044758383120a24043a3891102b6142c61988b711a2156c010820b041e243424091410e2a36ec408880b04d609c43d4887b1daa061c24a838e98f3234437883831c4e31e47058cc1072531e6009801f18f2389e29080a5116e23447058e25a30a4a9c4898467121123461c1890503e22342705c91712220e0c4828089120223ac70585cf122646144a688da9c170e0c48287470112240452788db1b5f02947004ce5a30a17b2378c383120a36bc46d81ed19ca171c48088eb0de20a8c45b808b0bd2245c3a38a4f1222119495389088de30e0c4828daf11b607b467285c7120215342ab86f122b2245c2f68dbb23de144c4884daf99ca15342ab8daf0a424a126d7c3831c0133961c18ce51b5e38068c282a29b5f3394480820b041e23ac0528e3c99cb083c105890111d638f4044801f0026236c054871519c9366e15080a88e2b24041c189050e8e253438a490fa30a244a38ac91119821c54481490191d60e0c482836706ea240c3e689168cbf1b1c386438f8a1630da1c1c8eb071e197c1c1890111a20e3c48a83191c0207de108820b0a9a155c107833105c60a7c7718f5503ee09942f68fa6871f0e0c4808e010422007c10680130eb60cdc14e88b7071e4a7446d80a90116381471382f11c410e3e14e88b7041a0a7c4898383120208442a6801f0aae004c1c7838d28ea245c2f688db0152173c0458e0b05e238921c7c20b053e244c14e83370a9a007c2ab820f00260e34a3a89170bda02a41c7465f922a0e0c48088d1071a0e2c48b8d9b11b50e0e1958211041a2ab44878c2b06160c2432f872d0e72074c0ef83b907060e3448b4383922a38046d7838312061afc3a1829f122639e470988ea9cf32344292838312060e6444c8893107e216499a85f107a6117c4844e138e8a173c3744e0186620d941c189030422082c17282e303ee245c1b888db28ea1faa0fbc1f7104d36be6d788db0c7e0844105838b1c0136be31f8211041636bc48b838d1c030cc41724daf82e636bc31f82110416209c19982e897f31d145fc4daf922a190448643838422083c1c188db07020d6c0e8835d0e560ee4468820d03b21ccc18889010f9a245c19989151b374dfc4864cc182de3302672d159122d1f36108820f0712443238ac1ed06d20ebc40487f910221ea40ac80cb22b2245c35f81610de241748b1911704d64af4037802f0f991bc68ac89170a1a2432377c6f10e2a1bba66fc32528dd1a6612185f3219618520a6c66702461e643f78887029a0bfc34c810323b51b060ae86c1068e09dc3ea87fc99af12dc6644cd386be0d6c667c5c1251d332e35086a70e7d30163378598980339e47a28c0118090fc67f883fb08120fc46cd4cc3893a121c80044838932125c24190069983084410786d306c532fe0f681eb117932f665e8d8907f23f4a65ec3ef07da36520d5c857035532ee9f88d8499731d5c3584cb78e9e4f422a2d4030a891fd63fa87b8996310147bb43c58eb61d5c15143c387860f147fa4cab872e056c84a4ca3870e07d405290f6994319cc1874c9d815a)) (q (ReplayFast.packedGroup 6 0x188a710c24327ca45b2708c64102163482661c51b02ca330a702c05b257d36be28594409b37057c0d64ce58e564632661c1f5214532fe06280229953039423943018e96026418b866706012cce39c872f0d61193e1018b328b1f163ca3143c38786193a365c3c30d9505a61e1816882bf0f0c0af4c9d878651e264ac3c328f531e61e1940898d30f0c9e64c25878648da5fcc3c322e92f061e193e8961f0f0c9d84ab387864aa2551c3c323c92a3e1e191d494c30f0c85a4a03878643ca4d6c3c32215256e1e190bc92b30f0c85c4955878641924a6c3c320cd008e1e180228abb0f0c2ae49478b3e47b249ad15d0ddd24ae391869483f7144c0fd4927a48e34e2490c0e30c4232a248fc1f1219d2476105820f161d24660ee873e922f07cc1d8471b8e8e1c6a1c7c377071d242624c8cc2920b017455147fd85121ff2382c3290e0913ce31b84f2920703ec4d6472580622552159c5730e4904c63ad8130825f04bc159478189c21e02480c389285d23f603f91b091eb0f0c13d83831e7523b6017942891c315c492048cf86e22a3a466c3a71405209e0f491288ffb16f49d445d18e864c4a244c31b260509f6250848883ef16445304161862a4baa04cc74b013105360ae919e829305342908148829b05248ac8161070609ec0a681f703770cc4151414d829a007c00988d7015206ea0b0c211041e0524886814d237e240446f414d82c208441078149221a0e0c13d820b003e004c0a6827d116a24240548e3d0ab717a4151427da2b205220a6c3a7053a0584108820f029244341c1801f002622d445d80a9029905868df855b019608441078149221a082c00f801304fa02a42e8816111dd174647085d10ab6209c0ad8523070607ac0568211041e0524886839d119a1dcc0e787fd10121f7c3ff88ed28a60ea4859871905e22252466c211041a233c4768aad1199238613e88f511c1233e09188ce91c30524108820f221a238449148f58ba2209c13e814911ee23862f48714904f032c00f80130152209a466c8f5024a233a413c1eb070602b4105820f011637d48db47fd870602b41ce8211041a1dcc0e788090fbe514c1d487190e960c4c1408c2b12b2249a38ac75322e109f61c180cb04f917460658211041e0524886891d0706007c00980a911e20536121814c8ab746fc2ad836906da23c22adc211041e052488691bf12022472277c38304fb09ec15141f78416084441341bb8292082c10781618bd238f20a6c211041a083c1b68f2b1e9e384404588bd129a22e417881f6829346fc0a481610026007c27780a90e2a05341c1820f0376090c708827d11be022c45e427d8706090c45788090fb21fe48b091c122da239495388e0837713bc0dd827d0ab605320b0c4ef0376141413e814d02920e0c8f781610486156e49088dc82c315342ab81490bda13bc13e8715029a46fc1078f6b0b9e2494473893502c246f48a044ef8a9a155c6728149070646fc38a827b0416083c6d78e3c837709f40a68149037613bc2ad85cf230a24922adc1bb0e2a15342ab851f19ca3faa277c1bb0e2a05241c1820f04863d9c2778f6b08723d841fe8f6889df083c1058715070605241218ecf04223d3c0b9814d0ab600846fa85d1034a3a04071843b25863d84a0b8f62837709f438a814d029246fc1c1820b003e083c00984ef11be237412186bf0376239c3fe8d9b1be91ff635f8747178232548b144ef89de09f438a814d029246fc1c188cd123a090c0ac916d0ffe1ff43fc87a90fba224ca418bf9117a24d487488fc919b13bc38a814d02920e0c10591411012202c3ec87f90fa245b4466890304ca144c77a490382920e0c0a6914110121f6440587d10ff245b4466887b10221ea413e8715120a240c48b8e24920b1c540a6814904163bd41318e2492071c540a4820b0a9a155c10782a10bda38f421d93f2919b13bc13e871502920e0c2a68557041e3d9c8b0891f119a3dac13b85ed21d2245a466c27d029a0524105801f041e004c2e78df5124a02a421a8c6889df46fc0a4814d0e2a09f4466838311be239446e86bd048647040ae81bb0ffe1ff43fc88e7100e1f7440484ef22c222bc2088c6911c1233613e8715029a05248df83830416083c466893312461d1c121939527d609c476748cd84fa1c540a68149237e0e0c35e815b119a2474121916d0ffe1ff43fc87a9100e1f74449948309de2fe445e8411126a31a447ed161125523360ad8715029a0524105820f0e8e07b482e942b1b7509f64828211041e0d74395827d0a0a44ba13ec211041e0d6c0b188fd0112241413e814d0e8e05541ae86bb19821c5482e88cd0542240a466d16303e2233247ec8fd120b052413e814d0e8e0844107835b03a20d7439586bb02c61c54105801f002602a44578df5101621ec84386ec84fb0844107835b02aa058c63c8cc10e2a05340a491bf07060e7400f820d002624cc48c88df0a46142c13e88bd015232fc0458c9d1c0a0be4710427da37e0844107835b02c6237c0a68cc11266142c2918c7912320d7435d87150292082c10688fd120a2acc38a814d029246fc107827d1ed6173c150893484fb46fc1c18715029a05241ce821104fa0a8449a87450b9e1bb47c88e2711252416108820f06b607441ae872b230d23f638a8149041615342ab820f250a38f238ac14d0292) (ReplayFast.packedGroup 6 0x6840cb81e4927324e41ba8373157925261ba8bac92732e9c1bc8aa0926f25ec1bc89cc92670394670492d9fb610146c54929897e0f8a492cc230d6a15d464e492381e6008a48ec0d901ae079248dc9590e11246698282e889ff05a427f4913805e1e443c192d4848b091410a47e18fc228d44a94911973a0c545b048ff8ae24a5247cc77b012d190e018864311e523de2dc934891e700c4929481d84e22072261c671098523c613885a91761238e47188f11c9e098c7bc48f184ca09c470a48ef8b7e10aa27cc4f9123123a637285d88d971b2c28043d981ca05f401783d90f1a04522cec02f0b3a494a473c26f11cb09b472d48e39bf23c241358ed291bf099477248dd82d6059c01144c18982464a46dcaa301b5235e84780fe91a746bc89a90a89197143445a46ef8c82143437748c991ea0a52463c2851515231698c847e9187063c0f248bd917a230c75884a31d31230e245848d1d4522f69ef8ebc870b1b241c2870c865f28a41979090917717ec22e8ed926ad22e626e9152865b19cc19648b78ada085a45ac74326b522ce76c9194916338141f240938012000c04948af841a1bcc37d85e3220a1572357c75909c21aba456c02901a23c320bac0e102ea0452420d22f24e120768508031245d206631482ae902f25242ae47df8c3e315a3e6c06904b51f1e00e825c8ee7038c08943d9903e20b41ec4553a116205c3f180e30c424b4c2b7908b0aa6206418c8c768edf099434b472784da06f238fc5712819156e1f18c048aa7422c01b881c8a0748842b99157265913be1cb80af121e07cc8464475a572456a1d4c54707c90bde84289f706d627e2179c2d508e906fe44e8807113220fc0df42ad8c32331a153ce6704c63e2a100c5e10bce15720f0c5e30bd632720e5c2dd0a05057632c86510ab905360cf85dc823f18842b486e10b56192c43b87c90fc62b1200dc14113a1004e0a483650706006c0a688cb071a1f341c888bd117622cc45a81ed02b2004c3ff881121a2456a009c383023e02c4059814d0292006c465839111661f3445d8159116a090c1c688bd03da007c00980a9115a0d94108820b0402083410787a9108205740e582ad03c20a9c07688b9155a382c46188b123ba2322156c14d0036232c0a488b5071a0e0c3e688bb048609ec108820b041e3b2c15182710bd23d4a0f0c201029a006c4658149116a0e44459820f041608441b288ad003e004c054838d117a07b41c187cd1176090c0ac811f016602c40ae81cb011a1dbc3f487c70ec21edc10681e105e6086c29e82ad05ee3bb41788f2e85ef05340a4801b11960e341c1827b0ab50bce0a681490036232c1c688b507061f3445d824304f6082c107855b1db90786105820d041e171c1388ec5123a0bc41ca822a839737c47068183020600d4071943b0ec2386c3db93f682bb053400d88cb0f9a22ec0a488b506ca0e444598383071a22f40f68313075220243fc91c1118a047c05588b704f64184151411f829a052400d88cb071a22d41c888b30f9a22ec0ac8383048622f40f68365073a072c08f8313064e0ea445888b91012048c3ec81cf0e4e0a0208fc14d0292006c465839111661f3445d8159071a22d40e58383048622f40f6839d04220834107811f117205747938c871e9a0bdc0e7415d87060e74106820f02ba073c17c82f31e510576106820f18da0bc4644411f829a052400d88cb072222cc3e688bb02b20e3445a81cb117a07b41c1839d0422083455683091186047c29281ce829b05340a4838d070622dc13d82a30bf624320a6c01b029205340f981eb12720e2c474414d803605240a6892919820e1c1c0895711d2056c47f808b127205241b281e110221ea40ae41e182920d94105820d07520c4c11f415d8312142446d414d803623fc0a4814d02b20574474895707164b34277414d870602b40e5801507060e74108820d039e047c0a689111235072e1c1824302920d943ef87ff030f0a0438f915a829b048c469401b803605341c1827b0546053446388b50b9e1d141c185f302920d941c088bb127e072a0a6c29f117a1d1c45b814906ca4614953875d116622bc462880b0d7a142c43d8ec68037052400d838b053e22dc0a48383127e0e04198814d0e8a23e4473892503d6022c8b691a114b105360a692a70aa505361c180ad02920d941ce85230d7a053447c88d711de17cc0f5815b03c242cc0c387d90ee6244c44a418782920d94108820b0f42061a0f0c14906ca084410587ff0ff21ea40c3c893030e43b408181e0829b0e0c0a68daf02b6173ca418925269a1e820a6c14906ca0e0c473814d11b9154e0a483650706253c49188f70be6173c0e5401b803613ba0f0c63f05d1006e30588b7089605241b29185254e006c47888d711ee07cc3a383af189e142c35e88111016458c403887b227241ac75c401ba54e46142fd814906ca006c2a988e311e6237c49981eb0116056c28594830f42210c89c84111c4e24dc3a181e10c8224b2471c1490dae0e4c3ae83650422083c0f98747075e202c43d88e311ca3b3c6198ec702aa1aec1b14ec79d8e1bb2767c6d702920d9428688da91c707cc3a3814906ca1d747638dbb1b5e238a763c5c720e53ae69259069213d3a0636392fe8d6719c43594e7984d63c92713c75908ba11640ea853709c20f9a712c69720d2))) (q (q (ReplayFast.packedGroup 6 0xefc60e4c338a4632aa267c4cf28e12ec61b98c3296db137463d4b1d84e22ec2547d371151d2be68658afe893b2c7457c41a1a42a2a2c8e581a10881125e24b849c893f3a6c24f8b6c9d37402480784a71d3523464688444893b127475e490385d2240c1765007861a4dc44aa4fa19f4208341844ee3891e3b8c80350e786120c3c1088676a1a70c6c18b8a369fc70ae41ae4fd9a4a645ec84f4aa382922a8a1d6c1ed0e8e0eb26c8cfe31b220fe47ec48918e8e49644484f4186aa0baa769cf411da6444c45e48399072297a868d37f15b919e633c873e9417282c50650cf85d20e2415e50b9a172283284ed09d1629432e5408377164d2bce1b48af2917307a445c4a0b94360dac5054b1d94f60ddc58e50bd8232046c01150b994360ddc4f850b5a3d6029442b50a39b22102c7f14fcf895212547e743ab8e960eaa84eca1902162a02420c03110813f9e0af8fe689572be45068af714ea2bec0f4810b08da12aa84cc5f70bf205745995095a3ce11fc7a9508d82524412843c58f1e51421630d9073258941f642b844715160d8a83dc2631a990f6624783d89883488c620482f82be20ba837c2b106b541a6a02895304c24f521abc35701f60af2645c5750cb9318e2ba90609883318c62082631915419e052906590ae3c9a831cf1b04c63e0a634cc69278d0fa684e91b9002e0fa2830d4850cb9417e01b8de0a0b341bc8fd5051a80a09a49ea4e3d9c7a09bc71e82651ed11d463a8861b0e6a506a7c0cf811a75412e01591e89bfb068c6fe50418e621cf430d50339d0a3e242538f82a01b254c800c26527a93fc67f8840b07fe3eba7c0cf811ab93fde7fb840b1c793fde132826f263d3fce39692649fe335dc1fe8d829fd70e4c15883629e5f09941388e189dbb3b7469282691a553b76132826f1a9938f6a218eda9c7306541a583929bfb0b2479748259c7a2094133826d1db9239e6fe88e71c713f9e46e83929fcb151c2a8865c9a5f102c6974fcd87e60fd469c4db59f9a40942058db49f9b0fcc1fa8dda803700a400d4f8184c2365a31dc63b1f013f161c982bf1ea53eee98c84e2970734bc1328d50953b170412c4a9397062a74549836f15513ece2e0873e91cb3f944728f169f5b33c469482711b093ea61388f149f4737fc1358eda9253381449481e49ddb255ca4894649d9b38fc658826b1c4d383e1638f5299f734d41388cfa9be73bb46f9826b1d9937ce6f982651c1d22c679c8fa30742163c7d1834f11612a761b3837515393e9e17b8a0497070dcc1bc836d17053e8e12c82570a9e4e3a7d0c67706190cfe091833f23a53e46020945e9f1b4e7c1c945b58b6a1b527c5c08525c93de62538da29ec73d8c1c94f71810a097234ec7490d3915ce2b7857327ea3c92767c3630d9a2d8275ec49f1d792d9618c8b64822f050408b4ec385620e4a66ac2bf05a604020dac3a10e7e06d476746299d86414482090330c523e82590d27d24be4812314c0e319aa18a45904f6ba13224c27b3cf8918aa40c27b1c2bf06c53d765db85ec9eab44643588673046d3ce62e08f389ea71b4c97e4f4f9cb616e49ab81e482cf0b1c1b1816b02ce2f027a6c16703ca03dc1b145578aae15342f64f458bba01fc1c382569e7742446644f3986a20962799c63321f53cbe1b183929e57108422e4e5d9cb21a3c72e432d8eb60cb2794ce0507cd3c9e0fa81ac9e3b1ccc1a683109e3344147b64c83990607549ab854f1ed93c3633b873e9e131ccc1a6830c86530ca40ae86b09c7f38fca12840527ad3bee70283e29deb37448068405208d3b963398329196d38fe71f8e4507f233d2771c4a511793b4e45e84a91e8126ae4e18969062a26aa767c6cd0ab919e68bb86790ab93b2e3a18dae973b2e745da4b618da215720a2cb611a3e05146e84b85a3a22e12750cebf1d42101468f4ec7892612a472b493b8c6624ea6f7cde51bde12446f34e2d9c5a1a347184ec5869e06541c94eb99746296c18a8b669d6f3adc25284a71f653ade7d684a91f893a362518e8c9d6312a42539008893f127c250849b20253a8e2c783e49d2f3a5c74f8d1d07de3a9274bce97080a0fb46894e979a220fe474b4e999d1a3f1424a8fba8cef19ec33b855c9ccf376c6ad82651a7105a60b48500938f09742aa82bc8b7f16fc39f49c5a28e417c8d746a982ba0ba2351c6a30d521cfa378c9c70de2271272dc34f010a49e237fc27b07060e9437f85e30bd618cc2ae46a58d4a1ab439f4e4f86f22922260c05b09812dfe552836d16fd321e6438e4f1fde1a447f14e4f8d1e1a4c7f34115a2360452721c94d2591389e9888ff71b4e0fb46da4cb19df6389c6588d509c4f0fb41f78d5a9c3712dc1f14e159c3638546ca4e1b9c2a0fd47ed4e1587e6102c6c54e0d9f4a102c6ba4df18eae057465ecc9d0d6124b665e892d1f99331e72c939b1c85330622e8c89a91a3fd2643cfa91f4a1a347d149b5936a0dbc4e64c77897219fa636c9af062a2722385c70b0e6632da62bc07f19a6095a611c07d01512eb625f8138973b48cc5af49498af249ca49bc949126d2d860a381411d6d2ab611181290c6a0c145db855c94b3088c09481e512aa3db2385c6570e9e1c2a40bc1490442205a51acd3b08163c824e8c1db03aa06ba4abc7330e561ac24a9c9531a5a102c780495387fa253e1ff8d38832f) (ReplayFast.packedGroup 6 0x18de1ae835b0c6e4c726f7c2c311ae20e2650c47b22aa41e239dc7330e721cec33c4c05891a3ffa46bc8d724751f1ea1891111d5e124474f43558b820d543e389fa968737bc7638e411c91193647380170032193254ec6910d263992532d23b0da603fa4d6c29b251d1b568ce8c308d6f176429bd0ab116d12ae94887ba87d3004497142f7a6ae3daa0e0c6710d6d06d60e08ff30eba0a8400985e70bc232f47c081c11fe6179c15080130eba178465e85e9036a0e8c6158ca10c62074c10089ad0a6a30142c789511fc506d67f981c1230a179c2f082a1002624942708ff10bd232743ae8cbd07d208fc30b853705c20a6c31f82cf0daa06d429a844303a22a2c1ad940515260bdc1ac806514ca3f8453a41b5a30a17a414d84e109960a8400985e70bc2327428285130a5650140da90b906b201945328b0115f61af42554a659afe0c5499741b58c2e2a4c13383a127aa06d415646d5a30a17a415086d48faf35fc53a46d5a2a61f5c85c86d506b11f5e49b855b0dab019485b455b8ab62a744fc455b86e6393a29bc2a10026529c92e8df12942156a1f4c5e9073e43648f082ad0a2618b41c086d483833fcc30b823f0af2084c14d829f0b8e3fc43ae82a1002646142f485e10a6e25842b588cd233e0b741638ff5011645cc16d839304f20e843eb87a90f1629941f48f53038214145a14a658ad623348b98961011609e43eb878b0f520e8400986790da60704282852f096e299229bd3190cee0c3c0e98536a33f15ac46691732809006e347856300352d3e18c8b4e94cb25842b588cd011607ac13c87d70faa1ea43c5880f0382141441c919f121e44843a58be0838307ac0c581890382056c06a8675028229928c6c3e71e52005c0b84cc7998e463467f840119e94636201840d1c893fce8d0875d088a41cc7f99041231a16ec00b88d0968f0f8c5a386b6a3431d741509041231a005c11f9185294d467e5508ba10a162e9a4ecc97d13b2142c4ef519d9812303229bc4e30a6d465e5b48315174913de25c84f6a327389c65882650d3d2eb65d686b0a133426430d4f8185ba08fa75bca1b26ce2c026bfc9f1062a29c21acc35912bd15663a38558975b0b3c11f4a9d86ea28121accd7f131506d63ab82a100262a742e081b506b2096c88e8c05002e00745d681e49d233b747c040c5826a0312746c4b7276530262d58c08818b03149dc4e8b9d6e3a2c7468e909f67489c7d992a2a323022c466c8cd151227e418c8aa6a31b33947fa90731d4545eea168fc6a2eb16ac1328c14a2e70de41b98b9c87d3186479c858f07d1059e0b38392a2af0a6c54549b5936a0dd44e68367137d1a564418694a2a738dc71d840519e528e68ab8a4906de28e2867d0cf05d942be2b690ae9f4f16ac60a4a3da8d2130a17bc2f71f4e29241b48a3c8feb00648a9432386461fd410d5171898e13328b7c1fd284d164ea46859288c3130423051639c4e09bc496515d8af6490a788c5ab16393b561db8f390e7d37ee76a8dfb04d63c4212ac255052913e627c81e49ecb19dc1874593a6320f849648593061d3c5e303915c8553038c1544da19e2e373c1fe8da09e2f102c1ff900a9daf0c2c26083088c773b5c31d826f04ca3d9276bced71e2d407e823901f1ba1457e2058d34a2bb031c14a515ba93a11128abc37506ce28f233fc73f0b1e19fa8a9c01702e2415a76fc00d296139e633b830a9c07380c73c8edea0b7173c53648c5918a48ea078cc85250603c4077891d23351fc61db83b51e721fc49c6905b0e7e0c1c7b5514da5f20af2326c1711c09191e04084408a7b193429e8646a28f173c3a28dae9c5b38b471a513580fe3bce14493a49daf3b5c1348ef2a253360436f8d84a2372acc22c4497892e127a88cc26d1cc53ea672c8fa9208d43f677c8fec9d37112422284f511dd30be7228f0104e2405255ec5551d35241e80887711e35211e4838abd108e2e9a473d0fd07cd23964728c2f11cd445e0be8912912319044484907920e2af277ed40f1df944565018294a227173c8d74c2f84e630ba6fac57120a520966fa88249097212c43c510da0a609c4732510b92722c5c882caf706ee29e287ed0dd0b1d1b562f086d505593b8e3ac8ed3887614d2525c38714952dfe9e78b7f276922f610085f90b3120e676988bd094e3b8a2f6c575176e1bcc2f644f989f220e287cc74f0d6143ce289885299574bcc8798caa8b7f4554a4245bb8b7616fa351c5c10b7a1a8a6f2c0391bc943ce97992bb094a413a876c74f19793c361d18f0c8aa712a42a9425f86a6097c15e50e98dca0604a354ec385da3b0c1744f418b8246c47a0825ca0bf00cc82f4de5806200d46f250ad8e6a45647b1508d8dc242b2468c8d10891402624590369fc7144c86e4ebd8ace495a55eca97157a0dac5504eb1996e511274dc54b0bd916de2db84429c872acc22f4caba02e129c80848cf83d2042c28688ce915f144c29490dd18f5149e015821a89df17ac45743bd8a4e13ba00dc495003506fe28381be809f0ef40274c3383da30ca267c1f1099d320e2508eb0851f0a3c6414c99a70a390a0bac02f02e91dbe2b6876e97f31d2c64c49478e92251a3aac67d17f118e63668fe2870b1d541c24201995608021abc63906ad32ae150801298f7088c84644f183d613c2373c7450dcd0fae0f483ea983b)) (q (ReplayFast.packedGroup 6 0x2a7c86081fd062648dc2e58c771162387254fce551bd6399424a8e551c462c84732492183fa215c9e3912f0e562a7c7a7907c8b9715142058f2e808f0a6411e82eb066202740528393008e3d4c3698513229d011e11e8327066a0cc414c823b008e0bac05283930672036406b808909c612b42e58f6b1fea12dc4908437086a20e4588900d17d524860528089194e10fc1598e4f12422c42653c839197e254c2818ca723e6102c5908d9e994f400c5908f9297d7254c28191ee92434f544a985031ffa099471f90148b9712fc7fa404785d6036406b80a3008e4a3c2a483d08b37166c20583f31b61166e81083f51ba915362a6840b1b6d153681383f51bb9011e21d912f0e5602941898f630112028c052843b072610c4895912f0e5e117491b872b1e9a1d0421e8339013a132c1e8854b0a9a4c740118047054224845578ca70b362f6c5f0850b1575166e490859b0b3e172c5ef4aaf85422abc2318cb90a1a14245f54aaf955e2f2c52a8b9f27162ad2557c5070a1a2aba653cca7177e118c5ef49218c52102c69b91451ab118a6802904c8b97329c792840b0b9618a46ae8d711b82347c1df85b11241172e2e586df1b964a1c6b94ca7a1561b7c65350ab946a40bc7c38f9f207a42ac6ed5237a45e48ce26582a11616118c793522f961a2bd453b8c4f160d2c2e5918463161531de42b93c7041e3ce417b87fd11b6153c2aa873f18ee3352263c4c7099a134a793c2a116262bf45728a17164a199c0f88641194904e602d813896f73cbc2068544953f3c9c7b143f7881a0fdc8124a95a6d22bf21b4c36916f62a541b38a9e96f70db41b98b7a8d974cc4a2286caa45b14a46f8427f84fe2c02551ce8111de1c220c9c1a71546064a7b8cf7105292d5e9ab8b571261487e2c783e6a43315b47d148a1872e1d344505029a0523c3c72a87212079482e82a89271b6a15b410c87bf0f0648141b28095221205ec91c4e1d88160fcc70e901aa40b492467f51fb8b3e1a6a85fcb131607118c5814885910a424258bd2291d960b92588cb1715ee2c446278a78a0474c5c80a45738ae642fa7acc20d00ba008a774cf591dd209947e150059e3609947c14ff79bae408c1fc904c9f2b3fdc2058fec9d9715eca4e4ca79d963c8a64fcc9f194d38fe7ca8f3f200a162c9434aed84e634aa1b4caf514ee0da457646f58a8a1bd42028f2e938f0b2c76743539c7e24b2042c08525f20d4c4e34e3f9962099c71f50198e7613222b2c5652032405c2b49014a03315842b19018a3f308fc6648ff4a3e747cc6b783fd1ac547ce20583ff1f2547be80a840b1b4d469e8d3927291c7151437a83ef11c547b634f8cb104c638fa8f5ccc9052a3c5c9d94efb90ae42ec77d51e982f63aa28f2c6e11c4d17b6399872b0bd9476e0be8e8ea3b33cbc8eac54507f2238a865ccc9047d2b2e865837506e62b2a7d1cf251e4215a47914f258ace158c2b08f249ec309cc6ff4f2fa7fe3e8c79793fe9beb086c9fb8df49d97414c1328f889c3b0d0467b4e0b83ca4be412f4ba184ca38720e3c1c701a92a861328f6093872e945d389c317423b2c550498d8026008c70580a8816b02b405a898c819301ec0644c8587d2321233dc98f12ea261c4cb899526fe257a021c67b0085474e95789f8993b500451f43c387863274021517398f608da4bfc50712fd32e65608ab90a0e2b22248cc9d197112162428490a20b03942478ce09ca701049ec4c6d98da25ba705c15f02010ca670583289223394c48850358e96441224bc4cb092d217e42f903484bf021412f45278ae2149a08fc269023d133e18d84ce83831d640e042558e8e51f205fc0bf04a90a3e0ed828e852716f414949238422248a4a2c013054225120d0d1bb034121862b188609ddb480c77643298ce60ca252cc20d14b12ab61088aaca20b13749cb4b8586262e121c2d167070a49ca730d173119924e66c3848d1af90eb658b8a7916222bdc49c850b075924e649c91049ca70c6c9f34de99bd2398424a8e529e3f3c7c6954245806209128e3c2a3237b08c414a51b7a5c2077c8e251ad84763c5c15151ab9de61cfa8d4c51f0365469e2dc937922cd0d561aa873ea34708b4151465f8ea6145432f429385264d5a870c22d26311cee396873a921324248704c258cee30928cfc46908ca019452850a3a33e428a8d0c45908b61cbc83c519f880e10246ca49cf93b6118c4e7503588b2116c02a93a09bf33f346fc4c059d66411424a9034856730141598f050ac63c0227cc4bb097213e28cec1f90a3e06b28a9c66702464c6a795c02301823caa77dd2b51df542de3a9912ea15701e4015927497c738145f143ed87da359265fccbf07fa0ffc6ee507983aa14d281dc17d03023a4a417c11b105d404e01680371a09402634686449b43064c76f447f896e11fa31bc63710710fee1fd8da0997f36a420590168183030465f4fff80aa117a7f9d2f913f50fee20483fb080e36927f1c51301fd3b1e1fe83ff1b7d393ea08840b0f8d39064ac870c9be312dc83c497d957211a44be4c8d82f6397a1aec35d191a0d6a602c2b30ae2159c80b4be389c20f8a242d45d17c5120e241848497c7400c24690168923413c808849120712426a108d9f091a36a2241c4831212128c6024909890640248074637a11e03fc31b448597c6242480984852075) (q (ReplayFast.packedGroup 6 0x25d43ac81f10b9229bc05888d5062635fc1d19493290a195c53c8a8308ca29dc086880901d61f64391889508d2088c53f8c2b20e64a9c15890dd040104363a380b129260ebc38d836514e625443688235065103ae03284d5015a07c41ce81250a4a20344088799107e1e2c0e7814b096612d406a810d07ae01b407588f889af07c426b8665063632921d8c4cf054229fc229865701620cd41d88d7f0ce6496c27a846314ed13d63ac94930746436c8978c4509ea33244738951069a30aa1d8ca7908a629ec26a82a114fe1d340f88125076220343cc883f0c06450a267c45314f617445408a790b9229bc2678a75053e29fc2f98b208ba317444ba82a114fe1d64058833512ae524c337846314ee07f48608ee31fe119be14e87d68c070fd442d45d1866a1d64058846914fe1ac430d85cd8cda19bc10045c9852e29d42e48313063635fc540822d0ce61d645d68c2a8b93114c53d84d5053225d414b8a75024a46cc3cc880d11d60a6c53f44eb88a629ec258c4d114f1114e2298a810162138433887592532075c39f833521dd114e2588a8308a629e2258c4b114fe11a48ac8974896302c4486445388a629d43a581f106360ec4406888709be1a0405886d70c8217445fc91fb081629c453f814f07461d7408183270c364d1c98c8c63072608e41764453853e29fc2348b0c8163114c540873d0e5e17bc46c88d5002a1ff453b85fb0c0e29fc53784690e92167c1ce897503fa477c897915909c6144c2658a790a0a2a0c53e86410d7a49ac37386630cce19842e485cd14e21ecc09b8829256a0554258888b1106201c3ec913718aa0f3405891228963114c540872f0ffa29dc2fd8a7f08d225d453c9159150619048ef84cb0b3e27c434d831b09d5114e39e872f13e21ff453b85fb0c0629fc234897503fa477c55f912f017a45648798453099629ec53c8505150629f422d812508da0f4c79484b102aa20f442290a88ffb119423187fc90b712c423690f314f9070e33286bd08da477441e883f108a216c0e190a896431994292874914ea47842828a79237e0d949228381150629cc32086bf23ee4692275c29d14e9114e30385fb0e5e114c8f0912f0545114e2fd8a7f0a3a2a0c3a2841d14fa1af421685050a46114c3038a6f073a17fc301872f0bde13ac1f8880709c2217453d866b065229c2275ca79085a14741f88a8309c229ec208841d14fa1af42754b11853e29fa586c29d12e91ff653f82a112e917066638fd10ffa09b413385c1081a3b6a262c4c50e7d2c068d891aa95d3378c6f682651bc12b2e6f2905e955f1d1c3764475873202b423a4aa7894a140a299c5170a6513a611c81b4882f16bc2748ca920da105a507c4bf027124865148fff046d236e6e2834119f91ff69e58fd08e272fd42e0cf1f04da41ea27dc79b15d1133676f83e4875333f472f83f91c95011e19a8047099a0b4c0a483a903ea046408d88da8753011c14c829d099a0ea416182d3250646e442b835b1f22501486082a106d22dfa256c0a501e10ea614e8047099a4f1c42b84fb099a011c11e82d305860c9c14c83131dbe215c9e381fd22b243049f08b57104a0d6c26c84ad06d2501470a83a929390da6231836889f70b4c0c944cd814a03c402344c58b82096a1abd28316b506c6589859f1629064e0fa81b10232046c0c942f7929a138a108cc5702c648520d5c43d08761c4209ac43d2839031603f9194808f456402382bf018a02940d540c5808e0afc1988335064e08f406281fd0852477c289872d01fe04d49e384c50422442c17b87fd180210e44724211a78e3bec2668d90826b10ec1fd40c5853208ec0238331066a0c9c11e82bf06260a8406293e1218202dc09a93a70a9e511412d8825141d04d69f080b7278e07f409a91b909c6235c264872d0a6a10e47fa41358996385409a8db504e609bc6fc4135819612b457c859f241503160fe82bf04220c4c06b809d01464be401181351c0a097c062843f087a37bc38940c586ae097c10880a3013a008c27188d7018a13eca028e4f22151c4e885940489f702242658431087613ec89787411242442c5538aaf0e252a9e9178463095924865078f951d2104d65ba813509c506ae0fa81aa8ffb1ff42ad84dd11632b2c5da8379154d1ff657c84dd217112b61508f2716450bde85c8af9093a133c53a90d11601011e8ac8299047a0cc419a8047095a513417b82ea8a034ff428093c88aaf51142bb855724e63b3a280c27122bd0bde1c98857278e07f48ef90c127c21cb4395836305ee153c28093a722e114069d384d2895b0fec06c843b0a61011e14c823d05d60cc419a8327008e12b402284b927c202e405b90c103fa215c9e382a107262484289852918ee0d8c8568e9b0aae008c66a922d1fe912b625684b98a3e4192256c85705d60e4c2568f530da62a2c2898500895b0bac1c993c706260a840fe90c1124210e429484ad194212dc25c87fd23b2283a256c4ad05d60e4c4908529087222c2585c8b5153f1c7450948b1a18207f41758313153e172c63b88b11b6a09c470e8926953f4304507c2a1217e0a849198b0b141e2c3457a939314ed12b61758393124214a421c90c103fa4f1c18982a1095a328425b84b90ffa476454f47fd9e721ff439f4a9fa18248da256c2eb0726248421c852905d60e4c19c84e3095a) (ReplayFast.packedGroup 6 0x2bb625b91fc8043008400c81191b3529de53b93fa95d70e6c3339268827b04f409d907e959f0efc03c9080959712dc2714ac5a452369255dcfe9209e1b848264aad955a05fc0be8e3a955b32347f44aa1805e00a401b8cf491e72d0c0bd8fcf1d2909f6479827d094e123c81b4a9b83da3202541c49f1906125c2529044950310f421c81b31fc2018253fc3ff1c892486a03840b124129f63e487e30c422b1253dc9d9130614244f4464b8ad2128c36f864a94ef29dc1378aa094ef3b441348ef0873f4e341cf4a6f99da2bb469d494ba2c2252c13b42838be60a0a424c55d12b22edc3874003800608623efd20d000e412a243c4872815007e00f87de8f2b076c42441d783ae1e5203ac50900e929860fe8ee29497075c5304a0b8ea63a021ebc73907ad097e1e58aca81f703ec12f46018b72447205fc601017d230e0cc81d7118513de27b8f32873f0e7c76a48af82c6292a19fc319067d20f62b1900881e3075c078455b8ab642e2352c27321d10f0e28e88ae85ef299c51985b9041e17ac35288810de60bdc50590d9052e20f217bc7530d560f0c17b4a0b94ce28cc151828909c61d4c2f592230b72083c53786788e7707a40f581ed12c91a9628e85eb14ce488c2dc820f14de1cec8768a0b0d491cee53385eb0b72083c53b873b09c5249e4938fcd1a5d29e653c8fb507ea360a53cc3f3081635e2505c2890b7246ec5054a77946614748f0875314de0a8c91182890e7d29be28e8a6e94eb37a453a88dd091e395a53ac48d094e379a539c48d1a2d29c67378a711cea123c7894a71891a129c7364a6f8d9227c6a3b90f513e249e2533ca4124e615dc1fd4a33853228ca51cd477286528ce8dd85b926ae4f82505c25b151627c6007946090534d0486c474f8e9e0f0c87646098e8a20a2133cdff1db6099ca1a45b38b6618221d8c3b11dd50f061c583c092eb2f0c1e849219a3a0ff46884917804a02a482a49058812101c6c148f984ca3d7a479c27d1809208e14288f68ffb315441187fc91d7139c71248dd9a42102c76048d99f26405c96c8e9e91ab413c732817d1d8123067c48e6504c63c8a02fc05f11b9222e2498502908f076c0ea81ac8c634244556931887cf06cc030432f8aea01742cb83e7097a0f94567820d0d4e2edc2ae862d0c6245dc303832e905f332478b945723d5077664281dd17510b5e4da899683bb0b5c16d90d903b917f64458a6683bb0774700413382660c2217bd0d9054507760c782cd05b60b8416b803b03ba004c0cc81d7192a43941af81190046415c0d282f716660a5487a94770bf91cde5b58315174d17f6914844085ef004c0eb818f033200ec0ee8c9505ee0792160ca39141507760098c9500fe077439a82c083bb01fc0098c9503ba0b0611c829483bb01fc00b819903ae063c0098c9503ca0b3416b82e10e721cbc14685fd28de0c2c4178221097618f425941d7858210fc1608c6503ae237c0ee8b7d05b6323c46a873707420e8c1cf925111822a4c16b8847193e480c2b548c18582237c0ee8b7d05b623544758cb485831cc446041d78e62075c0d2853483bb0774109808911be0b04647873103ae489c29a8435244241a43db8cd127aa3b1c8f987c924d9077646c873703ba0e7c9138dfd22b2481a475c8df191e069446a83a1073e08f490183ff185a304c54d8c1091cf0b4c11f48df8e62075c76948d9854247fc0eb8731230d2356170812904460b6411f4893a402338a445cbed06322dca22dc4590526116a441c285047d06d611f92290369216e9808444909307640ee8f6a89eb4be48a684f506064eb2422c56f0c9520f616291a68ffb00c41318c728d3316ac8528cae8d0f00542e787490be60dbc35f87fd0d0e1a62414c5f30b9e2fea3fec6bf0e9247dc43788930c2a1a3c37447df8aba280c05f47d78c3e4a4a3e5c657066a43e23d9c12503d2142403a810b10911e560d280f086e315b4131803106e21eec10c453b84da00c4226807114661dec3c1881f0f7e0f3429d82188ecb10e41fd471b9992470c4904717803a003c12888c88dcf15ec945469782f60182088c49b02fe04421c2c38505451a4e0d291e08cdf23cc3c187bf23e119a600281bc8c07165c02e890507cd13a611e84e88ba3420c08845c9a1422c743dc853f18fd0dc603787cb0efe2194878809706e21a5a292c5251bba36a42008dd28a4b149420184052091149680b840d201d13d60118233057903560f980d489d73d5c46f8fb689af195c271422f845e0a8a267c2a3096b0a2c11f44b384160a8c11c9114896308bc11f446192ae1c22229c5932399092e018824b24dd091e2b8824704350f5e0ef846087ab2aec5f0914717b50f061c081708763098c7ad432995d61a4c3488f22822b1cbc086c1db02c63dc2075c3c10fbd02c638891b128d901d60ad90c480c301844f840638c42038c08a406180c625d414e806080c701842348b1080c3133c31f845314f604940588a7509ae2a041d8897501d6018427591b30f2a1e6441d880d096a0f5448b83d314ee1d1c22f8a8303aa462a030c0eb0b9229bc2298a7b099e18fc26b8a81076225d405681f1073a049429288d911aa1c5c39186690cd6245c406881110121e640e787d9112a0a0403a84b103e20494959914301c201840318765236903ae2298a7b099e18fc26b8a810762)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf9440b84c8860309f460288dd091a3aaa08ec521079e17ac28e857b0e220b243a98e810a96441c38486c906ca2bc42bf85490a8e4d0c8ac8c8505a61184941811d1dbe097480380ef0b9613642b586b909c613241f28447210a0a8ca2c827b04460c0449c840b1dd63d6c7e388891c6124e649c8d8086032b840d88b1506022bda5b0ce871f0a123c7be4b5b91de111a5acc4bd09c521263818aae804b00944244b57804a45325a8c02526c113d601284f4925f00944974b21804a2f8a3f8c0250fe112b601284ac960300945804193804a064a586c025243d2bce0128b56810b00940424acf804a3282557c02518c52a4e0128e0a86ab00941aa44f9804a13e252fc0251b41294e0128df0947b00947f944f7804a13da326c0250c9928c6012918c832f00940cb467f804a19fa3fac0250fe927ee01292f8938f00947ae45ed804a17b2351c0250d4526c601290968b7700942dd45bf804a16fa33cc0250cf1256e0129060927b00948434929804a24a249dc0251d4524c60128f18925b009482b491d804a2472277c02509dd242e0128e048b1f00942c742ad804a0ab246fc0251995224e0128bae902f009452f473f804a24c2328c02513f518d60129484898700947b643c5804a18d2107c02512b5079601290708343009439f40fb804a079206dc02512750286242840b1211017e03f881700be220c11f82570142036c0d0928f0a9e03c40e580fb05c5068640b805f110601fc12b928f0a9e152411f80a101b64a2c11b8059051e0682050d28f0a9e01fc12b8ccf1de60d3c1c083870396524c38283c503a6077c05041cb804a08dc7b680d924b9017e11c82cf007a0b740e584c300fe083c14c80d704ae2d6c0ec805e8987237c40b8b972711072e40b88df21de224c2748239059e194416e807f09864e24a3a81cb04ba51642a783e1231e28f2261c07f0532035c947825716b646542a7931d09860f8246fc02500fe3bcc40b8ccb0d4e333c14c90e32711224e2be928a8397058c0e5481780fe3f9462d92a304b6220c10f82dd102e058c944487d97b22f7c5d18c4f1571200e62d825c8f5b0b6c8c4438f894a0e3a319c02522aa18ca3d2d28b088d09fe549827e8f3b423c38a90d704ff0184579827e8e7b3fe48f2892c8dfb07a499946d599f6374232cc2a50c7e0b9a318c31b203917d6329865b0ab9176e0f787ac8577004415d90068b3b0ce496b453d84e64332291c03510050bae4e3839285cf0b9c175445ba3862a2c22d44c59d26102c68744af84ca32ba1c7c4a311b90c1e3188a28808f009402340db829219cc4a88bf1136208d432c865116c1028601290570476079406d92151496106c667930700fe153c2a4855514b23db40508303060e334c39f838f0ea624621c7c6fd0eb21972095d141101621ec40888070f5220243a381ed072e148c6dd86bd188644e48a4838f20d600bc1df8071213e187c0728fd910c6207c416924b08e202bc61984af025621643b085f512150f1e9c8890c838f01943ce878b038e46ca1d2c465078d0e862328b948317142c35e815b03da204440587a9100e21ec6218189226e13b455780e50b9e16720a5c1eb03161e943d387990f12071c0a543298c3e1254072923e85270ca45c68ee6825304a45ac8a31062e24f2094d19714b9023e0128293098900960948223004a023c11f4341a96a1ef4436868f094e1b7c29e41e38d1e2372087c7bd10da1f5a047d2291641009611e81e3011e00945908ecb0af60f449458c2d1876003c5ff856704361efc3c1834117fe2c847658c0307420e9412b810f0e7a30321a0cb750681023e59080250af60e841d283d12516003c0478b7504ae0d046288c3d05aa0984620434185aa2c32047c025058a023a087cb2108722dca047cb210af64a2c205802b02522c84765820507420e9462e8c97189a038c10a87b70f7e1e443c1834119ba05f490e810f011e32446358ccc86832c8421c842d19c61c846664025804a30d42058ce6804b078c5298025185a00ac1a08ce311261b542ed82188dab0e841d2827104ca313490a8c908bb7294c3dd88650f7e1e0c59085db0dbe337421d842d189a0cf466643419642488c21e834119224c246264341964210f40688c4c804b078c012834108161b545ff473da43a05f461446d596421b54a2f8c308dab00c41d083a50b8e184413887210daa31ac60d4731a93a152c88043a390fa4aca1a0c8df1641009601281e3980e102c633402596fa2b3c590873d0e62186c2178b2100820d04398873d0c36488c0f1884d00490d0662e840b180500965298025025208141a083a301c6086c3e08b510b16102c61a8c1b181a18841df85b10f692d46590803f025231346168ccd192201341318c1c94a7159c5a843a3981e102c64b4341964200fc008800d02520e841d1923d057a294c15f855106822c341f2804d174e33341fc8cc4974f3074072901a96fb2b3c2e3904096eb2c8401f800f07420e94138826504ae30f2567cb21007e42ec9034a539642010401f8025025208145ff8c53189a30e46238c3d1892158c52985b10c3e2b3a1a0cb210682307a529c0e301ca30fc91e8c488ed30efc03887689223244464e8a5296e742ec8ff4b6b8e764efc8e94b219642483c6164b2187fe323a588c0e3021d2c36109826d188232ca3efc1410fbd) (ReplayFast.packedGroup 6 0x102c7874a7ba07a102c6e448b191622be22dbd445157a16da4ecc7530e0214ba4bfc9d914f614344bf482188ce2efa239c82108e52a16986846516112a0e4b084690fc1294e04e807f00f61812089c02905e20504071811294770fa42ee88c88f1b0d341c9411382261e341cac7c30fc60e548da4a2382b2073c3ff834693c315b4138824a879334342058e8e870b3b641c2403387923e82016c033005a00e4676487f802e2f22410d2fb06362d3a239ca3b170108ce092933c826708cc099418782b2090c0c3438d871a2782001c5710c3e2084273887710fe20b43e0800308e5100e1508a8d14020c5455242bb814e027c15d40c980aa032215dc2bb0045100651184030802376a511d015081a369a501cd0119da09bc67944ab8ada23fc36f84aa8faf050c0a9476d8f7a150c3b6475580564fe2238c03508e2223a0e2c03503890726246848f11b9071647f87bf0f221edc41681c9038a142c844447191fe1ef443687bf0f221edc416857101ca187c0e484712112424c3eb405980aa01622b7c75509c50eee2b783ba8cff368c5eb8d9e8bb712f433f438384f60e0c5014015802a176a4d3c01515d504f600a813c838700540e14475802a11d24cec01520fd256600a93228f5f00543d747b1802a1ec20e7c015039d1ca600a872890bb005442e4859802a216224fc3350e15125e7e186111f810e3e24b849f15060e3c759493d83a245a22e6c3350542004c2e685e1124917362e6843d09d223bc10085971fe923be19a823e8b9b173435082ad8c5a0ab22e6c5cd066a255a2e6c5cd0559214e4cb8065143521460a080e5091e483240bc5750df6178c2c7855c8f4b14a4295893c8e3f4dd446f8bfc8d971c0446f8c8a8d8b068c078411182860442359c4e10eb21aca2fdc75926c916562ca8eb089ff3fb496f8f8680b301641198a9289eb1b7c24c871e89df18fc357412b817a26740958465166d04ae2778b3d053e2cc42fd8ad109ea24340958b4089eb0dd41b984f482572cc459e80bd133a46149538a851676313c285808b025513d65a08521150913be05e8469133911e6011847909fd02f614c8ad1017a13bc1508b3d0e9a288c0f884f5224a202c43d885321e645642828b3b22262d0227ac4ef06ea2d041b98a85017a13bc1b28367165a0cd438586c914662f3205eca23167e137c1508b3d0b3e13bc18d838308c62cdc3628b29064e07f405e8fbf09c64c649a38c69212243049af80a309e91b161508b3d22b22d042318b371446137c2cf84ef03e2269c1bb929f150913be14e8299166104d618990e1025104062b691310431007600e810122b2004c63c890c803b290409a81010d561b9c8b284e3001e004432982d5020200748ac80130a3a1d4c29a81d103a607542778a530d8a178c21790190d962e42362c51d0ea61c545ad870e89df12f425b802520ee163c1ee88ef0bda111a23ec0130546280c93f413582021b9c09a440f851a0a8a09ac10114824594006813508fa1c0c37b9229003a456400993430ea6195c32984d705e608fc63d84ef0b96103c2b5893b14f113be63d91730aba280c2e2447d826a06ac080847d0522003c8b2447d8ea6040437b8c7b0e06007428e86351e6a1e92180d0f5088d04d609a81aba45208fa09ac101003a4564009851d26861d4c151828d046218d44ac84ef0e1d0406914851d003a45649a187530a6a075409a842f0e221c24950838921ea040495883c72895040609a851d085e1c441c490f5254214848ac843106021d4c29a81d120ee0754362845f154601a49418a7107be29d408080d100c2264440e85091fed04d600e949d0ea6147429a81d5003a4564009934308fa06ac09a843d11fa1cd44ac8ce5238d11f628e83010d8a29c41ef8a75088e03442f482f7081648c4819430190a21d4c40b842f0f2e1b14180851d0a5e11f425b801d293a10f457f854d094e0ea257fcab719d521463a98817085e1e5c36283010a3a14bc23e84b7003a52744288aff094e153257fcab71a260fcc68e4ab787ea102c75248518ea6205c2f4842f0f2e1b1418084810a3a14bc23e84b7234218cc13d801d293a0bdc55b885115fe346a428caff1bb236f44288d5895ff0344918903307f23dd255bc7530a3a205c297842f0f2e0c0423e84b72452249a180c01d0601205e00e851d0ea63a049508817060300441e8427d860209f475688dc94e715ac8c88960939f2ba413582711cd1246e40a8df491cf3afc73882711bd51f2e16d88e683c3456400981e10f951b161e3915926861b1421789ce8d8b1d4c28e853503aa0f1c00e915900264d0c388870912360e24362860504ba23f4043844694a741e472146058c0a0a8a4e7c2a31db224e2302c605237924e61d289ce868b42cc1a28159156d0f7e86f88dd14e6346a00ec5eb0a3a1d4c2bd870919ca15fc8ac9343003a468c193823e823b0a8c19391b6803b4d0c2f5851d0af61c443a987090d92148408e836525422bc4740857f079e152c2a4854722b2004c297853519ca132c5b581d103a607543e584e315fe111c52990f5003a01842b583df24fe03fc74c8a751272102c8ed4aff87d24a8c93f90ce94a7111c87a85ca88c32bfc5068afd0f362b721efcae103622c544d38af6820329c453a826304e22d8200ec01d08be294c1ef81011e5500764778017003a)) (q (ReplayFast.packedGroup 6 0x299c8d6471385ce03fc01694111cfe1f1c5a18efd0b1601343934705a74e3fd237ec67909c51aae355895a8d370f7c0688a748ce341a421e86248aaf155c1c9466394e209c453a4661941e03ea32cc60f0db21ca2312c7130816099a2f7ce0f07250fbe47c8fca87db0fbc1f68d6e87df0fbc2028f9686430bc41ca83208aa3048c4ac44db834a39ea0a5c10b09b6052a299c9ed13a626844c08e2113751426986807489e311a423189c112ce0c544d44443906233648f88e9e871b485c92a43339c0609c45d043258ada5062187c579287e3e32148d06f04fd081e0a48e4083df4974221418587c20f8c2a894a4826f15fca4e4075826e2c6c50b812509aa07bc030807522b21d4c28e934313262bf42328b09254e14d458f8b1303a6056c0858509030a0e8c278870516fd07be50b813716361fac591913b08262bf203acb25142e04dc58d806103de2bf454a913b164601d458f92a721e60c3a03ac747142e07a41d78811100e203441f8137163601d458941ef840e2c7c0f78b12840f07ec953830e83df285c09b8b1b0d7a1894032838c82cb146c8964137942e0a4409b875f0a420594270838d16262c9459186410e86136c0f78065040e337c57242078632454a0b2d0c3026f2bf40f882910a422c94589813706d62bbc0b28b23063613743208ca50cce4d44572416596620a4209bc2910a422c943a381f1075e2034405888710f604dc0b2820716461d642998b1f09de30da103c31b116a137454f4165826e0a442908b250e8e07c41d7880b10f6203444384cb09c22c8c18d8b0a826f0a442908b250e8e07c41d788090fb2203444381f911f6141c58f8165254e2cc45848b23063613743208a130d362fe438e86610cc62b942ac81370ac203ec103916115ae02ec187ca8513250a460308291164a0c3c57e832515ca0c5458984db27010c961928b2305222c94030830f15fa4504405887b10121fe440887a916262f1c32c432585222c94030830f15fa4e4c589430f85222c94030832521b20d941c08aef02b20ccc572830f0ffe1ea44138b128667018419290d907022bbc0ac8291164a1afc1b281e906662c8c3598b13053a18fc16f810b104e4dbc4c9935507921e841788719052e1f6444a8ad686670a4459285ef00c10c961488b2500c20c941998ae5164617be9bf8b12871b0a744c9430f97c24242148c2910cae1aba148cb131646018408584dd05222b9418c86fd0f32203454d8be285231d4c591867100c20a441c68afd0bde14241878b1e8bdf4f3c5b642918d9231d499c8901034205ac148430f826e2c8c03087530ce21b1c0d085ef22b2264c19390e1061e2b5c11188950fb220249a18afd06362a6a5f1d34315f91bf618c86fc8ce3018433e867115ca2c8c091831926862bf454d880d0f3222e458946eba1ee0694637465980c22c942868afd0e8e2a540f68aef07261afc62f91c90dd6040c32c4be1854a0ac48e48aee8e0b0c6c18a8b230e0a2b925edc3b505452ea62bc89c6970b29a482d8a1893e327c43478ddb02823afa4f8c8dd0282377a38ac2970255052e045806502951ab638a82d514150d8e8a0930b227101d603a871d011d06ee01f8a6f18460d8a0d2cba9037606940cc84e30d5a14d20ddc09f034605240c781990076253485e80fb123a030c8c281ba860327c41804b7d98b60b9a5b9d1d1170a1ae23abca8b1ca11a5e139869689d348a427445cd8542004c3ab85cd21312a3e92d8a8e967b13a42bf803d07a1120e2418f9104f92bce10d910325b1134659e8ef8846702245b941c5891a0712047c4d10465020e041808e895f15b42574ae984da49ba010c01100411fc614287f084bf097c5be47558e9a2ba201cc0390ea918c60f886308f2b07443ca408583b6021234cc2db05ba2372103c2070d31070e28381c28f672bcc07d462589a21eca20bc625082d064e0c992da89f313e406d4b478eb22d1a042c1d101092f5e0578bba8c570e4c1a682e8855b2ff4645862b0559122e5eb8ebb1d3e122c7574bd7a89e12945f246cb8bda1b2a248c2a10026237c2484bcd88ba1cd489f48d39b7606dc4694bc3830e1e1a44fc641113d2ede9859140976b050c1e44b5180822d425d8c5451be605044e74baf852e08da5d6c3b31f8929be03f93aa9407280c537827104da365a5d3c1f90a3e43da5cac1f303de29125c6c3af224a2ba25c0cf3b18552c9e3ac8c9a89f7265c50d8b2509f62c9a016c02d23c634b40138df696fb37946fb802f1cd5061e3ec87f9030d2dd625690c88c6718cc240489f8e8e227c61b41af83f2147c0d74267a86a099c130826d1c312dce081850502fa0f9a5b0c1d5291d17262b685c896b7052473d807f031e0664491802318ae0a1c0f24b4f883e446a5a0d1d71fdd043e08788fe967f43f459e91191e412cf61378f608fbb05cc12547b184e21dc2140c7b10fba0a022d9c5910b6506760e981df033a2d42420c84124623da259dcf17274d066e4178ff4832306440cd80fa966f2f640ad8bb0966313845cb47ed8072404a01bc037006a1fb2574c74b0e8e2fba4e7c9cf15d239cc1318e86965b29a403289ea9653318447f41ada17a06b227ecc9309f9026e04d89551361072607e935c80e7072481f84a71d5d012602480730c9d2bfe01a826f22d52be6023823e95d709946044ad19a66) (ReplayFast.packedGroup 6 0x340c67680b519e2415421c8cfd0ec633ac253801119fe15c410d87bd10da486c30e90fb07e612dc67b405996b6016411f412585120d52090c6c702d9046e32b8b972532430c0e882ea81d334b41378da681cf0204a534037806e39aa06ac0310b110306060802117ee0e0406a89df131e26e48f085050c121c5206ac469004103060ff8130817b0064518402181ce2e2405e8ba314b6046c3ac80c1157200844ed8075011601940748bdf121e20443c580d481d3195c364838901d1039e0608ab900ea02f45d1837314b6046c19a802113b604ec5ef86570d662f54092806509aa039c48f40bd94b6046c01089db03fe0a5c09580ad00ca02f208dca5b00ea046c01089db0242019401089db1746243c408878b0dae030455c808b01a904ee01089db1746243c408878b0f52030455c808b0dae21f41bc81eb02b2060c06a92a702760ef45dd41218236296c0608ab900ea0de401089db011607ac8df8381052e2e2409581590d7e45b405684750ffe1ea43c581830276229208dcbdf17ba296c08d93431745046e5ef875300ea1d2c08d852f00ea1d2c0608ab906e600844ed945310220c6c04581eb0996071a08dc0c1157200844ed85050a2a2cda060c02108260a8c2908bdf0042276c1d292a717b21af42098ba314b61fac5ee831b289a138c99d90e30e5e01940fc81f3018e470c1ee92f5239603ec5c4815506d64074244880902461fe45b383470482471205ec3350042276c3ad947507722ae403a8365070222945e18b8881670b54023408d864e4c62010c29d0166148405981f5014a023428d8cc3017a01d452d8ba303e225145ef825510121f640908b8927c6008408d8bbb018210745e641218a36328a059c08d00ea296c5d181f1017a09ec55c915917be095440487f922da2e240598a8b0a2644aa059c08d017a01d455c915917be2e8c52d81f104aa20243fc916d171205bc369880d0fde423c7a98feb054a2d9c17f90f317b902360f7915917b22ae40ad8ba300ea0dcc05e8a5b03e20e744a18bdf10fa09541b1850b011a20444048dbb0f521f64135910f22c204143b481210166073a0f7cbd900ea2e8c28f81ef19462e220f7ca5b03e202f41b391c10ff220248ac85fb171903565d1887d01aa4a9c5eb40e98a3a1c32073c1f301960e9c1898eb914b60c6c5ee82a30ce608b415a92e100ea30ac0ef82a505622e241b380e71dca47145ef824106860952073d2e7070502d61d6823d01ce02d416a82b3087e00b416982bf01d20ce441340e9816a039c3838207230a48d2073c0b5040e185c30c82a10026039c19a80e90bbe179437c86fc81d30cd405a8207075a185c30c823d109246641699235057e0ce415989530072086c3db87e3197e47cc96c892081cf526c10340b5840e461405a85e9040d02d610383ad05420a7c5b5823d062607bc08183e31fea254c1fd9405099603c416c827f0ab600b41598cbf066a0b0c19c821b116247cc3db86210f861f8c15782ab000e03a4073839b067e2564055884d099a160c11480b5015a24da1f1c20705362a2c0f783ad0c320a7ca02827f05860d6c21993ba83df0eb40f7820705362a2c291829f0902501413f8637221507be2918207075a186414f86711fea0fec29a81d5109a07bc25b84810e4d07be1d68207054207bc1f145238ce2081c21f83ad0c2e186414f823d04fe3fd44a983fb12420cd419c8aaf09c622c488582b3197e12dc3208b4311e609b42914671875a5012240c2070c2e186419a8aae875b081c2f0857707a2003c5e4949d08721ca421e823d075a19c40308a8108162ab46f584c50302211a1d6c42f040e186421c853503aa21340e981d10bd215dc30b949b0d5617841e8800f17920044a4e82a10e5210f411d829f047a0c4c2e38365246a2eb47b186cd1e3a0cd424086bb112219ec34d83ac9123224446d840b20c6397a448c97f08ca2dac44889c31732141c5cf489191222ad45df8bd114aa40d45e5489191222aac2858bb89123141c448850d1585211e2058eba8ec733ac67c8d03038a33b2394c2070872466238ccce11266038c6b44717896e061232fc071079a105429f84e704523502103c20722b2197c02342078e2e007428e9343040e1c0c8c581d103aa0b1487f8a390ca615d423e4717840e197e2ba8abd066a1972103c2070aee10f400e8439085e4784a1f927326ea511455e8f9107a20034008865f0e0b1faca2690e3269e4b1c42384e30e5a120422e911e8cbf11f48d681db274e3d8c1b082f784fe3852103c3310e0a17ac28e8a412316075417b82070e2e46b449c4207a3160754520851d0a421d4c94182d301e20cd4103865f09c60f743b14717907246b493f8e8d1fe91c4e6558ff91d2e12a42538bd31ff23de474b4705847a0a8c382872f0e6a0a24871871305a60afc91a8f63067205ac44a4705854608ec11e87050e260b4c15f923506721c5c44a4713854609ec11d8719288a08f41598729087e144c7fa9405099a1c4c8854895922e0acc413ccbf12a6248457991f28e533fd41fd9405099a0f8425b87279072442a382c2a304761c64a2281f90a3e1bac51c870505291c6638c81f90a3e08eca2c86eb870e1baa38cc3350e32138ca228ff5097a12dc97a823b054646b4a2c8ed9018e181c38b84330142442ca028e5b16021c7629680fa8e33))) (q (q (ReplayFast.packedGroup 6 0xffc6ca40ed81da3fb4519847481db3bdc6ca802b007615b411f841b050a485419c8481043611343db8f8f04221f8c07680f51fbd12062d18d950056040436b83ff1fa610ec7f486df039e3fba23ad28d077911660f39404889b1344256807f0076248c73d8199031e24b41de438d80762d6a0f7c02b016a3fb40b981a5167e38ec1c681ee882f1394a4c4415810a3e2c17343e39dc2388c1388f9e87b3080467240df840241ca025c04b01be1d821e6c2010542191c94b43c599b21eec43284af27a905a60098169227e49721dece7b034a08fa02ec05d057628a202cc19900b10ee60d280f0875b45941c3800f10050e76271931902510a061ce828087572f0416381328753080467442eb8aea08043818881288a0baa1d2c22d1ec90e864ec85e30e06052437987010df6080405a90b728aa1d3c27186790a6a0e0c0e9862f20310c1e0f3820184021d94a4d4201860e3fd42f3949d0c2e186410083c52452046a100c617053e18642f3949d0bd210f418382a1016a080487183a10e6622f411c823502360d543c68e150ab629e4312835900ca2a021d0c6190c2e179c2f082a1002602d424886fc870b31c41b9d3af080a2f4a1b3c17d094e174447f434799b2085441880311c890d0e488846512c10c1e05a81b51992179c183433f920a1ae2183c597016a185c30c829b060d0cbe5cf8b63062a29520a5c14b1af1079e00e800682db02d40b640078aee3e44914811b0872079c21780b523c24dd4a1f832f000e13f48958ec32475001e7c89229023603fc21c857726ea50fc19791e1085e0a8c76c8007090624e2003d4450aee0f44006842f087247841518ed907ca48a49ba943f065e49cc05a8007096a471453c919f09e231b2197cbfd11be336a0f3c439288a2af42bb943f26ea10f42178f9107a200340088704823702d408d82e8829711346bd411b86861c0c1b2811b054210e421e863f0aee02d430b8619085e0cfc8b280111092237c35d8367065e11648c2829f22d20d1c270839303ce074c5c88f09016a171c1b98559070a29e40a589650de226aa0a5c3a108ca143457a814b147d0e169de897a86e70e141b9898308ca2ad21c2c9df08ca2efa1b9ca7920363adc1b98385074a27a423689e2874b022c0328cea870b25cc2328a5486e7042c247897301160ea21b3c0b5047d0cfe1a187030236186430b86350542004c05a85e1124a322a08dc33f002615dc1a188810e0617b4a22937517fa237c08d434789fa146492184e123f90d0e05a82e2867f10f405a885705c60a7421c82a10e063b2c8338556864b15c419242fda3ea0bf217fccbf09522482155c641106d09ae3fa8236848f08f437a41c98b9e0082086c4bb01f607242aa810c840f1954170856483eb126c24c88dc82bf23d40af80fa81830a7406040ed81da20620f9c213047d013e2d5804e83df15b410c41cf98b61a8c02f41c7875620344438bf8830b52340baced90c0504ee7f28236826302240688544821f14bc5b0853080a70c5454840518bda15d438f404f84c229f2003c439085e10f405a81311f22415409d8007009e15c410d87bf00a2043c6a9826300a5043e82a857104361edc40f810f02ea098c6ac817d094e0f6495b8d5508fe35220bac24b02fa356462a844b02db523411f410f9a36342462a85b108961e3c38b8d1680a736f468a84a7222d014621e8f9120aa02d409d8131000e013c2b8821b0f721d9c3de886d0f7e1e0c3c88439085e0144a46871707be05b40298d171afa37146a088ed1b8e1a3c2c584690b41014e05a861f00a60f640e383c880a7360490d8dd480a316e45198439085e15dc45d8384809f10e42178dd911ba370c0be83d900e209146e58263096e357ca2f81850c02003c45940078a9a04ec21e8f9120aa04c421c842f000e013c6de84a71a29013e1ef80b50ae2086c3db881f0fc601c402784a71b6207cc2268c55079a10546ac85a309ca225c07f833925b235b2027c071016a15c410d87b7103e0f2468d8d13089a0f3420a85430a0e091c3478d1c800f10f47c89055027615c410d87b7103e04c421c842f00a605b403880071a36345c68984e724ed001e03883bf0ae2086c3df87910f6e207c3e18203016a05d40038d81184e36c46e2844d01ca42240878417079a1d8402781770d0a1a2c2d680511339001e2b8817d07b2338448987191b5a001c1368263089a363c6aa88f704f60a1432f416d9b7a34540e28db880a710f47c89055016a04ec2b8821b0f7e04c421c842f00a636f468a817d256e244c6b3826301fe354c89585b9112e2312029d055016a15c410d87b7103e1f0c03881cf03de07cc0b683c91a0e113429d879300a63154262827b05e2342447b8d0a83e7207c3e18d811a861134029841505e2139407f8d6c83df36c4689817d048a4adc13682631aca362c6a883491189073e0388571016a073c6d88d1302fa091495b826d04c635946c588231aa1073e038846b20aa15c410d87bd10da1efc3c887b7103e073c6c08c271a3605d422683cd082a150c2d685af09da192440386850d1621720e7c07120aa15c410d87bd10da1edc40f816d079211341e68543038f486c68e416da0aa15c410d87bf109e05f417480ff09ca144209dcf91026210e42178d311a0a34dc1ec8d33016a249c66b823e826315dca4e945f087a) (ReplayFast.packedGroup 6 0xd94109839301320764082805301c203142f78f8d08b21aec4ab88cd0fc21d142e782790faa226c40786ed2282142c52140c583de035c01e82dd01120e7411e829d06ca084c105824100fe25340998275018a1f4c20188cd13fa27d441f85cf0d6a132c0968a6107a6389a099c45921e615aa062c24101120a8413a87d5101e450452285cf0532287c062894b147d03861508a491d6e29ac5028a37224e0c5c4058a6d0fa2255c9be827480a7026408281d901ae02241ce829d05420d9410980e11d6e014c14c81e9026609040628275065e1f3c3ea87d9101e45842148b3482670a741ce805305b60b74044823d06ca17bc7c681c912ae11740ad85fc820b082c63440e181320b6c16e839d053a07bc070810521e62332082c13302aa051409f80dd020a283c75f8ea71a3d05562e790f315cd04fe4f882f50282042c1d74133854243cc3f040e1873a0a74150813301c2100c0ad8bab062a2dba070c133036e0b74044839d053a07bc150836504261d1409f814101c2018418681ec81c303840a0810b02b619d40aa83ae827f04cc14e82db073a07bc09f815b05ea05562e78afb062a2b8a09fc45100c104ce14e82db01b20b74044839d047a07bc1b28213027e060c34c4099853a0e4c16d80d9007a0b74044839d047a07bc1b28213041624740aa816f1fce0264099813f0d3211740c1c18300c2100c228c5cf05eb3afc2058d1e83070a840f481830f4e1e8c3ea880b22820bd456e8b5d0b9e09e217ac1e903061e9c3ea87a110861eac3d182a10736048c3d782f50fc22eac59991390822114486d8b9a85eb1d1417a8279149e2bea17ac7450736196430882f51d11117615082131d6e08e402981e903061e9c3d187d5101609e42148bb316be184474482f11cf910a618a912516ed04fe09f81c900a7014c55441c982161cda09fc1410542084c09f81ed020a042c0e489f1075d072615081c915ed0ebe6b88ddb1bbe2c642b1905883db01845528a890b9e35c417882391a8d04fe09f831506361d1c0f6806108060c362e7912083db1d1c1d788110f52313c0c4850504922dc204cc2a1013229145358a01189e298a04cc459054211745248a050e9a417489381ed0a0a203489082490a6a10a44438611170a1cb42658099061a28da22ec7450b9e09e43ea889b101e11744fc8b55148511762e78745224e27fc8d78505049204cc466445980c228545068c4f14350e7611e830fa4523fc20f7c45d058e0b7422c82a122b22af416d8a33016a07f4124829d08520e4c18781ef263a08e441c839d1fe1117622c82a10af24564a1f8a33087e215c14e8f8c88b30b6c28f9066889b1134227c2a10fc2118c8608910889b0c4c9f080b9016e0ef611c812f17810d5e71986111c610c861e583ff07fa41446ed42ff85fe1dc2166c0d901ae3fd4301809d014627ec7ac426781c60c820f7c2a1087a215c2ab41e7a022102c6d141778c2248420abc271124d052605a823f086e3302084c05d081634aa048c163035d0176025810900ba11647f6405d81da3bdc6ca802b0b8e15b4a02805d1c7613440ab80d12142495c2c3809080bb501421880ed1dee15b46ca802b00ba08643dd8865280a3f7483a86e708762d0202ed40500ba03b46ca8f371dee15b4084802b009638f42188a6f226a0ef410d843b02e613143db8fe913a21f0c882845d1fbe104c151827b0f263f6c38b90a280bb3854a46844b2146335c7ef8cc9097a012ca0280ed1dee15b46ca802b0476017410c87b7103e052421d84311fd249847ee414981da3bdc2b685c7005638ec0ab80d124ae51cc048405d8b8e052471e8b3f14de01fc142805d04ad0426a0281091b2a03b41008fed0c163bdc14d81771ed238f47d3417784023fb43058ef700962a2c7ee85a9182a2cfc1088a6e821308047f68d95053604242d485ab1fba2a2c7b44109809608047f680ed1dee15b4305802b182a38f459f8a6f226a01fc5e4875102e6086ca5985490f7610ec4328fe90ba61b7c7f782d1248613148828fde81db48a4a02404b889a48a4226804b1c7610f477b804b1c7636547f680d901ae05dc26281091c7a03b452581ef1dbd04262b68d950056012c0848e3a82ef3bdc226803f01ae05dc71e807f2146385421d916508623fa47f788b3038a1c5c7ef41778ada3654015810984321eec432844d007e10ec8b284311fd23fbc7ee86df20e9012e22680cb0112012c77b81e7167e3fb42b681570c86495c048c4c51fba10b4556404b847a3e946ca80270196099c26282cd1ed208e45198f3705323fb4102804d18fa2a2c3ba87791fba207c3bf83bf0b52492c03884190122012c3b0844f08a2056c0bb8109050204aa166c44d04ce131411e8fa51b2a032c11c8f3718fa1de43bf8873115a3fb421c8fe884cf099c0448857278e0d5c7b4823d1f4a215c9e38239059a0a6479b8f8f06120d6c1788a2d1412090c50e4357859a0a640c9835684cf113411e8fa50afe36540a0949d0989079e77b8d95011208042178fdd00e2079c0688a3304ce21020abcef71fda15b471d81571ed208946ca41579fda38ec77b8b3f08ea3cdc11f831321421efc3c1856d0062040c6568d9501a249548538bf30126055c035840903d20b6416189591fde3e3c091918288eb3bdc7f6856d1c7600c48508b3f0b0e231c7ee444d9fa6)) (q (ReplayFast.packedGroup 6 0x1cea012c0130049135602391a283bb011c0ee42d7808e0b5a267c0472755132602384ce898f004c876422f808e08ba259c04709651316023927e8983011c8d644bb808e19ea25cc047131912b60098e78893f004c612449d80263caa1f4c04707d1126e023897e86b3011c1ac4499808e4972248c0131e19122600986788907004c7f34481808e529a23cc047271111de0098d9a88eb004c33b445d802632f222cc047126d11460238c22889f011c4da415d802605720a6c0470299113602388928857011ca2c4429808e2582201c01315650fbe02392ee87d7011c8cd43e1808e27521e9c0471cf5083e009820e879f011c2ee43c7802625521d7c013129902a602380a88547011c1514369808e25a21adc04712dd0d0602389988047004c011433b808e263a199c047132d0cbe023895e8643011c4c54315808e2652186c047130d0bd602389ba859b011c4de42a7808e2622150c047137d0a7602389628533004c2ae4291808e267a147c04712ed09e6023898484eb011c4d2426d808e26da133c04713ad0906023899a846b011c4b34211808e25ca106c04713bd082e02389dc83fb011c4dc41fb808e27220f7c047132107b602389a283b3011c4b541c9808e25c20dbc047136506b602389ee8327011c4c04183808e25e20b7c04712b9059e02389ea82ab011c4d74145808e27b206bc047134102e60238964816f011c4e540b3808e260a052c0471399028e02389e4813b011c4b64053808e279a009c013008f011c029851f016642d204dc26518321dba025c64107d5011e8ac829d00a6028c023823d0135011e029823d014602740fe8249016a0a8402580a5016e254c137804705b222c42ad807500c224842cf817f0216241a052c0530dce011a04ec09d014702cc029409d8096027404d823d00a5027602980b5087608f42ad910b12a602dc13780610216075c4904089926a44f2025c0590816012a041d2a30b7a3eca02ac3ef1ddd014e02a922900aa014c86c808321824f8405c8ff11fea164c5a3844e81073fc4041805500a64364a0280890ad645640528e60811301541fd8ff5010600f404e8b59151d020e02a8ff501062e041678b26810707f41248abf00aa3fd404185470afa0f84599843521b5020e0fe8249087e02dc02a8053280a075c06b8abf1fea33243ac868104160a8414c849f01060b3c02f91f327aa0cec051807508c6228c308808901db10d476340b7a3de0ff498b40a3a0a20c848f740838d62255c5998cbd05ce130454984350b89015602a8299047e035c166805503fa1b9c052809d16a2028a02ac23f21824f1c041805523be1cb4a4684c680ab020c11f93e100aa0a6405b872d0e66138c33e9172816f08fc86093e100aa52348ac80b710ae0a740fe8299041a0a84076872b0a520514a228237035a28cc42b8feb052238520a2c08309c608fc0768529088e112439590c127c20154a468083016e215c9e3829d03fa0a6410684c9028a108c23c8477079e157411a844f14f10516442842b0a9e130a076c23f21824f84a46808322b202dc42b93c703fa0a64150912f09c6144c26488850c66130c49880110a8e51141e88e9a810708fc9f0805510ae43040fe829905421d645de8abf04922c847aa90f30d4216fc567808301da16cc36540ed8542406c8ec8075217e118c582846d160d028e0519159047e08340fe82e905da27ec011892d1c7207ec1e040cb91062a2a02cc05901da34aa02cc05919e600c4065940502ce084c50181451b2e01742b381550b0e0a6c5458d8c80b3032ca028167028a01640b7805d1b2e18442b3913514de04cc21884db087652cc0b98d8d098a364c2d484ab1b3215ec92191051b1d051602c816f00ba032ca0281671b2e18441098075140629bc21884db087636342628d930b5212ac6cc8091254600740e740599aea084c0b7805d019650140b38d970c2208fc44188c71b1a16a458e8cf3087600fc5378d93042201640a2416f85420174065940502ce365c308807502ce365c1098a03007e05bc11d916515f105be6ba843b1b2612b40a2416794660c1a065d4051a9a01740b38d97060e032c21e93dd19e5059e02e8d4d0b5618441098edd0ba905562b3922b24de33ca0a2c05d098a0d045538d990dce362209fce0306660a9a099c2010542004c1e38c79295904b667f82731bb503161c590d88137026c062823e820b09bc1368e4681c318446c140d9a506095a062c0b5018a20949e388570532011c16281fd0f6503169e3885703260a7414c8047058a0a8403a80b510ae4f1c0fe87b306b6031486082a106d201d2062c05d0c22102c6cb40bb8736154204dc09b2182523204dc23b10ae4f1c0fe916f013602ec3d982b10e7d02ee86c93c710ae064c70a91590521026e0fe823b21b2215c496916f27c20a8411b828f14f2026c22785951049026e9f0828f10ae07f4496916f046e436486093c703260a8403a80610ad616543858abf08c636d470a879d093a442c75b8adf160e2bd4307866b1141026672982ec8113369474f8f931e7a05041334053a2b2014c9f082dd00a60e7411e829d03de02e405d844d12ae02240b38a8b24521112044c05305b612e2029c2c7053a014c19c80a50725014e06c80d7007a0e7414e820b00a606a41c3809b049211ca029c2dd01120e7411e829d0542) (q (ReplayFast.packedGroup 6 0x398c216902f00e20efc2748f210406034498a82d305aa3afc829866f11fe1edc15f876101c60f8a076c20101da4c5c1bd40ed875a0dec0e18201167a1954076805d082e21ac3e08cd9129d105e3058caf213e175c47485a3082e10d44d68f7a882f26b47c140ed875a0dec10081c3167a195430582d3082e33643b887bb10ca427c07682d51955105e0e1837b167a253a1d6c1c3167a254c137805d05a62484137805d06f60b5428184a9197d0dee0e18b3d04024054780837b04de099402e8f6f0536136c90a8da51d3e0ce41a48f9301c6053416a901686f7070c59e8f010402405429b8201202a2cf432a860b195e427c7b791571ff506e60dc8e9e838708040e1844485c308043058ddb1e22356a0e1c23d05362a2c070818d0386254c3058201078a4c5a0e1c2010c1640547b78f111e01063614d814a829b0634293414b8402182c7318cff1bfe30542d585a90eae386209bcd3904e233fa08fc409208d038610084e91e5d0356078809f09e1028600380cb01aa080405a8ff505463b6478b882f21c210cc66b84e1014204a47f840d582da3fd2065c00707f50246085833a805f15b406a40038dbe00ba000c5ef1aee0c1c6c285fb1b0200040018d830c220384694811f0792032c007803f1de633c47d6809102fa172403a80610d0224341d6411f8002000c0708d290bde35dc1838d851b0618442fd8d8116ea33c47d68031215e3b2c6c340cb8002000c0708d290bde35dc1838d851b0618442fd83c9023e1b5c8948d8701962c74678814d0ac6073c45792a2819717bc6bb830701c2000c6c285a9019635ea08fc0e11a5217bc6bb83071b0a360c308811f0b5235ec2188fad0d6d047e0708d290bde35dc1838d851b0618442b085d310d61f0447f91651b0d03862f78d77060e36146c186110ac2000c00085fb1b020b6c16382dd079235846c3862101c644a4454887710f21f8c4328b190ba60ce42d485f4812317bc6bb83070bf6361c8948d811b0a0f24017c4a70b79000e2f78d77060e000c65d8d291b0a352c2d58d830c221752001cd4b0002000c16d83c8800700042fd85ef1aee0c1c001912901c1000e2fd8d810bde35dc1838d85000635ec04888690f0600bc2188cf0805f05f401792668123024400040038002000c048c09101c30b746c340918bde35dc1838d850b5615a407085d28007104400085fb1b02218c433881f10da3154311844b0296139c6be87170d720b741638d871b0616146b040018bf636042f78d77060e361402c86e5026e35ec1708d870ad2000430080910792352c253811f04d238944758d6109ca03fc6be400185c2361c2f78d77060e361409b8d7b0b5217ec6c080590dca34a457f826f295e0f24001837b10c635f4000881f082e1b3a048c5fb0c020f242fe81c308f22f9c0489215035e438c142917f0109180609b85fb0bde35dc18381dd088d17f617382e18bde35dc18381370bf61b9c223413780b217ec6c085ef1aee0c1c6c285fd079210c467882731b06158430888e910d61f0409b8d8715d20b8469441378bde35dc1838d8504e617ec6c0861111d221ac3e08725026e34a20e1c0590bde35dc1838d850bf6040c0e145fd80b217ec08185ef1aee0c1c6c284310387070c67845fb8bde35dc2fe8cf1245217ea2fec5ef087635da2fdc5ef1aee0c1c6c28d290e4210b46bd45f5a1ea35ea2f7c3cb1fe1070e0d98696837f0b8411f408f8e86199404781c3037e520441d860d0d2917b6501840b167d17a61d4846515e9030614f80c08bcf08045d4439b892a0e6a2f2c201138d178605a86ac8bbf171c90c45b3840216ca2b2c5490ac91776100861a8bb708044a445d1840251120c5c37703150126015804888c311841904589840216221ccc399144512362ed81a086db2dd46fe418786da061a1cdc5711265000e2468002802b0e6c00a45bf828248320e1c743038515962aa85648b7b15b4850876d2265037e39680de84c7392478282631ee512ce1518b3b0965001e10080068a470e041db83b50c990e8610085ed0bd6194c29183a08b7301d454c808b05e916de17883950fe60c7a2d6c32d09a916862d0814508ca2f3a2d0c4690b2b118c1334317860e0fea0f8c2011579078e7168a9d1cb901461008050838b0c5c0e3404b8e86012a0ddc62d0da20a620a8c1e3079102ce7e08fc907923ef40e28eea814b26c424c4039835a08440f881b7014a02cc01c81ad0376199c446859f0d39029610881ad036e00e405980a506ca22340a841f189ba08320a8c631101a1e6409181f10e96137c992840b02a102ce0d68365102602cc0528631042106ee14f8144816706dc01c81ad04220e2c059812304221e7c45c820c807306b418c8210806f1fb401c8036808f011c0dd44db808e136a183c047060d0e36023838c874b011c302401380260e920b4c04702d1001e023800685d7004c1754343808e0d0a0afc01302bd039e02380e68b13004c2db4533808e14ca2bec0130be915d60238bda8a13011c284456580262d3a2b1c04714dd13ee02384fa8abb011c5414559808e28ea2abc04716590aee00982ba8aa3011c7a240c9808e032229dc04710a514c60238a72881f011c207447d808e11f2291c013102d0476023811c8a37011c49c451980261aa2288c04712f913f60238b6a89e3004c85e44ed808e) (ReplayFast.packedGroup 6 0x1742ea826500de017c0b9809f014e068c0ca819f036a0a6c496802301ba037c06c8f5a81bf24b4053809f083648542a7823714b20aec06f80c881b3356c742814128a1017e100800b0c16009c014805d0b5217540378133053e038413280d900be2dd41648f5080bf0804005860b004e00a402e85a90baa01bc099829f01c203641c9829b036a099402f8f51056228a41fa8f7680bf084c02f40e18426399c5ba805f80be246206cc2a500de04cc305800b004e00a402e85a90baa0a7c1c983390b9a0a6c0da849904ca00ac9fb87b70fc6036407882131d0a017c17440d9854a084c08182a905d20bbc09d406f8c16009c2d485d5001600a402e88f10ada084c10080e11c620a7c14d806f1bd64a543db87bb0fc621942e986d701b224641c982cb06720f8c15482ef05e23824514920481b315b4305802711e2002c718806f1bd64a543df8791006a16a42ea80e10052017414d8f39082205cc9a78cff028230845888e5501fe388a037c60b004e00a402e8201082201bc0d3844680df009c2d4860b11e2002c014805d0baa038410982011c620a6c037829f05920f8c16f8e650c4215b41df820307260ce406c87b70fc62154a55858305de0bc47048edf046d0366305802711e200a402e82df1cca16a42ea82130a4e04da037c52107120362014c5a90299009e305802900ba01bc137802701da03e47288b1d06e20a6c35b85a31ef6096412d86e102d640c416883d906bd03e68ab802900ba01bc137860b0baa1adc2d586e5024e10b47c140ed80520174037826f0ada085c3dd8865082d009e014805d00de09bc2b6860b01da3aa410b80350baa1efc3dd8aeb0b461e0c4328f7b082e017472880270db901be014805d040240bc100806f1cc610c4811406f8402455c7c3826100de09140c0904d085a03e2014c201005240bc8ab8f87029610c47319231040203446ed414b8052080407cd01504024c5a014c60b0052455c07680f90296038409384af0b5621ac58e87c119b239120a5c4350799049e8ab8f6f0c160f1207cc0ed22ae182c216843101c203e42d58f831c3200c485782df1f1103e630585d481db455c2b6860b01da10b421880e101f2041e2d585d481f303847c18e851c3205f492b80d11ab503b610991570ada182c076843501c2097c10c87bb10ca32bc1e28f6e81db084c100860b01da09943148e85154e3dba076c56d01da12bc43587c119b206e2076cf831d0a4b447b740298ada002c7dc802904e209947288f7b053e0a6c099921516ea3b14947833906923aa42a78f99252a1edc3f182a905de0bc47a181cb033e130a014c56d0c1600a47548035252a175457587b70a86168c7bd87e305364d2412c859d1f3100a6014902d0c16069c1ec829f00ce394458e85a30b563dec9418bc880cf04cc01d845106d900a61008505088200a4754829f0a0a080402083d9088e04cc1f7836c805315b43058035252a175457587bf0b463dec3c189ad1ca205f404b802780d22f22005c2010c1603b40338431047a002c785902f1b7e049c8ba8f7a801703b4033829f0476009c11e829b020e34e41dc823d1e3639c4014800b127a08f47388f1b00ba05fc1008f2101f2049c71e40f9835e0182005c23d1d92013410282011e420efc1ec803f02660fbc0938edb1ec601e404f819f248e242c01180dd001620ac62a94990896139c22680f91e1d041e0768067047a080414d803f004e182c08385a90296375460a826f0c52154402e414b820e16a4305814b00ba053613785d48297041c2d480ed00ce182c169812705aa17541328e8509563e22083c0ed00ce041c093d1850ac5041e10080670536041c6ed802b004e41347c38079024e01741308327042a1edc3e4881f049e106419c84ff09ce48ec81e412781da019c14f83d9007e04cc1f791851ec5041e2d185b1264d019e013820122a2019c0838127004e0804223810700ce009c100860b05362a2c11d82e101a209e40a5856d21422c7440e822524ae1edc29f85a500da01ac7c18f2d02f21f0c1408bf3024646d20a5d2311f0d049e10080e104e2455c817410780ce084c0838e510536052c54580e0820f009c100915080cf03b403392291bfd019e03384e91a71019e27480271e360804790860b01a20a6c22386a5151601740708edb10e61e144358caf05aa177a013c0ed06260804305843b085a13a411d829f038605346ff8f0b1d9234e41fa8027077e01c42d48205009a3c1c0338b3f057e0f8c16a8fa31e46102478a82d31ce2038c1138769001621dc225883506521c5c5684067809a081403883bf01a2009c19e8fd906421dec3be87850a721f0c3b0877710d646d403385d9024e0cec2048747020e0e8a0a6c1c301da13a4216843b029a33fc09b802f1b7d05361bd81c30ada03b411d820109d20a6c216843b005606340708271057e394470483e3077e16a40a682571cca302c3db822705a637aa12bc2d506f50536004806904ae0ce40a682d51cc906360e1856d01da13a414d842d0876182c0c68c15005e034411285a3103a1f347bd437b838615b4076829f09d210b421d860b00ba13440c6926f005e1efc3dd8dbf0f06219406880950bb20ddc19041c381da0804274842d0876398c790902f1bb603440e18b3f0c8619bc2af915b1d7d070e10080ed1bb608ec7a5804d0876))))) (q (q (q (ReplayFast.packedGroup 6 0x13849788aa30162117c41782448027007428e84410892462c0ea9343004a004c02186530cb60aea021d34325e20a6a009c01d0a3a11042248a4126861d4c29080f107d2039c012801309ae010a012c75321ea0e2404140138026290400e851d0892148407883e90882039c0198081231607540e8875326420474329865b004a0b8c84886f7024212347fa412188064b12012c2cb057a45f401283dd08a504769a1801d0a3a112429080f107d21104073875300874bc4578870905d20474361403381fe2e4417440138ea6525428a87970a6a07540098417071243d421b8a0b08460e8c2be40138ea6145429a81d1084a074ca4a87970d8e178427286d7003a4a9c211841708920e242f583a1002600cc26381208067439c2488033008616ca090d23b068638bc71a8e1f1c521064287862110962112009c515003a11243a987970a6a07440ea8121082e52541c49279074217ac211842503a614842f0841b048a0e8c00986ff0e720b5c3e58e8b196e14c220dd2a7055110667178e35094638a220bc6c70e1a0e84387440f973a434c5bc43f98276022c0b34151879223740a886911d690fce1638221025e0eac21384ac843b10cc8f040fd843a09bc84640dd95da12dc07e84f30f4900d636f80351652150c0804073a45201cc21883f9048a3b6400e80d9007e0fbc8b2843b087a03741ae90e303f21cbc207828712520fca207c23b01b209148b288c90536077c00c8cd51c360fca1aec23b048a0fbc1e78f630e6a156206ec0730d8a10c41fc82451db2007406c803f22ca10ec21e80dd0eb23bb41f940dd88620fe41228ed906d6007401f9165087610f4271823f11064384a46834301b901ce91483f90862103c03942f78dca1b8c6ef4115822a2aea039c2f7082e00fc8b283f900e5045602e86e30dca414a039c2e7003a036421d803f087a4a2c2a48115079e0c9c46b82a907be102c0398aba822b438c0d782450476045217bc01d082e10ec1fc949d034a136c1618edf0a8e0d741f282f6882f00fc8b283f9082e0bb21f9c3f31b69105e12284b101a9103e76c824487f310ec8f043f38a9a1b7c2cd43e188160fd4810439b9d7e3c84829839b207903761e4800100aa13ac77484a7004203742e783f91f8d0f663108b2887a700842e780dc810745f48bc808280bf15a402f43cd8422173c11343c580e6413475d904f11c240e21d6c27b0489037606e80208017002c2dc43a9801616b21d2c00b09650e8e00583a48043002c010437b801614ca1b8c00b0ae90db60058b8486d7002c2844075801601d21afc00b17290d6e00584fa869f002c3aa43498016157219ec00b14a50bd6005855685c3002c23042d78016103a15dc00b08f90476005811c8553002c28d41b1801606c2153c00b0a210a8e00584d4853f002c264422f801608ba14dc00b09890a0600584c084cb002c65c425f80161f8212dc00b0855096600592dc84af002c5a9424f80160f82122c00b0545089e005835a841b002c17a420580162a62100c00b171d07ee0058a26839f002c52841cd80162ce20e5c00b14d1070e00581fa8327002c0c941b9801628020dac00b1691059e005816682ab002c0aa41458016051206bc00b01ad069e0058b2e831b002c543417d80162ac20bcc00b151905ae0058a6282af002c5f4414d801629120a5c00b159104ee0058ac68267002c535412780162eca083c00b16ed03e60058b9281db002c5a540eb80162fba051c00b014503860058ac081bf002c5a240dd9042083206cc00b0b41033e067936c814b138c861406fa2c61a7a033c2d7089e0a9c1b5832080c71a3452e405f82fa1b7c0314047869e03ea017c635039900a6748840d0c75009e501840d11c9005e0828df680170a7c274800a801b340c6ef82711a79002e1d4875d0016182c2058407040217742fc85f7004e438c014802f07ca003400b8ef311a2011c69d8d5d1ba234048b28e8d099a4f746ef8dc91a3e17a424a8470808f0f94006948d0ac2011c6928ced1a4634d484d858b22ca3a344318d3d01d634ca023c10707ca00346778d5722ca3a342668d5f1aaa2384684402f80160fcc20582010536182c6da892719ee00bc58e8dab0b562a2c6a840298c161774871800b07e6102c1ec8201226a126449d8ff5087600fc8b280f11b6a35446d889270a9a344c2d584aa804f17e400583f30816080401391351d2200a41f293a700b60292014cb831b69009e2fb800b07e6102c10080271b6a055c67b40278bf208041f2887f0a89002e1d4800b036a523401384e9124d009e01382010052011c731800b00be3e1c0da82e100ce52346da4067889603443fe405f801606d414d82010052376c01383f5204a28a4208948d030a0ac452640478016084c099918500be011c5ba81b5053e106c0e78918808f0a7c8c283e9040200a402f81330726019c75f806f05963d4c023843b17224054445903c808f4614013841104020f64023844080df00a41008ebf006a04cc8c2800b0b9a3f1c10990531d86246c3df881b2116405421d904d094e04a2033c3d900cd017e8c2813300160804014802700ba0a7c02f8f8704c209fc2e683390c7243ac3e487b7042e157c32e832480bf002c100802900ba0a7c8c28133042609fc2b183d305c60ac40da829b1452389a014c0270016182c2b685a90052) (ReplayFast.packedGroup 6 0x32402a80f681930a140648083a1b20912031c04500aa08e417680c9006623041fe826280ab08e4009803300aa0bb400380c9027d015611c8013006615ec95282cb00a2020c3ac86a1104a0b5c1518354808b08e417482e30066015402280c90236018c0098033218608bc241919d05d5046e11c82e30192015417480f78026014403140c9850a09141c087f080c708e401986f480ab08e417180330236018c12283810fe20152031c23902360354142806300fb3b64a464063806608e48ec4055976204c40444017802e38da019c07d00c602e402a8033076e0ed48c380d510b64784064849901620f0c5d782f309c5018e122828b00c5032611c823b21860a7c031407d8476436403e40ab9d2229dc2028e3d00ba3e1c1308a5680fb091411c84b500c70b5c02a80d51981015601f9165006708ec11c803305da036c14f822f01e20bb40cc81e500a900ce11d823900fa08bc14f8033034626c417480f700ab029c04f802280671b1411c823b05d201f4122828504620b5c06a8013072618ac15c8033087e10ec02a4033847208ec174807d00260e4c15c862b01aa091414282a300c610f4039803280c709141428231047208ec14f82d701aa052402ac5c50b020a62019c3e905d201541c7827d007e00cc532816880ab1ad40948cbb079201548bd86b90286018a03ec23b0472035414b80db076e0ed4174807d03b6077c064807b02ca02ac22b85ff02de133c8f0843f0b02127a0b7c1a9234102ae1c582390476036c1748297076e0ed403e81db02ca0c140d086bb019201ec05582a501720d9411184cf18b205bc953802102560a0c3ed87fb068a2e2c5c381fd228e2a5a0b7c0e723c1059605c81f707160fa4328407d847208ec06d82e9076a0edc05c829700fa03ec18181f7147901f611c823b01b60ba41da89fb017201f40ca891502e1035611c80d502de02d40098437086610bc2c491e105da0b5c1178045034a4cac24e948d02c906960fc847682df05bc21880d5118e06e40d28e831cd506960b78431037206948f78431118e431c46384310c22400421881cb1a5906e60b78435118e06e40e484a507fa18a20e5c141013907260b7843101aa24820dcc16f0862140c4a941a582de10c411d8ff082df231c06a814d06262ec40b5c08908d2027206ac0d5084205ac06d803b0152091411d822f004607e425a81e482d7004c463816b043a10cc2178589014105ae06a8421083a231c412814d062605ac2cb8455199207040b7818b85460d220b7c1ff2186079497a83c101f505ae46380d5238605ac12240d5918e52340b280d501b605ae8f0842d11c5035611788c7291a059406a948d23b105962178ff4829b08ec6f940bd8eb64cfc05e41338c2201d2090d09109c5036e34980f081730e048df409d80ea02240108013026602e406d81b901160de404e816b0d7a313c0ad814d290602c43d481cb113a232a06dc4130172004c099802100ea02241af814d04aa0dd4405887b013a05ac35e88b50fd6072a04ec09d011102e60108089002604cc283816b013b4a9c23281ce811305940098211024202e404481a501b602740b7815b176e42a20b2c36902ca036c04e846b08da1e040ec41658242059411380b90112036c04e816f0392062c8a041c9811205bc05c837701b602740e484fd034a227a090c121065d069606d809d011205bc285816580260842090c08902de036c04e8227002602c410883cd03921d141bc850b235e226444390c309960da4320859f1256250206dc227254e036a044c4130026084409086bf011104860098211082605940d28b310241069618980130422104c122842921c204820b2c22702ca08d42f8841301720cbc009821106ea0f343a68397227a21d4404880b0fd6216443d81c90d06384a0b2c41301720cbc009821106ea091411392a721ca3b648718607013a1cb43ac81c902ca44f4405887b05560da20b2c31308524dcc87a91b681130a74044836882430da436b8121079a0cba090c1d90fd6022414e86bf034a089c3a281c90c821ba444c8887128d022611380890a0e02740b280db88c608d2044c0b9034a0cbc11385cf03a2036c0e0831309de022206dc1a5048a07443ac81f903b2048404e8517225642548f385c3223a0a2406d4121865e089c2e7846d02410746113832f0b9e069405c81c90c8202241898429070e0a8c4a841a581720dd41974121844e1d1446980b8823b06940ee81a305c9039e28980e701fe393a073c0b1074e0b9c86184e307660ba47fa89211fe247cc65f8239096e038c8888e770d1e16dca0840c19a3a36942548ddc81630cdc04190c301621a8433691e121b20b6c06092290382144c23d8e4e81630cdc86c80830ebe0b743584083a3c20cdc0e080b1087210b421d808301ce415434083a7047e33246da8a79124e15b410c87bd0fee0474177831e823b332442f836a81cf1d7c19b90d903fe07048f08297016210e421d823f1992476479c879508b631ec2618259292502f619686508163478428f8513066e070486c80130a463fd2041c75f066e0a5c86c823f28ea0b7c76f8f54803b102c75f4013a316074c00985e30bd602d4414849f003a020c1a48ff0810707840094043848a470c664825a804b163c05e8b0c80271d4c9a1801d0a3a29048c584410892075404080130cae)) (q (ReplayFast.packedGroup 6 0x11c11e8245004a006c051803d05ba2ccc2ac819f03520922051c3fb1fea028c05b40c5809a038c10487688147021c12280a30512011c11e80250036096c1a8825311be08843ac845c816f011c11e802505ba1d6477640a3810e08f41228025000e3b340e0882e810f02c40124047808e08f401280b1010e028ca028007016e408c062827314fd0316003812c816f501420580b704e60ff467a40b7800e0ff46d340a3a452011a050c007198e3f44139808b88023bd2043c047004a00f4043897507f5021e0238245004a01cc7fa8087105e1fac23c408783820092023c01b008d005e0038016808f08fc19a8024802f041400b82731e05011639a873905ba0b1c1108299245218f438b8ff4804b01140238013004a021c03280b706ea06b2043ca4706ea29b2012c02500ba102c0234063a452009a023c013008d014e4a8840e808f009402c80451162091400d824f1e2e031c0fc91c31db2147c12d808721ee058c8e580a7035e0ebc07783c702710096022824500c601141228007014208f401282f5008e0b4c127840b081211a476c8013016e104420e80a3035a014c82382d506c612dc1cd4047804a102401282f50026028c003840b09c6411a012c02507f600940458045014208f41228007008e1b5420380af800e04dc6ed40478512006c01f944d0ab10096022824501160a1c057807309c612fc25e8025160214a42968047060102be27180450116028425b84bf097a132c122801b05aa009458082bf0e8214a4188890916d229745d29181041500960098251004a24ba050c00b0142000417a80070026028c9148fb08147173c1b6806503590286005801b01420b1c76b40a1808a0d22045c045048a006c050407d8b260d0a031d1c3049d015600381091c6e09c47ea404586620a5c86c8365018a01140b381b507f204ec05681eb049e4784953850502ae056c0c487a70f120bd44524045808a173c3a2846923c207b428285f317f616341664045802603ac23481ac806724fc304402583f20e4a003c013060e001c2e881f100360a5c01285db0af20e947fa4025816a002e00d823e800f004c01981f1016a006c122875f03fe4364861838128de002c022800700c64a9c2da805123c210fc2cf8ff51c8a009425e85e700aa140c6ff4063801611a4031807d0481018e00580330b3e01143a48245016a43641b283810b8e17cc30a88710fa209dc121846304d90116019800b0e9202d412290d900260e042e38063011601142f980a30b3e185443787d9015e0a849f18266815f00cc0058749008a17cc2e3824500c6167c30a887110f621bc3fc808b016a43641b2838122da1bbc0fe40a3848a004c8f08307016a1d7ca37806301164a9c24d90c300a207c486c83810b6a002c02285f300661d248b3836503fe1a042e3801b0b3e3fd430a8025097a21c445f85e710f600e40448055076246bc5b2404580c6022c00582452186132c05a90d906ca004c3af946f0066171c13a859f00fa090495382910256126c0228723128101f6231800a80c702d412280130ebe51bc861801b00a20c1c8f08055054d002e05a824521b2004c1c083650ebe51bc01985c700c6002c03e818d0296064c1218743014611940be40a382964a9c0708265138901f605a824500261d7ca3790d90702018c00580330b8e022c1bd80d7028a4a9c121874309362f12031c0b5048a43641b280130ebe51bc1c085c700fa018c1bd80d7041a4a9c12186c1014501f605a824521b20d943af946f0702171c0c682050486252c360817d254e0382031c0330026171c03180ad015e03b40e687431b5e4a9c06f4063816a091486c8013070207fc3af80330b8e018c07c87431b5e11bc100406383d602d412290d906ca004c01985c700c603b43a1914b0a1a0082031c24304ee061c3e74033806601f400980b50382006c0318013000e066a03ec033003601f4050cf17049d01f600980b50036018e2ed823e806709140588033254e093a019c0b5048a4364009838b016200cc009824521860144003801b23c2015605a90d901ce0b6c11f40458e9219043b591ce806700841ea820a8037004c00d803300aa011431f8239014100ce14b8239008a18fc11d80330026006c2e881ff03e2018c48184c280c708ec86c83810472011431f803305d2004c00d875f00aa0c142f2857723c2039c010812b27aa11a412181fc806708ec86c82c90716006c11d80130ba202c40658edf024208da00dc23b019200cc11c801b16f6385a00dc23900663cbc06a801b048a01f48ea401b847200cc41283a7052e006c16480628037011411c8033029a3cbc347863f1e4a151411d8bb1139e415400d91d50646335c6fd4045806608e402a80f7008a035403e91d881ef011400980d5000e3b6464440458476011402a8239002600cc07b800702362304681840504c5046e12280f7002602c415640f78476091486c8055047200cc09f82cb00aa00cc11c80638c06476202ac23b0191011611c8033008a0154064813f1d961bd202ac0c9008a00cc06a805505be3b2c86c82451db252341a94055802608e402a90d90141015602282c90472035402a817502d901560198013000e08e48f64045819208e4019804500c60c5c09f4045808a032411c803300aa03dc1658307104903de02282cb019208e401985c080ab) (ReplayFast.packedGroup 6 0x1f2004c0090426002c17f4009817207cc00480c901ce032a064c213001601d406485731fe2248423487de801307cc10982d7053e002406584351981032e41c8cd70e2500261098245110609ec00580750192110c3db87c90ae6032c7d790151ede093400485bf1d3d032e109800b00ea102c064cda7018f18446d240c388fe1f1a05ec47f282102e615f83fb0426002c17f8213001602e480b8e451b4a3ebc74f814106ce223c8088fe3200502e6109800b068e1ef443687b7105a0acc05c8213001601d44908cbf08d2079c253833a8173144c4908cbf01fe0ca42058d9e815f3fc465f861108161a3c2e48cf4815711a403a40a796661d64593865081470e0405e4047a02a011c72240a1800203441ab409f852e011204dc1870f0d011612280b9008a281c0098413008a28ac04481fb13e6451c5128467254e2882022c0450162004c5a6827501da026c3cd8b2a8137004c02280b115b60cc400d93190149011604d8045016206d405086bf082606340958159009501160588045004a2b62022c09f0b9e04ac320804504f2167c3cd8065159a0cac84890d905963772022c12b09ba2b4c022891515a9027e09587450136233c209809e81430d948df409f88d20a3a04dc1a708d20d02047c10f085a305a01ec03d00e9021e0a38bb480c715c410c87bb10ca1efc3c187b70f92026c91890f1243a4824067405ba3860daa016c51f00260cd419382c305b20cc411e80b503ae021c2168207005a138c037835b066208f405a895323e6501465f805b0dc20ce49128062810f0cc403ec06f048a3b641b5405ba80a004c13f405789c233243ac833500ae06fc03e40579dbe016c02b81f914be092203ec957161901be006824480a7014c17640639b6a12dc53d4053a88e0b8a023c8891edd0116320808e805307ac0f48088804f11d42cc400d8036009414b8681001a009c014823d008a1ae4023857f058e01f41a44047801a0fea014c00d0052011c00385011f51011e0148407081202ba014c00d00520fea022c4df02d500f623480888053006c11f8027087600fc006829700264b2c1ae4027801a0fec00680270dce001c050802924522cfa014c00700c5009e0068007007a08f40148027167d00a600690a3001a001c022808b007e011401e823d001a001c51a8261008e00a47c34045807a08f4006826f1dfe00fc0228047a89a0f3a022c007005238f201ec00d067e00340128c87000e2dcc13981e304de0a4c0ee8151007a0a5c110804507a21492022c2690d02006c34886e10d1e3dfc6e784790282148402982c0801b011c00d800d00fe01cc02280c70026009465f80d90c820aa2022c00d00de12640228073000e006c0438f1723264b0414a4087852e0034037801b008a08fc1938073000e01fc2c083e9004a1a0447e913509c6004c91a8ec504a6122429686611fe901be00680250d02027c053806f014626c2037c00d00de029c04f82bf008a1b140398007050e030c043919280df006c11f8045801a01140d4819f0722006c14b823d058e088403e803d07de0b743628073004a1a0404f806f1216021c143820f09c5021e006801b1e2e20bc64c84b7097101be0038e27070a3fe47d586df081d011614b800d007a006c23c84810ab23c5c05f833d00890036023806f01920094043859f001a011c1b2829704f6001c00d807f197e24843478aa11fe208f415f8953013a47cc40a80e30f6e460c3e180ab07fa47bc1388cf481930b4c16d8882810f00340038087047a30bc1ff80ae810f0a5c023806f050e006c03f800d051200943408883058e088416d807d000e1124294852b197e3fc449084f9222204a203fc2d51f010036023807f057e011c03f8087004a167c34082d5052e08f4189836509960c9c04e800d0d1200840098641020e049c8c08038801b001c00680650386071c0aa40ab8b3e019492681610385021e03f823d000e0f8c14b807f047a011c169808720aa009434082d5015609ec003801b09c6004c064839306724b643f487e50fce1f8c41987c50f7a21dc6058fa31d920ca43c98f0f096e3c1a064c07f004a1a0400984e3008e0b4c16a823d00de0a241438007003605cc1c381f9021a0e6c87a8ed90a3e198c1e940ab800e4434791407f80de48a4441407d825e0eac05f84ac80df006c03781ab000e08f42e5406f800e091c7f880071d9a006c78b8297004a1a0403e4047808e01bc828804700de02ac012807f0b3e006c78b8297004a1a040038fb11c4e164c12f40ab800e08f4055407f80de011c828806f000e408a037c047000e01cc9148824808f011c14b8025047a01bc02e80590b3e027403281c306363832037c04700260a5c0128681047a006c037807f1f76103c1b7847280ff0094340804700260a5c037807f03f2087c14382512396028e1d784e280ff08f400d827f12a23982037c39d008f001c2f6800b064e009434082870016011c129807300fe136c14480a31e820b9c20a82b7057201bc50780b78e3a1232051c0250d02004c7f284e300e601bc25b84bf014607e40cb86ea814701bc009829709320f9476c8435280a11642ad910b00ca19fc1fe848a80df001c037404780fe0a1c00584db004a1a0412e8555008e004c5be82bd16ae07e41f44047864e002a012c025008e006c4774087800e239a023d229010e))) (q (q (ReplayFast.packedGroup 6 0x84c59f82150f7e1e443de886d003201243dd88650f6e1f0c11d8313007e014e16c84091e8e01e4824403f8006102c02e802b016a084c59f82150f7e1e443de886d0032012411d8409007d01260048e591cbe388c27a8e6505b204446f540198006102c02e80b504262cfc11d8019005a15b4015821500921efc3c1858724aa10b48f440498ada00ac10a87bb10ca1efc3c887b7066200247118e09189637ac0718395085a0bec17c8e51077e427c83a80491d3a1d1430786db00ee04f44ce84ed1621006626580b50006084c2058b3f0476006402982d900d501e62b6802b0a7a03f4370853f0a8616942d391b500f21912035c0b50e2200ac10a87bb10ca0c9c19a8313022a176489985a50b4e01aa03cc749134d01ae0688613019606b2029c003081602d41098b3f04760064265803f866206cc27e802b016a084c59f82150f7e1e0c3db805d0626034401f90a724aa024c044806d00d640ec703817b01760e5200cc56d005608543dd88650f7a20143db87c300ba002472f8e231c121b9483a804d0ede04047288e190a7e08a413d8c6b06720df491283f502fe395472687311bd5000e11d80b500120b4c16a800300e610ec00c80531a3a35bc6ed8ddd07b23752029c05300c7101c6e8405380a6101c6e9405380a6101c0048d6b07b23732029c0091a16341c68c8d1b0c42162c308868d03ea218200cc0090056246c3df87bd0f2221b420580530032411c7cf8fd71d7d014e20490488033006420480091f360f64821401980123a2475a84f51d75000e00c82d5016a0b4c109905512360c94198806f00a634746ed8cff1bba000c6ea8587085a36fa029c33100de006416a80b505a6084c82a891b0f7e1e443db87e30f820c941b2823b0012080c01a8ddf1a8e340468f8d710b16038c96992d90c4201e417c8dd7085a37041df864304961ed406980cd0b6216bc1cc4035866201bc09940298f6e1f0c029401985aa02d4169821320aa246c3df8791001200640148035208e3e7c75f8fd720a500d6014801905aa02d4169821320aa246c3db87c304760cc420680531e9100a6198806f00320b54169840b006a018c204802880c739646f58e6509421f5a01ac00908123e6a00cc33100de006401a806280f3129c909406385aa02d4169821320aa246c3db87e3064a102c75f8e6320a6034411292d90c863e1c19c90f5205d00d600c833100de132c01a802985aa02d4169821320aa246c3df8783064a0d94189840b0b0e034411290a724aa024c044806d00d600a40319031085a2352031c7bd10da1edc3f1862116324a6c09180bb0732042c313403580320cc403782d5016a0b4c109905512361eec43287b70fc60c941b2823b042641542058e091bd63994625804d25a64b6401a80e305f6397c2168e51077e427c83a864f0e8a1b6432c807900ee200200cc33100de0b5405a82d30426415448d87b70f8608ec00480191f3e3cc4029c3ad2499006616a80b505a6084c82a891b0f7e1e0c1928019007e10b4004840b0b0e3e6201fc0090816034474488ab1f390066004840b1c4500260048063003201cca2640198012018c039803f01520f3c21d807b010a0a5c00c829b0e5e14ba00cc063001200fc0548085052e0cf422883cf07d20064109823f045a03c417680530af606ec1b040638032018c04c82c3235102660318331048a0034193833500ea004c23484ba80c70024031857b0132028c109823f0036070450882132196134a04cc00900c6084c11f8019010a08c4146822d0af60b4404c81bb11be028e00992a48133014c0089164810b006405c40638032018c10982ed01e60024020823f0a3e06748df8245045e07e40af40638032084c04c8008803300241838213057e08fc00d82cb05920d9415280190d6a018c00083c90d72050c50c90c3003601d411182a3141a282417e913c80c71ad4109823f00ab430c0c5401984260afc11f82cb0592021402a83b707020e2c14b87f10032018c5148a7880c747841e48213047e006c84e807509c629e42cf8cd700c63f1a02ac08504260afc11f824505460b5c11882bf05920b2c02a834d06960ae4109829f017a29e497a80b680ab004c1098009053e01cc11f801b24760e4c0fc89fb147a029c2948055036202ca042c2bf010a030c1da838107160a5c06a401985960afc00c80a281ab084c11f91e10786144c13540c3810a084c15f823f048a0b5c10982bf047e08c410982bf047e006c2b580bd84260afc11f801b05961abc38d836a810b0b2410982bf047e0b2c158822d060a0a8c1cf8213047e006c19282170f7a1fdc17782a3074e0c7418f89f10752138c8f08fe300c7084c004823f003601d4229844b085a084c004807320aa0c9410b87bd10da1edc416881f054a18447b390290652347474280631bd5006600c8f5480ab29d41ef840b078900260048055052e035411d82c505860c9c19a8213016a195401b821b0f6e1f0c05a827b001a004c1ad873d01ae021406180bd09c6493425b8e7e81af3f4429286e10115021606b8287010a138c25f84bd01f614b409240d7801a01d41408b0281ab084c02a823f045a006c14b8ff100ea033e234835881930ddc1ad405581920cc41224017802e0152065c9a7036d03260048082817346fc122400985920b2c1fd82bf0172002421b843f23c2) (ReplayFast.packedGroup 6 0x230c07840298426000c11f8073002a00240148603291a10c476c4023805600540118213005a000c11f80090c060a141098655044a4f52016ce47080a398a015c023002a389a011c0051d96008c1098003047e006c00a8b730d6a01d418a8055014100a61fb901e8047001476580090006084c172823f00360014a4e8547003a4bd43018297051606440118060803b36d400ac01d002a0fea011c07500fa0dac2348411083a004c199832106c607ba00ec005002a00ac9fb87b70f92000c109823f00360074014803b01e2036c0c7811903320a8c1178245053e008c07d838d04f601a4507824d196100a600e821300060054014827b1106102c1ff80468053000c041401d800a00741098003110609ec36282df002a0ffc00180af008d007600a80030012084c11f86031fe9005e4418044802b102c002800900062c5c109823f003601d41b58469254e004c19d81ef0666141c00a82a300fa0d642168fc0802b004c1c580b1014a424425d4005800a005c0018015010e050435c4017881600142048eb4800b000c109823f000a005c1e584051f62389c7508cd7022e40f200bc00523de005c0028213000608fc001801b0012102c6da81851f8e3e7c66b842d028240f4826848f02a5005e00e800587fe00140018213001200ac11f801b042a1efc3c88ff123f247cc4908ff5028212dc2058603030a1dcc245827b110610d402340058426000c004823f000a10b40c28a79156e050400ac003042608fc00d803c800b4784039821300060024174844722ca00442b6823f002a001435386a10b7614642c8859709ee005c53c400580e6084c001800905d2111c00a80050ada00ac11f801b042a1efc3c1802919ae165c865948d2122107c2be80750692125c29d848f0a1a495471540298006084c00482e914f2004c8ae8017a03621441f040158426000c00482e9047e0f2455b859721965234848841f02ba0d22002c213000600241749165002215b400a801723c2001200bc21300060024174823f0d4e1a842dd85190b22165c27b8a79203603942df40058426000c00482e9099608fc00d863f05c60d940028a792196424458a8ae1038a2bda00ac0210006084c004823f07920fd400a8597219652343019091083e0a5c28c8128802b18447524005854604a2001c003000a005405a83fd1bb500561ff8003866202d400180051b4e08ec79f90150056084c32a80290435001600b800505a6005402c826f116e1ef443682d900060cd428183fb001200b42718909096e0fb41c28ff90c42192a00bc00505a6005402c826f116e1edc16c80030012358c6d4804f1a9e136c0018015000a0b4c02c82d91b52478c06380fc802b001416c801500564fdc3df881b05a6000c19a850307f61014016848515960dcc1dd8ff8802b000c00282d3002a00b41fd4015800a0b640048015023a000c05a844101020faa00ac00505a6084c001801705b2102c00a8e45081201aa00ac02d0812402a002c003002a001419a850312423fd41fd849309c612dc1fe8dc6800b0054001800505aa369430880b50006084c02c80e900e900160048003002a358c6888005042600dc9fb87bd10da1edc2b682031b5218844548da3086a36741df85a910aa08ec6d2858b1a7d00561ff8014806301940a240158662000c0378015047604cc79e804d000600247c980e304763cf4109803727ee1edc3f1856d0662091413d81bd0a820abc19c801984b60daa00ac00308163a7a002c0050006002400c82e7002a00c455390b10f62124c1fd83fd1baa371c06e8db280630ff468e401587fe0016018800319ea34440048d63003201640bd8213006e4fdc3df87911622369400b823b1a7e162c67a817b0f721d9c3dd88650f7e1e0c3db87c30ada1b7475e8177019a00140368015045500c60188003042600dc9fb87bf0032248400b87830816012402e40318006102c722401985aa000c01a80191b4a03043d88cfe80330ffc16a8019066201bc11d8213000600dc9fb87b70fc615b405a80091c8a3cf446c8f93009a0ce40718c1d1ff6091487a827b008d006600183ff1d3d000e00c83b90006002400c86e705cd0066001823b016a0c4c109801900b2280c0298d451bb633fc2b688b70f7a21b403182d9008237743708031005a373c2438dc7085a03d43ee8dbe8063377437088b70f7621943de88050f7e1e0c018856d001235bc5178dd50302229c01f8095012e0dfc29f90d50cd1018e00c8053016a376c0018cff221227846df842d016a44241098a0307cd014e10980b500060064501833506620c4c00488310f7a21b440280531a0235c4038810305b201dc016806280ef377c31080591bae1c440c082f706fe0df441e834f0672053c1604071803202d40298d010426000c501856700b2347c0bd80711bae10b41258dc080e302d400c80531a02000c68f8213140608ca029c003042602d400c8a03026500fe07e88e91bb1006600180b5042600ac2058b3f042a1efc3c18019023e02d4731805d007e00b475f804982f6495201fc0b51cc60174826818124a9006611d840b016a000c1098b3f00ba0064024802b042a1eec43287bd10da1edc3e1831300a6102c05a800304262cfc00c803f009200ac10a87bf0f06102402e8eb50dba01c4216902a8093102472c403f8816000c02e802b016a)) (q (ReplayFast.packedGroup 5 0x1fc00587ad058e00340078025000e173c2cf90530c82001c00d8fc71e963afc0898f9e801b0034008809d00ca064a008c0330009003e04e8065041a1afc0ac804b004100360c1806513ed00260028003004a006c04f90d90ebe07fc2c680b1001a00243d682c705ba0004271808d001e02747088020801f0094003801b0b9e1a1c6b88ddb1a8e0bc412b400d800a000c012801b013e43641c5875f03fe163405880090f5a0b74000800f013a0c640068178801f001c2e7868713e227da004c00b0007001400182390162002400290d90716000c0ff875f0f5a01841e480ab01220222004c0050156003a001c005047e027c86c8009059200b40014009800a02c40558075062a02242cf8008801f0c540448319061a003645f84e2801300440068141001100160028017001e0054037856b061d00560078239075a008c00a85931dae0ac40214015843e08e40978019044200540158b0f077a0074013801e801f00a4007840b002100a600b818b047d005e014830f002d00a600b806f00ea00bc067401783820eb400b8029000500be11c8b27059e30aa002c0b5000900b613d860280570e0c022401f803e0112014c82f0089000e001892680474384022401d817e011200cc8f50089005615a80448023000c775400f800634a2006c0031a7100260018e70800b0cc40018335001200140068521047a254c001806f047a01cc0848ba700ea11a4033400d866a002411d806f070e0062004c003000a0024039823d12a50026001823d00120b540064009800608f44a98003047a0024006c109064e01bc00980108013000c11d8005047a0afc1698a3500063e8c0378009124e2b2c216800d08162b443088d3d1a0a1254010400d800641546ff8d391e16003c06884631fb1002682a800d08160022008c2e101920182007c0031bfe34e47388ec91dc2031478540098006415469e8d0519da349c0048d36801b000c6ff8e711e463b8478d8009894e017a002c331000608f4002915f1e29001619a8245001a1362001c00f0426000c11f8005000200243018cc9052e07040c5400f801e0fc4001800f042608fc00d808f06d5003e7fa80151d96084c001823f00120b8c00a91650022003c2bd801b06d6004c8e192a70aca0dc412283b701620f04017856f03ed0056004800304260ba411f801b293a152c02d836b048a4a9c8f080b1220e10b41ed80a4800b001418b8005002601440018005060e00547f8800304260024009823f05d2015c0038075060e11a48fc8cbf0c060ccc18a82970c8204d200ac005060e3fd2002c02300520054002801d0116084c001823f0012165c30192f50516) (q (ReplayFast.packedGroup 2 0x1c000800900620272004c0050026006c86c80b100160b1c234803906120c2c1f983d70b29000600280130006001c012809f21b20e2c3af81ff0b1a00242cf800b0f5a0b1c16e80011ade34746ee8553158900260a280f9029602b404d88a4800f001400180250036027c86c838b06ca1d7c0ff858d0012) (ReplayFast.packedGroup 0 0x50662001486180030026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30899 : (runProg 6 (evenMask 217) (s30899,get4 s30899 0) p30899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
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
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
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
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h68 h76 h84 h86 h88 h90 h102 h104 h106 h112 h116
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u100 := (R u36 Z1818 36)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s30899 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,Z7755,(R u1 Z4 1)⟩,⟨Z811,(R Z4918 u76 76),Z811,Z811⟩,⟨(R u36 Z1832 36),(R Z5955 u68 68),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u127 Z2847 127),Z6915,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1153 u24 24),(R Z5086 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2134 u106 106),(R Z6282 u116 116),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3071,Z7071,Z3071,Z3071⟩⟩,⟨⟨Z455,Z4318,Z455,Z455⟩,⟨Z1366,(R Z5372 u86 86),Z1366,Z1366⟩,⟨(R Z2345 u111 111),(R Z6729 u68 68),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3220,(R Z7254 u116 116),Z3220,Z3220⟩⟩,⟨⟨Z691,Z4765,Z691,Z691⟩,⟨(R u90 Z1527 90),Z5661,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R Z2593 u116 116),(R Z6825 u68 68),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3376,Z7481,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R Z7791 u116 116),(R u65 Z31 65)⟩,⟨(R u90 (R u84 Z905 84) 90),(R Z4958 u76 76),(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R u102 Z1901 102),(R Z6007 u68 68),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u49 Z2921 49),Z6960,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z284,Z3880,Z284,Z284⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5141 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2152,Z6471,Z2152,Z2152⟩,⟨Z3100,Z7135,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z517 15),(R Z4486 u106 106),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1418 u20 20) u26 26),(R Z5410 u86 86),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u112 Z2390 112),(R Z6747 u68 68),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨(R u63 Z3239 63),(R Z7290 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z712,Z4810,Z712,Z712⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5733 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2669 u20 20),(R Z6843 u68 68),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3451,Z7632,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3722,Z7842,(R u65 Z70 65)⟩,⟨Z1023,(R (R Z5005 u76 76) u106 106),Z1023,Z1023⟩,⟨(R (R u102 Z1971 102) u104 104),Z6058,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2977,Z6995,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z341 79),(R Z4024 u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1316 90),Z5184,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2235,(R Z6559 u116 116),Z2235,Z2235⟩,⟨(R u63 Z3140 63),(R Z7171 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z579,(R Z4654 u106 106),Z579,Z579⟩,⟨Z1465,(R Z5493 u106 106),Z1465,Z1465⟩,⟨(R u49 Z2515 49),(R Z6773 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,Z7361,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z732 15),Z4851,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5823,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2744 113),(R Z6861 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3496,(R Z7682 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z146,Z3797,Z146,Z146⟩,⟨Z1081,(R Z5045 u76 76),Z1081,Z1081⟩,⟨(R Z2029 u111 111),Z6170,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u63 Z3019 63),Z7033,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z411 1),Z4158,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 Z1334 90),(R (R Z5345 u86 86) u106 106),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u112 Z2274 112),Z6698,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3195,(R Z7224 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z646 79),(R Z4738 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1497,Z5630,Z1497,Z1497⟩,⟨(R u49 Z2542 49),(R Z6806 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,Z7434,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z752 79),Z4889,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1812 u100 100),(R Z5852 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u102 Z2782 102),Z6884,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3543,Z7722,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,Z7759,(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4939 u76 76) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z5963 u68 68),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨Z2855,(R Z6929 u116 116),Z2855,Z2855⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R u88 Z1159 88),Z5116,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2140,Z6303,Z2140,Z2140⟩,⟨Z3082,(R Z7104 u116 116),Z3082,Z3082⟩⟩,⟨⟨Z466,Z4338,Z466,Z466⟩,⟨Z1388,(R Z5394 u86 86),Z1388,Z1388⟩,⟨Z2355,(R Z6733 u68 68),Z2355,Z2355⟩,⟨Z3224,Z7263,Z3224,Z3224⟩⟩,⟨⟨Z695,(R Z4787 u86 86),Z695,Z695⟩,⟨(R u90 Z1533 90),(R Z5690 u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2597 49),(R Z6829 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,(R Z7487 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3668,(R Z7805 u116 116),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),(R Z4964 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1911,(R Z6014 u68 68),Z1911,Z1911⟩,⟨(R u49 Z2932 49),Z6972,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3885,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1256 u26 26),Z5147,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2156,Z6494,Z2156,Z2156⟩,⟨Z3110,(R Z7149 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z529 15),Z4510,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u90 Z1424 90),(R Z5436 u106 106),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u112 Z2492 112),(R Z6752 u68 68),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨(R u63 Z3247 63),Z7295,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z717,Z4830,Z717,Z717⟩,⟨(R Z1627 u24 24),Z5738,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2706 49),(R Z6847 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3456,Z7642,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3741,(R Z7847 u116 116),(R u1 Z89 1)⟩,⟨Z1037,(R Z5011 u76 76),Z1037,Z1037⟩,⟨(R (R u102 Z1976 102) u104 104),Z6078,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2989 u26 26),Z7000,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z349,Z4042,Z349,Z349⟩,⟨(R u90 Z1320 90),Z5191,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2241 u111 111),(R Z6590 u116 116),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3154 127),(R Z7185 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z586,Z4674,Z586,Z586⟩,⟨Z1478,Z5506,Z1478,Z1478⟩,⟨(R u113 Z2526 113),(R Z6780 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),Z7390,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z737 15),Z4856,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5830,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2755,(R Z6872 u68 68),Z2755,Z2755⟩,⟨Z3517,(R Z7686 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z194,Z3816,Z194,Z194⟩,⟨Z1085,(R Z5054 u76 76),Z1085,Z1085⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z6223 u116 116),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u63 Z3035 63),Z7038,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4186,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1338 90),(R Z5351 u86 86),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2312,(R Z6707 u116 116),Z2312,Z2312⟩,⟨Z3199,Z7234,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4744 u76 76) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1503,(R Z5636 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2546 49),(R Z6812 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,(R Z7441 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z759 15),Z4897,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1817,Z5866,Z1817,Z1817⟩,⟨(R u102 Z2793 102),Z6897,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3560,(R Z7727 u116 116),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R Z7763 u116 116),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,(R Z5982 u68 68),Z1871,Z1871⟩,⟨(R u40 Z2871 40),Z6935,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R Z269 u38 38),Z3868,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1168,Z5126,Z1168,Z1168⟩,⟨Z2144,(R Z6338 u116 116),Z2144,Z2144⟩,⟨Z3087,Z7117,Z3087,Z3087⟩⟩,⟨⟨(R Z482 u26 26),Z4350,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1393,(R (R Z5398 u86 86) u106 106),Z1393,Z1393⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6738 u68 68),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3228,Z7281,Z3228,Z3228⟩⟩,⟨⟨Z703,(R Z4794 u86 86),Z703,Z703⟩,⟨(R u90 Z1545 90),Z5700,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2633 113),(R Z6834 u68 68),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3418,Z7586,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,(R Z7816 u116 116),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),(R (R Z4984 u76 76) u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1957 102),(R Z6022 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u113 Z2947 113),(R Z6979 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z314 15),(R Z3974 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1262 90),Z5169,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2211,(R Z6523 u116 116),Z2211,Z2211⟩,⟨(R Z3119 u116 116),Z7162,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z551 79),Z4532,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5457 u106 106),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6756 u68 68),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨(R u127 Z3252 127),Z7330,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z721,Z4836,Z721,Z721⟩,⟨(R Z1631 u24 24),Z5750,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2719 49),(R Z6852 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3463,Z7650,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3756,Z7851,(R u1 Z103 1)⟩,⟨Z1063,(R Z5033 u76 76),Z1063,Z1063⟩,⟨(R u40 Z1981 40),Z6094,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u90 Z2995 90),(R Z7013 u116 116),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4062 u76 76),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R u90 Z1324 90),(R (R Z5320 u86 86) u106 106),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2246,Z6658,Z2246,Z2246⟩,⟨(R u127 Z3165 127),Z7192,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z590,Z4699,Z590,Z590⟩,⟨Z1482,(R Z5591 u106 106),Z1482,Z1482⟩,⟨(R u113 Z2531 113),(R Z6784 u68 68),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R Z7420 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4877,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5837,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2771,(R Z6876 u68 68),Z2771,Z2771⟩,⟨Z3528,Z7692,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3827,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1095,(R Z5075 u86 86),Z1095,Z1095⟩,⟨Z2107,Z6246,Z2107,Z2107⟩,⟨(R u127 Z3050 127),(R Z7050 u116 116),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4270 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R Z5361 u86 86),Z1343,Z1343⟩,⟨Z2326,(R Z6719 u68 68),Z2326,Z2326⟩,⟨Z3203,Z7238,Z3203,Z3203⟩⟩,⟨⟨Z669,(R Z4749 u76 76),Z669,Z669⟩,⟨Z1510,Z5645,Z1510,Z1510⟩,⟨(R u49 Z2550 49),(R Z6816 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,Z7451,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z4905 u76 76) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 (R u36 Z1823 36) 40),Z5883,(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u63 Z2814 63),Z6902,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3578,Z7736,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3637,Z7768,(R u65 Z25 65)⟩,⟨(R Z887 u20 20),(R (R Z4950 u76 76) u86 86),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1896 u38 38),(R Z5994 u68 68),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u88 Z2900 88),(R Z6943 u116 116),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R Z273 u38 38),Z3876,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5135,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2148,(R Z6439 u116 116),Z2148,Z2148⟩,⟨Z3094,Z7131,Z3094,Z3094⟩⟩,⟨⟨(R u90 Z491 90),Z4426,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1404,(R Z5403 u86 86),Z1404,Z1404⟩,⟨(R u102 Z2382 102),(R Z6743 u68 68),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3234 63),Z7286,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z708,Z4801,Z708,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5727,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2645 u116 116),(R Z6838 u68 68),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3434,(R Z7609 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R Z7837 u116 116),(R u1 Z45 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z4991 u76 76),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R u102 Z1967 102),Z6030,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2956 113),Z6987,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3998,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1268 90),(R Z5175 u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2218,Z6539,Z2218,Z2218⟩,⟨(R Z3123 u116 116),Z7166,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R Z562 u76 76),Z4550,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1447,Z5485,Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R (R Z6761 u68 68) u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z7351,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4842 u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1655,(R Z5818 u106 106),Z1655,Z1655⟩,⟨(R u113 Z2733 113),(R Z6857 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3489,(R Z7664 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1071 u86 86),(R (R Z5037 u76 76) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2024 u104 104) u111 111),Z6127,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u90 Z3006 90),(R Z7028 u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4127 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R u90 Z1330 90),(R Z5325 u86 86),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u36 Z2256 36),Z6670,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3182,Z7198,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z621 15),Z4726,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1493,(R Z5601 u106 106),Z1493,Z1493⟩,⟨(R u113 Z2537 113),(R Z6789 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7430,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4884 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 Z1775 36),(R Z5844 u106 106),(R u36 Z1775 36),(R u36 Z1775 36)⟩,⟨(R Z2777 u38 38),(R Z6880 u68 68),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3536,Z7700,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3845,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1102 u24 24),(R (R Z5081 u86 86) u106 106),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2122,Z6262,Z2122,Z2122⟩,⟨(R u127 Z3061 127),Z7062,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4302 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,(R Z5367 u86 86),Z1355,Z1355⟩,⟨Z2340,(R Z6725 u68 68),Z2340,Z2340⟩,⟨Z3212,Z7246,Z3212,Z3212⟩⟩,⟨⟨Z686,Z4756,Z686,Z686⟩,⟨Z1520,Z5652,Z1520,Z1520⟩,⟨(R u113 Z2574 113),(R Z6820 u68 68),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3353,Z7459,Z3353,Z3353⟩⟩,⟨⟨(R u112 (R u79 Z788 79) 112),(R Z4910 u76 76),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R u36 Z1828 36),Z5907,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2837 127),Z6908,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3589,Z7740,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3601,(R Z7756 u116 116),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4919 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1833 36),(R Z5958 u68 68),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u127 Z2849 127),Z6916,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3858,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1154 u24 24),(R Z5087 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2137,Z6286,Z2137,Z2137⟩,⟨Z3073,Z7072,Z3073,Z3073⟩⟩,⟨⟨Z459,Z4322,Z459,Z459⟩,⟨Z1381,(R (R Z5390 u86 86) u106 106),Z1381,Z1381⟩,⟨(R Z2347 u111 111),(R Z6730 u68 68),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3221,Z7255,Z3221,Z3221⟩⟩,⟨⟨Z692,Z4767,Z692,Z692⟩,⟨Z1529,Z5662,Z1529,Z1529⟩,⟨Z2594,(R (R Z6826 u68 68) u116 116),Z2594,Z2594⟩,⟨Z3378,(R Z7483 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,Z7792,(R u65 Z34 65)⟩,⟨Z917,(R (R Z4959 u76 76) u106 106),Z917,Z917⟩,⟨(R u102 Z1905 102),(R Z6009 u68 68),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2927 49),(R Z6968 u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3881,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5143,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2153,Z6479,Z2153,Z2153⟩,⟨Z3101,Z7136,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z518 15),Z4494,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5415 u86 86),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6748 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7291 u116 116),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z714,Z4811,Z714,Z714⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5735 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2700,(R Z6844 u68 68),Z2700,Z2700⟩,⟨Z3452,Z7638,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3733,(R Z7843 u116 116),(R u65 Z71 65)⟩,⟨Z1025,(R Z5007 u76 76),Z1025,Z1025⟩,⟨(R (R u102 Z1972 102) u104 104),Z6063,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2986,Z6996,Z2986,Z2986⟩⟩,⟨⟨(R u79 Z343 79),Z4026,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1317 90),Z5185,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2236 u111 111),Z6566,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u127 Z3151 127),Z7172,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z580,(R Z4661 u106 106),Z580,Z580⟩,⟨Z1469,Z5494,Z1469,Z1469⟩,⟨(R u49 Z2518 49),(R Z6775 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3265 63),(R Z7374 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z733 15),(R Z4852 u106 106),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5825,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2745 113),(R Z6862 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3498,Z7683,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z152,Z3810,Z152,Z152⟩,⟨Z1082,(R Z5048 u76 76),Z1082,Z1082⟩,⟨(R u40 (R u36 Z2036 36) 40),Z6190,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u63 Z3023 63),(R Z7034 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4162 u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1335 90),(R Z5347 u86 86),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z6702 u116 116),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3196,Z7227,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z647 79),(R Z4739 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1499,Z5631,Z1499,Z1499⟩,⟨(R u49 Z2543 49),(R Z6808 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,Z7438,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z754 79),Z4893,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1813 u100 100),Z5854,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u102 Z2787 102),Z6886,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3553,(R Z7724 u116 116),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R Z7760 u116 116),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4940 u76 76) u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R Z5966 u68 68),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨Z2859,Z6930,Z2859,Z2859⟩⟩,⟨⟨Z261,Z3863,Z261,Z261⟩,⟨(R u88 Z1161 88),Z5122,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2141,Z6306,Z2141,Z2141⟩,⟨Z3084,Z7108,Z3084,Z3084⟩⟩,⟨⟨Z472,(R Z4341 u106 106),Z472,Z472⟩,⟨Z1389,(R Z5395 u86 86),Z1389,Z1389⟩,⟨Z2358,(R Z6735 u68 68),Z2358,Z2358⟩,⟨Z3225,(R Z7269 u116 116),Z3225,Z3225⟩⟩,⟨⟨Z696,(R Z4788 u86 86),Z696,Z696⟩,⟨(R u90 Z1538 90),(R Z5692 u106 106),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2598 49),(R Z6830 u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,Z7488,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3670,(R Z7809 u116 116),(R u1 Z38 1)⟩,⟨(R Z941 u20 20),(R Z4965 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1923,(R Z6015 u68 68),Z1923,Z1923⟩,⟨(R u113 Z2940 113),Z6976,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨(R Z1257 u26 26),(R Z5165 u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2159,Z6519,Z2159,Z2159⟩,⟨Z3113,Z7158,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z530 15),Z4522,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u84 Z1425 84),Z5442,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u112 Z2493 112),(R Z6753 u68 68),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨(R u127 Z3248 127),Z7296,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z718,(R Z4831 u106 106),Z718,Z718⟩,⟨(R Z1628 u24 24),Z5744,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2707 49),(R Z6848 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3458,Z7643,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3745,Z7848,(R u1 Z90 1)⟩,⟨Z1038,(R (R Z5029 u76 76) u106 106),Z1038,Z1038⟩,⟨Z1977,(R Z6089 u116 116),Z1977,Z1977⟩,⟨(R Z2990 u26 26),Z7005,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z353,Z4046,Z353,Z353⟩,⟨(R u90 Z1321 90),Z5192,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2242,(R Z6591 u116 116),Z2242,Z2242⟩,⟨(R u127 Z3162 127),Z7189,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z587,Z4676,Z587,Z587⟩,⟨Z1479,Z5507,Z1479,Z1479⟩,⟨(R u113 Z2527 113),(R Z6781 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),(R Z7395 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4857,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1712,Z5831,Z1712,Z1712⟩,⟨Z2762,(R Z6873 u68 68),Z2762,Z2762⟩,⟨Z3521,Z7687,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3817,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1086,(R Z5055 u76 76),Z1086,Z1086⟩,⟨Z2083,Z6234,Z2083,Z2083⟩,⟨(R u63 Z3037 63),Z7043,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4254 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1339 90),(R Z5352 u86 86),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2316,(R Z6713 u68 68),Z2316,Z2316⟩,⟨Z3200,(R Z7235 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),(R Z4745 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1504,(R Z5637 u106 106),Z1504,Z1504⟩,⟨(R u49 Z2547 49),(R Z6813 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3323,Z7442,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z760 15),Z4901,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 (R u36 Z1819 36) 40),Z5867,(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u102 Z2796 102),(R Z6898 u116 116),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3561,Z7728,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,Z7765,(R u65 Z22 65)⟩,⟨Z864,(R (R Z4946 u76 76) u86 86),Z864,Z864⟩,⟨(R Z1892 u38 38),(R Z5986 u68 68),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u40 Z2873 40),Z6936,(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R Z270 u38 38),Z3873,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1171,Z5127,Z1171,Z1171⟩,⟨Z2145,(R Z6339 u116 116),Z2145,Z2145⟩,⟨Z3091,(R Z7125 u116 116),Z3091,Z3091⟩⟩,⟨⟨(R Z483 u26 26),Z4358,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1394,(R (R Z5400 u86 86) u106 106),Z1394,Z1394⟩,⟨(R u112 (R u102 Z2376 102) 112),(R Z6739 u68 68),(R u112 (R u102 Z2376 102) 112),(R u112 (R u102 Z2376 102) 112)⟩,⟨Z3229,Z7282,Z3229,Z3229⟩⟩,⟨⟨Z704,(R Z4796 u86 86),Z704,Z704⟩,⟨(R Z1550 u86 86),Z5706,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2634 113),(R Z6835 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,(R Z7594 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,Z7817,(R u1 Z42 1)⟩,⟨(R u84 Z951 84),(R Z4986 u76 76),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1958 102),(R Z6023 u68 68),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u113 Z2952 113),Z6980,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3978,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1264 90),Z5170,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2212,Z6526,Z2212,Z2212⟩,⟨Z3120,Z7163,Z3120,Z3120⟩⟩,⟨⟨(R u79 Z555 79),Z4534,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1433 90),Z5462,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6758 u68 68),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨(R u127 Z3253 127),Z7332,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z722,Z4837,Z722,Z722⟩,⟨(R u88 Z1643 88),Z5751,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2727 113),(R (R Z6853 u68 68) u116 116),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3464,Z7651,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R Z7852 u116 116),(R u1 Z104 1)⟩,⟨Z1064,(R Z5034 u76 76),Z1064,Z1064⟩,⟨Z2015,Z6098,Z2015,Z2015⟩,⟨(R u90 Z2998 90),Z7023,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u40 Z368 40),(R Z4118 u76 76),(R u40 Z368 40),(R u40 Z368 40)⟩,⟨(R u90 Z1326 90),(R Z5321 u86 86),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u36 Z2250 36),Z6659,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R u127 Z3166 127),Z7193,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z591,Z4701,Z591,Z591⟩,⟨Z1490,Z5595,Z1490,Z1490⟩,⟨(R u113 Z2533 113),(R Z6785 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 (R u112 Z3293 112) 127),Z7421,(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4880,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1765,(R Z5838 u106 106),Z1765,Z1765⟩,⟨(R Z2774 u38 38),(R Z6877 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3530,(R Z7694 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3830,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1096,(R Z5076 u86 86),Z1096,Z1096⟩,⟨Z2108,Z6250,Z2108,Z2108⟩,⟨(R u127 Z3051 127),Z7051,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4286 u86 86) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,(R Z5362 u86 86),Z1344,Z1344⟩,⟨Z2327,(R Z6720 u68 68),Z2327,Z2327⟩,⟨Z3208,Z7243,Z3208,Z3208⟩⟩,⟨⟨Z671,(R Z4750 u76 76),Z671,Z671⟩,⟨Z1514,Z5646,Z1514,Z1514⟩,⟨(R u49 Z2551 49),(R Z6817 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,Z7452,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z766 15),(R Z4906 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 (R u36 Z1824 36) 40),Z5891,(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u63 Z2815 63),Z6905,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3581,Z7737,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3639,(R Z7784 u116 116),(R u65 Z26 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R Z4951 u76 76) u86 86),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1897,(R Z5998 u68 68),Z1897,Z1897⟩,⟨(R (R Z2906 u104 104) u116 116),Z6944,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z275,Z3877,Z275,Z275⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5136,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2149,Z6454,Z2149,Z2149⟩,⟨Z3095,Z7132,Z3095,Z3095⟩⟩,⟨⟨(R u90 Z502 90),Z4466,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1413,(R Z5405 u86 86),Z1413,Z1413⟩,⟨(R u102 Z2383 102),(R Z6744 u68 68),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3235 63),(R Z7287 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z709,Z4805,Z709,Z709⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5729,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u36 Z2655 36),(R Z6839 u68 68),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3436,(R Z7624 u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3716,Z7839,(R u65 Z66 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5000 u76 76),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u102 Z1968 102),Z6038,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2958 113),(R Z6989 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4002,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1273,(R Z5176 u106 106),Z1273,Z1273⟩,⟨Z2219,Z6547,Z2219,Z2219⟩,⟨Z3124,(R Z7167 u116 116),Z3124,Z3124⟩⟩,⟨⟨Z567,(R Z4621 u106 106),Z567,Z567⟩,⟨Z1452,(R Z5489 u106 106),Z1452,Z1452⟩,⟨(R u49 Z2510 49),(R Z6762 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),Z7356,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4846,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5820 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2738 113),(R Z6858 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3491,Z7674,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1072 u86 86),(R (R Z5039 u76 76) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6130,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u90 Z3009 90),Z7029,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4130,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u90 Z1331 90),(R Z5326 u86 86),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u36 Z2257 36),(R Z6679 u116 116),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3186,(R Z7199 u116 116),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z622 15),Z4730,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1494,Z5603,Z1494,Z1494⟩,⟨(R u113 Z2538 113),(R (R Z6790 u68 68) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3297 127),(R Z7431 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4886 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1791,(R Z5845 u106 106),Z1791,Z1791⟩,⟨(R Z2778 u38 38),(R (R Z6881 u68 68) u116 116),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3538,(R Z7702 u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3847,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,(R Z5082 u86 86),Z1129,Z1129⟩,⟨(R Z2130 u106 106),Z6270,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3062 127),Z7064,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4303 u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1356,(R Z5368 u86 86),Z1356,Z1356⟩,⟨(R Z2342 u111 111),(R Z6726 u68 68),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3214,Z7248,Z3214,Z3214⟩⟩,⟨⟨Z688,Z4757,Z688,Z688⟩,⟨(R Z1521 u26 26),Z5655,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u113 Z2575 113),(R Z6821 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3372,(R Z7465 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z792 79),(R Z4913 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u40 (R u36 Z1829 36) 40),Z5931,(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u127 Z2840 127),Z6911,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3591,(R Z7745 u116 116),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3602,Z7757,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4920 u76 76),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u36 Z1834 36),(R Z5959 u68 68),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2850 127),Z6921,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3859,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1156 88),(R Z5095 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2138,Z6290,Z2138,Z2138⟩,⟨Z3075,(R Z7079 u116 116),Z3075,Z3075⟩⟩,⟨⟨Z460,Z4326,Z460,Z460⟩,⟨Z1382,(R Z5391 u86 86),Z1382,Z1382⟩,⟨Z2348,(R Z6731 u68 68),Z2348,Z2348⟩,⟨Z3222,Z7256,Z3222,Z3222⟩⟩,⟨⟨Z693,(R Z4784 u86 86),Z693,Z693⟩,⟨Z1530,(R Z5680 u106 106),Z1530,Z1530⟩,⟨(R u49 Z2595 49),(R Z6827 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3380,Z7484,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3665,(R Z7794 u116 116),Z35⟩,⟨Z934,(R Z4961 u76 76),Z934,Z934⟩,⟨(R u102 Z1906 102),(R Z6011 u68 68),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2929 49),Z6969,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u102 Z288 102),Z3882,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1235,Z5145,Z1235,Z1235⟩,⟨Z2154,(R Z6482 u116 116),Z2154,Z2154⟩,⟨Z3107,(R Z7142 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z519 15),Z4502,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1421 90),(R Z5416 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6749 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),Z7292,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z715,Z4812,Z715,Z715⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5736 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2701 49),(R (R Z6845 u68 68) u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3454,(R Z7640 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3735,Z7845,(R Z87 u68 68)⟩,⟨Z1031,(R Z5009 u76 76),Z1031,Z1031⟩,⟨(R (R u102 Z1973 102) u104 104),Z6067,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2987 u26 26),(R Z6998 u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),Z4030,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1318 90),Z5186,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R Z2238 u111 111),Z6570,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3152 127),Z7173,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z581,(R Z4662 u106 106),Z581,Z581⟩,⟨Z1470,Z5500,Z1470,Z1470⟩,⟨(R u49 Z2524 49),(R (R Z6776 u68 68) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),Z7387,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4853,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5827,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2750,(R Z6870 u68 68),Z2750,Z2750⟩,⟨Z3500,Z7684,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3813,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1083,(R Z5049 u76 76),Z1083,Z1083⟩,⟨(R u40 (R u36 Z2037 36) 40),Z6194,(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u63 Z3024 63),(R Z7035 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4170,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1336 90),(R Z5349 u86 86),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2295,(R Z6703 u116 116),Z2295,Z2295⟩,⟨Z3197,Z7229,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z648 79),(R Z4740 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1500,(R Z5633 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2544 49),(R Z6809 u68 68),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,Z7439,Z3319,Z3319⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z4895,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1814 u100 100),Z5855,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2790,Z6891,Z2790,Z2790⟩,⟨Z3555,Z7725,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,Z7761,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4941 u76 76) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u36 Z1838 36),(R Z5970 u68 68),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2860,Z6933,Z2860,Z2860⟩⟩,⟨⟨Z264,Z3864,Z264,Z264⟩,⟨(R u88 Z1162 88),Z5124,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2142,Z6311,Z2142,Z2142⟩,⟨Z3085,Z7114,Z3085,Z3085⟩⟩,⟨⟨Z474,(R Z4342 u106 106),Z474,Z474⟩,⟨Z1390,(R Z5396 u86 86),Z1390,Z1390⟩,⟨Z2367,(R Z6736 u68 68),Z2367,Z2367⟩,⟨Z3226,Z7279,Z3226,Z3226⟩⟩,⟨⟨Z697,(R Z4791 u86 86),Z697,Z697⟩,⟨(R u90 Z1539 90),Z5693,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2610 49),(R Z6831 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,Z7567,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3697,(R Z7812 u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z948 84),(R Z4979 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1955 102),(R (R Z6018 u68 68) u116 116),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2943 113),Z6977,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3895,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1259 u26 26),Z5166,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2189,(R Z6521 u116 116),Z2189,Z2189⟩,⟨Z3116,Z7159,Z3116,Z3116⟩⟩,⟨⟨(R u15 Z531 15),(R Z4526 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1427,(R Z5447 u106 106),Z1427,Z1427⟩,⟨(R u112 Z2499 112),(R Z6754 u68 68),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨(R u127 Z3249 127),(R Z7304 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z719,Z4833,Z719,Z719⟩,⟨Z1629,Z5745,Z1629,Z1629⟩,⟨(R u49 Z2712 49),(R Z6850 u68 68),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3460,Z7648,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3746,(R Z7849 u116 116),(R u1 Z91 1)⟩,⟨Z1046,(R Z5030 u76 76),Z1046,Z1046⟩,⟨(R u40 Z1978 40),(R Z6090 u116 116),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R Z2991 u26 26),(R Z7006 u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4050 u76 76),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨(R u90 Z1322 90),(R Z5314 u86 86),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u36 Z2244 36),(R Z6618 u116 116),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3163 127),Z7190,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z588,Z4697,Z588,Z588⟩,⟨Z1480,Z5508,Z1480,Z1480⟩,⟨(R u113 Z2529 113),(R Z6782 u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),Z7411,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z739 15),Z4858,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1737 u38 38),Z5835,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2764,(R Z6874 u68 68),Z2764,Z2764⟩,⟨Z3524,Z7688,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3823,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1093,(R Z5056 u76 76),Z1093,Z1093⟩,⟨Z2084,Z6235,Z2084,Z2084⟩,⟨(R u127 Z3045 127),Z7047,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4262 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1340 90),(R Z5355 u86 86),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2318,(R Z6714 u68 68),Z2318,Z2318⟩,⟨Z3201,Z7236,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),(R Z4746 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1508,Z5638,Z1508,Z1508⟩,⟨(R u49 Z2548 49),(R Z6814 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,Z7444,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z761 15),Z4902,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u36 Z1821 36),Z5868,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R Z2801 u86 86),Z6899,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3572,(R Z7730 u116 116),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R Z7766 u116 116),(R u65 Z23 65)⟩,⟨(R (R Z885 u20 20) u26 26),(R (R Z4947 u76 76) u86 86),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R Z1893 u38 38),(R Z5990 u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2881 u24 24),Z6937,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z271 u38 38),Z3874,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1181,Z5130,Z1181,Z1181⟩,⟨Z2146,Z6411,Z2146,Z2146⟩,⟨Z3092,Z7127,Z3092,Z3092⟩⟩,⟨⟨(R Z484 u26 26),Z4362,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1400,(R (R Z5401 u86 86) u106 106),Z1400,Z1400⟩,⟨(R u112 Z2377 112),(R Z6740 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R u63 Z3232 63),(R Z7284 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z705,(R Z4797 u86 86),Z705,Z705⟩,⟨Z1553,(R Z5725 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2635 113),(R (R Z6836 u68 68) u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3432,Z7595,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3706,Z7833,(R u1 Z43 1)⟩,⟨(R u84 Z952 84),(R Z4988 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1959 102),(R Z6026 u68 68),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u113 Z2953 113),Z6981,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3986 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1265 90),Z5171,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2214,Z6530,Z2214,Z2214⟩,⟨(R Z3121 u116 116),(R Z7164 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u79 Z556 79),Z4542,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5463,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z6759 u68 68),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨(R u127 Z3254 127),Z7349,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z723,Z4838,Z723,Z723⟩,⟨(R u88 Z1646 88),Z5752,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2731 113),(R Z6854 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3465,(R Z7657 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1065,(R Z5035 u76 76),Z1065,Z1065⟩,⟨Z2016,Z6102,Z2016,Z2016⟩,⟨Z3002,(R Z7024 u116 116),Z3002,Z3002⟩⟩,⟨⟨(R Z374 u24 24),(R Z4125 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1327 90),(R Z5322 u86 86),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u36 Z2251 36),(R Z6662 u116 116),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3175,Z7196,Z3175,Z3175⟩⟩,⟨⟨Z618,Z4703,Z618,Z618⟩,⟨Z1491,Z5596,Z1491,Z1491⟩,⟨(R u113 Z2534 113),(R Z6787 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),Z7423,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4881,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1770 36),(R Z5840 u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2775,(R (R Z6878 u68 68) u116 116),Z2775,Z2775⟩,⟨Z3531,Z7695,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3832,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1097 u24 24),(R Z5077 u86 86),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2109,Z6254,Z2109,Z2109⟩,⟨(R u127 Z3056 127),Z7052,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4290 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1345,(R Z5365 u86 86),Z1345,Z1345⟩,⟨Z2329,(R Z6721 u68 68),Z2329,Z2329⟩,⟨Z3209,Z7244,Z3209,Z3209⟩⟩,⟨⟨Z676,(R Z4752 u86 86),Z676,Z676⟩,⟨Z1515,Z5650,Z1515,Z1515⟩,⟨(R u113 Z2572 113),(R Z6818 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3351,Z7457,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z786 79),(R Z4908 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 (R u36 Z1825 36) 40),Z5895,(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u63 Z2826 63),Z6906,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3582,(R Z7738 u116 116),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3641,(R Z7788 u116 116),(R u65 Z28 65)⟩,⟨(R Z889 u26 26),(R Z4953 u76 76),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u102 Z1899 102),(R Z5999 u68 68),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2912,Z6945,Z2912,Z2912⟩⟩,⟨⟨(R u102 Z277 102),Z3878,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5137,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2150,Z6455,Z2150,Z2150⟩,⟨Z3096,Z7133,Z3096,Z3096⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4470,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5407 u86 86),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u112 (R u102 Z2388 102) 112),(R (R Z6745 u68 68) u116 116),(R u112 (R u102 Z2388 102) 112),(R u112 (R u102 Z2388 102) 112)⟩,⟨(R u63 Z3237 63),Z7288,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z710,(R Z4806 u106 106),Z710,Z710⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5730,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u36 Z2661 36),(R Z6840 u68 68),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3437,(R Z7627 u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3718,(R Z7840 u116 116),(R u65 Z67 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5001 u76 76),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u102 Z1969 102),Z6042,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2961,Z6990,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z335 79),Z4006,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1287,(R Z5177 u106 106),Z1287,Z1287⟩,⟨Z2223,Z6551,Z2223,Z2223⟩,⟨(R u63 Z3127 63),Z7169,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z576,Z4626,Z576,Z576⟩,⟨Z1454,(R Z5491 u106 106),Z1454,Z1454⟩,⟨(R u49 Z2511 49),(R Z6763 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),(R Z7359 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4847,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5821 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2739 113),(R Z6859 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3493,(R Z7675 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1074 u86 86),(R (R Z5040 u76 76) u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6158 u116 116),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R Z3012 u106 106),Z7030,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z406,Z4142,Z406,Z406⟩,⟨(R u90 Z1332 90),(R Z5341 u86 86),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2258,(R Z6690 u116 116),Z2258,Z2258⟩,⟨Z3188,Z7200,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z634 15),(R Z4733 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1495,Z5605,Z1495,Z1495⟩,⟨(R u113 Z2540 113),(R Z6791 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7432,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4887 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,(R Z5850 u106 106),Z1808,Z1808⟩,⟨(R Z2779 u38 38),(R (R Z6882 u68 68) u116 116),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3540,(R Z7709 u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3848,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1142,(R Z5083 u86 86),Z1142,Z1142⟩,⟨(R Z2131 u106 106),Z6274,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3063 127),(R Z7065 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4306 u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1363,(R Z5370 u86 86),Z1363,Z1363⟩,⟨(R Z2343 u111 111),(R Z6727 u68 68),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3216,Z7251,Z3216,Z3216⟩⟩,⟨⟨Z689,(R Z4761 u106 106),Z689,Z689⟩,⟨(R Z1525 u26 26),(R Z5656 u106 106),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2576 113),(R Z6823 u68 68),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3373,Z7477,Z3373,Z3373⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R Z4915 u76 76),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R Z5943 u116 116),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u127 Z2841 127),Z6912,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3594,Z7746,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z7758,(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4937 u76 76) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R Z5962 u68 68),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨(R u127 Z2852 127),Z6928,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),Z5099,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2139,Z6299,Z2139,Z2139⟩,⟨Z3080,Z7080,Z3080,Z3080⟩⟩,⟨⟨Z463,Z4327,Z463,Z463⟩,⟨Z1387,(R Z5392 u86 86),Z1387,Z1387⟩,⟨Z2354,(R Z6732 u68 68),Z2354,Z2354⟩,⟨Z3223,(R Z7262 u116 116),Z3223,Z3223⟩⟩,⟨⟨Z694,(R Z4786 u86 86),Z694,Z694⟩,⟨(R u90 Z1532 90),(R Z5688 u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2596 49),(R Z6828 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3392,(R Z7486 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3666,(R Z7795 u116 116),(R u1 Z36 1)⟩,⟨Z937,(R Z4963 u76 76),Z937,Z937⟩,⟨(R u102 Z1907 102),(R Z6013 u68 68),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2930 49),Z6971,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u102 Z291 102),Z3883,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1247,Z5146,Z1247,Z1247⟩,⟨Z2155,Z6490,Z2155,Z2155⟩,⟨Z3109,Z7143,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z524 15),Z4506,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5417 u86 86),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6751 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),Z7294,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z716,Z4827,Z716,Z716⟩,⟨Z1606,(R Z5737 u106 106),Z1606,Z1606⟩,⟨(R u49 Z2705 49),(R Z6846 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3455,Z7641,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z88,Z3739,(R Z7846 u116 116),Z88⟩,⟨Z1032,(R Z5010 u76 76),Z1032,Z1032⟩,⟨(R (R u102 Z1974 102) u104 104),Z6070,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2988 u26 26),Z6999,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4038,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1319 90),Z5190,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R Z2240 u111 111),Z6587,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3153 127),Z7177,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z585,(R Z4670 u106 106),Z585,Z585⟩,⟨Z1471,Z5501,Z1471,Z1471⟩,⟨(R u113 Z2525 113),(R Z6777 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R Z7389 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4854,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5829,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2753,(R (R Z6871 u68 68) u116 116),Z2753,Z2753⟩,⟨Z3505,(R Z7685 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3814,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1084,(R Z5050 u76 76),Z1084,Z1084⟩,⟨(R u40 Z2040 40),(R Z6222 u116 116),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u63 Z3025 63),Z7036,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z420 1),Z4178,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u90 Z1337 90),(R Z5350 u86 86),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2300,(R Z6706 u116 116),Z2300,Z2300⟩,⟨Z3198,Z7233,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z656 79),(R Z4743 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1502,(R Z5635 u106 106),Z1502,Z1502⟩,⟨(R u49 Z2545 49),(R Z6810 u68 68),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3320,Z7440,Z3320,Z3320⟩⟩,⟨⟨Z758,Z4896,Z758,Z758⟩,⟨(R Z1815 u100 100),Z5856,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u102 Z2791 102),Z6895,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3559,Z7726,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,Z7762,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4944 u76 76) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u36 Z1842 36),(R Z5978 u68 68),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u40 Z2862 40),Z6934,(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z268,Z3866,Z268,Z268⟩,⟨Z1167,Z5125,Z1167,Z1167⟩,⟨Z2143,Z6334,Z2143,Z2143⟩,⟨Z3086,(R Z7115 u116 116),Z3086,Z3086⟩⟩,⟨⟨(R Z480 u26 26),Z4346,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1392,(R (R Z5397 u86 86) u106 106),Z1392,Z1392⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6737 u68 68),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3227,(R Z7280 u116 116),Z3227,Z3227⟩⟩,⟨⟨Z702,(R (R Z4792 u86 86) u106 106),Z702,Z702⟩,⟨Z1542,Z5699,Z1542,Z1542⟩,⟨(R u113 Z2632 113),(R Z6833 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,(R Z7585 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3701,(R Z7815 u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z949 84),(R Z4983 u76 76),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1956 102),(R (R Z6019 u68 68) u116 116),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2946 113),Z6978,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z3911 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1260 u26 26),Z5167,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2205,(R Z6522 u116 116),Z2205,Z2205⟩,⟨(R Z3118 u116 116),(R Z7160 u116 116),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z550 79),Z4530,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1429 84),Z5451,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6755 u68 68),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨(R u127 Z3250 127),Z7305,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z720,Z4835,Z720,Z720⟩,⟨(R Z1630 u24 24),Z5746,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2717 49),(R Z6851 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3462,(R Z7649 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3747,(R Z7850 u116 116),(R u1 Z101 1)⟩,⟨Z1048,(R Z5031 u76 76),Z1048,Z1048⟩,⟨(R u40 Z1980 40),(R Z6091 u116 116),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2992,Z7007,Z2992,Z2992⟩⟩,⟨⟨Z364,(R (R Z4058 u76 76) u86 86),Z364,Z364⟩,⟨(R u90 Z1323 90),(R Z5316 u86 86),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2245,(R Z6619 u116 116),Z2245,Z2245⟩,⟨(R u127 Z3164 127),Z7191,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z589,Z4698,Z589,Z589⟩,⟨Z1481,Z5587,Z1481,Z1481⟩,⟨(R u113 Z2530 113),(R Z6783 u68 68),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3291 127),Z7412,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4876 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1757 102),Z5836,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2768,(R (R Z6875 u68 68) u116 116),Z2768,Z2768⟩,⟨Z3527,Z7691,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3826,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1094,(R Z5073 u86 86),Z1094,Z1094⟩,⟨Z2104,Z6242,Z2104,Z2104⟩,⟨(R u127 Z3049 127),Z7049,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4266 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5360 u86 86),Z1341,Z1341⟩,⟨Z2319,(R Z6716 u68 68),Z2319,Z2319⟩,⟨Z3202,Z7237,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z660 79),(R Z4748 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1509,Z5644,Z1509,Z1509⟩,⟨(R u49 Z2549 49),(R (R Z6815 u68 68) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R Z7450 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z763 15),Z4903,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u36 Z1822 36),Z5872,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2806,Z6900,Z2806,Z2806⟩,⟨Z3575,(R Z7731 u116 116),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3632,(R Z7767 u116 116),(R u65 Z24 65)⟩,⟨(R (R Z886 u20 20) u26 26),(R (R Z4949 u76 76) u86 86),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨(R Z1894 u38 38),(R Z5991 u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u88 Z2889 88),Z6941,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z272 u38 38),Z3875,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5131 u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2147,(R Z6438 u116 116),Z2147,Z2147⟩,⟨Z3093,Z7128,Z3093,Z3093⟩⟩,⟨⟨(R Z485 u26 26),Z4366,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1401,(R (R Z5402 u86 86) u106 106),Z1401,Z1401⟩,⟨(R u112 Z2378 112),(R Z6742 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R u63 Z3233 63),Z7285,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z706,(R Z4798 u86 86),Z706,Z706⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5726,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2636 113),(R Z6837 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3433,(R Z7602 u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,Z7836,(R u1 Z44 1)⟩,⟨Z969,(R Z4990 u76 76),Z969,Z969⟩,⟨(R u102 Z1960 102),(R Z6027 u68 68),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u113 Z2955 113),Z6982,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3990,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1267 90),(R Z5173 u106 106),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2217,Z6535,Z2217,Z2217⟩,⟨(R Z3122 u116 116),Z7165,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u79 Z557 79),Z4546,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u84 Z1438 84),(R Z5481 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6760 u68 68),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨(R u127 Z3256 127),(R Z7350 u116 116),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4841,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u88 Z1647 88),(R Z5817 u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2732 113),(R Z6855 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3488,Z7658,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1070 u86 86),(R (R Z5036 u76 76) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2022,Z6106,Z2022,Z2022⟩,⟨(R u90 Z3004 90),Z7026,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4126 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u90 Z1328 90),(R Z5324 u86 86),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2252,(R Z6663 u116 116),Z2252,Z2252⟩,⟨Z3177,Z7197,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z620 15),Z4706,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1492,Z5600,Z1492,Z1492⟩,⟨(R u113 Z2536 113),(R Z6788 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3295 127),Z7425,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4882,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1774 36),(R Z5841 u106 106),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R Z2776 u38 38),(R Z6879 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3533,Z7696,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3842,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R Z1100 u24 24),(R Z5080 u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2121,Z6258,Z2121,Z2121⟩,⟨(R u127 Z3057 127),Z7058,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4294 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1349,(R (R Z5366 u86 86) u106 106),Z1349,Z1349⟩,⟨Z2338,(R Z6722 u68 68),Z2338,Z2338⟩,⟨Z3210,(R Z7245 u116 116),Z3210,Z3210⟩⟩,⟨⟨Z682,Z4753,Z682,Z682⟩,⟨Z1516,Z5651,Z1516,Z1516⟩,⟨(R u113 Z2573 113),(R Z6819 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3352,(R Z7458 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z787 79),(R Z4909 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u36 Z1827 36),Z5903,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u127 Z2834 127),Z6907,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3585,Z7739,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3642,Z7789,(R u65 Z29 65)⟩,⟨(R u90 (R u84 Z904 84) 90),(R Z4955 u76 76),(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R u102 Z1900 102),(R Z6006 u68 68),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u49 Z2920 49),Z6959,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3879,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5140,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2151,Z6470,Z2151,Z2151⟩,⟨Z3097,(R Z7134 u116 116),Z3097,Z3097⟩⟩,⟨⟨Z512,Z4482,Z512,Z512⟩,⟨(R (R Z1416 u20 20) u26 26),(R Z5409 u86 86),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u112 (R u102 Z2389 102) 112),(R Z6746 u68 68),(R u112 (R u102 Z2389 102) 112),(R u112 (R u102 Z2389 102) 112)⟩,⟨(R u63 Z3238 63),Z7289,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z711,Z4808,Z711,Z711⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5731,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u36 Z2664 36),(R Z6842 u68 68),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3439,(R Z7630 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3719,(R Z7841 u116 116),(R u65 Z68 65)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5004 u76 76),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u102 Z1970 102),Z6050,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2965,Z6992,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),(R Z4022 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1315 90),Z5178,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2224,(R Z6558 u116 116),Z2224,Z2224⟩,⟨(R u63 Z3128 63),(R Z7170 u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z577,Z4628,Z577,Z577⟩,⟨Z1464,(R Z5492 u106 106),Z1464,Z1464⟩,⟨(R u49 Z2514 49),(R Z6769 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R Z3263 u111 111) 127),Z7360,(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4848,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5822 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2743 113),(R (R Z6860 u68 68) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3495,(R Z7679 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3794,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1075,(R Z5042 u76 76),Z1075,Z1075⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6159 u116 116),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3018,(R Z7031 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z408 1),Z4146,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1333 90),(R Z5344 u86 86),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u36 Z2262 36),(R Z6691 u116 116),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3194,Z7201,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4735 u76 76) u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1496,Z5607,Z1496,Z1496⟩,⟨Z2541,(R Z6792 u68 68),Z2541,Z2541⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7433,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4888 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1809,(R Z5851 u106 106),Z1809,Z1809⟩,⟨Z2781,(R Z6883 u68 68),Z2781,Z2781⟩,⟨Z3542,(R Z7720 u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3849,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1151 u24 24),(R Z5085 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2133 u106 106),Z6278,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3068,Z7067,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z452 65),(R Z4310 u86 86),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1364,(R Z5371 u86 86),Z1364,Z1364⟩,⟨(R Z2344 u111 111),(R (R Z6728 u68 68) u116 116),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3218,Z7252,Z3218,Z3218⟩⟩,⟨⟨Z690,Z4763,Z690,Z690⟩,⟨(R Z1526 u26 26),Z5660,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u113 Z2577 113),(R Z6824 u68 68),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3375,(R Z7480 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u112 (R u79 Z794 79) 112),(R Z4916 u76 76),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z5954 u68 68),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u127 Z2846 127),(R Z6914 u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3595,Z7754,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30899 ok30899)
