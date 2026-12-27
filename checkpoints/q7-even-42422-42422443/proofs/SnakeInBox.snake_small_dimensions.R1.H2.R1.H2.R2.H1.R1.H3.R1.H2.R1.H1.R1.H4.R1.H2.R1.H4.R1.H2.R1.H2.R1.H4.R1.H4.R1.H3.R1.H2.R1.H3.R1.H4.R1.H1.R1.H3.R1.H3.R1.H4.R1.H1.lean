import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s36440 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277149) (lf 1062942980480253972) (lf 57349)) (node (lf 778267) (lf 7895891089861657165840) (lf 1098993765584699474) (lf 778267)) (node (lf 127008023109831) (lf 1135007169977614390) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577880243) (lf 891817741525762098) (lf 16577880243) (lf 16577880243))) (node (node (lf 79791760533807327459983364) (lf 107212048007184) (lf 882806686598234148) (lf 79791760533807327459983364)) (node (lf 4093943821) (lf 1134986279256752144) (lf 4093943821) (lf 4093943821)) (node (lf 1089990970954113218) (lf 117653516157000) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599027) (lf 129756466503762) (lf 16980599027) (lf 16980599027))) (node (node (lf 10035172900632860393480) (lf 95668450951214) (lf 7231952432688632627242) (lf 10035172900632860393480)) (node (lf 93696104730989123407855638) (lf 7896134288639582126104) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942181) (lf 747672311309844488) (lf 942181) (lf 942181)) (node (lf 3260681) (lf 8560090965708674318344) (lf 3260681) (lf 3260681))) (node (node (lf 7896026202252887867526) (lf 113254932742179) (lf 129754720862264) (lf 7896026202252887867526)) (node (lf 68723570860061) (lf 1134992876326518812) (lf 68723570860061) (lf 68723570860061)) (node (lf 16712016101) (lf 945860935041040404) (lf 16712016101) (lf 16712016101)) (node (lf 3211577) (lf 765688908641288204) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597575) (lf 3441009) (lf 9002857866071852417044) (lf 1597575)) (node (lf 2214797329) (lf 7084333429808762830864) (lf 2214797329) (lf 2214797329)) (node (lf 43435877294091) (lf 102259682246714) (lf 43435877294091) (lf 43435877294091)) (node (lf 16712114419) (lf 129755191377976) (lf 16712114419) (lf 16712114419))) (node (node (lf 80396297311661228071944203) (lf 878297595049787416) (lf 107758314094628) (lf 80396297311661228071944203)) (node (lf 16040452263) (lf 9297861658262689251352) (lf 16040452263) (lf 16040452263)) (node (lf 12617996332616565440534) (lf 1080983764853276744) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 14020102025499227422780) (lf 5460866824533992112136) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 5570453523) (lf 864791194952532022) (lf 7748524317148222898218) (lf 5570453523)) (node (lf 1405189058732695606) (lf 6862972507520915324956) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1925315) (lf 129755190984712) (lf 1925315) (lf 1925315)) (node (lf 3408153) (lf 9002857859474782650376) (lf 3408153) (lf 3408153))) (node (node (lf 828746454143238280) (lf 13086916684) (lf 8560199080687033729084) (lf 828746454143238280)) (node (lf 1135012671898730652) (lf 864786790799114286) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1135039063399416036) (lf 107764957872164) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3547567) (lf 9002839847275296391180) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630683653) (lf 3506553) (lf 945837291782946836) (lf 4630683653)) (node (lf 10847144912193109418018) (lf 7084387473004291375120) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 51132458639373) (lf 9298122885732774887482) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880279) (lf 107758515617860) (lf 16577880279) (lf 16577880279))) (node (node (lf 1946296333) (lf 981891931351760920) (lf 15838445604) (lf 1946296333)) (node (lf 11289668611578869858322) (lf 9297978751853001097240) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 16644751512) (lf 981902372551442508) (lf 16644751512) (lf 16644751512)) (node (lf 1007735) (lf 7231790284410349322248) (lf 1007735) (lf 1007735))) (node (node (lf 46731190542357) (lf 102265520750650) (lf 8560181060790966075442) (lf 46731190542357)) (node (lf 2039993) (lf 837755297430192156) (lf 2039993) (lf 2039993)) (node (lf 15906676933) (lf 860290892316508172) (lf 15906676933) (lf 15906676933)) (node (lf 3522847) (lf 129751499636744) (lf 3522847) (lf 3522847))) (node (node (lf 14698373275) (lf 117660831105108) (lf 9002902928456405270596) (lf 14698373275)) (node (lf 12953559225) (lf 1116988373153185838) (lf 12953559225) (lf 12953559225)) (node (lf 16175194287) (lf 134148203995172) (lf 16175194287) (lf 16175194287)) (node (lf 3260747) (lf 8560181039900245147660) (lf 3260747) (lf 3260747)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 882798990016725028) (lf 11208302727)) (node (lf 1908873) (lf 79170474934288) (lf 1908873) (lf 1908873)) (node (lf 13893165199) (lf 1116998268757835840) (lf 13893165199) (lf 13893165199)) (node (lf 13872528070710259417144) (lf 129755661197382) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3154255887) (lf 927848736091652124) (lf 846767995585265702) (lf 3154255887)) (node (lf 12685090965) (lf 9298023787849274884120) (lf 12685090965) (lf 12685090965)) (node (lf 68725718605909) (lf 1117024657037197396) (lf 68725718605909) (lf 68725718605909)) (node (lf 8658067521) (lf 1044909887320260616) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237015) (lf 927847087293972544) (lf 7453367412465659838520) (lf 1237015)) (node (lf 138001394393259) (lf 85767544700956) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577781959) (lf 1098983321835044876) (lf 16577781959) (lf 16577781959)) (node (lf 3457325) (lf 882782497342259212) (lf 3457325) (lf 3457325))) (node (node (lf 85837127663781805736230924) (lf 1117012567442522202) (lf 8560235114981610897478) (lf 85837127663781805736230924)) (node (lf 97926090784102505085681668) (lf 7600923349557583544374) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16175194345) (lf 860288695306485802) (lf 16175194345) (lf 16175194345)) (node (lf 3293523) (lf 1099008060846669836) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 548869) (lf 3162467) (lf 7231952420594004721684) (lf 548869)) (node (lf 778255) (lf 9297843639466133225488) (lf 129757942186076) (lf 778255)) (node (lf 1035945575865442498) (lf 1080963973643927606) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9224480056519836713138) (lf 1044940128856637490) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9740205143287027277828) (lf 963877532305375248) (lf 101161244229668) (lf 9740205143287027277828)) (node (lf 164930771042316) (lf 9150666003643397701648) (lf 164930771042316) (lf 164930771042316)) (node (lf 8929206034056095482002) (lf 138546787221576) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315739) (lf 127550328922204) (lf 16846315739) (lf 16846315739))) (node (node (lf 1224996691971768328) (lf 927848737299611694) (lf 8560118005998136262698) (lf 1224996691971768328)) (node (lf 100617327796375) (lf 981868287690965016) (lf 100617327796375) (lf 100617327796375)) (node (lf 942187) (lf 860290892048072712) (lf 942187) (lf 942187)) (node (lf 3375377) (lf 7305739390291907379208) (lf 3375377) (lf 3375377))) (node (node (lf 31337759285257) (lf 13086916680) (lf 7305793462074738245692) (lf 31337759285257)) (node (lf 8389107741) (lf 9298239962830412316700) (lf 8389107741) (lf 8389107741)) (node (lf 7181262891) (lf 1044940126843371540) (lf 7181262891) (lf 7181262891)) (node (lf 3391803) (lf 6789203536828359393292) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3539313) (lf 8560172037099036901396) (lf 1335443)) (node (lf 303139) (lf 7895990169053459496976) (lf 303139) (lf 303139)) (node (lf 99739700883462732043010058) (lf 1080966172667084858) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712114405) (lf 882808887433527356) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624254603) (lf 864774695634100248) (lf 945864778902454308) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 783709903146827800) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134471) (lf 1135043453861691464) (lf 14430134471) (lf 14430134471)) (node (lf 139105067245757) (lf 6567671468958578475016) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14161191059) (lf 927848737836482614) (lf 1062960574142955562) (lf 14161191059)) (node (lf 1515703) (lf 783712102706954268) (lf 1515703) (lf 1515703)) (node (lf 8929278100447367282850) (lf 860268902083624972) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522841) (lf 882780299929878536) (lf 3522841) (lf 3522841))) (node (node (lf 6107144219) (lf 131952334995532) (lf 1062964973397491772) (lf 6107144219)) (node (lf 516151) (lf 8043645202929371578414) (lf 516151) (lf 516151)) (node (lf 138554371817700) (lf 111063492804644) (lf 138554371817700) (lf 138554371817700)) (node (lf 3260741) (lf 846753701934104588) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221568645) (lf 3375485) (lf 1044916484390486036) (lf 13221568645)) (node (lf 11745419399) (lf 9150422809263519252496) (lf 11745419399) (lf 11745419399)) (node (lf 1495245658989821964) (lf 105558217130048) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 16577650871) (lf 129755526979652) (lf 16577650871) (lf 16577650871))) (node (node (lf 5167620109) (lf 1135014318682636312) (lf 134156257230884) (lf 5167620109)) (node (lf 12550856883) (lf 8043618169236979400728) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357961242) (lf 1135026961187029068) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974943) (lf 8559955857719852957704) (lf 974943) (lf 974943))) (node (node (lf 10182981046451145187346) (lf 963872585778118714) (lf 1098976173398655026) (lf 10182981046451145187346)) (node (lf 16711622809) (lf 9150422815860589019164) (lf 16711622809) (lf 16711622809)) (node (lf 7449944167) (lf 891789698409218060) (lf 7449944167) (lf 7449944167)) (node (lf 3309861) (lf 1099008060578234376) (lf 3309861) (lf 3309861))) (node (node (lf 33537051025429) (lf 131952334995540) (lf 945863680062013508) (lf 33537051025429)) (node (lf 581699) (lf 1080959575597416494) (lf 581699) (lf 581699)) (node (lf 16040911023) (lf 860290894061338662) (lf 16040911023) (lf 16040911023)) (node (lf 3490125) (lf 8560199054298754662412) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208417415) (lf 734172510832263184) (lf 1044928579017981988) (lf 11208417415)) (node (lf 58827831894059) (lf 1134986279256653840) (lf 58827831894059) (lf 58827831894059)) (node (lf 1974479) (lf 8043708263219759530048) (lf 1974479) (lf 1974479)) (node (lf 136905775554745) (lf 945866978798223434) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 9731956875) (lf 981874339434151964) (lf 9002893904764476096550) (lf 9731956875)) (node (lf 103366442500244) (lf 963853888912949272) (lf 103366442500244) (lf 103366442500244)) (node (lf 68725718605853) (lf 105012756471820) (lf 68725718605853) (lf 68725718605853)) (node (lf 3162371) (lf 7231871349203642138632) (lf 3162371) (lf 3162371))) (node (node (lf 5838675991) (lf 105558753960000) (lf 1062957276547547192) (lf 5838675991)) (node (lf 138001260044443) (lf 1134992876326420508) (lf 138001260044443) (lf 138001260044443)) (node (lf 1908841) (lf 860278798225293332) (lf 1908841) (lf 1908841)) (node (lf 3408175) (lf 1044912086343516172) (lf 3408175) (lf 3408175))) (node (node (lf 103914386137229) (lf 1135039060579942512) (lf 129755660386374) (lf 103914386137229)) (node (lf 15302435010) (lf 100060658991158) (lf 15302435010) (lf 15302435010)) (node (lf 16175177961) (lf 882798991828877354) (lf 16175177961) (lf 16175177961)) (node (lf 3424599) (lf 882786895388770324) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1106053) (lf 3342691) (lf 9002839851673342902292) (lf 1106053)) (node (lf 1564827) (lf 7084252365015470014480) (lf 1564827) (lf 1564827)) (node (lf 57729259987013) (lf 9298239977124063477814) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727597867093) (lf 882810542673657912) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 684626317392527492) (lf 1080971122617221136) (lf 882808885621522468) (lf 684626317392527492)) (node (lf 11142112669538808283150) (lf 6862891440528599253016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135158341) (lf 1135020364117164104) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846119099) (lf 134153237332060) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731940489) (lf 981891932828155950) (lf 7305757423382114566186) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 8855401009271242670104) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 891787499385962504) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 1062950676256456712) (lf 3490065) (lf 3490065))) (node (node (lf 10330428900450345598984) (lf 131954482479176) (lf 8560172059089269456956) (lf 10330428900450345598984)) (node (lf 139101174472891) (lf 819750795330633774) (lf 139101174472891) (lf 139101174472891)) (node (lf 15906726059) (lf 1098983322371915796) (lf 15906726059) (lf 15906726059)) (node (lf 3178813) (lf 6936804511016068513804) (lf 3178813) (lf 3178813)))) (node (node (node (lf 872488965) (lf 3309941) (lf 891794096254402580) (lf 872488965)) (node (lf 1368227) (lf 9297942718657935556624) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 963872580610654266) (lf 129207314800843) (lf 129207314800843)) (node (lf 8121147479) (lf 129755191410748) (lf 8121147479) (lf 8121147479))) (node (node (lf 13624369291) (lf 83567716098072) (lf 1098987168514752548) (lf 13624369291)) (node (lf 16174817455) (lf 9150368770466037219352) (lf 16174817455) (lf 16174817455)) (node (lf 14430036119) (lf 1080977167783411788) (lf 14430036119) (lf 14430036119)) (node (lf 1139548161054703804) (lf 7305541231908302716936) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14161240211) (lf 1080963977066709046) (lf 1098971775352143914) (lf 14161240211)) (node (lf 106115288719513) (lf 6863008536317934354460) (lf 106115288719513) (lf 106115288719513)) (node (lf 7047258149) (lf 860278797688422412) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 891787499184635912) (lf 3473693) (lf 3473693))) (node (node (lf 10537361555) (lf 138551552344140) (lf 1062977068025577532) (lf 10537361555)) (node (lf 1564855) (lf 981880382318772270) (lf 1564855) (lf 1564855)) (node (lf 7584211047) (lf 12818546724) (lf 7584211047) (lf 7584211047)) (node (lf 3211591) (lf 7305793435686459179020) (lf 3211591) (lf 3211591)))) (node (node (node (lf 882786900221427845) (lf 3473789) (lf 9003056024455457079316) (lf 882786900221427845)) (node (lf 8486322024707295297670) (lf 7600923328666862616592) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12322920488879339946054) (lf 981890277923422272) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 66528440393785) (lf 909835982755938374) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 702640716170477700) (lf 837759151358033948) (lf 7231889380094826070054) (lf 702640716170477700)) (node (lf 16308986035) (lf 864774696171208728) (lf 16308986035) (lf 16308986035)) (node (lf 138003407855771) (lf 963883575726997582) (lf 138003407855771) (lf 138003407855771)) (node (lf 2056431) (lf 765686706262540296) (lf 2056431) (lf 2056431))) (node (node (lf 86321931657363) (lf 1116994973108994106) (lf 7231970454783723536440) (lf 86321931657363)) (node (lf 94902964506261946789871642) (lf 7600923335263932383260) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7449927719) (lf 945832893937762316) (lf 7449927719) (lf 7449927719)) (node (lf 3260711) (lf 7231790286609372577804) (lf 3260711) (lf 3260711))) (node (node (lf 51129237020685) (lf 138549404860500) (lf 1044942872669552708) (lf 51129237020685)) (node (lf 1630403) (lf 9150666020136072118318) (lf 1630403) (lf 1630403)) (node (lf 1657395039200723048) (lf 105014501277734) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3440975) (lf 8560235083095773691916) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1122313) (lf 819744752043212816) (lf 846774590507466788) (lf 1122313)) (node (lf 837765199679471754) (lf 981863889644388368) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033618231379) (lf 1080969471202066496) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114361) (lf 129755929632842) (lf 16712114361) (lf 16712114361))) (node (node (lf 13892706443) (lf 1116999920441557020) (lf 1062977066549182502) (lf 13892706443)) (node (lf 134153036562580) (lf 927825091357147160) (lf 134153036562580) (lf 134153036562580)) (node (lf 68725718491165) (lf 127556167467103) (lf 68725718491165) (lf 68725718491165)) (node (lf 3252619) (lf 6789167505832317108232) (lf 3252619) (lf 3252619))) (node (node (lf 10268893319) (lf 981891934036115520) (lf 1062958376059191352) (lf 10268893319)) (node (lf 9224227824150619963546) (lf 981870486714155036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13282196226605860044900) (lf 860288693830090772) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522863) (lf 6936723446222775697420) (lf 3522863) (lf 3522863))) (node (node (lf 103364630364300) (lf 6420151563962208682000) (lf 1099008064738984006) (lf 103364630364300)) (node (lf 125357547602052) (lf 1080963973643829302) (lf 125357547602052) (lf 125357547602052)) (node (lf 7852679251) (lf 1044940128319766570) (lf 7852679251) (lf 7852679251)) (node (lf 3359067) (lf 129752304484372) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 7748479269057321205780) (lf 1597573)) (node (lf 104463940632718) (lf 702640712344371216) (lf 104463940632718) (lf 104463940632718)) (node (lf 1477220814650114056) (lf 7600923351756606799930) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 13724918087124272316500) (lf 945860937456959544) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5033271307) (lf 1134986279256612880) (lf 129754989035556) (lf 5033271307)) (node (lf 11745452199) (lf 7600761203478323494936) (lf 11745452199) (lf 11745452199)) (node (lf 51132995510293) (lf 136347495596104) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329235005) (lf 1099005865245966440) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1204243) (lf 1135002774548742190) (lf 7305793452179133595690) (lf 1204243)) (node (lf 35737953558553) (lf 9150666008041444212760) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990887) (lf 105012488011784) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 7748479262460251439112) (lf 3277077) (lf 3277077))) (node (node (lf 12416393367) (lf 138551552344136) (lf 8560181066288524214332) (lf 12416393367)) (node (lf 12953559197) (lf 837765193303277614) (lf 12953559197) (lf 12953559197)) (node (lf 16846250155) (lf 105015306240036) (lf 16846250155) (lf 16846250155)) (node (lf 3440961) (lf 7748461250260765179916) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409392645) (lf 3408249) (lf 7748542319452104507412) (lf 1409392645)) (node (lf 1368103) (lf 819734302656217104) (lf 1368103) (lf 1368103)) (node (lf 1053962173196812426) (lf 1135009369000869946) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130803) (lf 909834883244310596) (lf 16712130803) (lf 16712130803))) (node (node (lf 1140957195) (lf 927848735823216664) (lf 1044950569250865188) (lf 1140957195)) (node (lf 131954281660560) (lf 819738700165857304) (lf 131954281660560) (lf 131954281660560)) (node (lf 2040023) (lf 119852807913548) (lf 2040023) (lf 2040023)) (node (lf 1056891) (lf 1062926487000285192) (lf 1056891) (lf 1056891))) (node (node (lf 15944596496403) (lf 1135014320695902262) (lf 7305793456577180106802) (lf 15944596496403)) (node (lf 1581241) (lf 819740899725983772) (lf 1581241) (lf 1581241)) (node (lf 15906709733) (lf 860285394758287372) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 945830694713180168) (lf 3408159) (lf 3408159))) (node (node (lf 12550627475) (lf 1080977171206242382) (lf 7748524331441874059332) (lf 12550627475)) (node (lf 11806492703664705601592) (lf 927837185985052718) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449731119) (lf 15838208036) (lf 7449731119) (lf 7449731119)) (node (lf 3457353) (lf 1062957273594757132) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 1044926379994693668) (lf 2617368583)) (node (lf 12416508041) (lf 9150449830861283524624) (lf 12416508041) (lf 12416508041)) (node (lf 13893198023) (lf 927847081589702720) (lf 13893198023) (lf 13893198023)) (node (lf 70926621024313) (lf 108864469696582) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 85771571798148) (lf 107212853280796) (lf 7748461264554416341030) (lf 85771571798148)) (node (lf 16443187379) (lf 7896071238244798824472) (lf 16443187379) (lf 16443187379)) (node (lf 137453652033690) (lf 9298276019115222040654) (lf 137453652033690) (lf 137453652033690)) (node (lf 1958079) (lf 882780298319003656) (lf 1958079) (lf 1958079))) (node (node (lf 10537345173) (lf 105557948653632) (lf 8560136028093227171896) (lf 10537345173)) (node (lf 103916399648939) (lf 8855301932278463594524) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638257863) (lf 1044912086343999500) (lf 15638257863) (lf 15638257863)) (node (lf 3195179) (lf 9002677717688710758412) (lf 3195179) (lf 3195179))) (node (node (lf 85837127537679366701088780) (lf 1117010368419266646) (lf 9003056050843736145988) (lf 85837127537679366701088780)) (node (lf 46734412161093) (lf 837769591886659638) (lf 46734412161093) (lf 46734412161093)) (node (lf 1657395039200723048) (lf 129755191230502) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162451) (lf 129751768072204) (lf 3162451) (lf 3162451)))) (node (node (node (lf 40133315338245) (lf 864780748316999696) (lf 1044932977064558628) (lf 40133315338245)) (node (lf 8633913991695749628042) (lf 8043708236831480463376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102157552558725185994768402) (lf 9298239982621621616704) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8389615707) (lf 115461539463250) (lf 8389615707) (lf 8389615707))) (node (node (lf 7600842263877932630150) (lf 878301994572759086) (lf 7231925411090868355114) (lf 7600842263877932630150)) (node (lf 31339772698647) (lf 1080947480969445400) (lf 31339772698647) (lf 31339772698647)) (node (lf 778331) (lf 666607518017028104) (lf 778331) (lf 778331)) (node (lf 3326211) (lf 8560054936911655288840) (lf 3326211) (lf 3326211))) (node (node (lf 14429642899) (lf 1135012670153392192) (lf 945857082992246840) (lf 14429642899)) (node (lf 35738222026781) (lf 7896134290838605381660) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282196226605860028488) (lf 891817739512496148) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3277107) (lf 6936741460621285212172) (lf 3277107) (lf 3277107))) (node (node (lf 270351) (lf 684626313029550096) (lf 1098989367538188362) (lf 270351)) (node (lf 98530627489893313900199942) (lf 100061195894838) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846332147) (lf 1098971775352168490) (lf 16846332147) (lf 16846332147)) (node (lf 3490139) (lf 9002758786880050085908) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 90117) (lf 3342685) (lf 9002776801278559600660) (lf 90117)) (node (lf 188431) (lf 8043465042451602014224) (lf 1062977069501972562) (lf 188431)) (node (lf 118211393151111) (lf 927841584434233398) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846315731) (lf 909832140035276850) (lf 16846315731) (lf 16846315731))) (node (node (lf 9740205138888510980100) (lf 927831143100301328) (lf 891813885987192868) (lf 9740205138888510980100)) (node (lf 1351112876378849292) (lf 8043744265628499492880) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 981902380672499858) (lf 119852807848008) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599019) (lf 129756465717330) (lf 16980599019) (lf 16980599019))) (node (node (lf 1224988445433233416) (lf 107214061240366) (lf 7453313361573549899818) (lf 1224988445433233416)) (node (lf 93696104730989123407757334) (lf 8855364980474223640600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 827459) (lf 860280996443275272) (lf 827459) (lf 827459)) (node (lf 3293449) (lf 1062947377721524232) (lf 3293449) (lf 3293449))) (node (node (lf 1253401) (lf 113254932742211) (lf 1098979471933538360) (lf 1253401)) (node (lf 4362575901) (lf 8043744272225569259548) (lf 4362575901) (lf 4362575901)) (node (lf 16712081641) (lf 945837291984273428) (lf 16712081641) (lf 16712081641)) (node (lf 3277113) (lf 8560054939110678544396) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1204363) (lf 3457393) (lf 7305793440084505690132) (lf 1204363)) (node (lf 4362346521) (lf 783705504831881232) (lf 4362346521) (lf 4362346521)) (node (lf 58829979623499) (lf 927843783054786618) (lf 58829979623499) (lf 58829979623499)) (node (lf 16980549875) (lf 129754720886840) (lf 16980549875) (lf 16980549875))) (node (node (lf 9597722763) (lf 878301993096364056) (lf 1044942872669356068) (lf 9597722763)) (node (lf 16040452239) (lf 6715398552731947221016) (lf 16040452239) (lf 16040452239)) (node (lf 12618104422856248672278) (lf 1117012562409111624) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020088513050675216444) (lf 630578717038575624) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10134659219) (lf 878307492667850806) (lf 8560181056392919564330) (lf 10134659219)) (node (lf 1405189058262908952) (lf 7084333436405832597532) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1925283) (lf 129751499661320) (lf 1925283) (lf 1925283)) (node (lf 3424537) (lf 7305793433487435923464) (lf 3424537) (lf 3424537))) (node (node (lf 1269787) (lf 117660831105100) (lf 1062960575350915132) (lf 1269787)) (node (lf 1564735) (lf 864786791067549742) (lf 1564735) (lf 1564735)) (node (lf 1135039063399416036) (lf 107758515421220) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178821) (lf 7231970430594467725324) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630814725) (lf 3539321) (lf 8560235087493820203028) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 837748700360425488) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495245658989871172) (lf 9150666026733141884986) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 16577880247) (lf 1044942878508122180) (lf 16577880247) (lf 16577880247))) (node (node (lf 42333143965709) (lf 1080971123154092056) (lf 134148203970596) (lf 42333143965709)) (node (lf 11289920815357227327522) (lf 7084387477402337886232) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1794139) (lf 1080981565829988428) (lf 1794139) (lf 1794139)) (node (lf 1007727) (lf 7305577260705321746440) (lf 1007727) (lf 1007727))) (node (node (lf 46730922074117) (lf 107214866579514) (lf 1062958375656538162) (lf 46730922074117)) (node (lf 12953526425) (lf 837755297698627612) (lf 12953526425) (lf 12953526425)) (node (lf 16443547845) (lf 882810539720867852) (lf 16443547845) (lf 16443547845)) (node (lf 3178789) (lf 1098953083654471688) (lf 3178789) (lf 3178789))) (node (node (lf 8043618171440365453450) (lf 119857706909780) (lf 909834883042984004) (lf 8043618171440365453450)) (node (lf 106115624304824) (lf 927837186387722286) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040943823) (lf 860280998456541222) (lf 16040943823) (lf 16040943823)) (node (lf 3342667) (lf 1062958373106401292) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13355786375) (lf 13086818339) (lf 891806189405683748) (lf 13355786375)) (node (lf 127555698213000) (lf 981863889644355600) (lf 127555698213000) (lf 127555698213000)) (node (lf 16040714383) (lf 1135012667535753280) (lf 16040714383) (lf 16040714383)) (node (lf 13872528070710125199416) (lf 129755660410950) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5301739535) (lf 89620667334684) (lf 1062952877293010982) (lf 5301739535)) (node (lf 16443220153) (lf 83567984574488) (lf 16443220153) (lf 16443220153)) (node (lf 51133398294557) (lf 1135039055815114836) (lf 51133398294557) (lf 51133398294557)) (node (lf 8658034801) (lf 129751499177992) (lf 8658034801) (lf 8658034801))) (node (node (lf 1677910035) (lf 927848738507571264) (lf 7748515317645549535288) (lf 1677910035)) (node (lf 138001394393243) (lf 981870486714122268) (lf 138001394393243) (lf 138001394393243)) (node (lf 16577781927) (lf 1098955282677751820) (lf 16577781927) (lf 16577781927)) (node (lf 3506477) (lf 909804095509135372) (lf 3506477) (lf 3506477))) (node (node (lf 86322065875085) (lf 1135026963804553306) (lf 1062964974068580422) (lf 86322065875085)) (node (lf 97926681079912863791333380) (lf 864791189650931766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16175194345) (lf 860290894329774122) (lf 16175194345) (lf 16175194345)) (node (lf 3342675) (lf 801722100888141844) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 90119) (lf 3195235) (lf 7748461254658811691028) (lf 90119)) (node (lf 86441664369572614215221262) (lf 6420169578360718196752) (lf 1099005860212703324) (lf 86441664369572614215221262)) (node (lf 963883583311200390) (lf 1116992771199762486) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2007157) (lf 1044932977064927282) (lf 2007157) (lf 2007157))) (node (node (lf 10268778631) (lf 981874338628845584) (lf 1044936275599491108) (lf 10268778631)) (node (lf 164930770993164) (lf 9298239956233342550032) (lf 164930770993164) (lf 164930770993164)) (node (lf 51132995625029) (lf 113255335444552) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315707) (lf 15839256668) (lf 16846315707) (lf 16846315707))) (node (node (lf 9731956877) (lf 95668451049518) (lf 1062950678538158122) (lf 9731956877)) (node (lf 135801968320663) (lf 1080947480969510936) (lf 135801968320663) (lf 135801968320663)) (node (lf 106994141370981130044981282) (lf 882810539452432392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408145) (lf 7748461248061741924360) (lf 3408145) (lf 3408145))) (node (node (lf 31338296188937) (lf 117660831105096) (lf 7453367414664683094076) (lf 31338296188937)) (node (lf 11658900736126696767516) (lf 9298275991627431346204) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 16040960235) (lf 1044916484390510612) (lf 16040960235) (lf 16040960235)) (node (lf 3473723) (lf 6936777489418304241676) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3178869) (lf 1062957274131628052) (lf 1597587)) (node (lf 319523) (lf 8043564121643404345360) (lf 319523) (lf 319523)) (node (lf 99740291179273090748661770) (lf 1116994970222919738) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16980549861) (lf 891817742196850748) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476787339) (lf 864774695835664408) (lf 108857825738788) (lf 11476787339)) (node (lf 1581231) (lf 7600842268271616311320) (lf 1581231) (lf 1581231)) (node (lf 16577650899) (lf 113255335444556) (lf 16577650899) (lf 16577650899)) (node (lf 139105067180221) (lf 6789032397843495747592) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12013723795) (lf 107214598209590) (lf 9002920928561263624234) (lf 12013723795)) (node (lf 12416639129) (lf 8855220867485170778140) (lf 12416639129) (lf 12416639129)) (node (lf 1876069) (lf 666609717040283660) (lf 1876069) (lf 1876069)) (node (lf 3375389) (lf 1062957273326321672) (lf 3375389) (lf 3375389))) (node (node (lf 3959644179) (lf 131954482479180) (lf 1044938474623041596) (lf 3959644179)) (node (lf 516143) (lf 95662612480046) (lf 516143) (lf 516143)) (node (lf 138554573168868) (lf 111057050353700) (lf 138554573168868) (lf 138554573168868)) (node (lf 3293509) (lf 8560136003903971360780) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 129752304943124) (lf 10000375941)) (node (lf 15503581351) (lf 9297996761853464100880) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 927847081589669952) (lf 1695823) (lf 1695823)) (node (lf 9150697582724241866934) (lf 129755526193220) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86321394720907) (lf 783715955829489692) (lf 6567806593440074252326) (lf 86321394720907)) (node (lf 12282388627) (lf 8855274908481676066840) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357895706) (lf 1117024657037197388) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 909407) (lf 1062930885046861832) (lf 909407) (lf 909407))) (node (node (lf 10182981044251920580612) (lf 963877535123947578) (lf 1062977067354488882) (lf 10182981044251920580612)) (node (lf 1531963) (lf 9297996768450533867548) (lf 1531963) (lf 1531963)) (node (lf 7986815079) (lf 909832137485139980) (lf 7986815079) (lf 7986815079)) (node (lf 3326245) (lf 666609713080860684) (lf 3326245) (lf 3326245))) (node (node (lf 18143888187405) (lf 131948912214083) (lf 8560235113882099269700) (lf 18143888187405)) (node (lf 614467) (lf 1116988373153251374) (lf 614467) (lf 614467)) (node (lf 16040714415) (lf 882810541465698342) (lf 16040714415) (lf 16040714415)) (node (lf 3539277) (lf 1062960572129689612) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13355901063) (lf 878287698908119056) (lf 129753780928548) (lf 13355901063)) (node (lf 90068884532267569981440010) (lf 927820693310636048) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1695889) (lf 9150512907644345892928) (lf 1695889) (lf 1695889)) (node (lf 16712130793) (lf 111063492952138) (lf 16712130793) (lf 16712130793))) (node (node (lf 9731956871) (lf 981891931620196380) (lf 1062958374851231782) (lf 9731956871)) (node (lf 134153036562610) (lf 1080947480969412632) (lf 134153036562610) (lf 134153036562610)) (node (lf 68725718556749) (lf 105014769737770) (lf 68725718556749) (lf 68725718556749)) (node (lf 3187075) (lf 7748380183268449107976) (lf 3187075) (lf 3187075))) (node (node (lf 5838659603) (lf 107215269298240) (lf 9002893914660080746552) (lf 5838659603)) (node (lf 7010609527555859234970) (lf 927827290380402716) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 66528037642343) (lf 860280997248581652) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440943) (lf 129751767613452) (lf 3440943) (lf 3440943))) (node (node (lf 846763051944411276) (lf 1135043456478969976) (lf 1098987168514932806) (lf 846763051944411276)) (node (lf 13222035588) (lf 927841584031531062) (lf 13222035588) (lf 13222035588)) (node (lf 1974509) (lf 891817740988891178) (lf 1974509) (lf 1974509)) (node (lf 3473751) (lf 945837291111481364) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 7231970434992514236436) (lf 1138821)) (node (lf 1237135) (lf 702640711539064848) (lf 1237135) (lf 1237135)) (node (lf 40136939708425) (lf 9298276005921082507318) (lf 40136939708425) (lf 40136939708425)) (node (lf 112434676557187077582389332) (lf 882806688410271800) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1138699) (lf 1116999919636250640) (lf 891816085010481188) (lf 1138699)) (node (lf 11142328850567594852390) (lf 7084252369413516525592) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 46734814781461) (lf 117653516222536) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298289549712696230074) (lf 134148203995228) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731940489) (lf 1080959579020197934) (lf 846770194608521258) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 9298122867041077215256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1876163) (lf 909801897895477256) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 7231970428395444469768) (lf 3522833) (lf 3522833))) (node (node (lf 84122774184073) (lf 136352529055816) (lf 1062957276815982652) (lf 84122774184073)) (node (lf 12685107357) (lf 9297978763947629002798) (lf 12685107357) (lf 12685107357)) (node (lf 16040943819) (lf 105014500835364) (lf 16040943819) (lf 16040943819)) (node (lf 3350935) (lf 7231952416195958210572) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1409359877) (lf 3342709) (lf 8560181044298291658772) (lf 1409359877)) (node (lf 1400995) (lf 7084369458605781860368) (lf 1400995) (lf 1400995)) (node (lf 1053962173398212802) (lf 981886979388571706) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8121147447) (lf 129754989322300) (lf 8121147447) (lf 8121147447))) (node (node (lf 13624500363) (lf 107212584845336) (lf 111056849027108) (lf 13624500363)) (node (lf 1581201) (lf 9297942723055982067736) (lf 1581201) (lf 1581201)) (node (lf 16577650839) (lf 1117005965339246668) (lf 16577650839) (lf 16577650839)) (node (lf 139105000128700) (lf 7748263089678137262088) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 14161436819) (lf 1080971125167358006) (lf 1062977066817617962) (lf 14161436819)) (node (lf 136902151184567) (lf 7084369465202851627036) (lf 136902151184567) (lf 136902151184567)) (node (lf 7852564549) (lf 747674510333100044) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 1062958372837965832) (lf 3490077) (lf 3490077))) (node (node (lf 10537361547) (lf 113262784577614) (lf 9003056046445689634876) (lf 10537361547)) (node (lf 1564847) (lf 1080959575597318190) (lf 1564847) (lf 1564847)) (node (lf 7584211023) (lf 6376095780) (lf 7584211023) (lf 7584211023)) (node (lf 3293511) (lf 7748515293456293724172) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 3506557) (lf 1099008061383540756) (lf 1105927)) (node (lf 1515687) (lf 864770298930003984) (lf 1515687) (lf 1515687)) (node (lf 12322848423038629232654) (lf 1080969471201968192) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 66528440295481) (lf 945864778902454335) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 79174300680324) (lf 878304192388087836) (lf 7305676356389798494246) (lf 79174300680324)) (node (lf 8929061901273685835922) (lf 864774696439644184) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407790235) (lf 981897974504915022) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056383) (lf 801715503818375176) (lf 2056383) (lf 2056383))) (node (node (lf 10268876947) (lf 1135009371618508858) (lf 7453331383668640809016) (lf 10268876947)) (node (lf 94905178124558541550665770) (lf 864776895999770652) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6912794663) (lf 105012756447244) (lf 6912794663) (lf 6912794663)) (node (lf 3309863) (lf 7748299120674179547148) (lf 3309863) (lf 3309863))) (node (node (lf 51131384569877) (lf 138551552344148) (lf 129755526168644) (lf 51131384569877)) (node (lf 1663171) (lf 9298239972726016966702) (lf 1663171) (lf 1663171)) (node (lf 1657395039200723048) (lf 1044940128051331110) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3457359) (lf 1062964970176266252) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13745036271623) (lf 878301992559493136) (lf 882803388063301668) (lf 13745036271623)) (node (lf 1053944579064422562) (lf 1080943082922934288) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 63227757764691) (lf 1116998268757901376) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712016057) (lf 129755928846410) (lf 16712016057) (lf 16712016057))) (node (node (lf 11745222791) (lf 1134996726765027356) (lf 1099008062591500326) (lf 11745222791)) (node (lf 1499191) (lf 83568521478168) (lf 1499191) (lf 1499191)) (node (lf 12839492372788973043788) (lf 860264503768612872) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 3260675) (lf 6936741458422261956616) (lf 3260675) (lf 3260675))) (node (node (lf 12282175639) (lf 1080969474624847936) (lf 7748542339243313807416) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 1080949679992700956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282160193960349040712) (lf 860290892853379092) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162419) (lf 1062940780920094732) (lf 3162419) (lf 3162419))) (node (node (lf 103364630315148) (lf 6715299469142098378768) (lf 945866978596896842) (lf 103364630315148)) (node (lf 1630279) (lf 1116992771199664182) (lf 1630279) (lf 1630279)) (node (lf 7852679219) (lf 129755191263274) (lf 7852679219) (lf 7852679219)) (node (lf 3391835) (lf 1098959680723779604) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 846758099980615700) (lf 1138823)) (node (lf 2214830105) (lf 9150287701274697891856) (lf 2214830105) (lf 2214830105)) (node (lf 1663051) (lf 864793388674187322) (lf 1663051) (lf 1663051)) (node (lf 13724936101522781798484) (lf 105015709237304) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 2885804043) (lf 1135014318145765392) (lf 891820483057057828) (lf 2885804043)) (node (lf 11745452175) (lf 702645110390882328) (lf 11745452175) (lf 11745452175)) (node (lf 64327672045589) (lf 138546787287112) (lf 64327672045589) (lf 64327672045589)) (node (lf 14020102025499227619420) (lf 1099005860212703327) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3422724115) (lf 1135014320159031342) (lf 8560172049193664806954) (lf 3422724115)) (node (lf 66524816023607) (lf 9298239960631389061144) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892547) (lf 74773166784520) (lf 1892547) (lf 1892547)) (node (lf 3293461) (lf 846751502910849032) (lf 3293461) (lf 3293461))) (node (node (lf 10268876937) (lf 113260637044812) (lf 1062958376327626812) (lf 10268876937)) (node (lf 16980123837) (lf 837765193840148526) (lf 16980123837) (lf 16980123837)) (node (lf 15772246187) (lf 97862910623780) (lf 15772246187) (lf 15772246187)) (node (lf 3473729) (lf 828739303424589836) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483134469) (lf 3424633) (lf 909808494763917332) (lf 2483134469)) (node (lf 30239724199943) (lf 8855256889685120040976) (lf 30239724199943) (lf 30239724199943)) (node (lf 51132458688581) (lf 1080966172667183162) (lf 51132458688581) (lf 51132458688581)) (node (lf 16712130791) (lf 945863686705791044) (lf 16712130791) (lf 16712130791))) (node (node (lf 1946263563) (lf 107212584943640) (lf 129756465610788) (lf 1946263563)) (node (lf 1466419) (lf 7600878297068635340824) (lf 1466419) (lf 1466419)) (node (lf 1761433) (lf 131948912214092) (lf 1761433) (lf 1761433)) (node (lf 1056887) (lf 9002641686692668473352) (lf 1056887) (lf 1056887))) (node (node (lf 46730922074131) (lf 864793393975787578) (lf 8560172053591711318066) (lf 46730922074131)) (node (lf 12953526425) (lf 8855256896282189807644) (lf 12953526425) (lf 12953526425)) (node (lf 16443580645) (lf 801717705861644300) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 1062964969907830792) (lf 3440927) (lf 3440927))) (node (node (lf 14698111123) (lf 1080977173353726030) (lf 891820484533469252) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 95663149383726) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16175194347) (lf 15839256612) (lf 16175194347) (lf 16175194347)) (node (lf 3162443) (lf 9002893890470824935436) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4765048839) (lf 3408255) (lf 129753512460324) (lf 4765048839)) (node (lf 15637733513) (lf 9298023783451228373008) (lf 15637733513) (lf 15637733513)) (node (lf 16040714443) (lf 105558754033728) (lf 16040714443) (lf 16040714443)) (node (lf 13872528070710259515496) (lf 108858027245638) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1171471) (lf 89620667269148) (lf 828753597075750950) (lf 1171471)) (node (lf 12685041813) (lf 8043645190834743672856) (lf 12685041813) (lf 12685041813)) (node (lf 137453651968154) (lf 1080981565829988436) (lf 137453651968154) (lf 137453651968154)) (node (lf 137455464202430) (lf 891787497707962376) (lf 137455464202430) (lf 137455464202430))) (node (node (lf 10268876933) (lf 107215269199936) (lf 1062952878500970552) (lf 10268876933)) (node (lf 103916399648923) (lf 9150449837458353291292) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638257831) (lf 129751767834636) (lf 15638257831) (lf 15638257831)) (node (lf 3244331) (lf 801717702841630732) (lf 3244331) (lf 3244331))) (node (node (lf 85837127663781805736280084) (lf 1135024766928781398) (lf 1099008064604766276) (lf 85837127663781805736280084)) (node (lf 55531042054213) (lf 8855274924974350483510) (lf 55531042054213) (lf 55531042054213)) (node (lf 202318730371176) (lf 129753512927270) (lf 202318730371176) (lf 202318730371176)) (node (lf 3195219) (lf 1098955282677727244) (lf 3195219) (lf 3195219)))) (node (node (node (lf 40133852209157) (lf 878307490117713936) (lf 129754317864996) (lf 40133852209157)) (node (lf 4093992997) (lf 9298086833846011674640) (lf 4093992997) (lf 4093992997)) (node (lf 102158438002440724053245970) (lf 9298276011418640646208) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8389615675) (lf 115455097012306) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187857) (lf 837765199141748782) (lf 7305712387385840779306) (lf 1187857)) (node (lf 30239992635415) (lf 1116976278525280280) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 105012487553032) (lf 778327) (lf 778327)) (node (lf 3350935) (lf 1062942979674947592) (lf 3350935) (lf 3350935))) (node (node (lf 12282159239) (lf 1135014321366990912) (lf 8560235107285029503032) (lf 12282159239)) (node (lf 68723839311931) (lf 981870486714220572) (lf 68723839311931) (lf 68723839311931)) (node (lf 16175145191) (lf 891794096455729172) (lf 16175145191) (lf 16175145191)) (node (lf 3309875) (lf 7231889365801174908940) (lf 3309875) (lf 3309875))) (node (node (lf 778273) (lf 684626313297985552) (lf 1062977068965101642) (lf 778273)) (node (lf 98531217785703672605851654) (lf 963870381587398710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443662547) (lf 860290894866645042) (lf 16443662547) (lf 16443662547)) (node (lf 3539291) (lf 6789167512429386874900) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 9002812830075578630164) (lf 155653)) (node (lf 778263) (lf 8855121781696298680336) (lf 9003056058540317540434) (lf 778263)) (node (lf 127007486173319) (lf 9150512902146787754038) (lf 127007486173319) (lf 127007486173319)) (node (lf 16846315699) (lf 105015306584114) (lf 16846315699) (lf 16846315699))) (node (node (lf 9740205143286557491204) (lf 927848735286345744) (lf 909828284765110308) (lf 9740205143286557491204)) (node (lf 164930771042340) (lf 9298122862643030704144) (lf 164930771042340) (lf 164930771042340)) (node (lf 1089988771729391762) (lf 131948912148552) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599003) (lf 1098993770618060882) (lf 16980599003) (lf 16980599003))) (node (node (lf 1224996691971784716) (lf 95668450983982) (lf 7748461266753439596586) (lf 1224996691971784716)) (node (lf 93696104730988573316399126) (lf 9150512885654113337368) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 876647) (lf 860285394489851912) (lf 876647) (lf 876647)) (node (lf 3326217) (lf 9002812823478508863496) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 113262784528456) (lf 1062977067757142072) (lf 13745439023113)) (node (lf 8389140541) (lf 9298140883638609985564) (lf 8389140541) (lf 8389140541)) (node (lf 1117024664621465828) (lf 105013293318164) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3326265) (lf 1062942979943383052) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1335435) (lf 3482023) (lf 7748515297854340235284) (lf 1335435)) (node (lf 4362346513) (lf 783705505100316688) (lf 4362346513) (lf 4362346513)) (node (lf 58829040082955) (lf 102260219117626) (lf 58829040082955) (lf 58829040082955)) (node (lf 139104933028069) (lf 1098983324787834936) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10403029131) (lf 837759151089598488) (lf 129755525972004) (lf 10403029131)) (node (lf 96218744414351) (lf 7084333434206809341976) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248573974) (lf 1117024657037197384) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020102025498824769596) (lf 6124949611188743929864) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10403094675) (lf 107214598111286) (lf 1062958375119667242) (lf 10403094675)) (node (lf 1405189058732695576) (lf 783712101901647900) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1990851) (lf 1098983321566609416) (lf 1990851) (lf 1990851)) (node (lf 3473689) (lf 7453367386077380771848) (lf 3473689) (lf 3473689))) (node (node (lf 1946378251) (lf 119857706909772) (lf 945859282015502396) (lf 1946378251)) (node (lf 532543) (lf 7600923345159537033262) (lf 532543) (lf 532543)) (node (lf 131957302051044) (lf 108864469516324) (lf 131957302051044) (lf 131957302051044)) (node (lf 3195205) (lf 7453331359479384997900) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9463472261) (lf 3187075) (lf 1062964970713137172) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 837748701165731856) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1495237412451287052) (lf 9298239979323086733370) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577781975) (lf 1044942872669577284) (lf 16577781975) (lf 16577781975))) (node (node (lf 5167521805) (lf 1116999920173121560) (lf 129757942186020) (lf 5167521805)) (node (lf 11289920813158002606098) (lf 837753098675372056) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 51133398278219) (lf 1117010363385823308) (lf 51133398278219) (lf 51133398278219)) (node (lf 1007711) (lf 7748299118475156291592) (lf 1007711) (lf 1007711))) (node (node (lf 10182728842672787832836) (lf 927848738104918074) (lf 9002902918560800620594) (lf 10182728842672787832836)) (node (lf 16711688377) (lf 837755298235498524) (lf 16711688377) (lf 16711688377)) (node (lf 1099008067021611204) (lf 882782499154460684) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3195173) (lf 1062977064535916552) (lf 3195173) (lf 3195173))) (node (node (lf 1286173) (lf 119859854393428) (lf 8560199085085080240196) (lf 1286173)) (node (lf 1597507) (lf 963865983540953134) (lf 1597507) (lf 1597507)) (node (lf 16040943791) (lf 860285396503117862) (lf 16040943791) (lf 16040943791)) (node (lf 3391821) (lf 9002902897670079692812) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208351879) (lf 138549404860483) (lf 945849385739436068) (lf 11208351879)) (node (lf 1400875) (lf 1080943082922901520) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 927847081992372288) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905775554793) (lf 1098987173548294214) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3154239499) (lf 107212853379100) (lf 7748515307749944885286) (lf 3154239499)) (node (lf 16443187349) (lf 927825091357114392) (lf 16443187349) (lf 16443187349)) (node (lf 68725718605901) (lf 1135043453861691476) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658034753) (lf 1098953083654012936) (lf 8658034753) (lf 8658034753))) (node (node (lf 1677910023) (lf 105558753935395) (lf 882806688208945208) (lf 1677910023)) (node (lf 102816351084699) (lf 1080949679992668188) (lf 102816351084699) (lf 102816351084699)) (node (lf 15503777959) (lf 105013292859412) (lf 15503777959) (lf 15503777959)) (node (lf 3522861) (lf 945832893064970252) (lf 3522861) (lf 3522861))) (node (node (lf 103914386186389) (lf 1135026965952036954) (lf 9002956972751445442630) (lf 103914386186389)) (node (lf 97926681115941660810297348) (lf 8855301946572114755638) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1974511) (lf 846770194809847850) (lf 1974511) (lf 1974511)) (node (lf 3359063) (lf 828743699055018004) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155655) (lf 3260771) (lf 828743701471100948) (lf 155655)) (node (lf 1269911) (lf 6715317483540607893520) (lf 134156257230940) (lf 1269911)) (node (lf 1035941177349128326) (lf 1135007169977679926) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727597867123) (lf 129755191328818) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10268778629) (lf 981891930814890000) (lf 129754720567332) (lf 10268778629)) (node (lf 1433647) (lf 9298275985030361579536) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 963883575726948424) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846250203) (lf 15838470236) (lf 16846250203) (lf 16846250203))) (node (node (lf 9731956873) (lf 107214061338670) (lf 9002839863767970807850) (lf 9731956873)) (node (lf 7010591510958326464662) (lf 1116976278525345816) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1892581) (lf 882780300131205128) (lf 1892581) (lf 1892581)) (node (lf 3440913) (lf 828737104401334280) (lf 3440913) (lf 3440913))) (node (node (lf 10330320810210796666888) (lf 119859854393416) (lf 7748515319844572790844) (lf 10330320810210796666888)) (node (lf 12953559227) (lf 7084369475098456277038) (lf 12953559227) (lf 12953559227)) (node (lf 16846266603) (lf 129755191083028) (lf 16846266603) (lf 16846266603)) (node (lf 3506491) (lf 1062947377989959692) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3195253) (lf 9002893894868871446548) (lf 7158066364012550996100)) (node (lf 352291) (lf 8855220860888101011472) (lf 352291) (lf 352291)) (node (lf 99740291233316286277107722) (lf 1135009369000837178) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1135043461982863588) (lf 909832140706365500) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13624270987) (lf 878307490654584856) (lf 1044943972181000228) (lf 13624270987)) (node (lf 1433745) (lf 783709903683698712) (lf 1433745) (lf 1433745)) (node (lf 14430134423) (lf 963883575726948428) (lf 14430134423) (lf 14430134423)) (node (lf 139104664527037) (lf 6936606350433440595976) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14161207443) (lf 963877534855512118) (lf 1062964972189532202) (lf 14161207443)) (node (lf 16711622839) (lf 9150368772665060474908) (lf 16711622839) (lf 16711622839)) (node (lf 7852597349) (lf 105012755988492) (lf 7852597349) (lf 7852597349)) (node (lf 3391773) (lf 9002893888271801679880) (lf 3391773) (lf 3391773))) (node (node (lf 3959644171) (lf 136352529055820) (lf 129754989297724) (lf 3959644171)) (node (lf 1581247) (lf 927837185985019950) (lf 1581247) (lf 1581247)) (node (lf 1957999) (lf 115461539381284) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 1062952875548180492) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 1098959680724238356) (lf 13221601413)) (node (lf 12282290311) (lf 864770298124697616) (lf 12282290311) (lf 12282290311)) (node (lf 61028197556295) (lf 105558754000960) (lf 61028197556295) (lf 61028197556295)) (node (lf 2039929) (lf 1098986074036666436) (lf 2039929) (lf 2039929))) (node (node (lf 86321394720901) (lf 878297595318222876) (lf 6789167522324991524902) (lf 86321394720901)) (node (lf 16308953267) (lf 9150422813661565763608) (lf 16308953267) (lf 16308953267)) (node (lf 138003407855819) (lf 1135039055815114828) (lf 138003407855819) (lf 138003407855819)) (node (lf 115457138689183988937637950) (lf 9002677715489687502856) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182981046450943836164) (lf 981891933633462330) (lf 9003056040948131495986) (lf 10182981046450943836164)) (node (lf 33539064487979) (lf 864776895194464284) (lf 33539064487979) (lf 33539064487979)) (node (lf 7047274567) (lf 909804096918732812) (lf 7047274567) (lf 7047274567)) (node (lf 3162407) (lf 6789068428839538032652) (lf 3162407) (lf 3162407))) (node (node (lf 33537319477269) (lf 131954482479188) (lf 1062964973934362692) (lf 33537319477269)) (node (lf 680003) (lf 1135002771931168814) (lf 680003) (lf 680003)) (node (lf 8855513644349823500462) (lf 882796792805621798) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3359055) (lf 9002920912068589207564) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13356032135) (lf 783715955024183312) (lf 1098971775351734308) (lf 13356032135)) (node (lf 102816082649227) (lf 79170474967056) (lf 102816082649227) (lf 102816082649227)) (node (lf 1974417) (lf 9298086860234290741312) (lf 1974417) (lf 1974417)) (node (lf 16712130745) (lf 111057050501194) (lf 16712130745) (lf 16712130745))) (node (node (lf 13892722831) (lf 1080953531236483100) (lf 1062964971921096742) (lf 13892722831)) (node (lf 134152768077972) (lf 1116976278525247512) (lf 134152768077972) (lf 134152768077972)) (node (lf 51132995575837) (lf 107764958093380) (lf 51132995575837) (lf 51132995575837)) (node (lf 3195139) (lf 9002758780282980319240) (lf 3195139) (lf 3195139))) (node (node (lf 5838921751) (lf 963877535526600768) (lf 7748524324844804292664) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 85767544733724) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 66528037642341) (lf 860285395295158292) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457327) (lf 1098955282677268492) (lf 3457327) (lf 3457327))) (node (node (lf 86321998758028) (lf 1135043458626453624) (lf 1062977068696666182) (lf 86321998758028)) (node (lf 125357547602052) (lf 100061195862070) (lf 125357547602052) (lf 125357547602052)) (node (lf 1974505) (lf 945860936517435434) (lf 1974505) (lf 1974505)) (node (lf 3490135) (lf 81370034765844) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 7305757411287486660628) (lf 1204357)) (node (lf 1564823) (lf 702640711807500304) (lf 1564823) (lf 1564823)) (node (lf 57729259986953) (lf 864793387868880954) (lf 57729259986953) (lf 57729259986953)) (node (lf 13724936103172250681444) (lf 891817741928415288) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1812045835) (lf 1134986279256350736) (lf 103360267517988) (lf 1812045835)) (node (lf 11142328850567594852366) (lf 702645109585575960) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135158293) (lf 119852807913544) (lf 64327135158293) (lf 64327135158293)) (node (lf 2072701) (lf 129757942898792) (lf 2072701) (lf 2072701))) (node (node (lf 1187981) (lf 1080971124630487086) (lf 8560136020396645777450) (lf 1187981)) (node (lf 9076653868811560468630) (lf 8855419023669752184856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876131) (lf 945860934235734024) (lf 1876131) (lf 1876131)) (node (lf 3178773) (lf 7305757404690416893960) (lf 3178773) (lf 3178773))) (node (node (lf 10268893333) (lf 138546787188771) (lf 9002893916859104002108) (lf 10268893333)) (node (lf 16980091067) (lf 7084387489496965791790) (lf 16980091067) (lf 16980091067)) (node (lf 16040943787) (lf 91265840758820) (lf 16040943787) (lf 16040943787)) (node (lf 3375425) (lf 7305739392490930634764) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 1062958373643272212) (lf 2483101701)) (node (lf 1466531) (lf 819734301850910736) (lf 1466531) (lf 1466531)) (node (lf 981897982089117834) (lf 1080966172667117626) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986798679) (lf 891820491177246788) (lf 7986798679) (lf 7986798679))) (node (node (lf 7453250302387237781643) (lf 89620398833688) (lf 129755928674340) (lf 7453250302387237781643)) (node (lf 1974465) (lf 7084369463003828371480) (lf 1974465) (lf 1974465)) (node (lf 135804116066455) (lf 1135020364117164108) (lf 135804116066455) (lf 135804116066455)) (node (lf 139105000063164) (lf 630578720796672008) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 7748434236364146507923) (lf 1116999922186387510) (lf 1099008062859935786) (lf 7748434236364146507923)) (node (lf 12416639129) (lf 819740898920677404) (lf 12416639129) (lf 12416639129)) (node (lf 7852564517) (lf 860280996711710732) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 9002902895471056437256) (lf 3522845) (lf 3522845))) (node (node (lf 12550643867) (lf 963883583041880142) (lf 1099008064067895356) (lf 12550643867)) (node (lf 1581121) (lf 1116988373153153070) (lf 1581121) (lf 1581121)) (node (lf 7584210991) (lf 127556167467044) (lf 7584210991) (lf 7584210991)) (node (lf 3342663) (lf 882782498953134092) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 846767993437601828) (lf 2617319431)) (node (lf 1368201) (lf 8043645186436697161744) (lf 1368201) (lf 1368201)) (node (lf 12322920488879339945998) (lf 1116998268757803072) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 70926621122665) (lf 945864786217418822) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85771571798154) (lf 864780749122306076) (lf 1062942981688213542) (lf 85771571798154)) (node (lf 12685090995) (lf 7600923333064909127704) (lf 12685090995) (lf 12685090995)) (node (lf 137453652033738) (lf 1080977167783460942) (lf 137453652033738) (lf 137453652033738)) (node (lf 2023663) (lf 828737101985251336) (lf 2023663) (lf 2023663))) (node (node (lf 10537312403) (lf 1135014320964337722) (lf 7748479288848530505784) (lf 10537312403)) (node (lf 94905178124558541550665754) (lf 7896071240443822080028) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040927463) (lf 76972190040076) (lf 16040927463) (lf 16040927463)) (node (lf 3326247) (lf 666609716838957068) (lf 3326247) (lf 3326247))) (node (node (lf 51131384569869) (lf 981902379597906006) (lf 1098986069003305028) (lf 51131384569869)) (node (lf 1728707) (lf 9298276001523035996206) (lf 1728707) (lf 1728707)) (node (lf 202317723713640) (lf 1044926379995160614) (lf 202317723713640) (lf 202317723713640)) (node (lf 3490127) (lf 9002956940865608237068) (lf 3490127) (lf 3490127)))) (node (node (node (lf 40133852209159) (lf 837759150552727568) (lf 891810587452260388) (lf 40133852209159)) (node (lf 1053937981793255562) (lf 1116971880478769168) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 47834460741651) (lf 1135012667535818816) (lf 47834460741651) (lf 47834460741651)) (node (lf 1121531563521933496) (lf 1098989372571549770) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 13892706439) (lf 1135014318951071772) (lf 6789203553321033809962) (lf 13892706439)) (node (lf 31339772796967) (lf 963853888912982040) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839352759550854397980) (lf 630578720997998600) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 3285391) (lf 7231889363602151653384) (lf 3285391) (lf 3285391))) (node (node (lf 14429659287) (lf 1080971125838446656) (lf 909828285973217336) (lf 14429659287)) (node (lf 1548349) (lf 1116978477548535836) (lf 1548349) (lf 1548349)) (node (lf 13282196222757368004680) (lf 882810540257738772) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3195187) (lf 6567806579146423091212) (lf 3195187) (lf 3195187))) (node (node (lf 270363) (lf 6862873421732043227152) (lf 1044946171204436042) (lf 270363)) (node (lf 47834058006599) (lf 1135007169977581622) (lf 47834058006599) (lf 47834058006599)) (node (lf 7718199347) (lf 129753781362730) (lf 7718199347) (lf 7718199347)) (node (lf 3440987) (lf 7231871355800711905300) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 8560136008302017871892) (lf 1204359)) (node (lf 2214830097) (lf 9297861653864642740240) (lf 2214830097) (lf 2214830097)) (node (lf 50033081294923) (lf 8855301948771138011194) (lf 50033081294923) (lf 50033081294923)) (node (lf 13724936103172250566740) (lf 1044940129259290680) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5033287691) (lf 878287699444989976) (lf 909834881834975268) (lf 5033287691)) (node (lf 16040452267) (lf 8855139800492854706200) (lf 16040452267) (lf 16040452267)) (node (lf 64327135043605) (lf 1080981565829988424) (lf 64327135043605) (lf 64327135043605)) (node (lf 14020102025499227619388) (lf 134156257845364) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 5570207763) (lf 837769597188259894) (lf 1062957275608023082) (lf 5570207763)) (node (lf 66524279136281) (lf 9298275989428408090648) (lf 66524279136281) (lf 66524279136281)) (node (lf 1892515) (lf 1044940126038065160) (lf 1892515) (lf 1892515)) (node (lf 3326229) (lf 8560136001704948105224) (lf 3326229) (lf 3326229))) (node (node (lf 12416393365) (lf 113262784528460) (lf 9002902924058358759484) (lf 12416393365)) (node (lf 139101174472861) (lf 8855274920576303972398) (lf 139101174472861) (lf 139101174472861)) (node (lf 9224444023324234301610) (lf 105015708942372) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506497) (lf 8560117989505461846028) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 1062960572666560532) (lf 4630618117)) (node (lf 56628540203047) (lf 9150404794865009737744) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 1116994970223018042) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130775) (lf 945863680263340100) (lf 16712130775) (lf 16712130775))) (node (node (lf 42333143932939) (lf 963859940656201752) (lf 1098993765584617508) (lf 42333143932939)) (node (lf 32439284424723) (lf 819738700702728216) (lf 32439284424723) (lf 32439284424723)) (node (lf 16711868569) (lf 136347495596108) (lf 16711868569) (lf 16711868569)) (node (lf 1056879) (lf 666607514057605128) (lf 1056879) (lf 1056879))) (node (node (lf 46731190509587) (lf 878307492936286266) (lf 1062957276144894002) (lf 46731190509587)) (node (lf 16711688377) (lf 9150404801462079504412) (lf 16711688377) (lf 16711688377)) (node (lf 15638241477) (lf 860288693293219852) (lf 15638241477) (lf 15638241477)) (node (lf 3473695) (lf 9002956938666584981512) (lf 3473695) (lf 3473695))) (node (node (lf 12550627467) (lf 1117005970372755534) (lf 8560181070686570725444) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 963865983540887598) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16175194343) (lf 15838470180) (lf 16175194343) (lf 16175194343)) (node (lf 3195211) (lf 7748524300655548481548) (lf 3195211) (lf 3195211)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 828755793682972708) (lf 9597689991)) (node (lf 1515657) (lf 79169938063376) (lf 1515657) (lf 1515657)) (node (lf 13893197967) (lf 963875879145537600) (lf 13893197967) (lf 13893197967)) (node (lf 13872528070710259515448) (lf 1044943978019749958) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1140973579) (lf 107212853313564) (lf 1062950678269722662) (lf 1140973579)) (node (lf 16443220147) (lf 8855301930079440338968) (lf 16443220147) (lf 16443220147)) (node (lf 1126020317460381850) (lf 1080983764853276756) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 8658067577) (lf 945830694041714696) (lf 8658067577) (lf 8658067577))) (node (node (lf 10537312389) (lf 105564055633984) (lf 9002857885863061717048) (lf 10537312389)) (node (lf 138001394393267) (lf 85767007830044) (lf 138001394393267) (lf 138001394393267)) (node (lf 16040911047) (lf 129755191017484) (lf 16040911047) (lf 16040911047)) (node (lf 3375405) (lf 828739301008506892) (lf 3375405) (lf 3375405))) (node (node (lf 85837127663781805736280076) (lf 1080983768276009050) (lf 7748542346939895201862) (lf 85837127663781805736280076)) (node (lf 46734143692805) (lf 864791188845625398) (lf 46734143692805) (lf 46734143692805)) (node (lf 132507192107241) (lf 1098983323579875366) (lf 132507192107241) (lf 132507192107241)) (node (lf 3227987) (lf 1062977064804352012) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40133852274697) (lf 107212047974416) (lf 1098976173398310948) (lf 40133852274697)) (node (lf 2885984269) (lf 1080943082922999824) (lf 2885984269) (lf 2885984269)) (node (lf 102158438020455122562727954) (lf 113254932774984) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255266875) (lf 1044950575089516626) (lf 8255266875) (lf 8255266875))) (node (node (lf 9346855575561) (lf 878304193596047406) (lf 9002812842170206535722) (lf 9346855575561)) (node (lf 65424633258023) (lf 1134990677303197720) (lf 65424633258023) (lf 65424633258023)) (node (lf 778319) (lf 74773166325768) (lf 778319) (lf 778319)) (node (lf 3178761) (lf 7231925392399170682888) (lf 3178761) (lf 3178761))) (node (node (lf 14429642887) (lf 10939367496) (lf 1062964973129056312) (lf 14429642887)) (node (lf 4094124061) (lf 1080949679992766492) (lf 4094124061) (lf 4094124061)) (node (lf 16712016103) (lf 909832138022010900) (lf 16712016103) (lf 16712016103)) (node (lf 3359031) (lf 7453250294686092181516) (lf 3359031) (lf 3359031))) (node (node (lf 221207) (lf 7600743184681767469072) (lf 1044950569250947154) (lf 221207)) (node (lf 98531217821732469624815622) (lf 1080963973643862070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443662515) (lf 882810542271004722) (lf 16443662515) (lf 16443662515)) (node (lf 3178845) (lf 7231889370199221420052) (lf 3178845) (lf 3178845)))))) (node (node (node (node (node (lf 286725) (lf 3514795) (lf 6936804515414115024916) (lf 286725)) (node (lf 516111) (lf 9150269686876188377104) (lf 1099008065544290386) (lf 516111)) (node (lf 127008023044231) (lf 963870381587464246) (lf 127008023044231) (lf 127008023044231)) (node (lf 16309182643) (lf 97862910967858) (lf 16309182643) (lf 16309182643))) (node (node (lf 9740205143287027277830) (lf 107212048072720) (lf 945857082320945188) (lf 9740205143287027277830)) (node (lf 164929563033612) (lf 9298140877041540218896) (lf 164929563033612) (lf 164929563033612)) (node (lf 1089990970752647314) (lf 136347495530568) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980598971) (lf 127556167467100) (lf 16980598971) (lf 16980598971))) (node (node (lf 1224996691971784712) (lf 107214061273134) (lf 828755796099006506) (lf 1224996691971784712)) (node (lf 101717107859607) (lf 9298086838244058185752) (lf 101717107859607) (lf 101717107859607)) (node (lf 942183) (lf 860288693024784392) (lf 942183) (lf 942183)) (node (lf 3457291) (lf 7231952413996934955016) (lf 3457291) (lf 3457291))) (node (node (lf 31337759301641) (lf 10939433032) (lf 1099008063799459896) (lf 31337759301641)) (node (lf 68723839311901) (lf 9150666010240467468316) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925227) (lf 81370236551188) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 9002776796880513089548) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3506545) (lf 882786896999645204) (lf 1597579)) (node (lf 1335331) (lf 783705505637187600) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918146) (lf 981886979388538938) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16980582645) (lf 882810542942093372) (lf 16980582645) (lf 16980582645))) (node (node (lf 11476770955) (lf 878304192119652376) (lf 1098986069003108388) (lf 11476770955)) (node (lf 131403384971431) (lf 783709902878392344) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038389123694614) (lf 1135039055815114824) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139105067245805) (lf 6272523563778688778248) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12013707411) (lf 107214598144054) (lf 9002902914162754109482) (lf 12013707411)) (node (lf 12953526455) (lf 783712102170083356) (lf 12953526455) (lf 12953526455)) (node (lf 1990819) (lf 1098953083654496264) (lf 1990819) (lf 1990819)) (node (lf 3490073) (lf 7748515291257270468616) (lf 3490073) (lf 3490073))) (node (node (lf 3959660571) (lf 119859854393420) (lf 8560235109484052758588) (lf 3959660571)) (node (lf 516155) (lf 864786791604420654) (lf 516155) (lf 516155)) (node (lf 138554573168874) (lf 108858027065380) (lf 138554573168874) (lf 138554573168874)) (node (lf 3227973) (lf 7748479264659274694668) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 9002956945263654748180) (lf 10000343173)) (node (lf 12282355879) (lf 8855274904083629555728) (lf 12282355879) (lf 12282355879)) (node (lf 1495245658989871116) (lf 9298276008120105762874) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16577781943) (lf 129755525972031) (lf 16577781943) (lf 16577781943))) (node (node (lf 5167489029) (lf 1134996726496591896) (lf 1099005860212703268) (lf 5167489029)) (node (lf 11289920815357025861650) (lf 837753099212242968) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 67626206978123) (lf 1135024762163740748) (lf 67626206978123) (lf 67626206978123)) (node (lf 974959) (lf 666607517815701512) (lf 974959) (lf 974959))) (node (node (lf 83418980732527781374738436) (lf 102265520816186) (lf 1062964972726403122) (lf 83418980732527781374738436)) (node (lf 136902151184537) (lf 8855274910680699322396) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892455) (lf 891817738975625228) (lf 1892455) (lf 1892455)) (node (lf 3260709) (lf 9003056017858387312648) (lf 3260709) (lf 3260709))) (node (node (lf 15944730714125) (lf 131948912214051) (lf 1062960575887786052) (lf 15944730714125)) (node (lf 565315) (lf 981880382318870574) (lf 565315) (lf 565315)) (node (lf 16040911055) (lf 860288695038050342) (lf 16040911055) (lf 16040911055)) (node (lf 3457357) (lf 7748542315054057996300) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13355835527) (lf 878285499884830736) (lf 93464662720548) (lf 13355835527)) (node (lf 3959808043) (lf 1116971880478736400) (lf 3959808043) (lf 3959808043)) (node (lf 1071970524325265550) (lf 7896134310629814681664) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16712130805) (lf 1098987168514957382) (lf 16712130805) (lf 16712130805))) (node (node (lf 5301985295) (lf 963877533110681628) (lf 1062957275339587622) (lf 5301985295)) (node (lf 16443220117) (lf 83568521445400) (lf 16443220117) (lf 16443220117)) (node (lf 51133398229021) (lf 9298276037806919712880) (lf 51133398229021) (lf 51133398229021)) (node (lf 8657969217) (lf 6272640657369000624136) (lf 8657969217) (lf 8657969217))) (node (node (lf 3691192343) (lf 105564055699520) (lf 8560172056890246201400) (lf 3691192343)) (node (lf 138001260109995) (lf 1116978477548503068) (lf 138001260109995) (lf 138001260109995)) (node (lf 9076870068535266164902) (lf 81370236092436) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359023) (lf 76971988254732) (lf 3359023) (lf 3359023))) (node (node (lf 103914386186381) (lf 1135039058432458864) (lf 1044943972181180486) (lf 103914386186381)) (node (lf 97926681115943859833552900) (lf 9298023804341949300790) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16175177961) (lf 882810541734133802) (lf 16175177961) (lf 16175177961)) (node (lf 3408215) (lf 846758097832935444) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309923) (lf 1062950677061763092) (lf 77978150488493595035746308)) (node (lf 1269903) (lf 6862891436130552741904) (lf 1099008067020685416) (lf 1269903)) (node (lf 1035945575395639430) (lf 9150666024534118629430) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727597867109) (lf 846777891391242296) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268844169) (lf 1080953530431176720) (lf 1098979471933243428) (lf 10268844169)) (node (lf 25841409253391) (lf 6715317487938654404632) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995624981) (lf 1117005965339246664) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846250171) (lf 134148203970623) (lf 16846250171) (lf 16846250171))) (node (node (lf 1187983) (lf 963877534318641198) (lf 7231970447087142141994) (lf 1187983)) (node (lf 9076653869361651925158) (lf 1134990677303263256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1925349) (lf 891817738707189768) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 8560117987306438590472) (lf 3457297) (lf 3457297))) (node (node (lf 10330428900450345598996) (lf 131952334995528) (lf 882808887232200764) (lf 10330428900450345598996)) (node (lf 106115557187741) (lf 819750794793762862) (lf 106115557187741) (lf 106115557187741)) (node (lf 15906726091) (lf 129752304967700) (lf 15906726091) (lf 15906726091)) (node (lf 3522875) (lf 9002812825677532119052) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1089541) (lf 3277173) (lf 7748524305053594992660) (lf 1089541)) (node (lf 417827) (lf 9150368766067990708240) (lf 417827) (lf 417827)) (node (lf 99740291233317385788735498) (lf 102260219150394) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 105015977672764) (lf 2023543) (lf 2023543))) (node (node (lf 11476885643) (lf 83567715835928) (lf 129755660206116) (lf 11476885643)) (node (lf 1974447) (lf 8043564126041450856472) (lf 1974447) (lf 1974447)) (node (lf 16577650887) (lf 981897974504865868) (lf 16577650887) (lf 16577650887)) (node (lf 139105000128748) (lf 7231754255613330292744) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 12013756563) (lf 981891933365026870) (lf 129753781338154) (lf 12013756563)) (node (lf 12953526455) (lf 9297942725255005323292) (lf 12953526455) (lf 12953526455)) (node (lf 7047258181) (lf 76972189581324) (lf 7047258181) (lf 7047258181)) (node (lf 3440925) (lf 7748524298456525225992) (lf 3440925) (lf 3440925))) (node (node (lf 6107389979) (lf 138549404860492) (lf 1098981670956793916) (lf 6107389979)) (node (lf 1564859) (lf 95663149350958) (lf 1564859) (lf 1564859)) (node (lf 7584211051) (lf 115455096930340) (lf 7584211051) (lf 7584211051)) (node (lf 3162439) (lf 9002857861673805905932) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 3441021) (lf 1062977065341222932) (lf 13221666949)) (node (lf 15503646887) (lf 864770298393133072) (lf 15503646887) (lf 15503646887)) (node (lf 43435743043599) (lf 963875879145504832) (lf 43435743043599) (lf 43435743043599)) (node (lf 66528440393833) (lf 1098986069003329604) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 702640716170477700) (lf 878301993364799516) (lf 6936741474914936373286) (lf 702640716170477700)) (node (lf 12550824083) (lf 9297996766251510611992) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 1135043453861691468) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056439) (lf 747672307484622856) (lf 2056439) (lf 2056439))) (node (node (lf 10182981046451145187332) (lf 1080966176089964602) (lf 1099008063396806706) (lf 10182981046451145187332)) (node (lf 32439015923739) (lf 864776895462899740) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274535) (lf 945860934504169484) (lf 7047274535) (lf 7047274535)) (node (lf 3211559) (lf 6936642381429482881036) (lf 3211559) (lf 3211559))) (node (node (lf 33537050976269) (lf 136352529055828) (lf 9002956971651933814852) (lf 33537050976269)) (node (lf 1614019) (lf 9298122879135705120814) (lf 1614019) (lf 1614019)) (node (lf 1974385) (lf 945860936248999974) (lf 1974385) (lf 1974385)) (node (lf 3408207) (lf 945832893736435724) (lf 3408207) (lf 3408207)))) (node (node (node (lf 7305658333200028598407) (lf 878297594512916496) (lf 828760191729549348) (lf 7305658333200028598407)) (node (lf 129205167055019) (lf 963849490866470928) (lf 129205167055019) (lf 129205167055019)) (node (lf 16107815056) (lf 963875879145603136) (lf 16107815056) (lf 16107815056)) (node (lf 16712114409) (lf 1044946171204460618) (lf 16712114409) (lf 16712114409))) (node (node (lf 11745222795) (lf 1080971123422527516) (lf 9002956955159259398182) (lf 11745222795)) (node (lf 134153036513428) (lf 1134990677303164952) (lf 134153036513428) (lf 134153036513428)) (node (lf 68725718556701) (lf 12818571356) (lf 68725718556701) (lf 68725718556701)) (node (lf 3219847) (lf 6567806576947399835656) (lf 3219847) (lf 3219847))) (node (node (lf 10268893331) (lf 981890282822516800) (lf 8560181064089500958776) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 963856087936237596) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66528037642313) (lf 801722103908155412) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506479) (lf 6272640659568023879692) (lf 3506479) (lf 3506479))) (node (node (lf 103364630364308) (lf 5756068777307456864272) (lf 9003056051943247773766) (lf 103364630364308)) (node (lf 125357547602052) (lf 963870381587365942) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990771) (lf 105014769713194) (lf 1990771) (lf 1990771)) (node (lf 3539287) (lf 1044916484390027284) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 7453331363877431509012) (lf 1335429)) (node (lf 1564815) (lf 7600761199080276983824) (lf 1564815) (lf 1564815)) (node (lf 57729259970569) (lf 864793388137316410) (lf 57729259970569) (lf 57729259970569)) (node (lf 13724936103172250681428) (lf 891813887665029176) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 2885787659) (lf 1134996725959720976) (lf 1044938474622779428) (lf 2885787659)) (node (lf 11142328850567594819598) (lf 702645109854011416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045637) (lf 131948912214088) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727732084829) (lf 129757942186079) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1187977) (lf 1116988376039227438) (lf 1062952877561446442) (lf 1187977)) (node (lf 1515577) (lf 9298140881439586730008) (lf 1515577) (lf 1515577)) (node (lf 1925351) (lf 945830694914506760) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 7453331357280361742344) (lf 3195157) (lf 3195157))) (node (node (lf 10268893321) (lf 138546787188803) (lf 891816086486958140) (lf 10268893321)) (node (lf 139100906021021) (lf 837765193034842158) (lf 139100906021021) (lf 139100906021021)) (node (lf 16846250187) (lf 105014769303588) (lf 16846250187) (lf 16846250187)) (node (lf 3408193) (lf 7453313345080875483148) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4630585349) (lf 3375481) (lf 9002902902068126203924) (lf 4630585349)) (node (lf 1315106069256880132) (lf 819734302119346192) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1053955576127045770) (lf 1116994970222952506) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986667575) (lf 891820484734795844) (lf 7986667575) (lf 7986667575))) (node (node (lf 1155085) (lf 107212584878104) (lf 115454895603748) (lf 1155085)) (node (lf 1974417) (lf 819738699897421848) (lf 1974417) (lf 1974417)) (node (lf 1108003719927611542) (lf 117653516222540) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 139104597409980) (lf 8559919828922833928200) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 1220629) (lf 1135007172595253302) (lf 7231970451485188653106) (lf 1220629)) (node (lf 16711622839) (lf 819740899189112860) (lf 16711622839) (lf 16711622839)) (node (lf 6778560549) (lf 765688908842614796) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 1062960571861254152) (lf 3359007) (lf 3359007))) (node (node (lf 14698127515) (lf 981897981551394894) (lf 7453376426261984362564) (lf 14698127515)) (node (lf 11806208975238779568160) (lf 1135002771931070510) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7449960527) (lf 127550328922148) (lf 7449960527) (lf 7449960527)) (node (lf 3424585) (lf 8560172032700990390284) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 882796790993436708) (lf 4764803079)) (node (lf 1908903) (lf 8855301925681393827856) (lf 1908903) (lf 1908903)) (node (lf 12322920488879339913230) (lf 1135012667535720512) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528306077753) (lf 945864779774967878) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85771370446980) (lf 878307490923020316) (lf 7231952430489609371686) (lf 85771370446980)) (node (lf 12416606357) (lf 864774696976515096) (lf 12416606357) (lf 12416606357)) (node (lf 120410617757850) (lf 9298122896727891165262) (lf 120410617757850) (lf 120410617757850)) (node (lf 2023615) (lf 846751500763168776) (lf 2023615) (lf 2023615))) (node (node (lf 86321931657349) (lf 105557948629027) (lf 846777891189915704) (lf 86321931657349)) (node (lf 94905178124558541550600218) (lf 8043645193033766928412) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16577798375) (lf 1044940126306500620) (lf 16577798375) (lf 16577798375)) (node (lf 3162411) (lf 1062930885315297292) (lf 3162411) (lf 3162411))) (node (node (lf 85835946946058649289785356) (lf 1080981571400237142) (lf 1062977068562448452) (lf 85835946946058649289785356)) (node (lf 1613893) (lf 837769591081353270) (lf 1613893) (lf 1613893)) (node (lf 202318730371182) (lf 129753512665126) (lf 202318730371182) (lf 202318730371182)) (node (lf 3539279) (lf 1044912086343974924) (lf 3539279) (lf 3539279)))) (node (node (node (lf 13745036271621) (lf 878304191582781456) (lf 97862709297188) (lf 13745036271621)) (node (lf 1053944578863022218) (lf 1134986279256686608) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020456222141603906) (lf 9150666030031676768320) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2056315) (lf 1098989367538212938) (lf 2056315) (lf 2056315))) (node (node (lf 13892968591) (lf 819750800632234030) (lf 6936777505910978658346) (lf 13892968591)) (node (lf 31339772796951) (lf 981868287690899480) (lf 31339772796951) (lf 31339772796951)) (node (lf 12839492372788972978204) (lf 860268901815189512) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3293443) (lf 7305676339897124077576) (lf 3293443) (lf 3293443))) (node (node (lf 12282159251) (lf 1116999922857476160) (lf 1062960575082479672) (lf 12282159251)) (node (lf 4362575931) (lf 1134992876326453276) (lf 4362575931) (lf 4362575931)) (node (lf 13282196226605860044872) (lf 882786897200971796) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3227955) (lf 6789167508031340363788) (lf 3227955) (lf 3227955))) (node (node (lf 270359) (lf 7084234350616960499728) (lf 129755928821834) (lf 270359)) (node (lf 98531217821735768226848834) (lf 927841584031563830) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577896691) (lf 1098983323848310826) (lf 16577896691) (lf 16577896691)) (node (lf 3473755) (lf 7748380189865518874644) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 1062952876085051412) (lf 1335431)) (node (lf 4362346525) (lf 6862972500923845558288) (lf 4362346525) (lf 4362346525)) (node (lf 58829174317131) (lf 9150449853951027707962) (lf 58829174317131) (lf 58829174317131)) (node (lf 139104933028083) (lf 1044936275599810616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5033517067) (lf 783715955561054232) (lf 945863679390810148) (lf 5033517067)) (node (lf 11745419407) (lf 9150287705672744402968) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 1135024762163740744) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658288700) (lf 134156257230943) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570256915) (lf 878304194132918326) (lf 9002893906963499352106) (lf 5570256915)) (node (lf 66524816023577) (lf 6715398554930970476572) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990891) (lf 1044909887320743944) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 1062952875279745032) (lf 3375385) (lf 3375385))) (node (node (lf 12416393353) (lf 10939433036) (lf 909830484996472892) (lf 12416393353)) (node (lf 16980091037) (lf 9297996778346138517550) (lf 16980091037) (lf 16980091037)) (node (lf 139104396091627) (lf 105015977410596) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522881) (lf 1062950676524892172) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2483200005) (lf 3473785) (lf 9002920916466635718676) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 9297978747454954586128) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 51132458688525) (lf 1135009369000935482) (lf 51132458688525) (lf 51132458688525)) (node (lf 16712130743) (lf 107764958068804) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957189) (lf 963877532842246168) (lf 127550328897572) (lf 1140957189)) (node (lf 63225878470707) (lf 8855256894083166552088) (lf 63225878470707) (lf 63225878470707)) (node (lf 2039961) (lf 138546787287116) (lf 2039961) (lf 2039961)) (node (lf 1056863) (lf 6936642379230459625480) (lf 1056863) (lf 1056863))) (node (node (lf 15944596496389) (lf 107214866546746) (lf 9002893911361545863218) (lf 15944596496389)) (node (lf 1515673) (lf 7084387479601361141788) (lf 1515673) (lf 1515673)) (node (lf 16443613413) (lf 828739303625916428) (lf 16443613413) (lf 16443613413)) (node (lf 3490079) (lf 1044909887320719368) (lf 3490079) (lf 3490079))) (node (node (lf 14698111115) (lf 1135020368882270286) (lf 1062958376864497732) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 1080959575597350958) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175194319) (lf 134153237332004) (lf 16175194319) (lf 16175194319)) (node (lf 3244363) (lf 891789698207891468) (lf 3244363) (lf 3244363)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 846770192460890148) (lf 10134560903)) (node (lf 1908921) (lf 927820693310603280) (lf 1908921) (lf 1908921)) (node (lf 16040714439) (lf 1080969471202000960) (lf 16040714439) (lf 16040714439)) (node (lf 13872496543863466164280) (lf 1044943972181205062) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1140973575) (lf 927831143905607708) (lf 7231970444888118886438) (lf 1140973575)) (node (lf 16443138197) (lf 9150449835259330035736) (lf 16443138197) (lf 16443138197)) (node (lf 51133398294605) (lf 1135026961187029076) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658067569) (lf 74772964999176) (lf 8658067569) (lf 8658067569))) (node (node (lf 702645114753925252) (lf 107215269232704) (lf 7305793459875714990136) (lf 702645114753925252)) (node (lf 103916399583387) (lf 927827290380369948) (lf 103916399583387) (lf 103916399583387)) (node (lf 16040911015) (lf 129751768096780) (lf 16040911015) (lf 16040911015)) (node (lf 3391789) (lf 846753699786424332) (lf 3391789) (lf 3391789))) (node (node (lf 85837127663780156267462668) (lf 1080983770423492698) (lf 945864779573641286) (lf 85837127663780156267462668)) (node (lf 97926681115943860034904130) (lf 864791189114060854) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16175194349) (lf 860285396771553322) (lf 16175194349) (lf 16175194349)) (node (lf 3277139) (lf 9003056020057410568204) (lf 3277139) (lf 3277139)))) (node (node (node (lf 9739988966106397196292) (lf 89619861962768) (lf 846777889042399268) (lf 9739988966106397196292)) (node (lf 4093992973) (lf 1116971880478834704) (lf 4093992973) (lf 4093992973)) (node (lf 102158438020456222074355730) (lf 5637767240) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255135803) (lf 1044950569250971730) (lf 8255135803) (lf 8255135803))) (node (node (lf 18143082815497) (lf 878307492130979886) (lf 6936804527508742930474) (lf 18143082815497)) (node (lf 65424633159703) (lf 927825091759816728) (lf 65424633159703) (lf 65424633159703)) (node (lf 843877) (lf 860278797419986952) (lf 843877) (lf 843877)) (node (lf 3211529) (lf 7305712368694143107080) (lf 3211529) (lf 3211529))) (node (node (lf 14429905047) (lf 13086851144) (lf 9002956965054864048184) (lf 14429905047)) (node (lf 8389107771) (lf 1116978477548601372) (lf 8389107771) (lf 8389107771)) (node (lf 16175145189) (lf 909808494965243924) (lf 16175145189) (lf 16175145189)) (node (lf 3424567) (lf 7748398199865981878284) (lf 3424567) (lf 3424567))) (node (node (lf 221199) (lf 684626313834856464) (lf 129756465692754) (lf 221199)) (node (lf 98531217821735768159698950) (lf 1116992771199696950) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577880275) (lf 882803389875388466) (lf 16577880275) (lf 16577880275)) (node (lf 3244381) (lf 7305676346494193844244) (lf 3244381) (lf 3244381)))))))
set_option maxRecDepth 524288 in
private def p36440 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xec4186431187620c42169c23505a509e61198278881b0f44206440987a21022205c3d1081510de1e9843688730f4c21c448787aa121a90cc3d324314b1e11992c6a4ab0ec492a530b809a48ca984c04f245d1c8e41e87228e731ce4105530780820f923f6c8070fd91dfe41e877ea60b0f94874c7ab10613fd67fa90e8a6070a6c0558274a6031c6c41852ff8ac6156c33a50e5837e1bc2079c2350d0e1a0416940ef81e603bc01643e5878e0f927fbc6850d6512161ea84849feb3fd47fb849d21c93fd624a84911fe94bf610f837925f7069c0ed52f9892a472239ac7a10e694bde0d7867f08e2132297ac68706d94bce060928903b14b5696a909f1fd2123c85043ef80920fba978c5bd0b7614a2977c3b102e60c3241dc83d10753a8697792f103a6075475052f19d8e073c75a52ef9d7e3ab40e88f1aa5db0a6413952eba09a47542499200a5bb1b3c35744858c0e1212877d2dd16b60ddc5a450e99ff243bc24990e8890b04cc24252e987a6166c29446ef80961bba1b7c3af06dd4b9e10681a0a5cb068410681eea5c704a424352e185a600b413681bd06e14b7e2b1855f0db50b1611782c4a5bb0df41c18c1ea5b70f540948484a5b3124c8d252d78d0e0dba96ad2d51fd6122c7f652d58932124c85b52d387aa1212968c54d00ae15d404292cf902e1c0e4028702a49b0f442ac840c87870eb41cd83c28ecf49343b352cd81c20a5a1b8c3af06e14b2e1d7868706e14b260da81f0a58f166c0598276a58b14bc2ba52c38b92171429443e1878e0f82960ca5d01822d727e5cfd91f9610ec7dc52bf882e14bc1f252bd887e10f48e947ab900a1eaa38dc8050e35178e2f186daa5771eb438ec7930e394ae679c8f4309223ca295bc4411d714ad628b85190d254ace28785110d254ac61d683c2a55f13ec3e687d310b2209438487eb020a07dc25252ad8b6a0eac0708294a5571b7c33c84e50d42175c954c84b109a207a953c5b50bad4a9637083baa5474a3436d52a1855202b407b84368ee721143b9529fa14a14d48ed430187520c0294ec6ff0f494a6e01b83e2a53302a421a5297836e06cc21a529582f200b40d88218a52721643b3472d909a1cb2948c5d9251f49343e6528d8d061a0429440d98b26173206ac0d500260362945c0a9086d4a260ff8104a50f06a426552858b6a1762941c0a908714a0629c858f0b4949fe0258007005949f633f81af06a949ee1d786910db50fb602783eca4f3127408d814c846f14c411b52778aa6016c1fe5275810649ce3a286ff908e1bfa938c04524df044c068526d822a034a935c6870db549a61148236a4cf1f9442c871ea4cb1ebc3d152638a2614342065261808a495a92fc0cf24bb078c10c525b86be086292cc1e70431495e08880d2a4ab19240bf8310a45b029491647bb8f7621143d152498f7621143a15239804e004c1f7522d8036004c05181130122415e0c98218905b14cc020849d07cd205624a811d02991f7e1e685f1023a11f23c8c7470e33206c38c47778cca1b6a3adc1690c6206443acc6610eaf1c9c40388408e1f0ea40b38633060619843be8859106d1bc634284d88ddf029c06746eb8b0a0fae33586da87170f4c2cd80b3086d0026347836c800f049409182188007036c07d80e300ee01e4070922d07d648e401b8035006600bc0038005000636847f490a50bd6036406985a703c607a400d8023004e029c0548695043242448509061213a162492a90a30fbe169428b851f0b1a162c92486db00120b7c129907321020d34387875904d61bbc3ab875b102a1bac37887910eee0e2c16382c10a020c6c2ba4009806e00d46d0807120ae0aa400482b92136098c1a2832f096a192a3efc037006a1434288852b0a7e429c92b9057105a1f7c1299080905b123484f84ad09091f7e32b8007000618743ef882d0dd61bbc3ab878104d60ddc1925257806e00d4004909b0962103a92ac5eb006e00d46d085390b4a145c2c6858b24aa1b6c3328584a4ab14e4924c5eb0b4e16942c686b2a48b153c92485750e9b49143a652538b96119a3aac1730656068237dc6fb0ea9002600480070002154c12183fb24a31d4c3d9c8050f65493e36685d910ae493642c881ca49721143dd47af8dd61eba924c0070002153c12152478f5e491642288128f8f20943e35243908a1d5a916c0fb038a48b491c43f18a820fc2920c7b10f7948e60188035006e3d841f5c3cf005e0faa3c2c6fb0f091f7e409882b24711bd637a87dea47f0024000923d8a9a0fea91dc6ef102948e62ba85070c251de637a87788f631bbc3d85237879e0faa3a7c74f108e1dd291ac8470e9d48ce29e9231879e0fb2917c3cf0a860fc2916c02f01b11d663ba8759000e001400182c70a1209aa915c8450e991c3e2838505000e001400182c704d61ddc41a875a8b572094387417982f205f401645a78b56143c2d3522982f605dc016522782e205bc0165225836e1362911c0e1020d081e10381ff0cf60d5c35092218f0e216442443bd874a0ef2080c0c10201487e11882a504e1487610681f0a437486c8b2843d22e9486e21f844122c148660d981b70871485e8bb843d22d1485611880210a360942909c497091645fa908c47113450196032806904313af69088ebd006200d47a54ebda4223af401d8ea0a42300cc01c803f1d45) (ReplayFast.packedGroup 6 0x4ff611c883ca6af069c33d935703b94fee3918706a7f34d5434f53f78aea4fd691d87a4a7e71b4c35a43f1809a0fc29dbc3af276d4fc602392a100594fbe0249236a7db1c8c3cc83bea7d71584207535984ea09c42cd9358a7d34afc42653e78f26132a9f2c3bd27c707749f0c7330f394f7e0718104a7bb4e1c1f25295819a4a529d1c1a727454f6e0d881b300594e8e1c093a2a7b3059c0c853d7836e07c29eac7130f954f4e2fd92da8613086418482a8a7a316ac39d53cf8fe61f3a9e6c81d0bad4f2e1a192b0a7934e3408353c7836a4b2a9e2c6cf0d694f0e370838502ad4f0634386b4a77f1f3422a53bd8c821b6a9ddc41d277316e422a53b78d160dbc300c6010db54ed62dc8294a76715d49d8d23b0e894ebe34286b4a75b03842da9278a757069c1bc81dca68b0e1c9a253a9a5e604129d3c0e102094e960d393a38cf60d5a9d0c59104e54e7e370939d877a1a849cdc82f0f2d055e11280c526c505460ab815100594e661338356a72f1fa4252539580fa041a9c9c5b526c14e460609384a71f013491b53618dce4d829c6c7230e194e2e0ff9362a71349a49c3c74b0f594e160708267020a4ab49c1d2930e114e0610981a0a6ff19fc20e84caa6fb0eec3938190a6f748a4189537981ce115a9bbc21d01824dd607085b50dbe49e29b9c69109b94dc60a0818ea6df18dc9b6c16d09494dae0b98310a6d3038c22b84150bb14d9e0709362a6cb012c0685363877a4cac0825361a6624d7e98d85d6a6bb1b7c27881a90cf21074350933b09954d6e3f8872aa6b3070426d53578d424d5639a8854a6a706bc33f83568e631cc40825351835e132a9a7c17306254d3613a8372a5134a240ee534b8a820fa29a4d32b07794d1e0b48190a68b1b841de53438036103a9a0c1b709b54cfe2d98454a67b1594207533b8f26214a98bc67b109a16d4133881d25261e1c98b8294a67319ec350820710924cde9498294a66b070434884daa66705040ed45db8e521fea2eac5db0d7a1752998c21f265f1b9c1de532d8d421b0c2eb532b8e221e72994c3bd05164c9e3b0879aa64b208c2ec5323834e0772990c68509b54c7e2d983f508ad4c7635c83bca6371e7c414531981920a2a393c7270f394c5e0ff8356a62b11c426452f7a4be041a979c7cd0e114bb62dc8296a5c30424398c5ab0e614b4637a87a8a59b19e426452bfa5521a82952c01525a54a8602e805f04314a6e37b873ca50f082c4075279820a175c92fc713105148f633c8806a447038c083486184ca0d5a42fc23525c1217610e92f290b7012c92f4859882a4b4242bc3d32541213636f92a68e1f0c743874101843a0402425c4f925ed211e01b92be908b08c4976483d87564b3241ac3a5254920961e3929a900f13e49434805879248f211bc229046d1fe60209278858308bc16043bf874a0efa14ac3ab052909ae116826a885f0f2c21747a1844a488a1fbc3c907ed0ff61e483fc86070ea4181424584560912120c22b0481090e1158242847f08ac11f429787560a5a148c3ab052110ae1e5842a860b0ea41824353874e0d4a149c3ab05250b1e11782c6858708bc16143bb874a0eea1dcc3a507710ede1d283b687c70f1c1f143df878e0f7a1f3c3c707cd11ee1e6847a87f30f241fc43fb87920fea1ffc3c907fd11de1e6847688ff0f3423f4479879a11e2265c4f90995115627e84548e6f1e8439b479f8f421e7a3c7c7a10f1d1dc63d087708ecb1e843b247298f421ca2389c7a10e25082e403820a8e67201c39947c9900e1f223eac8070fa91e4e40387f88e23201c3884727900e1c9a007c793001d1d2e3c9874a8e0b1e4c38246f7900a1bda3f0c8050fc1028641280a09047209441147d3904a1f4a3dcc8250f711db6412876c8ec320943b047e9907a1fa23dbc83d0f6d20be426884a8fe721343f947c5909a1f123c4c84d0f111d7e426875e9017216440546f990b21be23f8c8590fe11f9642c87e48f9b21643e6478790b21e1a3bec8590ef9206e40d882e9003206c400478390361e0a3ffc8350ffd1efe41a87be8f03211c3c04741908a1d02374c8450dd11f6642287d88d9b2184366481190b61b32407c85f0d99203642e86cc9017215c366450b901a142a404c80b0a151d06404850a8e7f2044285473d901e142a105c73f04151cee39e820a8e6f1d0410547078e76082a37cc7370415028638380a0801f1be400746f78dee003a379c6f3001d1bb6376800e8dd31ba40074351874e0d421aac3a706a90d5e1d38356899313e426444a389f6128a253c4fb094d128627d84a0894b13ec252445389fa114a228c4fd08a1115e27e845688530f2c214442d879610b2213c3cb084d11f61e6847ca60708cc98143f1879e0fc297ac3af25e90fbe1e783eea5d308cc97452d7875e4b5a971c3d525c54c4e19d83c2a52f0f4c94b529987a64a62941c3d3250520b61e3882ca623018c931527d874e49f2945c3d3251549de1e4927687db0f3c1f6530f809a48c2004c3af00114c36027923685530ecc1544271846609c213ac23304e909ce119827287d30f3c1f4443587a610d2219c3d308650c3e1d8830e86270ec4189431587620c52240c3d509010dce1d7837286db0ebc1b6436b875e0daa128c23104a109de1198276a43f02ac90f448987aa1222241c3d50905103e1e8840e861b)) (q (ReplayFast.packedGroup 6 0xebc1d883b30a7e48fc12885170a3216843568d9f03a653b40a6523f9aca37646d2806119f653ac0c4921584a6367232cc8051b4236d41ef8db11bb2369420894d50cb236fc24b83e50f52206c40b8d9d05ae0b846cc8d9f0be61a6430d48178cae522232cd4d51bb23694208854d07620eb417292151b3a1eb4382825519f6015c1fd94890ae653ac04186590b660c7418f818b01c62f7c220927887bf37646d28db50822204c40b87af0f5653bc6b28db1242a36fc24b83e507be00f491f843b1a5a112c6d494db8b1e4a2a90acdd91b4a0ec41d99215046214fca6a83e507c6122c21d84411b5a36a469685fb0252163c054804b0a5200b402994daa9ab00dca6a54f18a3e16a2a77c04107ca12646d854ed8232046c1698d98a9c7010ca719268a9d7015c04254e99a4a195c68354cf807e0624a374805900a3764a678e351c8636842a682551a16105401a92690e8a48ec2ba94e78cae094c70854e5a76215c2a67c8051bb2398474a8dbb0086533c69082591c4249a432b94e38e8a48eca4454cf80861044a6783e529c3125c74553dda7ba49a2a6bd4d71c6a1054a6e54d79bb2104420b94d6900b201474a54df814e09e2a6dc5170a8e4a2c22583fa900b2014a6d54dd84aa342aa6dc2551a4153666ec83b10766151c2a6825100c2343aa6bc2551a1d535612a8cfa900b376474e8e61100a36eaa69c51704a1201672494cf082a201441254cf806a153420a805707660eb43d687a50e0a48ec041857301f6173c15c4805806a153420a80570792533c42387a30f5a1e943d787052476201404280830ae615d411080e3018a1b8ca68c5b324f1533e2a6841500ae533c3d783fd093e3a2c24c848b1b1a4f4c74054cf806a1d0c11b54cd8b3602cc13c54cb8f5a53263a58236a98f1fb440754c5806a08daa61ccff07d20ecc1d8850d04a2004491b442b8b1210aaa60cafb297752ec5ff54bf802a48c2a5ec517086d52ee18c831d18c14ece29893b3046d52e629a9268a9671ec437649f393e60c6c4fb549182365242a58c6fd018a020aa57c6f70e9137661d883b31ba3159403682509b9700fc0c494909ad3145c00d82509a63163c9414cff99fe35a4698930d1b95364e048801b01a134c66e88d9308823764698949d87660eb42f58ddd822a0ae26c9cdd119fe35a46c984971bba0b9ca4e4d939b264c3e02185371b9f4e241f34dc58e9649a26e1d3e103b50fde2a683f699ff371467f8ddd0936374267fcdc51b9e364c01f8cff1ba212646e585431b861d2438d814503a24c3c698549f8952374e031840e9b8f027c2c4842c99ff33fc171949c99ff37146e3818919fe51fc6e584991ba137261bc8387187d37166e88d93007e37246ee853524d237246ee8dc51b2614d46e7803f0e921d1c38d881b295d37266e78d93007e527c67f8dc30e921c6c0a6814b03a60624a584dc39b2600fca598d931bb214c46e98dc31b9252de35694b58bd2169aa59d2691b2552c66e482e31b8d527e6c9803f28fe372c29b949f0e9249a2a4fcd931b9e00fc38d814d03a637246ec86ad293d52be0a6861b0d2a527aa50c1c5294152b62a1930ea9571d1c40d8614971b0ec41d983ad171a0c74552549f838a0ebc1d681d3293d52a62fd862ca93f0e846e44dc58be6527c6e24dcf823a046c6e794a51b89529e29e83e8a94b0ebc1d894a38266181c16954a18d2a0e82a4fc3af076217bc2f882d30266373aa4ecdc31b9148ce02792329b87364c13d8dc297cb31dc18e8be4a9370ecc1d694998bda0ae2a4bc3af0766524a6e1cdd91b8652561d783b327414c060a593010c31524e0538270a923052c3c88236a91f10542a6805707f9523601f814b29171e44934548988221534962548787660eb415c548589524b6aa41c4a929031564207547f8a860fbaa3ec117012151ee2fd92e2a8f30e9c33d880aa8ef1df43ca53638dce181611293628c03181430054758cf61a82a39c0c3043a0772a38c6310cb54ee607393b8a8df0214939d27324d10f8694e83e0a8db070434884d8a8d703a4075802c834b4cac1df40bd817a06940ee4355834e19ec1aa54698c6e05b418153a58712099c9d2546782d218c4251546589e24d5aa31c74b0e7d518615d860b05dd517e58e93571599517629b83e4a6af0e049ab545b8b66175a93fc0a7046649fa5edcbd70ade2f6aa2cc31d02ce18cc181545782fe12daa2ac6310cb9514e7e592bd23ed04b6098812d043151460f892c9036609daa27c16702d22feaa26c1b5072607aaa25c6e10cf213949ce5449875e06d410c5447836a0dc2a22c07d27b1510e19c92b0a883091c154541182da5042a1fc377287b099c9a9543b8b0a098aa1cc357077a50de3c48796a86b029ca1953f7a7ee0f8aa19c59104e94f1e1cb93c6a86306d496b542fa5261e541df542d8cfe4ffaa15c21d0dbe50a606193aca84f202c9e65289843a1c443999288a84b137c42584490f8e1fdaa11d3d10209508602280cea5c34b840eb541f80fa0642a0ec59904ed506e33c86a0a80350040ed5419808e024299cc2672671505e1ea83d309ad4ffe13392ad27fe0d5aa0ac2672559504e0da81eea82318dc180540f837e136aa06c6df281708740609278a72f4e5c3e854098e6e1f5aa03c1bb043150169798106a8074d540ee54018e661e329ffc7890ed1) (q (ReplayFast.packedGroup 6 0xb7ca5286151c2a39942f7861b0d2a3a141308e949d0b1444a784e6584c23a6272cc3af0766537a70ace650922125c73c4615a9aa144428f85ef05be529470a8e591d0a124430a86950b523a02742ce591ccb3a142458e909cb31864a4e8e9c9cab05ac11c82629c2b0b5ca6a85110a3219340b5823904c637b62f685848847529415d816b0a9e5424021842305be53542f7851f0a220b5c16d82370e861d243a3874524561eac40d923b1bda385472a8055082e0914a8182429c2b05ac2a786d31c2a0f942b985cf0d66168472c4e559a2a3494a7484910c3137b66a78d611bda34f270ac411293a399472a865724ae385272ace5524df12447404e659cca495e031923e9cab186474e4ded8922201e32b861888475424a5283af0762108c6c08d29100e12446c885fd05a6005401182d91af2495c67b4d7982d615a411c807104c5201e02183c7100e33dca658846900f0ebc1d88045100e36442fe82d30046495a403d4a51b0217c42edc045008608dc3a487470f56206c1f286190822195c6bc8d710226018c0cf80908847542402183c702d6153ca52822b075e0ec411b87430e921d1c38d87ab103637b424e882d108e0f94208926f0846345472a80450226018c0488183033e052c70c81190cae0b4c2f7861888471f6408e85f1102a052c3a0847b08fa186430d821b02d2108c33c84e7100e195c2ed8190a4df1f640b5822b1a9e33cc6a3811d0be2018c3a0847b08fa127c211840b08b2352a6f6c043046e1d243d5871b078e52941d783b11bda353c6b0811d092617f4423814b05a633cc0c18e75802a0074a3e4ded808608dc3a487ab0e3639d4a4b83c7294a0ebc1d88ded1bee047424985fd029a211c16981c51a060054011926e9ceb010c0b58237294a39d4a6c8e85002a008c16c8e1924ae345402a8417299d543e0e2950c9ceb1d2438d816b0a9e0ebc1d8811d092605340e28e7505a6543600a8023022a0342a85c1131a4939d62f785fd078e05ac11587430fb21d0423e858909863a746988e74aa13350ca4e8e48aa0f0ebc1d9859129bd541608a9486aa071d1491d87490e06020c042857501c208840b3831d0c660414180877f0e195406262842ca9ff1054a7554fd81f6521aa7dc083259e15caa7ccd4304fa379aa7bd4f7006e00c46a154f79a1600f467954f58a9a15caa79c06124294e1e2fd92d299ff49a49c383e282d733fc12b816aa9df2f7418e8c54a9db147c13c54e18cde1612a6ec11d29b30ebc1d894a505a617f474254d7882653aaa69c11b023a3664a528daca98700dc1f2929d010539762f385849cb3538474e4dd98a2e16a26b4c3af07620ecc402c2731ad209c21fec70329d505aea61816b07bf0f7c298852f1b410f7e72185371b6905aea618cff100a0f7c0b58e430086376472e92690e921eac12a8d1d08260ff41f14d0f84f637c21fece87088252746ab416b99fe530c1ef88051bb20ec436b83b302d619341a086750a7e189c1fe8e3529da534c20a85171a16018412843fd808649a4a71874524760ff420b94dd0af10ff66ec83b107665364687857100c2173c12882598a2e16820b5ccff29860f7c402816b07fa0f1c02192690e921d143d5923b04b2211c24b82531cb11f4e3e987ea9cb33764a6b854d1cb1535e20b92c50cae386a12cc80507be010c9348745247637641d883b329b2535c030825904a2143428b94ef0b9e1692a77c5710ae6195c2088e14a9af182c6ec8d0f29c6094ca7443fd99fe530ca6b83fd24d1535e67f8dd9298638d42a687452476535c2b885730cae105470882591a15535e3a2923b19fe3764a618e350a9a0ec41d985cf29ae15d420a8d0b00c22e3412854e785e2535417554d7a9ce33faa69cdd91c6a1534a6985a10e8a173c91d857082d733fca618dd929ae05aaa76ccff1bb2530c71a854d29a61d1491d857329bb173c2d354d387620ecc93480351a1616a403094d282d733fca6183df100a05ac40c874b24d2010c01f8e4d1aea52541738aa39bce09ec713416b99fe530c6ec816b1c6a15342b98cff29860f7c4028e4d0a7e173c21086ad1c4e16942c8865984f6379a210c53f0c5a147c2d043fd806a53720b5ccff29860f7c4028dd9008649a43a487ab07ca05ac73294951bd60ff46bc82e704f638aa1fec4991cb105ae67f94c307be010c93487490f560f8c1f287430f5e0f1c114854d29c615cc32c813709261264551831704b205ac02b8d1882d71b8c1fd83fd0b6618c4a2a88410fda1f54251820302d6115421086f695471b8c2e78cff2986201410a83b107662e34128805300c20fec1fe81a10b6618c42eb8821103a1fa494984a328ce080c0b6829715452e3628685170b49196667f94c3100a0f7ca71854d008649a43a487ab07c61c0c3a187af0cb209545c654d5875e0ec4a44c12705a548fe0899215808e066c0484b8d9a321104a4e8cf28cb31b8c02b94eb01060fec1fe8183044216cc32c9215063e2e3290ac16928aa205e3ab818e8cb34a9c3b3883c87bf20146ec83b1075a36846da8da508220f7c32c87b50f5e1c143d194ef1aca205c6df82e51b3a095467d8037291253ac18e831f17b9205e6ec88171b4919664028da11b6a0f7c6ec8da50822153432c8d65008253bc3d6871d0e0a36c424c8573247e36fc40bc817242948fe2e78db11aca) (ReplayFast.packedGroup 6 0x10946f045db875e0eb43a487470e36206c0a694a10c351096a4b825f1be10afe08d8537008649a43a4871b04c2052c0c48d02839b0afc0e684251c120ecc1d685ed1bb9109629b8043078e49a43a487ab07ca211c2088d051c02011408980630122067c17642bf839a14dc02183c7057e046c212949124d2060c3a187490e8e1dcc38d87ab103605341f38847038a086c2ed85f30c36186416384f10dba4d5a2edcd252a16364a212c1cd057e0dd417e8e99039a10921a7c2c5058e0bd41a781dd27c220d2212c16b07460bd412f8e2485fb14dc021816b24d217cc08d87430e921d1c3b9871b0f56206c16282c70ff2052c1f3861b0c320bd417e834f043613c436e81dd0cc220ec39742bf9b2217cc2128d89057e35f46c685e92501109629b8043271214dc1e388470bb633da15fc53700860afc1f3843b1b090afe29b94dc839b073415f8d6d02d60e8c17a82e31ae10afe29b804302d60ebc1d682bf02360e8c17a82e31c421ab41d081c5029a386c38c843b0f520f9a1d1c3af07620ecc5ec826717210afe29b80431c0a10ec6e741cd839a380c6be811b1ce214dc02183af075a1ab415f41cd815207346c68e0d0a6e010c1d1926902361d2438d82e3073e052c710818924e234821d1c11b0a6e010c1d783ad057f0e840e2823da91605320e6c6ad0391028609085f508f9024e68a809d0142389c6a08e311ae6010c29b8dfb023649a43a187490f56024c684825d05d1024ea838de3078e05ac11580550dd2024c04f8e2d0b1e10dc0e683e50826116471541cd893238ba050cd150142039613d8d35292a3572050cd15013a028472495070cb1028617482ef014209eca8840a18c1602840729514839314fc2c785a881cb09ec24c94971bdd028629b80432a2a09ec934811b078e05ac11583a307620ecc1d687430e921c6c3d5814d07ce07340e481d310820de45f18ba705f60afc11e823b0e821ba42c3842501ca39640508ceb0e75210618b816b04560ebc1d183b107660eb45ec8b9b18360bec17e823b0dd203941a08c3d0dca19744208cef04155456a4b827b1ad5544e20b8084aa23525c6ef550f8f3e210aa6cc223077d39f6372865d10861e7c1df409b8dca0efa02cc22b013601640074e4381f6035270ec50f0a3e18b268acd2d293a36ea678c6fb0f5933b612085070589108e0898d92813b0ebc1d8809d1a5a108c6df85fd05a6185600a802324d9142e1c08c1a884702746968423292e365a211c09d294a36b42f884231a5a3684248861529aa35941d783b105a6005408c8023008200ac11a850b1b7634c4261847d0fc61c74676450b9b5a12442f88cf10c32193413283c702d608ac36986d91b52162470e850b1a2a151c2a7859d0eb636d270ec0410e3233b268ac3c702d608ac28585470a9e14a46da85391b7533c6020849110621c6c676c14d038a035a674c6e90e2918566dd94a50a3e14446d684910be20f1c30a861b15471a547424615905639646cb86d3042218542c48da909b234c230ac16b04561d042a78db50a0717a42d244cb8cae43ba211c09d084614cc6d04423813a52941d783b11b4236fc2fe82d305be04646d68d650926010429785010a0605ac11583af076217f4169801d05ba367c6da8d2d1b76541c6cb84230e2a1f6423d847d093e130c6988da9013e1ba402d94811b49108e0a681d31b61027604e85370a6a350c7268e4905ba541c551409da94a0ebc1d884230c2a132c0218ced19e2353c694811d092602746b085fd05b20b4c69e8015003a49a43a4871b0296060c0c4809119e502762658615084633b46788d29294a353c249811d19d2010c2f89269013a1d243a3871b10365362678d4a51c86345473e8e1d09260474678804324d202743a4871b029605340c18189038a364c68e4e1da94a39f4249811d00860ebc1d88e990bfa0b641698e1d002a007493487490e36052c0c1818901223472a81c02301a553763d6874b1c33010c9344d15a94a345424984991cf1345602194a504be537493487490e3603540e28815029e38640c181891a2a0114a78c09129d3006c06954dd8086537493487490e3605340e280d49b2701146c954df802a008c0684e439c863622732c023002a034a721ce651b1933b630a8ced022a34a2676c16b19da03ec26580430846529493487490e8e1c6c381881b24ae390ca6f94e90926044468a54e982d6010c07d92690e921c0c92b871b29d1537608c94dca9d3010c08894a5075e0ec468a8d25023a17f40a6950f05a5537ea52849d0222345408e85f129b3052c30c83b1075a397618e831f17c5390e0b5804301f649a43a4870324ae355c1308cf299db132c02186150846529408a8ce91a9e34a469e809d05b235823adc5391cb9132e30a8423294a390c6768d431c7635d401f949b29be536404ed2690be2125408e83cd02d608ac1d187430e921d1c3ec871b103611ec23e88150296186430d863102d219e427481a904361b74330875b108201543c9820b0dd2027426554d981f600fc6a194d902d5537e07d803f02d6393416c8e1129b349a43a4870324ae0444685525780aa062403f4e6587660eb42f482b88c2b108ca6a851f05b618546a18e271cb2196230ac0430c2a38566e288328c2b535428885ef0a320b7ca5286151aae353c6b084910c3219346f64615a9aa)))) (q (q (ReplayFast.packedGroup 6 0x502636886aea7cf139433c941b2896214c0fa93e6a757087c9d54731843e0304071873127554fd62418511297d4f962f982c4a7bb104498353d1823a523211ec03f0479142626285091ae1372e2988dcb001a533a9d8c6ad0b454e7601f9268a7174ec49345389a4561bf299ec04327b94c960538274a06b1c143da4831891610ec4184ebb806a0154a374e998bd6169a748c5f10c313a1e15c8253055139e620b88249cb3153c2b94e4d8b2209da71fd3d1020d38eea0484549c6b1eb43a5803d046d1bce1e58e2f02421bca717c4c50141203641d880c87f7016c2a983fa8de71bd43794dd98a1a37621f6c54107d938b621e83e69c570f041d04ced99da1eb2713c82f0d3938969cd869c9c3711041f34e1186220c4c1668e09849e14a2702c0e72769051e95d81469c071b9c1dc4e01a64a1e6a6fed39b0d3d122609484889bf7163c2194de780c6102a6efc4f10186087436f838727164f926e7c63102d21b9418f83bf0f321c8c3f4883b0322129420a86609b8b1a440e083709b730e1c1c08ac29b131b8433c939c9b0b01b499e4d81872a4b5a6bec335062535e69fa85729aeb04b49694d7380b6090a6b8c099087e54026b6c27d1df51426284847c9a8f0d649634d438fc21dea694c35904ed342e34284d49063131465c47178b22169215fc5eb0b49047e2c7843680b3166c21c400f809a012402785430a8214f40078059092a3f8402c84952192016424a850f0a5604740178013050209f48da913504ee0d2c1ac914f0bea0afc1634095879a047c04a86e88607066410c41c7836e137202cd053091a412a007c02f0026004400780591d96071c7ab42078a9e015412141c78a1e14ac28683cd20a63fc42f88229038e40d420a805718fe52c42a687af0e82052c20f844b086e40f20e3c5f1081a103c225849f046e081c3a1903d0fb2071c21c4207813208dc3a1924b040e10fc82542078852131482541c7898611da02cc50f005e004c0088d0b00b23b8c0e381cba9921f8a0e3c5f1023a11f426184391e6e13147a040598be204742958d431a8e34a4295850d00b1052e2a6841500ae0fea02cc5f1023a0f346de8db920f635b416282c71ae220c430d86190dba19ec326864f0e2e1f8c38e88150296073c0e581c703a20614350884f10a61dfc105820700b2195c1814d718e3620540e890c09adb17c43bd87730fc220ac30c864d0e2d351e286852b1a8e17c408e8d71105620c43ec871b08f620540a5849f039e35b40c4840f082a420c16a90929ae314342958d470be2186432686570e2e1f8c38e8815039e074484a82d5211135b60648c7e8e2f17c408e847b093e103c260818302961c5c37f94ff215d353e20a8c7e9a8f17c408e8d289a8717c408e8f6b1a5349a43a187490e8e1f6438d881b1a091cfe37d873e9a170474295850d005e00446858f6d1d7634a47c785f5292249a40c187430e8a1f6491d847b093e103c2608fc50c9a34d62a684150ae934a608e8f6d1b963e8493487490e36053416a8faf03a63f6a692c46b0819342e2958d0b2191346691a86ec9a17047401792690e921c6c0a681d12419003e827920f0a1e14ac286802f218a3d147ee8d0b0be204740178013002211ec23e849f0986103c21c91ed23f6015c04c800e9a1737143f1400f845217c408e83cd0dd2003c38a882b0fc634160a5861908f6060c6754cf7893e1302677c7e319db1c740a54ceb893e19342604bd98c92515a420c50f0a1a116420687f9803610da3a7c3972591176e01d80351d5d0e8e96883e6857f0afc93440e581ca0b9c6a0434fa4d20914134d2350e89073629b8e188127345404e8093039a37f46a18d75007e046c13482fd1c9a0d3c3a1926907be52dc724434f82d648ac3b982c50a0e17bc2fa82451c76015402d8d0b1c6a011408884a92a064b4a17ec5350be649a416282bf8ee61d0a120c2bf0e8649a428084ff058a1d3c12042bfa4561dcc67642699a2a09a404e8dfd02d60bd470882fd093638fa134c09d1bfa046c6a1816b04d20bd470882bf0be60bf215fc2bf05fb0b8c72642bf807e14d415f4269a92e0e8c6f341cd8126345404e816b008614dc0e68d391a52046c1348d3505fa34f417a92690e8648ac3b982c50a0e17bc2fa82451a9e014c02d8d47075e0ecc254840f25a6145c011827885fb0bf424e834e85fb0bf41a7c2e31ac10bf604e8d39023614dc02185f3057f176c9344269823614dc02183c706ea05ac11583b3075a0afc3fc8d3d05c635842f982fd0a9e524493487430e921d1c3b987410e361eac40d82c7029a0f9c30d8269043613c41a78ba68ff305ac17a83a28cb34d14160c6f90f290afe24c8d52839b073415f8d6d0932381215fc1cd057e0b0432c8499092e122c6c48d911b0214ec2fd866f0c5a1ab46c64659839a0afc1608d85092612747488e871cf214ec2fd866f0c5a1ab474542c18cb236140b5854f0a6e010c24b8d9105c635c417a92690e8648ac3b98241048a003413382c08cb314dc021811b0932127493487430e9248ac38d8423038a0514748818305c605ac2a78e1b1af20bd468c8245008a014c0888090884b087c9f24423822a035215fd4971ad612646f741cda92e14dc02183c7039a377c6b5811b057e524493481830e921c6c3d5814d108e07142118d02857f525c6ef8df1057e) (ReplayFast.packedGroup 6 0x514c95e8441238d543e02d8244a66713bc9994cdf89e2139c2768cdea8ab543ca2a56438446086c50856418266121a034c17300d1561e0ac81a0947b016cac34a33808a02424f9ca3d13e60c7c18e8a32947b29645038319147958fe20894f4951f2a4c18d8a8e914722b418d88a2926b25dc18c89349f9310ec2208fc8ac7b147429185ccac771b941dd56398252057ab13c37b1681303e55f831b15b92f966078be480d301a4b13563798a6329418f8aeaabd714ecaf556358a7a57aab19c55d081158a62869628ac63007c00d8011049a48a4037562f863e323a5f7c16902ce2fbab16c6e50dce3292b15c6d90da25444af596298a1e1732afbc51b2bed589e36c86d12c2d58968ea920b082247aab11d1e708264742b10c0a501460862b0fc6d92c0e572492d561d80ce1032acbc63107ea565c252561b8b2a09d2b0cc0af0431585e96f8250ac2b056419f92e503de023404581b1036600b411a82e8ac27078c06b5611859236041068310ac1f004400d80d6ac1b012c06b960b8046057a40bc31d102d5816372831f2c09582600d840cac0f165413946fb8df620caab7c383028213b4ab7560587060504271956e902f1b7410d81410c22205a9b8c21b26e154de1c982d12a6d22b6456831d1245580e3ea879cac03106424984a0abff007c20655d78656575aafec39f0d6957ee28c851f0b99204627e937f0cfe2042ab7c21b2ade0eeaaddc2230dca1b440b388172942182cadd556f8f321e7439187332add205e0b38633102d547e1b6951f06dd57e60de8274ab8713bcae155f78a421732afac58b0b4557ce3e9931eabe306d41c982c906dd57be1188235061d55beab7818eabdb51e433d838110921a7a408c7f3102157ae2aa8584abd3162c2d245c38b8e170aaf3c6dd0c221972af2c019004e035aaddd5bb0d61577e19482472bbd578e2b795d8abc3012c0af55df859a0c3aaeec2cd0621576e3ea931eabb30c6ca9d55d7859a4daa331d0ad0826428a32fc6630d76197aaeac01104a1574e0db8486a75703249d555d1836e07b2ae7c37b0cf65736308869eab9703e410c55c9815609d2ae3d2d309b957169bf93cfa79e4eea9cbc0e702da4e5aae1c69f26ab4d540ed47398f121ce2ae0c67b06a54e5e1fa8637272d562e36e86112b1556fe27595bd87b21122addc72306ea1e641dd55b98282077aaa5c3412a95205e40b865cab6f0d6413955b589e2077c9aa86a4ab671c443c655b18046007407c55af85924952ad6c17f062956ae0b684a286670ccc33a503580ae523c81a8082aa6b15bca9a55a9aa9e35ca9cbd39708ad569e23884a2ab4b1aecaa24c0f863e0c646075267a4ce0642ad1c32905e154ce3719532ab430f642768fb4ab3f0b246c0559d841a0c52a85c1672a151bb637f86eca6470df4991559b89b613540dd92d2ab330f642768448ab2f080c22b470f8ade1c3aacac8352736506a84dc417082a426a939d27300fd564e2a693b2ab23010c1f3554180ae5504a7a558f800e0602ac6c633063a1982ac5c4eb0d494fee9fd818eab1304bc10c5217a42e3e7aac3c55307fd1d5e0c887570cb956160bf83128e1f1b8c3875583803a0242ac0d133223a1044892557f9fba3ee42088fc2aafb00d401d8eb8aaf73f7475c84151f8555e62099122a3db3d148eb841323d935ce2a98d72aaef087c1c38834aaeb04b424355738352500ca0d5571a1ce104c87541e186b20bb20efc1df03ea0782ab7c1fd03b555b65718c49063e321aab5c359074155a66298bf106322baaab3cce118e20c6c60455658dca4df2ab1d0c51dc6105c852537d84464df2aa8c0a52aa155860248090a16b42947b5843d21691d963b28828aabf07041b9555da16a429421d90c0aab74a7404447598c661d64a22555980aa54e2a3bc6e5044651da7a3cf351e8e1044796555780d612c42075555a05253248285553a18a42bc20890a4aaa3079c067554f8ea61ecc93b554d89761022a94c0132a5142c67728413216151dea2c94770775552e36a86290b0219d2a9ac6e32a6955261af8276aa8f1054857554587ea1292aa1c415082e46faaa0d2cf010554fe1238312aa7b091c6be553b8c661982a9cc03701064a744125537836a0dbaa9ac6332a671744330953190762082a97c7ab1cf154b615385ccaa57029c0694ce999d20532a94c01b0121549e1b89447037a035a9c4c037082e015410393890105549622d928aaa47018c20655218be6046c1634d799af20f8a678ccf107c5547e0578274a7cf1b849f346f3845e1bca403c52d100d538e29794e2a88b0884a22531786fe4c5a9b3c22526cd215e1d98856a76314fc9d84e2d807a38b29eec52f27b949ae1d7926a9c3700f470d53bb81ce4eea9bfc1af26fd547611293a6aa2f14dca8b551b87064cc26bec1731af9176e02185da86ab0e041aa55198732510a9a2c21f2689211e1e38846aa2f010c1f14e798a5e39e2a8ac52f1c3154462aa85570db5542e3198300aa0f146c2898584aa0701ac2055501841a07b2a7fc55d08195376033821881d703ac10c54c9892e127482454b7823608f2a58c54f04855286111818e917f08c41e88565251922f645e88bf0a51524610f8225044627ba9b4c5b301c61e743cd87110faa208c9b481068b87170c294548b8dbe175aa37c0e30b66115aa2bc0a704ed)) (q (ReplayFast.packedGroup 6 0x5c0e0369702ae0f0e7c35b57058c7a19d2abcc017004a034a88dc06504a1426e20b95789dc3446488d84151de9198e770909b0cc55c0e2b2840c9dc33b8476c84111db550761b0941ca6b74dfc9ad9472a803069ca0093a2a07b412c815843b207917fe30185ff0db5427e246909eae03124485b4fed892e12747f656ff888239e2910d22106ad5bf636e867b2746488434f56fb8bf217dc36d5455844a1b94a2a83beadf308741c480c103b90dc6941868f0b360dc2b7bc67909c21a6ab7ac2252de70e141de56f182aa05740774353a86e0d4ab77c22506ee0ef2976c0e725d95bb63638660add714e42c256e98c7618e429452858dce1e8492f9284adcf0efc10187990e46507aa22c22506324fb4a2256e58d861a72b71c5b510795b8619e96da834b08940d256df8c6219820d2c1a5020d5b760b486310dca0efc3cc87230fd220eca509467092a1972b6dc3992561507e110941e8e4f1c9cb2b40898d8e1762043c1ed016e024a000c0890002021ab6cc4092c665b5e2b086daadab039cb5e56d3aa221612b68c5b30b6a2eb2902c48b092e4812b67c23105515b3696382a8ad970e7c0f9569784a65a5ab64c2252cf95b1e033840aad8b16d461b56c3844a0ef26fecdfd077954c62b785b52a6251c2b60c2250dce4da41de56bf8b6a0a5c3b38c36ad7b16d42eb8767052d30de3718c36ad7716e49dc857f052d4806270847124015ab62d986e30ade176441088270fd25ab2b5cc1a502095a462b79690ad6f06d41c981eead6b05cc0d04f19a31a469c20b8f18ad6700fc934879102895ac6130825f03415abe8e8848f239550ee118851d0a2a50eab56c7d52b2d5aae2fd8480ad5314642c256a78ade1982affc51d2bfd5a962d9967ca6934d2408456a38b664d7ab50c0e326c55a7e2fe82d284b3143412c5691ad221762a98d5310bb155ce10e8389018255ca1a7c319069d5a762cb8432ad370e649e556998736510ab4bc25503414dae19a936aa8730ddc13386e70b6a5a5c14a81f903fe50e2b4bc76925261e243ca835703ea4cba9e8ce05277215fe3ea876e8af715ec2bf928ca6bf1b9c9af83b8829f14dc24993d08293053c0028148acc70f44b31569596a230641c08c6cad270dec5c45691aa62196a92bc03324ad54b62ca952caceb177cb3a566d8a6e59b2613c687184d590e1109642abbf190caef550b863a542a9bcc5b926f1575e32195d6aa6f1a2ca9b568f8d0a4d02ac2c6492b0954962c99524a8630e5ca184e3b89fa38ea184c3b306115a3622f94fead170ba435682ecacc71574294509793ae277c23889cca0cb4314b318fdc9f0f02bc1b2812f03853dfe84b8fab04fa44527b6c54107dd1ffe0c88727076d1e9e27987ff0f4d3d967bd8f7f20ca09fc7b284911ed93dfe140827b1efe12447c34cff8a6e010c67f568997362e9c1bc8b28a0c3316c1c18b6c9ef73dec8305687a40a124c8284f7b84f60a047bd531ba636595ab42c2c925e954b62af952cad070a047c256818a62105402b9274acff42347cf827d221559f698d932eacf758a4af44eb7892e0f9a758ceb108223ada8f7c417082647ba6e7c2231b9d4c6e98d94528857027c2155061a0c209fc7b0506d84f63a9a832d06d20c2124483250e5a1ca047ab3cc49709163cf2b3bc27f1da159d62a095e8a537016c94d5673a16e3fb424a90c2a18f14cc863500ba0124044248900aace30bc4b2782eaacdf14c4907566d8a5e4312b35c5310a6e475a8bfd66b093a124c8bf566ba2d612548b15669acd23b0476284911d9959a6b34849d09263cf2b34cf2d092a3c9ab33c5f30c3559962f8861a95770c6c55d566384fa44ca6b6ceb91ada3b8ab30c05524e90a9e153961aa4eb00d493a926888cb119406c5641a14a447413d9192aab7209401b955aa1d7015c02a90eaa997181cb2053559e3e46c484c9193006e532c73c4069a6aa01a436886270d5d1c3e3738e01266101a615682b708d61c3c19f808f26aa1b44b1586b50d5e0b9c131806903412f8618e8be0acbf050457b4c27872a0dc2387c1170e1d2a3e0d481a7184d24d65478934a87f50fc133878b8f161db470251179f5a445c13e9098acbb0df460b565b8db204b60968482abfb0e0c1bb8b46951f0c7c54740d7802e009406b470f822a1c3aaddc2671c0930de2b785d88e1f4d54add82b3055a0adca04846b2c520fa4b1586d1186e1ad426082e305ba495413182390abe03647e58c4918c22f7c569870f18bd56ee36895fc986f4d5415682b72812182c235962907d258ac36886b509820dd41ca82e305ba0b9c92a960704c6157c06c8fcb186e22b4b2d8c7f17d22d7457181412b7530de65e8afb16ea2ffc61b8bc102820c641338ffaacb71b9445683b90f3220ec32f865d0ade18cc5fe56598446087c54a48c591462312820d0410922409aaacc5372ab1595e37383be915b0c6c18f8ab89147228c18f88acacab01ec0c8565387060edab28c2230319593e093815eac9b099c1494fc188263f02b25c2f506a159263f4872eac8f189c33a56458a9e4ecaaeed31b265d384619495ef1c21382619495ef02fe5614aee8e08abf34bd4afc92d6a8a71b9c2eb5355856e0ab42c585a508d658a295ec67b034e4d543504935967a0c6454f48c5926a2312609cb1d0632304a8e3c20d042602d49134fcb9f96) (q (ReplayFast.packedGroup 6 0xf54319863112462f644b657f1879e0f448f4841323a55fbe16482eaafdb0abcbf651a7a34e46ac2459190afdb5f9423757eb87b225aabf4c8270e22040abf3c3d307aa342abf2c5cb07a20f4c07b8466afc70f3c1ea916522f212448c15027879e0f54bf191c9092a409abf1c3d107aa5f8420891df092640c2bf0d1fd092641222dfc3d107a616fc2334ec5a18209ec897486b913a00841e7801910d602447624f39af7a00ac01083cf003211b4be7886b11b23ce447384bb012222740af8ec580fa3b148db8f2909263b1a8dbc48f09163b0279cc8d908da009c1e7801907a20f4c23488dd01a223841ec83f51f6246ec21f91b69d8b0f3c1ea8ec51e72126479357cf88da009c00c80d32f9d5f7e23891c8a2eb0f3c1e883d307aa26144c684df083a47cc8e18491092611c48fc903b131612ec25c8bd9118a0b948ba57d3836e505abe7c46908da00841e783d3243a07cc9eb92c9242a5f3cbe997dd8bd63f2abedc3d92fad5f6627584df13c95f5e1e783d123a23ca4beac41523755f4e4d389b112fe250c270837f079e0f448c797d1a32e104c78d57cf879e0f441e983d50bd63f2c9e289a7133a25fc25b89a308e20fd48f157bdaf9a5f3c2f597bcaf9f0f3c1e98fcb13415ef62898521079e0f4cbde89a0af9b0454be5c0270032034a929c0f724a55f261648310a1d314cc87449c192562f644e057c7836205540f746038c061202be2d38f261a07b20f0c1e105e10d4e33d8352af8714fc2d257c18db61334bd657bf88b2047abdec5a51f950cc619892eeaf770cc4ac2547586f651d2bdcc43d1ce15ede2b0863d1ba539ae220843d1cd5499e18c9266ad27162c2c686daab975884ae5566d870628729b6c6290a892d1e9b68b47070e31129b6c3792d25499e31b816924ce4db2b35c5fb090d4cf6b35966d21494c1630f86250a51186e982861aa55301041f140e981da03a421b42c78be60b1a6bcc52f0a9e35e256bd78915ad3fbe7b481d11fdd1f4e29b933c801f48dc00783e888ab18c40b485b301c611543e984a28ba74aa42e942c58be60b12ad6c6492b595ed62b2825324aa0942bd9c01b002651f2928c14b24a2081abd8c4592e055ebe059859b04e95eb62ff8486af57143c6f657a98a3214442c257a7908211649188011002652f420643fd87fa1d22bd2c7af029546be8d7849d231d5e8e10f96570f3a1c4411280e3018204129a4c225070603049a4532ba656040ab53c6312d4d50a610e9428af430de49985535863a54d2bcfc31926354f6618c93d8af3b125c70d579b8c020b4abccc5110b415e5e0648424a60317c408e9300af2b2c742788a9e86b70d6c169571189165c42bc9cbe516315c4629b8e1a8213011cb884103820607e408440898dc61e643cd883b104602243305791841a0dbabc7c6e1035213a42125405844a038ca02946eaf1b1d7c3b45789af120aac55682b313fe546454d80c12f1a2c3410e834525624e449d38ac70e220e44413884d161d5e3615989ff056a2c2ca8c8a9b0dc6030410e93ad05562ab23b2c6df28e90a1614287650ba55e2e297841729855e2615a8b0aaf0f06dcb4781ef2e4607c2abac5ff2ae95e161389619815658629c8c21d2721402e8bf900aaf07532c5ec48b792be257401648b5916e22d4016578184aa5612bbfc2db24aa13029f6c22327d95df633a84c0aef71924260570b82425c2abbccfdd0cae3f82bbbc58f08715dd62be85810a5103960728d2cab1f563c10c57738a4614542d457719ed609ec7c2576f8a3a14542c2576d846a5daeb9e82eaaed318448c14c39870a0ddc61c57678a6e14c48b357658a5e14cc90750c78a5e431abb1c51708654f9e20e93e6aec3148c28a85a0aebf148428985a0ad9f145c2878584accb08ccb6743118c7e0c42a84c2cb061953e69ed81ea9c934474852827d1f71346668c82429b4354246d080b729f252547245397822228ca2bac5b9272d0b162a782f50aea204c9158773048a0034162422d845a025c374529b84564a6a281c5390b22140a874c4911c5a43a4b324e158a6a3854b32575d8a7217a42d156e58dc25b949af447d823a12542f8847caeb71a7436185d2aeb306dc0f7575789c2212a96bc39125ad1fce3f987e6aeab0cf41e157538766172436d575185ba49520dfc559081106ee0df81baae875d0c34e5403a8061a7aba7c53f0b415d3641d95e6ae970c9c958574989f62dbaba3c1c10d220dbaba2c34725615d0e42a879f07795d061c39332ae7f15646e9573d8a2a149c31653f985662852999c4ef27f24cca2a1c54307d15cee29d862cae5b0f4c29f972c837706ec0164759863a1d629f0d3e107755ce62ac84b6a6e707049b957378d121a3429457358a6a123434c966499a713f427c8cd2ae67005c014815eac17004cb0546418aae19042945731900213d2b97c58d0b1e1352b96c58f0a515cae01e97190f760f8ab94c4fd09f2027c2c4842eae4f0e4c6e25725803a057a924d249085d5c8e054804b01a55c8605480d2ae3313f427c9718ae3f13e427d85f108ed5c761ff855304ae3732b8dc01d25a50fde27e84fb07ed5c6604c8428a5a34b44b8a571783a213d2b8ac4f909f6047423c57138852492c3fe5711825200b2b87c05707f15c361308e9aae1717d416256bb81ce5aeab84c3b10c7e1b6a02cc0b300b1) (ReplayFast.packedGroup 6 0x1cd23acc6e30ade1d6239ac9a111ba11bc1cf97ce89930ac449e867f09f20e9c44983d107aa2674bf28469120e26ac4bf85b50dc615bc4e7924e877711ac4ce42b1927a132427382b107761cd423797e52a0e139c44988a3136a221c486886b139926d601080192fb62314477c4bb0121228e4c8890310fa21ae37194288e6b224c1e7846b2a0e26144dd89b30ade0f648e843bb927a1324273841d26fe1fdc3e380c9088d0ac6013834b005613240e281c3127a139c0d784f9074e0084234846d07760eb415880f904320584435937f2b8a1fec437873506fa51ca435c885285624221ddc0270032071423680d108d2139c1e783d508860de443583bb114622144c289b501860f642388fb29147139c9bf87fb0e6a4eaa435c4e7035e26cc9ad8886899324f426484df2f79132649e867f09f20e9c44997bd09925fb4221886b2fe62334ae288e108d223bc46c86e30ade16d4927486b873a3ce432fc513004e14841e7801907a61694c0644c991261b941da893d035e19fc010801907a20f5443589ed0ff6210c8e4937f109613240b0903b17b212ec45191e70f321c8c8ba846b08d20244a83865f2fb61254a5088b2a2eb224c37283b5079e0f448ba88b92ffe0f6411181912faa54ea8f3c8930dca0ed48f3917511725ffc11195e32c7626ec1ba8f38a3cf224c37280210032491a4f6c8930dca0ed4010801907a20f543cf871313da13045ec88a323ce491e23584690122541c1df97db044622ca8f3c3b511260f441ea84c117b2228c3cf86e522ea3cfca6c88b8a393224c37283b5127a0f441ea87fb1086212c81d8bd9097612dc451862f0d9e197430591bd873e1aca81dc8c51315409e111965693db0ed41e783d307aa12ec462917513165f942358471120621f48f991c9087a5472462c893079e0f541ec8f3f239211c44da8469212e541c2b791d090d724f41e783d510d612ec473847123920f6446c486b805600640af88c5083a2384235886a918b0f3c1e983d5238647cc249903a8777110c1bc821f11261b940d783d107aa2f6425d88c507761e74399879303b64dfc0a088b893c312cc32549bd91260f441ea89bc93b31b8c1e883d512c6203c4e7c6310c66479c4d148118b66204249ec34b004e148449e8277139e099cbf68910939f0f3c1e983d5223a44a48968831225d24f649e8027079e00641e9846d01a65f744d349c188e256aa4dec6310c6627024d6c5b30b6a2214bf2886e932716cc2dc891491e3491c69a4893935a276423689d908d226f44e7899311265f4c79f89e09127273c4c98893004e0f3c00c88f101a2030cad049d9939e149428989932a0e605431689ed13b22784be988f109de00ac1e7801907a20f54b12902702be066c95c97d7082e104c8de49d99326273c4ec97df13796056bf389e113b226f4bf389e11326273cbefc9ad1e7f0f3c1e984df083a0f648e14f319e523cc42088f3e93b3541c4c989cf00420f3c00c83d508d626b426f83d92fb6024425d97df13b1601e492807d10e5197e32e865f0c66601ac09c415094903b61e883d301d960461d383ab11f9603ebf288b8b01b49b47e5580b8dc654c2bfcc3d107aa18c4bfc5809871e4d72c03c9250ade24cac02c3c1222d600e11c92ec93ab13ec27c89d4b00322e40b489b4a3ef0eac8fb55e58a2614841e783d30b5257947e552fb87024beabffc3d107aa24a45ec89b4a3c30f441ea91e091af0f441ea816902ce235abfcc63311ad243e1e883d511f22f6448757f387a20f5431886332ff15fc62c18262afd7038c30240ed81da119abf4c6e103495f2e1fa9378af231b9c2ec4dc39b865b0abafc02b0042009c00c88b4a21b16d44dd508fa11e443413e8fa0aa1f252c9b989d4a857087407080c3284538bea1b8354884b030421243a3808614dc21d83a31c5d4f3e31f830ea6bb06d41b55339823a5aca91ec9a307ea267223fc4fb09f211fa8fbd7ed120525ee388951c92ef0b24187830d0d9e5e424b8c38d256125ae24887d292c716d42d989072fca26724afc4c51b8d256e2a9950e927b144c29085a491ff031408148d792722f644ed487b856a110e4ad887b12f65f9c4b8897712be5fb447f846b12c610749dd87cf0f8a24f446b84e72fd6110a49ed1f710f625ecbf3897112be5fb447f874f127a25acae251f7822a25da4b5c4df12d525debf682b92f9617acbff49758b0619d2491c37f267121ee4af892311ae1a544ba975f10f525d6bf9846912c521eebff80b71246235cbe9897109ca5fb447f83d323ee10744b1846908d625d443d895b0dbe4a9cbf897e892471a54491896d8bd65d7a491c95f2fda23fc1e983d512460e0449e937312da258c2348975285611ac43d496d92e2257c27897ed11fe10749e7923c9247257c491897512be071401383cf00320f4c23680d11f95248ebf688ff285621ec491846b12c5248ebf688ff0b6a1b7c27883d307aa13f4073935d12e24dcc49e876510a621243ea9479124625dc4ad931f097225b2227c44f27f55fb615697ecafff0f3c1e98fcb12bd5ff61e983d5127e4dcc4c651e797b2249a8f0c87317b222228dec3cf07a20f548f391bd09164782bfdc39d25615fe64678bd911cd5fde19e92b0a0db3ab48368ea2afeb2394435c86b11b15fce1e783d32fa625c44ad841d09ca5fac8e1492387a2))))) (q (q (q (ReplayFast.packedGroup 6 0x1fdc071829312511fde1dd8319044603b43fb82ad10e51fee238892a8fef0eec18c822301da0c5c3bec1c705270b2412393ce81db0c5c0e384c70c7e0a4cb0880ec8527036c0e380270a420f441e980e101c62424be482c90ef903b626380db062e03b414985bf056e1c8643780e711090a4e26380db062e071c013852107a20f4c390886f112226b4be482c905261df610684670da24d32390c4c707aa0f4c9b983d108d61fd414989091222243c481890d07ea138423891de85271b840e381ff07aa0f4c9b980e7136e5ffcbe482c9041a4f3c4d9823909c211c496687f70ff61db43cf8293077a09941ba836a81db071c013891b1136039cbe482c9137e08349e780ed054f1b441538372898f23e407080e710e611ac494444f8c7e0c4a226c38f25610eee18b897108850ac622183912561076e1c882b8838f0ac40158021004e006426384bb116a0eec1e883d5098e2f6422682b1038e224c4a189a1129a249c343873509f20ea43198167063a237410d814109c606a40c793fb0e3e1c843be872d0602076c15d837506de083425b86d501da267407397ed120d0eee158897f098e12ec010801901220eec22682b1038e00ac1e789431342220439a807d02be113c8db81411d8d113e015801902be5fd21ddc4c709760f441ea8bd9089a0ac40e38893005600840138019128626844a68927116a0ea40b3831d0e6a237422784e30776228a39ac687072e50c40da86b305be07ba227c94d09f2008400c82b10056009c45a89a107a20f4c1ea88dd02be06a410d81412072113c81744c78562224c1e783d5098e1cd44d0899d13465f9423489071356541c4bf86e30ade54c48e5849723f9131e263873585622684908894c898f0ac44bf82b1098e0fd44d144c788961134bf389d50562224c1e883d307aa477472991df1342253427184c7101a1cd2226c2b11362253441c88930c221b744a584fd0a4a144c31682b107a20f5427086792dee235c4b68e8f109211344e7880a930b0f4c1ea950e92db0f448f549638726255613a836a929b0ac40e383d307aa250c9b989a69297252c41c85250a2618b415881c711260f3c1e883d307aa250c4d8899d26e6184423489a72a0e1384b12494b856225fa41cc2b11341203e4c584712ff90ac61588839101e0f3c1e9894d23865ef40e383d912960e5449f494d87a60f548f9494b8cbe11a4bde83d9130a11b443e80e3038e5ff427c91f711260f441ea84710926262c5ec84bb124a22cc1108167063a4fec0d48f389073203c158865f2f7a071c44985250a260f4c1ea862d11ae18444aa937313ca11a441c89be91af0f4c8fc42b18cbe009c00c88d72fce5f4c158894c91af203c32f84692f7a224c292851311ae18b44a5861112da48324a6c5130a4216a44a6494b93ca10744df48d7838e197c23488d7129525361e783d31f95252e4a6841d1289235e1ca80270032197c23697bd129603441e7868708d21acc79c88d7083a221406195a11309235e013852111ae5fb413a494b872e5f3a407c65f2f7a071c26f84ed101e3ce4bf3894d072e23aa49ec63306361972407c9b509d6203c47a48d7af7a4f1cbf388eb09da1a1c97a88d70886224c1e783d305b25a14497831b1273486c7cd48d7a5620b6435948c587a20f544a58bd9123d212e36786b290733cfc4cc4837a3a23edc21f91c48fe706a427383832f2d1a7e07193c2856311b406841c78fe6071c158869f137a224c36e88e52fa62714272867b106e4d443f8884906fe506a41bc8e52fa6271427c867b074e10744d997e508d224344e685b5284d0ac63f981c709d6224c30885250a260ac431685210b5248323f9c893038e149428982b10c5a0f441ea884b2fa626844d386110fe62f6490089a28fe726840e3884b11265f4c4d389270c661fcc4d184bb09c213e436e867b074e5d7c18e95e7106e20e4405882f12c6573c43d89aa90971a7c46e481183ea48823fac993221a24223f9c9c10fe65d5a0e3c2b113620ac41e883d5038e2f644ed869f11ea224c4e9880f1022279442584710fea1fa4a3388c511912046158869f2fa623d2407d7d32fb1071e34f82b111ea274cbe989b12fb20ac434f88f52fa6279444983a713a6071c49c880f137e26c449e83752ff2204479c89e890230e9c3718810901f13e4bfc97e508d2246c4f489d90dc61b3440787290fda27044ed84bb119211ac46b831d1332507c44d493d85621a7c47a97d305621a7c47a89d31126279449e84df136124f64f2893d0dc627a4bf68469123626c4ae289be927b5fb448d893d13b316e42da89bf08d227a249ec1af09f2071cbfc83a70d9a1e3c9cc41c787a60f5433b867f038e2792462c9d313ca12ec46289988d3f0ac434f867b127a26c234fc2b10d3e26d64da84f109da274a4dac9b109de268234fc2b1112624f44d889a10dba0e04308869f10921e1cbf693a5120d24f60e282b12bc921ae7d1843b1f491bb68d19193087646b2158d7e705611326376808485630e9c449893d09f219fc15884c9101a21ac4d084e307a20f544bf88a30976268c23883f523bd228e4bf8881134207140158021004e006404888b502be050403e8ec6901b00ac010802700320f441ea846d135625fc371896313b215bc3f687d52b2e268c5ec84bb124e22d4319880d2b1921ae264844b0562) (ReplayFast.packedGroup 6 0x22ca076c4bf038d01ee03d83170566110c18c80ed0942071c159844304460e9423584b9055a0adc4eb89bb0fea245427d816901ce1cec23589bb139a26444d594171e7e277a076c07b038e0acc221831908d603b42e78269127e249415695f712065c2433b943884d301ec15685cf00f6071c1598443063211ac25c95f704d21b0433b9709125a24a426381692be65512134c07b0566110c23580ed04d201ec07682b30886088c18c846b0b9e1fd4373829301ce50e4462931f0f9a4f32149c46b0b9e1fd447e83772cf909a64a29439121101eebf680ed07a20f54c08829317b201ec134893f10fa240c4c582a70442038427d81691c7d09a603d83d107aa0a4c179802701da148413c80210032060c0488317038e0f141e783d3062219bc12b93cf04d23ba47938f231e4a3bd476c8f2d0456016c2a982450be2162429a873e84d30f441a78f351dca3bb4134895a869f071c32683d107aa14cc3b5834f0c32141c2f88eeb1e5e3b7402d824504d309a40e6434f8a660c5c1e783d107aa59a424883dd05b63bac7978edd2562016c2a9834f08851dae415883324561d2c70c8ecf12b63b6a188c0210032060c048807b038e0a4c31f8027062e1dac188876d05be0b743be8f3901a63a823bed2b105711db633a81c68ed7071c149863f062e19d410680210032060c048807b038e0a4c01380ed0a4209e42928627282e1a4cb8485e50a2614842d080270032034c6b646f98f424e0c41e43db8f021d1203dc07b10de01f4481407b80f6008400c818301220f6c03e802701da148413c887704ce1be2383c6d10d651be612b83cf07a2426c77045bf882e448a1edc07b0472061c0c583d107aa0a4c5ec80ed302224fc43e898b01c213ec153820b0ede0eee1338290854f06bc0d3898d2fa6236203dc1870316071c14983d107aa2f64179802701da148413c9811004200640c18091062e01ec03e807300ee24fc481898b09f6098c33782a71312099c1e783d107aa448488c8491224d0a9e0708863038e19341e285690b0619bc4c885b5054e256c3a987510f060c84bc88827041606ac0d686f6854f262401583cf00320f5414b8ff50ede057c10597d3035e263203dc0ed038e0c5c14993cf03120bcc013852104f221dc43e886f00f60f3c1e883d504ce0a9c1dd8fff2242446416f82db224e418c888849106fe38521ddc1c70c9a0f3c4ad84130ea23ff43c182db06420ddc88742a7879e0f4437c4293804e03b42908279004200640c18091062e149401583cf0a360f4416982510526110c15383db10ee21f44378267077616fc17a86f9a1a2104c86945bf879e0f4487d841321f10f6e18b80ed0526110c15381c70042146c128802b0a4a0b4c00c81830122009c2df89032dc201f446680cf07b516fe18b80ed0526110c15381c70042146c128802b0a4a0b4c013852104f200640c180910b7e01f449f96e111b2033c13380c11eea0bd47b745bf804e148413c831707765b6c0138019019e099c46983db81823a9417a8ea887773bbc17a8ee6854f0084013852104f200640c18091123e601c43988f9054e233c067826701823a9a153c5130a425fec15a85a304ce3bea149c0ed30220c6448f980710e623e426387a10446071c38484b9125a13ec0b486f9035e069c49797d3119d03b61dd83190526071c25c892d01da601c1ea83d326e624bc15380210a3609440c183cf00320f444928091125611c47758f2f1e4e016c2a983dd07b60d3c76e42a7afca24a415382af12650a9e43981c7097224b4c03940507ea2492076c3bb06320a4c1ea83d326e624bc07682a709430adc49942a788d624a40e384b9125a24940b483f5263e1f443f487fb09410a4e14980ed07760a9c0e3831705924f3c1238707038e0b249e782392f92084c31f9611113621bc44286e10b7e5af44484707838e0c5c31f82c9279e091c11c961108d626fc48486e108d611b4b5e89ba854f071c18b82c9279e0eec07682472f92083431f961107a20f545ec83d326e61c1c3b582a711d51dae1648317038e18fcb0897c9041a0eec07693cf048e0f441ea8bd90e0e1dac3b684df09c226c23b6c2c9062e071c31f96112f9208341dd80ed279e091c1e883d517b21c1c013852104ea0dac1b983930cee23d437081c70c7e0b249e782472f92083411180270a42095c13a867506d6182c1ba8dfc8ed7009c290896311c91c1e0b083d507a64dcc4ea8223074a1dac0d487070fd21db44ed89d3133211c41fa84a08edb088c0b086588ed700ac0c18019038a057c1ea83d326e60d2c1e889e5130a2714bfe84ef02820fd481842a7804e14844b14293838e0c5c14982a707aa0f4c9b983d117b227540e3863f01da0eec111834b062e5f24b0881610ed626144ed865911ce0e4c3fb476b81f60f541e993730306008400c83d10ed6244448684710122240c03e83f51e5d1dae0e3863f05924f3c11c97c9041a0584b0883d507a64dcc013852125da1dac94987e90f2a1db4b61837512a91db635d86e10946279423889d28e77068c106873b089e1db411c8296854f0eec18b877d038e009c1e883d32f920b241068213279e203415384668cb30e940d48658901b071c31f9611137e1b8448487f706ea0e4c9b380c111c11fde0e382c92f920834013852112a903b61dd822306320c5c0e380ed2fca)) (q (ReplayFast.packedGroup 6 0xad4489835503be213c41d865b0ade2402198c23504620d1c19888f6868f12fc1a343558dbe1a721a3c3430a26232c23688fb2626246433d8917056a244c37184bd03be145429182310b461a74424878706aa0d1c82d82f521190d1e25e891706860ad448986e303be11b447d9313123219ec34e88490f0e145429185a30a260d1c2634513846a05641cc82e8868f11b447d80250462005c465835527460bd413e83471ee5131e989973d230d12f619c837508da23ec11a82eb05d211cc48c838111965b84b9e4473aff64c4cb9941df846a182c0ef837508e5077e0ef88cb0c1608d41cc847283bf182c11a81df12320e6c239c33905d50d1e15980ce83bf071423981df0c1608d4b99833d05d9077e239846d11f6182c11a8347121613bc176813703be1ccc4298765056a244a0efc1df01922412239c9170c22242a236c23504666024465838d06d60db4958833b113e08c410686cf062a23dc2218919067a245c22bc817121501ee0e0807a888708d4119839525e9107e2e282a887f71b940d243d58d4a1ae435143d3864e5b6a1e8c3f50f9a1f9422b86c72a890b0e31981670e461dfc41d818f2a16197409b94608357091428382c2831717cc20985530a6600dc1e3805504560bd44ad87530ea248d43d987030f561de440483fb29d6020c1f193e5058616dc20f80e30316061c0d58e3a879f12a46c2434f8b324c92153c6670db509a691f8113245a017c02e885a838f12642499178828f18ec2b340ed808204740a383e480f708d4119869106e500aea4883b6804f009c78984152321009e20984111e390086111872729410066013852104d25fb413a844301da0d3c03d81c700320f54015802110fa240cb7080cf11b2030425c8f991eee2624133880e805709a422197ed01da0d3c01581c7097e4ac443388a12dc20e3444e9391114d008607680210032060c04880ed069e0a9c1e7807b0056173c32f888100fa3c1c786848b134109a6076834f0056173c03d802100320ed4134818304460244b2b87990f2e1c8c41783d3054e0ae4bf2802b00f6088cb2b87990e461b9c0e384b908da507c1e8888688db060c015816702d260049b491e087a301ec1e783d1283e5284444888509260fd48af43d380561b9c03d81c7079e0f5425c898b131205a4a50917f0282182c31388d913325f4cb7b898c84d309a407681c7097e00ac37383b50b9e01ec43382252cae0ae49b4980e869f0d040e340ed838e0d040138521055a09d401582b308861b9c2e783d30ad203b423587f51c0200ac373807b0772595ca8d838506ee088c453834f11910f4e1e981c72c8e189c01585cf0a2614842d292dc87a7144c290802b0b9e168c03d81c7079e0f441e98115242e25fc25c846b247a45c21eec53307c90f163739444856310548af402b80562644158846d10f90ac601080191322071c1a080fb01da12e404886ba80570ac401589cd07b226aa015c1c7068200ac15883dd0042006426384bf28f90ac615897e500f60f441e781c70682457c157899113760fd425c89d68563009c2908275079e071c1a0807b22020ac41e785eb2f9a3922158c07b038e0d041e983cf22c2162404f82b10042146c12890d707a2457c01591670a9a0f548b183c50032264420a8f07022e51f490a9081097a4024bb3803f13ae273408e8473253500ae0e38583139a0f3c0e3834100f60f5429291630cde160c80584bf038e00ac00c815f09725f4c84b4525838e19bc1a0807b07aa149490997e28a4b071c2c189cc8563071c19b82b0898f01ec1e783d11e0e3c2420885ed1e1d0ac615880ed098e0adc01080190a4a02440e383a510ce088c15783d107aa2f64444816909f611a4390886f110a16e439d888710fa0a9c23894171119149629283d107aa2f6435dc07b0056008401383cf00320f441e9846901a617ac90b88b512fe48f403e8f088a4b008400c8090898f0ac407683d107aa2f6401080191186131c35d8090898f149444883d107aa2f644eb80ed00f600ac1e7801908d626444e689bb054e0fd484b84c722bd1aee4eb8169044601ec1e883d307aa01c40c889910e3e1f9423589bb07ea55148b686bb212e4df49b997d32fce2d1a292c0ed11860f441ea8bd900f600ac1e7801913222734153807d212e3c1c263d7d30926122c0af900c89433c242088f0e87bb01ec1e883118826105c8b742b185625fb429081c7088603b431f807b05660c4433a82b52562230c44893b11e2201f44c8431181da0f441ea8bd900f6071c2c188c313ae2454448899102d20884070941f00fa4f22158c44301da008400c82b301210a9e03d83cf07a20f548b6916308263c2a149c637138101ee18882a700f600ac010802700320a4c158846901da219c46488b901c64f0c45a42b1852611bc15383b505610a4e0e384b906220a9c149807b0a4a144c290851b08d603b445c88bd11920e1415b88c30b66522cb3e882703f2576a1a7d3c711390c46188829300f6071c0158021004e0064bf384bf1186230445d846911723cfc45a4311838e173c03d802b0042009c00c84bf0cbe22d2158d7e505710a9e076887b00f6230c22182b310ce5fb44508317054e229c9c89317113a5fec46442a790f601ec46184430566219cbf688a101c216d418b82b1089a2324a06889c852701ec134c1c7097e) (q (ReplayFast.packedGroup 6 0x4e9c9c2871112a623de413884c810f084404348f580d65372475c4e92ae5239e061928891cb0704348946d090a0dba471c0c10c09238645081ec91bb038c11280c502ae107446cc1050d7a4efc38448d79a6210e42cb86b491a74b9c0f548cfa2ae4554245915081eb03d401648cd84060642465c6e1070a5652464c06f00592316052961291871b7ca0d48c18daa19d245ec22100fa22ee97b8c368af3553c4ad45778af213fc2bb48b98aba5b5a45ac2570551006600c93048213006408448b380325dd2453c0192e6d190600c8640837700640dd48a5803253e2451c0192529228600c93da8af700642bd489f80325ba244ec0192de1226e00c937a912700648e3489180323842446c0191c11222600c9630910f0064b0a45c38032170a442c01928d5054600c81509103006493f487d80324b0a43dc01927e121de00c92f090bf006442f487380324a8a438c019251921be00c922890db00649134179803205e2016c019005914a600c852890cf15bca384865870e55dc431d39b07a9216e11a823106564bba424d0d504fa3dca3ffc2230ffd20e610886da8efb0e243be44738dc211ca419c37f0ec90e8e24583a290231b84a3a480f8b6a5e42406c16b2df5202603697b48ff71b8cb5345c5887a5caa1adc29d0b8904be097835a8fef14ccbce47f58a6e431a3f2c531273905de0bb95088f67029ca0e40ef80320a340ef80ee8f030e0495e477d819256d232fc3b5126917162ca961e8a431b94af1446d882a40d222bc6e12b9d0f4e18f956486d717ec6ba42bd863251da0d7c6e52bb1035e11980d7035e17ac15e41af81ae08cc22b85150a46169408a9116835b06bca1640d7835a173c06b85150a46169408a846d04f609fc7b541ad81ae08d411981ad25ea0dac159852086d70adc06b433183e607c490c8fcb26121ada113c5150a460afa06bc22706ee0f4c1138457035a035c0ef80250a4611a44ae843712c25a3c4b795c509be259a113c235046606b497a822706d62542113c235046606b497a8227066222921e9c2b508ad089e22b8235046606b497a82270dca0ad449d42278b8a08d411981ad25ea21d411383d31239171606b8235046606b497a8317063e5fec49d43d3846a08cc0d692f5046256b44a4822101ae0f4c49d96dd128d089e11a8233035a4bd443a822108ae0c7415a893b044e0efa292c0c524f1115e06b95190ed50dae0d682350c4e0cf61a082ea8663035c11a833081af0cf429285150a4608cc06b8456867b149419e8869046a08cc0d692f511a2077c0128017019e099c1b54525846a08cc0d692f5067a510c2e288d4867b1df411a8233035a4bd40ef8025002e0cf4292865f10ea033c13382c11ef114960d680d7067a08d411992f50a2a148c292893b0b8a115e22b9116867b0ed4159877d046a08cc0d692f503be009400b833d10e91df6a21877d01f608cc01280170f02033c2f591168f03077c07d8720867b033c133833c8efb0df411a8233035a4bd4a2185c512751db649d81a711a91dae0ef8721851a0ae2292c23306fa0adc28a85230b4a445a236c2332d0641aa1b5c2331ef2031446d433d846a08c4119837d219e43dc7bc80c110f25d2c43882f508d90b06064887e835b06b41199773057b445c08a9578847719ec370947510224e7a0d6c1ad067a08d41198385071214949ae88d4835b0cf411a823312f206b41bb838312a64d7447941ad867a25e40d6831706520cfc1a08937118e27ac11186e52c76089e1618798835b08d411981df044e099c4a9836b036a06b444b80290462005c17482eb2eda057c047866f04c5089e19e8979046a08c411990cf21ee43fc17a89370e7e4bbc4f5831f118d06b611a81ad126e1cfc194976a835b077c19e823312f20b044a9837704ce379482f823521ee08c4867822501c221941d5822705ea08ec17d82bd076e43fc3ce825d04be0cfc1058ef3222a231c0d68077295e5312160c33d12f208940ef80e101f60eac11a8025046208cc00b807b06d61c840da89e3034624dc06788f309f20e0c0608f711f160bd417d82c1076d0bfe3ca92930f3a0eac0708225107a0bfc10547518dc25b0c9a288688e7f08d41188337279d1cee27088e28e4308d4118823306da0dac367959c867b0ce411a82eb2e7a5b8411a833d2e8a5ccc174471f8ad2098a35dc34104c51a96194830c8d471b84b7a465f90f221d41bc88688b8b0ddc1c188d08b6f0894b2b452592f20dfc49d452192e60ddc4a7451b9386238c4b389d101825e3a289c2130551131e11296a488e70decb6141df83be0ab40ef82af08de03dc2e5966483bf131c0ef84731bb9131e0ef84730572241429185150b4a009400b846b086e12f69188fca88e717ac48282b710da03142398515002e17b42348901246257fcabf4473856e55e222bc2b70b490d1e257840e8663056419f82e883bf115c1a381df11ee0cc444f8457122e0c7425e846d846a1454291833905d20ad423985a322b5115e1a292b1056621b411882b503be23dc11a8515004a148c00b845707365b842d188cb019e03047b982f51f19115e15a82b3068a145401285230466005c1cd96e10b46033cb3f4347922e077c47b8331113e0e6c1cc891908ae232a0efc32f046a08c49e7830f0c5e4ac40ef839b1231077e48b84bd03be11b447d867b0dba) (ReplayFast.packedGroup 6 0x142438a814c923f3d7484481d11fc924760de81b9005912d625a93ea82a3012c0c9962102a203440f192a0923702c421c491986320c7c5ff4917876205cc10c49158b6a5932489cdc5299524460a9815b01dd243e1c6974a921b506c99d92cc82a3005cb10804b02a20342485c4ef116d242630884ef07a9241e1c693ca920b14dcac8490190fa23ee07782a891f30a64bd748f38a5a49d2478c4170fa523b602b8415031200cc04248e9a5de237eac2848491ab14cc98348d18876257a2fcc5f911a2411c24b902491a3122c246902c8bf3410482643338c7e0cca2fbc437086a165c26c45e38c5a231c2fb85f90bc5231eb54862c916f1b74ae64897834e19eca01488f843e0de49f092fc911723d420648839b0218b200fc5f1003d21fe01a93b290f30aac1384875804609da434c2f512b5142692587d90a111e2e01a8e148f130bd4b85476d8a6a599a28dc51b16d11dae297804107cd1d46416804119d91cee20887d28e73038ca684721874e039c35cc73927311a9628f85110b4919fe1cf81ee8cb30044a74462f890e17ec34086b28c530ebc34388b88c4348dc1f4801124c5186e07193b48a37589c5a6447b9b722a441bd8a9288870b8cba842ff8c6e56aa17bd0c91fc209f489a42c18c52188429441dd91e2523a0edc189260101ee08e849308f5007e29b80430922186a00bc0d706ea077c0ed801f112e0e6c221839f10f221d4434821f034e005c3c6879d263a4e6200bc1df003e035c0ed8897073e21a42218875034e099c1cd8879043e009400b80cf06ea08d4119873303ba01ec0eb81372d163e120eec1df003e035c0ed889707360e7c434844310ea099c43c821f06ea0c5c1db87970ebe0a2403dc01f03b6225c06b839f058221a200fc1df01c2007c06b8375004a005c03d839b08860e7c06782f703ba0bfc0ab88da85ff035c1cf86e708d223b217dc26701c21dbc3ce865883bb035c03d839b08860e7c0128017019e0bdc0ee801f05f6146c17f879c8a37035c1ba932f08d2253a17fc0c112f6077a17dc0c101ae01ec1cd8443073e009400b80cf05ee077c07081a712f618ba17bc1dd03be03841d58235046208cc3b688d512760304133862f1a6e3dd47b7820b05f60584352892083bb089410e88d480f7076c06b807b044a08744bc839911e501ee0ed81df051a035c17b895300f60e4c1c682b913c623cc0d480c112f2077c07080d706ea0bfc08080710a361e7439981dc8a37035c1ba82312d860edc37283172fe227aa17fc9e311e606a406080d706ea1c2c39681dd83ba138c28d42f783b6077c070801f01ae099c17b81a711e60e644bc82ff0e1216ac949879b0cb30a5435e96ee85ff077c9d380c5135d0bde0ef826701c2035c1ba862f05ee1b149ff846913cd0bde0ef83ab046a08c4105816105ee1a9449b42f7846208cc17f816705ee0bec463833f219918be0ef826701ae0dd43b7878d06a30a54361939885ff035c1ba81df075608d4118823306a2432c3c6820b02ce0be4463833f21e9076e00f81db08d21a5417f85150a4616840ef828d01ae55e415c838d12010bfe06b862f05fe0e643b542ff81ae1dac1c682fe8c5f4ddc0ef42ff83be4c5c46841db81ae0dd40ef887f03b6223c2da92ab111601ec47d41db88d2007a0d6c44d057100a61e082b8803f18bc014801f03b6035c1cc88f30dbe035c1ba81df262e2134468881f00f620bc474873b283500a60ef82ff003e076c14685cf2c7a035c1ba8527005218bc1d6839d0722237c46881ad04ce23a49e8868508361b6c26a84ab25a518be0ef862f003d0bfe0ed801f01ae077c43488830cb2225c1ce839705fe21d4133943927a219dc33f841b2682222a32cc65901ae077c1c788fa8cb3077c317c5cf0e41076e00f81db0c5e220c43a81a703be16d406b837504ce38143b492930f1220741ab86b90bad18be0ed801f043a18bc06088f88c5f007c0ed862f043a077c07080c1020a1c2494992ad0cb2099c49d46598736035a317c1df01c2035c1ba86e711c5147620d81671c75076e00f851d0c5e077c07085cf01ae0dd4060936303b60e344bc41db81ae077c14681da8c5f173c06b81df051a076c44b451d80f6007c28e81df26ee007a28ec6df01ae0dd40ef888b0cf213a49f444bd84ce1e2c9d242ff81ae0dd40ef896112f20e5c49d826727a2381420d87692d1e1e24a1e896e803f12f400f89b90a3a279c44788ed043a077c2dc84fd01ae0dd417f89dd00f6253c33d81a701824e64ad993a685ff223c476821d03be038406b83750756145429181a90cf213a445b89730dc21d4432c879502c2202c31782ff112224c245bc0d706ea077c1c6894f01824e64944878c8a3b007c44784bd11da08744dc80d703be0a3406093a70e124a4c702826703b6253a00fc4bd044e005c28a9231003e14742068025019e17b445b887f11b625f4060957e916f148c01284371f9512f606b8399116e55e42918025086e15a40ef828d003e145428e8233002e0ae425e9773246210347e5897d120755fcac0827d2aa522de0ef828d046655e448182b9097a5dcc2f69064897b148c012843701ae077c014801f002e0e5cb4784bd116e266c4a0943f134912f600b85150bd612f2481c39901ad24060ef82331352253c06282671f0923f620d93d091f74c5c43a48f983be)))) (q (q (ReplayFast.packedGroup 6 0x8ac68c510b84364cca880c6e12e8143fe2da979ea1f70e14b72423b86f608ea212c383084943e61c096fca1ef0e04a0050d798c2318c3088c5a825f0bb409782f0a1ab178441c4be5891e2f948e750d3861a0c4c11a8642913757bc44d50d199522bbc18f8c5695830c7c18d8ac09fff3ffc10c50cf9d1611046ae48358dc2389441a50cd8bfe24c2865c37918593cde75c843d1e6d2d669758b5925f217e2863cbdf17463174624857518b142be0bc84a900dd426e6d08e6b0125425e10a84b6947328e436d508385da0e541695081816210d2066c0cb019a00b2451c17d114541fe36886b4a0cf05540ae802ca0c71b941dc505f82b6054c0164f7191423dc282dcf6f1ba541062dd85bd0582230281dd46d090a382281cc16b25bd40d645c8db8a0674a5c7e550318a5a2522812c1bb09ad136e10884da9de709f477950239ece09fc8334f81850209ec7c04509891e142205ac20d016a21ba6a0d4951a81402e1bb838316853ebe7c8907f04fa43fa7d3d1131f5209f484a40e581ca024a6f1c6912b8d007e7d18faf1f4e007c7af4d419b3e350413e8de29fff06ec48d4ffd8046047a7fad4e5046d3f060b387fe82bf001c0af495fa542257a7dbc2c926d53eaeb7d862c9e9701047a546458c8a159a7d2c0b5114206f41d04f8ba2023e4c13e90809df73bec7714f3f806a49ca6f2c1e91bc93bee79f8efa9093212482d4f85870a4ca27bcc531006a55026f2c2db1bc93dd688b977104fe0a048354f71923a0e827b7c50d0a3218b20edc03303b53cfe13d8f1e9e733cac7a484911e753cd6885827b22b53cce248930e9e5f56142604f298b3209ca792c5990db53c8e1408f9e9e3b3804b84494b91ea252c10c4f1592f25c14b6c4f0fa3263c7c20b91b09e1b09cc138850f24713c260ba864a86bf380477a83af11723bd41af888a9e07143c1f4431582fe192416483149df3155c3254ef788f62a8260bcc39182e0dfc6314ef584e609c428b96089ddf3bbc62b837f18293bbe1c2837718591d363a6895a95db2fcc5768ab706362b42776d6fb0c020bba775c63d03012fcea778319063e2fca651d62f15c924666158bb51946571464748ada98224644568ad292332464a5d4ee9815e5522773c49b1e511d4624e87509dc3008c1384edb842a0682764c0af04ed3b1e29c8e3a9d8714e42d24ec18dc61982758cf032286104c89e4eaf8a6614dc86449e78a761aa4b69468b86e61a2c4f34ead8152119a754c5392dd6096435596d2918b012c4624ea78312053a752c2c907413a86345868f116538463678e109d1f45a4788841322e1394e92d97849c7f251ca944e3bad26168a70cd2ff0cea18fc12848a38196228a700c5991c0138462ce86429c131a44aaf41b9837208640958372937f006c4df40d383ce5884ae5801101a538061b082729bfb17fc9694de586e60e826eec39f01a936e647a840e9b03042cb1081c29a6f1a14b4e8fca99db4b7c88d4c6b8c861b6a196c32d058219d260ec06907412ffe5ff8eb1082e3f02607c49f08d9301631f832d2c8d2ffe7d88fb7082a3aba5f3c499093a430a5f2c4990bf12d662fc849d25d52d1e19f891094831634345852894734ef4322852892df25bc63d4a11882e10548dc91c1091a46ea4f6ca5314fe0c6c51c49eb898212cc10c49e9803223020eec52d0cae07724f3c68f0a51279628b89cc93c717fc6ba491992320c745ef49df98e22c2c18c8c0893bb277424c849b22d527768b2849d2305276e24b900c93b322e420646478c8e40a476484132065191e323841708223b0a323cec1082a408a321c6470c8614a24ebc28d03be0ecc136835f10da08624eac27713a7147c16949d18b2e1b6a4e7c2c105d9273628f864a8cd319a436d49c59e565a048df49c3a102422c20890829383164429449bf804606024ded08909323f924ddc4b30db526e600381e512bd26de1af80af1c9926d6259818093671aac36d49b18cda1b6a4d7c4af0db5254eb7586eb0b1a254a4aacfab12aa3e8a2bdc57b0d6926b61c48ae09223084c48881a0896b01ac25a49ab815603e24d4cb5906fa30724d3c459252d26968f695431e56104479949a3806e14bcaa045bf9dc2268c2df8ef6934710442098ef8934316a43408528933b12a4205499b81920314509499981822d324c9c19504312576013895d23112646520837f14b50b1632b852d058926362b3887093132624367964692df2f9c18e8ae092cf25bc4b3495392a6168a4c5d11f225610ec89849898c4e1ac24c2d1872302126c807497f841e07ba4bcc6cf0ce925364b9894d169925ce1c2838316d125b64b6838507062e024b7c3852cd925b663a838916a5259e508838914b5258e5b2838318a52586026952a92bf060410c495da332105c78a4955882e3ab24a9c89f10e525462a085a4929f1d2ca62494d8712315a4a5c4b10815252602a854f29f5251e0cb8218928b2e84553831f1769250eb1080d29283228410c410b8216086249fcf6b0a623f7209ac20f042604d249dc8710d5d24de51a8a670636293249ad56b05d924ce03488729263229c26a424182360bd4120492f82560602496cbe5181e5e4a495cc6b0632301226dc6d309b524a629a939c924f42bc7e1827d224913462688838924b0da413b4921914e136a38ac36904f1142608e81d10072) (q (ReplayFast.packedGroup 6 0x3c9e79392b8912305cc3218890a64b575413150cd84ae56122e8c6e30ba1136e28c84db219933262718cc8a357079495050cb8936432a851d197235610448c750a1802a560a3fad0a10fea429c29690a2a28712b425591428eaf18cc0b38756902f205c626531d91ea474297fc46b2a994b6624b930e9dff104477f519f892e5f428ced195233a104c790518d8c6254ca033c0ab00ce03e28c5c6a72da521b6436802c9fdb3fb47f95137a31e10f48cf51218dc6175a887cb6316ba31fc2718c8296c72d8c64a84e716c12d8e26f84ed16c5437e96c918ea197125c8094fc7a04212648ca411f815a047a28dc51b219644841a583810a3503d66298ca7070e2d9204bc03121be443c89b918b231a015404b40f181e203d27d1cfa308763f1cb9a8fcca4172d64bcd50e5990a31245ae9393175537ee8728dfaa40b10043224ffd89024b4c7fe959aa3fb37ec08f93d72c15476643886b28c071a143014fb38112409a7d1cfa31f765cd47d950a18fea14d429891d8902f2b445a68c55102e2f7284fd0a125fe427a8e8c4b908153c6e78d918f082e46aa8e5d2052395427e84f90a6a397472c24691d8970b13ac27684df1709432e8658c56a18713ac2768b68a143430cb8090a09e5b482c8e8849123f93c9eb3c8f27091a3cb2983c43f0882462a982ccbf18b60dec61753019fee18ba8d7d1af203547d68e88fd7087a47d2480c1b709ad0b3e1678900a5ff125c24590bca5fb030c08150179e9e10f480b52f9abf63bb248dc58f1235244e48994a29fff163c22e8ffe86db0b247db86cf06d94bde2cb928aa56f03540ae8942a3df4adc79551c1a26a116478a4f479e8e47bc8e0841523b121d62cc836710ea5e6a8d0cf17082e468234fcc4d18fe298464d869f19154bc6647831b17d5402e805965d169d4bae59a831b16cd1ac643886b0911723d410c888b01e200b296fcbe918920c6c643486d90da01ba961c643269d244648882a8a5835724729528f832a58849b2499b93364b024d6c9ad251e2a4a4d6c3831359076e32b852d03b536e620792c31b714b3625791f8a587006c0e147f98812102c28b87f889432f34188c267187d0ac61588311094115ee15b80170af5302e605831918e5486e25597c093d318ec90d45bd8bca5c222ddd26b056e005c2dd85bd13d123f613388fc933326645264c0198c6300418c8afca57b461c34c9180a547315c577831917e94a6e3709742a52b4abc9bc528f870a2a828b3c3672479404603e9200a01327449414ead88b23f2a4eec0a31d59276e4ee900913b64042792d4971e4a515a783ca67063e27e2599c0c10cbf197c5998a93063a2d6a158d16705623c1a946c5ed04c502d6187830d0c86084c2c780b4a4ff02b410c5279a2d23e7c22091809b8b511c6e2969c932326441c28a5b06ee292a8bbd169230210ec8bb5201a4022b841bf8ac2a4e72bc49bc8aa8a107420c1785263841e01ba92dd62101a1493e2ff8480a48f0baca4482f09def0044207447b88f63bdc5708379159d47de00e91f687b70c941ed9268a48b491406480c5143149165b680c114d948f62cc8692a43f5c0c90f5239896a119a914ce010db5489e2e5925301ee5b328a1d14304314886a888528a43f561420495030ac20c4a3a9c20727121d4c062952ea423172c908521b8c7a103a908c0f7055103be13780eea4030e141bb8acea3f31b6c45c864aa3ef006c0e18064a3e70044b9249618c860c3a040c0370101049608a89608247237ca51410babc2582c092812302164d9279acf3521193c8e8ad8f2321190c2e70088052c0e487c36d830b1ca547b613f905ca3d72d6416951e7ac1609da8f0c3650385477e08a952a8c3b0784a2b46178c3a140430b51dda8b64a3ca3751cf8f36472641185d4a38f038c9d451c5814e470e14e961a9c4f1b0c71351bba48a591288fc83b0ff537261408fdc8a17372488f850b18e946268c49090a2ff45fc20751b9a31e404c8dbc48f231946b6022825511f5468e30888349b93372488f441f8dca50bc70240ef81de107a4c6d409131942060dd9080a33314d49075191890a17e28c4d10f04fa3e8a8bfd2b5117145d63538c6aa2df032414441eb841a07aa26ec1bb09b9384606b81e92e652f9636a8e1096b304acac449a9abfa26a22fccb590bf2126c5f251358dae19d249cd21b127244d421d8f96a2c314fcb4986a70b45457e4e88432a2871344aba513193a210e288bd5552262445a4e8c59313a118963128872a26b486c7c94f5180863d42898d55529921264905512b8d864e7a893c459297a548a635c3b118d5449659c8b5315362df487f8b28a2470d94a7682d29d4b0bc475282ec9e9700f47a54f51807600fc7a846098daa1b4430485c28de7279436d4097812e1bca890c3871829447e5a28b8106f62d4a88ccbbb1976316c5fc90ff15e5445e8ec849b23a11e0610d814109de1e02859c53f2d26169284ec51f2f313d9e03489b29ec73d8c7b390a1087e3d827b3c43b087a3d9a7b1cf63213a110485949a38822268a88ac03524d1238e1c188e283b712540ed48cb89ca232a076c49301d943fe11190fe914b035c452511384465b727bcc4151ef1230e27288c2927b1b9449e48b58b9622d2433c6e310cd44461c49318911b1924446510d8086517281cc2392071370e10e8dc29a33) (ReplayFast.packedGroup 6 0x3ec04089c521ca47bc86190eb298540c608a8ebd000203ec8188cf7924e41946b68cf708d940c6235810f00020adc7008e530de71bcc4dd962907d11bce4df91c30de609d24e2d1d7138a42926bac03320612fbe2568d7495d318048b386da931b1abc96e898c956f2fbc574816d156d46ce4e880e8811f0cfc0d04001811e04540008159236546de2868918a367000419f92e703d9468676482a899df03ec4a68cef213122e645c840e901b325c4068c4c9f9b1024b1985610e293f2606b85450d613cde79b8f2a906f47d47e488369073119c269c0b109a620e238ac0af1072166438a4edb890a0bb2000c08f00013abe32b90c89ad35e0c92a4001822a0002677cf1f23625a048cd4ced8d4e47e2672c83906d23c92606cc75181a0c6c67249e797f232f418d8c5a912731345f6831b1931220e6548c5706362fd2406d6a319151f7e757929e8d1733bc3ef4433893246da036c263046201b401640819e8243048f496812411000619f82b7021e000404084bb08d612fc1c596cf2f521a2ca5382ad1d865ad49738edb1f9609cc77c8d75086617e429d95eb2572220a345c2b72d9e0ab41398275075e02bc4c940818002043c19f82b7097611ac1c58081292a1c5c2d386a50a7e3c643458007132602bc4db81c306d21aca345d6b5034205bc8414081800211ac25f833f021e1a2c0408195056e0ab413182391ad254b440689932f0a394c057836904ea1ad4287862c81030ab40ca82631ad20202345c33f097e0004156868b04c606840b88edb2d6a2464b0b88050d0e3dba345c2f11db64b9cb5a8e0119da098a219cc7f195632ec65b96ad19790f868b281c7201902064c997851ca60d941754001867e0adc25d846b097e00040df976f2d9e5ea4a5382b3055a095c76180810a765cec96193e52cfe39247ba92df219e279a040c46b09760adc04093e51eea25341d090e5207610cc7e54081830603ec35786b71a6e02049f28fcd1c9100060008543067e12ec08782b705660ab4449853f0d4a2e3434583e10b4a0b7c96d92ff2e5e00244c5d3db13163e02449c2b7097e50ec13188931ede3c8448c4b63816210da48cc23902d65ad4973911a912712ec11c816b06d6150c2358f21047205acb5a92e71126446c37897629127224c0d04001897e0cfc15b8001171a4bfc15b85a708d61a9425d82ad07c24b6c6fd82b309760adc2d386a51e324d2c9ed89190d663e04343898b96c6402c8724919a69612ec78c846b056e0dd41ca90e51ec624e45b191f51232195c4c591d487c32e34b5a92e71db60f82000c33f0976060c07d82631b0a00028cac5b326c10006b3f90650002195c17b44d389a610e2874cd6d1c92105c83240819ada392449393e500ae0202790c2e71ee91a2e29f86ad05ce0e8412c976125ce0b743454f198d0a566a78bcb8d2dd53c4e9f4895c812f3c6c4aa8f19012e3c5c79090e91e25025e78c8097082e468487491b2812f46542468096800341946b68927277e47840008d349127014444949d5815e2d641b289d4a7d72d641b2979aa7d316fc13f8bfea53b5d948eb852d23b5447613d911c80034b3c00043e1a236098a040c03707c2020203fc03707ce4a7403f53e59ada39242098926a7c3555c23353db8cc616fc13e8bfea79b361415492112c654f267ee91d7088248227b8c06f1ee14f1e72490652f1635b28b0c6cf22c11a361d8891716b21a329dfd0651ada105449353bd9b0a098a9dac38507062e2a4e9c35913a656da195d44905aa07bc0d8832b05a54eae86291e18a6214b4864468d815e478226ad46d258e09dc34684d4a75315bc04453a38b4e2e348ec539b8a821c5a8ccd19924d1445610c8b5922294e660d9921913ca44c27f6c2731ee93f6e26784349f9b33fc5f3909f25b63fb24c5c98b04fa3f6c21d8fcca7270e149cf5389a5da20f453545f78bee135a966c0a301f1498e2c692cd2d2517fe2ff91f8a40b0144a8081ed24c623828e5d49115252aee55d8ad4a247123c8b150178032227cba94c33a07209423e3c67b0cf230ca350c6dd0d35112622486a10f8e2142796d1cb1e5904d6154813511f508f608e848f047930c61c08c3097c3405c809473f88425d3c3339692865b1cfc19640eb81d61962495cbe112551ce636f87389b8b0e2c6e25115815e448a889c5352229440618f9112a15f171c90250338dc25bca45ac0f71169270611989c0931f005c15b898e9393005c15b89c89f4b006c7d242c3863a0b0a811c011215d1c8627e87209e2b44d478a4fcf83ce40ca69bc6ab1a6d0cb631f832c8bc714ec2f148d78152235a7e0c2232201378e0e08de29f4f0c647e04ddd856e3772321c5af0b621d02289c81b0c2d0b361668643062621f42894be1863e2f827c0cf8120463e9a0e9d00703aa074c7a64f559eaa3f6c24a8fce859f0b44167537f979630f4672931719c13b5eb3b8ed6a6f722840f8537785724da612582a8a6cb54fc1099440a6b7091c47d535184a6484415c51eda3861b6a803d00722ae07447c8516ba42645aa7d7cfaf050247b27bec2811ef609ec21d8f7ca69b494c15c533b8b2257e49d053339cca03549e382d2a57321d436d527f848e0ae27d1c91b24fe5dda00fcf6324d21d1c40d8f81003e0a04983401f9f46007a7c0cf811f4d2dfe123958496732ce45bf831b16a5))) (q (ReplayFast.packedGroup 6 0x98a203c04502264a84519819712850d1e3578407096d021e0038086864f0e7c2f5800703e604542378065800e0e7c0f78211041e07cc235846900ca0d1c19382f08663494c90885cb135e3612032c0070b1e486433f4007866222842c792190bd6228cb91874f03e20e7435592c70c8a0ae43528bd908ba116c9088993000e086436d80651dd627aa5ecc11f1bf623165f7821891470cc4450800108d604541cf91fc91430cc4450846b252e045481848a186620e7cbc393f30d6a4f148048683243207c2425d47b25c61a04357414784a6051a383c56f1d6919062f38f16896f25e435744078d061a04459433182b20e7c198840722ce1ada203c15906620e7c20384c10c4e1acc4bc86831d85101e0ac834109810cc6b47839f2f8e462406b815d0662101c17291a12e0e1acc42593a308d622143698641096e4c4400f4407866212e4b47839f2f8e462406b815d02b24c34bfd870708d622142df840711422e343ad88a30dae425a451c6412892086446281b3022e39344518f1315d9228e7eb82b1127230841bb8c488c83035c32048a181ae4f149f984b70c83228c90e4407873e5f1c06b888508d612e425886410d6e1ad49f9862b043221c420388a08c835c0c3208b8d2a46098a383c39f06621b6406b815d2f8e11bc07884670962100c9bd9487256d1b6636a86d90e0e42cc83f4331ad1e0e7cbe39189056e11a48d085bf2ff60cc22dfd21f17b10cc615b91a109725a3c1cf97c72312056498691e70bd61ad49f986870d0647b457688ad0af60abc198955d1e5209a495b827b00d616fa8f6c6b50d0e0abc7948f34a3cf3f5c45685eb0dd94686172819d2e0d4626a3d9300a2cf189c26051558a6a52ac9345153842648e288acdd327794426a20864aa1df095490850e5843a030497050c384fa4422836c117003d40c61cf81f0a047489c15c4fb3841e06d48d045dd84be3eca2cfc53b0d4e167c2ee96fb24413f5e8a9915522ae20c48a84fcf83524c52312c23902d608c43124ec38bce3b0a775d7091dd53efe9d485b69f67095c946432d9d420cb27b3c3292a7d3d96b8486810d0622cc6024f4b82d2507a779c2230c620c7c73e4ed781c216d445e4eb5863e3eca717c22100fa1b9418f96e7034934de071922307a21c22698c58f2f850da6bc283690e2a1654a8f4cefa83a47b261acf511e952dee7179344901f57744074a11af723572320d76f2d9e14e4b7586412e71231e29d88c6938b52049de46b9874e038435c49b789162412489ca6701822d9a2f1c66f0bc5237e46f891280d712c4035419d8c8a0672497c56f21dd19162f59486833b09740ce40f980ba03e2210c4a90c89067649780d5033a14fc17282e3002e5d646988671067e07bc210820f0d4e0d1c4db84c0868f196429f846f171a42ccaf4834708cd26de2ef859f147124be0ce853f05ca0b64338833f0672108431186a70982005c2f58253125e0ae4028887d0db628e42558591026910862f58420864f03542f585a70d4a0e7c383884b2d6e07bc792820f05de4ccc1938e86833b17ac19c82b9033a172c237491b98e62f8c6388a530eb22b5a0cec33906820ca40ce891b08dd262e1d483a517b9246e15c935101ee169c3528b8d136e26cc4f08218833b0ce40ce834106523bb4177846f26a22e3448d492f92a211bc2c893509237164498189d5257221d410c89bb0c950af651f8a5b151a0af4504480d992e313464584c714c106760ce804b05c24adcb9085eb042611bc2d38b8d0e0e4f820cec19d0bd60ce4390d35108dd1bce8368ed705023bca0cec19d05c21644a288e990d661a1c8f346b1a3e61032310cf2714223cb22b3ceb51fae10547df409781064b3c69a401f84be007a040c59904e9007e04082e106720b5c1948115056e159c310815d055a169c352933b04a61a541f687f501ae07c47c0937b036e246c02992e30d623d8c2ed8f7d012e007a358c7f500020adc07d91191eca3c9c04b9539231118862b3808105ae0b8408a8001056e169c8f983ed055a4cec97a82b7171a169c19c82b71fee34944c5456781020b8408a82ad0ace3dd490e92c92f09159e156808105c20454000960b23e64c342a286211eea09d428b85668c430ce47ba82750a2e34944d28cee8acf035c358408184be02022aec4e519be2dea232d3b518f60e245ad435b9c020d6c36d41eb8aba1192035c06b030103ce21d930e81030adc04081eb0b4e0ca4177810f16b203cc35941eb810211ac15b8b8d0b4e045415986a5055a0dd418b832906820e547b393a10c9612bc255934b27b617e44064081821e0ab408a808103d600047ba832905de445403584b1125d0d8e235862083d70d04040846b2bfe0454156810f04a60acc07d832903d6513477a906503da47843108d6d00a243a47e78e491142014ca9c41eb88d60dd407d894b06be068c83281eb07421abc33b862121d234dc64383630ade2eac624943918410d8e00082b717fa317c5df8cb115f230d40b382230e4107aeaff8363037a5b644ec902300a618842fc93c681030d0404082ad05660ca408a82ef021e3dd488a81eb08d62d6400082b70d6e4be467782d3134a0d9c379408186520454156825305660d0481889a508d61fd42a283750ace020490281ed1f9e25f22b3c06925ba1abc2b38d3712fa21c2040c9a5056e) (q (ReplayFast.packedGroup 6 0x5e341445041af5e5e14794960720821b6a4bdc0c512f60bea17ec2fd001a0912861c0ad01e210da845c8f920c9364624c8d90a0db035c8945069841e4522726c3ef1c992246297963e90b7216c4484fcf89c63f3a200c0f7080106e61d781b8842f085c8d9505387de4ada828c38922dd15ee2f4857a82a30fbc0a8426987de09a2440c3ef110141360409358a08f0fbc9164f0580923c122eec2610bb9410636a9152986b0f5c61a4fdb81623f6a81fc5912605074e15b81d2819f012c067903787de49727d2c0131f490b3611a82cc93d71b5c4f542cf846a0b3a810d21b1bf940361d6922890eb1b4443a45a38a7e45d2004c2b703a6002497a85a2a00f1a143574ff38b060d048204feb809607a492d4fd58dc61b7c6544f558436087410f89f69ea73d547a98831091e3f527a9c48d09363d4a3a7d6730e9e3fcc24790bc8e9f123424d8fea83a70ab40e99495204241b20e9c59104ea4e843a790210002582c0f041cf83a6401c7cd81cf20191d3e2d382ad286a1d3c9d0502d8b22525496050218a7e1c5a801d293052109fe7ba8d411a2a09fc6cb49238dbe248a7b4cf6920d209fc7bf4ff98b1617327acd0c32115364621d876a80430c6401047b7878a3b346c887b715c631245f48c810442499a6c8ca4f144a29bc51b8a73074a3642766cecd0dce1b846664ecd98be1b7c63147b78f6e317c5d18c5d17be0eac6c847b7874a1edc57c8af515522ae46c8c4fb0c6e16d4a63936e8f6f513ca228bfb171e1e8438687230f6e1fa4b009650878b316c63f8bf9197629b41e28af2906320c4829495190e21baa422c4592a4520c67f98831022a3d648f6902d022e3b344229051082e33fc8f69182908b3fe46c88539044e2e34af4895290633fe4418916b1eb120c67f988310a72479a418cff310623b3482889511ff2169c81b827d0502479c80190210a1e0e4442250379ff220c47668ff312a20ae414c827d200501962d3846f00ca266a418cff922d63d648fa903723da40b47fc85a708de2e3422c903f293e41348238d0b106147f600385a6a3eb47b4816826120a210447f9904d0882545c3d6874b2a2947b69a59052a3cf3fe413e8717200546e615b86589ff317ac82949519ff215a403891b923da3d64140827d20a6408480185eb0b22254481684170ea6556414680fb1f1d46e67fc91b923ce3d648f6d05323d317ac8b551e78a6200d4062827d1292414c80184170bd64e6c81651b98b9e414c8b58f5904fa400c9cd9183a09a1104816516b8b4e001c211516588b2536a8b1c0572966523a85fca7513f6293c6e78a6e9fdf3fbc85f4de5841e07b26eecd8524225b1c9e64d0fa3a63d0420991e88c131824233417b82f60c321f8c3f122d6460a1f8c3f122f212448b243f1a42612348b143efaa0a05ac11c83ef04be098494643ef816e0fbc68783f10139343e687949723721b4c10883ad1bba0baa1f7cd0f1bca05ac11c80b704c6479ca6a809d0a220fba8f3d1b905d53796a4b91b90da608441d686af1bc9343ea4b85cf237202dc12e949d05c238c49868da11a2a073468791e102d6153c3a2923b0ae6105c77d51b9822a526c0b5823900960b94131819b022253c28d3c66f118d468695e915aa317093c961518989323b1e020814d25760f9a2cfc53f0b3e462a12cc53904b23b1c2c249c18d4e5cb429f89c10661453e14c82629d8f19ac763514d924e10447245149841a08447295145a1c60a047b9513f8b1e2542894c91d2595248e2da89228ecb13ac3b249bf937e5862336c66d0981447611c9584a1fb189c1a08674a12f22cc4bc507f88d22daa085ce4d021541f629f82a7134316344d04ddd9bba3792818c023002609b447d5005905a144c3d448d5893a2352404c8091b093f5e29d94e088ab34d4a7a814b291e1154a754f8f85720f041314f0580c60242660c5590252521425484830a221a240df845f0dd5021e8a78fd70bd633047c78423010e169a660d13f198243f413e907c998340143a487ab0a0645348a4907d0a6e110470d96ff2a2e126478284111982018c8a25005a0fa3f5c0e6913e9faf41f47eb8f8f04fa43f48a785eb27353f5e1f8914e9e2f011c0cd9638812b1fb4105809509453bde20a94f49dd718fc33a4ec583d2108a726c001251d1e463c88148998340144d7c1172429235e0588e3e8e6b44c401197ac864f4cac2db4007864e001cb83462fae064a32003c007072f0e7c4434007872e0ad400382b711c2150c7268735064e3b1432c949314660e7cbac88d70af618bc4d78bd999821bb24d7cefb26aa3bac5ec89ae9dd730bc1bb8c5a9d8b001cb6548e1802e005400e8e6511c139361578397800e0e5cb654ce587d248dc2868ef6917f2bcc63f8cbd14da38bc62d48a1949e2e8c6308c5f1dae2b4a200d3cd24a50e5e193839f20fe2284003975911ae07bc10784670d6a4f146728087072e484431588be872f22842358007073e5d6419386b520fe235c0f7820f08ce021c00b862b10e210048b3969b0571021e450938f08d60c9c35b940925ba1abc1cb839d010e3c943429009269a118492c93772aad26be96a8cff135d3306aae911d1d8a09ec21d9128984313ec27c8cc0914322842374bd9a5aa26bc20b91a704f644ca4d7d11d2371228e12482b89143001c1cf811503e519fe15c84b7853e) (ReplayFast.packedGroup 6 0xc0e03d8302960b01ecbc24abd80f65e6a096c07b02592aee03d96d2956f01ecb104a9580f65bea508c07b2db1283603d911a93c701eca0349c180f6415a4a9c07b2a210dae03d836a8c0301ec300487b80f621ea4a4c07b254121ce03d88728eef01ec3bb46eb80f61baa36dc07b0db5086603d8218928301ec4f1492b94c203045b04021956e32146248be900422b8a462c07b118923ce18d8b3490d7474c67f90c0909740ac852933923991fe65b38c2b194a299c9c88bb4876312641d847d181822d023e3c0c116c91ede51180c116491c9e2d9931f07a21f4440e87e92b4a175a36bc22127291b4e2d988bc8ccb088c9ec4645844a16cc98d45e9863e58ea2eec2652b8115c61948b7e87df087410f8ad30002293a1efc07b12810f2e08d9188878f1abc342884a878b11643fc43b380f612a41b5401980f614e4332857d2d26006471d43ad875a407a1d8c49710610ebe03d85e712a50eb603d83af1d7e3f9c8f48f4f00760eb480e80d707623db480985eb022e11bc3528b8d0b4e0194958869508220ae480a89c1293e20c480c85f91c290ec61d7825d1d7d0ebe1d791e91e9d0ebe7f3934b075a407480984172036110467f43ada69617a429c915304c245ac8098be11d7e3f9c1d684130bd240542ac96eb0cde20c4987849720350eb667f8fe6803f01ec00f434d9336000454a80c915c50bf67f091b505024322162c08b034109fe7b18f811efa44dc43542798be2125408e8d0484570884393941e842b01ec5ac42118116023448e416b82d6397455e831b15ad05ae6058b0c80f705ac11c8211042a098c9f7807a842b0854115422da7da5282115c22b246e01ea115c22d069a08b403d804f0092013401785cf042201ec0b5822b0bd6357474a8d211b1a3a748f0805512521d0c3a2923b1cb2105473097a71ce20f2c04c86e90236047470694a51d0108b619f807b009201340178013002208441d783b326960fa4286850f04f2521c07d8d25068233da10ac54300f50846a53807a81cb06240e88148813b24ac55d8b0481273d54b2191ca80ff022c046802c80f701ec03f827f1a3a191403d807f1d2901ee03d825d012609fc1168cfb1a4208541d9902d04fa340a049c07b04fe024c1f7825d19e501ee03d8e2100f609fc506407b878e191404e807b078e36841d783b31b760394bdc94cd04fa37ca072c19b1b1a4c3c24c8e8a80f701fc0b5823904c619146d0807f013a05ac11c826307620eb41ef821101ca368404e803d02d60f7c297822d05ce0b746b28d9905ea0b1403d8da5082233c44ad407b9b4201ec26042c5845a0b746cc82e71aca05ac2a78da107620eb432682c50822369408b90a100f6379c9c3846925aa0f1203dc49f095236b4b8585f51a8601ea108c07f02d608e41318da1013a0f7c01e854f19fe08dc17e874524761044297827f0da60ebc10883b10dae0ecc1d688ad0c9a591c25c85711802173c08b90a10f6e4e1c26c87c685fb01fc1d883ad01cb44d4456409d82d6153c6d0809d01ca34540498043046e0fbc3a18d611a7248ac17a82fc87bf02dc86742c58a5e4fda13fcda1045a01fc0b5827f013a039404983ef1aae358469c8417058a0b8469e427f80fe0f7c0b580551b4200dc038822d047209fc20b85dd01f6020c38287ad04c60b8417192751aca23546df45dd9b4201fc1ef822d04fe1774038816b04720ecc7c745dd82d6105c01b85cf1af203144a4434d8bd636ea13fcdb504fa37c4a4a8e94845b0d34a4a822d00fe0d3413f816b00aa36840728d1501260fbc6ab8d61082e23cc2f594fc84ff0d34a4a827f0bba28366838645822e19122eec34d292a09746848cfb04f6340a13fc22d04fd0f1e03f8e5484ff0c5c072809d05d508b605b822d04fd0d361a680b7045a36ea1a6c09307de3572072d1b301c901fe69685dd078e097c6ce8a1100fe479cbd48d9f02d608541d7821107620ecc1d681f11b62075432f80012d6253546cc82f5166a2cec5988a0d163e2cf41a692ad0ece5b12696c3c70bba097c03f866f29ce1a946dd4a119a2a0f1e03f91e7078e039404e825f05d510ae08d8144878f01fc8f3822d8502350471840f38bf6521203fc07f23ce368410a83b304c2526c07d80f31a5a33ec6dd8539205a454c6cb8db11b523d8c11682e71b7d08b62c4816b00aa14cc3fb95390f46104c9258da51ae210ac6d6844b095206fa079d49b01f6177413091e71b4205ac1d783b301e6357413e8d211be6533413882731422006caac84132d9e39843379483261e49bc74e40f384c2479ca4d80fb0bba368410a83b30a7240b48a9822d01ca35846a98d4b092e03ca116c16b04fa39ac6818def2ab2104c6f585592dd619bc96c8df680ff36840b582150766097c1308093045a14dc13e949b01f60f1c29c902d22a635ac6818de1213637bc02a8189093201fa1e3c16b1a423634710805503123cfa116cdbb02d6098467d805504be36746b294d30126479ca7b8da1078e08541d9902d2936365c07d822d0dfa495a8f3c0b723670fbc049518389524e1a69ac6571a6945d67f8827b20010f361e6811d19d11e9622c928a8c330f943d2923b0f52206c30c8507258935e620b8d788d170474345516f843e026a89bd307226d454e2c782be812f105402b8096a01b581c8065149a9161b7c95f51299c0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf7c3aa41b382b206cc0b98ab724c21d520d9c19908d2000425f84bb02de03b40d982b883e74a0c4e68d20836703dc9298059250634842e489cc8333000423782af067e05640cc808faa0207b404783df25cd06660cc81e703660564930833f25c9066604780ed02b200042378007128e0c0c48b8219251a05c4b5b8988811f056410781ed0426101c047412d825a3494231846f0b8207ca076c159097600040db95d1065603b40cc8303156e10044708d068803135c22e85f681db0564ae8832b036e5f140b784bb097e001c0e280010306101c73296b51a0e136426b946d25ee2af423485a72d360bb430588c701da26944498a61192503b62d3933d134a169c42580ed2096122c82240ed893203b48ff432b8da254949a041f3acb656c424141ad8cae3fd20b7c4bb02de083c23085d882df12ec1e28159000e00040f9821903da252c47a81ef06062d840b7846908be1ecc683840109ae06b468a41f38976001c0da81b703e6102495a8a1083e7056410684bb000e06d40db8d1500c6068418b8011246e04b41e284bf08d207cc28f8e1d0bf20cacb4d86d28657001c00892370b4e05647e5832b144d07ce25d8007036a06dc68a840508be11a40ac820d00c6068418b8011246e04b41e284bf0002005c50685290b42300430085f9144e07cc7e583990da5289e0ac8cf705dd283622f8159041a12ec00381b5036e345403181a1097e144495983351a111b4e25f80010da5262650692b51865222611296b88e4b31f46248c8914ba038c37083850c090f7e0008017011a022c1ef46d398fe316c65e8cbb1f7e29b22ecc8f50815160e3838a2711122ab436981df0e4a0c5c4c48ba706322e4431f858317921b9c59485690afa16045dd8bcd2c2221cc2d685d910522dec3cf96c297772ca42b4858317921c1c5138989174e2ebe8e786a2965326245d3858317921b9c3928889155a0c645c88707144e08843698c05179a0e143518b290f2e59f43058e2696531b4c3928889155a26245d38319172218fc18b86748b0726245d386d311122ab439283191722160c6028bcd0dc2077c7f997090cee0c5c31f89750c161c1c51383851c4a1a8a4c4cb29056a2f345e486df13111c965dd8889155a1c1c51386d3175e01f425c8bc51e961c942d588fe96535d543694889897e1b4e5e58707144e2ebc4448bc301c62ca45568bc70da62f225e3c2b516522ab45d78707144e2f2c7178ba6965322245e58bc7179a2fb45d38707144e2f0c07186e5000e238c5944bed89762f144448bc3175e2fb45e54bc789762f145d7888917862f2c5e38bedad5a0ad45e44bc78e0e289c5d388891786038c9e18bba973723d49264b7b974e2e6cb44837b000e2f32444c88908d22f22444c889174e2f2c37189898e0e289c19c96db28862ca41cd838d043a2f345cd80c126ae13c45dd48898e0e289c5d78bcb0dc6077c7178fbf155a0c5c18d8b9102e612ec4c495870eaa2ca40ad815301e2245c5e3824d02f6222420282bb05920b7c16d8d1d17362dec7fb8bcc978f068c0ad81df026e2ca41da8707144e24740dd9689178e370c2738bba93132f2c3838a27175e38bc5568fbf062e0c6c5c8817303be0234045898902b20f7c078969702ed26263838a2700e21b8c9a48b288e0f0ab4383493386322fb2383c707193200045568223056e2f24b52846b17851c1e64c8385179a0e0c5948707126632641ba837717360d044c4868703a6511a383c001155a32645e582b717921c1c5d74cf38db61a146794933993200045568223056e2f242b48933179a473c8194933926615a464c82b717921b9c0008aad0446473c1df493380022ab464c81df126536d61c2967c92670c7c18c8bcb172215f42c0863f126536c636f946499330acc1568ba68b3f1ab406b859e94c331345309455193136b615082b896672ccc4f94da9846e46626d2d2dd21f913168429087098a42226d0c2b90b9317249b44d9984aa36626cfc2b906524d921fed4c5006a0ff26cecd71283936666be809080f701ec8204d9780f63faa6c6c07b23d5057e03d815e937f01ec4df4d8180f638fa12cc07b04b1254603d89508b3f01ec2cf4cc180f633026bcc07b2355042e03d810a91af01ec46b436980f60da26b8c07b2c31034e03d80d29ad701ec98e4d6580f641f2185c07b0615101e03d84068e6b01ec39a433180f60cc2677c07b19dd26ee03d89ba86b701ec1ad45e380f6178a45cc07b1171358603d93ea93ab01ec4ea4bef80f62fba676c07b19d92ba603d8ae89abb01ec9314d5780f64e622ffc07b0bfd1cfe03d873e9aa701ec7d14d4b80f64ae26a1c07b2285350603d925a9a7b01ec7ff4d3980f6482a696c07b2041349603d924e9a4301ec8044d1d80f636e24a1c07b1285222e03d888a90eb01ec43a4d1580f645fa684c07b23f1341e03d8dfc9a0b01ec8fb4d0380f644c267dc07b22c133de03d9258926701ec49949d180f62742679c07b22bd33c603d90b2936701ec4d94a3980f628e2605c07b1ca5300603d8faa92bf01ec4af4be180f63bb25b0c07b2069252e03d894a96b301ec6c049b980f626e24c9c07b1325251e03d8946967b01ec75449d980f62762334c07b0cd126c603d89b081d701ec07548f580f623d2153c07b054d2cd603d9692966301ecbd64b1f80f6563a1f5c07b07d5) (ReplayFast.packedGroup 6 0x355400584fb28fe351424c83b10ed61e8c3ec97151aa212a465b43b1801651fc6a2843b1a9a170489340e989fa31fc645843b08b23532048c41111ea4f72005c4fd09f20ec4074800b01220f7469594a727de34bc6ac8cf5298a1d0c3d787d90296352491b83e900221434207847d095235421eed30d001502469c7800a80a713f427d970e8017002c72580910016014c1d84091812211b400583b107ba14cc01b8429084e14142c597231ce610ec1f387ad0e96444a213c3dd01220ec426d8527085e492c3ec84f72e3e10a400584fd09f2162c7418989095239cc21d9729084e30846fa8587266a515a2c5c00b1d19149e1d887431252141227bc00b1cc5136e0058d8e87bb002c72540918016392c23683b10852024424b8491118e346c73d92151e2e067e02f805d206d02460058e8d0852002c27b8d2300160ec423680911d2e096c6ed80450a66067c73183af0f6a1d2c9ce8dbc833f11b403188ef2e7d024602283b10082005c00583dd1cc6018c0488183032e067c55b8e23005a17c408c8e830ea2262426d44f789ee10a2282c00b1b7913de0058d8f04d2348a26dc43b1ce511b6074800b022a357a217c4130b42499446a442981d2002c6af403b8152029c01d43f98f5e16821d7c4fd09f628f20e5c11729e503a600580e91c96002c6de84fd07d2529c91b93ef001e144474b80151a463a0c96994c509521d0cbd28e628133026427e84f9087e5c4c46b40e9876214cc00580e91cc6072c74189891ce6014c3dd41cb80160ec4248971f0dea1ea43fb8e8c81d3002c0748e9707623a343fb87a30f5e16841308d2281d300f41d8800b07ba014e24b8e8c807737a4b948e3880174d2c00583b101d2072c8f48d45085e35dc720843f2e321f0c3e087bd0e961bd440087b1075e00ec71e848d2e3d00ee01d84291c6e13f427d805307ee0fe493b8e4500ae373412d8d0c875f08cc6f4827d1b45014e2148e371c8211b402983ae807714e47228da3007608da1d7c129090e10a471b8529114e162c9a083af1e2e391420a8d0c80a713f427d854707fe014c02b89af1a1911b627c846d1a1a3c5c0e28aa309ed11b627e84fb082a015cb8e8e44885304a4a4284a90a32144429384090906117c26d400b83960ec4299800b0f7617142488497118e39ec11385eb0a261a9474494850822396a005d1e90762072c2178d2b0016125c6aa400b9aaa13f427c84fb0876201c3d187a90f5e492c3ec88010852109cb8f84f3001614146a8869507fe11b46a4480788761e9e4828d2e8bbf177caf441cb81d20ec48f48d4d269638e42178d7f039639b2289c5390bce52d45c695e912a1072e27c87f70882125c3d187a90f5e1f64400971f09ea39a40e281cb1ca2168478b8d128397072c24b87f70f461f64b8f8e690d2a11b67429484885f4d2c07491e9076213e4403842f1c72127473687f70882144a217c3b123d203a49a5842f0a5a201c23687a7085e14b4403846d141a1f04b8c843f1c812836403842f0a5a11b440088d71c8127362f5871691af13e421f9716900f10bc6a28d4d100e1ea46c88d54900f17ac400849d0b4e1a5446b8d54885f10bc3758d58885f201c21786eb1cdd144e28987a88dd7179c2c6c5391d862e34af4858d0dd5201e24e87a789363902217c42f0a661eea217c099085e3912289c1d12e6110be2f384fd09f252d476186950b0e5b3c217864d0a261f02236c49d0f7503a62c791e907623b0c8a985410bd6169c34a80e91ab2391474481cb89f21fdc22084970f4d03a61d891e922a6150442085eb0a2213ec0748d451b4638dc0e58e3d08da343408b840108de5ddc267c45d099e2312236c03b082a11b407d8064839700ec40381cb2e3d201e2468e4081d303a44038497092239ea403c9cd1a92201c69749cd807a0f746d38e572e3e1bd43d497111cb503a60748d491aaa34bc24b880780860f72074c5eb0b4e1a5427c803d01d20f7472d87f708821e9a074c5eb0b1e125c4638e5b25c61044267806501d223123ddc43d2e321eec71646198a6618622f8d71f0be21f644158806931312a41e243dd88220f7447ad26507ed23861308e8891af13e421d84f2918f125c24e8d868bef10441fb43b19d3e0ec48f48d6288c71a449a043b18bee13f474f83b108c639dc46385d91cce17ac693841318fa11ac03248c7918e17de2fb8e4e918f110474945f7a6963a7a231ce9f08c64d2c72744638762349c74f843d2e32492c2f587a31cf23a6c29c87171b8209f46fc43b18762118c6b143b18762018c46344639d3e0ec42fb8e771eda393c6e0853700c613f427c8099087a10a43e181170e96485423148c7822628cc425c0ed01a917de1d88e9f0bb35efc2e0c459015a02c44a543b19b825c347338e9f1eda393c20883f70f5e1e8ca8b910d1d3e3db47278e9308820ec41348d628b4313f427d805708260fe2231d39d1061100605688d683570bd40d543df8d9610041ef8c5e880f01f436b938d0319100627e846918b10f7e27d8c5d189208242008a4f07be2b4c45e84b918c1100627e846b18b10f7e27d84bb18b90cae2cc83ea83e709cc8068b050a2e147c0b98f08836742c48534199a7ea1202076d69b01d905be941851703e503b60cc8469000212ec076816f02b212fc0d981ed0656355c9a6432b82b206cc0f6820f2a02)) (q (ReplayFast.packedGroup 6 0x53604c97291bea029ca6292611a4503a6005850f0bf6026494184cf2515001604c800b295a0014074814d1aed03a607480052e2a1f6c3d882050142392a102c3af1b9a13f4722814b04aa3432074c005029a03a42478e40829b001404c820503921f8c3ed87dd0e961ec43df83af007637341048231029a3432118c3af1b9a08c404c804b001613f427d8057291e0ffc72285470a7619bc2f18585098215ec15b81791b2d082627e84fb033634346d18057006a0ffc27f9268840b002c16f8dfe81d3026400594ad1aed0016002848b092608140e487db0f6203a2102cd8700160b7c703409185be382a002c0050f461ebc3ec971501d1001627e84f909f60244b8a81c908f211dc002800d0a02141c1f283ff08221ed43a582051b1602846c7420580160b7c0e68d9a81231f6c3d8809101d317dc1d780e904c202646c58dd5029b044ca7940e98b42053468f841100a502463ed87b10b42024407482019a3e05360508d2281d302443ed87b10fc61d2c0748db70a6e4e72074c3af04b6376c050c42f00150266100809901420fe400584f9041211040a680e903a213d43fe88010fb21ea41fb876b040a176472f866f07b9081604c8e6313123a0a074c09901d235ec2ec8d8e829b02841fc8441013203a40058205029a362c33783dd1b1d053605083f9088200f427e84f909f6074427a87fd100620043d7871d0f52386c27f83ff001a0532104c20101d20fe46c382090766396c04888e087670264005845900c65a3498891d113b22a5466986850c59082668d8db301d2361c1fc8537273a03a46c3820101320fe43a187af0fb21684b8a8e5b131239ea100c09907f20ecc24c84931cf6082472d82011d1208142138428876703a41fc80a11b0e11042458d83041235ec10282011b1508264c48098840b0fe429780a1007a104447a83e28403002c33785e30b3e080204cc20901d202841fc800b09f202647368d7f03a2126427a88010f521dac737842f1ce5026610480e90142002cb8c87c11002081404c83b3085f19bc2f3859f234d0ece1fc80a10f7614bc0748e8911ae362a102c0a104125c6492587a301d20fe4005842f1b0e122c6c182051b1614bc73c85c519f210441d98d7a840b002c2f1866f0b3e0812217c20907f2002c27c8499092639ec21e8e890bc610bc00396ab0976597c5b8443d84120fe4005852f1cf24aa468d84111cb60ece2548de708c20eca217c5fb0a76178c33793210d0a3c6455d84ab21a90f7e2499714840b03a46c7420181d20fe46c784991d1907ee31585c281d303a410280ed085e002c1ef84bb27a6342c09b800b0c161b1410081fb0d7e13ec9e98cb72e92331c9b98c312b850f7e217820881d308140768001014212ec074420987f208240504205885e0fe40508205041310f42208e6c840b081427e8c7d08d613e464180a10016136c4cd4205885e04dc00584fd09f611b4102846b15e232b499a84db05be0b9417392b124aa402c1ef84f317ed081609b846d085e002c36584fd03f60814578846915f24cd426d82e728860f7c805967c840b04dc0fd82050412101c27d8a6f026e002c10286bf05be0b941739255256228dc1ef8319045911b627e84f903f608141048caf15ee11ac2038a70885f04dc27c81fb040a0824236842908f611a4235847f085e29c457b8407190510be005842f09b70b9c9eb442f88da10a4217800b05ca0b9c9589747201638ca23fc00b0c161b2c36486bf09f612ec25f8c8119865a44662447b88da002c173847f27ae11ea23fc0591ee911ee236842908fe002c17282e7256210bc27e93af2e8e136c92a847b15fe31942858c0309e70c64707447b885e002c173974708da4ebc214847f05ca4ac409b860b0d8a13f410081fb0d7e11ec2798b5118da5a54ae1447b8016182c36284fd040207ec35f8a99160e11ecae144f380160b9c2368429275e13f465a800b08da10a430586c509fa08047e08b6a89b7002c30586c509fa080427d8cd116f2319c5808fc119ad11fe27e84fb097632b2236c00b0b1e14fc23685fb25b651ec17384cd01ae28e443b95e888db002c236858f0a7e37ec2d4446d801611a4698442f85be002a214c3f90142110474640999b1e3a3404c8e7287f30ec41fc4019a762148c00c96ce87f3392c00585eb0e7e1ab4714853f0e2e3dea1fbc48f2e2903a627c84fb170630840618a8280a70fdc0298d1e8143002c0748d2b01424c246a241c98bea048423f40a19abe03a4695800b0a7e02840e486a71aaa122c6a893d30956177c36d41c98016047e2f5873e8143002c29f80e91a5602849e985fb09560fe435386ad0392355436d80d70876170c6a6811f1fb623121fcc0e91a56002c9e984b92951072605080e91a56002c9e984a91a9213e434a80071aaa3c5c2798cf507f21ff2050c00b01d234ac27c8d5103921e9c3d187d901420b7c69d41c9801614fc0748d2b09f610a46a6858f03921a9c3568dfb01ae116c6358a39152a1b6c60382df2e5a158c1728d3b1a660bd469f41c98392002a214c43b1aa9109e00583e78a7e454a1eec58f0b3e5d72074c00b01d235642f1866f0b3e357a074cd5501d235241d88d45093202421d8c543001503a66aa800b01d2123c24c8d511a8a17ec25492a5245d03a61d88cf51aaa002c07485431a8903a620b80e88763) (q (ReplayFast.packedGroup 6 0x40fc2c889cd0a1a067c6e99557095e35c410c89250db5067e14c85eb03a62734155846f0a2240fc929902300b251b40e088c480a71a1c2f5903f03a61644119835906ca067c15c829d0db64edc359853f202e168c51c8ef900a6453a0cfc3592561051e2468e9081b30cac459402188d60ab408a82b72c5215542e685952c5603647fc86d104c20fa4010800726823f2c25c963327ca32246418c7f09c221aa010c2b72c520fa408a80210aaa0adc7fc80d91f95008608a82b70aaa17342ca8ff91eea155415b85cd0b2a1b44087962b056630740dc811504ae097c06c95fb1ff20984000866f0972378c35794a7090658cc0a3813705b64f3c9f28020828f000415b8ea50bf24462089d525033d034e25f82b702264e3c07480d523720abc2f680b70bca0ad423e86cf01a6051c2688323026e11fc4bf834f182e1c9493d81b506e2119a1a7c2b7271e17942f685eb055e46e4074847d01a60d3c23492f717b111fe15b938f0bd6035415780b708fe11a497b86ec8647134408982b701aa4e3c2f285ed0bd60abc8dc80e908fa1b3c0698147069e0ad405b8323075a11fc02597210dd90c8e1a089751dde45d416f935c81a7134405b85eb022617b415782b701aa03a49c782b52372179423e837503d2133c732864d0b9e11a425c92f701a606041798337064513462f585ed056e03a4089938f1349133e15b89a508ff312452e8bab26ce1b840038c8886474cf481e955d22ee4e743a387450f0648ec191857708fd051e2f685eb0c4e25d40a38fc888ff06247a2447dae1226c4619826288f74e0c30d4113856e044c1a0928d0972361223cc9d10f4911de29a892924d200d4765446d80ba119a0cfc6db114e340a0a8c151033e364a230c2ed07262af2214d4bf08bd00fe01f842888bf34b46838b31124212ac268443d891a123c418442992521d2438d87430fb2385423e84e91029109e0228a332aa22522201c45d01f10ffe446885b09810fe62998eb687ef22d4963925287cb1b5c9ea95be87c7117cb194331866211ba1efc6d50bca36b49a743dd895e34221d9c4330759025614681df10f9001600280948763001435c43af800a4a1a181c0052bd9096e002947884170014a114205800a082a0fdc0050e6d072600286cc829b001440541278d521b6a079c62303f5033605689168143017ca0c4099a1963f1a048c6e10077238c0ff8424801712bc1e2400580760014005806d8a7615643378dec800b001401d80a11cc500ee0028099001600ec03694ad1c6d01b6002803b001601b404882e51af50246002803b1b4e397c0798e5b093223c2036c0050076396c002803b1c2e397c07984171b4e01b46bd84991b9501b6005806d01324f4c25680cd20a501b6002803b1cbe03cc6d3825b1cad00ee036803b029a03cc0388127040a3a2473f8091039239ba048c0f31c3e3a9c6c5800b07460242102c12700da00ec0798099040a47a47464205840a096e24588f083935ec4131412780da00ec079809909fa13e427d8db71b5e36cc20b825b0916359c0258c8b130e324c64a840308b24092036c14d01e601c4036403b829a03cc03883b11c8200ec71e806d879e098a01dc3b11c8a03cc6d18531029a384c1188d770076049c6ff8303039100ee1d88d770132012c72280f31b46053403894c50e86492c01d806c8463062408e848f29190536079800b029a19c41d88e451b460b947208d77046238f41fb8303929e1f8a118c00b0bf612a48c189890902007409893211ede103a0a6c00b09fa13ec33882e5029a3a246c58499046239fc254918319a213040988461060508c66db809907be1bd43d489b708763a5c8b28e6e829b002c172867101e6105c0a6820504b6361c2458230829b026400584fd09f612a48c18c8d09820054011846b01da0342079c3af000a002c0a68d1119fa346c0e687490f560ecc48289b70932345c0798cf8876700146888d1b0132348c21d91651a250ebe002809900160ebca3f8e371b46018c1d9923f0f8635dc3a587e51c890ebe04c800b295a3432089c0a50225096e24992d1108d044e08983af04b50ece04c811304b600ec1d7c0ed28410336094804b000258e470881e3019a22140be821884b7018c51942318016211c3d187d903920b646b7419f833e5062104c53b0bbe2e3467d87772dd500160a680048403001c06a4005800a0ec41008e4b1a1a028420a8e448403001420884130401014e4a389ea800b00140298205813247a474140538762014c72591e901310536084809880a702640298109822603a693080a5814602946c040538212014c00580e902120534a5480a10132001c69180370b42015c3da87051c86020a0a6c00b0cde014e02987b50e9607346db4109821217dc3d788130a9a03a400585fb07e602640228113002e0532084c5f70f6a1d2c084951519f904262fb87b50e9653140848db3087636f42138daa829b224496285cf0c9a11bca5480070b8627740684109829a14bc2fb87af0f4639e43d787a32a2e02640848cfd0226005a0a6c14d0f5e1e8ca8b8db72a2e02846de414d8b420ebc0a68cff1b6e096c6ca414d875e014c12b8d00821302643d787a32a2e20949548cfd1ace411c78b819f021103a60a685f7248203a20a6c00b0a7614fc74b40e9801614fc2fb87b50e9636f40a680e91ce5) (ReplayFast.packedGroup 6 0x14c7914019813e3ebc00c822705ce423a113d67f00320fb47c5809f044e09f488382591eb238d43fb42598fee1ea440d84970a6e17ac12c8b3d0d2a1aac326866b07d6184c59a80210bde005c4594227a112027cb3f85eb00320fb47c5844120ba169c35286ad211e125c3fb87a32496089c1d190851b8e130c97184c4874759fc29c9089013e0fb47c584411082270c63f42278bd6169c35291530bbe42144d98dc7098613142558488803359fc2f5809f003244fc2d382272112247c842843f0745089e04f967f0bd62e3411385412cea44fc021827d220e440c284842922090066021967f013e3e2c216853704fa441c24c8e1b0f5a1d2c00c8929211d0066021827d220e07442f582dd21ea046c22091890a5e00647ac442d9f16027c8448441123e59fc2f585a707470e7c066409facfe3ddc2e28f9307463e847cd84970bd6027c8a992810a1a3e747ae88f11d56211439d8f94813f3e6c7d08f930bd63ddc7cb89390bba010c7ae8589013e125c48287a30f52492c40d842d11a2130c7cc81292996121c7c4909d0d2a1db22eecf931f4224e441687ad0e9624a47ae43a39eba14fc8a98f970bd617147cd8cfb1f2609ec7c886ad2bea0a9c16e94a91f120e8c7cc45c58bd659d42d38227171a3d7413d8f910d5a3d747cd85411f424c3421480431ea600fc7cc44dd8b3213722e1cd8513d21894b8245c1909e214441d88231d821b1c2e845a99efe3da413d82811f05168e8d88dc9218911b6031846c8b431564aab458f8cae186228ac5230a2a16922c5c6a70db5161e2ea925f25f90f8631f8cf11dd5071e1f081c7224507960f282188b0b089407188d90c0915ee93c929922ed151e28b97aa8a771b943708ce68a67228462445279eae3fc413e90008a0b2c64652807d1511135621c84cd09aa215a281cf9b1f323e8401f8f5c89ef13dc8be41318262574a21ec43d240e126c8224501a3c6480c20a8f3a89ef403c27b918689ff4e3c27f934b001e42ec7e9850104fa44b2280c4ff294e4fbc91b8013001e4d2c1f4850f24063cec85d94c50e8648ac13a828d0532081c87644ff8952339227ec0b309aa016227dcea107d513e658e8ab1262e2b3227bd181007e4232279d34b230d13761b38276808713747a68fe50086403a26ed1e9201d0136054804d24d9134600080170a1a145c8c5404384fa014c7fd403d8bda3f5a01bc03d006e010c75141cf839e03321ddc1692b4d0dbe00b834686db09340bd4351834e099c1a8434f84ba007a195c0cd07de2b4c1c4832b273e1b0c9b0432b89de2bca191c169044201f469b40cd86462d3c27c8b6f06de2a5c0008a15044a0cac5ae84d100e203341dd8b36819b13441918b4f06de2a5c27c833506da0d3c5b78631000228541128e7d0c162db43088b77033603341ca95a289a30d3c1918b4f0dca0db427c8b6f0c620dbc54b8001142a08941df879910760cac5ae86610bda1fa4268841526de1372268c4f906462d3c1b78a9706562d742f6836d0002285411284d109bb2cdc19a8755251a4c346c282b089a313e45b78b5d077705b4268432b86da0c8c5a7834f0dca0dbc54b8001142a0894195436f869e13e45b7910116d90db61b68b4f07762cdc1b78b730556243c5938b43262e5a645bb43bb86da2d3c1a7864d063a13ca1b7c4f706db0c5c1a788db0dca0c6c18f8b37152e00040b98a1516ba13ec5b982af164e03347db82c90d9e4bbc11c824d07764a4c3ca96c306ea0db41b78d710422417cb5a43bba5da41fa066c001142a2d7427d8b73055e2c9c0708225069e1b941da8b4320160ef43ca92930f0e033411c83ba819b05cc27c88db1afa0c340bb86cf0daa0aec93e8b711a0e4a34046808b09ba06ec066802c89f7000450a95d702e613e45b7834f2d5a2dac27d8b272a7e091c90880f70d9e0c3434682c9258e566a27dc56f044a0ed407096bf101e08e41ba8977201513e627c82b7142a2d741a78323169e12ec7178a9689f30c8c5a7834f09762a5c18f86e504460cae1df8b5d27522dca191d3f916ba0d3c1958a97056a2dcc76b832286570d3c326832a89ef0ad45a744f5899a1cd2279c32b152d0d3e5ba834f056e285425f8a9704422d7403e84b916de05a4268c2b7142a11a469b8b6a869f2dd4268834e89b705a411183190c6e409c3cc87230fd2604c0c844d196ba12fc54b8b7309722dbc0b482ad164e11ac5b584cf81ce1c9a1a7cb7516e628545ae84bf152e01f41a78b4f04461b9ca228b37066e133c5bb84d1164e16d43d086f90b5608e43cd93cf265e0b2480544d1866e2d3c12393cf05760b245a1900b08e65b043ca8b6b0f0e177490844cf8c7e0cdc5a788db2c22301480585690afa1604b60928510e62dac2e58b26869f12fc54b834f16ee0acc1a282ab142a4ac4593839101c22d0c13392ad0ede1c4436b8b5c88ff4bccbe5432b856a0cac5ba43718dbe2084427975a869f0d1495882ab164e4c5c1c68b4286570cac5ae8b730ade1b8c00082ab142a2c9c07096c52d7e208411c883b0ff62dbcbdd953b166d0cae5b98b5d06562a5c00082ab142a2c9cb62881d25264ab41a7826716850d3e18b897086570acc1558a151dae2c9a191c2ab164d06e60618888833f0e9c0d3820a80a7067c2f585a7286602bc0e985eb05721644139805325ad067e281914f053a)))) (q (q (ReplayFast.packedGroup 6 0x304b5086e70fe6514c0ab931925fa17542d780dd11e2531492484448d9b05ac00089ed18e61b8c07686cd1672160c10e80e10b6a14944f346cd98e6224c2b7816b000227b40768b3901820874366869517c618cc2ea8821104e207c3f4883b0e221d7c081810500e2038c25d8c6518de219c0bc936f0f160fcc145828706ea099406a800f116a3c4a366cc0d18e605ac00089ed01da2ce44b688930ade279c2ea868b104d1b2e07681f88d93005c0cb808d01162c1448e89ab128d1b16277889685fb24d417840cfaf0222b2030c4a92e36520a016d0c927de00b48ed8061022e485417e402d80c24e5c03080450fbe060c000819b032e005c0528831005a0464b5981c51a810186130920f04ba018487986c5019e20c403191f10fca1d0c3d786cb271e476c20886c929c51b2e36280cf00c243cc03191f100ba060c4a3938f230e20c43ef91db273a053c3a192072456256c17982f5010e181c09746c58d8a4fbc8ed46c999d649da362c0cf05fb20c49068fe10932110498740cf8336033c2ed82fc819f017402f801b0222033a23fccdf08fd1b0ea868b588d7f035c8ec46b98812102c28c971a8d3b074c8f481171e251a3e18f8cca8d1b2ef40fc8ba31b9e2f02196c0691ec9093e1c989772be2093c347832c83df0e640f7468b89e2239a0d7c31f02ce06bc49e866528b235d4a50466184be4332312c31d0ead182615585828947281450489f5124627c2201c2c50a4e126472443bb843a030c6d841efa56206dc9eb80a303dd0e1e2a1934b200d07de7e786c10775023e0ac808e82f31fb438884a3040607dc08240eb89e255dc1c393e2819747bc7a040a38682028c0ac84c081470b5c00381e902b202dc07580cb2a52028c05480a7156e4e3c25884ad02f211a40ce825f134a510c5ec872482f30b9400381e901ae169c12f85450c1211ba075c1e901ae078c025817901d6419a177ce1d05dd0c1e06d81ff10c20aa2162c307218100fe246803e821b0434201417182e20b1230dc52d1a690c2e14c830a8c27083c6b044d393a2134a262c013098900e661a803887df086c1f745e9844617a2302c20f13a913461098bee866b0cd42684433a7de10cc86f4025804a3e922fbc3c922c517d610788388be32a5467645ef8a3e35722f3c49d2009177e6a189408bbb0b2418645db9af247ca2e9c5d3209240a424590428ba75abc24c97e08b8b6014b3f45c3818a032450d4589892a1a2a2aec4eb09c344acb3e422b80fa5fa4101822a88ff2e142ae8b8087db0fb406643fb804211ba1f6c3ed199232fa1b8c38f288507e657183fb15fa009c57c81f906e20acc1a282ab13f64ac455485b501c24c5ca068ac5071e03321b8c1f906560fec57e802715f22bcc36f837086570dd4a2141f987f62bf40138af915e61b7c569832b070a07e41b8cafb0c2215bc1b8883b0cb61b0436385d30d39110e6c481f5121907e622189fb08d62bc41fd8afd070a009c57c85b3291659f441381f90faa4c7c25c8af488870fec57e8385004e2be42d38af30dbe089435184c72d921e5c57886c30b5a16d441793930d3a2aa42708497091a03dc57b84b9036e2504be291cc87f72bcc22183fb15a6009c57c8007019a0e0c23f84e315ee401c9a58b8d232a2bc4235802715f22b8c1fd8ad3019a0e0ca8d879b10461e5c3af86e713f6035406096c90b12238c9a485d50b5a099406d8071082a105c2b4856f1d0e098c7d88afb1146170a23fc3fb15a6009c57c8007019a546c3ce838308fe27ec2a0c0c1251111fe23f83fb15a6009c57c8007019a546c3cd882315c611ac57885b3186e12e457d447f87f62b4c0138af9000e0334a8d879d0faa2b8c57a846b15e20fd415692728887001c06683fb15a6009c57c951b0f36208c3cc883b0c4e2bec30586e715c615bc32d86c7186d0fee01383392ff6033415989fb15f24ac41c882ab158a4e44554410786a21c22013c2b5004e11a4578402795a611fc57d86e50bda0adc4fd82250896038c013934b0a5e0c5c04d879d0f2a1f549498ae307f6222403880b7055e1504939826507e64efa013cae3056e27ec0718ad308fe2bec37285ed044a17141f983f515ea238c066800715fa2bcc35183850c221e643ce883b0e2224f40838ab900e2009c2218f468b8b0adc4fd80e308962b4c23f8afb0dca238c066800715fa1a8c3ce87d5055e49ca23fc34108d22b8c25c8af515a60abc57883f5155249cc23f87d700e21dc4c01928c88ff0adc4fd84690f4211fc578458987060304144454193f62aa430d8af08a5f0abc9f7928d0a724e3c15a852f07464d2c91b930d07d2150c26080110a1a09446b490070a7757447524539a61a46dc1f4452f8a5e11a4b81452fa7de4a32284c2651c1114060f0827089d335b4b3f81890a4d0e8e25c9237002a0fa428892d3294e150c00793ef271e4c341d184ff0c9a4d2c27492030a02564c8f144e9a15242e476e874f1a9d0a0675c8ee305023c7a262c023014e23ea261c7090d7a4cda244c2390e3d121e112822115b910b6801870888530ef4997853a87db13bc2748cb8860f3f6413e912e854b13bc87b4193981213bc59d4037860e0a9410c4031806e176c76c80311ec102860c980a087473af461a93ef00733d447b080391fd10d46949878706a109666969224844f18fc44d409f8032) (q (ReplayFast.packedGroup 6 0x68203cc06914fa03b45be80c1097e338425d8cdb0c62325c0768b7d03f601a453e82250306238c9a496c303fe080c03c87990f3a1fa441d873302f212940eb80b3082a1fcc2c4947083f71b9425f8ce080eb01d405ec0ed161501d605982ab00d229f42c180c504424e9c05982ab00d229f4062858306561c34385877f0ebe0a24132826718761134c04832f068a0aec604950b19c101a619684b903f6000458582b318e201a467186e1192e336c0b4822d026e088c1df87990e464d1c03a80712caa02cc3cb875f0f3a1ccc4e389cb0b4e232c66e80bd16fa0454ae840bd870a04dc11184f1017a04e488888650dd21d0c23b432d856631c464b8001161633841968dcf19b50cb60008b0b19c201a467182b318e21b8411181fb192e1c1c1df87990f3a1c8c41d87d5065a3024ac68665082a4de41a9432d865a0e461949584865b01a467181fb056631c437080011616088c1df879525261c1c11c92ed06a507ee0fd82b318e107ee00083b5065901a664b82b318e2001c5be80011616088c38383ab08d63354073806919b605a4be585750fae30241c881fa80d31c1c07385b900d200045858223075612e467086e50926337434286db095619243788d0b1812068c28e44938fe602ca239c4af0cd90cb619689de81d7030c075442f8c4e05c435943918346069cacf8c3a86ef152412d432d96160c5c4e48707056631c4111831f19c20e441bb8b7d08d63354217832d19c510be81984bd0f2a30ec94982c925da08e49e7437796160c7c6708223062e272412780071876338c1bb826720661e5494987870522570411c82bb279d0e4638380e706a711ac66a434f897e089407d83b5062e277c585831f19c20ae431f89c9048e577ca9f93cf04260aec1648c3b06ee02547b2944119c609941a99032812b552c04a42fb8bda0bec529846b18ca0d3c6268c710e0e16d40008ad718e65ab463786612a6a2f8a1a7cc7100022b5c3838c4d08d6319407384b918de05a439342fb8bda31c42b480b3069e0bec56b80ed0b0e2d4a17dc2fb18990d3e05985ed18e215a4626807d15ae03b45a9834f18ea1754413896d0d150d3e25d8c6f04ae17b46268c710ad212fc639834f06af472441f434f8ff6219c0b5860b066a35f43ad92dc85f702cc03e88ff0bda31c42b482358e22073641385d48247048c2fc40098bd600220cec4a90d71035e88b8f470c8e127424d97d51e8e3b9c3234009833a002429f834e8013067417d85a7046a0b6400495e9039a169406b8b8d13421c5c2a1842f00021b6c003832922ce17bc25984ab2e5e1b0c34e910f1f010bee1a7819c846b0b8c1a783390e2e1c82115c0631171073667d866883670adc8fe41b18682189c00b91bd02e31a0c3409096828b05640b888d3011a229208cc6350aa61292059cc7f016632ec08c8c5b0dce05145368225036622fc07680cd248a4d240d8951b11c601c43ce81ff0e66075c09b86d30eaa279a0d9c4bf03f2046462d814514da01f40598cbb0dce06cc9a480cc83670514536807d016632ec08c8c5b0dce267c0038cbf036651145fc863f049e30bc98284730cf65b043ce879519561c443c386d70f4207fc2c183570b9609949b241b3800e32fc0a28a6d0232316c0598cbb062e08aa0d8c11918b641841c28007197d05160598cbb0e0e16d400081f90232316c0a28007019a418438785690ade32f425c8cb709b630145fc41458232316c00081f9044602cc65d87070b6a36d465f411982320acc5364119816632ec155858301c216d40a281f90d960d0c06692b12722503408c41458556160c07080b319761b5c76b87090e2232f49498827068a4ab49588267109a04666178391197d02ce05984bf01660ad462d8cbd0dca060c3658c5b056e29b4922906126ce1c7a059c2b518b60adc53681f9044201f47178cbd055e160c3d085ab0e221e6c17d9033185e32fc0598bf906320edc0039060816717b419b863f0b75010605580b308cd003638e81490e9607345f3874b039a003438e8149092606c485b400d8e960734020871d036210ac83b871d029201040a28119270e17ec268966b001a1d2c0e68137046a097416e81b304aa561446f80612eb212e4958865e836704dc4de40619ae201fa006c0610e960734020871d028a04640068149092606c4215870507ae06cc291866323063b7420b90b88a47010429146078c0e3bfc78046078826105c8a041b3892612740208137010e06ccb4395131e7906ce02083d7090a12a47a380851e8501863a581cd00821c740a2800d0292124c24e81b108561c1413083d70ca6021c85e8ee50c0e01840d980848ca701b485594d71dbd148e0428ede836312640a440b1aa0207b490c80b1134e06c429188c88a97194c2a593b282d71b340b580ed167200044f689e701861be410e8893055e160c07081050e121f3439a846918c91cd6be584bb18dd1b3636695668df305ac07680010e6a01c4366956701aa1be239ac16b01da000406a816b000227b40768b3926921b8460686e50d9a559c4f386f90002022c0468735187a0e548368469055e1b2239ac97b0e3f0abc2c146f9855e14e64f3816b000227b418b80ed09762ce406186cd2ace17b494688931b0a14e45ff46cd8d9a05ac00089ed01da2ce44f386f5aa361e6c41187970ebe1e743e487110706) (ReplayFast.packedGroup 6 0x2efc6588ccb0446107a04bc79527524a4c5e08e051965008600f82ad022a0acc23580010042151c04b921f249a006c13a80b1115a0062058c0210a8e11ac04b8b9b16c63b0ca5381151f95025e01085471d86529c03a811508d6045c04b8fcb07164f9204bc0210a8e3b0ca538075003e045c7478021007a151c76194a700ea007c1568115056611ac08b8001115a198426d93e506ea5fbc139402188d612e40df802107d61baca538075055a045408b809709f63ca49f2409784664f9203ac2b3003e0ab403a8bab08d631f42dc80e7056e321462486e7000207e4111897d21fe5af498d967d17d208e4ab6837512ee10bc61c407585660ab400f811508d6045c00082b7012e074c05880fb021e14542d3967b0a2601d45768107136633cc13f410780025dea03ac1b3056e59ec5c685a70d4a145425c8d65128225e46fd80752b36041a172cae712663132083c2631a0a11f207dd34b012d02c604b934b003e04541184097855a000404b8aa708d62b9407380b1056e0acc568962d15d6007c08b80fb08365aec244810681f702c404b82b308a20ab408a846b022e42d479b82e51d7613ca04bc451022a3f2c058809708d60454159801f00020e2c00c8aed0cc2130204bc451267a045c08a803101620acc00f846b000203ec7e5814707162bb42748353243e0b9c04b44f380020adc5688ae515d62a9cb1696d488a31144058801f055a11ac239c10f00020adc26083e90b7e58a42ef4451a94e007c156811707d248dc28693248163007c15681170162529c2a188c112f248dc008847c81630454235811701623cdc1c58d6c8163045423580b1216a0e2c7248f6b08820b121b4d0c11ed6110485242e58fbe00f499e40b18162045423580fb1f9612e41c582c509e6392422080570a6e530ca67848b092e149c7e993d31fc102c6087801f022a11ac058921701cb0e2cb3f40b1803e04542358117294e150c4608f150bbe4c34007908722f645e40728f0a803f002415982ad06d2045408b801f0a8611ac305867108e6094c0878fcb0716106c065825f27920b9418b803100a202c428e8001056e03ec2608c0f08a1147600082b715a22bacb2c96d12635114628e82232c5a148c1df879d0faa11449dc85b31765148e5af956f191514765a68c4d0282149a239c31700020adc0fc8bab18fa3124642851d190e088c813849f1cfa1e743ca86330faa4a4c9bc857925d90da608b801f0a86097c00489a5022a045c00f8543001211ac156852304be000423984b1021e252c874835f05b20da2291c117022a007c12f8543001243a4156846b134a043c7e6894a8a3b00040fc8c8118923bcc1a08c868a07001ca26869289e70e2c1e2892689b700040fc82b709a21a346628c61199632cc11186e7077a580cbe544d1863e317c62e96ad18b1025e8328d6d124e5a047578096897b07a405192b08967418c3cc883b12790d861b3836105d5129643c83a0894341e4208907488ab162cba743fb8bc2116c1fd4231a4f2014c00c4147a4f2074c00c4005800a209a072c5310462115488986570e921d1c3a2871b103648ec0a3861b205e3ef424d80e488ab14c401a8043093624a401f84a10e861d243a2916d08361ebc381923b082a1154b40423189e620c42988231031247941fec41507f912860218503007e10fc8b94493926e030c9758b4c88ff0a746a544778726489a1f6c20d041e3dc21d8ce650cb206048294353822a3dd21a7c47f07d90cb68ba83ac84134d8c39c896e838f071c02141c38b661742083c5b325224cfa075c99302a6070a036d279039d00f6337806d056e00f410482ad0a8e04542f193c11fd900f6337803c80db19bc036803d807a15542ab81271edd01b601e866f1ede01b42f6846e80db097c01e866f0b3e156c03692b12782489ca4c40bd81fa075a03cc4bf00d25d5405e80791502182464d80e1051a0ed456b86d70e124a4c9568345089a128203cc07900d212fc05983b515ae088406293750c1101e605e8079148a0d14226407980f201a205ed75500d25fdc1c680bd150201e452240bd80d20ed425f8ad7017a5fdc1c6975501d630fc9c8860881d7086c36f80c1275a182205ed7f7071a5d540348b81168a01e698b860880eb189c34383950d6501a603a8b7d01d631c41c180bd161601e40348a7d0972336c0b48c9700fa0d3c3ff40eb817a2c2c03c806914fa0aac2c180e106a6041a05ec4bf00f302f4585807919c20cb4638831f076201a453e8c710d461e74388807516fa087408081ff01d602ca1d8c0bd161601a453e835380fa325a196c079017a2c2c03a8b7d071201a453e80c1043a510c1c682ab1876160c0d3867b274a03841d8878d0e661c440eb8185020102f603a8b7d00f20e240348a7d0182087405e8c710556160c07093a70e120d444838c3a817b01e403a8b7d017a13c405940bd80f201a453e86a30f3a01d45be83890a8101e667180bd262631c403a8b7d070601e205ecce319c22c2c05e969918e102f60348a7d1c5e325a03ac0bd00d201d46388c9714fa01f40038ce30dc22724196834106a6336c0b48477049e30ec1bd834f26f911de64b806900ea31c453e800719c61b84a228c0886a712e4196c06900ea31c464b8a7d1c5e3382083c34100d229f4b7092b116fa0dd41c68101020e30ea0fdc34300fe))) (q (ReplayFast.packedGroup 6 0x4854050815129e621ec0bd82db1eea0d94582424d856e0abca948501056e093451993ef2a520954234921f0bda17ac2a282b5056e005c4c682f90a7610d217cd5850bd60adc00b854517ca5df2126c2b72a52004412682271e5d01d603a82f0852f17ac14b8e012cfd03962f582b701ca485c52e8c7d18922eacb3f87a104ca11ea072c5eb01c90a5e2f58f2285271304ac2816a83730e0cb16800114ca030c9b38bb3076a04f40008a652c5a06e40ff806909da10920dcc00103722992102c0c327bd06e60dc8c8483db3f540f686dd18aa0ad465241ed98ae0ad465341a3816e03f40f681a30409091633d890a83bf007c52641d980b658da0e9c01f027a016c15c41a995a227e457584c715c904f618b8091051a077c09e8b7f098104f6123817702e654f436a813d002635c49ad413daa7a1b5412381730bba05dc03f891104ee151c131405b8122016c0b982b7062e03b423482af035204f45268a671426297c372821f0706039c2dc83bd0f2a4a4c1a88297148608e42ee413d81da060c1a680ed0bd617b423481d308d6038490f82b70b9e0bcc08287092526076414a826504720354493874d0279074e07086bd0b72074a0ecc0e1052e4bb435e81d39896238c5af41a994462e845da8b25175a1edc37283832fd5016e15b809105e60c5c15789452ada06a45268ad1044211a402d8c4a83530adc78382252ada0244157894505e60c5c2348ca300b716e407085ed0bd60adc2e780c5274e1c2494987cd107a0a549bc823900b6154c12282652456204c09ec26301d224fca7a9064812306a4048813d15da000449b839725d607641ca81d300761cc4b16846925e107660d48aed01220e5c00092df092604f497580d507063ea20d4c091027a2bb40d4839725d506a696f84ed02d5024609e888303524bac04884ef02d502464418aed000224dc09e81a901224baa09ecaed000224dc09e888303522d3462a894d25be13c44738853121205aa0d4c0ed15d904f657680ed15da000496f8493169a24dc23582f917422f744ab895917e6262c25d816b189e13b40b681a90416036c071813d18964bf42e5870d0e1625043f4872d26460a4c60a8c510d0e070426c41a98352069c6288c15072a239209ec1ff01ba037c00184c9027a11d40ec964905fd0be657680ed15da000462a8937075e314c239846b08d20be462892df0607312c8e393ba85f30ebc62985eb08d2312c17c8aed00024ebc96f838701aa0e547e588fd03a50be65a68aed000224dc23583af18a6038462a8bdd0c66262c44186dd08d2312c2dc82f918a205ac96f861109de124c1818105182a1c2434881c125261f3414a93b904ca106c1b99373097612121d7caed01da0eba17cc67903520be21d7caed000224dc23585b518aa1b8c070852525bd0be607081c9075e1dc417c883c89130004425447393320304479446b843a08945a640b5816a16444b044519e62588c20b97d4885f06240e8849b0f2224a220fc0e101c62eb21f0cc2325da2e5a1e8c6db095e08aa1b1cf2d213e4e2c2bb435385d60bb483383a0856714c47fa42ad947e296c18c8a0884fb3aac778827d1da909d6004826283ab0754375907884db002402941d58bd6169c13691e91eb6007c9a590730ad200248378695000e09d40668417094207547698063010e485415641d58d5a41dc0ea9070855b195c2f38fe284eb001c4cd4065803e17ac032426da3d23d6c136844120ed09b69a59072846714d4b3742179fa23ef442c8eb282cb058c0b286f683d7069c10241d3982a30ac18d8bd6828f12ac6834131ab0a12149e7411784da33ba08ac1f902820332087d5dd0ba9041e132828881f70e4c9644097895a0864098851f1f6501d617681e11dc2274a010c9bf19dd007e08b846b055a007c01080fb097201d491b83e900221434131847304a101d600f802101f612e404b8075055a0454159846b022e000415b81070b4e59ec003814703a62ffc08786490161043e08785a683a70adc2d38007171a000490f84af09521ac429c8cf10bf1041e07d8097004201d41568115022e0adc4d28fcb096212bc0f5821709a6086207dc097004201d408a811701f6041c0dfc9a503670f147e541078002041c260410f99e233cc36d89b31e8e20dc34384cb12b9041e08a811700ea008407d846b056e2e342048bff003e169c00382ad2cf61a9428a8097056600041f08d6512f23ff431080c9224903ee9a5930d0a860d8c0108075003e0ab408a8117277e078478640b18192197a04bc02100ea007c2358117012e0e8c07d80b105625c0c13140fb812e045c235801f00ea008425c83a3055a0acc15b80fb218d02c623582b3055a01d40108097097202c400081f90632041c5fd944f171e133c5fb410788d601d40108097003e045c1d182b701f7487c1f089a4816300040fc82b718be2efc6588cc304460c64073816917fa0f4460287952066333204bc00103f20acc15b809701621a3c62f40b18566000404b88ad03f201d400f82ad08d60adc058831f01f6136c1c18385019a001c66740fb855a025c00081f9056e11ac159801f00ea22b4058831f178232cc07386e72b0a08e4b5e40b19746316463080e709a24474b5f4097800207e40108075003e0ab408a82b308d60adc00c826503a602c404b902718c215bc8c240b198be) (q (ReplayFast.packedGroup 6 0x13c2a1867101a601d494682390bd611a401d82b5055e0adc34f80271f96106cbd796bb058a13ac6484027856e173c6448c49004e1c9401b899a809f173c15a85eb055e19342f682b72e0a25e446080d308d201d423e836f0022007434f92371a0e1f7c0188362807717ac15782b700762edc0038b2514460ad45d08bab018611a45d6838311ba16145d8841b200e12e430f8f1880770adc1578a23056a2e8411286a30f3a1c445d580c527be11a45d640378002013c1578037044640cc3ca929308d202045d58c7d25da08e41a0803a8103000415b83b50d2a11a434f84eb0bd60abc1a080d300ea4a3416280fb1009013e01b8001044640cc3ce8711056e013c0408a67018a4f7c2348c8e81030e1411190330f2e00dc0278001076a20bc34a82b72b1611a434f404f80020ed402d822320661e6441d8c8717d218ccaf38c7e806f088c1da8001006e016c027832900ea19ec2f690330f2a0e1437085eb25363c448c2852d211a53143a2923b0aee15cc3278376809f0004111803720661e54949804f076a016c1c285eb0472091c129915b072611a41f0404f865200ee2f6807504c500de00085ed070a0cdc31f86750c164a6c33b85bc8003263c03480370002013c57580f5194e020401d8b652dc2314cab48223070a093c614867b190a13ac9cf403b81ea329c0278aeb006e01a40e28141043600ec62992b1071a30a4152826705562eca040c0f5194e013c5758001006e01a40408b650282086c277803b18a64ac41c68c2925f6068c397403b81ea329c0348b6509de1b8400f803b14c902060da8137009e2bac00096e118a6088c07a8ca70dc20efc3ce8793006e01a4b5b84b91852007c64e9757194257449c78e65010106d60278aeb00025b84629822301ea329c37083bf0f32068e39184b9031e05a464e40f58346001c4b18c53009e2bac5b2821b000200dc0348c8509da0324adc872f0e561cb43f487f10f2e0edcab4863f0c4e591c25c858d193a401c0fb8ca0809f12fc000c1b5194a000462986e501ea2d9401b806915d607640a09101045a010c64e816717e256bc92a8c292c9e0b6c16f8379111e013c8a8849722b906d607a8b650002314c0dc8c84800303d45b281b515d6000453287c7043a00dc9588375076a32940349313120e329c0f68c290c221b120dac037256203d414b839b194d068e01b83c281eb03b401b80f52db6076207acca500d200dc5758007194e184426081a32562314c1118e7d01ea18cc1bd8bf12b5e30a20d1c007194e32941ba80f50732314a07ac0690c222bac83182231cfa1e5c360882f116e13ac64240378682329401b800900d20b8c07a8c532c5a068c1cf8395200e2d946508a8f09c658142128aeb000229920d1c037194a01a4653861106ea03d462981a3072603b46148aeb0cf6088c94d41a3806e0b8c1708ca500d2329c308883116ca050419f8aea81eb00dc034833b07360e6457581a3194d00de07a833f15d60d046528037194e001c5b28009275e3284b028068806f00dc07ac33918a500de0348c8509d60cfc575831704461b841df87990f2a1e5c949882f01ea0d0465291010586115c64e8bf118520b240bf81b5062a4d74a24823904ca00dc06d829117650a5e652806903472d9436e861102821df464240f596ca088c3708695076a03d41de879d003e29943458c84830b04dc0c281a284b300f4131424d82824c3a0e3c0352766141c8aa417b83d25832088c111014a50820a8d34b2131050e99a904d1e52503a097c0a30ddd014e0299159001246c207cc225021d014e18b805323d246c2074c25d00e9014e2d180530b51039632b802c813f51fc481408193b64e1c0e3407580ea023403a846927de020404f819701da0adc00b85eb1a823f2c200807e813f03b415b80170bd6005400e94df055e3f2cad89081128d02069f7807501da020404f40d188660eb204fc0b30336065c15b80170bd602340308d410805020623493ef00ea066c05980ed0bd60adca6f82af0d92100a03ad3ef08d20adc8509529055e03e403a80810bca027c2ef80a0813f0adc03a809f0bd648542ed8f228143071c059409f856e03a2040c5eb056e08c48bb857b008a0344a9292f704b101d603a82b70bda54a485093ef08d20ad42f585e504aa03a40408fcb071610dc21a91271a5a27442cb84d90cce0834126830d05ba3dd2040c2b701d209542f280750bd60abc2f6952921424fbc15a81f9013e193425c82a7270e02cc04080a11eea033e1738526814317ac2e7813702864b542e982b30a9e212204fc0cf098101d6234809f00ea17ac15b82af27de0ad403880e901ca08c414b81f90d5e179412a97092b0a1a3485f80e104421b5c38685ab0e461e6c9a38c5d2066331a04fc07508d20adc2f582af2a5203e485085e501d20a5c36d809f2cfe41a46058949136901d615b85ed2a524fbc15a85eb014203a403a812f12f222b412691271f9504be15b80a100ea03a42f281510bda4fbc23482af2a5203e485082b507a21b6c12686390c7a04bc4af407582a20284157807482a3028415b82af2a52428400b887b0bca0544309906905d5054615b85ed0bca48540318151008e028485093ef056a05ec12685db067909362f5805b115a45349e4417b8c020b6c16980fb2ce1028615b85eb055e54a48508017049a) (ReplayFast.packedGroup 6 0x1d431742cd859a16f21a8c37d06a1140e3e88514816b002405a44b58a4e127417b447795a22b5c2e781f907b211dc0038ae109d612e456f856f0c2212d48e9873f23a912d6a53934b241111de0fc83151526030c56b84ed15a2108cad0934b1fb1026604c91ae88d717ac352445f916a1a4a212c5db0c9d0ea68f9864e872f17ac00480f725620ae2163c23107e202ca161c5c3019a030421242bd990e031420f421faa36030421b40af815e194a0a8c1512121050ebd7814284031b741004131ab0a23a409884c083cb1b048d141298252117a0e4c1e523e506beae885990a0506461cb8083043e11dc1c584b50c66210c760856f0941020e16184ab071614a429a839708ee087c15b8375057a17a43cc87d7108611ac3bf950b0e46059c11186e5108618cc1d4818f032254ec32e81af02360154019854f0a5a17cc04186fd0ee6190c3a082c70cfa0722235c5e90f321c8c0b382230dca1484ac683630322105423482af09a24de427142c3843e1f2c25080ed05fe0acc064959908d5087e1cb847707160dd43cf82c3056e58ec2f4821f095603b417f44b5856a0d8a161c39708ee0b0c255839905fe059c255872926e211aa161c39708ee0e2c15a83630556138c2da84bb09420b0c2b7918c88ef0e2c18d82b708ee0ad41b188290556138c2da838b186e128223bc38d0a3a0e6417f81a7056a0d8c1ba84770556138a23bc78f0ee2099cb25891481af108c7e5405ba86e0c1a01bc03700520f0421181b50b96178407b87b319ee016c25a86da80b7108c01b8029036a094c23b403784be164412e842303ce028c00482af271e4cf4234868f004e252c33182e30c8e071406b94b705aa016a00fc01f006d04be00f812e86a7007c6d042ad803e0ab200bc01706a506a600f81a88763007c1d843ed802e0fb2030c01700c107ee00b81fa80f3007c03c407f802e01fa35cc01f2ac105c600b81708363007c0d8424f802e093a251c01f09451ac600f892a8053007c014469f802e21b234ec01f2711170e00f85c28a67007c29944fb802e13ea349c01f2931141600f85048227005c0894427803e109a22fc01708bd1a3e00f92cc8663007c19840d9802e03621efc01f07bd1a3600f8b328d0b007c6d6412d803e04b233fc0171319029600f80a48ce3007c6cf466f803e3662079c01701e50d1e00b834680cf007c033466d803e1fe2334c017139d024e00f80928ccb005c8334211802e0842330c0172185196600f927e816b005c05a4653803e3602327c01f283118f600f8f8e8803007c2004635803e19fa30fc01720bd184e00f8f048c13007c4514607803e408a2fdc01f101917be00f8e868bcf007c48945e3803e246a15ec01f0579178600f93508b7f005c49d45bd802e25822ddc017204903c600b80f08b53005c69e45a7803e266a2d2c01f1331167e00f89428b2b005c4454591803e19622c6c01f2489162e00b8a388b13005c5204587802e24c22c2c01f12cd15ee00f89908583005c160402b803e00aa2bbc017116506ee00b81ba8aeb005cb964573802e227a2adc0171139155e00b96628aab007cb214553803e27ca2a4c01710e1150600b886e8573007c15c453b803e27fa29cc01f140914de00f8a1e8a6b007c44c4529803e2252292c01f148d148e00f8a488a3b007c5254515803e290a289c01f13e9141e00b85288a03007c51544f3803e282a271c01f1461136e00f8a2489b3007c51044d1803e29ea267c01f14f1132e00f89fc895b007c52844ab803e2822250c01f14d1124e00f89f888f7007c51a4475803e297a239c01f144511be00f8a1888d7007c5404457803e29fa21bc01f14a510d600f8a568867007c5354425803e29d220fc01f14cd102e00f8a2887c3007c4f843c3803e28ba1d7c01f14010e7e00f8a06872f007c51f438b803e2a321bdc01f141d0de600f89ee86ef007c5094373803e2a221b7c01f14750d8e00f8a8a869b007c516433b803e29ca18ac01f13ed0c3600f8a588607007c50b42ff803e287217cc01f149d0b0e00f8a84856f007c52d42b3803e29da152c01f150d0a5e00f8a028523007c52a4017803e005a100c611221507de4318e0283db515c2ca8f2483d755f49344115822a02ca0ecc3a703d506e625d840a836b007c23741a383460a0413686f2834747a478f4001804e000207ac3851069035615b820080b7181c89d9139082a3bf2027c17300ea561a01bd063076e0894533402788d2035401b804f076a016c370838507721e5c4178695056e0abc07a841f11c64f0c06680ed004d03d634a8a5d14ce562c34f40d5806e013c1da805b0bd60adc23482af01aa03d44cd81a314ba299c52f8a2314261b94073838322de1fcc3ca8a6306a24ebc1ca8a428347089420f8889020a1b942d58b670f36594a07ac0d5055e00dc02782b712e629a46548b69176e0304372936681ab0abc2348037009e0ed402d82b7000e29a46548c89083e1b940628888809f013c15a80f5169a0adc5268c490186315c01b805b0bd603547cf8329067e205a07ac04f056a0adc526808108d20abc625841f18922e84062810506061c24628929301ea44a4add82652e4e305207ac3751dde37142314081844211ac0768ad0809f0ad415b85eb000e2d344cc8c4d1892035401dc4ed1fb100de01b86270682013a01bc4bf0682))))) (q (q (q (ReplayFast.packedGroup 6 0x17749a781b505b61b5407893cb04321a4c7649440816b151c25d80b5016605ac7e582b50cc20fec1e281b52f52086477c85f4816b151c25d85ed2f523be405a92b105560d6c075c2f7058a125c72440b584ae1a4c5a38219016a0bac9238605037a377434f40b59dd23774488940907d901be09f84bf00de02d49e581d2816b12fc09f806f033603b405a8e992626074a05ad30d05ce14d401887f50306074c1da85a71ed65de41ed406f821a14d4986819b097602d403782e70a4206fc05993bd0c4101be05a85170a1a043429a819502a6056c986819b097603b49e5806f1b0a434c12c8d85251a03ac35b8199078a06d420285ba81d7158428685190a2e155c6ec824f0c52491a037c517134a17ac0da80f10b8e086423385f50b52158c03740b5821a14d4986819b01da02d40758bff134a14fc09440eb816a4c340cd84bb1b0a09d412c8544816b043429a930d033603b405a82e701d62ffc094c6210b1903ae25d93bc816b043429a8195097e054c0ad930d033612ec07693cb01d604a46c284091d321afc16f80f3016a17c2094c5eb12ba11440da80f1025206c408f86210a1506c635f862301e615d42334129a8da16241a78d530d6603cc23340eba61a066c4d293cb021a14d40ca815302b64c340cd84bb01da1654207820f003604a407593c103330d3c78d81b302ff03341c1800e82530f142c3410d897e4c340cd84bb021a4b6c28c85111bda147c15f93bd1349043625d92db0a3212fc2888ded0a3e12140a9810d26d64e1c09f853501da024415a8907057e06d409485a70b965de4336413f8a6a12fc0a9930d033612ec0768231019a02cc09f8483021a4e1c96d848526d6146428f85110d1237b415f900702fe322464384ef2ed105fe15883e30bfd04fe29a930d046202cc07680cd07e20b9c9e5800f0706233a050c0750369003e09f8007019a028462e800f18c218c417c8c49018205fc15784691746316407083f5252905fe62f8c49001e31842b7823505f2003c630813f0166317c0508c5d1892001c066817f10ce15bc31881cd031b03043998179092a123442e417f8ade0d5a09fc0a118ba003c630863105f204fc157846917463164070817f019a31241fa937901824aba0bfc13f08d231640508c5d05f21b2c1918c48827f317c0078c4921ae003c63080a118ba15bc1ab8866801f312425f82f9001e318c0508c5d03f20c8c62c846918be04fc09c8ba2827f04fc17c80a118ba07e41918c59001e03dc2e5817f1b0a0924929818d0d9e134c74c84f5043213f40c088b51cea0e8c4d2418d85f2028462e81f9064631640bf8d850b9603dc0078e99054e0fac05985df074626940e585f882ff04fc5ef82f9001e028462e81f9064631642348ecd05f2003c74c80a118ba0c8c62c92110b9601f41108c63016605fc15383eb0746172c36d863b0c72063411589e92e363ce20c6d25326da4ba20bfd2110b9619dc0bf83f324a6010426a417f82d24dbc3f387eb0fde20bc3dc87290832063424c849d0d3504fe17c80a118ba07e41918c59001e18fc19b813f1746091ca9f85cb061e4844106970915d20d9c09892c709ad04fe17c800f014231740fc832318b211a462f8c630273038436b871111ed028625c84bb1892066406683ef027205fc32482f903f201f40508469055e316409f8ba2833312e407681990143317c63081f902720be4624853301420c5c5bf419985f203b40fc8221027205fc32482af08d22e8c6248c5900fa04fe2dc92230e124a4c34e823906520c4a09ccc4909720be409c86cb00fa08840038c6317be318436e90d70c4904e60598c49019a0be409c8ba301c22f7c25d81f902ce05042034139989212e463082af18be2f7c17c8759097607e2050c56f0dc6028441488432dda30da050c7130e521b5c101941e805f08c4050400f897e12e40178c05001e05c41ca81390362189c0fc80c50bb600242f586ab118206d409f82b90b7a494a09fc5eb036a00244608423238211745ff8d3907520bb2017c6270ce604fa007d4a7027206c432684b9097e48dc00783e927de07e41c3842309fe00bc29580c50332085a0cfc627068d04e62f9807d036215540b88627097204e40cf8b5316aa05a406683d9072a2cfc21180c5284a040c5ab870d070e1c8c7dd8fb5093606320cfc07d02e20dd47d381b10c4e033406281030b561e6c1db932f062e2cec775813f8dd60d1a09cc5f300fa06c40b88375027204fc0a0819f0e1a1c8c0fe9650833f01f40608102827f01a4998879d0e2216340814139833e037406f81ff00fa06c40b883750c4e1a54872807d0c9a050409f813912ca25a437480c10e8620ac081842305f6185c3858fdf0ebe1f94145419f897217cc0d8855502e20dd436b85ab0f360e54317814100d231bc60d821f02d2067a317c07d080e07f60fe90e48be717b42f585db8c4e36922e1c4b51c9116f61e893bc82e30d0431381710d65166631a835289ab1b4426a445582b226e21c0d1df2a4d081610e8204848b0e04122424f8bd61152030c19700c1051e19b824e81030894040410d8daa051a056c0ad021914d60ac8e4c83ab075483d452d805a3d22294c063135d14862f58b8c89ef261427b446188c20bc223ec3eb08f9101e110840689ab165c26a41138152044a1eec3dd0db506b629681ac8a2b) (ReplayFast.packedGroup 6 0x384a8e84c31111019e112828106ea0edc3ce871124461e845dc403f88d20abc2f2803f00ce252c7e684af0e2900fe07480270bda17ac0a480e908d25c0c946831707e6072c0158225055e0354069803f0e1216ac3e6879b0d46026c66c937917a900fe9c780b7039611a4013802b044a002c2f581050206036c20b894b2c82079c211402b88d20abc2f285ed0bd6050c074802708460524015803f1dea49ac3438204807f00ac2f585ed01d2009c0a1842302920abc2f289a51e1a49ac2a192dc8057009c07484690bda17ac015928d2e0600fc29789a4807f11a4074802b251a5c0c2f585ed004e050c211957b005600fc0a182b50b0a17ac2f680e9004e108c0a4826508d20abc00585cf018e032418184f305fe039c70293d1037e1da421f80f10a9a20bc0d683d4807f11a4074928d2e0617ac013800b1e2210548b8402b82860ad42c281cb062e00fc1dc906300561b841a4838a807f17ac2f680e9004e050c211814904ca11a415782b50f2a1e5c949875f041200fc1948341010641441818e0509e5050e00380e9055e07f40de879d0f2a1f54949814303a20acc27193bb277256ec152841b08c614720e8c14301d207f40de879d0faa08243ca929303960abc2f685eb004e083c4d281d127ce4e3c0a482652f5e380470293410a01074623482af09b600fc297937904ca094c0e8420f804e11a415785ed0bd65c0c1af928d006e05220a1c0e903fa08240e58469055e17b42f584d101da009c21984cb0446512c2678143029200dc9c78515134908262e7800b03fa068c10485ed0bd6009c105d19b09fe3c3a0fec37503f906f623481cb042e0abc10780e90bca0ad42f685eb0416087c07680270956088c2f483b7037a0e2c1568f1d0291087e07481cb0dc240cc1dc8223062e4a3411c92ed2d761dbc3ea937907e617b42f580ed0d96009c20e8297134a06dcbe2421789a240cc07682230995083e27180ed2066088c1f0420b8b9e002c0d18209039617ac0739379037e1f5c13287711eea4bb411c928d062e0ee483186e1037908264d18f7902a107f60e58469055e002c2f685eb070a134427180e7004e07940df841508220a049c78f2a83cb09ec07841cb88d20abc2f282b50bda17ac00781cb095a2e9406280e103ca31b406a80e9000e312c5a88149043a5ebc9d3870906a23064935868703fa159c102c4af142107f6273933518d1079615a800f08d2072c25680c50bd607945a8842309e23f620f2c46903960ad4625800f055e2e9425680e1018a03b456a83e518c9072e15a800f055e002c0e587090e161f343e281e509b20314071802703fa2ea420e8453082211120fec2af004e03a423485ed0bd6050c0a484230b221a3c0db938f129626920f2c1cb0e121f3494985b901ce0a54976937904ca08e40e8c00b0bda17ac0748027251a10540a480371df5072e15a800f055e002c2e781cb018a038c10293df020608840e881e503fa105400041fd80e217b42f585cf037e09940a4800083cb2a940768b22837f16e40df937883a3072c15a800f018a4f7c1108103055e002c06a842301da2a945708027082a4de43e787c52b7e2b5a0e5c2b5001e17ac01381cb01aa0adc21b938f07b213ac8e941cb804e03a415782b509b2003c2f685eb029209949e8841d02860a420dfc57f052906f606a80d30715013e18b80d501a6108c5ea8ab30636013c5c9419d84ca052687484ff277d04de2118591006e33dc25889c481e3558c77184ff2a8d01d68f0967f05ee35b4493865710b100fe26d8e050865002e03a825d0b9e00042f685eb001643147a2938f09fe150c986957b241e08cc01f904e8017002c2f685eb0b9e00048eb89a50bda17ac23492090166122c0ce9202801717b42f58f450b9e00040788137134a002c23c93c8826f17b42f58543261a413c2f685eb271e3f748628233241e173c000803fa41224a43a4871b026e00fc0e8849b24060524a5b807d2296532cae8846e81e317ac2f685cf000206f44d2938f01e106f62f585ed23f613fc0de91d680eb17b42f585cf00ea00040df8fdd271e26942348514837f17b403a85eb1e8a06fc0e580b7279248242a1930d218a483c217904e839717ac8c241bf80ea009c946852f0bda17ac2349703134906f621d920882cb0c7c111965702ca4ea423a4165863e088cb2b87990e4638bc0b28c91000e2d7c0de820326e2322a0dece2f02ca32440038b5f0dce238a0d9c1e52bcd05960d98e2f1306260437388e302ca2d7a0d9c3851c5e260c4c0831f0446595c3cd88230f2e20bc3738203021e514c87d856d0c1a190c1e9874301fa53149944165870a0c7c11196570f36208c3cb882f0f3a1c4437383a5021e0414a2981a521f615b42b580bf017216bc0c2860d045a059439e41b185562eda0d0c22116d230b406083a7270a069c5db820b02d2059c64f8b7f17e9066618c847b098e2faa0adc0930d1a154c49682090139054eb81961d0551053e19f818322ae0eb417490950a8600f402987e50e921c0c3a187af231e053c8d2813323064e1c8cb90a3093e23b493b81a304aa438209fc13f23d23c4209fcf1104da09f2094c173021b01bc0d040f19fba482421f91fa80df0cfc03740b59a06279421c406f80de1bac037803d097e151c09f8535032a054c0ad930d033602d412b85ed25de)) (q (ReplayFast.packedGroup 6 0xbc19f809304be0ca41a0802904ba0b8ca0486af05aa0b841ca831706ea03cc03484c101ae15142df867f215e10842588d9d026a0b1402880db016e0b7c15f83b726c64ea422b40f38982035c2a285f9095219fa06bc4ff0163489c074402f8162045401792ef269e0b7496e402f800e00bc08a8197027603a40378141097612fc06b80f308ba100405ac0b513c601fa079c46d1f9602cc0ad86a911720e6c929829481af03a40799408805f045407480b1005e03cc03792e709764e041b586f10d522d8401e812901d212fc54a812708ce192c02c85c9062500be08a806f028212ec00386af200e056c30180b301ae01bc09484bb097e05bc017839b02d5050625d84bf27de4c342a184ff246e0e1c07481292702502400980b508cd045608a80b1000e0e6c0cf8f2f007504560588007022a108c11894a727de098a08ac0b3022a010c17383c7261a0fc201dc42302d6197c456868d007502c60d080b10d5e1a040a0839b04ae05840d84141a46e4c3400a90828163150c0d281a101621aa481c800704a20a64211801881631aa481c81a1034a09441558627012205ac354800701d2172c54a86db0c9612ec456865f016205020d2c249034906c62a285be834b0e6c14a41a187360c6a0b3d7b304b10586125829482b71abc30185f882772adc93841198462073a061c13b16b631846398119183e087c18683bb18f6030c62a83870283108cad0413b800e046460f8c7318f63184275867b043e1b7c18680c506fe11241ec8c5482635f141ec8e9923a5046608c81c1026209b46134131861a31840038b5b0186108c7ec84ed18e504666308691061a31ec74c80c502624d0408c80a924da012cb5b4131843e31ec36f830d16b61194090c4f1023b1a2c4138853265904667ec84eb18e5041e4b78ac1182502f607880c103f901ce34c852c801b4aa43d6955b01820032019c07315de12fc03b81d3006601dc62b84a1000216dc3cc883b0dce01cc57784bb193e12fcb6f8ca8806701dc62b84a1000216dc3ce87110f321dfc3f481070dce01cc57780ed16d2265c0378c890976010c32280c325fa327c019951d111201c410180dd01be04a405e8bf4820f01cc19f8aee817b51a431b94110a9e494468c8121094d01de0398aef01da2da4250800105562edc4839391185901ce039831700ee25c403b8073062e060c250800118ae4344951814705922da49e7951b0472091c3ca8bb725265b8a03bc073094208840c18001185a041c5b4807718ae4344951851b2f421e643ce87950e464a4c64d81a50282327c0b480bd2ca1041e03983172db630b40398317030612840008c5721a24a8c373863f1dde0a54b7781192a7e577c3cb8213012a1d7c0839440823312840628c8880e701cc250800100ee315c373815a80ef0aac08c8bb680e701cc03b8c5702331284070800128860ce41c68399034101de03983b5051a0a52039c4a1000206c462b85b70f321dfc3f486e7176e01cc03b8997023a32a41a08161045a12e464f8c9b027604c408c81d91a3104c664d8c9f28d22fd4123813121b2123c86d411d894200040d88c570dce3ad42b5816703b2128400081b118ae16dc3cc877f0fd21b9c5db807300ee265c4ca8161045a04746748d1922025164180411d82360474a85946706032fd42b88c9e83b302e406e888882cf00042b68569094206c462b85b70f3220ec3bf8723176e01cc038816126e25e8c64885cb01ee059c5fa8633127a0c04a2c96670df652c20b3c329229e51020b0c16102ce05a45fa8c9f0c923d9a0d2c4a100020cdcac28b7f04725b8c5db40bd8e66069c05e81d882b7088c1df87990e4623340d2400b8016056a1a9c00b0b310d3e00583528353002c0d44079801601e2034c00b00d10d3600584a28053002c0144349801610a20c9c00b03250d1e00584868677002c282433180160cc2191c00b0d090c7e00586708637002c32c431980163302189c00b0c790c3e00586d88607002c31a42fb8016182217cc00b0c0d0b7e00585fa858b002c2f742bf8016178a15cc00b0bc10ade00597a8856b002c9bf42b3801626a2158c00b12590abe0059634855b002c5ed42a58016173214ac00b05710a46005853884fb002c292427580162b2a127c00b188508d60058b028467002c58c422b801610d210fc00b18ed085e0058b10841f002c55f420980162a72102c00b17a107f6005837283cf002c1b741e580160d8a0e8c00b0699072e005833a837f002c5ce41bd80162caa0dac00b167506b60058b1482a7002c56e414380162e22078c00b170d03a600581b481cf002c5df40d580162c6a069c00b18f1031e0058c108137002c622408380162f4a033c00b19cd013e29684971e8100fe4eb83a0805735c467740278ab2054a005c5ed0bd600fc0748027001655ec005802701d200fc01581cb08d20abc2f685eb018a03044d2852f019a0c5c365807d00cd002e01380e9039600ac1128469055e02dc21180ed0016020c38485ab25261e6c35183b7077a0c5c02786bd27fa4a32041c22502060414a8e807d01c62aaa005c42301da034c06a80b7004e03a401581cb055e002c2f685eb070a079404d808317aa38bc559409b8bd617b400580e9004e07940e58385016e00ac1578317251a08e402780e1085a5472027c0d301aa2f54717804e8107) (q (ReplayFast.packedGroup 6 0x7e001802901aa0324062801d052a0d1c0a99033070a512c3cc879d0f2e06b43bf87110ebe20bc9ef8289046a09942e580f72422510411c84b9041e085c0b68637060a0aec7048275102213ac03440038192007c001802f1526016c0148ae080b71b7c2788389023900be017801f084603240628029003a3a6454f9795024e087436f838928be0e347d64003803e108c06480c5076a089437393ad00523a644d696c32cfa043c7d6879d0b5e0e84388834b020601c43cb875f0ad2000c0ce8288805f00a401783b5003e108c06480c51d3226b47d6805b074100be01780290dc6032400f8085154250a403c4085af1200a474c80c9003e031421180f8805f007c0648a9300522b844d6868b10a62424017401f8192031406d86e301d6007c014805b15c22b442b785d515ae207c41788270f9213ac30896f7088e2b6c20d846280b70d2c14a828d0dc61934064805b0f36208c2eb85d50b5e15bc001405bad861a8c2db8375062e04540834003844a1e743cb87110ebe040c082800301ba037c04286fd0dfe490c3a2826b046e0a1a00fc02901d6036c064920101e6007c56182250aba2b1a00fc0f5003e032406280eb01b6480418d805b01d103e62758fd880b70a54326921104ca074c144856f0ebe207c2ea401f81d603d418d80db052a4804079867b0c9a032407485cb01f22b4400f805b278503d606d80eb052a4804079867b0192031408c80f90dc6032406288af15a222c40408baf1f0a59f419380f50ad615b4a6285af0c1a518a07cc0c90ade03e42ea847715b2447c41041198dc61934064813d0ade03e42ea88a911562ad44108827103a207c319883b0e22096c3af865b020616c42d7828b0c1e1834a31911281e703245708225021e15bc01940eb81b61b8c06480eb00520dc45678079254e1d9ca0a40eb83de03ac1558aaf262e0dc456440eb81b61b8c06480c509ca19e4155832b11864aac224885310a216d438888230206175420b8aa681b703cc09380c901d604a41ba80c500522b8458782250dce055c99496c32cfa043c06d82030a621e643ce87970d8e16b43f487110ebe040c144800310b2099416284b9025a2c4c58b8471094d03ce06480eb02520dd408c80eb02520d0436f83750192031425c812d01e62b6c56b8ad909ca230c2388853121a1c440ff81f5020904b614a80e90b9603dc2ef890109fa489421888b5069e0b044bc412985560e741c7801d09f103aea2180ea82332b7c112811881e70324112944b0aba2c22075c0c9018a03ac09381711d3212e45898b0f01e64804a9b88e509022c5c23884df23fd03ce0b88e9901e5049e0148b1c81d703240758adf044a0e1408cc55d161903ae34a8e990192031407580f39f5a0d048ad829509724e3c8c980f3028e0c6c31f95df089e4f3c0f68095041a084c18440f38b2218541d881812eb20eb42cf8483008a46a484c8ea7034503ae34a8e99052a0e1490095370972025456b8ad911ca34942758adb08e247fa064c0c9005212ac075837903f213c41c48291062a024c27040c9805212ac075837903f213c42118e9901920e247d6838d05560d32075c119288607e429d802909560c541c280f301d6144a08cc3930a260e641ba81f90a7603ce01484ab0cf60a5418a829101e613ac3b2823b2292215413285ad0b661e7c2658e0301ee510425c855281e70ebc075851301e61a5414881f909d61d9442987932eae0a5c0db8131092503ae07584eb03f103ae08c84b901e60a541d780eb052e4cd481d946d0b364c0c14e894081d711c40754119852203cc18a839f0c2207dc18b85530726045618d897681e70e1418a40eb85221b7c22183148133028c0f482ea80f30aac559406d8c62579a00ec345256212e425f8079055601b404c838d01d60b74199897911822af400e8e7508f903ae1a2806d01d6150c17640eb80523a641a292b1097201e4155806d01ae0e341768667201a5b84211840281af0b748c84099807a529c048cedb0bf101b61a282ab00f212fc958802902f601b4a5a803d24665b841c6960b04e203aa036c4bf068a4ac421282ab04c60196b7082e723e63862028c2a1054900be034853b15361bd456b4029805200bc35b862b0d6a1a0c028809127824ebca218171000e108c04c84bb067e01bc096803d00da074c0b585d300ca0ecc0a74099805205c426080e9005200bc35b862b0d6a1524a21803d02c242ba048c029005e150c35b402fa69600ba032c92f05650146014817107fd00be014944302e2001c004842300a204640e980e9005e05fc032829504da43ba028c02f0052001c211944302e201bc8f9864f00a2074c0bf806582e21904074829504da484478997b104fd0146004823102fd00be014830f000e108c004944302e200bc03791f301d219043278053034601447c89151082e169a028c42302e2074c4aa829504da0e5ca20868c805f00a400394430012108c08c830f01d200bc04c86a707ce0a541368330805f05c40b5831b052a09b41cb82a880530e6c0148295005e12fc25d80e908d614842e580f704da44244d9402f80520a54003842326961aac35680090d2a03a437585cb01ee09b42ef82a928820cc416382550bb200bc326805127b60b92028c0310c423c9c796909f00ca564c0e38fc4805f05ac3108090805300bc129839b000e) (ReplayFast.packedGroup 6 0x1c4436b8a9e8087016400a96db00620f0c064897100850166b6d803125620dd44838029056a016442683c300cf2cb402d8bc080b3209c40f882f00b24c5c41984ef165901665a48523018213bc94440318052019c4b8803080874c5c09c8522802b0004014803300d6005400e8043089a30ac15593171769010e00a801d083e00a4019800116ce016c643401580d60054021808f052a003490885cb005203540848f23015203b49eb81d300b212e4929846d1ba622e43278519035d02a606a894d0b4e3eb2047c01500d60282021c0e906ea010c00a8261052a0a3403580d5001a172c07b92110212013c31c863b2f6e119c02c92e9025a14ac2d38fdd1ed646ec7b9404f801a19d467784bf02cd010e14a80290002003420f8c5501020d242638797191e1d7c0219210802b01ac01480330002023c2b480a9002a107c5d78c54802b12e41ba803d052a00a406a804f05da02ec0768015053a172c16f81a909d24c2c06b40158cd602ec1c9803d05da16041ba8295001a180406c831f24220b4c16f80152462035a05dc03d05da0a541d082d1012a13ea027c03d01aa48cc05d8ee31e56013c3e940bb85b6035401e92330fbe00349e784b9005200cc25f866b1d8a00844248e490ad2000406a80bb211a075417a847b175e2f7205dc0d52cc233fc3e980c501f102a6047803d00d6035417880a92132456c8da81d3067a48cc25c8485232625ac8d440a9852a00a4019800d129a0e147778c552a6e05740aa80ef0aed023e0358075801a098a035c34100d60f04a21406b883e00a4019800118aa02041c28349098e1e5c647875f0572010e13282bd051100ee00686ba80632f545c58c4727220e2a012c19b084900360148e9904a6023c006806b01b6095c832865704aa182c129802509d23af403a803109fe3922012c06b1eea00a402180a904aa095c1298303004a0c6c17d80db0cca187c05d8d85097200ea05dc31b052a003403580db04ae419432b8f7506ea09546b68043124e4efc929854d000206a443f8f6b03321692054c00d00d6036c12b90650cae09546b68f75076a007415580a907320b6c4048927277e15342f380dc8153003403580db04ae419432b860b23c209546b6825309d2149c75e81db00ea0f6c1e790ba801b01ac129800d01aa3dac06a80bb00d602a472480cf00863f2c67f40a9819e03540358253001a02ec17b803d127e036c12a8d6d0152249c02b93091ed6533c7ab40a980d6094c05d80d505ee09549848d8509d202a2067c06b0176035417b803d04aa052205dc253011d0036035800d01aa023c79082f6815312ec001400d811e01ac00680d505ed003600682dd011e00a40358e991ee9023e14c808f00a34ac414a400d85d2023c02882ed04aa00f4014811f00d6010c7e5933d00d6149c8748d6d09d20034724405185d20bb412a802900d602a414a801d071a3dbc185805081534d2c03582ed04aa3af401e82990a4e13a427f806b1ada419406d8927277e0f2402b88ed07fa1c040ea8719045e046c21580bb099100c617b83d7096a00c2047c299052a0e34185406b80d6013414a829f04aa01ac021813724a603a2035c25325620354244806a810b3becb20841700a644cc13d956280d7095414a82991df63cd418d806b0086000c0c4832d010a0ec2035d4ad271e094c03582f1005e0a5414c825504ae0c0c18d82fb0086042c178802f03c6056458f80d51e6a02165ec84b9115901ae12a825704a60134191831b0606108c0f48cf705da04ac23040658b3a1514283404d8732108a018d0651c9243a40188618808703a403280d504aa23e4021842301b60214225804d08b2249a028c0d509d22464001404d807a03546b6906502961ed438288ed019d010e02185930abe116c0284043810a09541298065007a010c1cc830280870714042825504a6019401e88f9011e02a430a804d03d233dc06f831b06a603ac36785971a06133416080ed052a035499e806b134a04f4021908d230208f48be40eb807a0d4c54a86db0cce278206fc3990109023e042825504a6019406a88f9011e000c17384e8810b095412980d511f23bec7ba8f35015249b4211804b065a062403cc0ed0005019603c80d511f23dd417b80db062e021412b90650cae019414a82fb0636095425b81491ada5ec4493854d03ba21fc24f84550b4e3daa032c8f904ae09541da80d505ee036c832865723c23dd41cc806505e60ccc19082c30f063dac3a381ea80cb23e406a8f750732095c12a8d6d02920aac17b80db20ca195c6e889270a9a21fc03282c31ed5019647c808504ae0aac06a906504aa35b46e8892705ee036c30d83170cae0ed440c8785064a060c0328f7481bb21fc7b5408584ae095406a88f920ca036c18b8ebd09d2021427f807481b7094cb3f40d580523a62042cebd11f2422c17b81491c92170c2c740798152185493684232a4a01e4025803707320c6c2304079815249b4025825305e100be25e8422803f1b7c8ee400383f2032400180c500523a6406a801f04661b74017820908460874278935711d60e247d68275035a01a4484861110a23f843b082dd0a124142017c003003e08cc01480d50192031401781ef035a139433c97890c221a8442987c92b7a0002017c003003e08cc01480d501920d1c0a99033070a1e5c417958b00d1)))) (q (q (ReplayFast.packedGroup 6 0x16dc06480ed06ed00ee003825f007a15a400080d5005200cc8d094a718921704846837522d2562c3e94025801a4844003864d027a0354012803b230900c600085b30ad2001c326813d001a00c40209211004a00ea020c001000e06a40b28c4a807700342b48021242100c606a80ed067e1ac42448f9e804b005c17082e3067e001c32682ab027a0dd414e8265001a00a401980251c5600c414487630eba1d8438887870f36418c0ef8c15010219ec183810480630aac003864d027a02dc01881df018a003a018d5d1000e005c1ba829d0536099432684c1000e000437183b90f2a1e1c014803301aa003404b80310c2210f40fb4031992a4d4c6124025805200cc00380010dc60dd41c98093004a0ee43cc879710761d7c14481b30d610096019800103be2d3402d800e802f005c19f8021801a005413140178556035400b85a3002a0a04146802900420094001807d0b0a4b242bd402580523bbc964894c80430084103922b0e8653140a887531ebd008606a800d228a415200bc01500ea005c09794130845005e053829b002a01d409780070c9a09dc28f8017005236341774017802a0ca403a401584ba005400b802504d2066c1558020804b0a6c00b801504ba0ba41b38365128e0aac010804507010086003864d01aa003479185a303a615bc4bb82b0802f0054020825d0536001c326800d04ee147c01082e9002e251c73a8f2f05a5008600685290161005e00a825d0536001c326800d05d2181410a958500c2130200ac01507260aac020941d053a00341e88058802b0aac00a826f00cd005614d8ee9128e010467780070c9a27aa003c00d000e00c401d82950052008400b83a10682098c00a804704de0d6428680250cd1005601d8295000e00c41a084b91bba00340108263002a035425f84271cea419404f89271182104447d80491c91005e01d8295002e001c1a0803b052a0a6c018804b0a1e3ba410c80ed0042001c0068263009e39d44a4863f1369012e003802100760a54018800d008e0d04131804f2f6e01aa010c00700760a5401884b900a603b4025829d0cd60364aef8020809700ec0254053800e00ec2c08029052a00c41d080470097117c0744047822e09bc2b9404381aa413a01dc01d000d00c600380d5001a00c401d8f7504ba01048e180430336011c294864f00ba028400e82f901f6057a021c2e905e213741534041815602ba01dc031008a09a4003800d04ba044405282e905e24ac411385fd0cce0a54443847f1cea02548d64031800e005406a800d00764e3cbfb82950062010c1318259034619ac020857d0b020bc4b2092110226042c20986ed03c635ac8ce9093233e4c3a021c00702e2005406a800d052a00c413182590082160417882eb1df6012c29a82cf202215ea01dc0d5000e3dd401d8041807a5fdc12f829505d60a7430080d880630d04003402b801a096200dc0d51bba4efa003c01b067e00ac00d8007021900ae00d819502ea05cc109802b000e00c406a800d0586108c7ab8f9f1fb205ac24c8fb904c6096417682f1056e3be41578d8d06ba1b6a015c0ed003700c400a802b0052006c020807d061a0e141c5404195be0e1458e401b802a00ac19d801b00620a5414680d5001a438c02a804100a600f412f9099236a456c8898743245608fc12182f30aa2154c03e96c915bd010606a801b002a00ac0038569082a082a015c0290062001c00d829501d2172c07b81a308ca00ac09f81a3052a0354006828104b21314178903700963d042a08073020d00ae00d800700620a5400680e92422005406a825f050200ac09289a48057068c23280d50502028c14a800d2422172cbac96b706522f8491e83dc803703a40188295001a484400d922704de09942e580f700820dd402180c3000600a4111802a80870034908922704de172c07b8467008210e2015c393011d006e00d84c1096212bc015401b80620a5400bc00d002d004600695851bba271400d8d2906d9001e0188295051a0354006825d00860dd400380112f66109c049805f04ca0a7414d80e900520e841ac826f011e018c309864f00720b0c7cf8f731f1a3dac1208f56811f119c161843901860a24993834880bf010c0088427000e0dd4130803104ba0a5400a80d5001a4844832967f00520e8400f89270822392435c805f0bba002e005855301c60272008c007084600c40458261052a005406a800d0022023c90890651c9210440dc8926811f010c018808f000e010c0188066811f0a5414d808d13ad0046003804300620044033c0290741004614a800d0022005e90880e88023084412e829b06b22704a3f82ec800f03b4021803100ce00441c984272f6639d4130825d052a035403580072cfe0a74a0e83d0800f0a540068007003e484413b85170a1e147c88a958505a618b400b401f87e6487c15881070aa6007c04e406b801a0162033c04300620034a3e80630726016617c80e88087010c02c80ed022101660218591272d010e018825d052a03540068f231eea0a7414d8043005211942ef8059075203441494059811602344a3819b03763e1c174404384ba035400381451eea0034260958503e251443028e1d05d500c619c82ab2db600c410280bd01e207f410e80e1274e1c241a88971049d00c600a96db0062016402180670b6a21340708827281a) (q (ReplayFast.packedGroup 6 0x48c03d930f1d5a4f92013c01b001639241c6807b01d1009603a8017802e01bc12e801700361094958401784ba4fbc130802f002e0424958897100523a6425f84bb055607cc0128027080602ca013c1971f96009c05680b4802f00bc0768029052a023412a80e901ee484417e803f05d217f410a8016805f000cbd9826100523a6499e8109007249a43a1922b04aa006c4b892b1055609c41ba8399005e001c2e288491f960c744ad9127124d00be001810900523a640668e49049a149a013c4011f950096aeb808d0116095419a866f25de05dc36786d505ba01fc2008064802f0ba412a808b011a0a5403f8025002e217c3689030804b0a540b983df1ae223ea007c2ab001d00561a88708801f0a5400a8029001d008e1a180d5001a4bbc0b98b0525620dd416e817705b607ecb588ab70b8a006617b90650cae001a007c0d5001a009400c801d00f2003c011832f000e2acc0418bb725624bbc0b9856f03e60b6c16581fb2d622adc832400f804a006400380231566138c0418b93165e2edc25d80c10c66069c1be856f179e160c0e6821d0e664a2400781788047001c33d80030976160c3088027004606f2013c0070c22069c12284ef109e214c41d87332df2009c0e84025804a00740148bd509c6020c0178b930eb200ca017c01d067200340c18f2e804b006400e802503a2081411086dd01ce0314a3295190379009600380250b05009e205886708e5009636f80190cf618443c0951900470cac1aa8851164a208c2b785d48033006459095190049006629b81bf00522e7c00c8023172900660148b9f037e14dc1958019173100960148b9f0b0614dc5ca8225037e2e641c2855c8047377c5cc40218c9a151cadb401f934a5ec47e5401b80160a5200bc01705e1006636f8120802f5a7c1744015871a510a009c21d04360322008c02f05ed003e24781d68017001c326800f0016005c12f803d05e2042c29a855b098240dc0be8881116a03a2005c00f000e19340068ec500220444018801304be151c30e800d0556003c008811100623b14009825f05da001c326960f06ea4e3c01288b5249a005400589110daa35f425d84850bf205aa005c029000e1934752800a802b03547474013801a0aac0078011022200c4b078ec506ea4e3c01280d504c60cfc049801301ee26944ce800d04c60cfc19480070c9a17e403482bf0ade043a009c00f00220444b07938f004a0354006801324222694a7f82a88027003c0088111001a098c19f938f01aa00c42a280070c9a1ecc8e284c1005238ac137858a8023003c01b800d0556003c076842700620e4c762938f000e193406a82ed02463cbca51816b09ed003e007803d000e19342a382b704be03540088f7505d60a740098559002a21d41ee4015801a0b24ac2934304ed004e00780d500223dd414e829b04be00f417582f1000e1934006801512ee0d94009899313d5004e6a582ea8023001c326800f0a8e0aac130825f01aa00341ba8013116a59fc00c80110a7a0abc16682a9122200a46f2800a80230064155800f04be0354b3f803d000e19342a38261004a4f942e1801102d5006600788b504c2009406a923327ca377401385590b42103425d82a30391004e003864d001e151c774829b0026168410c4013800e193400785471dd20a6c0098993007a0adc12f977f002a0d8414e829b0432045c4a989bb0c95005600783f701d1004e003864d001e151c14e829b007a0adc130825f05da07846a3827700460b4c008846701d1003e0078019002a006c0098025000e15bc06a80e90042000c795841500fa072c75691be801f0094003801b0ade004c00c80150556035420b80cb001e072c0108e2f0005006e00980d5001a005c00c801500624a7400d82d505c2475c8a5801f0086127408d93c9261e3fbc763403185c60962010c33f229d004e00b801b05aa005c00d8013004a001c2b7864d05c60aac18b8375067e0ca400180210caa01a40148611018e034ca22819080430354296807d045612cc0f3401381aa452c155801b002e0b840218019002a3af419f80070c9a0b8c00f828d01aa0034260802900260e841a595210ef61dd43bc87730e361f8491a8747105652e49d5905904f235cc85c84a92159004e00b8019072648dc0098f0304ed007e06a920e8037008400cc00701aa003400c801b04c64194b3f947f01c9006e00b8025000e035412e9065003635b42b7802909760b8c034800305ee01f430881e48033009406a801904ba43a200cc00d24220094003864d01aa00648328e492cfe195c20882f7124e548c0148f6e8033006401280d5134a377400692110556001c32680290976007a00bc0d5002e3dd40128017006200ec08480748077035412e80848063005c06a938f1ee900961558025000e193409e8001051a00a4019803b00820e14831935f0f321b1cba68030807700a4019803b000e000437181df12ae312c04080e30b664774a2d87392816208441385a5017202fc39187e910761c44076922315a2015c022804702d2519c03683cd031d011e05f80b901aa0034ad485f71bae058c0c2818e808b035400690f1231a56a201dc00700021b8c06a800d0ad2097c02081df189616cc0e18821104e20ec3ea953b28de43748c68578804b001c326813d004a15a401d8041800e00040448eb52a36) (ReplayFast.packedGroup 5 0x1f413e867b034e0804034400b80ea15a400386dd01aa0eac2da802f00161744328881d029a1a5c00b400981aa0024133802a80130dec548807d1681001600d8009000e0354006800f25620e644b8801d00520064305803d05ba09640b38427094a00fc002884920ca0bd42608391055a099c98b819321f1002600d800701aa003400792b1073225c400e802909820e4400c803d05ce0b7470e825902ce00ec213947f007e00144248e490012149c832933d05ea0f2c15689230369006606a801904c2008200cc01b01aa003400792b1073225c40148263084e5ecc2528019007f006c791967f071a00fa011c28d0045001600281d480870a340f94041800a0a1201fc28d04e100ee1468272807300147674037800a3b4201ac005218900ce0028282805f0014846402b800a41aa012c0051dc900860028ee2803f00147b54017800a4302005c005219100261b480058042005c0158005004200241758ec505d9001606a8021004a005c002801b055625c401d8d6c800b0354017800500660084004800b004a00f41758ec50071002e0058033005e00140108009004a095c01e90eb05d61f7c93a8ec5018a00fa005c033005e00140108009001600f41758ec5007200d40178033000a002c01e87df24d21d0c9158017004200241758ec504ae010401f84411a1d002e0108009002e098c4d28037003d0016019802100120014012803d001500de2b288092aae0a7c81b810a801700dc1754005805e00140128257006a00f43ef92690e921eac3a187730066002418c800b00864c3c0228047240e0fe48ff404789225c2c17a90f2808b021c2489146808744f487387892399002e0109169230e3ccc8be4005805e00d40108009002e001401e82570fbe43ac93487430e9248ac3b987ab0082545c7588e8f2ae206ac00d93e50696002c01d4041a2d244f48df886921cd00fe7f08f731f723e346ad8f9f03163f0a002c0350042005c114933d134a49a467f87430e921d148b48e471f7246fc8eb87af0e0648ec02b96811dee53ac0a59593291e03fc07e854b030e16cc0029120807709cc00e854680733ab407440258042009201bc2e7006d00be010802e806f026421140338042005c004802b05d9009e03e81e480430ce400d400980424e3c0138021294e005c019800905ae0b6412983391d7a0a546d4828d0e8648ac00b85a30502081c8a24033804200bea538024804f0084a5382d500490086005802106720a52010c05105b60b74010804d0035008616a80250dd6009c0108cff0fa617e47e5813307f634b2010c0250dd6002c00380211c91009e0138017001a006c005838d01d2))) (q (ReplayFast.packedGroup 3 0x1a43088009007a0984012400981aa00341318111005a416c04f40058036001c06a800f262e00841308111006a007c2b785028007006c0078029000a01dc0048013004e000a009c01b005225c403b801304ce001c95883750b6a1b8c2b7804080272b3c03e851c8013006c0148005001e4ac41cc8971003a00240f2809b0286038400a81008013006c03b8007001a003c2da856f0012004c00b82610a8e00e401d803704ce0a3c45d851c802f03540068263084e5ecc2529064801316d417f8aa101c222f2002c01b001a003c958839912e200140388031003601c400392b106ea007403a85470076002400580010006) (q (ReplayFast.packedGroup 2 0xdd44b8801d0052001c00184bb0046000403b819101c2001404d814304ce03041a8875d00650016b628827103a1c4494992ad282a0c445a58c410c620634c0540018036007400792b112e2000c02184bb000e03540068399000201c401880750016529c03480910c220042000c01b000e007401480050002) (ReplayFast.packedGroup 0 0x1b0672006c00792b10732)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36440 : (runProg 6 (evenMask 217) (s36440,get4 s36440 0) p36440).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 53] [30] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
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
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6577 := (m.poolC false [34, 40] [30] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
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
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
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
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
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
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h54 h82 h84 h86 h88 h90 h100 h102 h104 h106 h108 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u110 := (R u112 (R u108 (R u104 Z2491 104) 108) 112)
  have u128 := (R u112 (R u108 (R u104 Z2497 104) 108) 112)
  have u80 := (R u112 (R u108 (R u104 Z2498 104) 108) 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s36440 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3746,(R Z7080 u54 54),(R u1 Z3 1)⟩,⟨(R u15 Z734 15),Z4745,(R Z7839 u110 110),(R u15 Z734 15)⟩,⟨Z1808,(R Z5624 u102 102),Z1808,Z1808⟩,⟨(R u113 Z2953 113),Z6414,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z163,(R Z4016 u102 102),(R Z7228 u82 82),Z163⟩,⟨(R u22 Z1093 22),(R Z4888 u106 106),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2130 u106 106),(R (R Z5755 u100 100) u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3151 127),(R Z6666 u54 54),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4330 u100 100),Z7424,(R Z374 u24 24)⟩,⟨Z1364,Z5030,Z1364,Z1364⟩,⟨(R u49 Z2511 49),Z5967,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3355,Z6815,Z3355,Z3355⟩⟩,⟨⟨Z562,(R Z4557 u100 100),(R (R Z7683 u54 54) u110 110),Z562⟩,⟨Z1510,(R Z5177 u106 106),Z1510,Z1510⟩,⟨(R u84 Z2688 84),Z6146,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3582,(R Z6942 u110 110),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3828,Z7127,(R u65 Z27 65)⟩,⟨(R u15 Z763 15),Z4802,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1875,(R (R Z5663 u100 100) u102 102),Z1875,Z1875⟩,⟨(R u90 Z2995 90),(R Z6486 u54 54),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z218,Z4064,(R (R Z7253 u82 82) u110 110),Z218⟩,⟨(R u88 Z1162 88),Z4920,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2211 u44 44),(R Z5780 u100 100),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3201 u54 54),Z6713,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u1 Z426 1),Z4426,Z7455,(R u1 Z426 1)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5090,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2535 113),(R Z6022 u54 54),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3433,Z6838,Z3433,Z3433⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4596 u102 102) u106 106),Z7709,(R Z612 u80 80)⟩,⟨(R Z1550 u86 86),(R Z5454 u100 100),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R Z2800 u102 102),(R Z6194 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3620,Z6981,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R Z7159 u110 110),(R u1 Z44 1)⟩,⟨(R Z939 u20 20),Z4838,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1942,Z5697,Z1942,Z1942⟩,⟨(R u127 Z3056 127),(R Z6555 u110 110),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u22 Z261 22),Z4104,(R (R (R Z7288 u54 54) u82 82) u110 110),(R u22 Z261 22)⟩,⟨(R Z1256 u26 26),Z4990,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u108 (R (R Z2292 u100 100) u106 106) 108),(R Z5802 u102 102),(R u108 (R (R Z2292 u100 100) u106 106) 108),(R u108 (R (R Z2292 u100 100) u106 106) 108)⟩,⟨(R u63 Z3237 63),Z6738,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z472,(R Z4478 u102 102),Z7602,Z472⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5128 u100 100),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u113 Z2573 113),Z6058,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3467,(R (R Z6879 u54 54) u110 110),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z660 79),(R Z4652 u106 106),Z7740,(R u79 Z660 79)⟩,⟨(R u88 Z1643 88),(R Z5479 u102 102),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u127 Z2841 127),(R Z6231 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3666,Z7006,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R Z7192 u82 82),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4861 u100 100) u106 106),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2010 104),(R Z5723 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z3096 u44 44),(R Z6594 u54 54),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z308 15),Z4160,(R Z7349 u110 110),(R u15 Z308 15)⟩,⟨(R u90 Z1326 90),Z5011,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2354,(R Z5850 u106 106),Z2354,Z2354⟩,⟨(R u63 Z3268 63),(R Z6761 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z512,Z4522,Z7644,Z512⟩,⟨Z1482,(R (R Z5150 u100 100) u106 106),Z1482,Z1482⟩,⟨(R u113 Z2634 113),Z6098,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3531,(R Z6907 u82 82),Z3531,Z3531⟩⟩,⟨⟨Z697,Z4704,Z7784,Z697⟩,⟨Z1734,Z5600,Z1734,Z1734⟩,⟨(R u104 Z2891 104),Z6302,(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3704,(R Z7036 u54 54),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3765,Z7108,(R u1 Z7 1)⟩,⟨(R u15 Z739 15),Z4750,(R (R Z7849 u54 54) u110 110),(R u15 Z739 15)⟩,⟨(R Z1812 u100 100),(R Z5635 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2961,Z6438,Z2961,Z2961⟩⟩,⟨⟨(R Z167 u20 20),Z4028,(R (R Z7234 u82 82) u110 110),(R Z167 u20 20)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u54 54),Z4901,(R (R (R u22 Z1100 22) u24 24) u54 54),(R (R (R u22 Z1100 22) u24 24) u54 54)⟩,⟨Z2135,(R (R Z5760 u100 100) u102 102),Z2135,Z2135⟩,⟨(R u127 Z3162 127),(R Z6691 u110 110),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4340,Z7431,(R (R Z379 u24 24) u40 40)⟩,⟨Z1381,(R Z5037 u106 106),Z1381,Z1381⟩,⟨(R u49 Z2518 49),Z5986,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3392,Z6820,Z3392,Z3392⟩⟩,⟨⟨Z579,(R (R Z4564 u100 100) u106 106),Z7688,Z579⟩,⟨(R u22 Z1520 22),Z5191,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2719 49),Z6158,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3591,Z6959,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,Z7134,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4807,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1893,(R Z5669 u100 100),Z1893,Z1893⟩,⟨(R u90 Z3006 90),Z6495,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z227 65),Z4077,(R Z7259 u82 82),(R u65 Z227 65)⟩,⟨Z1181,(R Z4957 u102 102),Z1181,Z1181⟩,⟨(R u108 Z2217 108),(R Z5788 u100 100),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3210,Z6718,Z3210,Z3210⟩⟩,⟨⟨(R u65 Z441 65),Z4440,(R Z7466 u54 54),(R u65 Z441 65)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R Z5095 u106 106),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u113 Z2540 113),Z6030,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3439,(R Z6844 u110 110),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z622 15),(R Z4610 u102 102),(R Z7721 u54 54),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5459,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6202 u82 82),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3637,(R Z6988 u110 110),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3873,(R Z7167 u110 110),(R u65 Z65 65)⟩,⟨(R u84 Z949 84),Z4847,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R Z1950 u40 40) u54 54),(R (R Z5708 u100 100) u102 102),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R u127 Z3063 127),(R Z6562 u54 54),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u22 Z267 22),Z4120,(R (R Z7292 u54 54) u82 82),(R u22 Z267 22)⟩,⟨(R u90 Z1262 90),Z4997,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2318,(R Z5810 u102 102),Z2318,Z2318⟩,⟨(R u63 Z3242 63),Z6745,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z482 u26 26),Z4490,(R Z7629 u110 110),(R Z482 u26 26)⟩,⟨(R u84 Z1440 84),Z5136,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2595 49),Z6067,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3495,(R Z6883 u54 54),Z3495,Z3495⟩⟩,⟨⟨Z677,(R Z4662 u106 106),(R Z7755 u110 110),Z677⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5491 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2850 127),Z6250,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3677,Z7013,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3978,(R Z7199 u82 82),(R u65 Z128 65)⟩,⟨Z1038,(R Z4867 u100 100),Z1038,Z1038⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5727,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨Z3101,Z6607,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z328 79),Z4170,Z7361,(R u79 Z328 79)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5015 u100 100),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2358,Z5879,Z2358,Z2358⟩,⟨Z3317,Z6769,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z519 15),(R Z4527 u106 106),(R Z7650 u54 54),(R u15 Z519 15)⟩,⟨Z1493,(R Z5156 u100 100),Z1493,Z1493⟩,⟨Z2647,Z6106,Z2647,Z2647⟩,⟨Z3538,(R Z6914 u82 82),Z3538,Z3538⟩⟩,⟨⟨Z714,Z4728,(R (R Z7792 u54 54) u110 110),Z714⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R Z5608 u100 100) u102 102),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u88 Z2898 88),Z6311,(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3719,(R Z7043 u82 82),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3774,Z7117,(R u65 Z19 65)⟩,⟨(R u79 Z749 79),Z4757,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1821,Z5651,Z1821,Z1821⟩,⟨Z2977,Z6454,Z2977,Z2977⟩⟩,⟨⟨(R Z189 u100 100),Z4040,(R Z7238 u82 82),(R Z189 u100 100)⟩,⟨(R Z1150 u24 24),Z4909,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2144,(R Z5767 u100 100),Z2144,Z2144⟩,⟨(R u127 Z3166 127),(R Z6698 u110 110),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u88 Z391 88),Z4352,Z7435,(R u88 Z391 88)⟩,⟨Z1390,Z5044,Z1390,Z1390⟩,⟨(R u113 Z2527 113),Z5995,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,(R Z6827 u54 54),Z3397,Z3397⟩⟩,⟨⟨(R Z590 u44 44),(R Z4580 u100 100),Z7694,(R Z590 u44 44)⟩,⟨Z1530,(R Z5436 u106 106),Z1530,Z1530⟩,⟨(R u113 Z2733 113),Z6166,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3598,Z6971,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,(R Z7141 u110 110),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4812,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,(R Z5674 u102 102),Z1911,Z1911⟩,⟨(R u63 Z3024 63),(R Z6526 u54 54),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4083 u100 100),(R Z7264 u82 82),(R u65 Z238 65)⟩,⟨(R u88 Z1217 88),Z4964,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R u108 Z2224 108),(R Z5793 u102 102),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3225 u128 128),Z6722,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u65 Z450 65),Z4458,(R Z7485 u110 110),(R u65 Z450 65)⟩,⟨Z1426,Z5115,Z1426,Z1426⟩,⟨(R u49 Z2545 49),Z6038,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3455,(R Z6852 u110 110),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z645 79),(R Z4620 u102 102),(R Z7730 u54 54),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5468 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 Z2811 63),(R (R Z6218 u82 82) u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3644,Z6992,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3877,Z7171,(R Z87 u82 82)⟩,⟨Z969,Z4851,Z969,Z969⟩,⟨(R Z1998 u40 40),(R Z5712 u100 100),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3075,Z6571,Z3075,Z3075⟩⟩,⟨⟨(R Z295 u102 102),Z4142,Z7297,(R Z295 u102 102)⟩,⟨(R u90 Z1268 90),(R Z5002 u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2340,(R Z5817 u106 106),Z2340,Z2340⟩,⟨(R u127 Z3254 127),(R Z6749 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z486,Z4506,Z7633,Z486⟩,⟨Z1468,Z5140,Z1468,Z1468⟩,⟨(R u49 Z2607 49),Z6079,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3503,Z6891,Z3503,Z3503⟩⟩,⟨⟨Z689,(R Z4670 u106 106),(R Z7763 u110 110),Z689⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5506,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2880 u40 40) u54 54),(R Z6278 u110 110),(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩,⟨Z3683,Z7024,Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z141,Z3998,(R Z7216 u82 82),Z141⟩,⟨(R Z1070 u86 86),(R Z4871 u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2084,(R Z5735 u106 106),Z2084,Z2084⟩,⟨(R u108 Z3113 108),(R Z6622 u54 54),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z341 79),Z4184,(R Z7395 u54 54),(R u79 Z341 79)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5021 u102 102),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2368,Z5943,Z2368,Z2368⟩,⟨Z3322,Z6781,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z543 79),Z4536,(R Z7658 u54 54),(R u79 Z543 79)⟩,⟨Z1497,(R Z5160 u102 102),Z1497,Z1497⟩,⟨(R Z2669 u20 20),Z6122,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3543,Z6921,Z3543,Z3543⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4736,(R Z7796 u54 54),(R (R Z721 u80 80) u110 110)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5614 u100 100),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u49 Z2920 49),Z6338,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3733,(R (R Z7051 u54 54) u82 82),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,Z7122,(R u65 Z23 65)⟩,⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z4761 u106 106),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨(R (R Z1840 u40 40) u44 44),Z5655,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R Z2989 u26 26),Z6470,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z201 1),Z4047,(R (R Z7246 u54 54) u82 82),(R u1 Z201 1)⟩,⟨(R u88 Z1156 88),Z4913,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2154,(R (R Z5772 u100 100) u106 106),Z2154,Z2154⟩,⟨Z3196,Z6706,Z3196,Z3196⟩⟩,⟨⟨Z406,Z4366,Z7444,Z406⟩,⟨Z1400,Z5054,Z1400,Z1400⟩,⟨(R u113 Z2531 113),(R Z6014 u110 110),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3417,Z6833,Z3417,Z3417⟩⟩,⟨⟨(R u108 Z601 108),(R Z4588 u100 100),Z7702,(R u108 Z601 108)⟩,⟨(R u90 Z1538 90),(R Z5445 u102 102),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2744 113),(R Z6182 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3616,Z6976,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,Z7146,(R u1 Z40 1)⟩,⟨Z917,(R Z4831 u106 106),Z917,Z917⟩,⟨(R Z1922 u102 102),(R Z5679 u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3045 127),Z6539,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u22 Z250 22),Z4092,(R Z7280 u82 82),(R u22 Z250 22)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4982 u102 102),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u112 (R u108 Z2274 108) 112),(R (R Z5797 u102 102) u106 106),(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u63 Z3232 63),(R Z6729 u54 54),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z460,Z4468,Z7588,Z460⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5120 u106 106),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u113 Z2568 113),Z6050,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3462,(R Z6870 u110 110),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z656 79),Z4638,Z7735,(R u79 Z656 79)⟩,⟨(R Z1628 u24 24),(R Z5473 u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2826 63),(R (R Z6225 u54 54) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3656,(R Z6999 u54 54),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,(R Z7185 u82 82),(R u1 Z100 1)⟩,⟨(R u84 Z1004 84),Z4857,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z2004 104),(R Z5717 u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z3089,(R Z6586 u110 110),Z3089,Z3089⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R Z4152 u100 100),Z7337,(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1318 90),Z5006,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R Z2344 u110 110) u111 111),Z5837,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u127 Z3261 127),(R Z6754 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u90 Z497 90),(R Z4515 u100 100),Z7640,(R u90 Z497 90)⟩,⟨Z1478,Z5145,Z1478,Z1478⟩,⟨(R u113 Z2623 113),Z6091,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3519,Z6900,Z3519,Z3519⟩⟩,⟨⟨Z693,Z4688,Z7767,Z693⟩,⟨Z1723,(R Z5591 u106 106),Z1723,Z1723⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6286 u54 54),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3697,(R (R Z7032 u54 54) u110 110),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z154,Z4006,(R Z7224 u82 82),Z154⟩,⟨Z1075,Z4878,Z1075,Z1075⟩,⟨Z2105,Z5751,Z2105,Z2105⟩,⟨(R u63 Z3127 63),(R Z6658 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z349,Z4320,Z7413,Z349⟩,⟨Z1349,(R Z5026 u102 102),Z1349,Z1349⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5959,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3327,Z6790,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z551 79),Z4550,(R Z7674 u110 110),(R u79 Z551 79)⟩,⟨Z1503,Z5166,Z1503,Z1503⟩,⟨(R Z2673 u20 20),Z6134,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3559,Z6935,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z728 15),(R Z4741 u100 100),(R Z7814 u110 110),(R u15 Z728 15)⟩,⟨Z1787,(R (R Z5618 u102 102) u106 106),Z1787,Z1787⟩,⟨(R u113 Z2943 113),Z6347,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3739,Z7067,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3749,Z7081,(R u1 Z4 1)⟩,⟨(R u15 Z735 15),Z4746,(R Z7840 u54 54),(R u15 Z735 15)⟩,⟨Z1809,(R Z5625 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2955 113),Z6418,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z164 u20 20),Z4018,(R Z7229 u82 82),(R Z164 u20 20)⟩,⟨(R (R u22 Z1097 22) u24 24),Z4889,(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R Z2131 u106 106),(R (R Z5756 u100 100) u102 102),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3152 127),(R Z6667 u54 54),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4332 u100 100),Z7426,(R (R Z376 u24 24) u40 40)⟩,⟨Z1366,Z5033,Z1366,Z1366⟩,⟨(R u49 Z2512 49),Z5970,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3357,(R Z6816 u54 54),Z3357,Z3357⟩⟩,⟨⟨Z565,(R Z4559 u100 100),(R Z7684 u110 110),Z565⟩,⟨(R u22 Z1514 22),Z5178,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u84 Z2691 84),Z6147,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3585,Z6943,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,Z7128,(R u65 Z28 65)⟩,⟨(R u15 Z764 15),(R Z4803 u100 100),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1879,(R Z5664 u100 100),Z1879,Z1879⟩,⟨(R u90 Z2998 90),(R Z6487 u54 54),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z221 65),Z4072,(R Z7254 u82 82),(R u65 Z221 65)⟩,⟨(R u88 Z1165 88),Z4953,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2212 u44 44),(R Z5781 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3202 u54 54),(R Z6714 u82 82),(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨(R u65 Z434 65),Z4428,Z7458,(R u65 Z434 65)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5091,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨(R u113 Z2536 113),(R Z6023 u54 54),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3434,Z6839,Z3434,Z3434⟩⟩,⟨⟨Z618,(R Z4600 u102 102),(R Z7710 u54 54),Z618⟩,⟨Z1553,(R Z5455 u102 102),Z1553,Z1553⟩,⟨(R Z2801 u86 86),(R Z6195 u82 82),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3632,Z6982,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,Z7160,(R u1 Z45 1)⟩,⟨(R Z940 u20 20),(R Z4839 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1945 u40 40) u54 54),Z5705,(R (R Z1945 u40 40) u54 54),(R (R Z1945 u40 40) u54 54)⟩,⟨(R u127 Z3057 127),Z6558,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z262,Z4112,(R (R Z7289 u82 82) u110 110),Z262⟩,⟨(R Z1257 u26 26),Z4991,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2295,(R Z5804 u102 102),Z2295,Z2295⟩,⟨(R u63 Z3238 63),Z6739,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z474,(R Z4480 u102 102),(R Z7603 u54 54),Z474⟩,⟨(R u84 Z1437 84),(R Z5129 u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u113 Z2575 113),Z6062,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3488,(R Z6880 u110 110),Z3488,Z3488⟩⟩,⟨⟨Z669,(R Z4654 u106 106),(R Z7744 u110 110),Z669⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5481 u106 106),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u127 Z2846 127),Z6234,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3670,(R Z7007 u54 54),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3934 u100 100),(R Z7193 u82 82),(R u65 Z118 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4863 u100 100),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u104 Z2013 104),(R Z5724 u102 102),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z3097 u44 44),(R Z6595 u54 54),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4162 u106 106),(R Z7351 u54 54),(R u15 Z309 15)⟩,⟨(R u90 Z1327 90),(R (R Z5012 u100 100) u102 102),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2355,(R Z5851 u106 106),Z2355,Z2355⟩,⟨(R u63 Z3269 63),(R (R Z6762 u54 54) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4524,Z7646,(R u15 Z513 15)⟩,⟨Z1483,(R Z5152 u100 100),Z1483,Z1483⟩,⟨(R u113 Z2635 113),Z6099,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3533,(R Z6909 u82 82),Z3533,Z3533⟩⟩,⟨⟨Z702,Z4706,(R Z7785 u54 54),Z702⟩,⟨Z1735,(R Z5601 u106 106),Z1735,Z1735⟩,⟨(R u88 Z2892 88),Z6306,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3706,(R Z7040 u82 82),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3767,Z7112,(R u1 Z8 1)⟩,⟨(R u15 Z741 15),Z4753,(R Z7850 u110 110),(R u15 Z741 15)⟩,⟨(R Z1813 u100 100),(R Z5636 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2965,Z6439,Z2965,Z2965⟩⟩,⟨⟨(R u84 Z175 84),Z4030,(R Z7235 u82 82),(R u84 Z175 84)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u54 54),Z4902,(R (R (R u22 Z1102 22) u24 24) u54 54),(R (R (R u22 Z1102 22) u24 24) u54 54)⟩,⟨Z2141,(R (R Z5761 u100 100) u106 106),Z2141,Z2141⟩,⟨(R u127 Z3163 127),(R (R Z6694 u54 54) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4342 u106 106),(R Z7432 u54 54),(R u88 Z382 88)⟩,⟨Z1387,(R Z5039 u106 106),Z1387,Z1387⟩,⟨(R u49 Z2524 49),Z5990,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3393,Z6823,Z3393,Z3393⟩⟩,⟨⟨Z582,(R Z4568 u100 100),Z7689,Z582⟩,⟨(R Z1523 u26 26),Z5192,(R Z1523 u26 26),(R Z1523 u26 26)⟩,⟨(R u113 Z2727 113),Z6159,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3594,Z6960,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3842,(R Z7135 u54 54),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4808,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1894,(R Z5670 u100 100),Z1894,Z1894⟩,⟨(R u90 Z3009 90),Z6498,(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z232 65),Z4079,(R (R Z7261 u82 82) u110 110),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z4958,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u108 Z2218 108),(R (R Z5789 u102 102) u106 106),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3212,Z6719,Z3212,Z3212⟩⟩,⟨⟨(R u65 Z446 65),(R Z4444 u106 106),Z7467,(R u65 Z446 65)⟩,⟨(R u90 Z1423 90),Z5099,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2541,Z6031,Z2541,Z2541⟩,⟨Z3451,(R Z6846 u54 54),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z630 15),(R Z4612 u102 102),(R Z7727 u110 110),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5464 u100 100) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2805 u86 86) u102 102),(R Z6203 u82 82),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3639,Z6989,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,(R (R Z7168 u54 54) u110 110),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),Z4848,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1977,(R Z5709 u100 100),Z1977,Z1977⟩,⟨Z3068,(R Z6563 u54 54),Z3068,Z3068⟩⟩,⟨⟨Z275,Z4130,Z7294,Z275⟩,⟨(R u90 Z1264 90),Z4999,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2319,(R Z5814 u102 102),Z2319,Z2319⟩,⟨(R u63 Z3244 63),(R Z6746 u54 54),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z483 u26 26),Z4492,(R Z7630 u54 54),(R Z483 u26 26)⟩,⟨Z1447,Z5137,Z1447,Z1447⟩,⟨(R u49 Z2596 49),Z6070,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3496,(R Z6884 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z682,(R Z4663 u106 106),Z7756,Z682⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5492 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2852 127),Z6254,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3679,(R Z7014 u54 54),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3980,(R (R Z7200 u54 54) u82 82),(R u65 Z129 65)⟩,⟨Z1049,(R Z4868 u102 102),Z1049,Z1049⟩,⟨(R u112 (R u104 Z2065 104) 112),Z5730,(R u112 (R u104 Z2065 104) 112),(R u112 (R u104 Z2065 104) 112)⟩,⟨(R u108 Z3105 108),(R Z6614 u110 110),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u79 Z331 79),Z4172,(R Z7368 u54 54),(R u79 Z331 79)⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5018 u100 100),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2365,Z5895,Z2365,Z2365⟩,⟨Z3318,Z6773,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z525 15),(R Z4528 u106 106),Z7651,(R u15 Z525 15)⟩,⟨Z1494,(R Z5157 u102 102),Z1494,Z1494⟩,⟨Z2652,Z6110,Z2652,Z2652⟩,⟨Z3539,(R (R Z6915 u54 54) u82 82),Z3539,Z3539⟩⟩,⟨⟨(R Z718 u80 80),Z4730,(R Z7793 u110 110),(R Z718 u80 80)⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R Z5609 u100 100),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6314,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3721,(R Z7047 u82 82),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,Z7118,(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R Z4758 u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1822,Z5652,Z1822,Z1822⟩,⟨Z2986,Z6455,Z2986,Z2986⟩⟩,⟨⟨Z194,Z4044,(R Z7239 u82 82),Z194⟩,⟨(R Z1151 u24 24),Z4910,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2145,(R (R Z5768 u100 100) u106 106),Z2145,Z2145⟩,⟨Z3175,(R Z6699 u110 110),Z3175,Z3175⟩⟩,⟨⟨(R u104 Z392 104),Z4358,(R Z7440 u110 110),(R u104 Z392 104)⟩,⟨Z1392,Z5046,Z1392,Z1392⟩,⟨(R u113 Z2528 113),Z5999,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3399,Z6829,Z3399,Z3399⟩⟩,⟨⟨Z593,(R Z4584 u100 100),(R Z7695 u54 54),Z593⟩,⟨(R u90 Z1532 90),Z5442,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2738 113),(R Z6170 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3613,Z6972,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3849,Z7142,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4827,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1918 u102 102),(R Z5675 u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z3025 63),(R Z6527 u54 54),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4084 u100 100),(R (R Z7268 u82 82) u110 110),(R u65 Z239 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z4965,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u108 Z2225 108),(R Z5794 u102 102),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R (R Z3226 u110 110) u128 128),Z6725,(R (R Z3226 u110 110) u128 128),(R (R Z3226 u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),Z4460,(R Z7486 u54 54),(R u65 Z452 65)⟩,⟨Z1427,Z5116,Z1427,Z1427⟩,⟨(R u49 Z2549 49),Z6039,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3456,(R Z6854 u54 54),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z646 79),(R Z4624 u106 106),Z7731,(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5470 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2814 63),(R (R Z6219 u82 82) u110 110),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3649,Z6995,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z3878,(R Z7172 u54 54),Z88⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4852 u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1999 u40 40),(R Z5714 u100 100),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3080,Z6577,Z3080,Z3080⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4144,Z7298,(R (R Z296 u86 86) u102 102)⟩,⟨Z1287,(R Z5003 u102 102),Z1287,Z1287⟩,⟨Z2341,(R Z5818 u106 106),Z2341,Z2341⟩,⟨(R u127 Z3256 127),(R Z6751 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4510,Z7635,(R u90 Z488 90)⟩,⟨Z1469,(R Z5141 u106 106),Z1469,Z1469⟩,⟨(R u49 Z2610 49),(R Z6086 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3505,Z6895,Z3505,Z3505⟩⟩,⟨⟨Z690,(R Z4672 u106 106),(R (R Z7764 u54 54) u110 110),Z690⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5507,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2881 u24 24) u54 54),Z6282,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,⟨Z3684,(R Z7025 u54 54),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z146,Z4000,(R Z7217 u82 82),Z146⟩,⟨(R Z1071 u86 86),(R Z4873 u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2086,(R Z5736 u106 106),Z2086,Z2086⟩,⟨(R u108 Z3117 108),(R Z6623 u54 54),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z343 79),Z4186,(R Z7397 u54 54),(R u79 Z343 79)⟩,⟨Z1341,(R (R Z5022 u102 102) u106 106),Z1341,Z1341⟩,⟨(R Z2369 u48 48),Z5954,(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨Z3323,Z6782,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z544 79),Z4542,Z7661,(R u79 Z544 79)⟩,⟨Z1499,(R Z5162 u102 102),Z1499,Z1499⟩,⟨(R Z2670 u20 20),Z6126,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3553,(R Z6930 u54 54),Z3553,Z3553⟩⟩,⟨⟨(R (R Z723 u80 80) u110 110),Z4738,(R Z7804 u110 110),(R (R Z723 u80 80) u110 110)⟩,⟨Z1765,(R Z5615 u100 100),Z1765,Z1765⟩,⟨(R u49 Z2921 49),(R Z6342 u54 54),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3735,(R Z7052 u82 82),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R Z7124 u110 110),(R u65 Z24 65)⟩,⟨(R u15 Z759 15),Z4766,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1871,(R Z5656 u106 106),Z1871,Z1871⟩,⟨(R Z2990 u26 26),(R Z6478 u110 110),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z206 1),Z4048,(R Z7248 u82 82),(R u1 Z206 1)⟩,⟨(R u88 Z1158 88),(R Z4914 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2155,(R (R Z5773 u100 100) u106 106),Z2155,Z2155⟩,⟨(R Z3198 u54 54),Z6707,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u1 Z414 1),Z4368,Z7450,(R u1 Z414 1)⟩,⟨Z1401,Z5055,Z1401,Z1401⟩,⟨(R u113 Z2532 113),(R Z6015 u110 110),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3418,(R Z6835 u110 110),Z3418,Z3418⟩⟩,⟨⟨(R u108 Z606 108),(R Z4590 u102 102),(R Z7703 u54 54),(R u108 Z606 108)⟩,⟨(R u90 Z1539 90),(R Z5447 u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2745 113),(R Z6183 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3617,(R Z6978 u110 110),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R Z7148 u110 110),(R u1 Z41 1)⟩,⟨Z934,Z4835,Z934,Z934⟩,⟨Z1929,(R Z5690 u106 106),Z1929,Z1929⟩,⟨(R u127 Z3049 127),Z6546,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u22 Z255 22),(R Z4096 u106 106),(R (R Z7281 u54 54) u82 82),(R u22 Z255 22)⟩,⟨Z1235,Z4983,Z1235,Z1235⟩,⟨(R u112 (R u108 Z2275 108) 112),(R (R Z5799 u102 102) u106 106),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u63 Z3233 63),Z6730,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z463,Z4470,Z7594,Z463⟩,⟨(R u90 Z1432 90),Z5124,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2569 113),Z6051,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3463,(R Z6872 u54 54),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z657 79),Z4640,(R Z7737 u110 110),(R u79 Z657 79)⟩,⟨Z1629,(R (R Z5474 u102 102) u106 106),Z1629,Z1629⟩,⟨(R u127 Z2834 127),(R (R Z6226 u54 54) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3661,Z7000,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R (R Z7186 u54 54) u82 82),(R u1 Z104 1)⟩,⟨(R u84 Z1006 84),Z4858,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 Z2006 104),(R (R Z5718 u102 102) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3092 u44 44),(R Z6587 u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z300,(R Z4154 u102 102),(R Z7339 u110 110),Z300⟩,⟨(R u90 Z1320 90),Z5007,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z5840 u106 106),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R (R u127 (R Z3263 u111 111) 127) u128 128),(R Z6755 u82 82),(R (R u127 (R Z3263 u111 111) 127) u128 128),(R (R u127 (R Z3263 u111 111) 127) u128 128)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4516 u100 100),(R Z7641 u54 54),(R u90 Z499 90)⟩,⟨Z1479,Z5146,Z1479,Z1479⟩,⟨(R u113 Z2624 113),(R Z6093 u54 54),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3521,(R Z6904 u82 82),Z3521,Z3521⟩⟩,⟨⟨Z694,Z4692,(R Z7768 u54 54),Z694⟩,⟨Z1726,Z5595,Z1726,Z1726⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),(R Z6287 u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩,⟨Z3699,(R Z7033 u110 110),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z156,Z4008,(R (R Z7225 u54 54) u82 82),Z156⟩,⟨(R u22 Z1081 22),Z4882,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2107,Z5752,Z2107,Z2107⟩,⟨(R u63 Z3128 63),(R Z6659 u110 110),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z353,Z4322,Z7414,Z353⟩,⟨Z1355,(R Z5027 u102 102),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5962 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3328,(R Z6791 u54 54),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z555 79),Z4552,Z7675,(R u79 Z555 79)⟩,⟨Z1504,(R Z5173 u106 106),Z1504,Z1504⟩,⟨(R u84 Z2680 84),Z6135,(R u84 Z2680 84),(R u84 Z2680 84)⟩,⟨Z3560,Z6936,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z730 15),(R Z4742 u102 102),(R Z7815 u54 54),(R u15 Z730 15)⟩,⟨Z1788,(R Z5619 u102 102),Z1788,Z1788⟩,⟨(R u113 Z2946 113),Z6406,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3741,Z7070,Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z7106,(R u1 Z5 1)⟩,⟨(R u15 Z737 15),Z4748,Z7841,(R u15 Z737 15)⟩,⟨Z1810,Z5630,Z1810,Z1810⟩,⟨(R u113 Z2956 113),(R Z6434 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z165 u20 20),Z4020,(R Z7230 u82 82),(R Z165 u20 20)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u54 54),Z4893,(R (R (R u22 Z1098 22) u24 24) u54 54),(R (R (R u22 Z1098 22) u24 24) u54 54)⟩,⟨(R Z2133 u106 106),(R (R Z5758 u100 100) u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3153 127),Z6670,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4334 u102 102),Z7428,(R (R Z377 u24 24) u40 40)⟩,⟨Z1367,Z5034,Z1367,Z1367⟩,⟨(R u49 Z2514 49),Z5978,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3359,Z6817,Z3359,Z3359⟩⟩,⟨⟨Z567,(R Z4560 u100 100),(R Z7685 u54 54),Z567⟩,⟨(R u22 Z1515 22),Z5186,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R Z2694 u100 100),(R Z6154 u110 110),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3587,(R Z6944 u54 54),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,Z7131,(R u65 Z29 65)⟩,⟨(R u15 Z766 15),(R Z4804 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1881,(R (R Z5665 u100 100) u106 106),Z1881,Z1881⟩,⟨Z3002,Z6490,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z225 65),Z4074,(R (R Z7255 u54 54) u82 82),(R u65 Z225 65)⟩,⟨Z1167,Z4955,Z1167,Z1167⟩,⟨(R Z2214 u44 44),(R Z5786 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3203 u54 54),Z6715,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4432 u100 100),(R Z7459 u54 54),(R u65 Z437 65)⟩,⟨(R (R Z1420 u20 20) u26 26),(R Z5092 u100 100),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u113 Z2537 113),Z6026,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3436,Z6840,Z3436,Z3436⟩⟩,⟨⟨(R u15 Z620 15),(R Z4602 u102 102),(R Z7719 u110 110),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5456,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6198 u82 82),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3633,Z6984,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R Z7161 u54 54),(R u65 Z62 65)⟩,⟨(R Z941 u20 20),(R Z4842 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1947 u40 40) u54 54),Z5706,(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R u127 Z3061 127),Z6559,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u22 Z263 22),Z4116,(R (R Z7290 u54 54) u82 82),(R u22 Z263 22)⟩,⟨(R Z1259 u26 26),(R Z4993 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2300,(R Z5805 u102 102),Z2300,Z2300⟩,⟨(R u63 Z3239 63),Z6742,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z480 u26 26),Z4484,Z7604,(R Z480 u26 26)⟩,⟨(R u84 Z1438 84),(R Z5131 u106 106),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2593 u82 82),Z6063,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3489,(R Z6881 u54 54),Z3489,Z3489⟩⟩,⟨⟨Z671,(R Z4656 u106 106),Z7745,Z671⟩,⟨Z1659,(R Z5488 u106 106),Z1659,Z1659⟩,⟨(R u127 Z2847 127),Z6242,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3672,Z7008,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3971,(R Z7196 u82 82),(R u65 Z126 65)⟩,⟨Z1023,(R Z4865 u100 100),Z1023,Z1023⟩,⟨Z2015,(R Z5725 u106 106),Z2015,Z2015⟩,⟨Z3099,Z6598,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z314 15),(R Z4164 u106 106),Z7356,(R u15 Z314 15)⟩,⟨(R u90 Z1330 90),(R Z5013 u100 100),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2356,(R Z5852 u106 106),Z2356,Z2356⟩,⟨(R u63 Z3271 63),(R Z6763 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4525 u106 106),(R Z7648 u110 110),(R u15 Z517 15)⟩,⟨Z1490,(R Z5154 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2636 113),(R Z6102 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3534,(R Z6911 u82 82),Z3534,Z3534⟩⟩,⟨⟨Z703,Z4708,Z7786,Z703⟩,⟨Z1736,Z5605,Z1736,Z1736⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6307,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3716,(R Z7041 u82 82),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3771,(R Z7114 u110 110),(R u1 Z9 1)⟩,⟨(R u79 Z747 79),Z4755,(R (R Z7851 u54 54) u110 110),(R u79 Z747 79)⟩,⟨(R Z1814 u100 100),(R Z5637 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2966,(R Z6442 u54 54),Z2966,Z2966⟩⟩,⟨⟨(R u84 Z181 84),Z4032,(R (R Z7236 u54 54) u82 82),(R u84 Z181 84)⟩,⟨Z1129,Z4903,Z1129,Z1129⟩,⟨Z2142,(R Z5762 u100 100),Z2142,Z2142⟩,⟨(R u127 Z3164 127),(R (R Z6695 u54 54) u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4344 u106 106),Z7433,(R u104 Z386 104)⟩,⟨Z1388,(R Z5040 u106 106),Z1388,Z1388⟩,⟨(R u113 Z2525 113),Z5991,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3394,(R Z6825 u110 110),Z3394,Z3394⟩⟩,⟨⟨(R Z587 u44 44),(R Z4572 u100 100),Z7691,(R Z587 u44 44)⟩,⟨(R u90 Z1527 90),Z5432,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2731 113),(R Z6162 u54 54),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3595,(R Z6969 u54 54),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3843,Z7136,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4810,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1896,(R Z5671 u100 100),Z1896,Z1896⟩,⟨(R Z3012 u106 106),Z6502,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z233 65),Z4080,(R Z7262 u82 82),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z4959 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u108 Z2219 108),(R Z5790 u102 102),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3221,Z6720,Z3221,Z3221⟩⟩,⟨⟨(R u65 Z447 65),Z4448,(R Z7477 u54 54),(R u65 Z447 65)⟩,⟨(R u90 Z1424 90),Z5100,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2543 49),(R Z6034 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3452,Z6847,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z632 15),(R Z4616 u102 102),(R (R Z7728 u54 54) u110 110),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5465 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2806,(R Z6210 u82 82),Z2806,Z2806⟩,⟨Z3641,(R Z6990 u54 54),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R Z7169 u110 110),(R u65 Z68 65)⟩,⟨(R u84 Z951 84),(R Z4849 u100 100),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1989,(R (R Z5710 u100 100) u106 106),Z1989,Z1989⟩,⟨Z3071,Z6566,Z3071,Z3071⟩⟩,⟨⟨Z284,Z4132,Z7295,Z284⟩,⟨(R u90 Z1265 90),Z5000,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2338,(R Z5815 u102 102),Z2338,Z2338⟩,⟨(R u63 Z3247 63),Z6747,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4496,Z7631,(R Z484 u26 26)⟩,⟨Z1452,(R Z5138 u100 100),Z1452,Z1452⟩,⟨(R u49 Z2597 49),Z6071,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3498,Z6889,Z3498,Z3498⟩⟩,⟨⟨Z683,(R Z4664 u106 106),(R Z7757 u54 54),Z683⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5493 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2855,Z6255,Z2855,Z2855⟩,⟨Z3680,Z7015,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3990,(R Z7201 u82 82),(R u65 Z130 65)⟩,⟨Z1063,(R (R Z4869 u102 102) u106 106),Z1063,Z1063⟩,⟨(R u112 (R u104 Z2076 104) 112),Z5731,(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u108 Z3107 108),(R Z6615 u110 110),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z335 79),Z4178,(R Z7386 u54 54),(R u79 Z335 79)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5019 u100 100),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2366,Z5915,Z2366,Z2366⟩,⟨Z3319,Z6778,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z531 15),Z4532,Z7654,(R u15 Z531 15)⟩,⟨Z1495,(R (R Z5158 u102 102) u106 106),Z1495,Z1495⟩,⟨Z2658,Z6118,Z2658,Z2658⟩,⟨Z3540,(R Z6916 u82 82),Z3540,Z3540⟩⟩,⟨⟨(R (R Z719 u80 80) u110 110),Z4732,(R Z7794 u54 54),(R (R Z719 u80 80) u110 110)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5610 u100 100) u106 106),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6326,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,⟨Z3722,(R (R Z7049 u82 82) u110 110),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,Z7119,(R u65 Z21 65)⟩,⟨(R u79 Z752 79),(R Z4759 u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1828,(R Z5653 u100 100),Z1828,Z1828⟩,⟨(R Z2987 u26 26),Z6458,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z199 1),Z4045,(R (R Z7244 u82 82) u110 110),(R u1 Z199 1)⟩,⟨(R Z1153 u24 24),(R Z4911 u100 100),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2146,(R (R Z5769 u100 100) u106 106),Z2146,Z2146⟩,⟨Z3177,(R Z6702 u54 54),Z3177,Z3177⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4360,Z7441,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1393,Z5048,Z1393,Z1393⟩,⟨(R u113 Z2529 113),Z6006,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3412,Z6830,Z3412,Z3412⟩⟩,⟨⟨(R u108 Z595 108),(R Z4585 u100 100),Z7696,(R u108 Z595 108)⟩,⟨(R u90 Z1533 90),Z5443,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2739 113),(R Z6171 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3614,Z6973,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R Z7143 u54 54),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4828 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1919 u102 102),(R Z5677 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z3035 63),Z6534,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z244,(R Z4086 u102 102),(R (R Z7270 u54 54) u82 82),Z244⟩,⟨(R u88 (R u84 Z1226 84) 88),Z4980,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2235,(R Z5795 u102 102),Z2235,Z2235⟩,⟨(R (R Z3227 u110 110) u128 128),(R Z6727 u110 110),(R (R Z3227 u110 110) u128 128),(R (R Z3227 u110 110) u128 128)⟩⟩,⟨⟨Z455,Z4464,(R Z7488 u54 54),Z455⟩,⟨(R u84 Z1428 84),(R Z5117 u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u49 Z2550 49),Z6042,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3458,Z6855,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z647 79),Z4628,(R Z7732 u54 54),(R u79 Z647 79)⟩,⟨Z1606,(R Z5471 u100 100),Z1606,Z1606⟩,⟨(R u63 Z2815 63),(R Z6222 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3651,(R Z6997 u110 110),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R Z7177 u82 82),(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4854,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2001 u40 40),(R Z5715 u100 100),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3082,Z6578,Z3082,Z3082⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4146,(R Z7305 u54 54),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1315 90),Z5004,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5820 u106 106),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u127 Z3257 127),(R Z6752 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4512,Z7637,(R u90 Z491 90)⟩,⟨Z1470,Z5142,Z1470,Z1470⟩,⟨(R u113 Z2621 113),(R Z6087 u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3506,(R Z6897 u110 110),Z3506,Z3506⟩⟩,⟨⟨Z691,Z4676,(R Z7765 u110 110),Z691⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5508,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),Z6283,(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩,⟨Z3686,Z7026,Z3686,Z3686⟩⟩⟩,⟨⟨⟨Z150,Z4002,(R Z7218 u82 82),Z150⟩,⟨(R Z1072 u86 86),(R Z4874 u102 102),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2087,(R Z5737 u106 106),Z2087,Z2087⟩,⟨(R Z3119 u128 128),Z6626,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u79 Z344 79),Z4188,Z7411,(R u79 Z344 79)⟩,⟨Z1343,(R Z5023 u102 102),Z1343,Z1343⟩,⟨(R Z2370 u48 48),Z5955,(R Z2370 u48 48),(R Z2370 u48 48)⟩,⟨Z3324,Z6783,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z545 79),Z4544,(R Z7663 u110 110),(R u79 Z545 79)⟩,⟨Z1500,(R Z5163 u102 102),Z1500,Z1500⟩,⟨(R Z2671 u20 20),Z6130,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3555,Z6933,Z3555,Z3555⟩⟩,⟨⟨(R u15 Z726 15),Z4739,(R Z7812 u110 110),(R u15 Z726 15)⟩,⟨Z1770,(R Z5616 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2932 49),(R Z6343 u54 54),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3737,Z7058,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,Z7125,(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z4767,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1873,Z5660,Z1873,Z1873⟩,⟨(R Z2991 u26 26),Z6482,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z207 1),Z4052,(R Z7249 u82 82),(R u1 Z207 1)⟩,⟨(R u88 Z1159 88),Z4918,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2156,(R Z5776 u100 100),Z2156,Z2156⟩,⟨(R Z3199 u54 54),(R Z6710 u54 54),(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u1 Z415 1),Z4422,(R Z7451 u54 54),(R u1 Z415 1)⟩,⟨Z1404,Z5056,Z1404,Z1404⟩,⟨(R u113 Z2533 113),Z6018,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3420,Z6836,Z3420,Z3420⟩⟩,⟨⟨(R u108 Z607 108),(R Z4592 u102 102),Z7704,(R u108 Z607 108)⟩,⟨Z1542,Z5451,Z1542,Z1542⟩,⟨Z2750,(R Z6186 u82 82),Z2750,Z2750⟩,⟨Z3618,Z6979,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R Z7150 u54 54),(R u1 Z42 1)⟩,⟨Z935,Z4836,Z935,Z935⟩,⟨Z1931,(R Z5691 u106 106),Z1931,Z1931⟩,⟨(R u127 Z3050 127),Z6547,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z256,Z4098,(R Z7282 u82 82),Z256⟩,⟨Z1247,(R Z4984 u106 106),Z1247,Z1247⟩,⟨(R u108 Z2278 108),(R (R Z5800 u102 102) u106 106),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u63 Z3234 63),(R Z6731 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z466,Z4472,(R Z7595 u54 54),Z466⟩,⟨(R u90 Z1433 90),Z5125,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2570 113),Z6054,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3464,Z6873,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z658 79),Z4644,Z7738,(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),(R Z5475 u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u127 Z2837 127),(R (R Z6227 u54 54) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3663,Z7003,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R Z7190 u82 82),(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4859 u100 100) u102 102),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2007 104),(R Z5719 u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3094 u44 44),Z6590,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4156 u102 102),(R Z7341 u54 54),(R u15 Z302 15)⟩,⟨(R u90 Z1321 90),Z5009,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2347 u111 111),(R Z5844 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u63 Z3265 63),(R Z6758 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4518 u102 102),Z7642,(R u90 Z502 90)⟩,⟨Z1480,(R (R Z5148 u100 100) u102 102),Z1480,Z1480⟩,⟨(R u113 Z2632 113),(R Z6094 u54 54),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3527,(R Z6905 u82 82),Z3527,Z3527⟩⟩,⟨⟨Z695,Z4698,Z7770,Z695⟩,⟨Z1727,(R Z5598 u100 100),Z1727,Z1727⟩,⟨Z2886,Z6290,Z2886,Z2886⟩,⟨Z3701,(R Z7034 u54 54),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z159,(R Z4012 u100 100),(R Z7226 u82 82),Z159⟩,⟨(R u22 Z1082 22),(R Z4886 u106 106),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2108,(R (R Z5753 u100 100) u102 102),Z2108,Z2108⟩,⟨(R u63 Z3139 63),Z6662,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z354,Z4324,Z7422,Z354⟩,⟨Z1356,(R Z5028 u102 102),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5963 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3351,Z6808,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4554 u100 100) u102 102),(R Z7676 u54 54),(R u79 Z556 79)⟩,⟨(R u22 Z1508 22),(R Z5175 u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u84 Z2682 84),Z6138,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3572,Z6938,Z3572,Z3572⟩⟩,⟨⟨(R u15 Z731 15),Z4743,(R Z7837 u110 110),(R u15 Z731 15)⟩,⟨Z1789,(R Z5622 u102 102),Z1789,Z1789⟩,⟨(R u113 Z2947 113),Z6410,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3742,Z7072,Z3742,Z3742⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3763,Z7107,(R u1 Z6 1)⟩,⟨(R u15 Z738 15),Z4749,(R Z7842 u54 54),(R u15 Z738 15)⟩,⟨Z1811,(R Z5632 u106 106),Z1811,Z1811⟩,⟨(R u113 Z2958 113),(R Z6435 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4024 u106 106),(R Z7232 u82 82),(R Z166 u20 20)⟩,⟨(R (R (R u22 Z1099 22) u24 24) u54 54),Z4897,(R (R (R u22 Z1099 22) u24 24) u54 54),(R (R (R u22 Z1099 22) u24 24) u54 54)⟩,⟨(R Z2134 u106 106),(R (R Z5759 u100 100) u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3154 127),(R Z6690 u110 110),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4336 u102 102),(R Z7430 u110 110),(R (R Z378 u24 24) u40 40)⟩,⟨Z1375,Z5035,Z1375,Z1375⟩,⟨(R u49 Z2515 49),Z5982,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3366,Z6819,Z3366,Z3366⟩⟩,⟨⟨Z573,(R (R Z4562 u100 100) u106 106),(R Z7687 u54 54),Z573⟩,⟨Z1516,Z5190,Z1516,Z1516⟩,⟨Z2700,(R Z6155 u110 110),Z2700,Z2700⟩,⟨Z3589,Z6945,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3831,(R Z7133 u110 110),(R u65 Z30 65)⟩,⟨Z811,(R Z4806 u106 106),Z811,Z811⟩,⟨Z1892,(R Z5667 u100 100),Z1892,Z1892⟩,⟨(R u90 Z3004 90),Z6494,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z226 65),Z4076,(R Z7256 u82 82),(R u65 Z226 65)⟩,⟨Z1168,(R Z4956 u100 100),Z1168,Z1168⟩,⟨Z2215,(R Z5787 u100 100),Z2215,Z2215⟩,⟨Z3208,Z6716,Z3208,Z3208⟩⟩,⟨⟨(R u65 Z440 65),(R Z4436 u102 102),Z7460,(R u65 Z440 65)⟩,⟨(R u90 Z1421 90),(R Z5093 u102 102),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2538 113),Z6027,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3437,Z6842,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z621 15),(R Z4604 u102 102),Z7720,(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5457 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6199 u82 82),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3635,Z6986,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,Z7162,(R u65 Z63 65)⟩,⟨(R u84 Z948 84),Z4846,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1948 u40 40) u54 54),Z5707,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u127 Z3062 127),(R Z6561 u54 54),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u22 Z266 22),Z4118,(R Z7291 u82 82),(R u22 Z266 22)⟩,⟨(R Z1260 u26 26),(R Z4995 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2303,(R Z5806 u102 102),Z2303,Z2303⟩,⟨(R u63 Z3241 63),(R Z6744 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z481,(R Z4486 u106 106),(R Z7621 u54 54),Z481⟩,⟨Z1439,Z5135,Z1439,Z1439⟩,⟨Z2594,Z6066,Z2594,Z2594⟩,⟨Z3493,Z6882,Z3493,Z3493⟩⟩,⟨⟨Z676,(R Z4661 u106 106),(R Z7746 u54 54),Z676⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5489 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u127 Z2849 127),Z6246,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3675,Z7010,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,(R (R Z7198 u82 82) u110 110),(R u65 Z127 65)⟩,⟨(R u22 Z1025 22),(R Z4866 u100 100),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2029 u111 111),Z5726,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u108 Z3100 108),Z6599,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z320 15),Z4168,(R Z7360 u54 54),(R u15 Z320 15)⟩,⟨(R u90 Z1333 90),(R (R Z5014 u100 100) u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2357,Z5872,Z2357,Z2357⟩,⟨(R u63 Z3273 63),Z6764,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4526 u106 106),Z7649,(R u15 Z518 15)⟩,⟨Z1491,(R Z5155 u100 100),Z1491,Z1491⟩,⟨Z2645,(R Z6103 u82 82),Z2645,Z2645⟩,⟨Z3536,(R (R Z6913 u82 82) u110 110),Z3536,Z3536⟩⟩,⟨⟨Z705,Z4726,(R Z7791 u110 110),Z705⟩,⟨Z1737,Z5607,Z1737,Z1737⟩,⟨(R u104 Z2897 104),Z6310,(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3718,(R Z7042 u82 82),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3773,(R Z7116 u54 54),(R u1 Z18 1)⟩,⟨(R u79 Z748 79),Z4756,(R Z7852 u54 54),(R u79 Z748 79)⟩,⟨(R Z1815 u100 100),Z5650,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2976,Z6451,Z2976,Z2976⟩⟩,⟨⟨(R u84 Z184 84),Z4038,(R Z7237 u82 82),(R u84 Z184 84)⟩,⟨Z1141,Z4908,Z1141,Z1141⟩,⟨Z2143,(R Z5766 u100 100),Z2143,Z2143⟩,⟨(R u127 Z3165 127),(R Z6697 u110 110),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4348,Z7434,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1389,(R Z5041 u106 106),Z1389,Z1389⟩,⟨(R u113 Z2526 113),Z5994,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,Z6826,Z3395,Z3395⟩⟩,⟨⟨(R Z588 u44 44),(R Z4578 u100 100),(R Z7693 u110 110),(R Z588 u44 44)⟩,⟨Z1529,(R Z5434 u102 102),Z1529,Z1529⟩,⟨(R u113 Z2732 113),(R Z6163 u54 54),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3596,Z6970,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z35,Z3847,Z7139,Z35⟩,⟨(R u49 (R u1 Z831 1) 49),Z4811,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1897,(R (R Z5673 u102 102) u106 106),Z1897,Z1897⟩,⟨Z3018,(R Z6518 u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z237 65),(R Z4081 u100 100),(R (R Z7263 u54 54) u82 82),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4961,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u108 Z2223 108),(R Z5791 u102 102),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R (R Z3224 u110 110) u128 128),Z6721,(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4452,(R (R Z7484 u54 54) u110 110),(R u65 Z449 65)⟩,⟨(R u84 Z1425 84),Z5101,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u49 Z2544 49),(R Z6035 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3454,Z6850,Z3454,Z3454⟩⟩,⟨⟨(R u15 Z634 15),(R Z4618 u102 102),(R Z7729 u110 110),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5466 u100 100) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 Z2808 63),(R Z6211 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3642,Z6991,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3876,(R Z7170 u54 54),(R u65 Z70 65)⟩,⟨(R u84 Z952 84),(R Z4850 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1990,(R Z5711 u100 100),Z1990,Z1990⟩,⟨Z3073,Z6567,Z3073,Z3073⟩⟩,⟨⟨(R Z294 u86 86),Z4140,Z7296,(R Z294 u86 86)⟩,⟨(R u90 Z1267 90),Z5001,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2339,(R Z5816 u102 102),Z2339,Z2339⟩,⟨(R u127 Z3253 127),(R Z6748 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4502,(R Z7632 u54 54),(R Z485 u26 26)⟩,⟨Z1464,(R Z5139 u102 102),Z1464,Z1464⟩,⟨(R u49 Z2598 49),Z6078,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3500,Z6890,Z3500,Z3500⟩⟩,⟨⟨Z688,(R Z4668 u106 106),Z7758,Z688⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5498,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2859,Z6270,Z2859,Z2859⟩,⟨Z3682,(R Z7023 u110 110),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z139,Z3992,(R Z7215 u82 82),Z139⟩,⟨Z1064,(R Z4870 u102 102),Z1064,Z1064⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R Z5732 u106 106),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u108 Z3111 108),Z6619,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z340 79),Z4180,Z7387,(R u79 Z340 79)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5020 u100 100),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2367,(R Z5939 u110 110),Z2367,Z2367⟩,⟨Z3320,Z6780,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z539 79),Z4534,Z7657,(R u79 Z539 79)⟩,⟨Z1496,(R Z5159 u102 102),Z1496,Z1496⟩,⟨Z2664,Z6119,Z2664,Z2664⟩,⟨Z3542,Z6917,Z3542,Z3542⟩⟩,⟨⟨(R (R Z720 u80 80) u110 110),Z4733,Z7795,(R (R Z720 u80 80) u110 110)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5611 u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2912,(R Z6334 u110 110),Z2912,Z2912⟩,⟨Z3724,(R Z7050 u82 82),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,Z7120,(R u65 Z22 65)⟩,⟨(R u79 Z754 79),Z4760,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1834,(R Z5654 u102 102),Z1834,Z1834⟩,⟨(R Z2988 u26 26),Z6459,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z200 1),Z4046,(R Z7245 u82 82),(R u1 Z200 1)⟩,⟨(R Z1154 u24 24),(R Z4912 u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2153,(R (R Z5771 u100 100) u106 106),Z2153,Z2153⟩,⟨Z3183,(R Z6703 u54 54),Z3183,Z3183⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4362,(R Z7442 u54 54),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1394,Z5050,Z1394,Z1394⟩,⟨(R u113 Z2530 113),Z6007,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3413,Z6831,Z3413,Z3413⟩⟩,⟨⟨(R u108 Z600 108),(R Z4587 u100 100),(R Z7701 u110 110),(R u108 Z600 108)⟩,⟨Z1536,(R Z5444 u100 100),Z1536,Z1536⟩,⟨(R u113 Z2743 113),(R Z6174 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3615,Z6974,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,Z7144,(R u1 Z39 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4829 u102 102),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R Z1920 u102 102),(R Z5678 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z3037 63),Z6535,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z247,(R Z4088 u102 102),(R (R Z7279 u82 82) u110 110),Z247⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4981 u100 100),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R Z2241 u111 111),(R (R Z5796 u102 102) u106 106),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R (R Z3229 u110 110) u128 128),Z6728,(R (R Z3229 u110 110) u128 128),(R (R Z3229 u110 110) u128 128)⟩⟩,⟨⟨Z459,Z4466,Z7578,Z459⟩,⟨(R u84 Z1429 84),(R Z5118 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2551 49),Z6043,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3460,(R Z6861 u54 54),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z648 79),Z4632,Z7733,(R u79 Z648 79)⟩,⟨(R Z1627 u24 24),(R Z5472 u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2820 63),(R Z6223 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3654,Z6998,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R Z7178 u82 82),(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4856,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R Z2002 u40 40),(R Z5716 u100 100),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3086,Z6579,Z3086,Z3086⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4148,Z7333,(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1317 90),(R Z5005 u106 106),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R (R Z2343 u110 110) u111 111),Z5827,(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,⟨(R u127 Z3259 127),(R Z6753 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z496,(R Z4513 u100 100),(R Z7639 u110 110),Z496⟩,⟨Z1471,Z5143,Z1471,Z1471⟩,⟨(R u113 Z2622 113),Z6090,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3517,(R Z6899 u54 54),Z3517,Z3517⟩⟩,⟨⟨Z692,Z4684,(R Z7766 u54 54),Z692⟩,⟨Z1712,(R Z5588 u100 100),Z1712,Z1712⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z6285 u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩,⟨Z3688,(R Z7031 u110 110),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z152,Z4004,(R (R Z7223 u82 82) u110 110),Z152⟩,⟨(R Z1074 u86 86),(R Z4875 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2104,Z5750,Z2104,Z2104⟩,⟨Z3124,Z6627,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z346 79),Z4318,Z7412,(R u79 Z346 79)⟩,⟨Z1344,(R Z5024 u102 102),Z1344,Z1344⟩,⟨(R Z2372 u48 48),Z5958,(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3325,Z6784,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z550 79),Z4548,(R Z7665 u54 54),(R u79 Z550 79)⟩,⟨(R u22 Z1502 22),(R Z5164 u102 102),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2672 u20 20),Z6131,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3557,Z6934,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z727 15),Z4740,(R (R Z7813 u54 54) u110 110),(R u15 Z727 15)⟩,⟨Z1786,(R Z5617 u102 102),Z1786,Z1786⟩,⟨(R u113 Z2940 113),Z6346,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3738,Z7062,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R Z7126 u54 54),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),Z4801,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1874,Z5661,Z1874,Z1874⟩,⟨Z2992,Z6483,Z2992,Z2992⟩⟩,⟨⟨(R u1 Z213 1),Z4062,(R Z7251 u82 82),(R u1 Z213 1)⟩,⟨(R u88 Z1161 88),Z4919,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2189,(R Z5778 u100 100),Z2189,Z2189⟩,⟨Z3200,(R Z6711 u54 54),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z424 1),Z4424,Z7452,(R u1 Z424 1)⟩,⟨Z1413,Z5089,Z1413,Z1413⟩,⟨(R u113 Z2534 113),Z6019,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3432,(R Z6837 u54 54),Z3432,Z3432⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4594 u102 102) u106 106),(R Z7708 u110 110),(R u108 Z611 108)⟩,⟨(R u90 Z1545 90),Z5453,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2781,(R Z6190 u82 82),Z2781,Z2781⟩,⟨Z3619,(R Z6980 u54 54),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,Z7151,(R u1 Z43 1)⟩,⟨(R Z938 u20 20),Z4837,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1933,(R Z5692 u106 106),Z1933,Z1933⟩,⟨(R u127 Z3051 127),(R Z6554 u110 110),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u22 Z259 22),Z4100,(R (R Z7287 u82 82) u110 110),(R u22 Z259 22)⟩,⟨Z1248,Z4988,Z1248,Z1248⟩,⟨(R u112 (R u108 Z2287 108) 112),(R (R Z5801 u102 102) u106 106),(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R u63 Z3235 63),Z6737,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z470,(R Z4476 u100 100),Z7596,Z470⟩,⟨(R u90 (R u84 Z1434 84) 90),Z5127,(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,⟨(R u113 Z2572 113),Z6055,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3465,(R Z6878 u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z659 79),Z4648,(R Z7739 u54 54),(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),(R Z5478 u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 Z2840 127),(R Z6230 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3665,(R Z7005 u110 110),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R Z7191 u82 82),(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4860 u100 100),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u104 Z2009 104),(R Z5722 u102 102),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z3095 u44 44),Z6591,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z305 15),Z4158,Z7343,(R u15 Z305 15)⟩,⟨(R u90 Z1324 90),Z5010,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2353,(R Z5846 u106 106),Z2353,Z2353⟩,⟨(R u63 Z3266 63),(R (R Z6760 u82 82) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4520 u102 102),Z7643,(R Z507 u106 106)⟩,⟨Z1481,(R Z5149 u100 100),Z1481,Z1481⟩,⟨(R u113 Z2633 113),(R Z6095 u54 54),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3528,(R Z6906 u82 82),Z3528,Z3528⟩⟩,⟨⟨Z696,Z4700,(R Z7783 u110 110),Z696⟩,⟨Z1733,(R Z5599 u102 102),Z1733,Z1733⟩,⟨(R u104 Z2888 104),Z6298,(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3703,Z7035,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4014 u102 102),(R Z7227 u82 82),(R Z162 u20 20)⟩,⟨(R u22 Z1084 22),(R Z4887 u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2109,(R (R (R Z5754 u100 100) u102 102) u106 106),Z2109,Z2109⟩,⟨(R u63 Z3140 63),Z6663,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z364,Z4328,Z7423,Z364⟩,⟨Z1361,(R Z5029 u106 106),Z1361,Z1361⟩,⟨(R u49 Z2509 49),Z5966,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3352,Z6809,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4556 u100 100) u102 102),Z7677,(R u79 Z557 79)⟩,⟨(R u22 Z1509 22),(R Z5176 u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u84 Z2686 84),Z6139,(R u84 Z2686 84),(R u84 Z2686 84)⟩,⟨Z3575,Z6940,Z3575,Z3575⟩⟩,⟨⟨(R u15 Z732 15),(R Z4744 u106 106),(R (R Z7838 u54 54) u110 110),(R u15 Z732 15)⟩,⟨Z1791,(R Z5623 u102 102),Z1791,Z1791⟩,⟨(R u113 Z2952 113),Z6411,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3745,Z7073,Z3745,Z3745⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36440 ok36440)
