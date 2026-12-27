import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s30860 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359067) (lf 1062942978333311018) (lf 90119)) (node (lf 1466531) (lf 8264961083723387158552) (lf 1466531) (lf 1466531)) (node (lf 63228026216531) (lf 860280996711710732) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577880275) (lf 103358120001544) (lf 16577880275) (lf 16577880275))) (node (node (lf 1155085) (lf 123156241842243) (lf 1062952873937961020) (lf 1155085)) (node (lf 31339772796951) (lf 9298059818845317169180) (lf 31339772796951) (lf 31339772796951)) (node (lf 9150593986187843141784) (lf 118760074313764) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8255266907) (lf 1044912086343516172) (lf 8255266907) (lf 8255266907))) (node (node (lf 1237015) (lf 1116999922186387510) (lf 1237015) (lf 1237015)) (node (lf 16980091037) (lf 9298276005921082507318) (lf 16980091037) (lf 16980091037)) (node (lf 942183) (lf 972882535489667132) (lf 942183) (lf 942183)) (node (lf 17249050873) (lf 882786895388934164) (lf 17249050873) (lf 17249050873))) (node (node (lf 51129237020685) (lf 819740897712504848) (lf 51129237020685) (lf 51129237020685)) (node (lf 12101532535098123517960) (lf 136353804124246) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 136904835899593) (lf 1044956072647655516) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244331) (lf 909835981346619428) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3539297) (lf 891820483057057848) (lf 1597579)) (node (lf 1908903) (lf 109961363914776) (lf 1908903) (lf 1908903)) (node (lf 48934106587207) (lf 1044957718492545036) (lf 48934106587207) (lf 48934106587207)) (node (lf 8121147479) (lf 1062952873400696840) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 138549404860432) (lf 8707809066472044118084) (lf 5301739535)) (node (lf 1107989974220161174) (lf 1134992876326748188) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029675210) (lf 122606687027238) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727732019293) (lf 945832893065134092) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14429642887) (lf 136352529055808) (lf 14429642887) (lf 14429642887)) (node (lf 614467) (lf 13422362688) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1062957271447273535) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408135) (lf 8707809040083765051412) (lf 3408135) (lf 3408135))) (node (node (lf 8117288054694580748428) (lf 12482723856) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175256455500754599946) (lf 9298276023513268551766) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846266603) (lf 76969572139016) (lf 16846266603) (lf 16846266603)) (node (lf 3178809) (lf 1044956066809085988) (lf 3178809) (lf 3178809)))) (node (node (node (lf 79187223900077411688054791) (lf 3375473) (lf 111058459639864) (lf 79187223900077411688054791)) (node (lf 15906349227) (lf 8265123213309972791320) (lf 15906349227) (lf 15906349227)) (node (lf 135804116066455) (lf 1004413777510744084) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 108859436351496) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1543675923) (lf 107212853067804) (lf 7969939304621831503942) (lf 1543675923)) (node (lf 67623924949035) (lf 1117005965339246638) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853149) (lf 1004410480452206634) (lf 14832853149) (lf 14832853149)) (node (lf 1153060608667254972) (lf 882782500563746828) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 119307280507029) (lf 14631329882) (lf 119307280507029) (lf 119307280507029)) (node (lf 1630279) (lf 1117015860944044096) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 1062958370959122502) (lf 1892455) (lf 1892455)) (node (lf 3522833) (lf 945849385739436068) (lf 3522833) (lf 3522833))) (node (node (lf 1269911) (lf 15033171984) (lf 1269911) (lf 1269911)) (node (lf 1663117) (lf 127558314950719) (lf 1663117) (lf 1663117)) (node (lf 16980484331) (lf 972858889278226440) (lf 16980484331) (lf 16980484331)) (node (lf 3522881) (lf 8560172046994641551398) (lf 3522881) (lf 3522881)))) (node (node (node (lf 2885787659) (lf 3219847) (lf 8560172059089269456956) (lf 2885787659)) (node (lf 11289920813158002606098) (lf 819740901605031964) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 66526426767385) (lf 105015306240036) (lf 66526426767385) (lf 66526426767385)) (node (lf 113643749955258445145505848) (lf 666609713080860684) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161240211) (lf 1335342) (lf 8707854110164899299410) (lf 14161240211)) (node (lf 35738222026781) (lf 981884780365217846) (lf 35738222026781) (lf 35738222026781)) (node (lf 70925010313249) (lf 1062954527366152242) (lf 70925010313249) (lf 70925010313249)) (node (lf 2023647) (lf 1062926485658894348) (lf 2023647) (lf 2023647))) (node (node (lf 10537361547) (lf 1117015865977405536) (lf 10537361547) (lf 10537361547)) (node (lf 7896134315035445444742) (lf 9150593976835685220424) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9076870068535266164902) (lf 972892981051457618) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473695) (lf 7785087012) (lf 3473695) (lf 3473695))) (node (node (lf 4362346521) (lf 7379400274593406222360) (lf 4362346521) (lf 4362346521)) (node (lf 61028197556295) (lf 122609640030216) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 882796790993436680) (lf 16040911055) (lf 16040911055)) (node (lf 3244363) (lf 7453367404769078444074) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 286739) (lf 3539291) (lf 8707746006181656166450) (lf 286739)) (node (lf 160535408844834) (lf 7379535382582227583000) (lf 160535408844834) (lf 160535408844834)) (node (lf 12470512453668972421186) (lf 882810539720867852) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16309182643) (lf 115454224302088) (lf 16309182643) (lf 16309182643))) (node (node (lf 147335631970314) (lf 107214597963792) (lf 8117459212916736180292) (lf 147335631970314)) (node (lf 65424767508503) (lf 117658213859356) (lf 65424767508503) (lf 65424767508503)) (node (lf 51133398278171) (lf 122610311200804) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980599019) (lf 7453232280287582666764) (lf 16980599019) (lf 16980599019))) (node (node (lf 3691175955) (lf 1008913531397734458) (lf 3691175955) (lf 3691175955)) (node (lf 516151) (lf 102262098100282) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 909834889686761540) (lf 1892581) (lf 1892581)) (node (lf 3162371) (lf 7231970434992514236436) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280084) (lf 10469212176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14564270279) (lf 136354072559706) (lf 14564270279) (lf 14564270279)) (node (lf 1117020816129425608) (lf 1062972122370768988) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408175) (lf 1062958370958917668) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13221601413) (lf 3342691) (lf 990899676335603768) (lf 13221601413)) (node (lf 58827831894059) (lf 9298059816646293913624) (lf 58827831894059) (lf 58827831894059)) (node (lf 65426781003847) (lf 105013292859412) (lf 65426781003847) (lf 65426781003847)) (node (lf 7986798679) (lf 945863679390810120) (lf 7986798679) (lf 7986798679))) (node (node (lf 5301723143) (lf 83567178965016) (lf 8707836088069808390212) (lf 5301723143)) (node (lf 66524816023607) (lf 927841584031383598) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956382669815962) (lf 909832139229970470) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329366077) (lf 76973599031308) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13745439023113) (lf 981894683016511560) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663171) (lf 13825065024) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 107764958265412) (lf 7047258181) (lf 7047258181)) (node (lf 3293449) (lf 1062930883705405460) (lf 3293449) (lf 3293449))) (node (node (lf 8117414157133615890572) (lf 109955995140112) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14698537163) (lf 9298276025712291807322) (lf 14698537163) (lf 14698537163)) (node (lf 16846250187) (lf 972854491231649800) (lf 16846250187) (lf 16846250187)) (node (lf 3359035) (lf 127551134302244) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355901063) (lf 3506545) (lf 1062968266563715128) (lf 13355901063)) (node (lf 15906349197) (lf 9150593950447406153752) (lf 15906349197) (lf 15906349197)) (node (lf 9076798002144061472918) (lf 990896931314827284) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440393785) (lf 111058459639816) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5570224147) (lf 900827138327379996) (lf 972886378948526150) (lf 5570224147)) (node (lf 103916399648939) (lf 917550) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353181) (lf 1044957720505810986) (lf 16980353181) (lf 16980353181)) (node (lf 974959) (lf 8707754992490189996044) (lf 974959) (lf 974959))) (node (node (lf 972865490711134356) (lf 917539) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 47834057990151) (lf 1135043453861691456) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 972888583004946506) (lf 7047274535) (lf 7047274535)) (node (lf 3293461) (lf 97860293378084) (lf 3293461) (lf 3293461))) (node (node (lf 1237135) (lf 1008923970718318608) (lf 1237135) (lf 1237135)) (node (lf 14832722061) (lf 12818087944) (lf 14832722061) (lf 14832722061)) (node (lf 16980484325) (lf 91262015537160) (lf 16980484325) (lf 16980484325)) (node (lf 3227973) (lf 7969885243834116915238) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033385995) (lf 3506557) (lf 8117459208518689669180) (lf 5033385995)) (node (lf 16308953267) (lf 8264979100320919928860) (lf 16308953267) (lf 16308953267)) (node (lf 123709622509721) (lf 105015977410596) (lf 123709622509721) (lf 123709622509721)) (node (lf 140754200477928) (lf 7231790286609372577804) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1243008891927830546) (lf 123158389325870) (lf 8707854113463434182744) (lf 1243008891927830546)) (node (lf 1423172670715281436) (lf 109963377180726) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 12987084341976450662432) (lf 111063492804664) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 9445859000902036996286) (lf 945837291111481364) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698111123) (lf 136352529055856) (lf 14698111123) (lf 14698111123)) (node (lf 1646665) (lf 117661569302606) (lf 1646665) (lf 1646665)) (node (lf 66527500755017) (lf 1062964973599031378) (lf 66527500755017) (lf 66527500755017)) (node (lf 3195173) (lf 945859281344233508) (lf 3195173) (lf 3195173))) (node (node (lf 6510092321) (lf 702645112269930520) (lf 6510092321) (lf 6510092321)) (node (lf 13893198023) (lf 122610311200776) (lf 13893198023) (lf 13893198023)) (node (lf 13577380161132323242088) (lf 91267250044936) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3359055) (lf 8707746001783609655338) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1138821) (lf 3342685) (lf 891810590539431986) (lf 1138821)) (node (lf 56628003266567) (lf 9297996766251510611992) (lf 56628003266567) (lf 56628003266567)) (node (lf 120410953375891) (lf 909832137485139980) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936103172250681444) (lf 129749620293640) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1155211) (lf 113262784528400) (lf 7748542345840383574084) (lf 1155211)) (node (lf 65424633159703) (lf 136349911810076) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608357357895706) (lf 129749620613156) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 7453250294686092181516) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838921751) (lf 524323) (lf 5838921751) (lf 5838921751)) (node (lf 70922862567481) (lf 9298059835337991585850) (lf 70922862567481) (lf 70922862567481)) (node (lf 1876131) (lf 1004418178778546244) (lf 1876131) (lf 1876131)) (node (lf 3227907) (lf 7453367392674450538516) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230805) (lf 136347495284752) (lf 121506572230805) (lf 121506572230805)) (node (lf 15638012101) (lf 138553498501216) (lf 15638012101) (lf 15638012101)) (node (lf 7315742795) (lf 1062977062656868447) (lf 7315742795) (lf 7315742795)) (node (lf 3522863) (lf 972892974139195428) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1006706695) (lf 3506539) (lf 909835981346619448) (lf 1006706695)) (node (lf 12550758539) (lf 119856968712216) (lf 12550758539) (lf 12550758539)) (node (lf 103367511432038939215151126) (lf 1004400583371014164) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 1062957271447273480) (lf 16712130791) (lf 16712130791))) (node (node (lf 113259295359110) (lf 927848735823216664) (lf 990899677946413124) (lf 113259295359110)) (node (lf 1405189058732695606) (lf 109955995140142) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 68725718605853) (lf 990896932522786854) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 8560136003903971360780) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48929945329673) (lf 13826023502) (lf 48929945329673) (lf 48929945329673)) (node (lf 178125716103234) (lf 14362001472) (lf 178125716103234) (lf 178125716103234)) (node (lf 7315693605) (lf 1004413780866187334) (lf 7315693605) (lf 7315693605)) (node (lf 3244301) (lf 882796790993436708) (lf 3244301) (lf 3244301))) (node (node (lf 188431) (lf 136347495432208) (lf 188431) (lf 188431)) (node (lf 14698504331) (lf 1135043453861691504) (lf 14698504331) (lf 14698504331)) (node (lf 1941613) (lf 76973598670856) (lf 1941613) (lf 1941613)) (node (lf 3522875) (lf 846767993437749286) (lf 3522875) (lf 3522875)))) (node (node (node (lf 40133852209159) (lf 3309941) (lf 120954064437304) (lf 40133852209159)) (node (lf 11142112669538808283150) (lf 9298275989428408090648) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 66526963769431) (lf 1062930883168428052) (lf 66526963769431) (lf 66526963769431)) (node (lf 70926621122617) (lf 1062968266563715080) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 82814444134824463330082835) (lf 89620667564060) (lf 8707908146763358076998) (lf 82814444134824463330082835)) (node (lf 138001260109995) (lf 1117010363385823278) (lf 138001260109995) (lf 138001260109995)) (node (lf 778331) (lf 882810542271004722) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 945832895347048460) (lf 2105583) (lf 2105583))) (node (node (lf 1269787) (lf 16643981347) (lf 1269787) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 119860189937736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 1004423676739420234) (lf 16577798375) (lf 16577798375)) (node (lf 3522841) (lf 107756703383588) (lf 3522841) (lf 3522841))) (node (node (lf 1826959) (lf 1117015860944044048) (lf 1826959) (lf 1826959)) (node (lf 1941725) (lf 14965735432) (lf 1941725) (lf 1941725)) (node (lf 7584211023) (lf 108856349065224) (lf 7584211023) (lf 7584211023)) (node (lf 3162439) (lf 7231925411090868355114) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11476770955) (lf 3408255) (lf 909830486607085628) (lf 11476770955)) (node (lf 12685041813) (lf 10469507100) (lf 12685041813) (lf 12685041813)) (node (lf 136904298930377) (lf 122608700391460) (lf 136904298930377) (lf 136904298930377)) (node (lf 140754200363224) (lf 666609718449569804) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 86321931657363) (lf 107214598045750) (lf 1062968267100749912) (lf 86321931657363)) (node (lf 12685107357) (lf 9150512902146787754038) (lf 12685107357) (lf 12685107357)) (node (lf 17248821469) (lf 118760074313784) (lf 17248821469) (lf 17248821469)) (node (lf 8658067553) (lf 1062930883167944724) (lf 8658067553) (lf 8658067553))) (node (node (lf 8043618171440365453450) (lf 819738698689216528) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57730333745223) (lf 138552290541646) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282196226605860044900) (lf 990910678095855704) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326245) (lf 1062952873400696868) (lf 3326245) (lf 3326245))) (node (node (lf 123156108116120) (lf 83567179055128) (lf 123156108116120) (lf 123156108116120)) (node (lf 131405532684431) (lf 129749620613128) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657395039200706664) (lf 972870983906312200) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3162451) (lf 8117459198623085019178) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1204359) (lf 3440993) (lf 990895278289027128) (lf 1204359)) (node (lf 12282290311) (lf 1008889885857677336) (lf 12282290311) (lf 12282290311)) (node (lf 1089988771729391762) (lf 990896930777956364) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1675407238955417700) (lf 909830483788398600) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1286285) (lf 119859854393360) (lf 909834884653596740) (lf 1286285)) (node (lf 100617327796375) (lf 1008892085954936860) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139035) (lf 14966226980) (lf 138003542139035) (lf 138003542139035)) (node (lf 9298289549712696230074) (lf 846753699786588172) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429659287) (lf 119857706909760) (lf 14429659287) (lf 14429659287)) (node (lf 11806492703664705568800) (lf 9298167921729048674362) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 990899676537126980) (lf 1990891) (lf 1990891)) (node (lf 3293443) (lf 882786898610257940) (lf 3293443) (lf 3293443))) (node (node (lf 103914386137229) (lf 1116992771199516688) (lf 103914386137229) (lf 103914386137229)) (node (lf 1663051) (lf 8265123247394833252438) (lf 1663051) (lf 1663051)) (node (lf 8255266859) (lf 129757338304620) (lf 8255266859) (lf 8255266859)) (node (lf 3359031) (lf 990910671452045348) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3260781) (lf 1044943972181000248) (lf 2617368583)) (node (lf 1053944578863022218) (lf 138548666662936) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119311441748119) (lf 1004410478975811604) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880247) (lf 972886377069330440) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224996691971784716) (lf 1008913529116033048) (lf 7969903275824812474438) (lf 1224996691971784716)) (node (lf 33539064487979) (lf 13422362670) (lf 33539064487979) (lf 33539064487979)) (node (lf 1567320846287716380) (lf 122606687518758) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1153060609606910140) (lf 7969876222341210996748) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 84626873552489231146975240) (lf 113262784806990) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 15369576645) (lf 16643981376) (lf 15369576645) (lf 15369576645)) (node (lf 15906709733) (lf 1004423676470984774) (lf 15906709733) (lf 15906709733)) (node (lf 3375377) (lf 93462246801444) (lf 3375377) (lf 3375377))) (node (node (lf 1319063) (lf 1135017065582231568) (lf 1319063) (lf 1319063)) (node (lf 8634058124478159274122) (lf 107764958093380) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639371844329750628) (lf 882786895388639240) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3408193) (lf 7305757421183091310630) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1188989885655097350) (lf 3424633) (lf 7453367414664683094076) (lf 1188989885655097350)) (node (lf 1466419) (lf 6863008536317934354460) (lf 1466419) (lf 1466419)) (node (lf 66526426882073) (lf 122606686879780) (lf 66526426882073) (lf 66526426882073)) (node (lf 70926621024345) (lf 120954064437256) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 14161191059) (lf 107214597963822) (lf 8117540281008563880010) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 102266795671606) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 972882534818578482) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 972854493111320588) (lf 2056431) (lf 2056431))) (node (node (lf 3959644179) (lf 1008926176385433690) (lf 3959644179) (lf 3959644179)) (node (lf 118210990497927) (lf 138551887888456) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 1062960569982378058) (lf 16040911015) (lf 16040911015)) (node (lf 3522845) (lf 118753161838628) (lf 3522845) (lf 3522845))) (node (node (lf 2214830097) (lf 702645107840745496) (lf 2214830097) (lf 2214830097)) (node (lf 14832672909) (lf 122608834625544) (lf 14832672909) (lf 14832672909)) (node (lf 7449927759) (lf 120952453365768) (lf 7449927759) (lf 7449927759)) (node (lf 3424585) (lf 1044928579018096682) (lf 3424585) (lf 3424585)))) (node (node (node (lf 11476885643) (lf 3539327) (lf 972880881390387260) (lf 11476885643)) (node (lf 12617924756) (lf 109961632350236) (lf 12617924756) (lf 12617924756)) (node (lf 1117015867454570696) (lf 111057050353700) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8389615707) (lf 891789696731217932) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537345173) (lf 963877534855512118) (lf 10537345173) (lf 10537345173)) (node (lf 139100906021021) (lf 138550679928886) (lf 139100906021021) (lf 139100906021021)) (node (lf 843877) (lf 129755190755384) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 7748398204264028389396) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237069837) (lf 963853888912556048) (lf 51129237069837) (lf 51129237069837)) (node (lf 48933166948361) (lf 9298167932724164952142) (lf 48933166948361) (lf 48933166948361)) (node (lf 13282196226605860028488) (lf 1062968266563772504) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3260711) (lf 990899676335603748) (lf 3260711) (lf 3260711))) (node (node (lf 352291) (lf 1116976278525034520) (lf 352291) (lf 352291)) (node (lf 15101190345) (lf 105012755988492) (lf 15101190345) (lf 15101190345)) (node (lf 7852679219) (lf 882803388063301640) (lf 7852679219) (lf 7852679219)) (node (lf 3424599) (lf 8560199070791429079082) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155655) (lf 3391835) (lf 7305793456577180106802) (lf 155655)) (node (lf 19596091426) (lf 819738702581776408) (lf 19596091426) (lf 19596091426)) (node (lf 50033618214931) (lf 860285394758287372) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880243) (lf 107756703383560) (lf 16577880243) (lf 16577880243))) (node (node (lf 15944059559947) (lf 107212584452112) (lf 7453376426261984362564) (lf 15944059559947)) (node (lf 65424767508531) (lf 113260167282716) (lf 65424767508531) (lf 65424767508531)) (node (lf 1117015867454455960) (lf 122610042732580) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8255266875) (lf 1062926485121433612) (lf 8255266875) (lf 8255266875))) (node (node (lf 1677910023) (lf 102265520652346) (lf 1677910023) (lf 1677910023)) (node (lf 1564735) (lf 900822184887844922) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 1044957721713770556) (lf 942187) (lf 942187)) (node (lf 17249050849) (lf 909808493555810324) (lf 17249050849) (lf 17249050849))) (node (node (lf 51131384569877) (lf 837755296490422288) (lf 51131384569877) (lf 51131384569877)) (node (lf 13490512069) (lf 138552827412566) (lf 13490512069) (lf 13490512069)) (node (lf 16712016101) (lf 1044957723861254236) (lf 16712016101) (lf 16712016101)) (node (lf 3309867) (lf 972886377069330468) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3162467) (lf 909834881834975288) (lf 1597587)) (node (lf 1900710) (lf 7896107267041817853976) (lf 1900710) (lf 1900710)) (node (lf 65426915254355) (lf 1062954524816015372) (lf 65426915254355) (lf 65426915254355)) (node (lf 8121147447) (lf 103361878130696) (lf 8121147447) (lf 8121147447))) (node (node (lf 3154239499) (lf 878287699444989976) (lf 945863681672626244) (lf 3154239499)) (node (lf 1107989974220062870) (lf 9298275991627431346204) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8191345281055680184474) (lf 860290894061338662) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558125) (lf 972854491232010252) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429905047) (lf 138549404860480) (lf 14429905047) (lf 14429905047)) (node (lf 680003) (lf 1008916274136809536) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 1062957277017636932) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 8707836061681529323540) (lf 3178761) (lf 3178761))) (node (node (lf 8117414157133615939732) (lf 1008908577555300368) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12175328513094792527882) (lf 1008926170815397978) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726059) (lf 846753699786227720) (lf 15906726059) (lf 15906726059)) (node (lf 3211577) (lf 1062970465587003428) (lf 3211577) (lf 3211577)))) (node (node (node (lf 11208351879) (lf 3441009) (lf 1062964968028782648) (lf 11208351879)) (node (lf 1548429) (lf 9150566928849641881624) (lf 1548429) (lf 1548429)) (node (lf 9076798002144061571270) (lf 1004418175557320724) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 972888576092618760) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 878301993364799516) (lf 8117540278809540624454) (lf 3422724115)) (node (lf 94905178124558541550665754) (lf 14362001454) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980386013) (lf 909832139498405930) (lf 16980386013) (lf 16980386013)) (node (lf 1056879) (lf 7969885229540465754124) (lf 1056879) (lf 1056879))) (node (node (lf 119307817394325) (lf 15033172003) (lf 119307817394325) (lf 119307817394325)) (node (lf 47834058006599) (lf 1135030259721961536) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944167) (lf 1062972120894373958) (lf 7449944167) (lf 7449944167)) (node (lf 3391763) (lf 990885382684229668) (lf 3391763) (lf 3391763))) (node (node (lf 1269903) (lf 917520) (lf 1269903) (lf 1269903)) (node (lf 14832722117) (lf 14966227007) (lf 14832722117) (lf 14832722117)) (node (lf 16980484331) (lf 990873288056143880) (lf 16980484331) (lf 16980484331)) (node (lf 3547567) (lf 8707745999584586399782) (lf 3547567) (lf 3547567)))) (node (node (node (lf 5033271307) (lf 3375485) (lf 8707746011679214305340) (lf 5033271307)) (node (lf 11289920815357025861650) (lf 9150404801462079504412) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12691900407449987383320) (lf 122607492284452) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 136905775456473) (lf 6272559594774731063308) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14161436819) (lf 1597486) (lf 990907374527807570) (lf 14161436819)) (node (lf 68723839311931) (lf 1008906378532094006) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450695256) (lf 107764957872184) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2023615) (lf 765693303332306964) (lf 2023615) (lf 2023615))) (node (node (lf 12550643867) (lf 1135030262339436640) (lf 12550643867) (lf 12550643867)) (node (lf 8486430125394151096454) (lf 9298167929425630068808) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 1004421478253002834) (lf 1908841) (lf 1908841)) (node (lf 3490079) (lf 882808885621522468) (lf 3490079) (lf 3490079))) (node (node (lf 6509830169) (lf 85772107743256) (lf 6509830169) (lf 6509830169)) (node (lf 43435743043599) (lf 118753161895944) (lf 43435743043599) (lf 43435743043599)) (node (lf 131407344877774) (lf 945847186716147720) (lf 131407344877774) (lf 131407344877774)) (node (lf 3260747) (lf 7969876238833885413418) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548883) (lf 3178845) (lf 7748524321546269409330) (lf 548883)) (node (lf 1368103) (lf 102264782405656) (lf 1368103) (lf 1368103)) (node (lf 12470512451469747699730) (lf 882782499154460684) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1126035163082014898) (lf 118753161838600) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 147336437276682) (lf 107214866432016) (lf 8560181070686570725444) (lf 147336437276682)) (node (lf 30239992635415) (lf 119857237147676) (lf 30239992635415) (lf 30239992635415)) (node (lf 67626206978123) (lf 127556167467044) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599003) (lf 765688906225369100) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838659603) (lf 107214866874426) (lf 5838659603) (lf 5838659603)) (node (lf 516143) (lf 1116994970222854202) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 909834883244310596) (lf 1925349) (lf 1925349)) (node (lf 3187075) (lf 7453331363877431509012) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 1008892084880637968) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 15638012103) (lf 138553095848026) (lf 15638012103) (lf 15638012103)) (node (lf 1925227) (lf 120954064461916) (lf 1925227) (lf 1925227)) (node (lf 3440943) (lf 108859436351524) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13221666949) (lf 3178857) (lf 1044942872669356088) (lf 13221666949)) (node (lf 10994520702000933650442) (lf 113259898847256) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 47834326425623) (lf 122605478903828) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986798647) (lf 972885277557686280) (lf 7986798647) (lf 7986798647))) (node (node (lf 5301985295) (lf 89620398735384) (lf 972885279436898372) (lf 5301985295)) (node (lf 66524279136281) (lf 12214255662) (lf 66524279136281) (lf 66524279136281)) (node (lf 1810525) (lf 1004413778718703654) (lf 1810525) (lf 1810525)) (node (lf 68727329235005) (lf 7231970430594467725324) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 31337759301641) (lf 1008916280780783688) (lf 31337759301641) (lf 31337759301641)) (node (lf 1728707) (lf 1008919572671742016) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 107759924928580) (lf 7047258149) (lf 7047258149)) (node (lf 3326217) (lf 765703198936973348) (lf 3326217) (lf 3326217))) (node (node (lf 270351) (lf 113254932676624) (lf 270351) (lf 270351)) (node (lf 15772278987) (lf 1117015860944175200) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 990868890009567240) (lf 16846250155) (lf 16846250155)) (node (lf 3391803) (lf 129750157590564) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13356032135) (lf 3539313) (lf 118755041148984) (lf 13356032135)) (node (lf 129754989936780) (lf 9298167903037351002136) (lf 129754989936780) (lf 129754989936780)) (node (lf 9076798001593970114710) (lf 1004423673115541524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66528440295513) (lf 1062964968028782600) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 3422773267) (lf 927831143905607708) (lf 8560280150977884684358) (lf 3422773267)) (node (lf 103916399648923) (lf 16643981358) (lf 103916399648923) (lf 103916399648923)) (node (lf 1135030266232520860) (lf 1062954526829281322) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 891789699818504204) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 118757524684948) (lf 1335408) (lf 118757524684948) (lf 118757524684948)) (node (lf 56630687883271) (lf 113263120072776) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986798631) (lf 1004421477716131914) (lf 7986798631) (lf 7986798631)) (node (lf 3326229) (lf 891810587452260388) (lf 3326229) (lf 3326229))) (node (node (lf 1564823) (lf 1117010363385823248) (lf 1564823) (lf 1564823)) (node (lf 1810629) (lf 14965571592) (lf 1810629) (lf 1810629)) (node (lf 1941733) (lf 3758391304) (lf 1941733) (lf 1941733)) (node (lf 3260741) (lf 8707755006783841157158) (lf 3260741) (lf 3260741)))) (node (node (node (lf 5033517067) (lf 3539325) (lf 8560181066288524214332) (lf 5033517067)) (node (lf 12550824083) (lf 837755300114546716) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043081) (lf 103360468844580) (lf 136903762043081) (lf 136903762043081)) (node (lf 140754200477912) (lf 7969660049559096819724) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 151734215417874) (lf 136352529055790) (lf 990910673062690904) (lf 151734215417874)) (node (lf 1423205656265465914) (lf 8265042165009354391606) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15101305049) (lf 122609103093816) (lf 15101305049) (lf 15101305049)) (node (lf 2105473) (lf 972858889278357524) (lf 2105473) (lf 2105473))) (node (node (lf 12550627467) (lf 138549404860528) (lf 12550627467) (lf 12550627467)) (node (lf 48933166964805) (lf 123159127523406) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642341) (lf 1062964968028889170) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227941) (lf 972880879511109668) (lf 3227941) (lf 3227941))) (node (node (lf 10805813401) (lf 9150287705672744402968) (lf 10805813401) (lf 10805813401)) (node (lf 16040714439) (lf 127556167467016) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792662171752) (lf 882798990016725000) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3457359) (lf 882798993238163498) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 882808885621522488) (lf 1204357)) (node (lf 56628540137479) (lf 900803493190172696) (lf 56628540137479) (lf 56628540137479)) (node (lf 133605092909203) (lf 909804096918732812) (lf 133605092909203) (lf 133605092909203)) (node (lf 13724936103172250681444) (lf 7785086984) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537246853) (lf 1335312) (lf 7969903274725300846660) (lf 10537246853)) (node (lf 93696104730989123407855638) (lf 138548935098396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 129757338239012) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 8560054939110678544396) (lf 16846250203) (lf 16846250203))) (node (node (lf 10268893331) (lf 548928) (lf 10268893331) (lf 10268893331)) (node (lf 11806208975238779568160) (lf 123157785346106) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925351) (lf 972885284470063172) (lf 1925351) (lf 1925351)) (node (lf 3252619) (lf 7969876226739257507860) (lf 3252619) (lf 3252619))) (node (node (lf 88521223348365) (lf 100059853537296) (lf 88521223348365) (lf 88521223348365)) (node (lf 128107668906181) (lf 16643981424) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742763) (lf 1062977070374420584) (lf 7315742763) (lf 7315742763)) (node (lf 3162419) (lf 990907372917112868) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1543577607) (lf 3178861) (lf 945864778902454328) (lf 1543577607)) (node (lf 15772115115) (lf 123155503644696) (lf 15772115115) (lf 15772115115)) (node (lf 103367511432038939215052822) (lf 122605479067668) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130775) (lf 107759924707336) (lf 16712130775) (lf 16712130775))) (node (node (lf 9346855575561) (lf 10200834072) (lf 8707908145663846449220) (lf 9346855575561)) (node (lf 1405189058262908952) (lf 524334) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 68725987057693) (lf 1004423674323501094) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672121417788) (lf 846753703544717324) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 48932092846101) (lf 963883583041880142) (lf 48932092846101) (lf 48932092846101)) (node (lf 1459221259681833026) (lf 14630469696) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7852564549) (lf 1004418178912763974) (lf 7852564549) (lf 7852564549)) (node (lf 3260685) (lf 891803990382395428) (lf 3260685) (lf 3260685))) (node (node (lf 778263) (lf 138546787123216) (lf 778263) (lf 778263)) (node (lf 15772246155) (lf 122605479125012) (lf 15772246155) (lf 15772246155)) (node (lf 68727060930667) (lf 81366276538376) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277117) (lf 972868784883171366) (lf 3277117) (lf 3277117)))) (node (node (node (lf 40133852274697) (lf 3342709) (lf 1062977062656868408) (lf 40133852274697)) (node (lf 11142328850567594852390) (lf 819740897712652316) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 53332287348761) (lf 1062972117538930708) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528306077785) (lf 118755041148936) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10134659219) (lf 107212853608476) (lf 1044943972986585158) (lf 10134659219)) (node (lf 138001260109979) (lf 1117015860944044078) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 1004410480989077554) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 8117540246923703418892) (lf 2105567) (lf 2105567))) (node (node (lf 1946378259) (lf 16644595832) (lf 1946378259) (lf 1946378259)) (node (lf 98531217821735768159698950) (lf 123158724870216) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638257863) (lf 1044946177043005514) (lf 15638257863) (lf 15638257863)) (node (lf 3391773) (lf 108856349229092) (lf 3391773) (lf 3391773))) (node (node (lf 8191210140627507527822) (lf 1135030259721961488) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1810573) (lf 107764957872136) (lf 1810573) (lf 1810573)) (node (lf 7584210991) (lf 111055640756232) (lf 7584210991) (lf 7584210991)) (node (lf 3211591) (lf 882798990016839722) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13624254603) (lf 3441023) (lf 8117540273311982485564) (lf 13624254603)) (node (lf 12617924756) (lf 1008892084880932892) (lf 12617924756) (lf 12617924756)) (node (lf 123709622395033) (lf 108864469516324) (lf 123709622395033) (lf 123709622395033)) (node (lf 2056315) (lf 765688905285795852) (lf 2056315) (lf 2056315))) (node (node (lf 10268876947) (lf 900827140072210486) (lf 1044956067614490716) (lf 10268876947)) (node (lf 16980091067) (lf 123157516910646) (lf 16980091067) (lf 16980091067)) (node (lf 17248821465) (lf 122610042732600) (lf 17248821465) (lf 17248821465)) (node (lf 8658067521) (lf 81371645378580) (lf 8658067521) (lf 8658067521))) (node (node (lf 1286173) (lf 83567178874896) (lf 1286173) (lf 1286173)) (node (lf 48933166964745) (lf 8265105228598277226574) (lf 48933166964745) (lf 48933166964745)) (node (lf 13282160193960349040712) (lf 1004423677678944344) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3162407) (lf 103361878130724) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 10200924184) (lf 1335331) (lf 1335331)) (node (lf 8781650092016033906830) (lf 129757338238984) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1990771) (lf 990885382684229640) (lf 1990771) (lf 1990771)) (node (lf 3227987) (lf 8560181056392919564330) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 1044938474622779448) (lf 1597575)) (node (lf 15503646887) (lf 83570400428056) (lf 15503646887) (lf 15503646887)) (node (lf 1089990970752647314) (lf 990868890211549196) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1675407239156768868) (lf 972880879511109640) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1171471) (lf 123156241842192) (lf 7969939303522319876164) (lf 1171471)) (node (lf 135801968418983) (lf 9150593952646429409308) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 860280998456541222) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 882782497342423052) (lf 2072701) (lf 2072701))) (node (node (lf 12282159251) (lf 123156241842240) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 1116994970223247418) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 1004423676336767044) (lf 1925315) (lf 1925315)) (node (lf 3318163) (lf 8707754996888236507156) (lf 3318163) (lf 3318163))) (node (node (lf 121506572181645) (lf 1135007169977434128) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829979639883) (lf 9150566962934502342742) (lf 58829979639883) (lf 58829979639883)) (node (lf 7181262891) (lf 666609712007053320) (lf 7181262891) (lf 7181262891)) (node (lf 3424567) (lf 1044953867785797668) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617434119) (lf 3309933) (lf 1062958370958917688) (lf 2617434119)) (node (lf 1548459) (lf 8265105198911463276568) (lf 1548459) (lf 1548459)) (node (lf 135804250415303) (lf 891817739512496148) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 990900775847247880) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971784712) (lf 107212585173016) (lf 8117477228414757322822) (lf 1224996691971784712)) (node (lf 33539064422427) (lf 1008916274136809518) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101305051) (lf 860285396771553322) (lf 15101305051) (lf 15101305051)) (node (lf 1153060609606779068) (lf 8117450174931155845132) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 84628054144109948558278664) (lf 1117005970372755534) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 13490495621) (lf 16912449600) (lf 13490495621) (lf 13490495621)) (node (lf 15638241477) (lf 1044943978019749958) (lf 15638241477) (lf 15638241477)) (node (lf 3408145) (lf 882798990016725028) (lf 3408145) (lf 3408145))) (node (node (lf 1319055) (lf 13825064976) (lf 1319055) (lf 1319055)) (node (lf 1663173) (lf 122609103093823) (lf 1663173) (lf 1663173)) (node (lf 1639378441600868458) (lf 891794094777597960) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3440961) (lf 7305793449980110340134) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1188989885655154697) (lf 3449251) (lf 7748515319844572790844) (lf 1188989885655154697)) (node (lf 32439284424723) (lf 819740898383806492) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526963769417) (lf 105014769303588) (lf 66526963769417) (lf 66526963769417)) (node (lf 66527500640313) (lf 1062977062656868360) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 12013723795) (lf 107214866432046) (lf 8560262138778398425162) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 900819985864589366) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 990896933328093234) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 8560280119092047478796) (lf 2056415) (lf 2056415))) (node (node (lf 3959644171) (lf 1117012567442522202) (lf 3959644171) (lf 3959644171)) (node (lf 127008023109831) (lf 8265105225299742343240) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577781959) (lf 111063493148746) (lf 16577781959) (lf 16577781959)) (node (lf 3359007) (lf 120952453529636) (lf 3359007) (lf 3359007))) (node (node (lf 4362346525) (lf 6715317487938654404632) (lf 4362346525) (lf 4362346525)) (node (lf 15906414733) (lf 111063492804616) (lf 15906414733) (lf 15906414733)) (node (lf 7449927727) (lf 127550328438792) (lf 7449927727) (lf 7449927727)) (node (lf 3490121) (lf 93466273447978) (lf 3490121) (lf 3490121)))) (node (node (node (lf 13624369291) (lf 13086515216) (lf 8560280145480326545468) (lf 13624369291)) (node (lf 1540244) (lf 8043681221830785957916) (lf 1540244) (lf 1540244)) (node (lf 1008925627905540248) (lf 122609103093796) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8389615675) (lf 945832893064970252) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268876933) (lf 981891933365026870) (lf 10268876933) (lf 10268876933)) (node (lf 1548445) (lf 9150593966940080570422) (lf 1548445) (lf 1548445)) (node (lf 876645) (lf 129757338239032) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 7969759133148945661972) (lf 8657969249) (lf 8657969249))) (node (node (lf 33537319477261) (lf 1008889885857349648) (lf 33537319477261) (lf 33537319477261)) (node (lf 57729259970569) (lf 119861129461846) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915977) (lf 1062972122102333528) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309863) (lf 1044942872669356068) (lf 3309863) (lf 3309863))) (node (node (lf 417827) (lf 7379517368183718068248) (lf 417827) (lf 417827)) (node (lf 1843401) (lf 76972189581324) (lf 1843401) (lf 1843401)) (node (lf 7986896947) (lf 891810587452260360) (lf 7986896947) (lf 7986896947)) (node (lf 3490135) (lf 8707773023381373927466) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 548871) (lf 3440987) (lf 7748515314347014651954) (lf 548871)) (node (lf 160535408844834) (lf 9297978751853001097240) (lf 160535408844834) (lf 160535408844834)) (node (lf 63227757748243) (lf 105012756152332) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315731) (lf 108856349229064) (lf 16846315731) (lf 16846315731))) (node (node (lf 1206980094371930122) (lf 89620666875920) (lf 7748524331441874059332) (lf 1206980094371930122)) (node (lf 31339772698647) (lf 7896134290838605381660) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 120959097602084) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 76973598867468) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 900827140340645946) (lf 3691192343) (lf 3691192343)) (node (lf 532543) (lf 12482773050) (lf 532543) (lf 532543)) (node (lf 876579) (lf 891820491177246788) (lf 876579) (lf 876579)) (node (lf 17249018081) (lf 990873288056438804) (lf 17249018081) (lf 17249018081))) (node (node (lf 51131384569869) (lf 85766202163216) (lf 51131384569869) (lf 51131384569869)) (node (lf 119310502125765) (lf 123159932829786) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241481) (lf 1062970471157170268) (lf 15638241481) (lf 15638241481)) (node (lf 3326251) (lf 990900775847247908) (lf 3326251) (lf 3326251)))) (node (node (node (lf 7158066364012550996100) (lf 3228003) (lf 945863679390810168) (lf 7158066364012550996100)) (node (lf 1400875) (lf 8265042148516679974936) (lf 1400875) (lf 1400875)) (node (lf 65426915254343) (lf 1062926485121916940) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986896983) (lf 891820483057057800) (lf 7986896983) (lf 7986896983))) (node (node (lf 5301723147) (lf 107212584632344) (lf 8117540277710028996676) (lf 5301723147)) (node (lf 9076653868811560468630) (lf 100059853537326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 882810541465698342) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558077) (lf 1044912086343680012) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 7896026202252887867526) (lf 13423370312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1614019) (lf 1117002666804314176) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 1062957271447494724) (lf 7315726437) (lf 7315726437)) (node (lf 3211529) (lf 8707854076080038838292) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615939724) (lf 102262098051088) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12175328519691862294538) (lf 9150593986731289870426) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040943819) (lf 882782497342062600) (lf 16040943819) (lf 16040943819)) (node (lf 3277113) (lf 120954064437284) (lf 3277113) (lf 3277113)))) (node (node (node (lf 13355835527) (lf 3457393) (lf 990910671452045368) (lf 13355835527)) (node (lf 1941693) (lf 9298140881439586730008) (lf 1941693) (lf 1941693)) (node (lf 8191327264458147414166) (lf 972882532805312532) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528440393833) (lf 1044946171204288520) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570207763) (lf 89620667170844) (lf 8560262136579375169606) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 14630469678) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101304989) (lf 972882534281707562) (lf 15101304989) (lf 15101304989)) (node (lf 1007735) (lf 8117459182130410602508) (lf 1007735) (lf 1007735))) (node (node (lf 87971199107220) (lf 15033172035) (lf 87971199107220) (lf 87971199107220)) (node (lf 56630687899719) (lf 136347495825472) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986815079) (lf 122608835002438) (lf 7986815079) (lf 7986815079)) (node (lf 3178773) (lf 1062942977795899428) (lf 3178773) (lf 3178773))) (node (node (lf 1564827) (lf 16643981328) (lf 1564827) (lf 1564827)) (node (lf 15906463941) (lf 105012755791880) (lf 15906463941) (lf 15906463941)) (node (lf 1941739) (lf 1062930883167813640) (lf 1941739) (lf 1941739)) (node (lf 3178821) (lf 882796794214907942) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2885804043) (lf 3391869) (lf 882808888842813500) (lf 2885804043)) (node (lf 12550856883) (lf 7379535384781250838556) (lf 12550856883) (lf 12550856883)) (node (lf 123709622509769) (lf 12818251812) (lf 123709622509769) (lf 123709622509769)) (node (lf 141303956185305) (lf 666609714423037964) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1220629) (lf 117660831105070) (lf 1062964968565866578) (lf 1220629)) (node (lf 68723570860061) (lf 100063074844726) (lf 68723570860061) (lf 68723570860061)) (node (lf 106390194929471084095537184) (lf 122608700391480) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958111) (lf 81367618846740) (lf 1958111) (lf 1958111))) (node (node (lf 14698127515) (lf 1135030264486920288) (lf 14698127515) (lf 14698127515)) (node (lf 8486466154191170060422) (lf 1117002666804641864) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66528037642343) (lf 1004423677276291154) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522847) (lf 891816085010481188) (lf 3522847) (lf 3522847))) (node (node (lf 4362346513) (lf 8043483061248158040088) (lf 4362346513) (lf 4362346513)) (node (lf 12322920488879339945998) (lf 122610042732552) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 62129856946281) (lf 972868784883023880) (lf 62129856946281) (lf 62129856946281)) (node (lf 3293515) (lf 8117450191423830261802) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 9518817198302440800262) (lf 3244381) (lf 8117459203021131530290) (lf 9518817198302440800262)) (node (lf 30239724199943) (lf 837753101091291160) (lf 30239724199943) (lf 30239724199943)) (node (lf 12470512453668770955282) (lf 1004410478438940684) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867123) (lf 120952453529608) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537246859) (lf 10939269136) (lf 8707755023276515573828) (lf 10537246859)) (node (lf 65424633258023) (lf 123155772080156) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398212635) (lf 127558314950692) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980598971) (lf 7231889365801174908940) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691175943) (lf 109955995164736) (lf 3691175943) (lf 3691175943)) (node (lf 1564859) (lf 8265042167208377647162) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 1004413780731969604) (lf 1990885) (lf 1990885)) (node (lf 3195139) (lf 8117414150532183326740) (lf 3195139) (lf 3195139))) (node (node (lf 86322065875085) (lf 1134992876326060048) (lf 86322065875085) (lf 86322065875085)) (node (lf 128107668906183) (lf 15033303136) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449976939) (lf 122610311397468) (lf 7449976939) (lf 7449976939)) (node (lf 3457327) (lf 972888576092618788) (lf 3457327) (lf 3457327)))) (node (node (node (lf 107762072780933) (lf 3211625) (lf 1062957271447273528) (lf 107762072780933)) (node (lf 10994736874783047434250) (lf 9150512885654113337368) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 65426780905495) (lf 860278798225293332) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 990899676335603720) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706443) (lf 83567380529176) (lf 8560280149878373056580) (lf 13892706443)) (node (lf 66524816023577) (lf 1116992771199516718) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057755) (lf 945860936248999974) (lf 68725987057755) (lf 68725987057755)) (node (lf 68726792364093) (lf 7748479264659274694668) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 48929945346057) (lf 109964249923656) (lf 48929945346057) (lf 48929945346057)) (node (lf 1613893) (lf 113257214492736) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 122608700784708) (lf 7852630117) (lf 7852630117)) (node (lf 3178765) (lf 91263223513124) (lf 3178765) (lf 3178765))) (node (node (lf 221207) (lf 524304) (lf 221207) (lf 221207)) (node (lf 13893197963) (lf 1135030259722092640) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 1044912086343319560) (lf 15772246187) (lf 15772246187)) (node (lf 3473723) (lf 7231889380094826070054) (lf 3473723) (lf 3473723)))) (node (node (node (lf 891803995751956615) (lf 3178869) (lf 1044956066809086008) (lf 891803995751956615)) (node (lf 25841409253391) (lf 1116976278525575192) (lf 25841409253391) (lf 25841409253391)) (node (lf 1777753) (lf 1044957719029415956) (lf 1777753) (lf 1777753)) (node (lf 66528440295481) (lf 990910671452045320) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570256915) (lf 13087506460) (lf 8707854103567829532742) (lf 5570256915)) (node (lf 138001394393259) (lf 16912449582) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826911) (lf 1062972119015325738) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 8117513225325939146764) (lf 2105595) (lf 2105595))) (node (node (lf 118757994471574) (lf 917571) (lf 118757994471574) (lf 118757994471574)) (node (lf 98530627489893313900199942) (lf 8043708267617806041160) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6912794663) (lf 990902981514461258) (lf 6912794663) (lf 6912794663)) (node (lf 3424537) (lf 945853783786012708) (lf 3424537) (lf 3424537))) (node (node (lf 1826967) (lf 1008926169741606928) (lf 1826967) (lf 1826967)) (node (lf 1941701) (lf 105014500835336) (lf 1941701) (lf 1941701)) (node (lf 2072813) (lf 103358119837704) (lf 2072813) (lf 2072813)) (node (lf 3293509) (lf 891803993469665318) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9597722763) (lf 3359103) (lf 891816088097570876) (lf 9597722763)) (node (lf 16308986035) (lf 9150422815860589019164) (lf 16308986035) (lf 16308986035)) (node (lf 119311441666201) (lf 107764957872164) (lf 119311441666201) (lf 119311441666201)) (node (lf 136905708339416) (lf 8117234002149041668108) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 151734483853330) (lf 878304194132918326) (lf 8707908156658962727000) (lf 151734483853330)) (node (lf 1423205656064114716) (lf 9150485880549023481910) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 141302345474265) (lf 122609640030264) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658067577) (lf 990873288056274964) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111115) (lf 1135043458626453624) (lf 14698111115) (lf 14698111115)) (node (lf 57729259987013) (lf 13825343566) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129454227529) (lf 1062972121699680338) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260709) (lf 990895278289027108) (lf 3260709) (lf 3260709))) (node (node (lf 15100813469) (lf 9297861658262689251352) (lf 15100813469) (lf 15100813469)) (node (lf 13893165199) (lf 127558314950664) (lf 13893165199) (lf 13893165199)) (node (lf 1657395039200723052) (lf 891806189405683720) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3490127) (lf 7453376411968333201450) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597573) (lf 3375457) (lf 891816085010481208) (lf 1597573)) (node (lf 10847144907794593103878) (lf 927825091357048856) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1089990970954113218) (lf 945860934504169484) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1675407239156768882) (lf 882808885621522440) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 10537246853) (lf 1597456) (lf 8560199085085080240196) (lf 10537246853)) (node (lf 93696104730989123407757334) (lf 981870488190664732) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 12818743332) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250171) (lf 7231925394598193938444) (lf 16846250171) (lf 16846250171))) (node (node (lf 10268893319) (lf 1597504) (lf 10268893319) (lf 10268893319)) (node (lf 96718788228421268288241696) (lf 12483166266) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990887) (lf 1004421477313478724) (lf 1990887) (lf 1990887)) (node (lf 3260675) (lf 8560172037099036901396) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638229) (lf 900819985864507408) (lf 103914654638229) (lf 103914654638229)) (node (lf 15638143177) (lf 16912449648) (lf 15638143177) (lf 15638143177)) (node (lf 7449960523) (lf 127558315049064) (lf 7449960523) (lf 7449960523)) (node (lf 3277107) (lf 1062964968028782628) (lf 3277107) (lf 3277107)))) (node (node (node (lf 2617319431) (lf 3195245) (lf 972886377069330488) (lf 2617319431)) (node (lf 15771984011) (lf 10201464856) (lf 15771984011) (lf 15771984011)) (node (lf 119311441748167) (lf 1004406080929234964) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130743) (lf 909835981346619400) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143082815497) (lf 13087473688) (lf 1044942873474957380) (lf 18143082815497)) (node (lf 1405189058732695576) (lf 136347495432238) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1567320846489067610) (lf 1062954526560845862) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141304224653533) (lf 7305793435686459179020) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 31338296188937) (lf 1008919577168183374) (lf 31338296188937) (lf 31338296188937)) (node (lf 1459221259681833026) (lf 15033172032) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7852564517) (lf 1004421477447696454) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 1062940778772611108) (lf 3293453) (lf 3293453))) (node (node (lf 86441664369572614215221262) (lf 13422362640) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 14965792804) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727060930661) (lf 747678904554258440) (lf 68727060930661) (lf 68727060930661)) (node (lf 3350935) (lf 91267250192422) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1188963496839159814) (lf 3252619) (lf 129750157590584) (lf 1188963496839159814)) (node (lf 11142328850567594852366) (lf 900805692213280796) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 66526426882121) (lf 122605479559188) (lf 66526426882121) (lf 66526426882121)) (node (lf 66528306077753) (lf 1044956066809085960) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 1116999920441557020) (lf 1062958371496099910) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 136347495825454) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 891817741525762098) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 8560262104693537964044) (lf 2105535) (lf 2105535))) (node (node (lf 3959660571) (lf 16913031292) (lf 3959660571) (lf 3959660571)) (node (lf 118211393167559) (lf 13422690376) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257831) (lf 1044957722653294666) (lf 15638257831) (lf 15638257831)) (node (lf 3473693) (lf 111055640920100) (lf 3473693) (lf 3473693))) (node (node (lf 1318945) (lf 136347495825424) (lf 1318945) (lf 1318945)) (node (lf 1941645) (lf 122608700391432) (lf 1941645) (lf 1941645)) (node (lf 7449960527) (lf 115454224138248) (lf 7449960527) (lf 7449960527)) (node (lf 3293511) (lf 909820588183715882) (lf 3293511) (lf 3293511)))) (node (node (node (lf 11476787339) (lf 3473791) (lf 8560262131081817030716) (lf 11476787339)) (node (lf 1540274) (lf 85769423683612) (lf 1540274) (lf 1540274)) (node (lf 136904298930329) (lf 122608834625572) (lf 136904298930329) (lf 136904298930329)) (node (lf 8389615731) (lf 76969572335628) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537312403) (lf 13087719478) (lf 1062977063193772136) (lf 10537312403)) (node (lf 12685107357) (lf 12214730806) (lf 12685107357) (lf 12685107357)) (node (lf 15101272225) (lf 120959097602104) (lf 15101272225) (lf 15101272225)) (node (lf 8658034801) (lf 7231871355800711905300) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237069845) (lf 900803493189845008) (lf 51129237069845) (lf 51129237069845)) (node (lf 57729259986953) (lf 8265123242996786741326) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757368004680) (lf 1044957723592818776) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211559) (lf 891820483057057828) (lf 3211559) (lf 3211559))) (node (node (lf 303139) (lf 963853888912736280) (lf 303139) (lf 303139)) (node (lf 1695945) (lf 14966226952) (lf 1695945) (lf 1695945)) (node (lf 8255348851) (lf 1044928579017981960) (lf 8255348851) (lf 8255348851)) (node (lf 3277139) (lf 891806192492920874) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1062952873400696888) (lf 1204363)) (node (lf 15503515783) (lf 1116976278525181976) (lf 15503515783) (lf 15503515783)) (node (lf 8929206034056095482002) (lf 1004423672578670604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 990895278289027080) (lf 2023543) (lf 2023543))) (node (node (lf 1140973579) (lf 123158389325840) (lf 8117513256112264724548) (lf 1140973579)) (node (lf 855784546461073558) (lf 9298167905236374257692) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 120410684874907) (lf 860285396503117862) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732084845) (lf 891789696731381772) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429642899) (lf 10939662400) (lf 14429642899) (lf 14429642899)) (node (lf 565315) (lf 1135009369001164858) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1044942878508122180) (lf 1990851) (lf 1990851)) (node (lf 3326211) (lf 8707773011286746021908) (lf 3326211) (lf 3326211))) (node (node (lf 121508719730837) (lf 102258876825616) (lf 121508719730837) (lf 121508719730837)) (node (lf 50033081278475) (lf 9150593984532266614870) (lf 50033081278475) (lf 50033081278475)) (node (lf 109412288176133265261412394) (lf 76968229961736) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3506487) (lf 1062968266563715108) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764917767) (lf 3342701) (lf 108859436351544) (lf 4764917767)) (node (lf 1400973) (lf 9150548914451132366872) (lf 1400973) (lf 1400973)) (node (lf 119311441649815) (lf 1004411578487455764) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781943) (lf 1044943972181000200) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224996691971768328) (lf 1116999920173121560) (lf 8560199086184591867974) (lf 1224996691971768328)) (node (lf 67624059232299) (lf 13825065006) (lf 67624059232299) (lf 67624059232299)) (node (lf 123709890977949) (lf 882810541734133802) (lf 123709890977949) (lf 123709890977949)) (node (lf 9445872513899808129212) (lf 8560172032700990390284) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 84628054252200188107210772) (lf 14362001475) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 15369543813) (lf 1008926169741606976) (lf 15369543813) (lf 15369543813)) (node (lf 15906676933) (lf 1044957722384859206) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 891806189405683748) (lf 3457297) (lf 3457297))) (node (node (lf 1564833) (lf 1008919572671741968) (lf 1564833) (lf 1564833)) (node (lf 1810635) (lf 122609640030271) (lf 1810635) (lf 1810635)) (node (lf 1639378441399517284) (lf 909808493555515400) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3473729) (lf 7748515307749944885286) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1138699) (lf 3506553) (lf 7969876248729490063420) (lf 1138699)) (node (lf 11289668611578869858322) (lf 7379517370382741323804) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53332287234073) (lf 93464864047140) (lf 53332287234073) (lf 53332287234073)) (node (lf 113643749955258445950943320) (lf 127551134302216) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161207443) (lf 109964249595950) (lf 972888577971781706) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 927841584031465526) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 1004423675128807474) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 8707908114877520871436) (lf 2056383) (lf 2056383))) (node (node (lf 6107389979) (lf 123156241973344) (lf 6107389979) (lf 6107389979)) (node (lf 118211393151111) (lf 9150548940839411433544) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781927) (lf 111058459811914) (lf 16577781927) (lf 16577781927)) (node (lf 3408159) (lf 127550328602660) (lf 3408159) (lf 3408159))) (node (node (lf 6509830173) (lf 6862891440528599253016) (lf 6509830173) (lf 6509830173)) (node (lf 1062970471896088716) (lf 122609103093768) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 7449731119) (lf 129749620129800) (lf 7449731119) (lf 7449731119)) (node (lf 3162443) (lf 8117414162626811232298) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13624500363) (lf 10939293760) (lf 8707908141265799938108) (lf 13624500363)) (node (lf 1499191) (lf 8265042150715703230492) (lf 1499191) (lf 1499191)) (node (lf 1117015867454570648) (lf 115461539381284) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8255332443) (lf 972854491231846412) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537312389) (lf 1008913531129298998) (lf 10537312389) (lf 10537312389)) (node (lf 2072765) (lf 9298167919530025418806) (lf 2072765) (lf 2072765)) (node (lf 942181) (lf 14966227000) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 8117333085738890510356) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129505521677) (lf 1116976278524854288) (lf 51129505521677) (lf 51129505521677)) (node (lf 57730333745161) (lf 123159664394326) (lf 57730333745161) (lf 57730333745161)) (node (lf 16712016103) (lf 118760074543192) (lf 16712016103) (lf 16712016103)) (node (lf 3326247) (lf 1062957271447273508) (lf 3326247) (lf 3326247))) (node (node (lf 1368227) (lf 7600878297068635340824) (lf 1368227) (lf 1368227)) (node (lf 15034073288) (lf 122604942032908) (lf 15034073288) (lf 15034073288)) (node (lf 8255332403) (lf 972875381952888840) (lf 8255332403) (lf 8255332403)) (node (lf 3539287) (lf 8117513241818613563434) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 155659) (lf 3490139) (lf 7969876243231931924530) (lf 155659)) (node (lf 160535408844834) (lf 837753097870065688) (lf 160535408844834) (lf 160535408844834)) (node (lf 63228026183699) (lf 122604942196748) (lf 63228026183699) (lf 63228026183699)) (node (lf 16846315699) (lf 111055640920072) (lf 16846315699) (lf 16846315699))) (node (node (lf 1206980094371930122) (lf 13086605328) (lf 7969885260326791331908) (lf 1206980094371930122)) (node (lf 65424767508519) (lf 8265069172313467502620) (lf 65424767508519) (lf 65424767508519)) (node (lf 51133398278219) (lf 120952655151140) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 7231871351402665394188) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838675991) (lf 13087752250) (lf 5838675991) (lf 5838675991)) (node (lf 516155) (lf 1008908577555349562) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 1004411581708681284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304157634784) (lf 1062930883168108564) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 85835946946058649289785356) (lf 900805692213133328) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 128106595147973) (lf 14630649946) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016073) (lf 1062970465587028060) (lf 16712016073) (lf 16712016073)) (node (lf 3359023) (lf 1044943972181000228) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 972885277557686328) (lf 10000375941)) (node (lf 32438747488267) (lf 9150485864056349065240) (lf 32438747488267) (lf 32438747488267)) (node (lf 48934106488855) (lf 76973599350796) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986896951) (lf 909834881834975240) (lf 7986896951) (lf 7986896951))) (node (node (lf 3154239495) (lf 878301993096364056) (lf 8560262135479863541828) (lf 3154239495)) (node (lf 35737953558553) (lf 900819985864507438) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029609626) (lf 1004410480183771174) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366109) (lf 1062926485121597452) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1253401) (lf 963880284506996808) (lf 1253401) (lf 1253401)) (node (lf 1630403) (lf 1135017065582231616) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 1062972120760156228) (lf 7852597349) (lf 7852597349)) (node (lf 3227913) (lf 990873289667346452) (lf 3227913) (lf 3227913))) (node (node (lf 8117414155484147122316) (lf 1135009369000722448) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 99740291233317385788735498) (lf 1135026961187209306) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943787) (lf 891789696731021320) (lf 16040943787) (lf 16040943787)) (node (lf 3326265) (lf 1062977062656868388) (lf 3326265) (lf 3326265)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 1044953867785797688) (lf 11208417415)) (node (lf 1941645) (lf 1008889886931681304) (lf 1941645) (lf 1941645)) (node (lf 9076798002144061571222) (lf 1004421474092253204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393817) (lf 1062960569982205960) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3422740499) (lf 900809546141335580) (lf 8707836089169320017990) (lf 3422740499)) (node (lf 94905178124557991190806554) (lf 15033172014) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103322218653) (lf 1044940128319766570) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007727) (lf 8560181039900245147660) (lf 1007727) (lf 1007727))) (node (node (lf 972865490711134356) (lf 15033983072) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 56630687948871) (lf 138546787516480) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274567) (lf 1004418179181199434) (lf 7047274567) (lf 7047274567)) (node (lf 3277077) (lf 93466273333284) (lf 3277077) (lf 3277077))) (node (node (lf 1826971) (lf 16912449552) (lf 1826971) (lf 1826971)) (node (lf 15906611403) (lf 122605478772744) (lf 15906611403) (lf 15906611403)) (node (lf 16980484325) (lf 81371645247496) (lf 16980484325) (lf 16980484325)) (node (lf 3195205) (lf 7748524314949199642662) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2885902347) (lf 3416479) (lf 7969885255928744820796) (lf 2885902347)) (node (lf 12282388627) (lf 102265050841116) (lf 12282388627) (lf 12282388627)) (node (lf 136904298930391) (lf 14965735460) (lf 136904298930391) (lf 136904298930391)) (node (lf 1153058410315186392) (lf 6936642381429482881036) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1243008891927830546) (lf 119859854393390) (lf 8560280160873489334360) (lf 1243008891927830546)) (node (lf 68723839311901) (lf 1135007169977516086) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450695200) (lf 122608834625592) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 846758097832935444) (lf 1958079) (lf 1958079))) (node (node (lf 12550627475) (lf 136347495825475) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489704943750) (lf 9298276015816687157320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454243913) (lf 1044957723190165586) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178789) (lf 909830483788398628) (lf 3178789) (lf 3178789))) (node (node (lf 6509830161) (lf 8264843990133075312664) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339913230) (lf 120959097602056) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926084186217) (lf 1062940778772611080) (lf 70926084186217) (lf 70926084186217)) (node (lf 3342667) (lf 8560172049193664806954) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 8707755013380910923826) (lf 1106053)) (node (lf 56628540203047) (lf 9150422813661565763608) (lf 56628540203047) (lf 56628540203047)) (node (lf 133605361377491) (lf 891817738975625228) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867109) (lf 127550328602632) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537246859) (lf 109964249595920) (lf 891820486144081988) (lf 10537246859)) (node (lf 65424633258007) (lf 10469900316) (lf 65424633258007) (lf 65424633258007)) (node (lf 104576584825608357357961242) (lf 129755190755364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 7305676342096147333132) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838659591) (lf 113260637044800) (lf 5838659591) (lf 5838659591)) (node (lf 1564855) (lf 9150485882748046737466) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 945863686705791044) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 8707709960891962720276) (lf 3219847) (lf 3219847))) (node (node (lf 103914386186389) (lf 376848) (lf 103914386186389) (lf 103914386186389)) (node (lf 14564270277) (lf 136354475212896) (lf 14564270277) (lf 14564270277)) (node (lf 8255283307) (lf 1062977068226936936) (lf 8255283307) (lf 8255283307)) (node (lf 3506479) (lf 990902974870536228) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3309929) (lf 107759924707384) (lf 1105927)) (node (lf 10994736881380117200906) (lf 117657945423896) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 103367511432038939215151174) (lf 1004393986301149204) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130803) (lf 1044942872669356040) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706439) (lf 107212584779800) (lf 8707854102468317904964) (lf 13892706439)) (node (lf 1405158271937331224) (lf 12482723886) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 53332555816989) (lf 1004418176765280294) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658419772) (lf 7969840193544191967244) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 31337759285257) (lf 1135017068199903304) (lf 31337759285257) (lf 31337759285257)) (node (lf 1459221259681833026) (lf 1117005965339246656) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7315693637) (lf 909835989198389318) (lf 7315693637) (lf 7315693637)) (node (lf 3195149) (lf 846767993437601828) (lf 3195149) (lf 3195149))) (node (node (lf 221199) (lf 123151745286160) (lf 221199) (lf 221199)) (node (lf 15772377291) (lf 9298276029010826690656) (lf 15772377291) (lf 15772377291)) (node (lf 9224444023324234301610) (lf 1062926485121237000) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506491) (lf 7305676356389798494246) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13745036271623) (lf 3277173) (lf 1062970465587003448) (lf 13745036271623)) (node (lf 61026049810471) (lf 1134990677303492632) (lf 61026049810471) (lf 61026049810471)) (node (lf 53332287348809) (lf 1062954525352886292) (lf 53332287348809) (lf 53332287348809)) (node (lf 70926621122665) (lf 1044953867785797640) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570453523) (lf 1008895937198424092) (lf 990900777458040902) (lf 5570453523)) (node (lf 102816351084699) (lf 1008923970718318638) (lf 102816351084699) (lf 102816351084699)) (node (lf 794719) (lf 122607492333618) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 8707809035685718540300) (lf 2105591) (lf 2105591))) (node (node (lf 118757994471572) (lf 1597552) (lf 118757994471572) (lf 118757994471572)) (node (lf 98531217785703672605851654) (lf 117661166649416) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 990902975072010314) (lf 16040927463) (lf 16040927463)) (node (lf 3490073) (lf 103358120001572) (lf 3490073) (lf 3490073))) (node (node (lf 1564815) (lf 123152819290128) (lf 1564815) (lf 1564815)) (node (lf 1613965) (lf 105015306240008) (lf 1613965) (lf 1613965)) (node (lf 1957999) (lf 107756703219720) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 1062940779310055462) (lf 3342661) (lf 3342661)))) (node (node (node (lf 10403029131) (lf 3383707) (lf 8560199080687033729084) (lf 10403029131)) (node (lf 8929061901273685835922) (lf 900805692213428252) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136903762043033) (lf 107758515421220) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153058410315186392) (lf 8707529812508821061644) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 151734483877909) (lf 100066497396790) (lf 1044953868591235160) (lf 151734483877909)) (node (lf 1548475) (lf 9298059833138968330294) (lf 1548475) (lf 1548475)) (node (lf 123709890961569) (lf 118753161895992) (lf 123709890961569) (lf 123709890961569)) (node (lf 8658067569) (lf 1044916484390027284) (lf 8658067569) (lf 8658067569))) (node (node (lf 14698373275) (lf 702645106632753168) (lf 14698373275) (lf 14698373275)) (node (lf 40136939708425) (lf 136353267253326) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642313) (lf 122609640308818) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 1044938474622779428) (lf 3309861) (lf 3309861))) (node (node (lf 15100813465) (lf 819738698689396760) (lf 15100813465) (lf 15100813465)) (node (lf 131405532717255) (lf 129755190755336) (lf 131405532717255) (lf 131405532717255)) (node (lf 1657395039200723048) (lf 909820588183601160) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3539279) (lf 7748524317148222898218) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138823) (lf 3408225) (lf 972880879511109688) (lf 1138823)) (node (lf 10847144912192639614982) (lf 10201071640) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 981902380672499858) (lf 972882532268441612) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1675405039932162148) (lf 891816085010481160) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1155205) (lf 117660831105040) (lf 8707773037675025088580) (lf 1155205)) (node (lf 93696104730988573316399126) (lf 9150566931048665137180) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 121510733439131) (lf 7785406500) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 7453286323483111211020) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282175639) (lf 117658683621440) (lf 12282175639) (lf 12282175639)) (node (lf 11806492703664705601568) (lf 138550948364346) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892547) (lf 990899682979577924) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 8707745989688981749780) (lf 3285391) (lf 3285391))) (node (node (lf 121506840682645) (lf 12214255632) (lf 121506840682645) (lf 121506840682645)) (node (lf 1044953874296258756) (lf 138555109113976) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 8255266891) (lf 129750157590623) (lf 8255266891) (lf 8255266891)) (node (lf 3326259) (lf 115456506216484) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 990900775847247928) (lf 4764803079)) (node (lf 129205167022219) (lf 136349643374616) (lf 129205167022219) (lf 129205167022219)) (node (lf 135804250415315) (lf 882810540257738772) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880279) (lf 945864778902454280) (lf 16577880279) (lf 16577880279))) (node (node (lf 1224988445433233416) (lf 981891931351760920) (lf 1062957271984472132) (lf 1224988445433233416)) (node (lf 1531963) (lf 138546787123246) (lf 1531963) (lf 1531963)) (node (lf 1567305453124927516) (lf 105014501474342) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 1153060609606910172) (lf 7748515293456293724172) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 48932092846089) (lf 1008919579315667022) (lf 48932092846089) (lf 48932092846089)) (node (lf 178127595151426) (lf 917568) (lf 178127595151426) (lf 178127595151426)) (node (lf 6778560549) (lf 990900782491205702) (lf 6778560549) (lf 6778560549)) (node (lf 3326221) (lf 91267250044964) (lf 3326221) (lf 3326221))) (node (node (lf 1319067) (lf 1117002666804314128) (lf 1319067) (lf 1319067)) (node (lf 120410416439435) (lf 12818571300) (lf 120410416439435) (lf 120410416439435)) (node (lf 13429788193594314408036) (lf 765693303332175880) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3375425) (lf 7231970444888118886438) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1188989885118226438) (lf 3375481) (lf 7305793462074738245692) (lf 1188989885118226438)) (node (lf 11142328850567594819598) (lf 10469359644) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48934106505241) (lf 105014500835364) (lf 48934106505241) (lf 48934106505241)) (node (lf 66528305946681) (lf 1062970465587003400) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013707411) (lf 1134996726765027356) (lf 945866980207509578) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 7379535399074901999670) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 909832140035276850) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 8707836057283482812428) (lf 2056439) (lf 2056439))) (node (node (lf 6107144219) (lf 981902379597906006) (lf 6107144219) (lf 6107144219)) (node (lf 127008023060679) (lf 136352864600136) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 1062960575552520266) (lf 16040911047) (lf 16040911047)) (node (lf 3490077) (lf 115454224302116) (lf 3490077) (lf 3490077))) (node (node (lf 2214830105) (lf 1135043453861691408) (lf 2214830105) (lf 2214830105)) (node (lf 15906611397) (lf 108864469516296) (lf 15906611397) (lf 15906611397)) (node (lf 7449960495) (lf 118753161674760) (lf 7449960495) (lf 7449960495)) (node (lf 3342663) (lf 972870983906426922) (lf 3342663) (lf 3342663)))) (node (node (node (lf 13624270987) (lf 3506559) (lf 8707836083671761879100) (lf 13624270987)) (node (lf 1458324) (lf 1116978477548437532) (lf 1458324) (lf 1458324)) (node (lf 136903761928345) (lf 111063492804644) (lf 136903761928345) (lf 136903761928345)) (node (lf 8389615723) (lf 846753699786424332) (lf 8389615723) (lf 8389615723))) (node (node (lf 86321931657349) (lf 963870386754863158) (lf 86321931657349) (lf 86321931657349)) (node (lf 16980091067) (lf 136351656640566) (lf 16980091067) (lf 16980091067)) (node (lf 9445746397716005191840) (lf 127558314950712) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 8658034785) (lf 7231889370199221420052) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537051025421) (lf 10200743952) (lf 33537051025421) (lf 33537051025421)) (node (lf 57730333745221) (lf 1008919573745631310) (lf 57730333745221) (lf 57730333745221)) (node (lf 13282196226605860044872) (lf 1062968272133914712) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3227943) (lf 972885277557686308) (lf 3227943) (lf 3227943))) (node (node (lf 319523) (lf 1008889885857529880) (lf 319523) (lf 319523)) (node (lf 1843407) (lf 860268902083624972) (lf 1843407) (lf 1843407)) (node (lf 7852679251) (lf 93466273333256) (lf 7852679251) (lf 7852679251)) (node (lf 3359063) (lf 8117477213021594533930) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 103361878130744) (lf 1335435)) (node (lf 1035927981061849222) (lf 1134990677303099416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1761367) (lf 1044940126306500620) (lf 1761367) (lf 1761367)) (node (lf 8121147507) (lf 1044938474622779400) (lf 8121147507) (lf 8121147507))) (node (node (lf 3154255887) (lf 13087146000) (lf 8560235113882099269700) (lf 3154255887)) (node (lf 1107989974220161190) (lf 1116978477548830748) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 138003407855771) (lf 105014500982822) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732084797) (lf 909804095509299212) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12282159239) (lf 136350381572160) (lf 12282159239) (lf 12282159239)) (node (lf 581699) (lf 9298276008120105762874) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1044957722250641476) (lf 1990819) (lf 1990819)) (node (lf 3350935) (lf 909808496374530068) (lf 3350935) (lf 3350935))) (node (node (lf 6936696433977169445004) (lf 900822184887795728) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175328519692063694914) (lf 9298167937122211463254) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040960235) (lf 765688905285599240) (lf 16040960235) (lf 16040960235)) (node (lf 3522871) (lf 118755041148964) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 972888576092618808) (lf 4765048839)) (node (lf 1941675) (lf 9298122867041077215256) (lf 1941675) (lf 1941675)) (node (lf 135804116164807) (lf 909832138022010900) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577650871) (lf 1062958370958917640) (lf 16577650871) (lf 16577650871))) (node (node (lf 1204243) (lf 1135014318682636312) (lf 909835984165224518) (lf 1204243)) (node (lf 32439015923739) (lf 1008919572671741998) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353243) (lf 882798991828877354) (lf 16980353243) (lf 16980353243)) (node (lf 1139548160517701820) (lf 8707745985290935238668) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 84628054252200188107210760) (lf 14362894422) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1026930679425286276) (lf 123152819290176) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 129757943210180) (lf 1062958376529264710) (lf 129757943210180) (lf 129757943210180)) (node (lf 3490065) (lf 909820588183601188) (lf 3490065) (lf 3490065))) (node (node (lf 1826977) (lf 14630469648) (lf 1826977) (lf 1826977)) (node (lf 1941707) (lf 118760074371160) (lf 1941707) (lf 1941707)) (node (lf 1639378441600868452) (lf 945837291111350280) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3506497) (lf 7969876236634862157862) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1812045835) (lf 3187075) (lf 8117450201319434911804) (lf 1812045835)) (node (lf 11289920815357227327522) (lf 100066027552796) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 66526963769369) (lf 122606955348004) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445950812216) (lf 129750157590536) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 12013756563) (lf 113262784528430) (lf 1044946172009840714) (lf 12013756563)) (node (lf 1548349) (lf 12214337590) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 1044957721042681906) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 1044912087149379596) (lf 2023663) (lf 2023663))) (node (node (lf 10537361555) (lf 123158389456992) (lf 10537361555) (lf 10537361555)) (node (lf 8486466157489772093634) (lf 8265123239698251857992) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15503777959) (lf 122609103437898) (lf 15503777959) (lf 15503777959)) (node (lf 3440927) (lf 129749620293668) (lf 3440927) (lf 3440927))) (node (node (lf 2214797329) (lf 702645109048705048) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 115461539381256) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 7784923144) (lf 16040943823) (lf 16040943823)) (node (lf 3195211) (lf 7305793452179133595690) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7453250302387237781643) (lf 119859854393379) (lf 1044938475428446268) (lf 7453250302387237781643)) (node (lf 31339772796967) (lf 9150485866255372320796) (lf 31339772796967) (lf 31339772796967)) (node (lf 1117012018962432152) (lf 122609640030244) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8255332411) (lf 990868890009763852) (lf 8255332411) (lf 8255332411))) (node (node (lf 702645114753925252) (lf 107214598438966) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 16980091037) (lf 1116992771199991862) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 882810542942093372) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 8707628896098669903892) (lf 8657838145) (lf 8657838145))) (node (node (lf 33537050976269) (lf 1134990677302771728) (lf 33537050976269) (lf 33537050976269)) (node (lf 12101532535098123534404) (lf 14362214486) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 15638257865) (lf 122610042962008) (lf 15638257865) (lf 15638257865)) (node (lf 3162411) (lf 107759924707364) (lf 3162411) (lf 3162411))) (node (node (lf 1400995) (lf 100065759117336) (lf 1400995) (lf 1400995)) (node (lf 1728595) (lf 860278797688422412) (lf 1728595) (lf 1728595)) (node (lf 7718199347) (lf 1062947375842476040) (lf 7718199347) (lf 7718199347)) (node (lf 3211609) (lf 8117540263416377835562) (lf 3211609) (lf 3211609)))))))
set_option maxRecDepth 524288 in
private def p30860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12821dcc32907710a7e187829e85470c3c15142a5861e0a9220ac32b08290b7618682dc85af0c3416b42d5861a0b5210fc1fd043d443e0ff910e883b0cac20e44178656105a1b2c32706c9112e26d844a8893136c224444789b6111a14ec30f05390a8618782a084df0804137423983fe08e21b3c32706cd0d8e193836286bf0c9c1af4361864e0d8220dc32b0835110e26d8442888b136c22244f789ae13da254c4d90951129626c84a48947136425144a789b2129a8fdc32723f547ce23691f2a39f0cac8e7514989b645228acc30f22b1482e09e920990321d3642d874c8ebb1d740da47fb903e1fea3cdc85b0f3548169028616a40f185c19792058f9a2142901c0c3066948063a48850a3ff15742aa8668a3fb012c1cb51fb8096157c1b351f984021a34343826ea3ef0c3c31a8117054147d626786ff09c910661958418a3e704648f051f183b60b848f7c155031147b60ee882103121d663e18758a3bb07a48ee51eb8d1a0b5a274c4cf09d147a626d84d708f1479e18781170539479640c885990b6216219ac31d01d61e0419a44198c1210628f1c161011a067a8f0c4db0c760d5c224441981c610628efc39707d20d9a8eec4cf0dfe13948b68316a3b70ca42d68520a3b3135c23981ef0e0613da16cc30d05b1475e0db81c102891e163da8784a3ab06fc0e681448347472c0f581c10345474e06c841aa3a3136c26b847ca39f136426d8414a39b15742ac86e884c307ec13051cb83d605128e4c32b01b210628e3c68d05b147161958418905f151c01b857500b220bc394c8130e51470e193838d0aa60d8a89bc5ef0f0f44dc3c351c1813e095a8dfc54b0bf60a3428382170e3e20a216dc30d05b546f60b181a4a37714a42ba51b983f2018411750c5a18a429c1ba9086a36f44341cb50c586f60dbc86251b588c22d6a8d9c45908a6115c5b051b1a36204dc0988e64a3633a8c0978e6aa35f0dec2948334a35b1b5c366866ea357046422351238642166c89191a983f201ac11743378a5e0cda385c52f0b260c740fc80610e151f3640987cca34f06dc0e0814ca34b03148a58825a28603aa3a4c8130e911e063e7874b8f6a1d2a3bbc5130a2a1a6239ec1e70df6133c2e9830b013e0adc40a881b10de211c3ad878710da1cf442291a304ae02e405d85ed0bde08942a4803500c2164c292822f0f061e0440988550e3220943bb800d0a0e085c0848627036a1b2c0a8867305b5468e2e9830b013e09528d0c6f30629467e26786fb09cd45c62969170a33b14c42c981f900c243f4116919ba25e1d9a8ccd1830e021ba28cbc32709ba136c1b35195826e04c4780519380d608b23c9c85f0f25053e0a785350a6242da0a7cf7d0a5a3dfa0a5c14b0372053a8c8c0e308390a4e1848292a31f1c4c3e35155860a45528c6c4531471462e3db918990de1e1a3a9c8670ea5461e08c814ca30b17bc89b87e8a3071a243438520a30316942f1517f82ae12428bec5d30bdd45d626781e922aa139c8b6c7bf103b207c40e515583d20c620d4c68502ba0b0a0d3c1a7036e06a2825c50722da16f241bc0c301d9081e29582068eff153401f83508e4b015c38dc7690e27218439246718ce21dbc38d87cd0e26411c29d91548e273d648ba903f0a461dfc29e90490b2243f43b58713106e16f43bf853d2092412c35383cb20891dfe705902706f645d481f83210a4619c43b7871b0f9a0cd2338c77f1eb119b633886cf0cd945d68ba917b8776409a8bcd0fd09f645de8b0876aa2eb0cb42b183bf0a7d45ce35385bca2e31aa42de516f8a0e45b6419885f104545ae3538618a2d316442dc5167863a0cda8b2c5930b710cce19985bd22c71f248b0c855106d457e3548618a2bb1f3438d915b8ede43f28aad155204d1c5e38b884f0c311dfe29190fc8e1708bc3bf870b0f8a0cda8acc63f02460a828abc76721f9455618e8523066d1f763ee885f0f89454e0c0808aa2a31f7442f8766840b07e429b8204865f0c74197514f8a660cda8a6c0c501d9452e29a8208a29318fc0918446a28f07740da84e50eb621bc40a5145864617dc062840ca2871db43a3c83f0e8d4506045913f8fba217c396513d8cc244ee3a7881f10b944ce18481050c460a54330879910de215a2dfc3950b1216ee33186650dd113ee2df84fb0b751dce2c885bc867f0c941c9833e81ab035406981d28d8315d489987728d7f1afc36686c08efb045c0a2471f8e3e1df23eac8130fa944e636585ef10da44de4378840a26b217c3ee47d18e161f42899c85f105544c62c985911e7d44be42f877ea25b1f4c3ef51258b2644923d3c71f0f4d1fd638b87f4a257151c1a7482d8aea1c3e387882c8f2b1c5c3ca47d38e1e1f4a894c3f709051fce3f088550fe5449e192833ea24b20cc2de512387461f943c15121864a0e4419f511f8b7a1f7442f8832a23b1bbc2f7477590c21dd23f2c71b0fc9446e42f87728f431dcc42f87a0a233206c88bc8470e79445608e81210049046e08f811b0049444e08a81130049444604f80ba862f0c1418b510f80ea08e2886c36507ea0d9a885c1b903820692884c1eb220f045c0a651058da61b44193832907e5440e0fe801b0a2e087a880c1bb0386069287fc36d06f60ddc71c50fd83ea081287dc6d50d9a058c16c50f98086011c0e94331863a0cc287bc1e90629) (ReplayFast.packedGroup 6 0x37607080dd03a54b9622e8b56a5c7116c51052e189620e9296fc16305e2067a96ec30d02c6074a96dc16305b54b660b283af094d4a560299294a5af058491ac0ad24694aee08892baa5ab1eac3dc522983d248a2969c4c725a307b48de52cf83ca468c37e91890f6e0c62947c763251d4b3688c80b8a5234a4405c52cb806a085a964c053027d49b60ee926ca56b4ad40c447eb8fd6206a963c09905ea46f2962c099033d4b0e42485eca583048c22452bf823211228bfc6f122fd4af6195832909454aee3168292a5730ec40b684a6a527174439c873f0fd2212494952b78e861fba95ac7570f5d4ace3d58788a563174c1058864a55f0c1c3d4871d0586040412c82a0a4ef0f9c1f2854724ee0e92956c08925571cdc3e752a9845e00d438c8782a54f1c3c3e352a58d2a08cc16d52a38e9a1eec18c52a18ab60d9291cc68b24714a7e0b284bd03494a763ab87bea537028405c5299a4b60cba933c15524cd4a5e3c385ec82bf057c0b08024a4cf0b949335295820a04fa949c3e706e217ba948d1170eb54a3e42085eca51b1b3c36b86bca5171cdc41e52898472092a943c6f305c6491a942c6370dd14a0e2ee83e4a503180c374527f8bba095293ec57524f71c3c3b452798f7e207427452778fca1d7a93ac5ab047149ce34a82daa4e30554170818aa4830b9c92045db85ca176a937c09f017149b625986f109cd1d4e1738752a4d708948d1526982aa499e33d82c4a4cb0c5c359883f0f71498e3f68822a30f11a48c3526180a602ea397c08b0aea1c3c397525f82ca48e292ec1e92445485690a85eca4b71dc43e75259a23213a292bd1890e7149560e48144a4a707bc27b5213862a484c09f525182360a8a40bc0ab07cd1d4e0ed84b3244518ae34b84a88bb719ec0aa830709661bc40ee84cf102a205c3d48753107e0b14161818903161acc358910d00c2164c2fc80c30b7220cc89787930a0e08b4130862b0bb61d8a927c117054149361cc92218ba24882925c0a107ce0dd42f75249813e491e18b922b0171491608b82a2a4870ea4251517fa2fe139a920c6f3062d48fe0b284a6a47b17441f2523b8abe0d92248c157096219e424852398752129a91bc53122ef48348bb85bca44f489c1f25235875a01fa919c8490bdd48c61d485f182de1a5c25345eb8be21b0c2f5522f83b648b637e8316a4571cfc3df52298dfe0c5a913c39907b9489640e878ea4471bfc18b916d09cd488605083e4a43f445c05d521d908a17ba90dc68b094d48662e8834307cd485e3e0884aa42b481c27452138e9e1efa908c4e7240f207442451dfa26602ea8e0c5dd04ad46fe05d91a5a26617ba8d0c679091d464e0e4814ca2ff1acc41f8816a2eb483c8b9d119017545ae3e6875ea2bf1d8c40a5147836a208a899c741109544ae2999206a247028405d511189661392886c6b10a5a1aca39ec30d0e7943de19491de90f3133c8a34333863a0cca43bc1f7237d20be1ba882e90eb0aac89948738a5a45aa438c53522bd21be296917290db0c148ba486780d6448a432c30b2381218618291a090bf07d48d2485b863a0cda42ac59b2325213e268917e908f0c7c895481f8a6a43f2103c1f5040d09760fd825c840707d41014319860a0c6212ac30b04a908be0fc822e845b07e411643a786420e9a409c1e52221139e26784e686a30c7c1a8429586120a5210bc1f7042d08560fb821484af0c2c12b4251861609421d1c32107450a5e184829684a70c2c129422b83f208aa131c1fb04c5097e0fd825e900f0c1487b4315860a0c52189c30506251f0e193910c88170c8c205434d863e0d321a7c31f069d0d4e18f835288130c8c204449189a212421f2c4d507c91d0e3e187428f831f0c3e047b18f861ec23cfc7c30f3d1e463e187908ea31f0c3a847418f861d020dac81f03691d5e40f87568fdb207c3f647db903e201a39fc81f0e7d1ed640f87da8e9f207c3a7400d8f6a00323b8c7b50ee11cde3da87368e571ed439547978f6a1e5a38cc8130e311cd64098734908b211c42247eb908e1faa3c6c8470f191fe642d87f88fb3216c3ec40d190ce034241fc86710c9200e43388028f57219c3d5476390de1d8a38ec86f0e39200643788008fef21bc3fb47e990de1fa23d4c86f0f511e664378798906320fc427480f907e203a3d9c83f0f651e9641f87a4901b215440647e190aa1f82398c8550e611ffe43087fe8f4721843d1450790be141a384c85f0e111fc642f87f08d9721d4365482990f21b2a413c8710d95208e43b86ca8ecb21cc365476390da1b2a2cec8310b39141e41185068ec320a4283475f904e141a0dac76303691d6e3b081b48e871d940da47218ebe06d238ec75b036903463a180d080831c84020400d8e3a003238cc71900191c5638a800c8e231c44006470d8e1a0032384c709001908260fa852d04110b1e18382c685870c1c16142c5860e0b12247c4d1091d10be269842e8863134c218443389a610ca1f3c4d507cd0e8619083a0874b0c841d2439f86420e7a206c3230819139626784e489c7133c27151f583d247d28f5c30d23d546ae26d91aaa3b707fc8ed51c7861a471a8e9c32b23a5483e0f3919ea2ab1bfc8aa51a98b3646a28c8c6092321453e18e914ea41b14c487e41a9860e06a23bfc31f0efd0cfe29d833e87e713741f944a189b2)) (q (ReplayFast.packedGroup 6 0xf2c68e8d3b9a760cba9dad20d1055331e9ba93391056307c298937f198e43f403087670ede1dac897873522c208b404485b90b7a174c377913710c94ce62c98591198e4dfc6a9482b90564ce41e78c6c99170e3c8934ae18a8e15ca415d3b517f2323c99c8c6d26ea322c43a8ca918e64eec62d8593077631dc0e286dd0796129c642806103f214942a3830f1792319401b8375277a1c8c396882b10664e349a485750ee60ab415584b115c14ef618f87d10a0e1c241a885f3080a02fc20f841d18f94eee9ba8c8b0a4a4ce4636937f18ee018c1e58c85047631a40c286ad2773022c9458772a76f2f4c01b8d04a76b4ce41e68c6ca7672f4c1ba8d04a763003c89353af8f064e7639a9348a6734dd4645852910ea32a45eb832f0f8e1c3c3e7872b0f8a1f441878c731792319401b854726724e341a8939d0c86196c09382ad083e320456d83fb08f934ee9ba887519520dec1b78d3aa75b04dc98e53ab95b60aac59253a98a3208e29d3c0c3018a4e96630935718f9463e8c7832ea74701840318cbd26fe34229d0c6430b114e7e197918f00ad4e763e787c70e561c3c02c82ab23754e6e9cd852b0a5231b29cdcd1d0a6e322a9ccc79b0e414e5e13d939304e94e563878570a7270c34187939181ae09ba89dd13b02794e3e995878710c94e3601b8058a71704bc98d5389806e04bc02c5387a53243f25ebc36d06f62f5a038c07104714e160308088a707144c10f529986ea4a629c0c767040d4dfe186937d8b5a01f411c48478a8e00dc0fd859321fa1d9c3b787690fa2141c394870f108e0d442ff85fd0bf601642b985750ba24bf437a937b8ff6208a9bcc5930a0d4dde3b88206a6eb088443a53738b360e8a61dcc0f1876060469b536188be2e6293ec52b24fa081a4e8c4531749272622c845f1391272e4e5897d08a627429a3c5270ca620ba8a1c4d5015606d265ac7d30e1925c64b882a912e532c638c876e99530c3c652c55f0096087a62bc12f22852ffe00b821e90eb4dcc65288751962315c9ba8bff26c21d9c3b7876b226a1cd48b083cd077632d46548531268e1dcc970c06325c2022a9bad373079e32929b9cc5726e314dc9b7d15d22cd20f641e8bcd8ee243f243ac4ab179a21d462b83cb07a20f4c1de8ca5196a2ffc6548537268e483403187670ede1dac89a873522c20e9404585bd02ae076c173924126db4a740c4536b826e01629b4c53706f24c9a9b3c06326cb1dbc39a808aa6c710845c04cb780d6166c1d24c9f80c6022a64ec4eb08f9326e275847a979b2f349b0876f0eda1d2441880eb193a32dc43a8c9b0c2e0ab464f4b1785c20b9c58b4c9d98ae327465885370a6232941eb8cb4993b315c65b853521fa32dc64d8bcd0ede1db43a4883101da21cc64e53618406315a9afc7cd22cd327664e8cb4a6b7194c30b474f8f3a1d3c09e53598eda30b6418861290eb088c6168bcd18ae21d40768cad8e8e328e3b6820290eb315c43a8531196a14dc6528c2d193a0f5c6584c9d8302060c64e487590ea32da64ecca304922ffa43acc9b18ae43f43b688310ede1d2443a8618993717e464d8c9c90eb30b45e6830f10ea2b7a5e6c0c5018632b49ab8c9c90eb158c30b80eb0dda21d40988bcca6af0c34187935381c618241374c9b861a0c3c2f985f704de038c6564c2d985a4d5c64d824317fd326e616935726b232d49a38c57196e14d41388c9d05be48349a9876b0d4e45842dc935b0476326a9aec4eb09054d6e906876f0e6a1d9c897919d237201849a482bf0ba602240ec886503121d5c3c75359848a4d5e62b830d061e328c5a28c9d01ae327c65b826f0a6a17cc87e876d10624d5c30b830d061e2c1456f82e5055629c407c8a16a6af0c3418780d704de17cc62b8cb70a6a186219fc02b067d4d5638b876ca6a74d1c8bb8c56a68f164c9a38c9aa6a345842db534f84064d0e9a18088a69b48343b591610a6216e25a2c25904e92b965a282ab15c94d2e07592010c2d4d26030808aa68f0c342c58591047201f465453458b2646e29a1c7310ed54d061bc832ea28703ac8a18206a67f0dd42a3803706a14cf6075933ba28643f299cc36d0a8e46ea99bc43523914cd621a838d2667154c1b25331a1fa4cbe30b88310ed94cb62fc8616a657174c2f652fd88b24bf2994c3070cf61d8a3ccc7990f6d491e37e81e5248d4c9e8ae832ea64b104c22552818c0e4a02359c67b0d654c8e38493218e8a03aa98fc563072d4a0e0559282a63b14d498dc0590e371c6c87e5319806a01648c78330a62f078c09e874d103213a298ac16f0d2e1292989c7050cd54c463829304a61f48ac18c530d82aa4c2e33d82c2a613130c38185cd05ee1af2983c6f1095a139a982c1ed09ed4c0e37f9300a537079c94d530183ce13a214ac62d02220a5297fc4b303154bf6083862108614bee3b88760a5f3096413c52f78a6e0cba3cfc79f10412e8622f845317414bd608d802504ce0a82979c26b05b14bc62e885ec8eab21143aa52ef89622e42976c2ab25c704143118294a36b46d4829865721e946d6329865b20a946ce22c8b7c94772e745248a2508aa28ea5ced1b3236a2e7251ed2e3146d288e511845d14794bae2e88762a5d3048c225517f895a27b25aec67922fd288e9748b5d08be288a974c45108a6289a51ec45b089e28f2973c6210cbd) (ReplayFast.packedGroup 6 0x4b2a38fc71f0ec14ba62a383750ae94b4e3ba90fca58703ac30b840b024e4b0a8a5c5f7018a07d442f914b024e1d9c3b687f11062102c30b92c3883e190c23f4825904a483294cc74b01d54a1e36b86cf0d71496e31f92e8a23f018c2c8911f0745363e17c92d2994708c40b582d484bb328c27e90fd0ece44bc3c9825c9947097c3ca8ca28eeb1dd43b4425d84be09742818007045d356e29b91669aa71bfc2734071a6e201c269dd2410e3a1eda69bc7711a2d34be99d80ec9a2f14dc87e4cdba286208a66bc27f05652b66098805880e3060c636807118c90926418883880cb1be418c403983ee019401c800c80e33184034827f17f2335c2978c8f00e2316c56c82b9049231a256cc30d061e2b6266bcc6100d209fc5db8cd70196031c181830f15562b7c4cb809f03ca4a4266bc06904fe0c341878c950bf209843c9884d0c322aac4cb8adf15b2027c0f2928698fb1c7c3e74183830631f464a4b0585ca2c1263ec18317f2345c0c1935718fa336c5fc8cd718d91fce243840d0fe60e9266bc5f719ae214430c86a9048631a268bc247191d336e0c18cdb0a6631b266dcc950307060c29b85351a51060e9b7818299af1f348a74cd585f609ea661c5150a1a162265dd16722c616e2654c2ab055a2b7a61dc5530b112fae29c858883072fac6048183186d304601a812f00a9060e1238d230306090c67f4183a6ae343c87e87670ede1dac897874922c245340c18d1707923424608823d197930462c985bd05ca46a25f5d3930be609c49b78c0921fa1db44188cff1a52091c4388d2297af0b8c3094bcd979a214a4f7c2a9055a27ba5e7c82b00d121d601a8058908f195430b482b8416088a2d1c207040b4d7c3b74071861a168c038406990562fac2958bcf17ae0814103876f0f9a34ec0348c08840b2f5c5e7884710562fac295887519523044661937f187633546688cbb2532081261dcc1119860efc9bf8bd710562f3c5f5852b03ea21d46549357040e1d9c3b787d10f9a34ec68293b727664e8c6918d0f197a0c7c2a383510e32164c61d4cc397ae20ac5e78beb0a5634241bd8c1f065d30465eb882b179e211c5f5852b10ea32a40318c11198633549c38cd099870c845eb882b179e2fac29581f510ea32a49ab82070ece1dbc3e887cd1a7634149db93b31a46343c2a383510e12164461dc4050a0d3046031832117ae20ac5e7884717d614ac0fa887519520c0c2d882070ece1dbc3b487d10e521f343878d3b19a234145dc93b727664d5c2a38351069e4e3438480570ae615d4687810b0ba20f8c0ef80cd0dea06d49614bd79056211c5f5852b079a0f3c1dd83cb17ae33846018cd719b62f7e2c8806321fa1d9c3b7876b226a1cd48b0925a97af0f2c1dd83cf079a20ac5e78beb03ea21d4654830d061e4d5c10387670ede44d439a8bdf272609bc05f801d0032087c289823917ae304419080630e32022c01b8c3a982320ac1e683cf07760f2c9ab8beb10ea081c3b39135061a0c3c5ef826f003a006410f851304722f5c9c9876f0e6a330c6a68c0f187d2f7e4158beb10ea081c3b591610ece44d49ab83cb07760f3c1e6830d061e14542f98519043e005c11c8bd718222f7c6618d4d1ab6332e2c9886e982335a46ab8d8519963006031859b1b1d2f7e415876b22c21dbc39a8767226a2fac29581f510ea32a4190859100c60e942de8507011612c42a38d3697af308c60a8c11183230042c8806b1b1d2f3e5e7935717d620ac1038767226a2f5c1e783bb079634bc6a98bdf178a2f6c5f392e180c6363e24383a49aa716445ed4d2f97ae0f345f74c0f83024d225e7c847179d2a9e1ba938c908f354c1e78aa71aa620ac5f5852b10ea32a41dd83cb21fa211c3b3876f0ed6303c6978d37226a1cd48b08d8ea4b70e9404584b10ee5211e553882b17d614ac87e8847178a1dac8b0876f0e6a1d9c89a8d5307960eec4158beb0a562f9c5ed8d8f8ee61644970484790562fac29590fd0ed21c3c3b591610ede1ca43b387d10a8e0c7c6a983cb07762a9c1818375006e4e342ba8351024e1164321841f09a6211c6c78d711a9233143b9823b0d5a34026c7cd53071e11fa553cd8f1aa620ac5f5852b10ea32a41878d3f0a8e2fbc1ba8037270243f43e8876f0ed20d441a787290e1e4e3402b85750ae6116437a85d11aee4e3c1c78aa715620aa467c4d8f879a354e6a9882b17d614ac0fa887519520c0c5eb90fd0ece1dbc3b487d10e521f343878d3b1772341460493b727660c7c2a3938d27460d4402b857503be041c38480b30196033c3a187fd25f92f5e4158beb0a5643f44158beb0a5621d4654876f0f9a2f5c5e94d818cb615d26a9cd5317a601a65f58875195234142a38bb9010220ac295830306ea00dc87e87670ede1f4489a872906a20d3c9c6805703be041c05083d507820f4c6918d091a2e4a442c8848d00d20e926a9c82b17d614ac87e882b17d614ac43a8ca90ede1f345ebcbd7065d307e92d820697d74dd45f58c1f1aa6360468e8d3b0f9e1dc487e882a9b030f3c60f4d5390564dd49cd853107b6363a60fd375183e363c6a99375079a4e6a6a9d375183e363c4158beb21fa4dd43b787cd1a760f3468e4cc780c60e8a60fd375183e20ac5f585312672331c6a98063276a1d9c3b7876b226a1cd43e69161074a022c2de84b11b02))) (q (q (ReplayFast.packedGroup 6 0x136c26c832b2322337c2fc8147024e135c308864316f611f43984c21820e078c22986f124161392120cd950a66459c3e287f10bee051c20481270da61b84398866923a1051e3c08d55048216440a38d1f1842360c9828d67090e4d6c6ca85f7081a001c1d293a18fba216a9adc7f50f96216a982c241028e347c26d84d90656464466f8df7189a030c94c885aa2a715042835141a2820e92610c4d709b2454c2658173028e347c1e98c210f023554031824110b649fe3e78737011545769828c4ca2a71a6c0a38d1f0f02355493f8240828f0f2c0a38d671b2a09042d887811aaa1b6c36984d91b061adc24383478d4e2e2a0a3cdf7068e073426d81bf09b2105c8e780130a1a449c1c781469b2700ac6454c8d8e2e1f2a120c24118420f546c942419b2636541208d8307ae347c646853522ce14d48ae4d038d363326265817301151cc626b84d9170a1b4c3708d750cce11445c442419b261cc466487811aaa365403183cd1a3e14cc8b387cf0e6e022c0c282411a051cc66ca87811aaa1cc43b5881f19191cc62cd80630e621f849708d671bee454c626523b9bee313220ec51908391e0626d84d90f02359c26e923b0772007420b5299a5321f3a91dc7811ace14648e7520189ae13645498b8b095e2e4269ec83b0f9a0cda3c0c7811919290626c84dd0b5b01f42d683b88f030efc6c9878106460cdc459d3b30f9d1e061dd8d1e88531a6c2654401885610a41f183e1228d0d1e91d8d7509ae136c23d84011aaa0d1c1c48d3c88030ef452043478f0248046b393a11a3e4d6c61084d709b648ec6ba847b06d229041a383d11b250d1e03183230a5e164419787c50f9a44d49c083a5068e1004459875ea7430f2c5205201a4024d6c610520189b2473c28c84dd09b6105c00e83b91aaa0c8428a8019232e34f46fb8c4d0832337c0fd80bf09ae2904900869b099605cc03180e70e8a1c2401b8beca6b70f4c520523b889a48ea982cdf71acd480652092011b260ef41e58d551a3e49fe29791670f9245843b940a5814a02a4384523b8f021b4c26b86e11aea199c51b8451146548061e88a409b8f136c26c8dc699ef136c26c84dd06be0d8428980170771290e90086189483360c36d86d30dc213643348a410d760bfc91d8cf7148612bc4f54cf799ee1b4c37086691b2a195c8e88d74a477135c5194b6985420a8c1348a4584361482520cd8309ae2a2426c8a30842308445b48a41096629125b4c4af0962292a544ca33095a28e249ec0ab24fd1e063c0893d1a3e0f2c3c0c4d909b62dec26b8b7d0db61b4c0df81c71b0648ec257878115122da46aa84871ace37dc0d083d50d6d2da66c184db09b22dec26b8b7d095e2a2491d8781037e071c1e08301034924f649e83bd1aa924f625584d909b62dec26b8b7d09ba2da449e839d16fe17441e883d31b26308419b87cf0e6e487437d808703ba49968e384e6a477136c26c84ad16f51e0626d8b8281d31e0407447ff8ffe1f1a393c7310e4d487637d920f238f481c2f7517f8e621c428add21d0f791c6e38d805a973b190c26b84db08be2e72723c0d9083937de26d84d91bcf036420b4dc78656464265dc703098e4c125f1ca9313cb12b454549cb8d2e05bc16d49c985ce0b9450348518de619e493247f38a5e32ea2fec5fd0cf6098a2aac04b24750d2e17991c6842327948bf89e683534a9c2b940a79392272a020c50700c207e489791b9045a0c8c3f88709081a102c08780a704220d2c0d487ab00810f162aa8ddf1b8e03143f983c51c911fce2aa8dc70fe6060442848738aa60d8a3f9c0630aaa1fcc281808b0e5a44d41d2848710a30f2c72c484f8e8e1cca3f9c5550fe639240318dc7018a0f2c72c8181090e022c20687f10e591fce2aa8ddf1b8e03141e2c3c50786397c72c8531276a388c3f988258e6a456a3f9c181269208ec6fb4555879a371c3f985551bba17dc41288510e9245340c093a0904b21cc9d045558a8217dc062833b064607d429a85552296483441287670ede1db43f885070e9220c4205840d0b1a16442c7914d10e6186430b84d3109e1a8c22c86210fb62f8c41145558a6a07d4062833b06464d6c9de8e5b0aaa154c6f38e3f007e1c5403183bb1c8d1fce6e3833b0fe6377429a93bd0eda43f29dec5f7018a20c43a387f50c2e03ac205864308b2049c20f93bca6b714d42fb80c5040e1d9c3b7876d0fe21d24418840b01d6185c9ad841f024e190c9dec47f1ca11fce6e385f7018a0cec29687f32296483441287670eda1fc4418840b10e6185c22c83cb1c991fce3f9852d1b8e0cec6ed83bb0796374c6ec80630b2206043538487074a17dc06287e70fc61d2c41887f501d2184420581270c86194c20f847f1bad4e861e58dd88fe74ef49d083cb1b8e17dc0628dd90776374c03187f2a77b4e842c883bb1ba54e8629685f706760cf4906876d10624e8430b4dc78056371c1e693bd1b8945e63539178a77b00ac6d985f70a6a07d4007832307760f2c6de8dc300c61644353886f090e412c419854127794efe205800306a14ef619191350fe2141c1d3840907be0d1c20f83671b754eee0bf914ca76f1a2c25053b582fe34ba9d9c77124194e6e031808880bf0c8c066805f0e114e1e241863308f54e060319374a6ff151c1ba8037069d4dd62c883a2a6770dd486353398a92) (ReplayFast.packedGroup 6 0x5f427084b6807b033429391670f9620c43e287d106422ecc26d84cd09b2121c2458c430656464461881fb0bf24cb4322864f0a0e16541cd88230ff60d1c217843106da00f41a7434789ae136c26e8b73095e2a12066c4db09ba15242a38c2f23f630f2064cc55189600e436984d70dc20322052cc5500721b4c26b86e1014a032662386670ca62e6c5c784af1521029629380a5188617dc1c780cd187a151c06440cd89b613741af8541019300241e6859118a5029626d84d9239e105c2868013191500364a8800d014a30d436986e10cce1b6c36984d709b22e245c784ad172e0f3435b40a592a200340528df7186a135c26d84d901922dec6bf40c980721b6c36984d90ca6358c24383cd0d6e0d1c6bd40a58072357c06480a50caa33aa064c6d30dc230d433340a58072029461a8d4a814b37dc6a380a516ae0df45ee40a589b60e0c9b18d30801b254401c8df7173a0c74294800d014a351c6af85f722ce1f14064850703ea31ea064c4db09ba15242a38cab23f634c2052c0390a520c746fb84db099a13740318403177a35bc066837b235e02943e287cf0f8e1f4488d91350e561cdc38783a50746021c24580c91a6647ec6578549006a4ce410a93190aea15cc31185d3020a193c5cc40c98a8e00dc1f080c888074b84200c7dd22cd03366fb8be0801b254432c8b9d007237dc27f800d1a8e35bc2ca859717c214a48b387c70e1e1f3c39587c50fa237dc5de84d7099a13741bd83fd071234cc01b80c986a215d402c86450c9e4dec97e40a586f614a40188488801b140c4a88659173a00e429484cd22ce1f143e787d10fe21cdc2008bbb1abe2f741bd800d081a001c00180c9019a02942ea808708061226059939e88074adc1f2408782fa02d404340a589b213749bf85a3169900361bd8bbb0a52459c3e3870f0f8a446c3e884ff09b6133426e8681091200349bf8d3123f632ac01a9339042a4c642ba939f0ae6188c2e981050c9e02cc05a9146801b1a041bd8bbb0a52459c3e287f10fa21f3c282831d089a13345f68b5b0806003405280610b392d6e26b84db17862d6c2d1c3891a61003626d84dd0806168c0068d31006a47ec655459d810216725f6c5d50d0214a48b387cb1062140c25686110c8a193c3b18823102a2fb40d584e88b3b17541ee85b10b392fb63f683e48ea31d444144bc38a0613fc9df45a388060d24384440192a22e7401c852922ce100460f8c98880325445ce8039080214a42d14bb5a4b202ea200c951173a00e424384d908022f2c1bd8b508803254432c8b9d007214a48b387c50fe21f1c38784ff06d215d422680390c9e19142818bb508022f2a5cec0391a1a34b45ce865519c90026243832125c21f8c3f287f50ebe0024206478189b613742a48547194e47ec68344018b2a13342cb88230ff620741b4848700c6135c26c84dd08121034001810b019a10cc3c084e908022dd23c0c17d016a1e040434b9d9bee344424386d30dc219a45cd465992a200e436986e10cce19646868d2d1a2a194c5cd84871bee34425cdc4d917112e66246848b228d196637086d30cce254401c852922ce1f3c3b886591732194c1038c828cb300e432c85490a8e313232cc0391afe0ddc29491670f8a44d46af8b9b0f8e1c3c3e7872b063a1b843698667173219643258cb317da14545e18341072e2e749c68bf497872f0c88d8039099a31346a281f70a0e166c2ca859710521e448cb802f17ea15cc02b91a3042932ce6bf84d709b613645bdcd6f090e2e142288b7a989b136c26e8cb923f635125cccb991abe37dc26c8d6f090e2e225f6c4db09b2391a5cdc4db09b2140c2f992e11c8e35ba5ccc52909ae13648b387cb10622e245c784ad0c3525466c68df71aca17dc01c8bed0a4e3544031832101021b4c26d86e109b22e6c1ee8d890b2230d43338d730ca62e045c48951080610843b08b99001930d636986e1071e19a48f44b9b97360f3468d4b9b8a4e2e6a5f6c4db09ba15242a38bc1996647ec69c4b99973234e25cdd167183e32225ccc4db09ba47ec659803517d12a2e90385ec8b3b0f943f6859c93a3121c4e88c530a4a164497087e70ee2290e87e8c2a93a327440c282451869274626c8a8a906f4d24955885a901321643b247818e4e015a0a3c5f71486453201cc0390f02355201ccbed0072347c0a381271012360c39881471aea2744098848722b91cc626b84db0e61202601c83cb1a3d201626d84d9082e473c00c8515232d1cc61c7847a8e4347943304039828e049c26b84db0072190c8e88d750bfb117c8d940399b2a00e42fb82418a6605d69029166807305d46ca853322ce1f2c41887c50f261f3c0a38bc109b6133426c8d670656464466f923b0bf21d2c299831d106e030c30c861703ae055c2fe826304c212c424782e5020a2014404879b0f621d0c976803924d105d66ca853322ce1f2c41887cf0e961f143c9831d028e2f0426d84d90482359c195919119be07ec2fc87311b0637dc62688370186185c0eb817504c21c8425986188e43135c26d84cd09b213745cc8b7502224bf405287f90e4127460a386d309ae136c37084d91aea199c90589d11735482e26b84db09b24c12398cd950f9620c43e7874b0a661cc434d920aa60b11649b0520b89b61364195919119be135c6fb84cb189a05cc41b47319b2a)) (q (ReplayFast.packedGroup 6 0x20743f684e309d212ac0d5922690c3076c17388609a7b200c3dc4825904a4e12698cd31211a0dcc8544d3186de0de48634d1f9f860dbc7e542c9859209da67dc6d90da21ae267bcb93166e0aa457a4ceb88aa28ba66fc1e124251c8637b8720999333245c942dd82de0b72666c623227a312a664ca3508be2e3265cce4f21fe38aa659ce411cba0db47194caf809210f41b24a3d987228f2655c623020a451a649cf511926372a3c1c7290f051f563bd87d50efd32866508cab1b9e0dac6e84cab86e60de47ba4ca79bbe0dbc7c54ca19bae3ddc1b78f8299270dbc7a94c8b868610ca63ec37506f64232403d1f522da201a63dc65521e11c8622d872109d1317e311866098b345ac8a74809901219820d4c1a9065d315e63e832e81db03b4003808a90af215c32f43338a5e0cca5cdc63717353156030834696bb12b45ae4c538ba64e3a626c1dd25fd312e0ef9294988f07949244a858a9e2a12423c1dd108d1d7e0f3875e988714bc3b94c418616450a61ec4af25dd30e622f92e4986b07949374c3183ce488a4b7c11f12dd30be31b932497e70b949864bed8d1a4c225f1c4c125b12f760ed9240978f07b494f4bc3897e48e25dec1ef230d2eee260925e90ab07e442a48078dfe201a0fdc52903f52ece0308ba78b2608b25cec53326812e6e28f851d222a00941ac8448973318fc9604b898a9e15443744b7b8c460a4a3f5c4e70fd60f9a5adc1650949103e347840e969b01241b041a1838206e40d0440f82ca103c26084a4950b167c29c85209493130420d4a438aae0d8a4e8c04503a525be10c82a292a3423484786a7211121b60f0813c908f12bc272480583b607940f0896e8fbb174405087bf0f7a1cfc3f68845249602ea3c0c5df0a411d7e04f92cd241d1d4637f886c8d0302842e883e68ccf1a3413282f305b2070414e46598ba24872322d113028917560ed92708b470aa41538a488b3b17e41304597969e114c5a94595818a4cf22b9cbe31519141626d84d9239e105c2868013224d13868cd91a8899b4ec41b044898a56315c001938a880f136c26e838506bd02a62a48547080613e462680a921fa1db44188406885f135c26d80e523aa11f2206c4d709b611ea203c4f90a02211a201c4db09ba339c8fd8ca08153136c26e80a887c71cac3eb43e1806a4c6a1d1c029224d0d260fc852526f103261a48aa0801b00341df80c8868f061404540c9868e03240068a4118be0ef464483a3077631c21d1c34f19310d4695391ba869f0c7469e8cca868f032464940cb8bee185a064c00d00720324065852b068e43f43b787cd065e0eec693434786d233dc6a1837517e503363e787372709032e00680cb007214ac26b84dd077a0eec06683470ede1f341fe8369065e346c6658d2c86932e9c2578bac866f12c40bec4b317090336295883c819700340648a4100720eec666852b198208141a340c9877e003201ed27f22cd0036006803d0192032c01c8525066e018c2c8817d06920f2c63880cd179505f626b84d90ede1dac39a817c869300e406583478a4a43f219bc0390196149463d90fd1bee351c3b787cd066e0f2c686433786460cda0fdc37b065d05f68b0808b0b7a042e0b98428819b00e4006803d0192032c2c880630a4a135c26c837b065e0ccc3e7869b0e6e3322065ccfb1bee35b401c8d990a4e17dc32a8c93265e081a064c00d007a032c01c83d71bee08fc06440cb9bee00e4295936f007214ac0fa80cb07ae3434688878119a60c842ff82070ece141c2cd823f1981032e1eb80391b8e08fc06481f50a56081c3b3876f0f9a459c6868d2d1a221e0466083210bee166c28340c989b613746388c9918fe31ec62f831d0a5217dc8b381f90b361f1428380a98a92151c62c91fb18e902960f486ff063245b48fa403d801a310401e83cb187200e4294836d065e0f4462980630f92458426b84d9014a05cc265869b0ee5029661c80390a520db4043d27f065d00f6620800d007230f401e8087187202941eb8c52814b137426d91fb185e2f1c01a8805188607dc0318321019a14942c880a50ece290a052c709080e141a043c00d18820f446298591001a310401e84dd09b630f48fd8c2f03ee00e4066852922ce1f34190875f0cfa021c1bd8bc6810f137426d8c3d23f630bc0fb80cd0a52459c3e683210ebe1f1489a806307461f1c387857309ba136c61e91fb185e03345d984cd0bca179c3e3870f0f8a446c2ba861f10461fb41f380a90156085201ec3cb187200e45e384dd09b630f48fd8c2f019a2ecc2668c550a4e00d4031837b065e1f143e3911b226a1c3c10b8215074a0e842ba85730c4602ac2e985970c9e498c1f3400d810200e426d81bf038e133426e800d189631045d981a118aa0c840318527014a30e48b387c50f9e1f1c88d91350e561cdc38780c9089a033401e83a50a0a16542cb80cb187a47ec6178bc7006a0dec04387092376016410b81090c8a195432787510279032e62a8c4b1872149c8b387c5226a018c04081bf038e0684226803d074a165c2ca8505074203343e8832106da0f8c08580cb06a200dc5e340cb86da149c8b387c50692032c384410b989602040df81c703422742065c10b019a149c8b387c70e1e1f2c4078bb309b6133426c8c430656464461880cb02fa18848dd417d88621ff43fc87430eca) (ReplayFast.packedGroup 6 0x4ffe98780b89b331fb46cc53fd8ba24f929fdc3010b9a1afa57dc6f515f54fe617e86bea7ef1fb43c752f383ea00d4658ccb104052eb6877837521912c1e03e937d25e60092550c2e3154129a65348b06968f1bec3788b4695332e8c5d684b115314fd65b18b2305ce29f29f5c23127d54b962d392e4a7af14dc9eb527f8b6249fa490c6f712414e3e0ef938e95ff1bd457f51e98c7247a2747c2ab1d1d205e2ee8816a3cb18e48f24d738c7e35ca617c11d185d2f8e3498be2a36f2a748db52c1a582391a521c3eb14850336066832ea413078c90453c38bfa4f0c5c74b4f96a62d5c2288b4e82e301e416780df02e14fce82e88af1ed5153e2a785e2a7e30d545cc4d7f9afe2e329f7cb3514e212bc599480d901a1f229f6caaf15660b8452b53eb82d64dea9f4c45516fd2a2e37d8a8b1b3d17a62f493cc9aff35fc51a48d392160b8446952118df648442f653dfa7be4f329f3c26523d54b962ac85e29fab16442c98fd4a5b3155c1f585e2a42f4b9496c45e9a42e17a29f2d3df24594f8e6d3836d1b594f861bd836f21a54f7e90b8b18a6e701ac9b953dd8a663ea29edc035006e3cca19ac0c506694f6613d93cb04e943d629590f4a7af14bc2948fa6a7ab14ac298853721654f4e41893d18bee18629e7c48308f2046422552658df649924fec2a913f94606775812f1eb10fbe1f791809e273c4c0979026a6c7444c0a646138bee184a9a7c60926c54bf6030934ea4ff14bc0a74c1f9c4241f47b89063183e07ea480cceb1201279e4f3927ea5831bec8e3515b8dfa456c9174b1f872a088a56ec2ab15b9197e155865e93b7276c58f527fa5fa49fa61cc0dd082d276e15689da95f7391c2b791c6940315bc2f7490194424b045ab45a38b462bec1568a00914f229c4804a3d947a30e451953cd8dfa0c62457c537264d229e45382ad115d49e693c9154a797035c07f53c986de3b1a90ac6fb2429498e59c9263142d4f1e0f493c58dfe13a48b692288bd31bf42f453c39702114c51b5271a42e48b22fec5fd24e228ca5b4d23916d1291691c81231ae647a45224b198dfa17b254ec327064a0e5a4f3d2fd03c2076c4f34a69953a0b8c1738a68953b2c641708a9ca78319e40ab84b1091d2c7e53182a713d52bee2d18afa9203240445e4a6d963e0b8c1738a6c963f2a8c1708b1e9f973f2c13d4b0194a20a9c58046458aae19129dfc98313654ef61b78eb8a22307040e4807f2225267601f8216930b1bb422f91109307260c4c282e513394ed68f0852092431be44904abf8142027c55f498385c60b9c4c153b188d205229c7c1e103ae26129bdc2ef05b54de60f484e8a6df1724290536381c6106a9b0ce1306de40ba97fc11725fd4d6e07c91caa6a3039413b4fcb85de3f2a997c2fb24df03e413d49998db21b7c177899384ca49bc16c4971933225c415682ab132526664d8897d054e2662390c1e70e414cb61ae804c9873049c51e8c3908c22d4a568c45315a12b3e22f8459159d029e09380a6a64b3b0c1ba8ed493b7277c15489da914f22bc15488a692431bb45a1490192420a9c4804ca385de0994651531984d209d2986c23100fd4c262418670a60b1be418a4b0794e62c1c1728b42967f036407f4a6585c6299257fc6f70df22cfa501ca030552286a572caff15c94bfe02386e4a5fb07a40ee81e313bd4bbe4b792f49a6334c472852e5a5ca0ddc1be8e14a5cb41841bc8e1ea5b341d482e837b1c354b0622c8b4e99d733ac22b8461170133ae6758a36a56f169c11c52b5895e2d42955c55706bd2c265a38a7505ca2c2251dca25055a2d82511ca2314754a9e86190e706ea39328d9d205236549fe50c81d714e51b9e29c87808dcb1b9c36c86e50da249fa037d0cb06de42b2036c06f00da074a94fc00f002202c294ac04506c5366631083431b3210ca93fd1cd043d496688992590049068e07c81a291e3114408888f0a4e31144517434b84ca0d2c937c1c1054130e661c8b8ea4d3007407f526388be2cd292fc65521d524660ff820112320b7448148f1895e055c43c48af915e0aac478525981e60512925c5150a32178a32fc1050c46197a924c7af058549060b182f12477099416c523983fa080414f4863a65219ec17288630d61489e5f982e502aa4ad23c0c54f0b1117862f08780a44709b416c5209a41204ea909c4cb07b9482e2b78c5ea40f009c07f520586560c9c22151f584020cac3048520a3db161c33740578062015a8f4c2690541317e1548c5ea3cb09a492751cf9f0e0dbc7bd51b3a22a11228d7c6d10dbe19a28cbc1dd1309464625f84a6a2ff041c09d515d82ca1304253513ba2fe022a32fd13b0cbd450e37b84e8a27b09948ac50ff82460a92862d1ed09cd0f8e01b933f07c6015a7e5c26f04ed2bfe15682a715fd201e25982e7100d3a4e132834a9d1f04145bd470d8e261c32727c4a7094205a48e24e478df613a26cfc6fb09c536660d883e69973431465c4d9586f60dd47ba4d898242087a6c1c54724f935fe2298b7e9aeb0354092464586aa178a288c6ad0d524142287c5110a1e19122fac5f50a0d1c961038375006e1c926b9c123054535be233866e9adb367c74783751d25359e2a3857087030e043dac7b51091358e76e8daf06ea3b226afc36f1fe5355622e93009a97396c859836f21a1351e9a8876a9a87)))) (q (q (q (ReplayFast.packedGroup 6 0x32046be94470a6a2f320e7c1c5000a33649ab86dd060612946b881bd0daa13dc6b081cb039e0c3c3718271190235f46228cf10cd614d40628d65267a34bc25884b319522e92181cce307960102002cc81000a0c0c5df8ce300820f5c1ec824a977f35c40028d011afa17e440f85350d564d52181c30d26fa352411f8d770b220c0a1a3c063068d0c0e0028d010a6243f43b5916122e235f2002c2450486305c6408bbf00d20c0c6bb920d0ece44bc11d8cc500c246749a2824f0009084e3c981f70bf2030c283870904261672671d3711901334626d9284997b4a041374c6d8bee03149a542cb859609ba05ecae5149902de05b81ab017930de18481050e8530260e082d891e31bdc4784bd78d22488a5e9c84522f92ee631a866e9767117427447618ba61a9637d91c7283d17fe9a7925a8bf7456423f45b783c24a8a067c0cf0bfd166676e86551dc10c4632a8eca85d315f42c1852084bb1b5c16c422f9aea074a116d34f04e908ae29493dc842b2e0c22c8a38841b144c285858882f718d4150408582be067a01dc47302950016101876f0e6a1d9c8978bb3057e0b041268005051a0a2c04585930a62080c3b591610ede1cd491b808903b245940da86ef104500162c9853104061dbc39a808b22ee080c3b3912f176609342c985310ed645843c9911b0ee207dc412916503b21bbc0428217000a00ec2fd8760810b14042a582611046031c0da4041861e0c0c0348bb918da05ec67f823b0486091417d82fd197a302469193a31a5201046718593241a1d9c897822f0ed645843b687a50ede1cd43c9919d049a093c298800a808334a4636817b19fe090c60482451a4648343b38531047632f42c993a300d207dc186830f19a24d4c6c68d0f064617dc97980408017164c15f82c10bf209fc130800b0006031c43b820d010a076c0eb82ae810b02140f28a5a841b06d43df882303062b9c91685b683071bcc37682b082f731b4186817b197a4df411f8d091a46164429891770d5234a20bdcd2905be08940bd82b919a2060c040824b18da0c3c18693531a1e01a429a881f0bee1d9c3b7876d22361d2441887a5277630dc9c98ce30a2a34e4689820d042a190c32a8d1d17d60e345e98d050a9a4b2a10acbd705610836636817b057233440c1830f061a4d4c687881f00d21d9c88d912f0bee14d419193a303ee0834283820f0459083603484ff0452085401a8bd282f70c3c186825d19a24d4c6878c6d03064e8c03481f717720c0c67182030ece1dbc3b6912f0e6a1ecc115822f049e093427f859926460834143828500be34a4174817b036a208c18886a505d50ba6176808505d21a940f29146a64731b403482030ece446c9658bd284bb31b4034825d19c54ab69a2912f0ece48326c6c30d061e4d4c1388d0f018a30da2fdc5fb228d35460fb8035025e4c8a69cd3931a5217cca1f4d1b83c207944bd4cdda6de1ae2644c5930b792fa60fc80610e112f066448be91a360f3c5e04be9a64e2fa25e0cbe91b1a14d45e08d5121fa1dbc3e683bb1a3634e41974c1da55a0cba5e0cd8d0a6a30740318321178207d426b84dd21fa4c9c3b38d1b0e1233749e8800c9783136c26e8035006e2f029e8c39107f94c9e29b93271a730da426d84dd06f60dbc01c944f1a71455e29a91569acb14d45e693d099bb03140618cdd1b8e359293dc52b040e49ec974516da83e45b49e6545180a604eaa27c55306bd21ae25f92b882d305b40b446af90d61abaa26d34f22910ed6a248521076a129aa25c16f0d2e0b62435c86b0f820c5a0b4c16900494a76380866aa4d746249354ccd8556333218ad29d062918ae0b7862aa8931a3c3498520a88f14d435593d0a88b00ac8935269802249a2a21c4d509a201ac2cd83a6a86b50eca1a84b4a883006407f543f8cae37f2a1bc4d509a250da204c4d109a617dc20444b589a2133c25a543d8032471225ac6a7096950ee26a84d1287316441cf543780c60e8225bc181096d50d689a880aa76b0c9419c93b480cf44bc033822f02b21c222ffc5ff04c150ce32d837d0af14fee26493faa86316441d247d7a6ee1f5aa17c46f282d36660558d9884bb09fc12e542d861e18d43744ccd88c23332a15c04b285550a63198668a1f343e410f4d5f86f6357a8e7cfdf1fce0dd46f541478302051a6cad4291b2a473aa15c55f06c550a66ed8dcf06da3742998c63b089137f629a93309bf737f46fd836b1bf1180630286010dd1470631b86e90c0a112a679c0ab238133c66798cf103a549e637f9278a84f1bf493cc1e924f15096318862f0a4144ce37e8813226645f2a11c31903621eec3a692c89897079415392a318954dbe2e1936ea61f079498754218c6a4c4a8dfc1e501421bf42e891bea27f4e6c89f9380a61f4c3c05d52c983be4b22a0ec57b2839507e37d9300a83b16048c1541b8e021ada32ec6f52602206440d8859108a197436485eea8330ab48aa54178c661122a0ac2f125b500a601494138a76449a04ac0fd012a069aa08c55b0dd1503e29e9126a6c34d8481e540d88aa1fe2a05c70508ea13daa04c1e527c9501e2e98a00a80b079418b54038132131417d80f9034d1f760f286fd0fba0c5aa00c5d304ae1e1c50053f78ba617b43c3825694031bd45004d998bba4a0c9fb82568ff3174437a856f0bde210c42487f91b31) (ReplayFast.packedGroup 6 0x56149893f114e005448a82e705c2241c5f68954802b0054401832b11d610841b588af1ed123ae19393711ec9229e00a84ab200e254c48a82e105ce241c4aa868d0e02173435c4803864a0c9c195905b0842415a3ced36d28091ac63df8bdc884713440da875d1046200c2114293889a0c9c194832b24b6481422293551bf6187436b86df020207040e484a907e6229c7a582930f3a1ac445e895b12763efc46a81d702ae31044754fbf889a4d546fd88bd184213144b046b1889a481430e83270656496c9aa8dfb088a229c0808f4b05261e6c18486b1064e1134195844503920ca490286df07e6070436b84a90c3a2504498895509a219e437687651e9b17444a748a3889a37ec7df84c5114524e62e989389e970c9c195925b11e91ac62268327065611140e08329240a1b5c2548dfb26aa496c47a8953116a25041848c2109a2251c65d88cd112a075c0ab917d179914760ed81570311008e33c86f30d61005628e819d089a008c00a8327065603fc1388dfb127e400c7a69003064e0cac22a836b1e96402c80885370bee05d2801c325064e0cac802842120053d367a68421115e3d2a7a6c8af1e9937ee193832b26d5147628e82769bcb4b545f9451d9bf622d416f851d00463794255844d022e05240f79007912a251c61889149bf730844a38dfb1f93254c7dfc4611c730fec4924dfb9842251c226851d00464c4c31a8de585de09ba698c1c70dd1234e31a829e8fcb4f4c41c44e187be0ff2102c325064e234c650820526e2421a102c7e504fa0c9419388d319723284110851d00460ca41028d311c7238ac7218e0b1bca14dc13f8dfb04de0adc11f90fd09c237c271cc27d0a3a008c192832906de424c8138fbf04fe401c13782b71c72466c1014e39847e46a47f14205864a0c9c4698cb9194207d4110831b06520cac298820506de424c84d8fbf0b22153490687670a0e17dc8554205864a0c9c4698ca10a62081471547e59c720c9c19288d319720884194832b1f9234c4861836f2126426c7df83d1133a42943bd84870fca32dc11f8fe2a1870c9c46983251c7232e465082211c563794860c53721813f2671c8325064e234c65c8ca1044214c47e48e2b1bca43064ce935f0ef53f26298832506de3efc969899c9c730c9419388d3197232841108e39210e14dc7e490c7217314dc102c20524193f261938fc9065643041929087065242e41e883d521863b0c8b387c5223644d496584ff25c13026132829f053a1b5c6045253843e088a8c7c70524a5234e4698924a213174c4754c5fa31e016247fc6d70d9a19aa469c3fb122a0c9c192839727ae257c2b186ff26f2206441088590f8248a42c3822112d2317ca0c88ff1176479c884826511a54f5e4a386fb27ae4de448a53d78df60c9c19283970ac6206c42285ef0ba2174c1fa88de933b15344ce53af897e4eba9eac09f03ce02e2211c423091d4b360f392cd09cd4eee08c93baa70f11ec9c3844aa7a3079c9084a9d8b0e2a72499c3270656133c26984d5126e22c4499846926d54eee193832b08d2111244bc88924b6225a9dbd3b712c21bec4b453b78dea1bdc4af53af86520cac9db53a38ba248522edc5db24d94e6646684b3128d4dae08c8444a6ab18cc902534b84ca09d2911c4bd24452bee22d8afaa64f0c9c195811908da1112991c1ef28154c36319846724094a8e17286b2a50b02641ee522382ca4af28a1c375211117f64669143128e17f491194031169488e0ef88948bfb22542fe815102c6241c18381651282134404c81a70386253c91592230b6245f4942913701f222d2942c1b510922c6448a5143a2862452915c3270652173c2e883f31261450e2fe8099244605944a08163120e450c2e68954a4470c9419483dca28707a41719142a38f4a6c92b893ca2fb027c47145fd813217f2610c45f08a630844a98633127d44de193832b020a041c4c24c21889a114c902893e8bfb4af44a0910b034e069407280f903aa07b445a8915112a251c89b89070bfa25542568c21055a0a9c4a988f522ef09940bd4c21864e0cac610893f088a113405245fd928e22d4193832b1d261a3447a82a70d761b3c380844b129e254c2fe916ca2870c941949142a26f06940f6894703aa4af44a08325065244dc9fd895522870f742d88b5ca26f245417193fb12a9261647a925b127d1e7e0f189850f3e3a3a164c2c904f5441e22d8b38a1ff0464237814889371ba424d8cc49ddf0fb494f4e8182d64c326c6c07b077116862cf85a10dd12c762e585c50a412c2617d81a695432a3c59b8b8d100e2e52535cb09154229ac1738b1c95430b84550427985f609e2583d37d05de2c1a6bec6df0da219ba6bbd3d527ae3df42928f7a9aeb3e6c32a8f9e98f731ec8764d718c66111a209c32706ae047422384130a413586297832e9a933d743298f609a7302349344d299d0206047774d23823218cc23784469a3b077425784e69a27079c8a14d0f8c7e43fa1a8c37b06a207ea684d3af2689341609b938c9a0300d49b54cff806e0c8c3e88709080a4cfa671c55f22b2087a66cc3e928553316300841a99030fa41b147d78fae4dfa622c1ef220d305e31a9244816f48ac05b4bcd820a4e647474bbf8ba644dc8d146dd85c248ba181c2a727bd073e04c81a4800b001466c93571ac20c0c6b881cf1a02)) (q (ReplayFast.packedGroup 6 0xc94195888b0ffe21ec447888700a2088c48a8563113e03443fc8229049a0dbc1a28fbd1e623f1410185f70a6a4bea126c0a50c860c9c1958fc71e66209c7e640d189a6005418d8847044e093443180d1259618a421987fd0f821d0c15d922c81a3134c052864306360c94193877b0ef2446c38c88310ece0564101875d01a23dd47c584050a66185a431c5d3133a1dec4518719109205640da4847864a211c4ce836f22363cec8ab8fea908f0294321832706563fbc79e8ff5104f17dc6fe47f9864a0c9c3fc4331866224523fccfad06de3eba198c13b117e0a9c47688f311122364198881303c2029400a8739222e206c98188fd261a23e426981070e3a05740aa88fb2446230a271d119102504ee48a82a711ea22542718915014a0994469820b0c6a0d2c00a813b116e251c9808815231233cc471413b8276238a386c70508e247b209dc0a504ca234c10591770202078400a8cf30f161d3410288bd08e2039409d867f80a62492333c20b04ad138e0528327065245dc0e484e3126118ae18281571a7517f644380ab1121138e4cc83f28663236404f888885f318d4151418b8de21392052c0a5119a218c052833105f213242fe40a58316241c19583290c5624544a984e3055a199c00a8941095e0292333c67f128d138e19887f906624ebc271867f12a600544a088cd108e251a271c331275e19fc4a988152312218c271870d12822254466894722fa23c447a82f30cce4f9c105822504a2238a271c4e3104e22d2431c18b120d209e993893e8ff3132449d44e38cfe254c00a8895129e24944a384e311c519fe33f93bb07f60c9c195925b116a2564492467f8cfe0fdc498467f92a600541fd894f124a1fe449f44e38ade1d82198c18b12a60ca4195867f120e255431586ed1282134433c870d09c624c419888e689c7255419583290316241c31589410cf2254c37684e30e1a0cac194818b120e18ac4a084d10cfe254c1fd894f11322492271c70d12aa0cac194818b120e18ac4a0867909a2254c376867f002a251c25684e3102a3d343b1460f8c1e183462c470d8616238a271c6f709c506ce36b86ba8317062c3868327065606cca01925b116a256471c418b83162332386c9530e1a1bb433d83070cfe251c267833088c73d3449c88de866300544718895129e507c2e9915e8367500c1fd895a83170cc44aa8173060e254c1938329065619ec376818b09564e6425889410cfe22544a792bd09420fdc0e081c30dae24c48be922b08961354411893f07f61fb490c89248317062c0ed89148317118c0d98933126219fc4a986ed11c60b9433d8155060e005419283290bba20a441188270eb2207441f818b09ca4a8c0408205128e16c4109c4eb07b906ce231867f05ca254c376867b02aa0c1c18d88e3112a253c0ec809f0ba621e40d9882910c61d643c887b10c1e062c40191a304ae2fcc03080c10452084c99044638cfe254c376867b02aa0c1c0eb913711c6118c4988879013e225243cc01510f2239e1fb894688c71354231487f8f522fcc12c82768e1b2554198d3af06611a16386805886630c1c4a9833112821344342887f07f619fc49288e7129d256e00a847f040925664a98895129e23d437a856f199924ee19283290b9a4a12473c6f5113317442b7913890ff24c41fb83308d0707849e6467f92a60c9c195895a8ad71b7c2254331929e4edc34d830712a6005418d893b10fe256419884cf11ce22642e981e7283e1d8440a92150aca15ac3b1867f0d06412a49dc947276e24ec44a495b8c42188c4c249578ba6221a49dc68509a20c1c4a98015283e20544ab86211275255e00a941f102a13444a98327065624fc92d88f50c4624ee3b185d311c50cc6193832b0c42188c19849379c5a38ec1b68e5491e723cc029888891d7005410248d586de4252423c6f7108d22fe183830b11b522f6177826504e5225e04f88e890070b948f747ff864e0cac44b44638bba336a198c95724b623ea00ac44d066237ec231844d064e0cac19884450372005490286cf09ee37ec47588b88663113400a88030ffe463c19848a78e0a13da3ffc93f0ffe0fec198c947127e11441988952900724fc40188a6916f1bfc37989648fff249422a895288c7308445a4331866222dc49f4331889a2a72149c4630ffe0cc200ac293002a235245bc44f124922c61a1881691471bf42f744238ba623a200ac3fb0526200c00a84c304b2249422a84ab12a6255426284bb23ee23344a088f507ee055c33c8309022222544a7893103b21bbc05085d10845200e1fd88b508ae2492149c44d127e4d546fd82931276228c4014293864e113490286df06520cac22281c907e6070436b84a91e960c2430e8dfb26aa0a4c5f688b1276e22dc4b0895b12da25a488484cf0cf2208c40e8d1c916f075c193832907e60c2422f8959126e257c4b284d102ae174433c8cab015623a2458c8b9117a22dc4588933117e1bdc33c8d1d11764bac40a4bed889a37ec45a844d26aa3f22149c4c3052524ee45a88eb9842251a149c44d1bf622d4149845f128d0a4e226935512a500561498015127d229e4a384531169005600a88a711ab12ac4a3844f124a11344a78325064e238c44a85d3263e4872453c4c51199200e26288d4802b00544018455124a0fec00a880308a2251a401c293127d) (ReplayFast.packedGroup 6 0x24a40b9892d1206248c487884709aa1bbc33d81d911c2027c2e9830b122e19fc42987ad0eb61b2c1478bf2922f1354470809f0616245c47781050cfe1d6a48bc4d511c2027c185820103fa343c48b867f020e1d6a496c7f712960b7c47085d303fa159e2b3915a92570414083857692530bbc3fb48178fee0bbc48147d3a506205c49e8cf306e632dc3f387df0e561f4c9c684530efd247e470830b040207f46878779122e247c228862122be344a493c3010fed2476259925d1239160602489d08af716042bd8520924b05bc34b82ef24750b660b78697262a106416c419f83d6475c0cf4919815e009248ac2f311e24a1a485c093011a22e2484c157234234f4430490783ce45d2482c00301d523f6026802491f707d465848f9817602e401b806300b21c9c04547d583be014c2bcd1df140115de3ea899c89f315e427c857691eb155ca084015802a2c1a479c015163923c600a936e85d3005417448ed802a33721dac015076923ae00a944882d300540b44085802a02120afc01502bd23a600a941c91cf0054a1248e5802a4942471c01526c5237e00a911091bb00545b448db802a291246cc01525dd233600a92588bc300542f048c9802a2a12461c01525e9230600a9198917f00548c1411b802a046a45dc015222522e600a9114804b00540124521802a148245bc5f91bf9214e10081fd10a623ba45ac20103fa479a452c1c51a61228e0f2831889c71bcc271402385ce008a44fc5d3114522760f18bb29133012c671489783d245b244ac6ff26f122462398c448597037c165488f8d164642115c5370455222e0f48d1a91131bfc5a348878a6a452a441c1dd218921ee37c920a87c70dd41f148798a6220f2317c62f262521de8c4886490c70ab422f927890a7479c455484da452462c12b48479206055446247ff8ba64f923fec5d30df64a5c8d147f98ce619e433d89188fef080413a47a38de650145ee888484530b0c11482c48ef716cc2834779840207f446947758b62092a114c22910ed1d76687847c8e3f16c49ef4719823250ba364c6fb0ba2469494d467f908a07f42e886678ace17ba146c2c105160a348a345fd83ca4f322b6c1e527f9138e1719404804712c401143e7840207fc17991ea8317075c5f984b30f5e489c40e813303150d0e1a187e90fee0f9c3648c8a88c7138c981413d820a1d343cd813d1d1e108e07292f886570dbc299827f18ae2672193c4350aa90c965b18a7d09622d7a074c0e9065d08162598750827707740ed81d9135d02960528e1506ea4182052c36f06da387a00dc053261d005600a8205124a006c0528643064a0c9c09d93610bee0cac6fe8f52865717dc00d80a50c860c941b78dfd1ea1081600d80a50c860cac7048dcb104e384a00ac463002a08140528471113a245400a8205014a11dc23888b903c2253c211801b112e4f343db91890b0e088c105825711d1146e299832e880b11d4202446388c6245228bc3752041118e00d801524f110ce702836d1c1d0cc61b7837b20710ca623a94208277006c1928327065640cc812836f1c11006e4a78915002a1bf428b81e91c8e206c422813b08c6006c2f7413b8a2e005448a81e91c8e206c4229117278a0b7c37e8433014a146c1938329003617bc2f585cf0ba6255c2d883f3013602e4040813b11b218d48fb824b221e0b444c9413b922a145c0f480151c8e206c42286fd003617bc4ab9117064e0ca42e783f3013602e40e480a5065610cc69185d311ca20549e284cf060a044438e935b02ee230200dc567027615b42b1801b014a190c19283272206365413e83308acf158c1114517802a0814052843308ea251a219c01b11691016261918e86930fcc1fe4331a1fa04d4159413b924a029409d8477153904ee00d8883122a005400d813b117222eca0f881b108a445c40a91890df6079c9e282df114a4cac8d18c350b620c6e1128081049504ee052847111d50086a14847b0cd9006e01080a50036145c2c39253014a18d448a8021014a0054102858708e204ec0f0831b014a00544a393c501a20b8c4aa431b802a222c48486ff09d220548c488db12164ac4111424d8ba6199a068c7010cd101460508bb480430144193832b066209f4010813b0a3608e418d832506520344110824d1bc238a47128e271bd6373c71981f7007e153410b85f70b3614d438f424d864e09347208ddf218237a2126c0a50c860c9c1958533049a185c28085f71bc638dc6ea803f042e1dd468b424d909a214c88d877121fa37244ce8dd081a30c9c09388e300a20294198832b24b6005410280d105f211ec48a820b07ee118c126889481a30294198863503920344334424d9026495c43241358f461da2068c0a50e0a44141fe405180a2221c02988dc80a30344198824d00a6008409d851b0472227c2e9827d0ffe134c43d888b00a204ac09a88bf06360c94193832b086608a411382211b2a245437e82030ece019c38485fd0bde2c641ba837b0ace0d2420290848bfb02941938329109206d404d85fd235e0fca219c221064a0c9c6af91ce868b0dec7f9424d81a2082c0958135064e0cac198925b027622fc482888f124e134c496809f002a174c12b878f103a06d4a0f815d02aa24ac49492231191034633f813b014a0cc44698259025604d4097827d0042146c11c88bf0636))) (q (q (ReplayFast.packedGroup 6 0x301c93e83d906f63392400cc67039a1b4c26b84db037e1b84226814d278619bc3fe8ce5099a22ba3f5c53324051d6e0e881cd0da6135c26d81bf038e1b8433587ea8e5f15fc29044dda25617cc2fb841519d913361b487410eb61cbc69a440789b6137420383850a121332397c3690e5e00e43a08bd906f2341a3fec33707962f02397c3770e5d1fe64bd897908a225f23f7cbf51a5a0dbc6a247eb944633c23efca2317c91f4e13f899c8f4709fc067477f8aa60d9a3adc75b17ca0dbc68a475b86e60dac5ea441d883a0ee23a0c4db09ba513a397cd1506fa2f52210c4210efd1b6e26d84dd071a513a342c5f70bf21a1463f46198c32140c8b846859b8e318a247c48f150119fe94c914e8b6b04c40998bd0866f1b4c36d84ab066e19fc35b43378b6a0cdc900467f8b6a0cdc2e69200866f16d426b84d9066e2794546433789ae136419b467d80661a1222ac45516f9189e1ca847a8c4b19ac9e145b585f612ac0df81c7039d15de3948ad88aeb17dc2fc8d111b8e334a2b3c4c5262112e604c81a6891f2994537448d9392277417189de891727cc22f8aca884f04bc636439b8a661a9c152cc8d10b501463fb839b00a20bf44504051873601443fb82fb05fa109c46b896b0fee0b7c91788e10ba61fdc16f83f712c630c49e3940907ea0a92213c7f705fa248a1cdc05107ea0e6a212c6f3188d0e6e02887f705be0fdc1cd889b111a497425982fb11090e6e21381e5084a0e6a213c42712ba1fdc16f82fb123a2342213c6ef084e2074245926d09ce13a447085d30d361fdc16f82fb118a1e8c1529408891723842e987f705be07f417d88cf0ace246a213c7f705be1efc916891b0fee0b7c3df922d11c2027c2e9878f04ae468c3d786ef099e238404f830b0fee0bec17788c50ff2240c423891f17e60a34477442583ce077c48d940311550e76319866a8737079c0ec88ce854b23843de8845113e1efc39f881306fa24bc259867e85231bec2f7428f813e241a0f9c4b1121101463fb82df11c20c2c4a585d3051e133c37d85b50eb6027c0f381f300a2502492393c7245221343df87b70f7a1cfc8c488451026468c44f80350b2614942a4837d0b7a20cc41d8835225e446c39487350e1e4d1499c8059269215d40aa828d179907ce0f3809f0df6133c2e987ef0fd21e443a088151082468c12b80bb0172507c99585ef006a164c292837d0b7a20cc41d912f22361ca439a9345267201649a48155186d01464a585b50eb6243c14781e711c21bec26785d324421a0425c805124224854245848d05490146470857707360e74190809f03e6014490789070cb2205401b85250a8e20042de904b106619f40338cff091d0146470857703ce12bc245848d00a24a6c21391171036391a028c32103ce238404f86fb099e174c3fb82df06160a443b08e4700a2149440a803723121ea43b18d090452095a148c3410df6133c47085d3061608040fe844d0c4a17bc89c8849108218742128c412312040414882568c4b14943b9939d107515de1ce86fb0ba6468c8e3878f231220744208d1d265617bc29293b8854b11341a088e10ba60c2c10081fd18a617b494788490c3a1094620810105230a44152844911ed109e0f388e1013e1bec26785d306164a6c94887392526109c8c4876304ae0a442bb44b98eb6252c2da890f24420a3c47086fb0ba612e43c7884923464cac2f785250c4912e6470890f03ce027c39f80b901761bec40e84e7283e133c18592210d02018c1b98627084e06d40bc84b9101644d4a188cb70ff9189e04f85d30c4e21048c491a304ae32dc896877e8c4f174c99585ef286244b499f4625996e44d489245b59126252c14786fb11c2174c3fb82df013e079c39785b50bda48545ae884910821cfc3f69189017623843e9890e8b6b243c470809f0c4a12cc48385d324da20548c48257006a1ea40f386fb103a16d426787f705be0c2c3f5831f0ff2208c40b81550451189647085d3013e1bec48788532466238404f85d303ce214c3c78257234616cc2da86fb099e18943f78741017602e401a887d11011896470809f0ba6214c3c78257234616cc2da86fb099e0c2c0f992210d020c84035803f0fbe0dd4440929b0ebe1ce425686a10ec649dc31386250aed1f7e470878f2346488403583210d02027c2e982570a9216cc2da81e70df6133c18581f300a2241c1b884ad0d4232dc93b88230fbe187c41648818f5e1fdc16f88e1061607cc68493490cf61cb441180670451214e2d981e7103a1cfc3f693070172488403191408cff16d42e981e7013e1bec267830b0f7e1edc40e873f2312507c27380bb0172468c12b86a106fa01842a4867f0ec51cbe470894b0ba60a3c04f86fb099e1fdc16f830b0ea65024923925d278e48a442685b50d421efc3db87bd0ec61cfc8c488450a96204c8d1889f06fa018433fc64b0e5d0a3e470894b0ba61fdc16f830b03e60a3c3ad809f118e19fc49a88811236258c26a86fd2812491c0f294050fba16cc3df87b70e7e1fb48c4881324421a048d1825711f200d4031892b0116245c0da467f8eb6252c14787f705be19fc42988ca922f019c39648c7851e1fdc48b88c70602232a48bc7f70602233a463c75b12960a3c3fb82df124e214e46287dd07f6231a3adc28f110a19fe17d87f6851f224c3fb82fd1296) (ReplayFast.packedGroup 6 0xaa45094a658c0e09d2092c633024929169d582a7055a2bb2521c133026e36da49ec639249d1d3e082874f25d924d649e8934948300aca07443f887e0c52209cb9b082630ba501c9f7159e2b4a4f2c027029527766ff900f06de40224e8c5330a6e49fc7d549c99b524ef476140c9819212cc2568a948da31b7c368866a933318fc46c49938d221a5417449798dae25e24c2d02d1c220dbc81d497da3fe19a431a821e92f316bc31c42dd8d2e0b724b6c631043d24a600b892892d745642aa496989ae47124b2ced50caa3b624b1c00d06c925764ae93e306f64f224b0ce5121520dec876495f8c6a03424aeceb51d7a0dd46d2495b935a25dc153899692b3334431d852092af120ca14847a91f323e45a44807931226b44e08807138d15861ab856092ab26b44e282a9132d254e9928da8924f2b8c4938b40929f2b6c59292e31425252e4df84ad138d078e0f18972928f2a445c78807172d25067658ec106de36c247bc8f71b8a04cc728493fa36a31ea49ed1b11b3604cc6d4493b88f61c04a14493981ba471249ad1b11b4124ce75186531d4924c659b8a35054e2bd23fccb8f172e12cc54846398c7a18e429040a7814e1fe22d4c5a9062924be904889c925b375c7cd837b1eed24ae1be83711b4d24a600e8124924f0aac50c49239c02404c1b7901488830124220491f80ea02c2484c909123e41fc32b9074923f195432d9078923b2ab415389f89237195483249179a96243e63e8e3106da38fa1a2d1cf121e0d146f6490f86da0dbc6fa48e791ce19a2465c1410286074a052c0a51196415a484d01f2036194c80b490791a21b5c06849038c6a19a247ccae70556287a460c8c11d6123de09b812f1e4523d66f8812f1df523be1058069080e0a6c2d0852091af082c03481d302361332468c7010d711b3636b86cd0cd1233e20f847c81d304c49a080e90f9e000c3958ad8919741ac1bd8e16919309b413a41a98a5206a2463cf6f06f63732462d24b1191230632a8eb29167101c29048ab8726087a452c0d7004920ee475883a914322e4225489b82d21292449c8eb094103b63a4873501d922360c08063110b4d9410140bd95ca280c05e4881965e0a9c578487d85f20a8c2a885888e671ecc39948538a6214d4794484fa62a4df2423c8b9088920ee2d483b8893f127c452483580c60604045884f01dd20b647584a690271644190852d0bee45bc8b4480b80c606fa1d8c169076201fa400ce751eb6060477247fd8762128a3f7c4b3095a29ea3f5c16b02ce0092220c44125411f7e70d836f20cd1d6e22e92788e8306ec92a4731815a0ff2389c9cb269d1ba61c2832689ef1b3c27b46e1887e125424b8315001a290a36dc703098613da369c1ef02324ec2342c0470086074a312cd73083118060c681d28b7f18cc237866a8b7701e40e945818b0216ec09b81311dc916ee6e581331b6516068c08dd6801b00342c045b5801a23d22d0c00d0b41126e006849a8aeb0034662422f801a08ba282c00d0b7513760068cbc89b7003461c44d9801a4702036c00d00d9135e0068600899b003487c442f801a50b2206c00d1711101e006928087b3003496e40dd801a03721c9c00d23990d4600688c0866f00342df40d5801a035218ac00d0dd1074e00681d28483076c170831523e10746473866a839b00342c08362838f4d0c10341bfa6864832054c44f170100e62a68506801b00e4054800d0ffa22bc5ea40a986d200e40e686d309ae136c0df86e10152053433587de81530da436984d709b61b8405484070a0a4f3c23d8669067e4752054c03917ea0da426b84db17aa02a46fb8be108f217dc321824081530da40e684d709b606fc0a2847a807302a41b48039001a1b4c26b84db0dc211e423d86430cd2475436d8df7067e1fbc29a90fd0eda20c430b85750bee0dbc69940a9801a22bc19b8bc109ae13643fe8d2d0a6a43f43b7873507a60f441de8c0d1a4e343426680631a0500e60068337178200e40e88392801b00346418039839a06fc0a68624801b2f2c0e381cd037e02a400680e5025e0514398864318e2103401c86db18ea0d4464c400d8152190c5e58c2b001a00e436d833f18ea326463883518d0a204a054c4d70dc202a401c86db085e30ac6fb8395279d02a60e684d709b606fc006814508f900365e581c70152158c19b8bc101ca00345fe83d918e20d4432a8c98899b48343b591610a62322491b8cc10b222904686440d98e214a41bd833518fe371c64c87eb18c50e4e1c9853707a20cbc4598d7a87270cdc1c98bc088071da43878ae083a32f9419b8bc103a200e41bd8393879634520e8c7fd0999071e0e881cd0da6135c26d81bf038e1b845e8880101ca05141c98369081a33c451183730cde1d046734393837e073440080e5028a0e4c206875a872706fc0e6880101ca05145e88c6703a2136c0e384d9072616d4678838f19ca33f48e8864309b90e4e0e881cd037e071c4058ce508061c4c3b4820700720e4c67886258da6135c26d86e10c49100e43a938d0805202e29b833519da371c67e87eb199d20066338bd103a2073426b84db037e071c4008cf1101611e4416881719c920b6619833717820cfc1ec800d180d205e1b488ae901730cc6fb8ced0c86202c36d833f19fa339c67285f710270dbc895480b866e2f0401c800d0152)) (q (ReplayFast.packedGroup 6 0x4194836836f1c4527d65018acf13ea27e2567ca03159e2b425dfc8af1f492ebe37a8bbe809b01340124ba5974a2eba6bdc1dd09d12a5607e8a949adf1bd42f649f588a2117c4fa443f89ae10fa631c1ed098a4b1a583c1ed034a46f45834b5196a22d6226cc20b00d214546c484d897b3352c6384ba3811a024c0124b758aaa45246524b11886a1062247c48f16222f6415b82e5091d2cf67b78f6b0ca63dca4e6c3f918c515b625984b117462cf45ba856d1399125606283230929344e2e988228de3248437886fb176124666898314815b02b448c45a18b424b6418a4d5f83ce4e8a0d9c6cf0365352e0cb819103a5344e1c985e2892b0184979443fa3a6125421f8d12932f265c4bb4d478ba22af24cbc9ad1386265c181898e9a8b26b44c482e1134134d61868a671a6934ee4d689c705ce262269ac041115e31a2699c07f117134c629a935921f934b6056807e8c8b1c1c3224d278fee172445f86ba95072a3c53889890ada2a0a550c9e7100e2a846869215112e174c5594d1b845614d429590b49a2b2cec5ca8b710ada271a689c4d723912c465888b269a233db4457905e96a312b45a84d0f8d9e2d3a686cb35151a0b9c5c84d07a2924f0a1a4c3bf069132f69e18cbd15da33fc3558bd0969f1b5c36f8958815302a45a746458b8a0d5c322840711e534169a4808b1a07018c79f4cff9f3e22bc85544558dae1b7c3718958815302a422a47138e264d4a67ecf6d1dce060473b4cbd959a30dc4e38b910ec22e5216bc265128e1b5c16b4c8b997a16e20cfcc8b033d32ce65993e1211e0dd485a4cf191d612a2676c03518bd339e32b865b1dbd337659a8af305522e3a207cbe3081e148266dccdb19b9339645f86b8839b00340e981cd015a0092671c00d03a601d40124cdd85f63342026c8bb0099336e07c8c8a99a718e49224cd181f2067a645c093011a22ec8e545bb80ea16ea43cc87909f52cce3198d6e95ef195429384268a2f29c459984b1167510ce4c489bf0962271a198c517066210ca53bcaf7054e2ce224dc4370935287e50f8e0b14ee409a5a1c05303ce45cc44e45118a224154355904e95df2c9c51482a715dd1abe37986ae95fb2bf45a14c2d85a2322a057c121015d20e6616883894cb29945854ccf9ae611ea666c593269933164d189ae94ef0dbc81a40af815e4cb251dca3b1645296e4db82ad12e9276e4ed8a5b13be0aac53b4cc196ae28841568b208a2f40ac28b8e028fe7164c3f94cbda2c60cba54ec1c9153932c60628d50974b12c45d24caba05222bc7ad4a3f947e292c2288a5099334fac16b826b05b600940e081c300993166049808d11c92ece119937a961709d49c8827a943f31645d98e028fbf1f7c82e4a118a6245e247ec07f11be23f206ad013115e3d3a058c0b101a927b6534848d08be29b2246c48d13da287c1708a1094db29b45854135856a04d487e4c8b8b561a621afd42b06bd2a161be8e248e4f2a141cb43478e4e0d1a641c55307e531fe0de81cb029906ee0dd919298fb154c4b14b4d862a10342f1435f9ae60d7c5a6855b0545110614f8441053931ee876933b1ca131d66eb83751f05190618a85b50c8131c6007944098db18e414f4c678c4a4d4a5cfc0db04dd186e015941288b32ebc22c8b9e8c2b186c27e8614926724cc7544c63a3f60e5a62cc37906d6381262bc5d3242930be5468b3505c22c4a58bd3cd06322bfc5d54b0b985e2c2c1728b48960b42b49b88fa094cf2c5c5338b0516750b7616e823b289531065908b5905ce29e258bcb1714cd268e4e982e3134530e62359416986f2e448c68b8298673ea43538fa0985f29b453b4c2b91d612924bcc6df12f12da62ff847c81b7036c5b44c218d5a3e925dcd06320ca1a9c82f45a98e0a2ee22d2c5a50b51165e2cb8a20981b0c3c31a85a0980f17244734bfd8e021aea167c2cf17eb4ea41374bed85fa241a5f2c63511852f865f0937c8c171b7c36c860b0bc12f86a2585ac97b30b9c5814bd584620092533ca6715260b8c5384bd1a14a22bc7cc4b9b9736478447940c989be0322074c37901d12d8e1b98d048c57076c315430383c20c0a042c7f70109236e2988c888ffb18fc46d46918d222d8a0b6c16d0ff90b4e30382d2979b143420d4bcb80a200921c9c20b0725002e183800a8f3b07643ce462b89a218aa181c5d30605019e0fc8066918748e44614bc1a6a608cc8fa42cb84ee0b2c13d411b854248e408d4bb5853a0a8c100863891cb48e44724bb386e640825c4d0b1219e0dbc72c4a059eb222bc8134927855a0aa450245a38b46249a57eca4b054e2bf2575c2a715e528965758a25054e2c8a5b4c0df03a52d8e13682d688ab11545c742d584d60b525afcb9116260b8c59a4b5da56e005c3724b47a20e2c82578caf11c392c769be8bd723b52c461708b10960f01e411c40a988b602a2578d07b1eda49ec8344adb94ba0b9c56d495992b20c52576cf6b26e24172573c0f501fa0092572c0fb01e6009256ccd4721f90e4e0348392955b05a42514a9d838201fc08d4a9582be08ba169c2d301be09ba544c4b314f128c65448a309503035407f494784ca493a3f7c9471671158631d8560864b0c943f792b515012a16024811906cd27964f288e294f700dc01a8fb8948b154432049ed891a27b2513c04d02bd27ee5228a2713f6) (q (ReplayFast.packedGroup 6 0x1dbc3a480ee901b1adc6e88de4887310e40e9470387ee16b235ec80d22cd131e05688ca82c3173418084c7197613d404c81a502c2363c38186bd0d124a22513c7f7144d379636686b69ba31a2434382e89b9f2c7c23f4d5fa6ce43f26a4d349251632226a3d371214934d66a4865b0cae3ea25a8cb5116a534ce07e802c824b10bc0924d15844a082c1284cff9326240a65ec81b0362487a646c10708ae4b22640c09f0ba61f52230c1df00a6118437c82ad28464c3a1a1c0a122460d0c39c4b4d8b4a2d32474c8e911a131d66f28bdc985b49c444f48a18c662282038c0710081301e81393711eb12efe7ad937120512ece0c08884974b4ccc5414b9b8aa60e2c64044e189c24e02312c6250e252dce1bc836b1c792bfe6388362959f2a9421e8ace8aaf155c1b8837d1c811dce4fc8aff1bb50926353861504921dca5adc43d0901155e86983731cb911964f082e714250d9e3538b5886c70d8c232836687df155c1f747b58ade28043da837e96670e3c2414b0586fa0dcc8684aff86e63e1a49ccfa106ea3e1221cc43912712be62038c2d06292bc603180611ff52b7611a824a8d731a3438186b895ab299c92e45b58b6a0d92569c37906ee376a560c06328612a5e2c98a96957f42dc72f836f21a92ade20c82768bff17fc8ac4aa996762be41548b9693a32c8457482a916ad053e4e8814e954b07f402580249547082c034877d23ae1332550cd73182e11e2254c697095129f653e93c714dd12a698a83bd09512a6e6f6844a952f14b42de9163229d12766e7837d1ef510762998c8c81c31aa448b407b81c201ec24e841c9523196c92f4a8b8a2a14342c49252950715541114a15a09a38341ba903693fb27f47d3852d1f5127f629585270a4a3eaa4fccc7506fa0dc46e8488b83a6036c03c41e39116078a4d7c88b13f2077c4d749f99116078c50c49e79fd2018475f499783c207944bb41e383ce078a4c8c9ad24f227024c6c31d063e420a402c80513bd253e4fe8a149297469c0dd807e927b133c26984d516e5084612282108adb15b466948ef839247a2476c393043d19169a9821b23e9181e8ac893d08f915b6303893c84230f3410843f98e52000c02c422f87f6498a108c211048e08fc028855b045e052c0dd91a70b9a0fe411180fb01e60efc1c588fc8ab7161c33643f984220144105822100d247f43368397045e157c65283f90b8a172c2ad91b70c8a493a058d269016203fa1abc02b27b108460ee85870446082c23b847111da279c1e886cd17fa11ac22685b100a20e244a7827b04ea31c420c897d0dd60efc1fa8a91094215b41ab894b042223bc686494f8b0e088c10589e70d9a2ff43218af104f609d4638897d0dd634ec5338aa11a1a09944988c53274624be1fa8abc922b01840318ff691db07742c386cd07a211ac13a841916b608fc96d8bfd08ee11c4321844d0b620da40288389163e0e3c10585c50b960fd454888e70dd623b44a58a3103be0d5c4778abf171a4fdc56348ef83be49e449882a718a64e8c55448ed95e232ac4cb893116be314c6a38a8a9103472413946b58b861ad460342cf954a220203cc079059d023e04792d68de3137c37848a58e0a2cca34ac69517651b1610088a484531b14114428d860e0a3209ec2ab027923764fd894e88271434209460f863a183a00ac1ff0029235e22e892e915707f446b4607840223ba1f3c3e7122911563fb88ec83bb0f3411f83d106d208bc239932f0b9a1c1c226805107ea0e5458f820b00d209ec13a80f315220774585924b09b907762e685b1139626444fc898d1a1a15cc0ee80c909664e8c5b8435796522cdc9d18b3485a72e9454d8aa3095a2a5a117c3cd0b9617142e683fb07ea0f4422a836900a208fc383827b04ea23740078095253e07c454887131a6a22ac36b860705a623cc1ab822e91bb2a0c9ec46398c722372541c3cd04f609d406b823f0b9a0f541fd83bf07ea0f4422a83690b620144880910b15062e6c9e18a05132233fc32a8cbc956b0264903445587f61152552c2ad15b9247648e8ab49523269c13488f293f3035448d88af152126366558b050caa2efc858479f838207246994455871e0fd423e8455089a0da413a8b1f041609642d885cd0b8a172c3fe879f154203523cfc9e713f2263457f89e713b627e42d18d1513e22adc3cf8aa493f3168c62b80bc93232e3c4e28b931abe2dba4c6cad5132227e45608ad303be4e8a22ac0510b8a172c23e87fd0132173413a870707a211548858389131a112a5d4c15f03492e965d284b3095e2ea2042c1ed0109025e04b802c85432a74150491b92364182548ca911ee5289e880910b144e069246eca9d11b937d67b088af205d37b636784549bd3079c8cb4a918caa3dba52fca5f15220aa45384de3822e372631c88dc9b8f3b1476d8e7f24f636aa68ac971017a314c4f748b3a0a24114329904c8e4f08846b943f988e607bc1fc8727029922ae45582230afe231445949a78afe086c111498d847e1c4a1abc3570885260e9df8983134e0b844c64a8382c201fa2b6ca830ada34526d3c383071e2e625d6cbad1ca5252e4a589c09b3703644234d1b89e61c1a115cd1b04563dfc2938f7a9b1332140c08c28969f417c9b88f6c95a305a46784acf80f2338a2adc6cf169e156c3e1436d9c6a39141b68e269407) (ReplayFast.packedGroup 6 0x38405244c7825e0c32210c2591d1d105e0f7877c876322f46518ae4874f0bbc9a5432b87520fca0ffc1ff17a90c86652914923f50c3e3ef830f06e60dac70a430fa0ae0de470b430d9dce0c34784830f1e1e0f3c1dd83cb1cce3c2c45a8f0c861f0f34784830da6e23b9a17bc7f70e02257c6728c0d05d10b3e2fb80c525850ae617b86b883af0c2c68941cb9a6a35d47ac41c58a92131a0dec1bd195227fc1548a16837b29dc51b414983d60522061c2070eda20c432a86a70c2901a632a8852800b00145e74041a88a143499b400b8b6e21b2002c1d7057214c40e581bd061a001490687670ede1dac89a87490e6a458416781450016030c0348181008233d2034cc49116a30fa020c531038a01a40c0817f17ce35340208035025e4e2c9c091690fba285a061c08b1abe001c6748c3f07622f6a005c3bb001500160eb82b9038a00140058c050186186c5fb40c3838a2f14298812f267a030c0628c0326ae3052186c3cb00150b3e002861b00150ae60eb81c5001614ec00282b9184651141dd83cb189e355c4468d8485730f3400541d780d22f2401a81c517f2002c29d800503ee51141dd83cb1852362463b93a70642018c89d41c5801614ec00283a2834b0b3c4a78a2c82eb233c99f400582ea1b8c005838303960e3c224800507221b541fd866f278505d6005838f18fd01c60eb938f100901066a68c8510163062005cbcf1b020104034830f18ca2f240ba800b000a31fc3fd83790e4627ec3e8911b071631cc4ce842104fe4e92005c1751b023194038800b19a60e540d284eb19a6002c6c0807118ca05d40d28c6900820f441fe83bd191e0f7c63b852f223e1aa464a41a5998631a403481cb061a06f40e2830f034a32140c289db028a4e4c630827f14ba298452c898114a6298c15c91a30f0e501a0bacd81001601043218c95272e14cc2f98174819f13ac0d2400b8082002c29b90fd0ede1f3442d80411bd2002c457853721fa1d9c89a8793223609c4122836900d233845f78cf906f20dbc13f80051a7e4b2c06784ff0a0235a413080d9086a105c003944f090a0f7c1f483a71aad093e2c98ba8801737a46328c9504e231840208cd317f2039416f80691792395c19580b5016631cc11d824505f6316c647800b069e3212005cc9518ca14bc5e486d5061e1b8c1c5800b000a31fc335837913f5002e2558c5b00c22edc034830f09d60ef41fe8c7707be4dcc88f88670fce44d434d87850f4e1e5c39b883310aa3414127800b244d395e11d8c5b192a4e1429987370f9e459a6f4cd81008230a45e493a718ca04bc33f8c949073195497448099e36060476447c78302395a184c3090c462022327c32f0f8e1c3c3e588310c2e14048dd44fb8a4e179c327883909f5378e21a847e99c7338c75742498a5a09222d6c3dd07ea16b2671ced90d523b5a64cc1db00c91866354852d0c31107620e851a8e671aac0c28c550e660bb2152c52d054900e618f803897bf489472349af8ac617aa4b6c5d304ad247e17e824a90e320c443843f9903e4cf41fc876e876304bc073401f803e0ec2209c51908251de63bc896c916b14c45ef454f8b4e153a16ac8b51bc5059e0b382d483c726bc26f81e281bf010c48f407981be01e24c6c321131918060c98cd30c0107a60f48de8801714b40054a9581f22a52645c7f719310a3615f828c962f455458b42a1a4720a8224dc49b12d12ea62978c8a8a3f07fc67143b1802e0ec2209c51f08251d3e3fb8ba885570aac3a744d9994a1362693cd270d7d1a5e0b7869726f5397673a88af1d352e661af8b989c8b0bf470f496d8c6a23622d4c7050cde16a44b64b67873248fa397c5850e5d178e37a86ef16cd075e0eb81d903b625ca2e3c5c7117e25622cfc59f0bc52d865b086f70df22c8a5b0cb610dfe2c92720ce3927010b2613b82c926a5214e779885326e23c6260ec37b0a52307271ec1851109214e77983bb1e3e0f2c79383cd1e520f3c738885317bd38e69bb87e6983b4e7c0008c1c9c6f04dc98d4cb5806e32d499f4d299a523e8254cc8b9153503260648a989c6b42bc72b836f2199182e30583f299071e0464185889c47047c14e4d81a6e20102669c3cf010201c2288c511203e4064353901c91774e0c11c46c186fa140427e8d80898f1b0499c42f58436334a078c1eb01f203c40a481eb00a20bd496f91e3012622ea07bc9c124ba26b2078c163061a014407b80f103d6058c17a92c481ef11dc23a83fc81e303c407b84c69237246c809492982d2106a483c9290b750d4e1088353120d387e67289069c370ba4366410ba41a1dbc39a8767226a164403183a5246e022c242810a9a1f343c2214e13953a25e41514e0f91321552704cd310a0648da680c38928550cde2a980d9266e10d420b850d0d1e513c1f583368ff70de468044318712336202fc7fb036a017c2184e05848609d2201c52b040e0dd42014dfb8a560dd401b931a9bef4acc4324de586ea2b826e8c55f009622641c483649b1f48349a6876909fe4e524fbc9f71cba38cc1bb8e5293ef27dc1bc837b21dd27de85a837d215502de05b85fc93df0e24241491d923a27bc559497b92f628644fb92cf148d33963fb87010afa160c672426f804a086413748e98ba64b021a9c7f711d100fe1a98037007e378265dca3d26112b662988ad881df)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe7c1b584b707760f2c63c84091a9d12de1b58d0b069a0e7c63783bd1a32102625a93b310210dae1cf834d09aa4e043f3877106d64834637436b879613549c087e3101e12d432e8c8686c31954704434d89a60d3469283bb1ab20dac29d8d911922081c1b0876686d7018c269834d1a4a133c26a84d107421f8c407944518a212dc1e58d8686c344d4a1b434d899e134c1cf853306c235e42008d59069a10246a0434d89a60e7c1b5834d0a35102626a83e917e20de45a54361873e14cc26784d30cd235042048d6b06c210046ac4361886a0fa41b0893d00f613d40064409873e10243fa87cb229d19a6269839f229e0d363e287d1069a2fc2267c4d5099e0fec327c3f516d510e624b8438896f134426784b688031004a1b45f18a66193a269c247073e091411f83d1077e0f342f89371197e342c269881e8be32fec6378c5d18d6321c2998061030a00f21eac4670e0a0e721cfcc97073e365c1e68d2b077e35741ea8c270be250da269d15128850e7e1cf8c96869b1354269803706de0d321cfc39f184e42e469583cb0776362c45a8d5c8cbb13549c093b30fcd0e7e1cf83cf1a550e7e1cf83c11ab90e7e26a84d10b220e7c2f8cd370fcd172623491ab257e07bc38286b9264514de1088233049512b622e844f145d06ce35a81b301a1122e023821910a9114e70188af1b950d466538f7e862711dc2ad42b99cb23e946fd90ce848307949ff4179997205e41bb8b7282f305e41b983711c5d05e6542908a829300341b0413f81f2052a05bc98f029227cc0ef824111c202dc55982a7155618d456486fd027e158c2be858302f22b341a5929d06a211342e792c10bde2b1c425889b0f8250120bcc13f0ac62b244c78ab3029227cc05b82410b0e2ae402991bf157a1bf41538aab074e2abc27187bf103a355443d413f848205244f980b715660a9c555895f159a0e9c55782e3048202dc0a489f315660a9c55586350cd219b4382844d278e2b1a096c05303be206440d874d222e04fc0d88548816f2acc4c7814913e6077c05b83130f7e1cfc09681791572014c891853682f30fec096c14913e62b1c09682b9158504b60a489f3131e2b1c3ad8ab903be02dc18987bf0fda1cfc40e87b7048218cc235889524ba24bc25584cf060a263c0a489f303be0904050929b224604b438e858701a205e456691ad14ae12b45648ac516ce488215cc45324f102de15c87bf0e7e1eec3a6898f029227cc0ef8ac909162b1c44d85c91572014c05d80b70362020409c80e502fe295c0f692de8b9327fc245cac90dfa0ae43de88450f7e20744c7814913e6077c3ad920f157212ac10893f9159a0b8c98386ad155e2b14978923115790ae60a489f30d062b220a4cac902922b1c15c940314ad0ae6120847515660ae455c88e10b922b34317848a8b93263c17387dd0a6f0fdc55e448b9c8a4a7431888f0829309044c78ab311c20524a0f93c7103621144fd80f114ae1d4c56687011c8a16c42e485c3135e239a0a4cab304820ae455c844f158618cc08c844d253a2b343a98a5701f2052215ccab3048208444708e4519b62b345168a568483090415c89f311c2336a15cc98f15922acc0938acb055a0ae2120cab31592263c32e8241024e0ae615c8ac70916225a15cc3fb0a6d09064f98ac90cba14dc56586f51566295c12082b9145a2b3215cc2110be20ae456345f1931e17f43df87ed103a225c9078d1d089a12ac56291a70be22f0c52942419566263c2fe87bf0fda207452b8aaf145a2b341208ac7112e483c68e844d09562b148d38bc32436294e9268abc848300ec12091d8945b1d4c4ffc3fb158d090607284ab0481197652b853704222acc565898f055a0aa44f98aab1122269c5638753159a0bf42f593ed186212ac35f45eba3ca0f9c4a345379596263c55c865d157a02842f589f30a6e2b222f5c9ff15962ae4563845b0bd527fe32e8acb13fe2ae2439c00d10e527fe55e8ac9281a2ef4561465d95962ae432e845b10f70fdc563465d95722b2c1fb8ac70bd72b242b7898f0dee4c0441087c11036211440c8859156650649e3865d0bd621ec4f982df0b621aa45558acd250e251c4fdd32f27d9226e5598aaf27da0b8c0b08acc88230094208889a93b70a9c574498195d628ca404c8092199130e261896292d33b741be8ed692c717349fc4959840e3ce23e3cdb3030237622e3cdc50f8e36ba002c0050b8d253e0028b9e923300145404907800a241a19bc005066d16ee00285ba919f001468748cb800a2d322dac0050b6922360028ace9117001457c4855800a222a058c0050161202e0028a94900b00145ec47df800a246221fc005087d1e5e0028d4a8937001424d45a1800a168228fc0050a3d073600281cc8c8300143204785800a25a2391c00518f9036e00280da8b4b00142d246e3800a2562370c00512c51b5600288ca8d7300143704685800a1a12006c005001915d600285748a0b001428244dd800a137226dc00509b501b6002806c899b0014266440d800a1032203c005080d037600280dc86a300141a84315800a0c520e9c00503a519ae2cb8a3308ae2df221cc0050871064e002818d15ce064c0064573a026405c7a793691c0105f62b98c3d02fa2e2a30ad0af115e3e8a2dbc03718bd135e002924b09ad15260ef92608a6f17443ea40e19966) (ReplayFast.packedGroup 6 0x9ea00ec01d1b350ae615c90f2911b469c266483987d20f72416d1b5127e00a214bceb3052e3aba0a3c6a7028d0c461888ec687cf0f9c4a3434388ae0d0a293c115028907de2938838807307dc01c401f8022007a209c6370825170637e893c816331c405844a985de322a002c5c100090cde18f8cb484df0e2419b4201840209ba092c125062907f60fe888c82df05bc254435385fa0d4a3b9c44d0ee51e163c289528aaf155c5d6449d893a24b231ec82d14ca141214ec265053917ae2f58243048e41f22f5ceb1048a3b721f3c63d0bd50d2e17e9319069618f41f34a598262208a52bd0390ca640f2529c09f049b1d84a0f8563049a2052526c09f03ca1bf4a028c2d0f6e158c126d189049a088a333c5d30e721cfc8c488490cce25b2517c5871022345411146678416199a516c1ed098a46f2502c2250ee927fe125881117d527ee18b922d127927ce54f82ad13d1264e11d8b0692d725ac4694919960628241538ad692071c1448148c1a63223c245cd11f1ba52036028880d07f9115694e870105fa1b5c2a884548d9718d4472456b9446120401443258d96141a012c8b9004a02b41ae856b07e50b4e06483250ade0b4a42ec5311b1d0a864bc82a090af0f2c35f4799904e3ab214bceb10a4e3a644608e7704ea09646d1813706fa207c93e931d07c21dbc3b68769026a151401987290f4a1c3c02d82b32866079414b8799245917d62fa8b9c901f0ff41d683f2901b02b440647fb8cb6360a376c13106fa203a349c4351bce125c99b851513264cd402286d5100919c632a8d828beb1f3c39587fa8b93154c4c944cf8372072488589188807120c51e8028874707a409d8a728053382c20183a3208e133c0148c06899f19c434982470807100c7ac83cd204e345c3b78735048a405c11f8fd71d4631541e8904488071a4c60343a399de27ec82483a30806179c2f289f3070640d42e48ea31eb2151c01b831f0a4a07d4103872524f637ec3b380b3016a1f4499f8621020e017c42e84cf25ce163c2fa45c9874627cc1c19035006e0c7c4fd904919de020411e8f591fae081c3928dfb0b261d9c0ef87d100ce4dfc99f80a1020e1722338c3691409100e1d18369140a0e8c1c1903508063d621d1c9fb2092215c7d9867113fe0dd41bd86ed206a409c81f942b07460f7c75193811c723d624ffc9fb0d2628124fdc3cd13e7409c1bd8a0490af158c41546ed86f645ea365c61f0cea183437684b710ad1a4e1e583bb079e1b2a2bdc6cd0d261a3c2bd49d5940a208c2c08131115e380a4d7c53b2241264e1c68cae831f063c0ca81d2909b2e4c59b8cf7055a28d417a884d171a22445f5822123ce099458a8259248a500c547841704e231d44d7484d99ee2e4c59b82ad146a045c4e181e50df2264c5bf913d0c7e35cc58a80b70416027c42649afa50e2e52426d35b151e0b840aa9405109a1edc363859493272e4c2288b37055a28d467b811726b62a3c4c9827505be4f1a4c9c265162a0b849e3456788ce159a4c7d283016d135e26b91c88eef1ddc206493d8df21bcc5d8492f949a2d9402989d492571ca45b140e7995a039c04188fa8feb1fd482148e7899a088a3facf070fea4152470c4f30629226e353911e90f70eec7c742498cae0922425cbd724e61cba14fc979053d20b64c985048feb413c3fa8f5e90533d841e59051079e3aa41dd9041079a22d482a4577a67a1dbc00185769047208c41483cb1e01208e411882d1cca3b9478283cd1e0e22d41dd8f02905b0f3c4114829865a208a17ac0510a12144c17a48239dca4dc478042378a3207040e488b9129e08dc16d44b580a212d240cc2191c450d0e08381df00a60d0a408c2110495203e29383f8901b0eec1f9442f885e23b411148098b2e2f421bbc80906f20ddc72d4809a1660df4718449d95a612723c2c92b1d8e0dcc6d645c78b8e0dcc40447178eda140c38b45758d4e1ab4832449f812600b221bc49b0f0a15d44168437093d1fd640f876f0e921d9c3f88d65228a12c48a647e79f123df41b78ddc8917010c24547cb804e0864091915900da1b123e0c02701324f2a3b2cda91c86375c72888b51c991d8e3fe82d508fd185671a86148e870fac955471d9faa48da320c4f503e110ee21d86408d973d6482290491d4622d481f46bd889a341a35cc44d27e228f21a6c01909b9075e1a681d686130d34184405f869a017a146c34d05191ad61a691468cd30d3489c465d869a4ca22e4c34d252116561a692ae8a670d343b241b5869a06d228dc34d0e3913561a6874289a70d3436544d1869a20a2267c34d104512de1a6876282371b1408d44b58e022032204c44d0cda28f2200cb5315122d620ccc12f0b29064e0cc87f70325006e153801a873f16ec12543858c6617221b5d25b1a0245221a6c36b069a134c1c28c25073e0f2c1dd8c1b286a304a1c2c3cf06d70dac1a684d3073e0e146058d251a3250d41e08d0a870b10241b584d30802361c1c283c11a9d1006269840126e23242200c401073d10261b58408880314cc2004409873e14cc1a684d3184a306c200c6bd09690e169d0943a86d70d3426983d3077a30946058c13287644d43e28d5b17f501061c28040869b0dac1cf834d08120ef429691670f9e1dc42008d1718f1102629691670f96203c25a87cf0ee24834643436b869a)) (q (ReplayFast.packedGroup 6 0x1e6c37c810f021206b40aa815716f62c545c3825905b9042637c810f10c21efc3ab82e71386079418281b5021a04240888b7f02b2061c62680e50da62e320acc12712922534041871511f61d1c07581890966072c2348b8c821b040c0868a35021f043c57a40c7938602dc04f830b00a2253432181db166e2e540f280c7041e1bcc58a831905c6056c0ac87bf0f6e2bd451a87a9052a0bec5478c7502aa499c12c825b036a089c0868111051623ec5bf8f2d11321c6214ad01b1e9e081c29587690e1e15c42a285430cb9083e06389c303ca01440ed8b950de60c643df873f0c8602dc04f83a705de2bd414a8a8f05ce406c7a782a9040e14ac51a8769053a1c3c7d8820f0ae10a561d38af505de031c4e181e500a2076c5ca86f306321edc8c487bb0f361d3405b809f01e228d416b8b550a7a2db41a08b7f10560a521a0c3551872242c51742d786d2323426488a516fd0aa680d8f4f040e1da4387854909f105660f2805103b62e5437983190f761d343db8643060a0b8c0ad8af5020a146c0ac8155151e0bec80d8f4f040e14ac3b48d2f0e1e21b409c837d09f1056e33d82e303ca1bcc18c87b70c6a16544b7815502b62a3c17d80931e9e221474c40c7938602dc04f81e500a20d041308a8f03b62e5417380c717ba24c43db8635074e2c5433d81550b29076e5f682fd0365031e4e180b7013e09840638af503b62c54111829d97ba1edc8c480b715ea082c65282510e3208945bf8697022218ac5c340c7938609f460b895f018e02da130c341151e2e4c4268cf7055a0aa437c8a35021f045c4e180b70af22e5406391e7053a096420540c7972a2f743db91890f7e1cfc173809f05ea07941828949129a082c10c825104ae089436385d705ae0bbc58a8c7502aa089c2ca81b50c7e031c5bf810f186a2fa438a88330f2a09842ce84fd0b721aba16bcb9523ca014416b8b1518ea096413988f315ca02441254579813e479417a81e500a20bf41f388f1162a0b840aa94050f7e1edc3ab91890446082c1288257044a1b1c125859501024a3425585d48a7b20ac679440b98ea2c521f2c3e5127a0bda1f2c11726b60f9454742f7926228d41568b930c6a0d041d38a8f162a05541708405172a0bf498c82f6880b079433d84e30b2a1eda0edcbdd0f6e076c1828c7502aa0a0428d43e5874e18d460b91f7162a088412c8c7501a22e521a0cb3705f601441a0819f12610d0617d89c3016e027c1a08b1503ca01440cf8a3527f60ab45ca8b930de60f94271867b0c6a1efc3db896f103a46242ca809302ba2e1c5e38b8d1aaa28bc5aa434185f60d021f2c2df05ce0b8c5478b1506830d0407c80f1117a33da1a0d34b12610a464d68b370ac60d0459a840507220fd459485d10142196436482910956020442487ed07ca0e6410883dc880b101450b8341166a2cdc2b1840b14e203e40a5844d0a79102e2028a1706820ff459b8563016e05cc59a809f0ba6093490e844d27de12cc8d38bc3167510161a08b21166e2cd42b1875a86832cdc2b183fb07ee2c8459485d10142101450b85790686152459887390e7e119c3f488490d0244741a08b3b282e06e436d440583de1d8459d86db080a11a42058b388ec302842e88563223a21243f69219177a2cc23adc45d0a7b1d8405b44c9971a1d6c5aa448780a606fa1edc42b2782121c42843d787b614f41eb84c892ab2ac493c8aba92a7284c63a8a08899351140d343878a760e1c61d430180a21324343830117f91a261b980288d0f1a243438e1a9227174c05b446388c602da488d1a70dc122c62f0834885db0adc176481b8c9a151493e45778a6204c42bb920c8127024c0468be48fab076c2578d528ea72cd451982ad171d1bde1568b288af32ce459087d5142d0bfe4e28977055a26b20a9c1bd19ba054c05b41bd837a25540288cdb0af2297c17f8cf68af32ce40de895500a2336c52f8cf70af22aa4936881b108a02dc04f85d3049a196c88e457992aa33dc59c86f705fa02dc2bc809f0ba609340408b470cb620444a985ee8af3255405b809f19ee1bec2bc4677813e199c61a42ff8ea62aa417e82ff010202dc37e809f0af3199c9ea42ff8dfa079405b809f149a1fac333881b27aa061427341a385fe13240d1440ba81a2cc20a9ccf7037a255404f940314be07640a980b90e7e212488b87bd0e721fa42e981ef08160fec36d83f713a211a4a038b8111622dba205c1bd2806297c55483fb17ba44744e8856f1671054e2e98955013e0c2c0ec808309862aa450283fb0dde244c59c891115be27442b78623140215e44f98669108205540a986772312102a502c2e7149927ce2e98955013e0c2c59c8adf1402500442482850369254e93588408637462418d8254873f01b41cf48c985de23224a3cb2505ce29fa49fc435287a4cd2494c1550cf61ad206ec1d301ba24a2461c53121e9204e4f98a7488270cec20993b48c5311ac33645d9a78600a22dfc55317d512de2a88bea88db11b420c449b85e2099492090fb19fd124638085be81b3036424d442b97ba34f4248440b90ca4aa412a43378142146c20585d10d0217bc891842b066d102e2fb852d102645a42ec8833096e1fc4314840a833f03e40cf47eb8ba61e3442291a3140a2c6212ec2ef04ca22f46518819004e1fac12e88c2927b027c05b492d8476) (ReplayFast.packedGroup 6 0x28cc885817b130201ac74c40d1962619ec27187b70f520b1411287b9107e1bf4255819d0eea1aca063cb351382138c3db87a92616096413c4065966a270400d8b131722138c3db8023000a1bf40f580f900ca43fc5798b7d0c5a244c32e4065822e4d6a020c4c10971008e0208a8d00362c4c59a80050dba1edc3d4802317222d145f94041951a006c5898b35000a270436e87b70f52008c5c88bf304b21efc3ab81e5008212ac9a8880280832cd44e0801b185e2c4c54680050dba008c5c882450f7e1d5c0f2804100ca055402880e51006061c36688ff02fa020419f857b07ba02861d483fc808301040028b3500362c4c0118a8d1722019636e887f0f6d010659a89c100362c4c54680050dba008c5c882450f7e1d5c0f280e5100605f42588a8d13822cd4002801b16261b743df875702aa30bc0f280e5030e1edc3d480231722499c030808125722fcc12c87ed0f761d344a1894500a2019451991f715ca03cc07d8af3005e096c38887e1196e48845b583a909420f741fa94130cda46bc020880c80cb039454687a917e609640aa81e5024e01ac31a840522b20284327806480d7049c0f2830515e62604082851b016604e2011cb35000a006c5898a8d0dba1edc3d487bf0eae30bc0aa82fd0b9a258c46884ab0ce647c421182c28037006c063802317221a34179821111a1008e4e08b35000a2a345ee87bd108a1ee441f87b723121efc3f687db0e7e1d5c173869b056e1bf40f2830512860bbc0838697170a05f4265815708564f041ed80230cf23f7428e806b018a0cdc43340c7818e006c4e08b35000a0bc4108810d0f6e462408380d0821b049c34183a71301041e11280f1a34602da068c0990495031e00d8005016e28cc59a86fd01e22a344e082ef06a62e446868bdd188e1ef404087ea8037001459a86fd138201445a980b7013e0bbc1d38af3003628cc0788a8d140a2e44380868d1c3e076c464840d11e101965be81070cd651445a94005966e0584547800504c2031c0328b7f09222e543588491172a348c1ff863302c22a3c40e87db27822e1c1028161151e49b45c640c7800a09844e183e5126101960028261138601945c686ff018e1efc40e80d1089e4c02063c00504c2058454789c300a250145ee82e1172a2c5472281db0b8623241744065800a098418289c302c22a3c0ec832908ea2bd4088815b0c5e01940da87bf018d04262c1866c818f00141308161151e031c5ee845517290196002826102c22a3c028815102aa2c5434a82e9018d00164e1800516fe04345c981a30f7e2074084893d00c904265c6845103cd01960868b9303461eec3cd87bf000a2dfc03283051386058454781d902124fa45aa889115ea044495d81b504b205540ab8b1505ba2e1a084c10d17261be40d187bb10b200145bf86210cc2158c3cd806502c22a3c084810f172a4aec17e8b44821b01940028b7f035a2d54063857d021a2e340f7932308ea24441e58a1e821b113c93c406580ca2e4c028810d0e020bf4107410d82c201945c98a35000a2dfc54789c3172a21843dd874d191a03460d68b5480cb28d41828161151e068c3dd87bf0f3601940ac8b94800b05845478005146a03445c981a302b203445c981a30f761e6c3df8005060a2e54032ca351386058454781d9021a0bf40328af5020a056c0da40d18c6606f45ca870101a20bf4722857d07a2349a0dec69b037a0f545c6400582c22a3c0028d230c660ffc2488b95037a07cc5c68b87040b1c341c241bd972a05841028a8e800b270c0b08a8f03b22e4c37c81a30f7e20743f68005036e07bc5c681bd170e08146bd84e7172a116c255868b16aa089c25341bd837a2e32002cb9303461efc0b08a8f230e2e340028205172900165c986f9103a2e340b08a8f1af6116c0028b54837b20740b087d5151d068e0b08c99151d05861458b371386068c5aa805302c22e3422e846282c32cdc0d18b551386014c0b08b950de601440de829516fe115c083829d09362c5417183e519bd0a760d18b5508ae2cdc4e18161172a1bcc6258af4852b159c0decb3703462d544e18461172505860d18b5502c20c045c68b9308b62cdc93c93c7037a0b7c03241a383460a2e9978a34835b161c06341a383460fec5c641a3966e270c1fa8b6d0142137c09382f710c649e45c981ad1afd001659b81a3151e2e4c37c89c3016e027c2e682610ea249e41209155095612bc226845101021efc5c38b7f0fda00141ee822787ea2db41cc898e800b47cc08c805106760ce420788eb151e4ae420884b308260d645ca83af0009079e44a8b8c800b12fc8f9888f03821a2c22486cf0dbe001435b41b183ce227465e88d6835b161c314419f81fa127a032cb37016e0c2c02889c303ca027c0cf8a35044e2e4c15680650f7e4fec54781b1035a06d2113c701041f387c34381e187a21aea0cfc2f5166e1a6c02883e711822c547228261033e2a3c170901d10f23d3a0d8c15102aa3a4c58a41ad97260ab40f081b1035a041c5bf8d73227a18fc10580b7162a0b8498287b723121654363825682b724f44e14109938621840ac8a35127a04220acc7bb0f361efc17389c303ca0c14086815915ea24f40da810716fe44f431f8405162905663db81e5060a041449e851a821b05540ab8b15170e0bbc492944b08422bd2084c8610f76))) (q (q (ReplayFast.packedGroup 6 0x1441a9457980a2181a2b8c051185515b6028863884c30144130456980a222c22b3c0510d0d0076028801c81bb014406e454980a218f2026c05100990976028825c85430144150402580a200920e8c05103a10a7e028829e8a8b0144425423780a208da21bc051086d14f60288ba28a570144573452180a21cba28ec0511531143e0288ae48a03014470944fd80a22a6a271c051119d132602888a0897b01443cf44b980a22662258c05118d912be0288dc8895b0144556449f80a22b42056c0510159126e028880a892301446f641cd80a2073223bc05119e1118e02888fc88c30144423445f80a21b8a22dc05112f11166028883a88af014454e445580a2224a228c0511189113e028890a8887014447942e980a20ba21dac051076910e602888ea82d301440b4415f80a2057a214c05111c5108e02888de884301448d9441b80a22362209c0510bc1104602888be881f0144290440d907a236a205d3731d3d101601393d887ff2dbc37b8a2a842b08545cb42f7860e0bda1b2c3fb12010576289836502b90f9e1f38e1507ca0f3471043e587ce38541dd8e1907ca368c1ff8e1d116a37321ffc3e707963852192c85b0f8a14a418e81f90fe62a5c2b2832487cf4dc46e643a580c6327c0b985910f8a1f2489a9161074a310c242842887cb37341e793711c290f6e18e916b1ac10ec62b1832d242e22bc6e68563065a485c09388af0a4a317c01a8f2f0ac6049c1969217115e35843e7872b271a3d3c2928c5f005e1e9c9f98f650cb6157c10f827d05650c0e241944c82cb07b40b284bd039f0bec0e741db8a5614947b841b39eba22bc81541ab836608442d885d318a64fdc4d4897503561ffc18193df132a296c9a581db133e0b8c4dc41b384221fdc37e86ef0dea2c9c0d98b2487530f341e8834512ba365403780611c790d5e1ab827a874f49a411c43258bca0c921b3c93b0905071e00081c6864b16cc192415982b2278219fd3711eb9069e41e917081ef09f4652400980120f347b8400981ee00247b58dcd034e0c34015941304260df41e58f730b620cfc7b641a79ee603941e583cf1eda069c67e83a6867f1afc1b340f787960f3c1c880091ed60e0c7b685b1075200ac1fd8f73167a1afc3538b9701ee133c19f43a99eda0f3c0d38cfd1ee60e9e2d886a70d7e2a4a19fd417186d002600483cf1ced002619f82131b9a0f341dd838f07963dc47b38f6d0a4a16441d38d930a1a3dcc35f86a716b20dd47b293371ed24b842fb87e3001220c42b48610867f0cfc1d3c30d01ca09ea109c15704f5062610983fc82af3dbc0c48157079a0e9a0c4c189079e41820c4d3711edd055e75880e51ede41f40c48156874f4dc48304189a6e20eec8304157a41a1dac8b0876f0e6a1d9c89a853120de22d403185912736327c9c091690b7a50c40ec81570ba206243aa911c85bb19ac256859683532ea427f81a88413082416e876d0a0621c21c2c21906b301441d84285813e134435a8791050a21921aacaa102a501be49b806f06f6450a077c18101de207a1a9c2f50ad90d0684a8e2709123c4219bc15305e50c6e4cd89b3054e25fa189c89923f50c1623e85d88343091413a411581b6050c08a40f781b6050c2ad40db81b6161c06d84770cd9036e06d91f707964c8c1fe83bb01ee0454a22833f0a1206840e188e683430cfc23791af15060fca08ac02b135e19b207bc14b08de03dc0a28115174903de1e5932307760ff406d874107e61b642378051060a182c8eb84a709b5036e18980db0056186c336846f01ae46bc1e593231506203206dc14b07760f2c1e6846f08320f3c92a80db06360cdc07b81a126b50cdea0d877d23f10c6e8eb84a281ef0f2c991817d24aa0f2c991847707fa0eec237844d01b605148eb877d0636158c39183f30b9e4c8c13d82df000a006c35280f686374c8c1fe8115235e0fcc3e185151f950c161e5932308ee475c23785090a760cf437091af101e143a180c53511850bde0aa81b485e702a423c802885e3479c469875c85bb1aa456c42d7871210f464d42d18e6201fa166c57d0cd90b1686e90eb1db222d47cf42c3947e2e8422c42a98872106a14ecb7508864524222863b038213320edc1db05fa1fda14aca2113b62c82145c9f90ee63e6a13cc901005106c602981b084c305040a185bb0916233212dcd23099e35c2120c53b0b11089e93a8314841f0b441668274840b152c33441f38cae04dc15941eb8c92194432a866883cf2f3489341bd84ee0a647e541ad86f200a20d1c2471d363d4411f8fd3048a404c0d1881f205d068e3b7873518aa0f44814405f80be21220cec52b24fa140430b4187847616ba0bdc41904e905860b784ca82bb0eac1f9415b8dfa19da0acc953145105460da878f12d904e6345886a8223290c47a410f813e228c120831b0f6d041e083897e821b210488e410793a6117c4eb41059e9e4dc480940d18ba2461491e40c78ba61bd42f7406b80a22792032c06b07960eec70680651c0d01ae70193711b9501961e783cd1b42384445a8dca80470f14893401b80460c04011801b1626001459a89c100a22e4427187bf0fda01940ae8b8517c601ac8ae8bbb073248845b5406b8d1e386a032c0230132006c5898b9116be2cd44e084e30f6e1ea4985825900ca1eec3a68023000a031c07280d105f6) (ReplayFast.packedGroup 6 0x2f44b885a3034a2474055824c8017078c223931700162d041558ae2888f078c4bd9279088d18ee04783d3049503c607880048c730e3c1ee4637858a43c2319ce59030236c22d7c6a70b5d135641c83fc86ef0ddc4b044d1946e014c4e2430786720a8215ece831b063b2215dd0a11c6242cc78b8af7216d0a2689a9374850745244f7925a8243467c40a9189103a20842e9921124ca1bec3af828f2346219468482bb057a13540eb81210256193415987a1267107162e981e50dfa0c5c3ff8c2d0f6e14940e28876850337dc5f941d98cf6055418381d905120a0c0da924883b319ec18384d103b21ec41408bf28c633e7445790a883b30764494445987ee0f7422c88ca89b73a0c76b8ebf26d236ba20ad34f22b2136c47784148bdf24042f7462d8e0608f41ee462b936a18a65268b208c4b081c1978f511bf64082310ca4d016d081e3e787c90ee245843108c8920a6081c7af462192b23f62142c81313be44cc4ec41218ba6027c1858121050918463ac84d08c1723e44938b008c0b293450e45e180c24ab435392271109177e3b1815280af25b443280568baf2fcc401825926a117560328689206117361e581788b5f271c0028b3b0fba2dc2214c0fb08511686007801708510fc61f8843a8b2b1a9c43785031a6115ee05a922687df0fbc2d083eb0311104620885af081d027604f809d174d15a61fa912888ef08ec771442586763dfc3548f7c8793393c0be4335866a4a9a1b8c9391bb10cd61b8856921950c3619d8f69066a0c32161c3c908ed029e93180a7058610944fa437186fa0dc471d456d91aa42f22b4ce5506e6439a2b3c1a91ebd156609d813f03c512461fb944e8843124421044fb8d4e07a2273d3811c4d13262ef85ae897b09d412582610445128e2be86310cdd11562e7825688a70bf40f0c7011c3e159c0f0410f8dfa043a223ca1b143225cc4f888a9115a281c37d873d09cd06e609181b8888b231c19d401d85de1652009c013003910be282842e846f08f44c941b9837208da21dc43b0629108e35184fa87af1f2c6b943c78d724f0a143c12f267907a6298920d0e2e48da0d9c9b516a6225c59041678e62203a0a8c3cf079a0f2c1dd8ed51f3643b487388b521b50486185828705120542047c167024206cc1e382211ae609142e2808f0b7e4b642a4408f8242113404781e9027617520f4c167036614e409083c70b8a12441108d73047e07a49e743c783660e5409041b384220f341eb82470446082c2e585c5024211340b385b10ffa0f1c5b0800502a6068c72e81b308a63074629895487af0914111820b0b961714090808f0b9a059c23783d7000a10043fe83d1069206ac6888aef14aa0b9c55843d782ce0f1e12382450446172c2e2823f0ffa32941d480a486930f44655425b96ea1112090c08f0b9a059c12d81c1037204640918211047e09142e285cb02420d5c0f484e310e6154c1e892430b2a1762090c21102ce096c09181210392088c10f855f0ab20d2212dc21102ce096c99884490c6e110a12dc25b078e157c025844323d22a2a1e3c25b0b7e088a12dc1671ae219b429c822110fa08fc0f4c2450e2606820eec4bd078e442a047c1e9044607742e585c5047e068436694150c8a08fc108824507ae067c0f4822319aa03d412d81dd02ce132404783fc87471454266425b954a023ca1541e983ba0914123821107ae067c66881670b8a172c248823f044233540d08d730c4a07a412d83c722164e1c1f7854884b7059c11f8247048a17142e5849104220f5c0cf81dd19aa0684110862503d203d46b98cd1097a4e1c2a985490b3e023c01241e984b6111c1e384bc83bb0914123821119a2120c51e85cb0b8a059c3fe85e082cf17342118211048a17142e58167044209eca2281dd033e4cbc23d82dd03d2110c17485510e0e17843bb8ca311c907a610881dd265e0b740f181670baa330a0eec5cb048a059c13d8211288a108c2e685c5047e132c0be81dd05d21a442eb41dd8b9a108c0be84cb03ba02a41d141678422088c2aa85cb0b8a0914123823f07a20efc1e68167033e4cbc880856d08f60b741a48d7d0bc1059e251821107fa0f341e882230aaa172c122823f0b9a108c0be806f08aa07a434881670ad1128e122827a88ab2d44265848f1a2107a65a880fd01f6132c23d880883bb077423c413b827607a2211c3d1047e084412285c50b96272c21182230aaa0efc22a84a3094219140d044a383861b641a44455894e128c30286451101108e2e285cb08460f442be81a123ea0efc22a4423842208fc12289cb0b96171421185bf0442330c3c08b0b176a07241a444238b9a08442e585c5048a091c1e882230aaa11e405482f304f651140bc8bd102a6100488584ae8747351c7cc41e983d215ec1d14195828606540f8433f867e40aa0a6c1ef08460532205c40b1d15181e10d84428bdf054c01445e183c616c401480bd123a315c2d145d982fa175e5338b4e8bab16c405b801b18ae00122e1c93319ce25922dcc8b3152243cc32b90e688ef11dc2654569815a15a22cec1f102e2074a2cbd3c713590cee0048f62825b078ca138e47132204b450b40978676025a2cacbd70d2a103a034c06910451356185809f09a910ae4c489c7135a10ac4df4589915e3dca2bdc1e51315043e2e9810e86a722bc898833280a3)) (q (ReplayFast.packedGroup 6 0x1ca43b380230a62039c0cc8fb481cf0314191803517d23f6c09780e71821090672f8ee11f56400487284951f9d03ae30d822104ee09ec1778c6701d614d487e876d10621dbc3a487670fe224b412c853b0ac6449c12082c9078a13ec16783f307963ff21f9c53521fa1dbc39a8767225e1034666919d268a4d243518bf317a61eb21e2c3c51b7e0e7477c43c5878a0e741e584fb1df90e7629a90fd0ed645843b787350ece44bc20692fd268a4d24665857a8593090430d83cf044209dc13d82ef18ce03ac29a892d0592398c20686a7079639b2164c53521fa1db4418876f0e921d9c3f883cf059e13ec1e58ecc8483186c1e7822104ee09ec1778c6701d614d487e876d10621dbc3a487670fe209141208e6f059e3b3a120c61b04f60914110827705de319c075853521fa1d9c89a892d04823c8477f83bb07963c746008f248483186c13d8245044209dc1778c6701d614d487e876d10621dbc3a487670fe20b3c8218e4b025e03bc1e590e081d7186c13d8245125a0f3c11080eb1ebe37747418f351de23d147ca814780c20c8c65840eb879e14ec0758d9d00463752075c52d0c360f3c49681471cea39847398e7b084e04bc0fc8593064617dc062864301d609048a98744828f14b430d827b125a08840a384771dd20f2c77686a70fca332a0a3c52d028e0b241e58f9285930c8c06282c903f201841ce83cb1eb50e760628323084e04bc32180eb070e1d149ed870885933ce47958f431aa20f0c68141478a5a1a9c0c081471a923d02151c0290baa0dcc81b8e9d1ea622d481d42898e0a08d40e841c986d2072430d827683930da41fe83bb0a76088414483870482320c2a881c903760a8c22481530ad50a261b483fd079a0f2c1dd88ff0da212d416483f30386129c14442c986d20ff41e683cb096a23fc2be83bb0a76012416484a10513186c22341b98c8623fc1ef8d71073a00940dc86eb00ba103c2f9826d03620cec1018dfd0ece42041449070888f052c13d82df00360a4492e93c708ba28c2164d445059213248fa443d8a1e052a0aec5870da2088439382f911a650840e4811f04d20ba40ae83fc8093161c110872705f201245d242d1822a0aaa113c2270d4e1ab42c48574844f34443548fa526e242c20fed0d91f323b4c72090e8801731c49348223193a120c0fe821f0dca22ec28485130aba083c22f82750e0e12fc00541fd993a49a40fe8707097e08b414141fda27a18fc113419789d607f411183d3102206440cb86850a5601d42dd843d046203e49fd82d125ca11f4383812309b22c2a21ec191032e1a14235849b053209d2168c3f503fb06440cb80fd01ea03e41e982230d0a14ac9ae84eb077a326c16891af03fa059a1e8c9210b821bc45a04227a56e089a1e4d245199d0ee65df8ccb20590e967e993711e710df631c884f0b590d766e386a71dba3b246d7927b1d050d6e00280b71b3226ec5298b6a86870fb494a42079aee01941038625065e40aa16cd3611be908e60a9806483cb08e493a92b70a0a0832022c47508ce01120c7c7cf0e6e0e92022c4710e0a07943828471031e15540078017003231c402480450d9607b41ec874309ba09d20c7c1e518e20124022818e83cb4ccc36685b482df365424e836902de119c541416f893a0da423d8223093a0da46ca83fd07da10f408c845306ba0d6c21a80e503ca05c4265816f12ae1bac0d8844504e225ac10f41b1891a29a40d8898283cb49a40138be5043d0466300879702e101ae6ca849d06d201ac052c46f150501ae24e8d9506d2088c2aa8bbd011e088c155827b04ea14fc06b806b0286023c155811901f6029455281fd00da092a052c53f1aee36540528917196613f42c581a680d7035c1b483fd269e182499b80a108260fcc07d80ac80a301ac1e88051177a05ea035c06b049607941b484bb09d613c41fb81ef09862ef48d385a1188a052454585cd0a9e2914445827483cb01ac12582ab07ba18b49be8bbd05b101ae048806b07a60142035c27b07ee07bc5de806b09e6135a0b6c3a906850146028940309860aac13a80051a76299c132931502a602dc5df85d30a2e079438f810e80ef13ac1fb81ef07ba01dc98a816d251101de0a083c9077201dc36a405186d209ec26182ab0686330c5de837d061e13cc27591c907ee0da41558923041a111c29c86e700a2054a223ca03088e1f9c2d78f6c888f280c9b8905b177235921e4c1c31b1a0134036818886fb0da4248434386d2029490b846915050aae13d815186d2186c1e6802b02a20f3c25e424d84c2092a0a8c369288a142430d815103de3114446822282a3023c42b83690c3603e4111824d194a012c1ac815114ce0f9c1be821282a30da430d822304ea00ac04780d7049a2a94048824b04c2012c652835901f2054453584450426242442e9076849b00ac1b4827501ae186c11194450a1a023c07c880d07960eec1e786df0db24bfc1258261066a11241e4415180560da413a80d70c36088c04780f9194a012c55283590122092c13083690c360f2c0a8856f0ff229b483941a5a1de43b476a90e721b614b444d4171811e1352080c9ad142e2cc41a18b28818302cc28d8129018219f2055c3cb072d002e18a86eb01ae49a4072863b044a1134255847d07120e540b8934f07ea112c0808bf5056e00742b0820b0016) (ReplayFast.packedGroup 6 0x20c43b3836903ea0e24061902d205e408419f81e9033a0c7c6f285470c1a1dea061c76d10621dbc39482c51e2a4e2484540bb86d201947198e2f0ce20e247124007848a4dc4003814b05be0964031809d12ee00143108a16813b4654789407ba14e42cc2bb8f1480c7053c87e8767225e1dbc0328da51c6236e47198e2b0266195c0f480ed026a31d411d93451bd5001e1228063115e091400380c5029e43f43b787350e52018c12c83dd125a030c071807b0576027405d84fb055102ee65593892111001e05d8245029e43f43b39135000d02760eb8ec080c7053c87e876f0f9a0964031892d1ab60f740a790fd0ed645843b687a50ede1cd43b3912f05be030c03d80c501c60aec14382ab09f63f942068ccd25fa46749a29349013a1bbc50280b50ba60ee409781d9055d0aae5c482a9981e3faa143c94103af13ec75d40e39e2e3afc4f381d6818b38c471984fb1c59030e0a790fd0eda20c43b787490ece1fc406180e30576031481784fb177d031614380c5214613ec84e40e3855636e2031c14f21fa1dbc3e68d5b029e43f43b391350176001e01683bd01c613ac1fe83df029e018c15680070591038e27583fd077a038c304934f149202b449f84970552190411d822108c50b2674d84e12045018e85b902d1e2e3afc7189097025e018c1d0885f090a4d3c85042bb90a639a41ce8ef6855738cc4438e28818742dc78b82cf214102ee12280bb115e02ec101876f0e5208ac06190b51c5e40ac78a938b025e4e2401a885f21163f04193909e818702ec1018767226a0aac15d80c3195613ec81740c385761db441880c3058b1224034c85300d20672061ce33018638b215dd02d1e2e122471842ab89d60ef41fe83df02920aac74d938120450aae1568489068213847344149a16e40b475f90970caa49f427f8cc681774dc41018767226a02ec85a90b31d7a38bc8158f1509f604bc856885f213e4d3c55b8485092610d4560856c81770aac05d83dd029210c4111414985760cc203dc17107d210d427a807b02910aee65980c300dd02ee15580bb1d360ef4275810b204502ee155853f005a13ac1fe80bb01c618249a78ab7015a104c21a832a8177080c3b3913504560ef41fe83df055a001e05d8287000e03149ba9090855b36942708e268557243c81682bb086a2ada151c731003e132a147c5d30ade0e04500428588ea16a212bc0050bc61ffc62989a884ab123c124ca6d130629ac640848c84830ab452689768453174c3da899d2801075e5d990ae82530014314895a820300144ad8a4d0201040e8d7870512061372060c45b083502ee73484e11e21013e04f85d306161bbc172804f01761ce439d91890f52197428d883f04ae040c094404f85ca027c2e9830b0dde013c060878f0f5e21a40eb82570253443411440c18eae06d40948802810712cc04182e503bd020e37d809f061612cc93681df051e4b3440a81550106030444141df8ba6027c9e8828f0ebe483c2d98815231225b412a803523721e0c02c41d1a5662fca0e4c1df00a645fa0dbd1a702120b3400e41998e0a128c3178109081e110c177801d0466092c0db83d3114d02560f684c5012a1d3a0c3c2ab06d2143c03583fd044202ba0c0c08f05aa491411083cb0a7d051e25883af053d03ae56a801a81cf28744f58a5118ea283a009c01301fd008e1c880eb00461b4447f861b04f614ec073870503a20eec1e6818681cf008c0e4861b0046052c073814701de28820a3c61b04ee096413d80230296039c0758065079e114c66a82ef16b201c40ac8581026624d411d824510a637142f08db681cf008c30d856301ce375c72983cf1b5209ec13b892d048a09646f883f31ca1039e07580230c36052c13d827704b2039c2298cd505de0562073c27704b200a413d8581025e090c122823b10a63bec0738f2281d7008c110861b070e052c13d8277048a096466a82ef05fa03ac0ac858104061d9c88d81810052051c47b418181de01940a9813304fa36d44ce8dba81df04dc52c40eb8c3609ec121823b048a0b7c011814b070e03ac07781990482080c3b5916103020dcc1dd83cb054604dc1248ff51fe2195c2ca424992ee46746668a4d142d060612083870c3609ec122824301d608ec077819919aa09dc12c80230296158c1dd83cb0302370c45a8dbc830301940998977050a060431983f31be509061c3861b04f6091412180eb047603bc0cc8cd50046052c2b1858112ee0eec1e5824100ca1f1c142424186e60a8c7c58f8504923e020ccc3cb033239e41b98d9c833306641b98db109f636aa0cccecb09f63b12077c61b0332080c077876f1d4e36bc4958ec8833337741b98f8881df0eec1e58af10b8e2212075c61b04f6090c1228023005203ac76b88f721e23e7479180ef079643a2075c61b04f6090c13b82590476008c07581470b0239f41dd83cb1f1a20d47cc41478046186c13d824304ee096411d856307760f2c16284fb1ffe0fcc76940eb8c36008c4298eeb1df63704073c39d1cd5008e30d892d04ee0f3c110827b05de091463380eb10a609040118e851d5236c476885310331008e110861b125a09ec13b82ef18ce03ac42980231bbe3d8479b8f47028e3e5a011c221079e186c496827b048a09dc1778c6701d6214c120853b00460eec1e590d7116a438a011c2030ede)))) (q (q (q (ReplayFast.packedGroup 6 0x4cc0038b0b19860da40938091087a00bc06140af811e031403980bb00ee03840998007234e088406b824b033a09b495282310a4210f41fe80af066d0676047814f21fa1dbc3948127000e2c2c9a98bf50c06330c8d5801706d222bc1fa877f04724e341f08fba826703ec00391a701ae04240f0857d0da206dc26e8b0b26a61c14076c51901da0b0c2b885d881db023c944824b002e01f424f921281c30314003840501c201dc05d80c500e6001c09980d5047e054c076802881ab0adc4ff824b02a6154c0328029143e0b649b48e5d01aa3f4c39983488267001c58585150a320e9c4ff40ed80ca053c87e876b22c21db44189369205a404c30c902e81c301dc062807301ae1b44070870503321372070c0c5000e1014039808f029e43f43b68831017615f400381e100ee042432180b7049601e400e8b0b033a17cc30b937120c901de039800701c201dc047847500a204ca03bc0c501c2050407d8073000e050c09380bb0442035c0a790fd0ede1ca403b823d00da1c4c287802f01da08e402c836900a211e41e0802507f903b600385870a9211bc36c87430952013458580ad249501de0a080fb000e050c11080d7049601e42dd88550a3e2fd4056826d046614841fe8bbd083201da070c07301c203b40a99371034503b60628007080a02ec0628073000e092c03c81ab03ca15fc2c2801d01d907960d584c3000e02ec1258225018a01cc0a780e1089a02dc6618b0b056e083c0a981e505b207a45ac84eb0a2107a687e876d0f66158c4c289230d52069c17582090a0616342c785c1259e34c4184899a83cb330c58885c90aa62bfc0f293150e060f720f2c4ef09da0fc442a41ab81760384110816d963e120a070c0bb00e6001c2a480e1011e0fdc22840e1800e031420280bb0b0615f4062807301ae001c1258079003a079205dc22300e608ac87e876f0e52329410580b7017619b40bc8397000a054c2e980650052015c3c591890f361edc07081270e364e342fe8a57164903860a98071279a237205dc07304463294062800701c2023c123823f017605b423a813382a622bc0d140bb811e088c652820b016e04cc05d80e383560012070c44d00e6088c65280c5045602dc00380e301c208f41e98405024e050c0a0806d0a1e00bc10e81e908ea08e4028931a83d31afc29f822b013a1a444e5840f02fa162c15c81a70c29038611180c5000e092c07080fb04c103860398007049601e406282230a7e03840f4801d041e13cc1c941e981ae07969348bf482671b348d7870518e210ba070c073000e092c03c80c50446329407180b703e2133428a85411616083c1c980e100161afc38340e180e211340f0864301c222bc93e90b5205642cc10486a9026503866598917066203841048361026723a457e40e3800e04ca039c073018a001c12c826901c64d2c2b180b703ca130c622942103d208442df8255061e0f9c9f98159026e03520f4cc45098604145368405098629ac4c180b7049608945d741e581c64d2c110856304fa02dc047813b029e43f43b687a503ca049c922928714ce15cc1578c2d000907960718727080a023c0a790fd0ed645849a580b7020a067434d8453278649a4944858b041a16f41b48630833b02742468a6913da11742c3848e820b053c87e876d0f4a09f41f39371020a2bb40f9906481c74d2c11080e3098606740938117065211cc028887d091e22bc29183e707c23eda0cec0e3269606741088539088617142be8762833b1014076c24b24d20fec0f240e3889a4d2c3938221016e023c0a780e3024e491460b928708f202741b4838d07ce29ec98d40e38e4e189a039c0ed018a02dc0398c4504460a6c14c800704d21f049a58c4500e2130c33682230416038c2d8821104aa485c12b40e3843614fc12584af23b616ac2d3831509e20f72039c0ed016e023c09d80e3024e14fc33682230532086410d827d000e4d2c13484af087a08d4125808100e606740318cfb0821067611590fd0eda1e9490b890905660352071c1f1011e14fc09d80ed0cda08ac111829b0532086410580c5016e001c9a584af21fa162c3b5916101c604bc3628027049608949be92b70b560f7418a84ab0dd61c1c0ce81d9013609443c78eef253e20741cb83c709ca28ec20141d9897e16720ebcb7506be08b424b8bc2833b27dc8b8837681db031413482230532086405b800701da0674287814300da16ec303824a833b001c9a580d70206130c111829b080a49a40ce813304aa08444089289256e16ac4704133845643f43b787cd07ce084c0fd821302660f9a0cec2230432086c1fb83628267246c93d905681db088c10c821b011e14fc207858b01da143c0a1812f80da2b72076c08f2696113405b80e3013a114c9fc83670016101440840e387ce084c047822b21fa1dbc3e6840504964df460f81fb246e3aac82c810b17710316003827a81874c6c11c40bb82a60cc2031ca6b14da018c4c1409d94d6260c5298a68800f09c4003407b82f23364696942a800f090c00340698536106a031c09f01721bd4333400780c6205c0034063800e0844003836904b2053c87e876f0e921ca405d8063013a21d402c807b044201a203dc9051de901a604e814f21fa1dbc394836900b21db4418874900f6241403440bb800e0e5400380bb029e43f43b4870f0eda) (ReplayFast.packedGroup 6 0x2dc12182fb05fa0bbc11d80070046088c18090fd0ede1cd41058259001a05640028b59022223dc49a85d3255a20941409348801b090c039808304e20bec17e82ef05be003420c83f717310036003802304460a640a5866d016e0c0487e876d0f4a096c675800c810709c40a58007004619b405b82fb05fa0bbc1808223041609640418065104600a4077897701ce027c41486ed0c8e0fe43909401148d020e00380b70106030c6d384188187001c011866d04e2052c35e8753000a294c17f408384e2052c00380230cda0bec17e83fd07760f7c1e58409034a18dc32a87f903f901ce13882fb05fa0bbc003802304460c0487e876f0e9201cc65293530106049c06781ef018a019441180c3120a4c6a067c741154614544a740c5800e0e3c1389353000e008c1118ca505be031438393cf0dae1b7c1a688ec818b475c093844d00460c0432183cb0d9a04d4252817d23ba006a041c2ef00e64d4c00380230446329405b827105f60bf418090fd0ede1ca410582df04b201c40418065018a006406180e2818b001c03293530046088c652844d016e0c0487e876f0e52082c12c80c3071e00145ac807b14fa074402b40c380460f2c50a882909f61fd2041c07305de001c01182230106030c22682fb05fa0bbc16f800704b20e3c0ac8b59123228940c58a7c810701cc17780070046088c04180c382a600660818705003225f2041c36905de01cc9a980070046088c65282fb04e207c423d9387038204741d181bc80e7113405b82fb05fa0bbc0038023044609c416f825903ea086c03980cf024e2a8c20b81d5018a00145ac8a7d0186243459180831351033e03980070046088c05b82fb05fa0bbc18090fd0ede1ca410582df04b201c406780d500ca038e1c780e280af174c02b40e3800a2d642e985e300ae1e248c487ab0f6e0c645818bf314dd035616f82ef05fa0bec0678007071e3302067c0070046113448180cf071e06cc00240cf800e008c481864304fa113405b830121fa1db43d282590562030c062c38f000d030e5ac807b18ea29f205dc005136e2934592407b800a2c34529899e80e7001c0118223043609f422680b705f60bf418090fd0eda1e94105827105be01cc551841703aa01ec00280150ba6271457d89c080f7049c32182b3000a006c529880680e7113405b82fb05fa0bbc0038023060243f43b687a505be003600380230446082c12c800d002a26b44c489a118ea271a006c27d00190056002809f2802293459c400d9206190c00d800d278e0ac2006c005025a006a003c073018a02ec0f68007033606340e7400780e6031400a807b0176038c06781ed01fa03e406b8007178e4d3c09980c300e607b400380d502c608c4362800d08c104ce2f7857f0b0a2044483807681c707b406b8109059a1b4445387050322007426e40cf80e607b407c8007044619b43e08ca5178e0e5c9a78153053a09e205dc07b002a01cc06280fd01f202dc00381e30176158c067823d1a721c4c0c9846101c6001400d855b0ba60b7496040cf818a005403d80bb011e01cc07c80d7016e001c12580cf01c604cc2bf858500ee2f0411a838b09c504ce2018105947a0382071d3c3060a03864b885a314a602f2067c08f000e092c03c814f21fa1dbc3e6807301ae05cc3218109059a01dc00e8bc100ba2c2c2f9888509b6067442d8ec0817701cc07c93fb000e088c33687c1026501ee00a8073018a03f407c80b7000e4d2c13480e1284205940f68415229201ec11080bb033613dc62c40bb83da02ec10885bf035502ee0b98365019d01ee0f68165082a452407e80f9000e088c05d820b0f82086403489cd047e057c03d80e281c309a400380c52696005403980f901fa05cc047804901761c9c9e18099019f053c08280cf06d2148431888af0b16069c85540cf841a4a2402e8017110a4ccc75c89c9115d02ee07e80070176088a024c66d0da2156c3bc804902cd005603980c501f203f400a80e1037605b404c8073000e2f1c9a780cf042208fc2df84b708fe077422540cf80e6001c0f6824b00f2033a0b6c0c5002a01cc07081bb044203e40b641bb80e603e49fd80fd000e088c0cb87c1194a133c880813303da2f1c8de874f10aa4d3c585801710221464286851d08fd04ce06b808f0e0e14fc12580790266083c1c9801c82672d7426e40e181f2038411087271b9d038607e80f9000e088c0cb87c104321d3c0f680e0802b01cc0628007002a08840998045013207b407e81ab898a289a099c00700e600542c380c5026603e431381ab047a34e4227871303264e1a0d5c08f000e15242c1857d00e6190c06b824b00f22f0403b85a7163a017403a82e90be603e40b983dd110a1e5c16b819d1d822504457419d9a621e6435488271d9d005603980c5026603f407c80d7000e088c0cb86cd0f8200549688102802b001c047853f0496005400b821d00ed005603c808f002a0f72099c0fd04d21de431a808d0266088433282e905f2169411a8456826703f400382231206038604780bb8a7e02be14d8299083612bc0468adc80ef01e400e8bf480e701dc05d80c500e6001c07081bb026602bc0f78429012207bc21480c304623a041df824a81872c2c1fd8cc2815f031403980bb00ee03840998007234e02bc11e871301860b6c2a286d723560cda061c08f029e)) (q (ReplayFast.packedGroup 6 0x3dc06884eb077a13849b8803f1fc1034605b804700aa028c07b8221089a0f741cc9371241a1dbc39a802f0ed645843b3911b000e00fc7f58fad1fca3f447e9827f142208a42ca403fa41a1dbc39a802f06161dac8b087670fa244bc29893452692459420692fd0cf605542e986ef01a2447405a86691086212442087d9036a46241bf842d12da153401f40f784420da49068767226a001c07b84ab09d60ef417883fd099604ec1ef848508160404a1c8e908203001c66693730ba649946168e971d1209fc57140f786d2011c906876f0f9a033c1ee80ef06de03dc1f48b9b02e2513c2348c7081ef453c76540ef8a623b047468ebb0d4e1032063ce871d363a5475a87a30d263ada051c0b706d2011c906876b22c21dbc39a8531000e088c1058e0f06620d144ae8061005e4d248b2840d25fa121ca008a05026901561b4920d0ed645843b39135000e158c1ba837b0446383c6598eb5068a332c03784eb077a1384841404781de040402a800704ea008c05b8223041648343b591610ede1ca416f8243047619b407b80c7004619b405b853107960eec1fd8103014615642e98047185a16e49328b40818f001405d80570f0e031a07bc76d0f4a1dbc3948ea51daa170c5b181371d8e03dc15940ef820e0154080800704ea001c0118223010602dc16f82fd048608ec077410d93ae29345a440ef804648343b4870f0ed6458429883cb07760fec1fa855901de459443c8ae11fea1a9c7f840ef8cda088c105920d0ede1ca402b878f23121fb43db89fb01de360c4d88681165d03be906876b22c21dbc39a85c30b7200bc45a80ef247a1f5a083c023016e0c2c00380550202088c041820b241a1dbc39a87290ece1f44002866d04ea0f2c2f385e500ae4fe416f82430f1e1e345ac80bb0fda170c2dc802f0d4e22d4350923d09a64dfc32590c882030154011800704ea0f2c071c3690446082c906876b22c21dbc39a8007048602dc70785570f0a0cd45088595005e500202ad20d0ede1ca4067805501ab001c13a838f0046088c01580d3024e040202ac0d5019e0f3c1b483bb000e09d416f8023044600ac906876b22c21dbc394853105fa08ec06980b71c1e049c08a810301c601540008037037e3b1a081d16522d23fe2071c09f0446082c2e98a4d12da50048c4810d169103560678023044600ac003838f04ea038c06a920d0ede1ca4080c05b01ff001c13a82df071e001431480b681ab008c11180cf0056001c1b4827501aa038e09380d385f603fc3208b3f1c1e02c406983f7270d035601183cb0776001c13a83cf06ea0da4111920d0ede1ca406780e5000e08ec0718e0f00aa071c06a40e385be0da4111920d0ed645843b787350ece44bc29880070476383c06a80e301de433c85d900d1fe219542fc8423193e4d1415f879d026903be45a8fed199642fa071ca150e3a1a9c81e40d58a623b2c6b68e9d06220d7420640cf800e09da062c3f70201030e5298596814743cc45a90de81070e0c70740599cbe36c472c88b51c91011e66588b51ff100be04f80a30111003613581fe800f001c1e68007079e001c011822300b2030c06a866d0602035c015808300ca00341258079018a08c49528bcb005e011c09381512635011e0118223008e010c3368029016e0d5c40293fb046e14440838cc9021e498a02cc0c3000e008c06a802b0106088c006821905360a6408d809100ba008c336830100ca080c3b787290446082c05b830b0496040c11282350ab212bc067812702a21c6c02c809f006609443c79189036a1edc58b8b391212170c0bb8884819f00a49e18da71975030e00380830046088c00683cf04960354015826106ae065c880910b0186038c42a81ed071e100a061c0070046088c015826106ae065c1e7910b2202035c8d780c3194a033c42a40c3800e008c36686430a2205cc180802b04061db4418822304ca086414d811b26fa017491f822d110a3aa43098ea08107020c0a980070046003404180ef04f6035c015822304ca086414d82990236030c6228ab50207311412585bb03da0d5a061c02b0046088c10c811b012200ac01182230432046c02e80b7049608949be8075046a16ec257810302e64fec9978797067215640118223041628f43b288850b860a5c6718b49018624ba081c02b0046088c10c811b049608d413e830121fa1db43d281f1024e0acc4848a6703021afa077c083000e008c11180b7001a11341e7824b01aa00ac13093d9032e440488580e3017a25c442a8a5303da168a071c00700460f3c111824b005609849ec819704321d3c0f68b3281ab003413d4083800e008c336800d000e008c11183cf235e09ec01580d7022a4f640cb91012216020c9a583d9194a033e0f6838f019700ac4064083800e008c08a83cf00564f640cb86cd01ae092c11180b726fa040c91f81e3045a020c062cb0b17ea14545ff4083800e008c06b83cf02060c0487e876d0f4a045401593d902e6092c11286430446082c13e82190536046c158805d21fa1db4418844d03c2190c4428083000a030e2e9815b04a62f7c4d140839d66032c756400d848a0032039c3f706d50036003802304e20bbc17e82fb00e619b4041800d02a5020e0a58007004619b412c8065104600a409880e7105a20a427d83cb0b710036121807301060fec13880730296) (ReplayFast.packedGroup 6 0xeec4e640a78296028e000858104ee096407340898002367401f88b8810700040f7847501b6127203dc13b01920b4c61693ee80df00041b8405fa786130c10a405b814e39f2019c0011f4e34a40198a9280b3142c04a8a2d002e4a2202bc39b0d4e140c199405580021afc5ac82271f563dc43558fa2809b00043548c20807f00046ef86a71bb100ce0008c328063000410981db061900be00083cf07820f4c24e80011f3a3e647bb86ad06a5001e19c838308424f0a001c97713be4b3c4f44001800600cc01780230442053c87e876722360004003838b0061001e40b8001800e00bc110803f08820004032804d07ee513c1ea8152809b00bc011803f029e43f43b39135000205c41de9371055a38c2023c5c9032a074c26584990a0a330c383843a807f00bc0118221029e43f43b3911b26e200c201cc0fb01e602b40264031800201940038de11bf21f4c712402f805e084411180071c1e00bc1e682030ede1f340008065048a08fc2e285cb07ce0ea497b8e251c5e00fc6c186430bbd00be1118001000e00bc01c82030ece1dbc89a87cd00620da418983df07d24bdc71884e71b4900c60178031044500e61118007010600be0178039040605e43b787cd25ee00fe0bc800100ca38ac71287fb1c5d00e6067802b005e000400380b707760f2c3b28039007e0ce413a800100ca001c11d866d0542054a01fc0010eca019400382750cda016416f8657017500e60178001000e09d42ab80e3236a22dc6ff402f805e00040328039115e389471786711c6500e601782030ed645840038369122e011c27583f700de00e401f824a808f00bc48b895d06d2080c3b591610eda1ecc3b3913500020ff4270836d077a0eac1d6806f00720f9c94481850d5a0bb201cc23b1966332c1a2402f805e0e3c07f89b4805f0004003827707760f2c02c836904460c0487e87690e1e1dac8b0876d0f4a1dbc39a802b04ea0b7c196844d0416019417e823b01a602dc0938115061600e42e9828f021a0d7415a86ef005e29349fb81bf008e245201cc0391cb638fc32a8d66807345948b48dee806f03ec0a64001800200ce00381a08063001c70740018006000200ac21f01220302001c0071c09000600a80370002088401c8007029e43f43b687a526e240b48048fc32152028c85b40018072001c6bb837721fa22bc31887670ede1da481690091d7e42cc09b8e370cb61e4c39487350e1e016c0008003006200cc27c927d026a1b0405a808b04c60bdc2a18849163100de00a803700aa08840a790fd0ece1e4c01c80cf000e09bc02b937120123f0c3d190a080af4dc48164055807200546bb90fd0ece44d4111803700aa22bc85983891a0233641ef814880ab001c11183691c1d00de22680150072001c01b8221029e43f43b3876f22361f3402b805525ed015e8169009211a1f4c7e14055829e43f43b787cd0ece446c003803913ba261455f8d1f04fe26748a7908c806f00e40fa8d77122e43f445787670ede1da48168d211d7e423485987d10e521c3c01b872500ae379200ac05f070602dc003827505fa0bbc17d805f05be0054011866d007220b411182030ede1cd410581f500aa00bc03d8b1b1762259c54f83fb0bb62eaa03dd3f70dde043202fc00704ea0b7c00a80230cda00e44168223016e383c05d8b0518f5015601c896900a9015e9c6937f1b064cfc05a80b3103604ac2e8805f1add00561c7801480ab001c13a82df0bd63a9c2cc82bc802b080c3b78729019e03540118223000e383c067802b04ea08ec16f80b704061dbc39a820b0072358c1dd80d315e2045400a8088808f21bc2ca858f03d500e6003803904e900fe5f081888073090c01c803f05fa0b7c11d80b7008e22bc02a807b044203dc110866d008e001c02b839707ea0c4a02bc20b008e02dc185920d0ede1ca43b38531000e07d40028b591c1e02ec2f185d30b66015c06385650f1a0ef44c685070c3e19d4269407ba41a1db43d282230206158c0804055915e48343b687a50ede1ca42988e5d01a23ae47608e8d275a08846738137199a00c402d9247026900e601f82fd05de0bec16f8243047602dc0678047241a1da4387876b22c21d9c3e888af0072082c110805500f60e241fd80f701de0ef40859023213207dc84140f782023f9a077c3dd07323664063937f11b63f7a03dc047115e033c10580b7089a48343b7872901ca001c0028b591c1e174c02b878f23121d5c420911d018e12ac2758a7d0276200c03d40c787ba25441cc8d990fad015611088af241a1da438780071cba3af476081f71ba23ad201cc8af061648343b687a50ece1e4c88d80070446158c01c81011fd63f447e98fad163e17e401a827f000a2d6412f82170306174c33d82048073088c90687670f2614c40038ec11d2a3a340778e870bf2164c01c80c6807f090c01f804705be48343b687a5047602dc02a8563044203dc08093710207001c7f58fad1fc63f440518fd2820348343b78735005e0c2c3b591610ece446c8978531268a4d248b2840d25fa19ec0aa85d3223a1bbc05a88410cd246243d4896d26160a342a592ca81ef48343b687a50ede1f34298916701a3001c7608e871d363a5475c80a38cae04dc66b405586d2001c1118e0f02f100fe17e82fb05be090c11d804700aa028c11080b7089a0da49068767226a))) (q (q (ReplayFast.packedGroup 6 0x11ac0bd812f0132065c125838f06f904be1088003003e04bc098c66d000504be238844d016e0784060c0c1000a006c5298d3a825b084400f827a800708440014001800205ba035c00100d504ae000818682470004145411d80021092004c0010011046e00087e6822300041a8410f8002072a086c00113f9042e000849c820f0004649410380022002080c001088903fe000858081ef00046ca40ef80023282074c0011ea5038e0008f5081bf00047ae40dd80023d6a06dc0011ce903660008f4e81ab00047bb40d380023d5a068c0011ebd03260008f38818f00047a440bd8002375a05cc0011bb102c60008e7c815700047c6409780023e12045c0011e59021e0008f2e810b00047cf408180023e9203ec0011ec101d60008ddc80db00047ce405d80023e8a02dc0011f2501060008f78806300047b2402780023dca00ac0011ed5004e0008f6c801b000419d400b80023e82003c0011dd9000e00f80310006001c005844d044602dc1c78389013220440068197221600544d3821923d214ac11a853f081d00362268273161213ac070804116d1002e0068013047a088c1c783fb00164fe468d83f506fa0f7497280d8801b004c11e8223071e02dc139805b005a082c32080270916003202dc23d005a09cc2268223098614fc070847d00d208d43fe4027889a016c1fd809c802720440098641004e02c2009c81104460e3c22680b704e6004c261853f03e211f407087fd053204bc04b80688027088c226820b016e0204038801504ba018c00984c707cd00561fd80e0800f000c1118031003e001c11e801500ba0e5c0a991fd0abe01b4295807500fa46dc1ee81230f2d01b669993fb04e60214057829b0e0e142c96c804111150176000823d27f609ec0048173044a088c10580b7070601b410c8da70a5605ec02e807d07f64f0c7ce8f8d1f2239f42c8808b0e5a02ac89a92e11f3101b605e89710c16468c377878f18a62074356920f07f6168a00ac007047a000c11180b70062007c1b4806d072e054c8fe855f010e02e400a84c306964df48db83f507ba226409180df03b100560a9801f002902e6000815707ce0cec7b88f6b1cee017c60e81a90cb61812043c22300da054c11e8273005a0a6403485bb07f607c2036c27b005601b426181f1016101b6000800902a6005600081cb269629b2003c003044600c400f8811000e0e5c0a991fd0abe0264000825d0102088c10580b70026160401383c10a7e005202fc00107ce04dc7b5401380e225dc04f80b90e724624432896d0d86204c50d8a0d05c2311a003c01f00d9000e000803106d201947ae8f5f00060e3c7a88d6107121f147a987d107f605d2001c0011eba3d7c2928065044602dc018801f06d200a40638225047a39d40018173000e3d448fe80e9010e208c02e852a800f0e0c000806500523d747a983fb24c60c14664841f259e0f8a001c001003e00c4063823d1cea08940148f5d1e9e019405b83690006001c7a88567183a4b3c1174007805600a41c180070d36004c02f4007800200ac0148f4f07f627b429b8231000d000e0008581104605fc00140c7902202640008f5f1e72164c40880291e9e088c1b4806d072e3d44652825d06661a6c1fd89ec80db0f3c40840318192088c00f80c7006205040a180d100da143c10c815281a303ec111881104c209d2018c0b70192007c9378473089a031c093836904e611b40188153117a00146a28a53185d033e000815706760ec47b840c9818e0324111815323fa10f4048801f102208d429f82d48193007c063800104ea00241c180c904ca054a064c001039604fc53680ab27f1031e000801f24de049c1b480c71e9e35dc064838901350326111814b072e47f4652843d23ca0d64533813907ea474c19040c78002007c7a783cf00023d740938e75000201941c183bb07963d4c7aa8f5b068e2a9a00fc2fd003d02d600080651eba00a47b093471ea5007e00f80b508e2030e22682df016e030600d80c3000902d62ad801e80b701c422683fb07ea0f4402d8cf30bba1e3c8c48d430f6e0c5c59a405b81824f1c5438b7716f228144de40378002016a00fc2fb000200dc4fe8223048608ec00f8271016a0e3c0008c7106d20fec23e915902a6087c7af8f391ec23d447a485410b2607e42fc83da81832cac4d58a53165902d61c7853f000211cc07d812704e227f41b48389016620642bc82a10766143a059c153013700040328f530b6e3d4200fc0b7061608ec12182ef006e1134111820b06d209dc00f83fb08fa0e3c016853f0076054c4d3829b04d20a644b787fd08fa07c438383d100e202dc2268389050617fc06e83af02d210e404d84a7062a12ac22a878f103a13943a940a78002376c32a8dde807700047ae8f5f1e723d847a883250be1007e13b8223024e00ec3a091d70e0e029c8f2829b012e106c03f9235003e0ecc34c87de814f0004226822304160da4652838f07ea0d6c0028153067e0e942cd8f610fde081c7a8856503f2183a01bc2fb0002072c4fe82ef048608ec0538271006e0fec0f88c710ff202cc8ac89a727863e648db83c300560c1a059c223194a0e5c01580b187ea02c201bc0010446049c07d80f3006e1fe40598899154a0c4c2af804b12960edc1cc84cb10f643da059c0ab000237647d0882f1f0900de1118bbd006e) (ReplayFast.packedGroup 6 0xec023808d0325011e36c800307dd00ee2e480d70b0615f404781f100ce101412540258cc608841e44021804617240b88343100a011c1f591c28003000c11180c30002329407b827504f646bc06b80ca8003030c08082230416023c722844d000e078c05b80032696086404e809308f6092c8ac8225235e4df412c827b04ce0004010819701960434375942b07be009401c803b09d220548c487a904a6094436381af013e0b1c4d2403b948e014c4e7403983c6174c129878f231220744208e470bda33140268053149500960448074802725dc4d482a71329002e0018482800f0094229800701f200ec00980b7044200e40058275182e160c2be8453022a03ec07c91a7036e2c2c63380ec8073000c003803b011e08ec0128453022a004c110824300720bbc07c84d50956016e07582908027004c0128007022a000c08580a501ed00ee0098025000e00ec0414013804a114c00380f9002602dc01d800b000e0094009803b000603e422984010276160c2be80b70ac6469c00e848f00a300142e98c2d24ca2c8a01dc58303de11d4991842901220ef4144894a8027000c012845316b2001400380f9024e02dc111803b0802014402d844d08de05ec009848f27ea0adc0ef898705ce26a2009c401004e0584009405b800603e422982230076023c0db848f019d014605b845300060b7c177866d089a009a01dc1ef08ea16841424025800e03e400180250076088402d8051011e01bc6b98c09248a2a840548015250e299a037c0fb01e601441fe80ad19862c2c03784790daa05ac095406f8046054c035c065035a038a02dc03b0442000c0118025000e016c047806b250e4914027c153009d01ae0018007004a00ec110805b011e008c05b80f916b2047401a81531ae6302455080a90261016e106802301f2049c2618b5900b6054c17a8c0905aa2fac2478523023a0f9c676808680b7310406c403b804a001c07d80f3024e000c111806b00b6050c037808f08f200ec03f915907ae093203fc08f044632940a980df01a214940598cfb101900ee012800700d6016c001806f08f2023c22680b701f2049c01d807f227a009a037c007004a01ac02d81410286088c07d81270006130c234855500de479410c8607073e143a037c00302a600ec06f940f034614a4059406b85a201aa02dc223004a02dc00380fb01e6000c02d808f00de01fc045811704324fe4287809b0a7e12bc11a8091123d026e04781d719f6032a045c08f234e088c0938ca502a6037c06882f30a4a0ff49b5809b1786079a03fc22301f2049c001803b070a123a037c21301b2005432d80ba80b7088c0938bbd188a15540a980b4804b001c07d80f301f2049c00182450476090c17e827100b6008c1068221029e479c03780250286050403f8355011500e607c83fd00720eb415183dc8117008c08380d1019201f40718553069e073406e81c325b2011a03fc02300fe054c083407f88d2000c2484025841a008c07c91a701de4b6403f870709aa0ff41de82a3087e009419b407f83de2ef4391406f82a604b202dc00704e20bf417782df016e03e4001805b089a088c707806f08f2009c8ac807e80df000c0038271016e016c1118e0f05fa0b7c07d80f908d201a407b83f709e60eec1e584d700de022c10c84ad0866001452685168117000c1118e0f00ff054c03dc0df00ca0dd40744069800602dc16f862b000900ee5ac803b02a6034403e83cb0d4e037202dc00704e20b7c05b8003021e02ec02bc2231c1e048a003c00704f500ee6bb8223194a03dc0594007816e0bec17e80070296113423a80c08017113406040078296015c001800704422a8400380230006330c0938fcb017e054c411807d0cfe038a003c2770e82475c0a5844d05fa015c38382ef05f6090c11d824505be02dc0018223000e00b429f800b053601a416a85a500fd002e1858ca501ee054c01d4007844609dc8eb844d0e0e01ec10d91e504ce088c13b83fd079648d4100833d08260ed421b817d01720374005800700b62bdc0404027800a009c5918a53135101ee9a98ca50796022c03783fd248601ea045c153020629f202bc1ef0a4e000c20b81451516044c7e54027827600145ac840114fa48b48ee87bf0f6e2c343ab87a90bad007e05084c107b9000e0458027003e09d406b8ab50006161c00f8027019a08440118057025e092c9a5937d044a09d463382ff000a03c43c783fb07ba207435e87530956367a098c09d002904be0018587003e0844011815300ad033611080028117007c13d4027800615fc2c28221072a009a033c5bb00ed009e00f806724de000c2c38211234e00740a99245250e299c1f38027001a00542fa808680cf000c011821100af0da4027c0e3006b0364068807d0d520ccc281841c803f084400180230b0e0b7c00f823b04860bec17e8131016e08842c2807104e2158c1b4803502a609f4258829f07320eac0a383ff0856001414891bf0482071201ac14f06d2019406880e300fa036c06480c7025e0cbc045831d049e015c2fc82a5106e1c2c066859305821f1401a8067009d04c600f812704e2000c0118211029e161c11091e702a604be1b4812d80ca038c676808a803f007c00182fd05de0bec1ca827704b203fc50b8a0b147231d44f1401f80060e540a54003825a084400f80030262)) (q (ReplayFast.packedGroup 6 0x19ec3344017848a002c006801701c6208c0688d610a5e1f3c3a580ff00ca241462f4017803a0b7c00580030002003426f80b7000e190ca10812901c600a44ea8292801702dc001800d000a174c00084c316b20c2c003800b002e003c00f80d90042036403e86ab098a0372010c0e5089a00145ac86ef00e2123c4a3846526962b6c32f813d0c461a7c299401f8016007600680070033000c660401784f6003e00680688017006c00b800f0afa08842c1800b001e088400b80010036011400680030032091c1e980548033067c0f681aa801709d406b80010e0a001c20292690016092c221840707ee167a005c00b00ed003e00b80010036001c111870504ea1b3400e91ff00324fac007804318e2058c0f688aa802f000400d8705000e090c12282fb18e249a400e857d0b06198c00b401d92fa088a00dc27b0027000400680b70486000c2618b59000a13ac58489b51642281453c400d801a008c00084c3016e001c009801b003a09d400481230446009402582650492026404a401d8006000400680130046001c17782fb003a09c402b401d8036008c261805701fe096408780e68037008ca10802480270034000800700060f3c009827504f600aca2293cb14820162009c013001a008c111800700060bec00d802b288a31c4934847f0a1212e410f401b85f60914009800d00460f3c00084c3000e006c03d84eb003a01d4053803f172d007626880050ade00ca00dc00d0046088c00080030dd215540398ca4802700340118223079e000438283cd09ea004c13a824b091625f2009c2df0002003400183d5016e001c009802304461554062807a8027008c481400d8002000c006810b01de01ac009801b0921004e009800d00025084317801583322c2a009c00d0002000c11d8245021603bc035801307aa23fc317944f05d20fa4264401382a60fdc1af400d8002001c0018013002a041c00680e30b7e378c068807d01a617dc275839b01b900560038003002611fc00a801b8e4e054a00ac003000e088c07b85692855004e2268001098602dc003800307aa004c2b1801504f60394022811109d600141488997185a227c421874d00361aac05c804106de025a00dcb83138e072451c4015800600041ea8013002a1244083401585f60914121800300020f5400986630b0615f43828007002a49a400bc4eb08b10056122823b04860b7c001800107aa004c05b800704ee00b4002801512b6293414840158442160c3bc850104d20ecc17440138446155407b400b8c6a4d2c17c896f256e49d409240018002000c0038a3d0006001c000800b0906004c002808f016e00a40368a3b07fa0eec1e78a5307be02ac89f80b0801700540098001011e02dc00380030016005c2b1801b14461c9c027401b800a174c0f18029258228ea00bc003000e02dc00a80130016005c000801b047a28f4047802e8037088c1058003000e02dc00a8013001600142e98001011e092c11282530f1e207451e8b6103c600a42748a3a802b001c17d8003002602dc00082df01760bf40f1800b004e043a009c001011e02dc00380030036004c01182750012088c1058483024600942aa804b04ca099c1ab93fb0a7a0f441258a3d0606043c11280bd098200e449740138036000405b80070006004c24180ef00d60ff41f483ed07be04140018007016e000413d8483011e053c13a81e304ca1c9c5118ba500da005404280ab023e25bc354911f02324a1c03140138006004a00dc001000e000c17782fb05fa006c011800b00ae09c408780a28017001c000800a8037001c17d82fd04860b7c000808f016e000c00d814f003a03bc03583fd07d213540a98727144600dc03680d50156063c8b3401d998607c422684810e4e0384083855316b600841a182cb03a5006e00180070002004e241810a801b019406f837b01c50006000800d0023008c336400d800204240018007016e0034008801703c22d6404780130afa09ec13a811d01ae00d400d801d156a092a00ec00300f2007448c82e31641006e0068003000e02dc0008011002e078431a896f2696123c0498d330091005e06c805f003d0046006800704f609d406b8ab500060004006866d004609ec13a80d701de0ff41f486d100d6001c0ae857d0212078c04780b70496135403c8bc100ee12ac00e8011002e137499986eb006205cc4ad801b052200140908c30806309ec13a80d701ca078404781b103720f9c1bc8014801b0b7c000800703c6023c05b80031c8a0bec006866d004f158c2008050801b0bec177808f001a090c0008003004a008c07784d50956023c722805a804b088c6528122803f00144ba8a4d14250036000800c80270004336400d82ba19b2000c44d011e02dc00380031c8a00040028b59018600940068023023a00d45128a53002500360018007016e11340478e45018600940608223194a003407a80fd0132065c26791af270e032c00f822c804b001c0018001018611ec0478e4516b2113405b934b0e4e35cc8ac800d0f821b34125937d004a03f40cb80af247e14fc5a8800901021aa402e4025891e009a006c0c304f500060478e45089a001c0f180b7000600042b18023018600942a485cf0076041c08d8111001a1aa457e831b11124b0404f8b43149d00361f2800d06de00c201dc54904ea09ec33186650046) (q (ReplayFast.packedGroup 3 0x251c1718c63161d001e0028001000e000c1e7800b00365114520805906ad002e00280230002001c00182fb002651141388c710a12088c10f89030bf5001605b8003001a00142e9800109862d64003800b002e005400c80d9005201f400286a916ae2c8432989970bd100560058001284218bc00b80148033002c0068001000e000c00c94210529005e0058003001a001400084c316b21bbc05b85d30616001c121823b048a0bbc17d8071002e0394138814f003a038c01480db0192034403e80c700c20d3c34e85f9007a1c2c89588030c8e184200ec0050ba60c2c660800509862d6437794210cda4c4c48c85630c3a) (ReplayFast.packedGroup 0 0x60004261800d16b2001401180070022003c004810f164a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30860 : (runProg 6 (evenMask 217) (s30860,get4 s30860 0) p30860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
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
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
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
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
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
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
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
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h2 h42 h68 h82 h84 h86 h88 h90 h92 h102 h104 h106 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30860 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3733,(R Z7488 u122 122),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4987,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2095,Z6042,Z2095,Z2095⟩,⟨(R u113 Z2952 113),(R (R Z6818 u68 68) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z247,Z3959,(R Z7732 u122 122),Z247⟩,⟨Z1344,Z5156,Z1344,Z1344⟩,⟨Z2293,(R Z6214 u82 82),Z2293,Z2293⟩,⟨(R u63 Z3138 63),(R Z6914 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z512,Z4464,Z512,Z512⟩,⟨(R u86 Z1546 86),Z5652,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2515 49),Z6514,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3291 127),(R Z7108 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z689,(R Z4755 u72 72),Z689,Z689⟩,⟨(R Z1844 u40 40),(R (R Z5841 u42 42) u106 106),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2687,Z6690,Z2687,Z2687⟩,⟨Z3521,(R Z7257 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3764,(R Z7643 u92 92),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5014 u42 42) u106 106),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2191,Z6092,Z2191,Z2191⟩,⟨(R u63 Z3024 63),(R Z6837 u68 68),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4046 u72 72),Z7757,(R u15 Z309 15)⟩,⟨(R Z1390 u92 92),(R Z5191 u120 120),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2342,(R Z6248 u92 92),Z2342,Z2342⟩,⟨Z3185,(R Z6976 u92 92),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z556 79),(R Z4548 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5710 u42 42) u96 96) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),Z6561,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3342,Z7161,Z3342,Z3342⟩⟩,⟨⟨Z719,(R (R (R Z4842 u42 42) u72 72) u106 106),Z719,Z719⟩,⟨(R Z1893 u38 38),Z5862,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2731 113),(R (R Z6719 u68 68) u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3581,(R Z7287 u82 82),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z113,Z3826,(R (R Z7666 u92 92) u122 122),Z113⟩,⟨(R u86 Z1111 86),Z5047,(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨Z2235,Z6140,Z2235,Z2235⟩,⟨Z3068,(R (R Z6855 u68 68) u122 122),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z408 1),(R Z4132 u87 87),Z7782,(R u1 Z408 1)⟩,⟨Z1465,(R Z5486 u87 87),Z1465,Z1465⟩,⟨(R u102 Z2383 102),Z6312,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R Z3229 u122 122),(R Z7000 u122 122),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨Z595,(R (R Z4656 u42 42) u106 106),Z595,Z595⟩,⟨Z1765,(R Z5748 u96 96),Z1765,Z1765⟩,⟨Z2594,Z6595,Z2594,Z2594⟩,⟨Z3399,(R Z7196 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z747 79),(R (R (R Z4885 u42 42) u72 72) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z5942,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u102 Z2787 102),(R Z6743 u68 68),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3619,Z7359,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3868,Z7694,(R u1 Z200 1)⟩,⟨(R Z1259 u26 26),(R Z5124 u120 120),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2262,(R Z6182 u82 82),Z2262,Z2262⟩,⟨Z3096,(R Z6884 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z4342 u42 42) u87 87) u106 106),Z7838,(R u65 Z450 65)⟩,⟨Z1503,(R Z5603 u96 96),Z1503,Z1503⟩,⟨Z2470,Z6442,Z2470,Z2470⟩,⟨(R u127 Z3258 127),(R Z7036 u122 122),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4716,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1813,Z5784,Z1813,Z1813⟩,⟨Z2645,Z6654,Z2645,Z2645⟩,⟨Z3464,(R (R (R Z7237 u82 82) u92 92) u122 122),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z764 15),Z4911,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1989,(R Z6008 u68 68),Z1989,Z1989⟩,⟨(R u127 Z2849 127),(R Z6769 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3665,Z7445,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3741,Z7595,(R u1 Z15 1)⟩,⟨(R (R (R Z889 u2 2) u22 22) u26 26),Z4992,(R (R (R Z889 u2 2) u22 22) u26 26),(R (R (R Z889 u2 2) u22 22) u26 26)⟩,⟨(R Z2104 u42 42),Z6062,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2958 113),(R (R Z6823 u68 68) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R (R Z270 u2 2) u22 22) u38 38),(R Z4000 u72 72),Z7737,(R (R (R Z270 u2 2) u22 22) u38 38)⟩,⟨Z1351,(R (R Z5172 u42 42) u106 106),Z1351,Z1351⟩,⟨Z2302,(R Z6220 u82 82),Z2302,Z2302⟩,⟨(R u127 Z3152 127),Z6924,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4500,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5660 u96 96) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z6538,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3317,Z7118,Z3317,Z3317⟩⟩,⟨⟨Z694,(R (R (R Z4761 u42 42) u72 72) u106 106),Z694,Z694⟩,⟨(R u104 Z1849 104),(R (R Z5845 u42 42) u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2694 u120 120),Z6696,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3538,(R Z7263 u82 82),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3774,(R Z7648 u92 92),(R u65 Z68 65)⟩,⟨Z1038,Z5020,Z1038,Z1038⟩,⟨Z2203,(R Z6102 u82 82),Z2203,Z2203⟩,⟨(R u63 Z3035 63),(R Z6842 u68 68),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4077 u96 96),Z7761,(R u15 Z318 15)⟩,⟨Z1401,(R Z5435 u87 87),Z1401,Z1401⟩,⟨Z2347,Z6262,Z2347,Z2347⟩,⟨Z3195,(R (R Z6981 u92 92) u122 122),Z3195,Z3195⟩⟩,⟨⟨Z567,Z4572,Z567,Z567⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5725 u42 42) u96 96) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6566 u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3357,(R Z7172 u122 122),Z3357,Z3357⟩⟩,⟨⟨Z723,(R (R Z4849 u72 72) u96 96),Z723,Z723⟩,⟨(R u102 Z1899 102),Z5868,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2743 113),(R Z6726 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3589,(R (R Z7291 u82 82) u122 122),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3831,(R Z7680 u92 92),(R u65 Z129 65)⟩,⟨(R u86 Z1122 86),Z5052,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2240,Z6154,Z2240,Z2240⟩,⟨Z3075,(R (R Z6862 u68 68) u122 122),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z421 1),Z4152,(R Z7790 u122 122),(R u1 Z421 1)⟩,⟨Z1478,(R (R (R (R Z5491 u42 42) u87 87) u106 106) u120 120),Z1478,Z1478⟩,⟨(R u102 Z2394 102),Z6340,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3241 63),Z7007,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z614 u92 92),(R (R (R Z4661 u42 42) u106 106) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1783,(R Z5752 u96 96),Z1783,Z1783⟩,⟨(R u49 Z2598 49),Z6610,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3418,(R (R Z7215 u82 82) u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z751 79),(R Z4890 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1959 102),(R (R Z5962 u68 68) u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u86 Z2797 86),(R (R Z6748 u68 68) u82 82),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3635,Z7365,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3878,Z7701,(R u1 Z212 1)⟩,⟨(R u90 Z1265 90),Z5134,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2275,(R Z6190 u82 82),Z2275,Z2275⟩,⟨(R (R Z3119 u92 92) u122 122),Z6891,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R (R Z481 u2 2) u42 42),(R Z4356 u87 87),Z7844,(R (R Z481 u2 2) u42 42)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R Z5610 u42 42) u106 106),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R Z2479 u40 40),(R Z6462 u92 92),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3263 127),(R Z7047 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4724 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1818,(R (R Z5817 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2655,Z6666,Z2655,Z2655⟩,⟨Z3489,(R Z7242 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z768 15),(R Z4918 u120 120),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u104 Z2004 104),(R Z6016 u68 68),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2881 u24 24),(R (R Z6778 u68 68) u122 122),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3680,Z7451,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3749,(R Z7604 u122 122),(R u65 Z20 65)⟩,⟨Z936,Z5001,Z936,Z936⟩,⟨Z2122,Z6070,Z2122,Z2122⟩,⟨(R Z2986 u42 42),(R (R Z6827 u68 68) u92 92),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4020 u72 72),Z7742,(R u102 (R u86 Z283 86) 102)⟩,⟨Z1361,(R (R Z5176 u42 42) u106 106),Z1361,Z1361⟩,⟨Z2319,(R Z6227 u82 82),Z2319,Z2319⟩,⟨(R u127 Z3163 127),Z6938,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4525 u42 42) u96 96) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1619,Z5671,Z1619,Z1619⟩,⟨(R u113 Z2529 113),Z6548,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3321,Z7129,Z3321,Z3321⟩⟩,⟨⟨Z704,(R (R Z4811 u72 72) u87 87),Z704,Z704⟩,⟨(R u104 Z1856 104),(R (R Z5849 u42 42) u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2706 49),Z6703,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3543,(R Z7278 u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3808,(R Z7652 u92 92),(R u1 Z89 1)⟩,⟨(R u86 Z1057 86),(R (R Z5037 u42 42) u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2212,Z6120,Z2212,Z2212⟩,⟨(R u127 Z3049 127),(R Z6846 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4092,(R Z7765 u122 122),(R (R Z349 u72 72) u87 87)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5454 u87 87) u96 96),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2358,Z6278,Z2358,Z2358⟩,⟨Z3200,Z6989,Z3200,Z3200⟩⟩,⟨⟨Z580,(R (R Z4624 u42 42) u106 106),Z580,Z580⟩,⟨(R (R (R Z1734 u2 2) u38 38) u42 42),(R (R (R Z5732 u42 42) u96 96) u106 106),(R (R (R Z1734 u2 2) u38 38) u42 42),(R (R (R Z1734 u2 2) u38 38) u42 42)⟩,⟨(R u49 Z2548 49),Z6572,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3375,(R Z7178 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4857 u72 72) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1906 102),(R Z5872 u120 120),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2753,(R (R Z6730 u68 68) u122 122),Z2753,Z2753⟩,⟨Z3596,(R Z7332 u92 92),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z150,Z3848,(R (R Z7684 u92 92) u122 122),Z150⟩,⟨(R Z1150 u24 24),Z5056,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2248,Z6163,Z2248,Z2248⟩,⟨Z3084,(R Z6876 u68 68),Z3084,Z3084⟩⟩,⟨⟨Z429,(R Z4178 u120 120),Z7794,Z429⟩,⟨Z1491,(R Z5497 u87 87),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6410,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R Z7026 u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z618,(R (R Z4665 u42 42) u106 106),Z618,Z618⟩,⟨Z1789,(R (R Z5769 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u113 Z2622 113),Z6616,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3439,(R (R Z7228 u82 82) u92 92),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z755 79),(R Z4899 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R (R Z5984 u68 68) u92 92),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u63 Z2814 63),(R (R Z6755 u68 68) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3642,Z7413,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3882,(R Z7711 u122 122),(R u65 Z226 65)⟩,⟨(R u90 Z1320 90),(R (R (R Z5141 u42 42) u96 96) u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2285,(R Z6196 u82 82),Z2285,Z2285⟩,⟨(R (R Z3123 u92 92) u122 122),(R Z6900 u122 122),(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩⟩,⟨⟨Z486,(R Z4428 u96 96),(R Z7848 u122 122),Z486⟩,⟨(R u90 Z1532 90),Z5630,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u104 Z2494 104),(R Z6474 u92 92),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3267 63),(R Z7051 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z669,(R Z4738 u72 72),Z669,Z669⟩,⟨Z1826,(R (R Z5822 u42 42) u106 106),Z1826,Z1826⟩,⟨(R Z2669 u20 20),Z6674,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3496,(R Z7246 u82 82),Z3496,Z3496⟩⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z4955 u87 87) u96 96),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨Z2022,(R Z6023 u68 68),Z2022,Z2022⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6788 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3697,Z7457,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3760,(R Z7639 u92 92),(R u65 Z25 65)⟩,⟨(R u84 Z951 84),(R Z5008 u96 96),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2133 u106 106),Z6086,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6831 u68 68),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),(R Z4032 u72 72),(R Z7747 u122 122),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1381,(R Z5187 u120 120),Z1381,Z1381⟩,⟨Z2331,(R (R Z6232 u82 82) u122 122),Z2331,Z2331⟩,⟨Z3175,(R Z6971 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z545 79),(R Z4534 u96 96),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1631 u24 24),Z5704,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2534 113),Z6555,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3325,(R Z7136 u122 122),Z3325,Z3325⟩⟩,⟨⟨Z714,(R Z4836 u72 72),Z714,Z714⟩,⟨Z1871,Z5853,Z1871,Z1871⟩,⟨(R u49 Z2718 49),(R Z6712 u122 122),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3572,(R Z7283 u82 82),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3814,(R Z7657 u92 92),(R u1 Z100 1)⟩,⟨(R Z1075 u87 87),(R (R Z5041 u42 42) u106 106),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2219,Z6132,Z2219,Z2219⟩,⟨(R u127 Z3057 127),(R Z6851 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4108,Z7771,(R (R Z377 u24 24) u40 40)⟩,⟨Z1452,(R (R (R Z5466 u42 42) u87 87) u106 106),Z1452,Z1452⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z6292 u122 122),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R Z3225 u122 122),Z6996,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z586,(R Z4640 u120 120),Z586,Z586⟩,⟨(R u102 Z1750 102),(R (R (R Z5736 u42 42) u96 96) u106 106),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2568 113),Z6588,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3392,(R (R Z7190 u82 82) u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z743 79),(R Z4867 u72 72),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1923,Z5915,Z1923,Z1923⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6738 u68 68),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3615,Z7344,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u20 20),Z3860,Z7689,(R (R Z165 u2 2) u20 20)⟩,⟨Z1235,Z5115,Z1235,Z1235⟩,⟨Z2252,(R Z6172 u82 82),Z2252,Z2252⟩,⟨Z3088,(R (R Z6880 u68 68) u122 122),Z3088,Z3088⟩⟩,⟨⟨(R u65 Z441 65),(R Z4320 u87 87),Z7808,(R u65 Z441 65)⟩,⟨Z1496,(R (R Z5591 u42 42) u106 106),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6430,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7030 u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4696,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1800,(R (R Z5773 u42 42) u106 106),Z1800,Z1800⟩,⟨(R u113 Z2633 113),Z6623,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3458,(R (R Z7233 u82 82) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z760 15),(R Z4906 u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1968 102),(R Z5996 u68 68),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u63 Z2823 63),(R (R Z6760 u68 68) u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3654,(R Z7431 u92 92),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3886,(R Z7726 u122 122),(R u65 Z237 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R Z5150 u42 42) u106 106),(R (R u90 (R Z1339 u82 82) 90) u122 122),(R (R u90 (R Z1339 u82 82) 90) u122 122)⟩,⟨(R Z2289 u106 106),(R Z6203 u82 82),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3127 63),(R Z6908 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z497 90),Z4448,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1536,(R (R Z5637 u42 42) u106 106),Z1536,Z1536⟩,⟨(R u49 Z2509 49),(R Z6486 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),Z7076,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z680,(R Z4745 u72 72),Z680,Z680⟩,⟨Z1833,Z5834,Z1833,Z1833⟩,⟨(R Z2673 u20 20),Z6683,(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3503,(R Z7253 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4964 u87 87),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 Z2061 104),(R Z6034 u82 82),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u49 Z2921 49),(R Z6808 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3719,Z7465,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3735,Z7588,(R u1 Z9 1)⟩,⟨(R (R (R (R Z885 u2 2) u20 20) u22 22) u26 26),(R Z4988 u120 120),(R (R (R (R Z885 u2 2) u20 20) u22 22) u26 26),(R (R (R (R Z885 u2 2) u20 20) u22 22) u26 26)⟩,⟨Z2096,Z6050,Z2096,Z2096⟩,⟨(R u113 Z2953 113),(R (R Z6819 u68 68) u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z249,(R Z3976 u72 72),Z7733,Z249⟩,⟨Z1345,(R (R Z5165 u42 42) u106 106),Z1345,Z1345⟩,⟨(R Z2294 u106 106),(R Z6216 u82 82),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u63 Z3139 63),(R Z6915 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4470 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1553,(R Z5653 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2518 49),Z6524,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3293 127),(R Z7110 u92 92),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z690,(R Z4756 u72 72),Z690,Z690⟩,⟨(R u104 Z1845 104),(R (R Z5842 u42 42) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u84 Z2688 84),Z6692,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3524,(R Z7260 u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R Z7644 u92 92),(R u65 Z32 65)⟩,⟨(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),Z5015,(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92),(R (R u84 (R (R Z1020 u68 68) u82 82) 84) u92 92)⟩,⟨Z2192,Z6094,Z2192,Z2192⟩,⟨(R u63 Z3025 63),(R (R Z6838 u68 68) u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z314 15),Z4052,(R Z7758 u122 122),(R u15 Z314 15)⟩,⟨(R Z1392 u92 92),Z5192,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2343,Z6250,Z2343,Z2343⟩,⟨Z3188,(R Z6977 u92 92),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z557 79),(R Z4550 u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5713 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2541,Z6562,Z2541,Z2541⟩,⟨Z3351,Z7165,Z3351,Z3351⟩⟩,⟨⟨Z720,(R Z4845 u72 72),Z720,Z720⟩,⟨(R Z1894 u38 38),(R Z5863 u120 120),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2733 113),(R Z6720 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3582,(R Z7288 u82 82),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3828,(R Z7676 u92 92),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z5049,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2236,Z6148,Z2236,Z2236⟩,⟨Z3071,(R Z6858 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),Z4140,Z7787,(R u1 Z414 1)⟩,⟨Z1470,(R (R (R Z5488 u42 42) u87 87) u106 106),Z1470,Z1470⟩,⟨(R u102 Z2388 102),Z6318,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3234 63),Z7004,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z604,(R (R Z4657 u42 42) u106 106),Z604,Z604⟩,⟨Z1770,(R Z5749 u96 96),Z1770,Z1770⟩,⟨(R u49 Z2595 49),Z6596,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3403,(R Z7198 u82 82),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R (R Z4886 u42 42) u72 72) u106 106) u120 120),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1955 102),(R Z5950 u122 122),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u86 Z2788 86),(R Z6744 u68 68),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3620,Z7360,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3873,Z7695,(R u1 Z201 1)⟩,⟨(R Z1260 u26 26),Z5125,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2268 u42 42),(R Z6184 u82 82),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3105,Z6886,Z3105,Z3105⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4344 u42 42) u87 87) u106 106),(R Z7839 u122 122),(R u65 Z452 65)⟩,⟨Z1504,(R Z5604 u96 96),Z1504,Z1504⟩,⟨(R Z2475 u40 40),(R Z6454 u92 92),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3259 127),(R Z7038 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4718,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1814,Z5785,Z1814,Z1814⟩,⟨Z2647,Z6656,Z2647,Z2647⟩,⟨Z3465,(R Z7238 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z765 15),(R (R Z4914 u42 42) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1990,(R Z6009 u68 68),Z1990,Z1990⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z6773 u68 68),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3666,Z7448,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3742,Z7599,(R u1 Z16 1)⟩,⟨Z917,(R (R Z4995 u42 42) u106 106),Z917,Z917⟩,⟨(R Z2107 u42 42),Z6063,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R Z2961 u122 122),(R (R Z6824 u68 68) u92 92),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u22 22) u38 38),(R Z4004 u72 72),Z7738,(R (R (R Z272 u2 2) u22 22) u38 38)⟩,⟨Z1355,(R (R Z5173 u42 42) u106 106),Z1355,Z1355⟩,⟨Z2303,(R Z6222 u82 82),Z2303,Z2303⟩,⟨(R u127 Z3153 127),(R Z6934 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4504 u120 120),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5661 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z6539,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3318,Z7120,Z3318,Z3318⟩⟩,⟨⟨Z695,(R Z4764 u72 72),Z695,Z695⟩,⟨(R u104 Z1850 104),(R (R Z5846 u42 42) u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2700,(R Z6699 u122 122),Z2700,Z2700⟩,⟨Z3539,(R (R Z7264 u82 82) u122 122),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3793,(R Z7649 u92 92),(R u65 Z70 65)⟩,⟨(R Z1044 u22 22),(R (R Z5029 u42 42) u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2204,(R Z6104 u82 82),Z2204,Z2204⟩,⟨(R u63 Z3036 63),(R Z6843 u68 68),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4078 u96 96),(R Z7762 u122 122),(R u15 Z320 15)⟩,⟨Z1404,(R (R (R Z5436 u42 42) u87 87) u106 106),Z1404,Z1404⟩,⟨Z2348,Z6264,Z2348,Z2348⟩,⟨Z3196,Z6982,Z3196,Z3196⟩⟩,⟨⟨Z573,Z4576,Z573,Z573⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5728 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2545 49),(R Z6567 u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3359,(R Z7173 u82 82),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4851 u72 72) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1900 102),(R Z5869 u120 120),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2744 113),(R Z6727 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3591,(R (R Z7292 u82 82) u122 122),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3832,(R (R Z7681 u92 92) u122 122),(R u65 Z130 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),Z5053,(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2241,Z6156,Z2241,Z2241⟩,⟨Z3079,(R Z6872 u68 68),Z3079,Z3079⟩⟩,⟨⟨(R u1 Z423 1),Z4158,Z7791,(R u1 Z423 1)⟩,⟨Z1479,(R (R (R Z5492 u42 42) u87 87) u106 106),Z1479,Z1479⟩,⟨(R Z2397 u106 106),Z6342,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3247 63),(R Z7008 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z615 u68 68) u92 92),(R (R (R Z4662 u42 42) u106 106) u120 120),(R (R Z615 u68 68) u92 92),(R (R Z615 u68 68) u92 92)⟩,⟨Z1785,(R (R Z5761 u42 42) u106 106),Z1785,Z1785⟩,⟨(R u49 Z2609 49),Z6612,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3420,(R Z7218 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z752 79),(R Z4892 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R (R Z5964 u68 68) u82 82),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3637,Z7368,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3879,Z7702,(R u1 Z213 1)⟩,⟨(R u90 Z1267 90),(R Z5135 u120 120),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2276,(R Z6191 u82 82),Z2276,Z2276⟩,⟨(R (R Z3120 u92 92) u122 122),Z6896,(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R (R (R Z483 u2 2) u26 26) u42 42),(R Z4364 u87 87),(R Z7845 u122 122),(R (R (R Z483 u2 2) u26 26) u42 42)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5613,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u104 Z2491 104),(R Z6464 u92 92),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3264,(R Z7048 u82 82),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z658 79),(R Z4726 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1820,(R (R Z5819 u42 42) u106 106),Z1820,Z1820⟩,⟨Z2658,Z6667,Z2658,Z2658⟩,⟨Z3491,(R Z7243 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z785 79),Z4919,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2009 104),(R Z6018 u68 68),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6783 u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3684,(R Z7452 u122 122),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R Z7633 u92 92),(R u65 Z21 65)⟩,⟨Z937,(R Z5002 u96 96),Z937,Z937⟩,⟨Z2125,Z6071,Z2125,Z2125⟩,⟨(R Z2987 u26 26),(R (R (R Z6828 u68 68) u92 92) u122 122),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u86 Z290 86),(R (R (R Z4022 u42 42) u72 72) u106 106),Z7743,(R u86 Z290 86)⟩,⟨Z1364,(R (R Z5177 u42 42) u106 106),Z1364,Z1364⟩,⟨Z2326,(R Z6228 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3164 127),Z6943,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z539 79),(R (R (R Z4527 u42 42) u96 96) u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1627 u24 24),(R (R Z5689 u42 42) u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2530 113),Z6550,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3322,Z7132,Z3322,Z3322⟩⟩,⟨⟨Z708,(R (R Z4827 u72 72) u96 96),Z708,Z708⟩,⟨Z1858,(R (R (R Z5850 u42 42) u106 106) u120 120),Z1858,Z1858⟩,⟨(R u49 Z2707 49),Z6704,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3553,(R Z7279 u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3810,(R Z7654 u92 92),(R u1 Z90 1)⟩,⟨(R u86 Z1058 86),(R (R Z5038 u42 42) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2214,(R Z6124 u92 92),Z2214,Z2214⟩,⟨(R u127 Z3050 127),(R (R Z6847 u68 68) u122 122),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z354,(R (R Z4093 u42 42) u106 106),Z7766,Z354⟩,⟨(R (R Z1418 u20 20) u26 26),(R (R (R (R Z5457 u42 42) u87 87) u96 96) u106 106),(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2364,Z6280,Z2364,Z2364⟩,⟨Z3201,(R Z6991 u122 122),Z3201,Z3201⟩⟩,⟨⟨Z581,Z4628,Z581,Z581⟩,⟨(R (R Z1735 u2 2) u38 38),(R (R (R Z5733 u42 42) u96 96) u106 106),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u49 Z2549 49),Z6580,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3376,(R Z7179 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4858 u72 72) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u102 Z1907 102),Z5882,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2755,(R (R Z6731 u68 68) u82 82),Z2755,Z2755⟩,⟨Z3602,(R Z7338 u92 92),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z159,Z3849,(R Z7685 u92 92),Z159⟩,⟨(R Z1151 u24 24),(R Z5089 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2249,Z6164,Z2249,Z2249⟩,⟨Z3085,(R (R Z6877 u68 68) u122 122),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z434 65),(R Z4180 u120 120),(R Z7795 u122 122),(R u65 Z434 65)⟩,⟨Z1492,(R Z5504 u87 87),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6412,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),Z7027,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4668 u42 42) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1791,(R (R Z5770 u42 42) u106 106),Z1791,Z1791⟩,⟨(R u113 Z2623 113),Z6618,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3452,(R (R Z7229 u82 82) u92 92),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z757 79),(R Z4900 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5990 u68 68),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u63 Z2815 63),(R (R Z6756 u68 68) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3644,(R Z7424 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3883,Z7723,(R u65 Z227 65)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z5144 u96 96),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2286,(R Z6198 u82 82),Z2286,Z2286⟩,⟨Z3124,(R Z6902 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u90 Z488 90),Z4432,(R Z7850 u122 122),(R u90 Z488 90)⟩,⟨(R u90 Z1533 90),(R (R Z5634 u42 42) u106 106),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u104 Z2497 104),(R Z6476 u92 92),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u63 Z3268 63),(R (R Z7052 u82 82) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z671,(R (R Z4740 u72 72) u96 96),Z671,Z671⟩,⟨Z1827,Z5824,Z1827,Z1827⟩,⟨(R Z2670 u20 20),Z6676,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3498,(R (R Z7247 u82 82) u122 122),Z3498,Z3498⟩⟩,⟨⟨Z811,(R (R (R Z4959 u42 42) u87 87) u106 106),Z811,Z811⟩,⟨Z2029,(R Z6024 u68 68),Z2029,Z2029⟩,⟨Z2912,(R Z6789 u68 68),Z2912,Z2912⟩,⟨Z3701,Z7458,Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R Z7640 u92 92),(R u65 Z27 65)⟩,⟨(R u84 Z952 84),(R (R Z5009 u96 96) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2134 u106 106),Z6087,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6834 u68 68),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z300,(R Z4034 u72 72),Z7754,Z300⟩,⟨Z1382,Z5188,Z1382,Z1382⟩,⟨Z2338,Z6234,Z2338,Z2338⟩,⟨Z3177,(R Z6972 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u79 Z550 79),(R Z4538 u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1659,(R Z5705 u120 120),Z1659,Z1659⟩,⟨(R u113 Z2535 113),Z6556,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3326,Z7143,Z3326,Z3326⟩⟩,⟨⟨Z715,(R Z4837 u72 72),Z715,Z715⟩,⟨Z1885,Z5855,Z1885,Z1885⟩,⟨(R u49 Z2719 49),(R Z6713 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3575,(R Z7284 u82 82),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3816,(R Z7658 u92 92),(R u1 Z102 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),Z5043,(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2223,Z6134,Z2223,Z2223⟩,⟨(R u127 Z3061 127),(R Z6852 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4112 u120 120),Z7772,(R (R Z378 u24 24) u40 40)⟩,⟨Z1455,(R Z5469 u87 87),Z1455,Z1455⟩,⟨(R u102 Z2376 102),Z6298,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3226 u122 122),Z6997,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z587,Z4644,Z587,Z587⟩,⟨(R u102 Z1751 102),(R (R (R Z5737 u42 42) u96 96) u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2570 113),Z6590,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3393,(R Z7192 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4876 u42 42) u72 72) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5922,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6739 u68 68),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3616,Z7353,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z167 u2 2) u20 20),Z3861,Z7691,(R (R Z167 u2 2) u20 20)⟩,⟨Z1247,(R Z5116 u96 96),Z1247,Z1247⟩,⟨Z2259,(R Z6174 u82 82),Z2259,Z2259⟩,⟨Z3091,(R Z6881 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z446 65),(R Z4324 u87 87),Z7809,(R u65 Z446 65)⟩,⟨Z1497,(R Z5598 u96 96),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6434,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),Z7031,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4704,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1808,Z5775,Z1808,Z1808⟩,⟨(R u113 Z2634 113),(R Z6626 u122 122),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3460,(R (R Z7234 u82 82) u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z761 15),Z4908,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1969 102),(R Z5998 u68 68),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z2824 63),(R (R Z6761 u68 68) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3658,(R (R Z7433 u92 92) u122 122),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3894 u72 72),Z7727,(R u65 Z238 65)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),Z5152,(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122)⟩,⟨(R Z2290 u106 106),(R Z6204 u82 82),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u63 Z3128 63),(R Z6911 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z499 90),Z4452,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5648,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2510 49),(R Z6488 u92 92),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),Z7077,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z685,(R Z4747 u72 72),Z685,Z685⟩,⟨Z1834,(R (R Z5838 u42 42) u106 106),Z1834,Z1834⟩,⟨Z2681,Z6684,Z2681,Z2681⟩,⟨Z3505,(R Z7254 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4981,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z2067 102) 104),(R Z6035 u82 82),(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u49 Z2927 49),(R Z6809 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3722,Z7466,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3737,Z7591,(R u1 Z11 1)⟩,⟨(R (R (R Z887 u2 2) u20 20) u22 22),Z4990,(R (R (R Z887 u2 2) u20 20) u22 22),(R (R (R Z887 u2 2) u20 20) u22 22)⟩,⟨Z2099,(R Z6054 u92 92),Z2099,Z2099⟩,⟨(R u113 Z2955 113),(R (R Z6820 u68 68) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z268 u2 2) u22 22),(R Z3978 u72 72),Z7735,(R (R Z268 u2 2) u22 22)⟩,⟨Z1349,Z5166,Z1349,Z1349⟩,⟨Z2295,(R Z6218 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3140 63),(R (R Z6916 u82 82) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4476,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5656 u42 42) u96 96) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2520 49),Z6534,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3296 127),(R Z7114 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z691,(R (R Z4757 u72 72) u96 96),Z691,Z691⟩,⟨Z1846,(R (R Z5843 u42 42) u106 106),Z1846,Z1846⟩,⟨(R u84 Z2689 84),Z6694,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3525,(R Z7261 u82 82),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3769,(R Z7646 u92 92),(R u65 Z34 65)⟩,⟨Z1023,Z5017,Z1023,Z1023⟩,⟨Z2197,Z6095,Z2197,Z2197⟩,⟨(R u63 Z3030 63),(R Z6839 u68 68),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4064 u87 87),Z7759,(R u15 Z315 15)⟩,⟨Z1393,(R (R Z5432 u87 87) u96 96),Z1393,Z1393⟩,⟨Z2344,Z6254,Z2344,Z2344⟩,⟨Z3190,(R Z6979 u92 92),Z3190,Z3190⟩⟩,⟨⟨Z562,(R (R Z4564 u42 42) u106 106),Z562,Z562⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5715 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2542 49),Z6563,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3352,Z7168,Z3352,Z3352⟩⟩,⟨⟨Z721,(R (R Z4846 u72 72) u120 120),Z721,Z721⟩,⟨(R Z1896 u38 38),Z5864,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2738 113),(R Z6721 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3585,(R (R Z7289 u82 82) u122 122),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3829,(R Z7678 u92 92),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),Z5050,(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2237,Z6150,Z2237,Z2237⟩,⟨Z3073,(R Z6860 u68 68),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z415 1),(R Z4146 u96 96),Z7788,(R u1 Z415 1)⟩,⟨Z1471,(R (R (R Z5489 u42 42) u87 87) u106 106),Z1471,Z1471⟩,⟨(R u102 Z2389 102),Z6330,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3237 63),Z7005,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),(R (R Z4659 u42 42) u106 106),(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1773,(R (R Z5750 u96 96) u120 120),Z1773,Z1773⟩,⟨(R u49 Z2596 49),(R Z6600 u122 122),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3412,(R Z7200 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4887 u42 42) u72 72) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1956 102),(R Z5954 u68 68),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6746 u68 68),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3632,(R Z7361 u122 122),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3874,(R Z7696 u122 122),(R u1 Z206 1)⟩,⟨(R u90 Z1262 90),Z5128,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2273,(R (R Z6186 u82 82) u92 92),Z2273,Z2273⟩,⟨Z3114,(R Z6889 u92 92),Z3114,Z3114⟩⟩,⟨⟨Z459,(R Z4348 u87 87),(R Z7842 u122 122),Z459⟩,⟨Z1510,(R (R Z5605 u96 96) u120 120),Z1510,Z1510⟩,⟨Z2477,(R Z6456 u92 92),Z2477,Z2477⟩,⟨(R u127 Z3260 127),(R (R Z7041 u82 82) u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4720,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1815,(R Z5786 u120 120),Z1815,Z1815⟩,⟨Z2652,Z6660,Z2652,Z2652⟩,⟨Z3467,(R Z7239 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z766 15),Z4916,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2001 u40 40),(R Z6012 u68 68),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2860,(R Z6774 u68 68),Z2860,Z2860⟩,⟨Z3668,Z7449,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3745,Z7601,(R (R u1 Z18 1) u2 2)⟩,⟨Z934,(R Z4999 u120 120),Z934,Z934⟩,⟨(R Z2108 u42 42),Z6064,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2966,(R (R Z6825 u68 68) u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4006 u72 72) u96 96),Z7739,(R u86 Z281 86)⟩,⟨Z1356,(R (R Z5174 u42 42) u106 106),Z1356,Z1356⟩,⟨Z2304,(R Z6224 u82 82),Z2304,Z2304⟩,⟨(R u127 Z3154 127),Z6936,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4515 u96 96),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5668,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),Z6540,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3319,Z7124,Z3319,Z3319⟩⟩,⟨⟨Z702,(R Z4767 u72 72),Z702,Z702⟩,⟨Z1852,(R (R (R Z5847 u42 42) u106 106) u120 120),Z1852,Z1852⟩,⟨(R u49 Z2701 49),(R Z6700 u122 122),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3540,(R Z7267 u82 82),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3794,(R Z7650 u92 92),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1046 u22 22),Z5034,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2209,Z6106,Z2209,Z2209⟩,⟨(R u63 Z3037 63),(R Z6844 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4079 u96 96),Z7763,(R u79 Z341 79)⟩,⟨Z1413,(R Z5441 u87 87),Z1413,Z1413⟩,⟨Z2351,Z6270,Z2351,Z2351⟩,⟨Z3197,Z6986,Z3197,Z3197⟩⟩,⟨⟨Z574,(R Z4580 u120 120),Z574,Z574⟩,⟨Z1712,(R (R Z5729 u96 96) u120 120),Z1712,Z1712⟩,⟨(R u49 Z2546 49),(R Z6568 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3372,(R (R Z7176 u82 82) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z731 15),(R (R (R (R Z4852 u42 42) u72 72) u96 96) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1901 102),(R Z5870 u120 120),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2745 113),(R Z6728 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3594,Z7297,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3842,(R Z7682 u92 92),(R Z139 u68 68)⟩,⟨Z1141,(R Z5054 u120 120),Z1141,Z1141⟩,⟨Z2242,Z6160,Z2242,Z2242⟩,⟨Z3080,(R Z6874 u68 68),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4164 u42 42) u106 106),Z7792,(R u1 Z424 1)⟩,⟨Z1482,(R (R (R Z5493 u42 42) u87 87) u106 106),Z1482,Z1482⟩,⟨Z2401,Z6344,Z2401,Z2401⟩,⟨(R u127 Z3248 127),Z7023,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u92 92),(R (R (R Z4663 u42 42) u106 106) u120 120),(R (R Z616 u68 68) u92 92),(R (R Z616 u68 68) u92 92)⟩,⟨Z1787,Z5763,Z1787,Z1787⟩,⟨(R u49 Z2610 49),Z6614,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3434,(R Z7221 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z753 79),(R Z4894 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5966 u68 68),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R (R Z6753 u68 68) u82 82),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3639,(R Z7369 u122 122),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3880,(R Z7704 u122 122),(R u65 Z221 65)⟩,⟨(R u90 Z1268 90),Z5136,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2277,(R Z6194 u82 82),Z2277,Z2277⟩,⟨(R (R Z3121 u92 92) u122 122),Z6897,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R (R (R Z484 u2 2) u26 26) u42 42),Z4424,Z7846,(R (R (R Z484 u2 2) u26 26) u42 42)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5615,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨Z2492,(R Z6472 u92 92),Z2492,Z2492⟩,⟨(R u63 Z3265 63),(R Z7049 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4732,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1821,(R (R (R Z5820 u42 42) u106 106) u120 120),Z1821,Z1821⟩,⟨Z2659,Z6668,Z2659,Z2659⟩,⟨Z3493,(R Z7244 u82 82),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z788 79),Z4920,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u104 Z2010 104),(R Z6020 u68 68),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6784 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3686,Z7453,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3758,(R Z7634 u92 92),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),(R Z5004 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2130 u106 106),Z6078,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6829 u68 68),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u102 Z291 102),(R (R (R Z4024 u42 42) u72 72) u106 106),Z7745,(R u102 Z291 102)⟩,⟨Z1366,(R Z5184 u120 120),Z1366,Z1366⟩,⟨Z2327,(R (R Z6230 u82 82) u122 122),Z2327,Z2327⟩,⟨(R u127 Z3165 127),Z6961,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R (R Z4528 u42 42) u96 96) u106 106),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1629,(R (R (R Z5690 u42 42) u106 106) u120 120),Z1629,Z1629⟩,⟨(R u113 Z2531 113),Z6552,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3323,Z7134,Z3323,Z3323⟩⟩,⟨⟨Z709,(R Z4828 u72 72),Z709,Z709⟩,⟨(R u104 Z1861 104),(R (R (R Z5851 u42 42) u106 106) u120 120),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u49 Z2712 49),(R Z6708 u122 122),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3559,(R Z7281 u82 82),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3811,(R Z7655 u92 92),(R u1 Z91 1)⟩,⟨(R u86 Z1059 86),(R (R (R Z5039 u42 42) u106 106) u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2217,Z6128,Z2217,Z2217⟩,⟨(R u127 Z3051 127),(R Z6848 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z364,(R (R Z4096 u42 42) u106 106),(R Z7767 u122 122),Z364⟩,⟨(R (R Z1420 u20 20) u26 26),(R (R Z5462 u87 87) u96 96),(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R (R Z2369 u38 38) u42 42),Z6286,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3217,Z6992,Z3217,Z3217⟩⟩,⟨⟨Z582,Z4634,Z582,Z582⟩,⟨(R (R Z1736 u2 2) u42 42),(R (R (R Z5734 u42 42) u96 96) u106 106),(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,⟨(R u49 Z2550 49),Z6584,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3378,(R Z7186 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z4861 u42 42) u72 72) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1911,(R Z5886 u82 82),Z1911,Z1911⟩,⟨Z2764,(R Z6732 u68 68),Z2764,Z2764⟩,⟨Z3613,(R (R Z7342 u92 92) u122 122),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u20 20),Z3854,(R (R Z7687 u92 92) u122 122),(R (R Z162 u2 2) u20 20)⟩,⟨(R Z1153 u24 24),(R Z5092 u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2250,(R Z6168 u122 122),Z2250,Z2250⟩,⟨Z3086,(R Z6878 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z437 65),Z4184,(R Z7796 u122 122),(R u65 Z437 65)⟩,⟨Z1494,(R (R Z5506 u87 87) u120 120),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6414,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),Z7028,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4672 u42 42) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1796,(R (R (R Z5771 u42 42) u106 106) u120 120),Z1796,Z1796⟩,⟨(R u113 Z2624 113),Z6620,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3455,(R (R Z7230 u82 82) u92 92),Z3455,Z3455⟩⟩,⟨⟨Z758,(R (R Z4901 u72 72) u120 120),Z758,Z758⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z5992 u68 68),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u63 Z2820 63),(R (R Z6758 u68 68) u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3649,(R Z7426 u92 92),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3884,Z7724,(R u65 Z232 65)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),(R (R Z5145 u96 96) u120 120),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122)⟩,⟨Z2287,(R Z6200 u82 82),Z2287,Z2287⟩,⟨(R u63 Z3125 63),(R (R Z6905 u82 82) u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z4444 u42 42) u106 106),(R Z7852 u122 122),(R u90 Z491 90)⟩,⟨(R u86 Z1534 86),(R (R (R Z5635 u42 42) u106 106) u120 120),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u104 Z2498 104),(R Z6478 u92 92),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u63 Z3269 63),Z7058,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z678,(R Z4741 u72 72),Z678,Z678⟩,⟨Z1828,Z5828,Z1828,Z1828⟩,⟨(R Z2671 u20 20),Z6680,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3500,(R Z7248 u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4960 u87 87),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R (R Z6028 u68 68) u122 122),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u49 Z2917 49),(R Z6790 u68 68),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3703,(R Z7460 u122 122),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R Z7641 u92 92),(R u65 Z28 65)⟩,⟨(R u84 Z953 84),(R Z5010 u96 96),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2135,Z6088,Z2135,Z2135⟩,⟨Z3018,(R Z6835 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z302 15),(R Z4036 u72 72),Z7755,(R u15 Z302 15)⟩,⟨(R Z1388 u92 92),Z5189,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2339,Z6242,Z2339,Z2339⟩,⟨Z3182,(R Z6973 u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4542 u96 96) u120 120),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5706 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),Z6558,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3327,Z7150,Z3327,Z3327⟩⟩,⟨⟨Z716,(R (R Z4838 u72 72) u96 96),Z716,Z716⟩,⟨Z1886,Z5858,Z1886,Z1886⟩,⟨Z2724,(R (R Z6714 u68 68) u82 82),Z2724,Z2724⟩,⟨Z3578,(R Z7285 u82 82),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3817,(R (R Z7659 u92 92) u122 122),(R u1 Z103 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z5045,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2224,Z6136,Z2224,Z2224⟩,⟨(R u127 Z3062 127),(R Z6853 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4116,Z7773,(R (R Z379 u24 24) u40 40)⟩,⟨Z1456,(R (R (R Z5481 u42 42) u87 87) u106 106),Z1456,Z1456⟩,⟨Z2378,Z6310,Z2378,Z2378⟩,⟨Z3227,Z6998,Z3227,Z3227⟩⟩,⟨⟨Z588,(R (R Z4651 u42 42) u106 106),Z588,Z588⟩,⟨(R u102 Z1757 102),(R Z5743 u96 96),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2573 113),Z6592,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3395,(R Z7193 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z745 79),(R Z4879 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5930,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6740 u68 68),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3617,Z7356,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z194,Z3863,Z7692,Z194⟩,⟨(R Z1256 u26 26),Z5117,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2260,(R Z6175 u82 82),Z2260,Z2260⟩,⟨Z3092,(R (R Z6882 u68 68) u122 122),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z447 65),(R Z4332 u87 87),(R Z7811 u122 122),(R u65 Z447 65)⟩,⟨Z1499,(R Z5600 u96 96),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6436,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),Z7034,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4710 u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1809,Z5777,Z1809,Z1809⟩,⟨(R u113 Z2635 113),(R Z6627 u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3462,(R (R Z7235 u82 82) u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z762 15),Z4909,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1975 102),(R Z6000 u68 68),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u63 Z2826 63),(R (R Z6762 u68 68) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3661,Z7440,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3931 u96 96),Z7730,(R u65 Z239 65)⟩,⟨Z1341,Z5153,Z1341,Z1341⟩,⟨(R Z2291 u106 106),(R Z6210 u82 82),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u63 Z3136 63),(R Z6912 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4456,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5649,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u49 Z2511 49),(R (R Z6492 u92 92) u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),Z7078,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z686,(R Z4749 u72 72),Z686,Z686⟩,⟨Z1838,(R (R Z5839 u42 42) u106 106),Z1838,Z1838⟩,⟨(R u84 Z2682 84),(R Z6686 u122 122),(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3506,(R Z7255 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4983,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u104 (R Z2081 u72 72) 104) u120 120),(R Z6036 u82 82),(R (R u104 (R Z2081 u72 72) 104) u120 120),(R (R u104 (R Z2081 u72 72) 104) u120 120)⟩,⟨(R u49 Z2930 49),(R Z6813 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3724,Z7475,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3739,Z7592,(R u1 Z12 1)⟩,⟨(R (R (R Z888 u2 2) u20 20) u26 26),(R Z4991 u96 96),(R (R (R Z888 u2 2) u20 20) u26 26),(R (R (R Z888 u2 2) u20 20) u26 26)⟩,⟨Z2102,(R Z6056 u92 92),Z2102,Z2102⟩,⟨(R u113 Z2956 113),(R (R Z6821 u68 68) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z269 u2 2) u38 38),(R (R Z3992 u72 72) u87 87),Z7736,(R (R Z269 u2 2) u38 38)⟩,⟨Z1350,Z5168,Z1350,Z1350⟩,⟨Z2300,(R Z6219 u82 82),Z2300,Z2300⟩,⟨(R u127 Z3151 127),Z6922,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4488 u42 42) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5659 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),Z6536,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z7116 u92 92),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨Z692,(R Z4758 u72 72),Z692,Z692⟩,⟨Z1847,(R (R (R Z5844 u42 42) u106 106) u120 120),Z1847,Z1847⟩,⟨(R u84 Z2693 84),Z6695,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3536,(R Z7262 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,(R Z7647 u92 92),(R u65 Z66 65)⟩,⟨Z1037,Z5019,Z1037,Z1037⟩,⟨Z2198,(R Z6099 u122 122),Z2198,Z2198⟩,⟨(R u63 Z3031 63),(R Z6840 u68 68),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z317 15),Z4072,Z7760,(R u15 Z317 15)⟩,⟨Z1400,(R Z5433 u87 87),Z1400,Z1400⟩,⟨Z2345,Z6256,Z2345,Z2345⟩,⟨Z3194,(R Z6980 u92 92),Z3194,Z3194⟩⟩,⟨⟨Z565,Z4568,Z565,Z565⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5716 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2543 49),Z6564,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3353,(R Z7169 u122 122),Z3353,Z3353⟩⟩,⟨⟨Z722,(R Z4848 u72 72),Z722,Z722⟩,⟨Z1897,(R Z5867 u120 120),Z1897,Z1897⟩,⟨(R u113 Z2739 113),(R Z6722 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3587,(R Z7290 u82 82),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R Z7679 u92 92),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5051 u120 120),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2238,Z6152,Z2238,Z2238⟩,⟨Z3074,(R Z6861 u68 68),Z3074,Z3074⟩⟩,⟨⟨(R u1 Z420 1),Z4150,Z7789,(R u1 Z420 1)⟩,⟨Z1473,(R (R (R Z5490 u42 42) u87 87) u106 106),Z1473,Z1473⟩,⟨Z2390,Z6338,Z2390,Z2390⟩,⟨(R u63 Z3238 63),Z7006,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z613 u68 68),(R (R Z4660 u42 42) u106 106),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1782,(R (R Z5751 u96 96) u120 120),Z1782,Z1782⟩,⟨(R u49 Z2597 49),Z6608,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3417,(R (R Z7201 u82 82) u122 122),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R Z4888 u42 42) u72 72) u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1958 102),(R Z5960 u68 68),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u102 Z2796 102),(R (R Z6747 u68 68) u122 122),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3633,Z7364,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3875,Z7700,(R u1 Z211 1)⟩,⟨(R u90 Z1264 90),(R (R Z5131 u42 42) u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2274,(R (R Z6188 u82 82) u92 92),Z2274,Z2274⟩,⟨(R Z3118 u122 122),Z6890,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R (R Z480 u2 2) u26 26),(R Z4352 u87 87),Z7843,(R (R Z480 u2 2) u26 26)⟩,⟨Z1516,(R Z5607 u96 96),Z1516,Z1516⟩,⟨(R Z2478 u40 40),(R Z6460 u92 92),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3261 127),(R Z7042 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4723 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1817,Z5788,Z1817,Z1817⟩,⟨Z2653,Z6664,Z2653,Z2653⟩,⟨Z3488,(R Z7240 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z767 15),Z4917,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2002 u40 40),(R Z6014 u68 68),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2870,(R Z6777 u68 68),Z2870,Z2870⟩,⟨Z3670,Z7450,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,Z7603,(R u65 Z19 65)⟩,⟨Z935,Z5000,Z935,Z935⟩,⟨Z2121,Z6066,Z2121,Z2121⟩,⟨Z2976,(R (R Z6826 u68 68) u92 92),Z2976,Z2976⟩⟩,⟨⟨(R u102 Z282 102),(R Z4012 u72 72),(R Z7740 u122 122),(R u102 Z282 102)⟩,⟨Z1357,(R (R (R Z5175 u42 42) u106 106) u120 120),Z1357,Z1357⟩,⟨Z2318,(R Z6226 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3162 127),Z6937,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4522 u96 96),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5670,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6546,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,Z7126,Z3320,Z3320⟩⟩,⟨⟨Z703,(R (R (R (R Z4806 u42 42) u72 72) u87 87) u106 106),Z703,Z703⟩,⟨(R u104 Z1855 104),(R (R Z5848 u42 42) u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u49 Z2705 49),Z6702,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3542,(R Z7268 u82 82),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3799,(R (R Z7651 u92 92) u122 122),Z88⟩,⟨(R Z1048 u22 22),(R (R Z5036 u42 42) u106 106),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2210,Z6108,Z2210,Z2210⟩,⟨(R u127 Z3045 127),(R Z6845 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4080 u96 96),Z7764,(R u79 Z344 79)⟩,⟨(R (R Z1415 u20 20) u26 26),(R (R (R Z5447 u42 42) u87 87) u106 106),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2352,Z6272,Z2352,Z2352⟩,⟨Z3199,Z6987,Z3199,Z3199⟩⟩,⟨⟨Z579,Z4586,Z579,Z579⟩,⟨(R (R Z1733 u38 38) u42 42),(R Z5730 u96 96),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2547 49),Z6570,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3373,(R Z7177 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4855 u72 72) u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1905 102),Z5871,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2750,(R Z6729 u68 68),Z2750,Z2750⟩,⟨Z3595,Z7298,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z146,Z3847,(R Z7683 u92 92),Z146⟩,⟨Z1142,(R Z5055 u120 120),Z1142,Z1142⟩,⟨Z2247,Z6162,Z2247,Z2247⟩,⟨Z3082,(R Z6875 u68 68),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z426 1),Z4174,(R Z7793 u122 122),(R u1 Z426 1)⟩,⟨Z1490,(R Z5495 u87 87),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6404 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),Z7025,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u92 92),(R (R (R Z4664 u42 42) u106 106) u120 120),(R (R Z617 u68 68) u92 92),(R (R Z617 u68 68) u92 92)⟩,⟨Z1788,(R (R Z5768 u42 42) u106 106),Z1788,Z1788⟩,⟨(R u113 Z2621 113),Z6615,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3437,(R (R Z7227 u82 82) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4898 u72 72) u120 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5978 u68 68),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2806,(R (R Z6754 u68 68) u82 82),Z2806,Z2806⟩,⟨Z3641,(R Z7397 u122 122),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3881,Z7709,(R u65 Z225 65)⟩,⟨Z1287,(R Z5138 u96 96),Z1287,Z1287⟩,⟨Z2278,(R Z6195 u82 82),Z2278,Z2278⟩,⟨(R Z3122 u92 92),Z6899,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R (R (R Z485 u2 2) u26 26) u42 42),(R Z4426 u96 96),(R Z7847 u122 122),(R (R (R Z485 u2 2) u26 26) u42 42)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5616,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2493,(R Z6473 u92 92),Z2493,Z2493⟩,⟨(R u63 Z3266 63),(R Z7050 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4733 u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1822,(R (R Z5821 u42 42) u106 106),Z1822,Z1822⟩,⟨Z2664,(R Z6672 u122 122),Z2664,Z2664⟩,⟨Z3495,(R Z7245 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z791 79),(R Z4953 u87 87),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2015,(R Z6022 u68 68),Z2015,Z2015⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6785 u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3688,Z7455,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3759,(R Z7638 u92 92),(R u65 Z24 65)⟩,⟨(R Z941 u20 20),(R (R (R Z5005 u42 42) u96 96) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2131 u106 106),Z6082,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6830 u68 68),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),(R Z4028 u72 72),Z7746,(R u102 (R u86 Z292 86) 102)⟩,⟨Z1367,Z5185,Z1367,Z1367⟩,⟨Z2328,(R (R Z6231 u82 82) u122 122),Z2328,Z2328⟩,⟨(R u127 Z3166 127),Z6963,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4530 u96 96),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1630 u24 24),(R (R Z5692 u42 42) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2532 113),Z6554,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,Z7135,Z3324,Z3324⟩⟩,⟨⟨Z710,(R (R (R Z4831 u42 42) u72 72) u106 106),Z710,Z710⟩,⟨(R Z1868 u68 68),(R (R Z5852 u42 42) u106 106),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u49 Z2717 49),(R Z6711 u122 122),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3561,(R (R Z7282 u82 82) u122 122),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R Z7656 u92 92),(R u1 Z92 1)⟩,⟨Z1069,(R (R Z5040 u42 42) u106 106),Z1069,Z1069⟩,⟨Z2218,Z6130,Z2218,Z2218⟩,⟨(R u127 Z3056 127),(R Z6850 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4104,(R Z7768 u122 122),(R (R Z376 u24 24) u40 40)⟩,⟨Z1447,(R (R Z5463 u87 87) u96 96),Z1447,Z1447⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z6290 u122 122),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R Z3224 u122 122),Z6995,(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨Z585,Z4636,Z585,Z585⟩,⟨(R (R (R Z1737 u2 2) u38 38) u42 42),(R (R (R (R Z5735 u42 42) u96 96) u106 106) u120 120),(R (R (R Z1737 u2 2) u38 38) u42 42),(R (R (R Z1737 u2 2) u38 38) u42 42)⟩,⟨(R u49 Z2551 49),Z6586,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3380,(R (R Z7187 u82 82) u122 122),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z742 79),(R Z4866 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1912,(R Z5887 u82 82),Z1912,Z1912⟩,⟨(R Z2775 u22 22),(R Z6733 u68 68),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3614,Z7343,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),Z3858,Z7688,(R (R Z164 u2 2) u20 20)⟩,⟨(R Z1154 u24 24),(R (R (R Z5095 u42 42) u87 87) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2251,(R Z6170 u82 82),Z2251,Z2251⟩,⟨Z3087,(R Z6879 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z440 65),Z4186,(R Z7807 u122 122),(R u65 Z440 65)⟩,⟨Z1495,Z5588,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6418,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),Z7029,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4676,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1799,(R (R Z5772 u42 42) u106 106),Z1799,Z1799⟩,⟨(R u113 Z2632 113),Z6622,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3456,(R (R Z7232 u82 82) u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z759 15),(R Z4903 u72 72),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1967 102),(R Z5994 u68 68),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2821 63),(R (R Z6759 u68 68) u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3651,(R Z7429 u92 92),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3885,Z7725,(R u65 Z233 65)⟩,⟨(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),(R Z5146 u96 96),(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122)⟩,⟨Z2288,(R Z6202 u82 82),Z2288,Z2288⟩,⟨(R u63 Z3126 63),(R Z6906 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z496,Z4446,Z496,Z496⟩,⟨(R u86 Z1535 86),(R (R Z5636 u42 42) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2503,(R Z6484 u92 92),Z2503,Z2503⟩,⟨(R u63 Z3270 63),Z7072,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z679,(R (R (R Z4744 u42 42) u72 72) u106 106),Z679,Z679⟩,⟨Z1832,(R Z5832 u120 120),Z1832,Z1832⟩,⟨(R Z2672 u20 20),Z6682,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3501,(R Z7252 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4962 u87 87),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6030,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u49 Z2920 49),(R (R Z6792 u68 68) u122 122),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3716,Z7464,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3763,(R (R Z7642 u92 92) u122 122),(R u65 Z29 65)⟩,⟨(R Z969 u87 87),(R Z5011 u96 96),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2189,Z6090,Z2189,Z2189⟩,⟨(R u63 Z3019 63),(R Z6836 u68 68),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4040 u72 72) u120 120),Z7756,(R u15 Z308 15)⟩,⟨(R Z1389 u92 92),(R Z5190 u120 120),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2340,(R Z6246 u92 92),Z2340,Z2340⟩,⟨Z3184,(R Z6974 u92 92),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z555 79),(R Z4546 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5707,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),Z6560,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3328,(R Z7151 u122 122),Z3328,Z3328⟩⟩,⟨⟨Z718,(R Z4839 u72 72),Z718,Z718⟩,⟨(R Z1892 u38 38),Z5859,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2727 113),(R Z6716 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3579,(R (R Z7286 u82 82) u122 122),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R Z7662 u92 92),(R u1 Z104 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z5046,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2229,Z6138,Z2229,Z2229⟩,⟨(R u127 Z3063 127),(R Z6854 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z406,Z4120,(R Z7775 u122 122),Z406⟩,⟨Z1464,(R Z5484 u87 87),Z1464,Z1464⟩,⟨(R u102 Z2382 102),Z6311,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3228 u122 122),Z6999,(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨Z590,(R (R Z4652 u42 42) u106 106),Z590,Z590⟩,⟨(R Z1762 u106 106),(R (R Z5747 u96 96) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2593 u82 82) u122 122),Z6594,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3397,(R Z7194 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4884 u42 42) u72 72) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z5935,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6742 u68 68),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3618,Z7357,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3866,Z7693,(R u1 Z199 1)⟩,⟨(R Z1257 u26 26),(R (R Z5120 u42 42) u106 106),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2261,(R Z6176 u82 82),Z2261,Z2261⟩,⟨Z3094,(R (R Z6883 u68 68) u122 122),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z449 65),(R Z4340 u87 87),(R Z7816 u122 122),(R u65 Z449 65)⟩,⟨Z1500,(R (R (R Z5601 u42 42) u96 96) u106 106),Z1500,Z1500⟩,⟨Z2454,Z6440,Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R Z7035 u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4712 u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1812,Z5779,Z1812,Z1812⟩,⟨(R u113 Z2636 113),(R Z6628 u122 122),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3463,(R (R Z7236 u82 82) u92 92),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z763 15),(R Z4910 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,(R Z6006 u68 68),Z1977,Z1977⟩,⟨(R u127 Z2846 127),(R (R (R Z6763 u68 68) u82 82) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3663,Z7444,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z244,Z3954,(R Z7731 u122 122),Z244⟩,⟨Z1343,Z5155,Z1343,Z1343⟩,⟨(R Z2292 u106 106),(R Z6212 u82 82),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u63 Z3137 63),(R Z6913 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4460 u120 120),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u90 Z1545 90),(R Z5650 u120 120),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2514 49),Z6494,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),Z7080,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z688,(R Z4750 u72 72),Z688,Z688⟩,⟨(R Z1839 u40 40),(R (R (R Z5840 u42 42) u106 106) u120 120),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u84 Z2683 84),(R Z6688 u122 122),(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3517,(R (R Z7256 u82 82) u122 122),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4984 u42 42) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2083,Z6038,Z2083,Z2083⟩,⟨(R u49 Z2932 49),(R Z6816 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3726,Z7479,Z3726,Z3726⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30860 ok30860)
