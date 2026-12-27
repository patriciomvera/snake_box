import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1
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
private def s31843 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293509) (lf 945846087204601892) (lf 57349)) (node (lf 100617059377319) (lf 963872580610506768) (lf 100617059377319) (lf 100617059377319)) (node (lf 8486466157489704943750) (lf 9298276008120105762874) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7986798631) (lf 97863514972210) (lf 7986798631) (lf 7986798631))) (node (node (lf 9740205152082650513412) (lf 3187075) (lf 990885382684278826) (lf 9740205152082650513412)) (node (lf 59926672416811) (lf 7822257242551085383708) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510223433) (lf 860268901815189512) (lf 6510223433) (lf 6510223433)) (node (lf 2023667) (lf 945864779774967878) (lf 2023667) (lf 2023667))) (node (node (lf 1946329093) (lf 878301994438541356) (lf 7231970451485188653106) (lf 1946329093)) (node (lf 4094107669) (lf 9150512894450206359592) (lf 4094107669) (lf 4094107669)) (node (lf 12618104422856248573974) (lf 945837291984273428) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 14020102025499227422780) (lf 747672311913824264) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10805813397) (lf 1008926174237950042) (lf 891820485607211076) (lf 10805813397)) (node (lf 4094124077) (lf 7896026214343152943150) (lf 4094124077) (lf 4094124077)) (node (lf 139103322218709) (lf 1004423674323501094) (lf 139103322218709) (lf 139103322218709)) (node (lf 3482023) (lf 828743699055116308) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335431) (lf 3457359) (lf 8117414159328276348964) (lf 1335431)) (node (lf 22542605918217) (lf 1080977167783411728) (lf 22542605918217) (lf 22542605918217)) (node (lf 129207314800843) (lf 1135024762163740744) (lf 129207314800843) (lf 129207314800843)) (node (lf 108807456308923179341512744) (lf 945860937456959544) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624500363) (lf 95668450738192) (lf 936842188229836842) (lf 13624500363)) (node (lf 11142049619144025096206) (lf 8265123215508996046876) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 16107962577) (lf 860290892048072712) (lf 16107962577) (lf 16107962577)) (node (lf 138555110080740) (lf 122609103339594) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 1499287) (lf 1008913530592428078) (lf 7748479288848530505784) (lf 1499287)) (node (lf 135802102669491) (lf 9298167911833444024360) (lf 135802102669491) (lf 135802102669491)) (node (lf 16711950549) (lf 828752497765449764) (lf 16711950549) (lf 16711950549)) (node (lf 1007735) (lf 7305712368694143107080) (lf 1007735) (lf 1007735))) (node (node (lf 778255) (lf 954848888546885648) (lf 936859780415881290) (lf 778255)) (node (lf 139100906021021) (lf 1116988373153153070) (lf 139100906021021) (lf 139100906021021)) (node (lf 1827031) (lf 909820589593149482) (lf 1827031) (lf 1827031)) (node (lf 3440927) (lf 7453313349478921994260) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 909817291930681380) (lf 11074084997)) (node (lf 57727649128457) (lf 6346436651858344083484) (lf 57727649128457) (lf 57727649128457)) (node (lf 7315628101) (lf 8855446074954330406990) (lf 7315628101) (lf 7315628101)) (node (lf 8389500973) (lf 990895278490615868) (lf 8389500973) (lf 8389500973))) (node (node (lf 13892706443) (lf 131952334995472) (lf 891816085010481200) (lf 13892706443)) (node (lf 7583703087) (lf 8855211866882985787432) (lf 7583703087) (lf 7583703087)) (node (lf 8929206034056162730178) (lf 990866691188293640) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577781943) (lf 115455969452114) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416360585) (lf 113260637044808) (lf 909828286778523704) (lf 12416360585)) (node (lf 466985) (lf 7600878308063751618604) (lf 466985) (lf 466985)) (node (lf 138003407855771) (lf 990896932388569124) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023647) (lf 846751503716155400) (lf 2023647) (lf 2023647))) (node (node (lf 8191210140627507527822) (lf 783720896249823248) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1441222253529661472) (lf 8855446057362144362542) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 876647) (lf 122608700391472) (lf 876647) (lf 876647)) (node (lf 3244331) (lf 882786897804951572) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11208302727) (lf 3342697) (lf 7453313359374526644262) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 7600833263271384809500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297862) (lf 9150593984532266614870) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 1004418178778546244) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 92369916067880) (lf 990902974870536240) (lf 1812111379)) (node (lf 102816619585683) (lf 9150404808059149271080) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832804051) (lf 860285395295158292) (lf 14832804051) (lf 14832804051)) (node (lf 2056315) (lf 7674512142180183867400) (lf 2056315) (lf 2056315))) (node (node (lf 12550627475) (lf 963883583041880142) (lf 8117459208518689669180) (lf 12550627475)) (node (lf 11585104750433446281242) (lf 1135001672419442732) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 68725718605853) (lf 860290894061338662) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056865) (lf 936823496532164616) (lf 1056865) (lf 1056865))) (node (node (lf 1368227) (lf 963865983540641808) (lf 1368227) (lf 1368227)) (node (lf 1026937276495052932) (lf 9150666024534118629430) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990819) (lf 860288695843356722) (lf 1990819) (lf 1990819)) (node (lf 3359035) (lf 7453232293481722200100) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548869) (lf 3227975) (lf 7674647265562168016932) (lf 548869)) (node (lf 127005875314855) (lf 1135009369000722448) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729796874311) (lf 1080977167783411784) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781959) (lf 860290895269298232) (lf 16577781959) (lf 16577781959))) (node (node (lf 92368171745412) (lf 3473789) (lf 828755797172748330) (lf 92368171745412)) (node (lf 33538393350181) (lf 954848888547246108) (lf 33538393350181) (lf 33538393350181)) (node (lf 6510223377) (lf 1004392885984198664) (lf 6510223377) (lf 6510223377)) (node (lf 16577880275) (lf 108864469794886) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295408787) (lf 819750800632234030) (lf 846774593728774194) (lf 14295408787)) (node (lf 1387141674337452052) (lf 8855392010868080934952) (lf 1387141674337452052) (lf 1387141674337452052)) (node (lf 14430134423) (lf 81370840555540) (lf 14430134423) (lf 14430134423)) (node (lf 16980599005) (lf 765686710423339016) (lf 16980599005) (lf 16980599005))) (node (node (lf 14832345237) (lf 1080987068958376032) (lf 7748569367438147846212) (lf 14832345237)) (node (lf 8389107771) (lf 9297978763947629002798) (lf 8389107771) (lf 8389107771)) (node (lf 1135030266232520916) (lf 122606687453222) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3326217) (lf 909808493555744788) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3195219) (lf 7453367401470543560740) (lf 1597579)) (node (lf 57727649128487) (lf 1080980466318344208) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053955576127045770) (lf 1135026961187029064) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1925227) (lf 101162049855544) (lf 1925227) (lf 1925227))) (node (node (lf 10470113412) (lf 102265520603152) (lf 882803388063301680) (lf 10470113412)) (node (lf 131403384971431) (lf 9150666010240467468316) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020456222141603906) (lf 1004410478170505224) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 138555109966036) (lf 1004418179583852624) (lf 138555109966036) (lf 138555109966036))) (node (node (lf 12282159239) (lf 1116999921649516590) (lf 7305793459875714990136) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 6715398563727063498796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354475983060) (lf 882810541331480612) (lf 136354475983060) (lf 136354475983060)) (node (lf 974943) (lf 7231952413996934955016) (lf 974943) (lf 974943))) (node (node (lf 1319055) (lf 774711497837576208) (lf 945870277937086544) (lf 1319055)) (node (lf 138551150198940) (lf 9298086850338686091310) (lf 138551150198940) (lf 138551150198940)) (node (lf 12986944728738600452128) (lf 105014769811498) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227941) (lf 828743702544842772) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1613957) (lf 3440993) (lf 8117513238520078680100) (lf 1613957)) (node (lf 101716168335525) (lf 756690504137375772) (lf 101716168335525) (lf 101716168335525)) (node (lf 100949364644900102929465358) (lf 8265123246295321624660) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584210991) (lf 103361341546556) (lf 7584210991) (lf 7584210991))) (node (node (lf 927837190347636870) (lf 138549404860432) (lf 103361341259824) (lf 927837190347636870)) (node (lf 7583703085) (lf 783718698971414568) (lf 7583703085) (lf 7583703085)) (node (lf 8929206034056095482002) (lf 74774039224328) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1693423836756623464) (lf 120953527591004) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 1319049) (lf 117660831105096) (lf 936849884811231288) (lf 1319049)) (node (lf 12416639145) (lf 9150404810258172526636) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 90166933577764) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1827007) (lf 7674728314962298044424) (lf 1827007) (lf 1827007))) (node (node (lf 6509830173) (lf 954857684640038928) (lf 6509830173) (lf 6509830173)) (node (lf 614467) (lf 9298239972726016966702) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 111063492804656) (lf 1892581) (lf 1892581)) (node (lf 3359023) (lf 7674755343157132083220) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208417415) (lf 3441009) (lf 846767996390572070) (lf 11208417415)) (node (lf 129204361732267) (lf 8264916049926136627228) (lf 129204361732267) (lf 129204361732267)) (node (lf 8781650092016033906830) (lf 9150593986731289870426) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 70926084153393) (lf 107764958167108) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10134659219) (lf 963877533915988008) (lf 114356189265968) (lf 10134659219)) (node (lf 837769598262853778) (lf 8264979106917989695528) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1810645) (lf 860290892853379092) (lf 1810645) (lf 1810645)) (node (lf 8255135803) (lf 738665108900970504) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698373275) (lf 1080977173353726030) (lf 909830485801779260) (lf 14698373275)) (node (lf 103916399583387) (lf 9298086849239174463532) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389402717) (lf 882796792805621798) (lf 8389402717) (lf 8389402717)) (node (lf 17249018097) (lf 6936714443421567451156) (lf 17249018097) (lf 17249018097))) (node (node (lf 88255274378863047984037892) (lf 1135002771930857488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848834) (lf 1080966172667084858) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7047258181) (lf 1004406082942500914) (lf 7047258181) (lf 7047258181)) (node (lf 3350935) (lf 765702099828031524) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539273) (lf 7231952429390097743908) (lf 77978150488493595035746308)) (node (lf 6715398561535624495238) (lf 119852807815184) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 44535120437257) (lf 981901273039798344) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454243881) (lf 1004410481391730744) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1171595) (lf 3408255) (lf 846770195682263082) (lf 1171595)) (node (lf 11068316686594672508964) (lf 1116978477548503068) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 62127843385361) (lf 765686709819359240) (lf 62127843385361) (lf 62127843385361)) (node (lf 16309182643) (lf 122608834936902) (lf 16309182643) (lf 16309182643))) (node (node (lf 14295408773) (lf 107214061240366) (lf 891810589734125618) (lf 14295408773)) (node (lf 30239992635415) (lf 8855401018067335692328) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116164759) (lf 860278799299035172) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249050813) (lf 846751500763267080) (lf 17249050813) (lf 17249050813))) (node (node (lf 270363) (lf 1135030264486920288) (lf 8117513256112264724548) (lf 270363)) (node (lf 1024061) (lf 8855274920576303972398) (lf 1024061) (lf 1024061)) (node (lf 1135030266232471708) (lf 860290894329774122) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3522833) (lf 81370840170516) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1409359877) (lf 3391829) (lf 882795693897973796) (lf 1409359877)) (node (lf 31339370061861) (lf 1117012562409111568) (lf 31339370061861) (lf 31339370061861)) (node (lf 6241787979) (lf 1117024657037197384) (lf 6241787979) (lf 6241787979)) (node (lf 16040943819) (lf 882808887433527356) (lf 16040943819) (lf 16040943819))) (node (node (lf 11544002692) (lf 113260637044752) (lf 882806686598234160) (lf 11544002692)) (node (lf 1071961176664260774) (lf 6715389554328785485864) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 102158438020456222074355730) (lf 909832137216704520) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986798679) (lf 114356189388880) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416376981) (lf 1080963977066709046) (lf 8117450199120411656248) (lf 12416376981)) (node (lf 9076653868811560468630) (lf 7822203208151649861676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 891802892548751396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105583) (lf 8117396129536604045320) (lf 2105583) (lf 2105583))) (node (node (lf 1269903) (lf 927833887449874448) (lf 120953527664732) (lf 1269903)) (node (lf 1564855) (lf 9150539919346505515054) (lf 1564855) (lf 1564855)) (node (lf 15101305041) (lf 122606955888682) (lf 15101305041) (lf 15101305041)) (node (lf 3211559) (lf 7674692292762348781588) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3539297) (lf 828753594659766310) (lf 1105927)) (node (lf 828755251310133384) (lf 8264898035527627112476) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912858300559) (lf 9298167936022699835476) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194319) (lf 1004411581708681284) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035244966473436872712) (lf 878297595318222876) (lf 945863679390810160) (lf 10035244966473436872712)) (node (lf 62125695639569) (lf 8264925063722461151272) (lf 62125695639569) (lf 62125695639569)) (node (lf 46734814781461) (lf 1004392886789505044) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872528070710259417144) (lf 14966161512) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1269787) (lf 123151745351747) (lf 101162318364728) (lf 1269787)) (node (lf 136351858475176) (lf 9297996777246626889772) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332555817045) (lf 765703202493775910) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067569) (lf 7674737322161552801800) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319069) (lf 1080958476085461008) (lf 1319069) (lf 1319069)) (node (lf 1663171) (lf 1080963973643829302) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 115461539381296) (lf 1876131) (lf 1876131)) (node (lf 3178801) (lf 936830093333495828) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3539313) (lf 882796793678037030) (lf 1122313)) (node (lf 6862972516324592599178) (lf 6862972507520915324956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7583965263) (lf 9150666047623862812768) (lf 7583965263) (lf 7583965263)) (node (lf 140753663541456) (lf 107759388057668) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 12013723795) (lf 1008898681950724136) (lf 120953259130928) (lf 12013723795)) (node (lf 8929061901273685835922) (lf 954855485617012776) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1745045) (lf 882786897200971796) (lf 1745045) (lf 1745045)) (node (lf 16980598971) (lf 7305649318299359805448) (lf 16980598971) (lf 16980598971))) (node (node (lf 10478164982626875818004) (lf 1008922871206674499) (lf 936852083834486844) (lf 10478164982626875818004)) (node (lf 138001260044443) (lf 8855401020266358947884) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241820701) (lf 909832139229970470) (lf 6241820701) (lf 6241820701)) (node (lf 3162371) (lf 8117306064141126238228) (lf 3162371) (lf 3162371))) (node (node (lf 774711505958748292) (lf 963870381587218448) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 98531217821735768159698950) (lf 8855392020763685584954) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6778560549) (lf 891817741525762098) (lf 6778560549) (lf 6778560549)) (node (lf 3473729) (lf 765702103586127908) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 828752498637864996) (lf 1335429)) (node (lf 8486322024707295297670) (lf 138546787188752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101532530700077023240) (lf 981902372551442504) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 62129453998121) (lf 909832140437930040) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11476787339) (lf 92369915805712) (lf 882798992701292586) (lf 11476787339)) (node (lf 12684992677) (lf 8855392004271011168284) (lf 12684992677) (lf 12684992677)) (node (lf 15034097870) (lf 860285394489851912) (lf 15034097870) (lf 15034097870)) (node (lf 16980582613) (lf 990902975072010314) (lf 16980582613) (lf 16980582613))) (node (node (lf 3691175943) (lf 963877534318641198) (lf 7231970454783723536440) (lf 3691175943)) (node (lf 11437512781245968695318) (lf 9150566937645734903848) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1761493) (lf 122606552743972) (lf 1761493) (lf 1761493)) (node (lf 1056891) (lf 990866690986606600) (lf 1056891) (lf 1056891))) (node (node (lf 221207) (lf 774704900767711248) (lf 990900776652734534) (lf 221207)) (node (lf 4094009373) (lf 954858784151896110) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 1004410480452206634) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 801722104512135188) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3473751) (lf 891802893421166628) (lf 4630683653)) (node (lf 57728185999397) (lf 1135030259721961488) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315628107) (lf 8855392031758801862734) (lf 7315628107) (lf 7315628107)) (node (lf 15772246187) (lf 1004411581171810364) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154255887) (lf 117660831105040) (lf 945857082320945200) (lf 3154255887)) (node (lf 3288719405) (lf 7822194198753371848744) (lf 3288719405) (lf 3288719405)) (node (lf 133605361377491) (lf 945860934235734024) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 1004423677276291154) (lf 16712130743) (lf 16712130743))) (node (node (lf 1515671) (lf 1008908582051905594) (lf 7748524324844804292664) (lf 1515671)) (node (lf 8120639543) (lf 8855220876281263800364) (lf 8120639543) (lf 8120639543)) (node (lf 138003542139083) (lf 936838888822538276) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056431) (lf 7305757404690416893960) (lf 2056431) (lf 2056431))) (node (node (lf 1564823) (lf 1008898681950502928) (lf 1564823) (lf 1564823)) (node (lf 8657510449) (lf 9298122879135705120814) (lf 8657510449) (lf 8657510449)) (node (lf 15101206689) (lf 105015977410608) (lf 15101206689) (lf 15101206689)) (node (lf 3424553) (lf 7305793440084505690132) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4764803079) (lf 3342691) (lf 91266444820518) (lf 4764803079)) (node (lf 101166412513416) (lf 6420241642551826022428) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405532717255) (lf 8855419057754612645974) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 936856487451033668) (lf 16040911055) (lf 16040911055))) (node (node (lf 82209907429036952849072136) (lf 878296496611885096) (lf 936857579513495600) (lf 82209907429036952849072136)) (node (lf 3959873587) (lf 6863008542915004121128) (lf 3959873587) (lf 3959873587)) (node (lf 14832804051) (lf 860280997248581652) (lf 14832804051) (lf 14832804051)) (node (lf 16712130745) (lf 6789068426640514777096) (lf 16712130745) (lf 16712130745))) (node (node (lf 10537361555) (lf 136352529055816) (lf 8117450201319434911804) (lf 10537361555)) (node (lf 32439015923739) (lf 981879282807144492) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869909) (lf 801731999512805414) (lf 6241869909) (lf 6241869909)) (node (lf 8658034785) (lf 7674755336560062316552) (lf 8658034785) (lf 8658034785))) (node (node (lf 319523) (lf 837765192095219728) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 8855392018564662329398) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 122610311200816) (lf 1892515) (lf 1892515)) (node (lf 3359031) (lf 747687701318516772) (lf 3359031) (lf 3359031)))) (node (node (node (lf 40133315338245) (lf 3424633) (lf 846770192460939306) (lf 40133315338245)) (node (lf 8633913991695749628042) (lf 9297942725255005323292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 44535523123217) (lf 105013293342740) (lf 44535523123217) (lf 44535523123217)) (node (lf 140753663541456) (lf 1004413780866187334) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161436819) (lf 1134999476013858856) (lf 7305739413381651562546) (lf 14161436819)) (node (lf 4094058533) (lf 1116985074618269736) (lf 4094058533) (lf 4094058533)) (node (lf 1761367) (lf 909808494965243924) (lf 1761367) (lf 1761367)) (node (lf 16846250171) (lf 738665112927502344) (lf 16846250171) (lf 16846250171))) (node (node (lf 10478164998020239958036) (lf 1008923977362178134) (lf 103361341620284) (lf 10478164998020239958036)) (node (lf 9224227824150619963546) (lf 9150666019036560490540) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123709890977949) (lf 1004417077253636134) (lf 123709890977949) (lf 123709890977949)) (node (lf 3285391) (lf 6936723450620822208532) (lf 3285391) (lf 3285391))) (node (node (lf 1368103) (lf 1116992771199516688) (lf 1368103) (lf 1368103)) (node (lf 1035945575865442498) (lf 9298140900131284402234) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892455) (lf 990896933328093234) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 846766893926055972) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 990882084149395492) (lf 90117)) (node (lf 96218610196615) (lf 1008908577555300368) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535120453701) (lf 954876376337989704) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 105015306715186) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205152083120300036) (lf 3219847) (lf 93465736511530) (lf 9740205152083120300036)) (node (lf 33538124898341) (lf 8264979100320919928860) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965257) (lf 666607518017028104) (lf 7583965257) (lf 7583965257)) (node (lf 2056435) (lf 1004418178912763974) (lf 2056435) (lf 2056435))) (node (node (lf 5704491029) (lf 837764099630121004) (lf 7674692309255023198258) (lf 5704491029)) (node (lf 3825508373) (lf 7896161319033439420456) (lf 3825508373) (lf 3825508373)) (node (lf 103367511432038389123694614) (lf 990896931314827284) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 114852675792889672121417788) (lf 6936741458422261956616) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 12684894365) (lf 1008926176385433690) (lf 7674755369545411149892) (lf 12684894365)) (node (lf 4094124061) (lf 8264961095818015064110) (lf 4094124061) (lf 4094124061)) (node (lf 123709890928797) (lf 91266445205542) (lf 123709890928797) (lf 123709890928797)) (node (lf 3178761) (lf 846758097833033748) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597575) (lf 3490127) (lf 846766896878944292) (lf 1597575)) (node (lf 57727112241189) (lf 1135020364117164048) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416439435) (lf 1008926169741606984) (lf 120410416439435) (lf 120410416439435)) (node (lf 108807751456828358694338600) (lf 1004418177973239864) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11611119755) (lf 107214061027344) (lf 93465736970282) (lf 11611119755)) (node (lf 11142328842871013457934) (lf 9298140883638609985564) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1728595) (lf 846751503112175624) (lf 1728595) (lf 1728595)) (node (lf 138555110080724) (lf 111057922941002) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 1761431) (lf 1080959579020197934) (lf 8117414170323392626744) (lf 1761431)) (node (lf 135802102669479) (lf 9150666016837537234984) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843413) (lf 1004403882979688484) (lf 1843413) (lf 1843413)) (node (lf 1007727) (lf 7674647250169005228040) (lf 1007727) (lf 1007727))) (node (node (lf 10551960966120767406094) (lf 1008892084880637968) (lf 945866979402203210) (lf 10551960966120767406094)) (node (lf 139100905906333) (lf 1135002771931070510) (lf 139100905906333) (lf 139100905906333)) (node (lf 1827023) (lf 936842187357421610) (lf 1827023) (lf 1827023)) (node (lf 3490079) (lf 7674674278363839266836) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3318163) (lf 8117504231320823922724) (lf 13221568645)) (node (lf 57728185999369) (lf 6420223628153316507676) (lf 57728185999369) (lf 57728185999369)) (node (lf 1495254456089575492) (lf 8265105231896812109908) (lf 1495254456089575492) (lf 1495254456089575492)) (node (lf 110016824881924623630630956) (lf 1004423675799896124) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11745222791) (lf 131954482479120) (lf 909830483788398640) (lf 11745222791)) (node (lf 62125695688721) (lf 9150359772062875484200) (lf 62125695688721) (lf 62125695688721)) (node (lf 8043744303020015894674) (lf 105012488110088) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577650871) (lf 122609640243282) (lf 16577650871) (lf 16577650871))) (node (node (lf 1220745) (lf 113262784528456) (lf 909828287046959160) (lf 1220745)) (node (lf 991289) (lf 7896026213243641315372) (lf 991289) (lf 991289)) (node (lf 138003407790235) (lf 990882084351082532) (lf 138003407790235) (lf 138003407790235)) (node (lf 2023615) (lf 846751503984590856) (lf 2023615) (lf 2023615))) (node (node (lf 1318945) (lf 819749693805658128) (lf 1318945) (lf 1318945)) (node (lf 1441222253261226016) (lf 9150593962542034059310) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 942183) (lf 108864469516336) (lf 942183) (lf 942183)) (node (lf 3309867) (lf 882786898073387028) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355786375) (lf 3178861) (lf 828753597881057318) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 7822194192156302082076) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8191291231262545068174) (lf 9298167937122211463254) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722695761) (lf 990899682979577924) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3422724115) (lf 107213658587176) (lf 111057922768944) (lf 3422724115)) (node (lf 133603213631667) (lf 9297978760649094119464) (lf 133603213631667) (lf 133603213631667)) (node (lf 117112149942421) (lf 801722103908155412) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615707) (lf 666607518621007880) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698111123) (lf 1008919577168183374) (lf 891816087292264508) (lf 14698111123)) (node (lf 11585104750433446215706) (lf 7822347323339725979692) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 6510321749) (lf 846767995786592294) (lf 6510321749) (lf 6510321749)) (node (lf 17249050873) (lf 990866691792273416) (lf 17249050873) (lf 17249050873))) (node (node (lf 1400995) (lf 1008901980485435408) (lf 1400995) (lf 1400995)) (node (lf 1026937276495052932) (lf 9298276005921082507318) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8929278100447367282850) (lf 1004403883919212594) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391803) (lf 7674593222366639472676) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 90119) (lf 3293511) (lf 801730900605157412) (lf 90119)) (node (lf 127004935774343) (lf 113254932742160) (lf 127004935774343) (lf 127004935774343)) (node (lf 44535120453641) (lf 1117005965339246664) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 1004406083345154104) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3539325) (lf 7231970447087142141994) (lf 1138699)) (node (lf 59926672416805) (lf 981870486714122268) (lf 59926672416805) (lf 59926672416805)) (node (lf 7583965201) (lf 747672311309844488) (lf 7583965201) (lf 7583965201)) (node (lf 16577880243) (lf 108858631249990) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108525670547) (lf 878301994572759086) (lf 7305793456577180106802) (lf 117108525670547)) (node (lf 1387141674337337364) (lf 9150539916047970631720) (lf 1387141674337337364) (lf 1387141674337337364)) (node (lf 16577650887) (lf 105013293449236) (lf 16577650887) (lf 16577650887)) (node (lf 16980598973) (lf 765686710691774472) (lf 16980598973) (lf 16980598973))) (node (node (lf 121508719730837) (lf 1117015863829921888) (lf 8117504248913009967172) (lf 121508719730837)) (node (lf 68723570860061) (lf 7822257252446690033710) (lf 68723570860061) (lf 68723570860061)) (node (lf 1008927827197329564) (lf 105014769352746) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3375377) (lf 936830091722620948) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1597587) (lf 3277139) (lf 7674728330355460833316) (lf 1597587)) (node (lf 31338833174537) (lf 1080981565829988368) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173196812426) (lf 1080987063388209224) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742795) (lf 105015709368376) (lf 7315742795) (lf 7315742795))) (node (node (lf 11543855236) (lf 107214866432016) (lf 936846584397054000) (lf 11543855236)) (node (lf 131403384971407) (lf 9298239962830412316700) (lf 131403384971407) (lf 131403384971407)) (node (lf 102157552558725185994768402) (lf 891817738707189768) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2023543) (lf 990906273606893648) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 1135002774548742190) (lf 7453367412465659838520) (lf 14429642887)) (node (lf 9076653869361651925158) (lf 6862972516317008347180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398278219) (lf 882795693293994020) (lf 51133398278219) (lf 51133398278219)) (node (lf 14093889000144529899614) (lf 7305739390291907379208) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1564833) (lf 783718697226534928) (lf 990906274210873424) (lf 1564833)) (node (lf 1135011022429847708) (lf 7896161322331974303790) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 12987084341976450695200) (lf 93465468461098) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3309861) (lf 7231970434992514236436) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3473761) (lf 990882084955062308) (lf 11074183301)) (node (lf 92919941079177) (lf 7600815248872875294748) (lf 92919941079177) (lf 92919941079177)) (node (lf 100949364644900102929432590) (lf 8855419056655101018196) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449731119) (lf 122608163848252) (lf 7449731119) (lf 7449731119))) (node (node (lf 26939175854089) (lf 774708756574732316) (lf 891820483057057840) (lf 26939175854089)) (node (lf 62125695672337) (lf 7600842277067709333544) (lf 62125695672337) (lf 62125695672337)) (node (lf 1744981) (lf 122604674187272) (lf 1744981) (lf 1744981)) (node (lf 13872528070710259417144) (lf 122610311331932) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1515681) (lf 119859854393416) (lf 945857083797553208) (lf 1515681)) (node (lf 136901614297257) (lf 7822257251347178405932) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956933029609626) (lf 105014367191076) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445859000902036996286) (lf 8117450172732132589576) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270353) (lf 963864884028997648) (lf 270353) (lf 270353)) (node (lf 680003) (lf 9298276001523035996206) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 111057050353712) (lf 1925349) (lf 1925349)) (node (lf 3408175) (lf 8117477200926966628372) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 846767996659007526) (lf 13355901063)) (node (lf 102815948431499) (lf 8855211860285916020764) (lf 102815948431499) (lf 102815948431499)) (node (lf 1712209) (lf 9298167939321234718810) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 107759119622212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 981891932425502760) (lf 114356457701424) (lf 10403094675)) (node (lf 1089973376620322978) (lf 8855274917277769089064) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14832803989) (lf 846758100181942292) (lf 14832803989) (lf 14832803989)) (node (lf 16980599027) (lf 6789140484234552836104) (lf 16980599027) (lf 16980599027))) (node (node (lf 1286173) (lf 1117005970372755534) (lf 909830486070214716) (lf 1286173)) (node (lf 102816351084699) (lf 8043735273822407524396) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 1004410480183771174) (lf 6510321693) (lf 6510321693)) (node (lf 17249018081) (lf 7231862348601457147924) (lf 17249018081) (lf 17249018081))) (node (node (lf 95119098552453) (lf 837769590141796368) (lf 95119098552453) (lf 95119098552453)) (node (lf 98530627489893313900199942) (lf 1116994970222919738) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047258149) (lf 882810542271004722) (lf 7047258149) (lf 7047258149)) (node (lf 3375425) (lf 6936741473815424745508) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 7674674287159932289060) (lf 1106053)) (node (lf 8486322024707362447522) (lf 123151745351696) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 57729259970569) (lf 1008922871206674504) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500754985) (lf 891817741928415288) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1269899) (lf 3506559) (lf 7305793452179133595690) (lf 1269899)) (node (lf 11068532865974057410602) (lf 1134992876326420508) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 62128917192721) (lf 105012487651336) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980582643) (lf 936859779543466058) (lf 16980582643) (lf 16980582643))) (node (node (lf 954848892909928580) (lf 927848737299611694) (lf 8117504239017405317170) (lf 954848892909928580)) (node (lf 65424633258023) (lf 9150548923247225389096) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 1004393987374891044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224522429) (lf 882780298319101960) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 270359) (lf 1117024659922944112) (lf 990899677141106756) (lf 270359)) (node (lf 4094009373) (lf 9150422825756193669166) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 1004406082405629994) (lf 1826911) (lf 1826911)) (node (lf 3178773) (lf 81371108605972) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 882795694166409252) (lf 2483101701)) (node (lf 26940786647049) (lf 1135026961187029008) (lf 26940786647049) (lf 26940786647049)) (node (lf 7315529803) (lf 1135039055815114824) (lf 7315529803) (lf 7315529803)) (node (lf 16040943787) (lf 1004410481660166204) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 113262784528400) (lf 891813885987192880) (lf 1171471)) (node (lf 1071961176664260750) (lf 6862963506918730334248) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 120410953392339) (lf 909801897895477256) (lf 120410953392339) (lf 120410953392339)) (node (lf 7986667575) (lf 114356457824336) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237141) (lf 1080971125167358006) (lf 882806689014251576) (lf 1237141)) (node (lf 1515577) (lf 7895990184446622285868) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 1004411579561197604) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105567) (lf 828737105206640648) (lf 2105567) (lf 2105567))) (node (node (lf 1564827) (lf 954855485616750608) (lf 1564827) (lf 1564827)) (node (lf 1564847) (lf 9298113871936450363438) (lf 1564847) (lf 1564847)) (node (lf 17248821469) (lf 105015306240048) (lf 17248821469) (lf 17248821469)) (node (lf 3227943) (lf 8117414150532183326740) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006706695) (lf 3162467) (lf 846767993437683750) (lf 1006706695)) (node (lf 101166412513444) (lf 8855193845887406506012) (lf 101166412513444) (lf 101166412513444)) (node (lf 131405666967751) (lf 9150666041026793046100) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194287) (lf 909834889686761540) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035389081661512728584) (lf 107212853280796) (lf 990899676335603760) (lf 10035389081661512728584)) (node (lf 7583703057) (lf 8855220874082240544808) (lf 7583703057) (lf 7583703057)) (node (lf 51132995510293) (lf 860278798225293332) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693423836756508728) (lf 6051198663690790535176) (lf 1693423836756508728) (lf 1693423836756508728))) (node (node (lf 3959660571) (lf 123158389325896) (lf 7305793462074738245692) (lf 3959660571)) (node (lf 1531963) (lf 927836086473392172) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 1004396186532397094) (lf 6510321755) (lf 6510321755)) (node (lf 8658067553) (lf 8117459179931387346952) (lf 8658067553) (lf 8658067553))) (node (node (lf 15100813469) (lf 1116987273641295888) (lf 15100813469) (lf 15100813469)) (node (lf 1728707) (lf 1116992771199664182) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 115455096930352) (lf 1925351) (lf 1925351)) (node (lf 3244337) (lf 936830093601931284) (lf 3244337) (lf 3244337)))) (node (node (node (lf 22541129293831) (lf 3252619) (lf 7674755353052736733222) (lf 22541129293831)) (node (lf 8633913991695816810658) (lf 783712101901647900) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 5436465169) (lf 9298240000213807661152) (lf 5436465169) (lf 5436465169)) (node (lf 17181843694) (lf 122608700719172) (lf 17181843694) (lf 17181843694))) (node (node (lf 14161207443) (lf 1008913530189774888) (lf 120953527566384) (lf 14161207443)) (node (lf 4094107699) (lf 963862685005971496) (lf 4094107699) (lf 4094107699)) (node (lf 14832804037) (lf 1004410478975811604) (lf 14832804037) (lf 14832804037)) (node (lf 16846315739) (lf 7674584199774221926408) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 1008922877850550356) (lf 945859282820808764) (lf 85837127663781805736280084)) (node (lf 7010609527555859234970) (lf 8855419034664868462636) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718556701) (lf 909818390569893926) (lf 68725718556701) (lf 68725718556701)) (node (lf 3187075) (lf 738671709728833556) (lf 3187075) (lf 3187075))) (node (node (lf 8412490009117514285188) (lf 981884780365135888) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023109831) (lf 8043744288718243676218) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876165) (lf 1004411580500721714) (lf 1876165) (lf 1876165)) (node (lf 3506497) (lf 765702103854563364) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 7231970443788607258660) (lf 1597573)) (node (lf 1384489) (lf 954876376337989648) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1008923970718318664) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 909828286174543928) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 13624270987) (lf 107213658325008) (lf 891806191687614506) (lf 13624270987)) (node (lf 103365704237220) (lf 9298113862040845713436) (lf 103365704237220) (lf 103365704237220)) (node (lf 16107839694) (lf 860288693024784392) (lf 16107839694) (lf 16107839694)) (node (lf 16711983317) (lf 1004423676739420234) (lf 16711983317) (lf 16711983317))) (node (node (lf 5838921751) (lf 981880387217866798) (lf 7305757431078695960632) (lf 5838921751)) (node (lf 11437512781245968597014) (lf 9298140890235679752232) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 16711950551) (lf 860285396368900132) (lf 16711950551) (lf 16711950551)) (node (lf 1056887) (lf 74773770403848) (lf 1056887) (lf 1056887))) (node (node (lf 221199) (lf 783712100156669968) (lf 108858899759174) (lf 221199)) (node (lf 8389107741) (lf 963865983540854830) (lf 8389107741) (lf 8389107741)) (node (lf 778319) (lf 891817740988891178) (lf 778319) (lf 778319)) (node (lf 3490077) (lf 801722104780570644) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630814725) (lf 3490135) (lf 7674755351953225105444) (lf 4630814725)) (node (lf 57727112224777) (lf 1117024657037197328) (lf 57727112224777) (lf 57727112224777)) (node (lf 6241787973) (lf 8043744299713359953998) (lf 6241787973) (lf 6241787973)) (node (lf 1126030764498567338) (lf 909830485197799484) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 5301739535) (lf 119859854393360) (lf 101162049536048) (lf 5301739535)) (node (lf 26941189365777) (lf 7895981175048344272936) (lf 26941189365777) (lf 26941189365777)) (node (lf 120410953375891) (lf 945830694914506760) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 115461539561554) (lf 16577880279) (lf 16577880279))) (node (node (lf 10805747849) (lf 1008913531397734458) (lf 891813888269008952) (lf 10805747849)) (node (lf 3825655849) (lf 9150368781461153497132) (lf 3825655849) (lf 3825655849)) (node (lf 121510733373595) (lf 945860936114782244) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056415) (lf 7453331357280361742344) (lf 2056415) (lf 2056415))) (node (node (lf 1826967) (lf 1080956277062172688) (lf 1826967) (lf 1826967)) (node (lf 1441184869865881632) (lf 8265123225404600696878) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 9445746397716005126304) (lf 122608163455024) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3457321) (lf 7453367392674450538516) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4765048839) (lf 3178857) (lf 91266713255974) (lf 4765048839)) (node (lf 101166412497032) (lf 6715389547731715719196) (lf 101166412497032) (lf 101166412497032)) (node (lf 113813078204559) (lf 9150566962934502342742) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 936856481008582724) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389090458612408328) (lf 878297596123529256) (lf 108858631045168) (lf 10035389090458612408328)) (node (lf 3691405331) (lf 819747495990444072) (lf 3691405331) (lf 3691405331)) (node (lf 14295916741) (lf 765693306889125908) (lf 14295916741) (lf 14295916741)) (node (lf 2105593) (lf 6936642379230459625480) (lf 2105593) (lf 2105593))) (node (node (lf 10537361547) (lf 138546787188771) (lf 882808888037507132) (lf 10537361547)) (node (lf 67623924949035) (lf 1008900880974020652) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294557) (lf 1004400584578973734) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056889) (lf 909801898767892488) (lf 1056889) (lf 1056889))) (node (node (lf 352291) (lf 95662343831568) (lf 352291) (lf 352291)) (node (lf 125358554259650) (lf 8043744286519220420662) (lf 125358554259650) (lf 125358554259650)) (node (lf 1990891) (lf 12818645040) (lf 1990891) (lf 1990891)) (node (lf 3424567) (lf 6789149506826970382372) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 882798990016774186) (lf 40134926016521)) (node (lf 1417261) (lf 6863008536317934354460) (lf 1417261) (lf 1417261)) (node (lf 62128917192783) (lf 105015306608690) (lf 62128917192783) (lf 62128917192783)) (node (lf 17181843664) (lf 936857580520210502) (lf 17181843664) (lf 17181843664))) (node (node (lf 7748434236364146507923) (lf 783720904101576748) (lf 7674674294856513683506) (lf 7748434236364146507923)) (node (lf 4094058517) (lf 1134999473396187176) (lf 4094058517) (lf 4094058517)) (node (lf 47834326425623) (lf 1004413777510744084) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846119099) (lf 747672308155727880) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361557) (lf 1080981569252753494) (lf 7674737355146901635140) (lf 10537361557)) (node (lf 9224227823600260169882) (lf 9298239971626505338924) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 139103053766869) (lf 945847187588923430) (lf 139103053766869) (lf 139103053766869)) (node (lf 3293443) (lf 747678908983590932) (lf 3293443) (lf 3293443))) (node (node (lf 88858040197222780681601030) (lf 1135007169977434128) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963883583311200390) (lf 8855446063959214129210) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986815079) (lf 990889780932476978) (lf 7986815079) (lf 7986815079)) (node (lf 3195205) (lf 882795691481890852) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 90166933192740) (lf 155653)) (node (lf 127005338443943) (lf 1080966172666970128) (lf 127005338443943) (lf 127005338443943)) (node (lf 57729259987013) (lf 963883575726948424) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 97863783407666) (lf 16040911047) (lf 16040911047))) (node (node (lf 11342520455) (lf 3391869) (lf 7231952432688632627242) (lf 11342520455)) (node (lf 59926403964965) (lf 8855274910680699322396) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436416017) (lf 860277697908342792) (lf 5436416017) (lf 5436416017)) (node (lf 1990867) (lf 990900776048754758) (lf 1990867) (lf 1990867))) (node (node (lf 10182981046450943836164) (lf 1008900885470511148) (lf 7748479285549995622450) (lf 10182981046450943836164)) (node (lf 4093943829) (lf 8043735271623384268840) (lf 4093943829) (lf 4093943829)) (node (lf 14430134471) (lf 990873288258060308) (lf 14430134471) (lf 14430134471)) (node (lf 14020088513050138345532) (lf 7231889363602151653384) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 14832378013) (lf 1080983770423492698) (lf 909834883848290372) (lf 14832378013)) (node (lf 8389107771) (lf 8855256906177794457646) (lf 8389107771) (lf 8389107771)) (node (lf 139103322218653) (lf 105014501408806) (lf 139103322218653) (lf 139103322218653)) (node (lf 3211529) (lf 882786895388868628) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3539279) (lf 846766897147379748) (lf 1204363)) (node (lf 31339370061863) (lf 963886874261880848) (lf 31339370061863) (lf 31339370061863)) (node (lf 1053962173398212802) (lf 1080983764853276744) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 108807751488355205487591464) (lf 1004423675531460664) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11611119749) (lf 100066497314832) (lf 828760191729549360) (lf 11611119749)) (node (lf 11142328842871013425166) (lf 9150593952646429409308) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 50033618231379) (lf 882810539452432392) (lf 50033618231379) (lf 50033618231379)) (node (lf 136355684057300) (lf 122609103372362) (lf 136355684057300) (lf 136355684057300))) (node (node (lf 12282159251) (lf 1080971124630487086) (lf 846777891995222072) (lf 12282159251)) (node (lf 100617327796375) (lf 9298239969427482083368) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040021) (lf 860290893927120932) (lf 2040021) (lf 2040021)) (node (lf 1007711) (lf 801715507442368520) (lf 1007711) (lf 1007711))) (node (node (lf 1319067) (lf 1080949679992307728) (lf 990902975675990090) (lf 1319067)) (node (lf 103916332482716) (lf 7822347324439237607470) (lf 103916332482716) (lf 103916332482716)) (node (lf 1843297) (lf 945849386612178986) (lf 1843297) (lf 1843297)) (node (lf 3178789) (lf 8117396136133673811988) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1220741) (lf 3375457) (lf 936838889426518052) (lf 1220741)) (node (lf 89464347826477860678582308) (lf 6715371533333206204444) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 1695823) (lf 8855401042256591503444) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 105015977771068) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 136350381572112) (lf 936852081955274800) (lf 13892706439)) (node (lf 3288703017) (lf 9297933724652820332584) (lf 3288703017) (lf 3288703017)) (node (lf 8929188018558074372242) (lf 74773770788872) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9150697582724241866934) (lf 120959097700444) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1515669) (lf 116559171977288) (lf 8117504242315940200504) (lf 1515669)) (node (lf 8120639529) (lf 8043600165833586163756) (lf 8120639529) (lf 8120639529)) (node (lf 9224371956933029675210) (lf 1004423674189283364) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958111) (lf 7305793433487435923464) (lf 1958111) (lf 1958111))) (node (node (lf 2214830097) (lf 94562832187408) (lf 2214830097) (lf 2214830097)) (node (lf 565315) (lf 9298167915131978907694) (lf 565315) (lf 565315)) (node (lf 942187) (lf 108858027065392) (lf 942187) (lf 942187)) (node (lf 3326251) (lf 7674737328758622568468) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208351879) (lf 3244397) (lf 828753598149492774) (lf 11208351879)) (node (lf 102816082665643) (lf 7895981168451274506268) (lf 102816082665643) (lf 102816082665643)) (node (lf 8781650092566125297806) (lf 9150666042126304673878) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722695729) (lf 990899676537126980) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 5570207763) (lf 927848736896958504) (lf 945870276460675120) (lf 5570207763)) (node (lf 133602945163411) (lf 837761894499958824) (lf 133602945163411) (lf 133602945163411)) (node (lf 14295916693) (lf 860288693830090772) (lf 14295916693) (lf 14295916693)) (node (lf 8389615675) (lf 6125057697579801018376) (lf 8389615675) (lf 8389615675))) (node (node (lf 12550627467) (lf 1008919579315667022) (lf 7674755365147364638780) (lf 12550627467)) (node (lf 103916399648939) (lf 8265069181109560524844) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057749) (lf 1004406082137194534) (lf 68725987057749) (lf 68725987057749)) (node (lf 17249050865) (lf 74774039298056) (lf 17249050865) (lf 17249050865))) (node (node (lf 1466531) (lf 1080959575597105168) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 954865381221662778) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 860290894866645042) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 747687705076613156) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 801730900873592868) (lf 155655)) (node (lf 100617059360903) (lf 116553870278672) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729259986953) (lf 1135020364117164104) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 882810542673657912) (lf 15503777959) (lf 15503777959))) (node (node (lf 5033385995) (lf 3359103) (lf 7453331375972059414570) (lf 5033385995)) (node (lf 59927477755949) (lf 1008892084880998428) (lf 59927477755949) (lf 59927477755949)) (node (lf 62128917192777) (lf 1004393985495842824) (lf 62128917192777) (lf 62128917192777)) (node (lf 16846315731) (lf 108864469827654) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312389) (lf 837765199141748782) (lf 7674728338052042227762) (lf 10537312389)) (node (lf 1499191) (lf 9298113868637915480104) (lf 1499191) (lf 1499191)) (node (lf 14430036119) (lf 81371108990996) (lf 14430036119) (lf 14430036119)) (node (lf 139105067049149) (lf 801715503818473480) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14832607389) (lf 1117015865977405536) (lf 936856481612562500) (lf 14832607389)) (node (lf 499757) (lf 8043618181331607306286) (lf 499757) (lf 499757)) (node (lf 9298167940976811344028) (lf 860285396771553322) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3457297) (lf 945837291111579668) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3293523) (lf 7748515306650433257508) (lf 7158066364012550996100)) (node (lf 57728185999399) (lf 1117010363385823248) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058124478159274122) (lf 1117015860944044104) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 122607895412792) (lf 7315742763) (lf 7315742763))) (node (node (lf 11544002698) (lf 10939334672) (lf 97863514603568) (lf 11544002698)) (node (lf 131403384938639) (lf 9298275991627431346204) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438002440724053245970) (lf 891787499385962504) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8121147479) (lf 1004423677142073424) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429905047) (lf 963877534855512118) (lf 7674728341350577111096) (lf 14429905047)) (node (lf 9076653869361651925142) (lf 783720897994670124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278171) (lf 1004410480049553444) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105595) (lf 7453313342881852227592) (lf 2105595) (lf 2105595))) (node (node (lf 1826977) (lf 837761893560287248) (lf 990906274479308880) (lf 1826977)) (node (lf 138551150084252) (lf 8265096203806836424750) (lf 138551150084252) (lf 138551150084252)) (node (lf 106390194929471084095471648) (lf 105014769844266) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3326245) (lf 7305757411287486660628) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221666949) (lf 3490145) (lf 990882085223497764) (lf 13221666949)) (node (lf 101716168335497) (lf 7822176177757792567324) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912858300615) (lf 9150566961834990714964) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194347) (lf 891820491177246788) (lf 16175194347) (lf 16175194347))) (node (node (lf 26940249612297) (lf 878296495806578716) (lf 909834881834975280) (lf 26940249612297)) (node (lf 3288670225) (lf 7822203205952626606120) (lf 3288670225) (lf 3288670225)) (node (lf 51132995625029) (lf 860277698713649172) (lf 51132995625029) (lf 51132995625029)) (node (lf 1693423836756623416) (lf 12818677864) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 1515657) (lf 123151745351715) (lf 990893080071340088) (lf 1515657)) (node (lf 16711622839) (lf 8855274919476792344620) (lf 16711622839) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 90167202013220) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105473) (lf 882780300735184904) (lf 2105473) (lf 2105473))) (node (node (lf 6509830161) (lf 981879282806915088) (lf 6509830161) (lf 6509830161)) (node (lf 1614019) (lf 954863182198407222) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 122609103093808) (lf 1990885) (lf 1990885)) (node (lf 3506479) (lf 909808495569223700) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3482023) (lf 7674728331454972461094) (lf 13356032135)) (node (lf 129205167038635) (lf 9150359765465805717532) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465225) (lf 9150666044325327929434) (lf 5436465225) (lf 5436465225)) (node (lf 111225898279995991998988336) (lf 122608700686404) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 12013707411) (lf 1008898681950502947) (lf 990907372917112880) (lf 12013707411)) (node (lf 1089971177395601554) (lf 9150422822457658785832) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1745093) (lf 1004406080929234964) (lf 1745093) (lf 1745093)) (node (lf 16980599019) (lf 6936714436824497684488) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569877) (lf 1008922871206674467) (lf 8117504244514963456060) (lf 51131384569877)) (node (lf 138001260109995) (lf 8265096202707324796972) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057693) (lf 891803992060379174) (lf 68725987057693) (lf 68725987057693)) (node (lf 17248952545) (lf 7674584206371291693076) (lf 17248952545) (lf 17248952545))) (node (node (lf 125905692598437) (lf 100060390408208) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217785703672605851654) (lf 1135009369000837178) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693637) (lf 882803389875388466) (lf 7315693637) (lf 7315693637)) (node (lf 3408193) (lf 7305676355290286866468) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 8117396144929766834212) (lf 1138821)) (node (lf 8486285992611741450374) (lf 131948912115728) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729796874249) (lf 1080980466318344264) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 891813887665029176) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1400971) (lf 3539327) (lf 7674728333653995716650) (lf 1400971)) (node (lf 11611234469) (lf 7822347314543632957468) (lf 11611234469) (lf 11611234469)) (node (lf 132506252353743) (lf 74773166424072) (lf 132506252353743) (lf 132506252353743)) (node (lf 16980533461) (lf 1004417079669555274) (lf 16980533461) (lf 16980533461))) (node (node (lf 1237015) (lf 954858789453594670) (lf 936846586007912498) (lf 1237015)) (node (lf 11437233557518980268054) (lf 8265123222106065813544) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 15101255893) (lf 860280998322323492) (lf 15101255893) (lf 15101255893)) (node (lf 16980353213) (lf 891787497708060680) (lf 16980353213) (lf 16980353213))) (node (node (lf 270351) (lf 1117024662070427760) (lf 107759388131396) (lf 270351)) (node (lf 8389107757) (lf 9297996778346138517550) (lf 8389107757) (lf 8389107757)) (node (lf 794719) (lf 882810541734133802) (lf 794719) (lf 794719)) (node (lf 3227925) (lf 7231925398996240449556) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 7674737337554715590692) (lf 4630585349)) (node (lf 57727649128485) (lf 1080987063388209168) (lf 57727649128485) (lf 57727649128485)) (node (lf 6241738821) (lf 1135043453861691464) (lf 6241738821) (lf 6241738821)) (node (lf 16846250187) (lf 891817742196850748) (lf 16846250187) (lf 16846250187))) (node (node (lf 1140973579) (lf 116561319460880) (lf 909828284765110320) (lf 1140973579)) (node (lf 1071961176664227982) (lf 774711499716657192) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 120410819158163) (lf 936823495659749384) (lf 120410819158163) (lf 120410819158163)) (node (lf 16712130791) (lf 122609506025552) (lf 16712130791) (lf 16712130791))) (node (node (lf 12416376969) (lf 107214866546746) (lf 882806689282687032) (lf 12416376969)) (node (lf 466999) (lf 8043564137036567134252) (lf 466999) (lf 466999)) (node (lf 121510733439179) (lf 909832139095752740) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105535) (lf 828737105475076104) (lf 2105535) (lf 2105535))) (node (node (lf 1826971) (lf 963862685005709328) (lf 1826971) (lf 1826971)) (node (lf 4094107697) (lf 8855401021365870575662) (lf 4094107697) (lf 4094107697)) (node (lf 141302345474257) (lf 105015708942384) (lf 141302345474257) (lf 141302345474257)) (node (lf 3309863) (lf 846758100785922068) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543577607) (lf 3195235) (lf 882796790993518630) (lf 1543577607)) (node (lf 92919873962120) (lf 9150341751067296202780) (lf 92919873962120) (lf 92919873962120)) (node (lf 114912858267791) (lf 9298239993616737894484) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943823) (lf 909834883244310596) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035389090457605750792) (lf 1008913529384468508) (lf 107759119401008) (lf 10035389090457605750792)) (node (lf 91882494582086001678942224) (lf 9150368779262130241576) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1531274456545771540) (lf 747678908379611156) (lf 1531274456545771540) (lf 1531274456545771540)) (node (lf 2040055) (lf 666607514862911496) (lf 2040055) (lf 2040055))) (node (node (lf 6107144219) (lf 131952334995528) (lf 7453367414664683094076) (lf 6107144219)) (node (lf 33539064487979) (lf 954857684640268332) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725987057755) (lf 122606686961702) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056893) (lf 891787499989942280) (lf 1056893) (lf 1056893))) (node (node (lf 1843361) (lf 1135001672419213328) (lf 1843361) (lf 1843361)) (node (lf 1613893) (lf 1135007169977581622) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 122609640030256) (lf 1990887) (lf 1990887)) (node (lf 3424565) (lf 990873289130475540) (lf 3424565) (lf 3424565)))) (node (node (node (lf 40133315338247) (lf 3375481) (lf 936839989206581286) (lf 40133315338247)) (node (lf 8633859947400709554314) (lf 7822203199355556839452) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 53331750412361) (lf 9298276029010826690656) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175186128) (lf 909835989198389318) (lf 16175186128) (lf 16175186128))) (node (node (lf 12013756563) (lf 1080971124227833896) (lf 7248609328) (lf 12013756563)) (node (lf 3825623077) (lf 1008898681950765096) (lf 3825623077) (lf 3825623077)) (node (lf 14832803989) (lf 891794096455729172) (lf 14832803989) (lf 14832803989)) (node (lf 16846315707) (lf 8117306057544056471560) (lf 16846315707) (lf 16846315707))) (node (node (lf 10478164998020239958042) (lf 1080980471888609364) (lf 990895279094595644) (lf 10478164998020239958042)) (node (lf 9224227824150620029098) (lf 8855446056262632734764) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8389369885) (lf 1004413778718703654) (lf 8389369885) (lf 8389369885)) (node (lf 3195139) (lf 738671709997269012) (lf 3195139) (lf 3195139))) (node (node (lf 1026913085091496068) (lf 1008906378532012048) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 118211393151111) (lf 8265105217603160948794) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876133) (lf 936846585403932722) (lf 1876133) (lf 1876133)) (node (lf 3522881) (lf 801730896981262372) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3359055) (lf 7453331372673524531236) (lf 1138823)) (node (lf 26940786663461) (lf 963883575726948368) (lf 26940786663461) (lf 26940786663461)) (node (lf 6107553867) (lf 1080981565829988424) (lf 6107553867) (lf 6107553867)) (node (lf 108807751488355205487820872) (lf 1004413779926663224) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 11476885643) (lf 94568939094032) (lf 891806191956049962) (lf 11476885643)) (node (lf 1433647) (lf 8043744272225569259548) (lf 1433647) (lf 1433647)) (node (lf 131956429430990) (lf 828737104602660872) (lf 131956429430990) (lf 131956429430990)) (node (lf 16980418773) (lf 111063493050442) (lf 16980418773) (lf 16980418773))) (node (node (lf 1237139) (lf 981891932828155950) (lf 7453331383668640809016) (lf 1237139)) (node (lf 101717107957927) (lf 8855446054063609479208) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843415) (lf 1004400584444756004) (lf 1843415) (lf 1843415)) (node (lf 1056879) (lf 74774038839304) (lf 1056879) (lf 1056879))) (node (node (lf 778267) (lf 837755296490422288) (lf 8117504252211544850506) (lf 778267)) (node (lf 103916399599773) (lf 1008901980485648430) (lf 103916399599773) (lf 103916399599773)) (node (lf 1843423) (lf 891806191083634730) (lf 1843423) (lf 1843423)) (node (lf 3522845) (lf 7231952420594004721684) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122437) (lf 3539287) (lf 8117477209723059650596) (lf 1122437)) (node (lf 31339370061833) (lf 1135039055815114768) (lf 31339370061833) (lf 31339370061833)) (node (lf 7315529797) (lf 8265105228598277226574) (lf 7315529797) (lf 7315529797)) (node (lf 8389533805) (lf 936852082962071612) (lf 8389533805) (lf 8389533805))) (node (node (lf 5301985295) (lf 123156241842192) (lf 101162317971504) (lf 5301985295)) (node (lf 3288719401) (lf 8043555127638289121320) (lf 3288719401) (lf 3288719401)) (node (lf 133605092909203) (lf 1004418174752014344) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 115455701016658) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416458901) (lf 1080966176089964602) (lf 7674755362948341383224) (lf 12416458901)) (node (lf 8120639543) (lf 9297942734051098345516) (lf 8120639543) (lf 8120639543)) (node (lf 138003407855819) (lf 945846088077295652) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056383) (lf 7674692286165279014920) (lf 2056383) (lf 2056383))) (node (node (lf 1564815) (lf 1116985074618007568) (lf 1564815) (lf 1564815)) (node (lf 1441222253529727024) (lf 8855419035764380090414) (lf 1441222253529727024) (lf 1441222253529727024)) (node (lf 843877) (lf 107764957872176) (lf 843877) (lf 843877)) (node (lf 3162411) (lf 7674728321559367811092) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9597689991) (lf 3211625) (lf 7231952430489609371686) (lf 9597689991)) (node (lf 1400875) (lf 6862963500321660567580) (lf 1400875) (lf 1400875)) (node (lf 131405532717199) (lf 9298140915524447191126) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040714415) (lf 1004417079266902084) (lf 16040714415) (lf 16040714415))) (node (node (lf 1204243) (lf 878301994170105896) (lf 108858899480624) (lf 1204243)) (node (lf 3959840787) (lf 7822239234749645635624) (lf 3959840787) (lf 3959840787)) (node (lf 1745107) (lf 105013292957716) (lf 1745107) (lf 1745107)) (node (lf 2039993) (lf 7231790284410349322248) (lf 2039993) (lf 2039993))) (node (node (lf 12550643867) (lf 138546787188803) (lf 882808888305942588) (lf 12550643867)) (node (lf 11584825526706189451290) (lf 1080958476085690412) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 8389369947) (lf 860288695038050342) (lf 8389369947) (lf 8389369947)) (node (lf 8657969249) (lf 8117504215927661133832) (lf 8657969249) (lf 8657969249))) (node (node (lf 417827) (lf 927837185984806928) (lf 417827) (lf 417827)) (node (lf 116561454579844) (lf 8265105215404137693238) (lf 116561454579844) (lf 116561454579844)) (node (lf 1925315) (lf 6980100144) (lf 1925315) (lf 1925315)) (node (lf 3506487) (lf 6936723459416915230756) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740061023700435124228) (lf 3506553) (lf 909820588183650346) (lf 9740061023700435124228)) (node (lf 26941055131685) (lf 9297978754052024352796) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412305) (lf 107764958093380) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 1004417079401119814) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 878297596391964716) (lf 828760194950823986) (lf 1220629)) (node (lf 3422855189) (lf 7822347321140702724136) (lf 3422855189) (lf 3422855189)) (node (lf 12618104422856248672326) (lf 936830092729516052) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2072701) (lf 6789149491433807593480) (lf 2072701) (lf 2072701))) (node (node (lf 12684861595) (lf 1080981571400237142) (lf 8117459212916736180292) (lf 12684861595)) (node (lf 1548349) (lf 9298276000423524368428) (lf 1548349) (lf 1548349)) (node (lf 121510733455517) (lf 1004418176765280294) (lf 121510733455517) (lf 121510733455517)) (node (lf 3318163) (lf 6936741465019331723284) (lf 3318163) (lf 3318163))) (node (node (lf 88859811084653856798556166) (lf 102259413696528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 9298167921729048674362) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7047274567) (lf 1004423675128807474) (lf 7047274567) (lf 7047274567)) (node (lf 3227973) (lf 909817289648767012) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 90167201628196) (lf 286725)) (node (lf 100616656707719) (lf 1116994970222805008) (lf 100616656707719) (lf 100616656707719)) (node (lf 40136939708425) (lf 1008919572671742024) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 122607492759602) (lf 16040911015) (lf 16040911015))) (node (node (lf 11342520453) (lf 3416479) (lf 7453313361573549899818) (lf 11342520453)) (node (lf 59927477723179) (lf 9297996768450533867548) (lf 59927477723179) (lf 59927477723179)) (node (lf 7584096337) (lf 738665112055087112) (lf 7584096337) (lf 7584096337)) (node (lf 1990835) (lf 1004423676470984774) (lf 1990835) (lf 1990835))) (node (node (lf 10537312403) (lf 1080958479508570156) (lf 846774593460338738) (lf 10537312403)) (node (lf 1387141674337452068) (lf 8265096200508301541416) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 16577650899) (lf 1004423673115541524) (lf 16577650899) (lf 16577650899)) (node (lf 14020102025498287898684) (lf 7305676339897124077576) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 12684861589) (lf 1080987066810892384) (lf 909834884116725828) (lf 12684861589)) (node (lf 4094124061) (lf 9150404811357684154414) (lf 4094124061) (lf 4094124061)) (node (lf 139103053717661) (lf 91266713640998) (lf 139103053717661) (lf 139103053717661)) (node (lf 3293449) (lf 891794094777827348) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3162451) (lf 7305793448880598712356) (lf 1335435)) (node (lf 26940786663433) (lf 1008922871206674448) (lf 26940786663433) (lf 26940786663433)) (node (lf 981897982089117834) (lf 1117012562409111624) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 108807751488355205353373736) (lf 105015709335608) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 94568470102148) (lf 107214597963792) (lf 846774590507466800) (lf 94568470102148)) (node (lf 96218744414351) (lf 9298167905236374257692) (lf 96218744414351) (lf 96218744414351)) (node (lf 63228026216531) (lf 882780300131205128) (lf 63228026216531) (lf 63228026216531)) (node (lf 138554707312852) (lf 945870277333106768) (lf 138554707312852) (lf 138554707312852))) (node (node (lf 14429642899) (lf 1116988376039227438) (lf 846777892263657528) (lf 14429642899)) (node (lf 135801968418983) (lf 9298275998224501112872) (lf 135801968418983) (lf 135801968418983)) (node (lf 2040033) (lf 1004406082002976804) (lf 2040033) (lf 2040033)) (node (lf 974959) (lf 6936804508817045258248) (lf 974959) (lf 974959))) (node (node (lf 1319063) (lf 1134992876326060048) (lf 111057923014730) (lf 1319063)) (node (lf 138551150198956) (lf 8265069182209072152622) (lf 138551150198956) (lf 138551150198956)) (node (lf 12987084341976450695248) (lf 1004423674591936554) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3195173) (lf 828743702276407316) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1351813) (lf 3408225) (lf 936838889694953508) (lf 1351813)) (node (lf 89464347826477860678582280) (lf 6862945485923151052828) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 44535523139655) (lf 9150548947436481200212) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584211023) (lf 105015977803836) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 136352529055760) (lf 103361072824368) (lf 13892968591)) (node (lf 3288702993) (lf 6862972514117985091624) (lf 3288702993) (lf 3288702993)) (node (lf 8929206032956583854226) (lf 105012488142856) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2039929) (lf 120953259155548) (lf 2039929) (lf 2039929))) (node (node (lf 12416458889) (lf 116561319460936) (lf 936849884542795832) (lf 12416458889)) (node (lf 8120639529) (lf 8855256905078282829868) (lf 8120639529) (lf 8120639529)) (node (lf 8191345281055680184474) (lf 105014367158308) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1958079) (lf 7453367386077380771848) (lf 1958079) (lf 1958079))) (node (node (lf 270365) (lf 927836086473162768) (lf 270365) (lf 270365)) (node (lf 581699) (lf 9150666020136072118318) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 122608834625584) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391789) (lf 891794097059708948) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355835527) (lf 3375473) (lf 7231970444888118886438) (lf 13355835527)) (node (lf 96218878664843) (lf 8043555121041219354652) (lf 96218878664843) (lf 96218878664843)) (node (lf 8781650092566125265038) (lf 8855446081551400173658) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129722499121) (lf 1004423676336767044) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5570453523) (lf 954870334661230632) (lf 990906273405468720) (lf 5570453523)) (node (lf 133603213598867) (lf 7822257249148155150376) (lf 133603213598867) (lf 133603213598867)) (node (lf 14832804037) (lf 1004403881905946644) (lf 14832804037) (lf 14832804037)) (node (lf 8255266875) (lf 6272631650169745866760) (lf 8255266875) (lf 8255266875))) (node (node (lf 14698111115) (lf 1080977171206242382) (lf 8117477222917199183932) (lf 14698111115)) (node (lf 103916399648923) (lf 8855364991469339918380) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767837) (lf 882810541465698342) (lf 53332555767837) (lf 53332555767837)) (node (lf 17249050849) (lf 738671705970737172) (lf 17249050849) (lf 17249050849))) (node (node (lf 1351717) (lf 1116988373152940048) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 1008908577555415098) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315726437) (lf 846774592856358962) (lf 7315726437) (lf 7315726437)) (node (lf 3506491) (lf 747687705345048612) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3457353) (lf 6936804524210208047140) (lf 155659)) (node (lf 127005338427527) (lf 117653516124176) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729796874309) (lf 963886874261880904) (lf 57729796874309) (lf 57729796874309)) (node (lf 1108016365720617126) (lf 882806688410271800) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 5033517067) (lf 3383707) (lf 7674692304856976687146) (lf 5033517067)) (node (lf 59927477723173) (lf 1080949679992668188) (lf 59927477723173) (lf 59927477723173)) (node (lf 53331750363153) (lf 860280996443275272) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846315699) (lf 108858899685446) (lf 16846315699) (lf 16846315699))) (node (node (lf 14295474325) (lf 95668450951214) (lf 882803390479368242) (lf 14295474325)) (node (lf 31339772796967) (lf 8265105207707556298792) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164807) (lf 122605479493652) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249050845) (lf 828737101985349640) (lf 17249050845) (lf 17249050845))) (node (node (lf 8117414157133615939732) (lf 1135030262339436640) (lf 936856481880997956) (lf 8117414157133615939732)) (node (lf 499741) (lf 8264979110216524578862) (lf 499741) (lf 499741)) (node (lf 1135030266232520860) (lf 860288695306485802) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3490065) (lf 990873288056373268) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1089541) (lf 3342675) (lf 8117450188125295378468) (lf 1089541)) (node (lf 57727112241161) (lf 1008926169741606928) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436432453) (lf 1135030259721961544) (lf 5436432453) (lf 5436432453)) (node (lf 7181262891) (lf 882810542942093372) (lf 7181262891) (lf 7181262891))) (node (node (lf 94568470102148) (lf 13086818320) (lf 846777889042399280) (lf 94568470102148)) (node (lf 855780147877691534) (lf 6420241649148895789096) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438020455122562727954) (lf 1004411577682149384) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8121147447) (lf 114362027933776) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659209) (lf 1008906383028650038) (lf 7748515317645549535288) (lf 10134659209)) (node (lf 9076653869361651826838) (lf 7600842279266732589100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626072694859) (lf 891817740586237988) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105591) (lf 7674674271766769500168) (lf 2105591) (lf 2105591))) (node (node (lf 1269911) (lf 92363808899088) (lf 114356457898064) (lf 1269911)) (node (lf 1564859) (lf 8855392014166615818286) (lf 1564859) (lf 1564859)) (node (lf 12987084341976450596896) (lf 93465736896554) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3162407) (lf 7453331363877431509012) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221798021) (lf 3514795) (lf 90167202086948) (lf 13221798021)) (node (lf 101716168319113) (lf 8043537106642709839900) (lf 101716168319113) (lf 101716168319113)) (node (lf 131405666967755) (lf 8855446078252865290324) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194343) (lf 891820484734795844) (lf 16175194343) (lf 16175194343))) (node (node (lf 44533509398537) (lf 783715955829489692) (lf 936856480001851440) (lf 44533509398537)) (node (lf 7583703081) (lf 7895990182247599030312) (lf 7583703081) (lf 7583703081)) (node (lf 51132995624981) (lf 738671709124853780) (lf 51132995624981) (lf 51132995624981)) (node (lf 1693419988264484920) (lf 7248609375) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 828750302433935496) (lf 123156241842248) (lf 990893080339775544) (lf 828750302433935496)) (node (lf 16711622825) (lf 9150422824656682041388) (lf 16711622825) (lf 16711622825)) (node (lf 1810525) (lf 122606553235492) (lf 1810525) (lf 1810525)) (node (lf 8658067577) (lf 882780301003620360) (lf 8658067577) (lf 8658067577))) (node (node (lf 794657) (lf 1008900880973791248) (lf 794657) (lf 794657)) (node (lf 1630403) (lf 1008906378532159542) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 114355585286192) (lf 1876163) (lf 1876163)) (node (lf 3522863) (lf 909808495837659156) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7305658333200028598407) (lf 3506545) (lf 882796793409601574) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 9297933718055750565916) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510223439) (lf 9298239996915272777818) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991730552880) (lf 107764958199876) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 14161191059) (lf 1008898686447255592) (lf 115455700910128) (lf 14161191059)) (node (lf 1089973376418857106) (lf 927833887450136616) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14295802005) (lf 882810540257738772) (lf 14295802005) (lf 14295802005)) (node (lf 16980599003) (lf 7231862342004387381256) (lf 16980599003) (lf 16980599003))) (node (node (lf 10478020867438799962132) (lf 1008922875703066708) (lf 936852083566051388) (lf 10478020867438799962132)) (node (lf 138001260109979) (lf 8855392013067104190508) (lf 138001260109979) (lf 138001260109979)) (node (lf 8389369941) (lf 1004411579695415334) (lf 8389369941) (lf 8389369941)) (node (lf 1157563659344281824) (lf 7748371182666264117268) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 125905424130181) (lf 927841584031383568) (lf 125905424130181) (lf 125905424130181)) (node (lf 98531217821732469624815622) (lf 8265096210403906191418) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 1004410480989077554) (lf 7315693605) (lf 7315693605)) (node (lf 3440961) (lf 7674611236765148987428) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 828752498369429540) (lf 1204357)) (node (lf 8486322021408760414342) (lf 136347495497744) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12101424440460528091144) (lf 1135023662652096584) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 66528037642281) (lf 1004411580903374904) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1663115) (lf 107212852920336) (lf 882798992432857130) (lf 1663115)) (node (lf 12684992683) (lf 8265096193911231774748) (lf 12684992683) (lf 12684992683)) (node (lf 131956429430990) (lf 122604673695752) (lf 131956429430990) (lf 131956429430990)) (node (lf 16980582629) (lf 945866978798223434) (lf 16980582629) (lf 16980582629))) (node (node (lf 3691175955) (lf 954870335063883822) (lf 936846586276347954) (lf 3691175955)) (node (lf 11437512781245968695334) (lf 8855419032465845207080) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 16711868629) (lf 105014366699556) (lf 16711868629) (lf 16711868629)) (node (lf 1153060609606779068) (lf 936823494652854280) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 778273) (lf 756690501989793808) (lf 936857581124190278) (lf 778273)) (node (lf 8389107741) (lf 927837185985019950) (lf 8389107741) (lf 8389107741)) (node (lf 778331) (lf 882798991828877354) (lf 778331) (lf 778331)) (node (lf 3326229) (lf 7674647256766074994708) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 3424599) (lf 891802893152731172) (lf 2483200005)) (node (lf 31338833158153) (lf 1117015860944044048) (lf 31338833158153) (lf 31338833158153)) (node (lf 7315480645) (lf 8265096221399022469198) (lf 7315480645) (lf 7315480645)) (node (lf 16846250155) (lf 891816086688284732) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140973575) (lf 117658683621392) (lf 936849882931986480) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 7600833269868454576168) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 133604958691475) (lf 1004417075240370184) (lf 133604958691475) (lf 133604958691475)) (node (lf 16712130775) (lf 990907373118521426) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237129) (lf 927843788759089210) (lf 7674737348549831868472) (lf 1237129)) (node (lf 3825655849) (lf 8264925065921484406828) (lf 3825655849) (lf 3825655849)) (node (lf 138003542139091) (lf 909817291058266148) (lf 138003542139091) (lf 138003542139091)) (node (lf 2056439) (lf 7231970428395444469768) (lf 2056439) (lf 2056439))) (node (node (lf 1237135) (lf 981877083783626768) (lf 1237135) (lf 1237135)) (node (lf 3825606689) (lf 9150548926545760272430) (lf 3825606689) (lf 3825606689)) (node (lf 17248821457) (lf 122607894986800) (lf 17248821457) (lf 17248821457)) (node (lf 3326247) (lf 846758101054357524) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3309923) (lf 936839987327270950) (lf 2617319431)) (node (lf 828755251310133384) (lf 9297915703657241051164) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 131405666967695) (lf 8265123247394833252438) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943791) (lf 1004413780731969604) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389090458612408334) (lf 774711505823563816) (lf 107759387836464) (lf 10035389090458612408334)) (node (lf 1466419) (lf 9297942731852075089960) (lf 1466419) (lf 1466419)) (node (lf 1531274456545656852) (lf 1004393986301149204) (lf 1531274456545656852) (lf 1531274456545656852)) (node (lf 16712130745) (lf 6567707497755597504520) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107389979) (lf 131954482479176) (lf 7674728343549600366652) (lf 6107389979)) (node (lf 33539064422427) (lf 963864884029227052) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332555816989) (lf 860285396503117862) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034801) (lf 891787500258377736) (lf 8658034801) (lf 8658034801))) (node (node (lf 303139) (lf 819750793317302288) (lf 303139) (lf 303139)) (node (lf 5704851525) (lf 8265096208204882935862) (lf 5704851525) (lf 5704851525)) (node (lf 1892547) (lf 120959097602096) (lf 1892547) (lf 1892547)) (node (lf 3522869) (lf 81371109064724) (lf 3522869) (lf 3522869)))) (node (node (node (lf 22541129293829) (lf 3408249) (lf 828755793683021866) (lf 22541129293829)) (node (lf 8633913990596238000266) (lf 8855220867485170778140) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62127843434569) (lf 9298276037806919712880) (lf 62127843434569) (lf 62127843434569)) (node (lf 140753663541456) (lf 909835982755938374) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14161240211) (lf 1116985077504344104) (lf 6936804531906789441586) (lf 14161240211)) (node (lf 3825623061) (lf 1080956277062434856) (lf 3825623061) (lf 3825623061)) (node (lf 14295802005) (lf 1004411578487455764) (lf 14295802005) (lf 14295802005)) (node (lf 16846250203) (lf 738665112659066888) (lf 16846250203) (lf 16846250203))) (node (node (lf 10478164998020038606868) (lf 1008923975214694486) (lf 990895279363031100) (lf 10478164998020038606868)) (node (lf 9224227824150620029082) (lf 9298167914032467279916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103322218715) (lf 936839988334166054) (lf 139103322218715) (lf 139103322218715)) (node (lf 3219847) (lf 747678905225494548) (lf 3219847) (lf 3219847))) (node (node (lf 1026915284114751620) (lf 1080963973643681808) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007486173319) (lf 9298122885732774887482) (lf 127007486173319) (lf 127007486173319)) (node (lf 15369543845) (lf 1004418177570586674) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 828752495148138532) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3440975) (lf 7674692301558441803812) (lf 1204359)) (node (lf 31338833174565) (lf 1008919572671741968) (lf 31338833174565) (lf 31338833174565)) (node (lf 99740291233317385788735498) (lf 1117010363385823304) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 108807751488355205487820840) (lf 936849883938816056) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 13624369291) (lf 107213926793232) (lf 909820590197129258) (lf 13624369291)) (node (lf 26941189349415) (lf 8265105201110486532124) (lf 26941189349415) (lf 26941189349415)) (node (lf 131956429430990) (lf 1004403881100640264) (lf 131956429430990) (lf 131956429430990)) (node (lf 1135043461781422292) (lf 111057654505546) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 1237127) (lf 1008901984982138926) (lf 7674692312553558081592) (lf 1237127)) (node (lf 101717107957911) (lf 9150593959243499175976) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040023) (lf 860288694903832612) (lf 2040023) (lf 2040023)) (node (lf 1056863) (lf 7231925392399170682888) (lf 1056863) (lf 1056863))) (node (node (lf 188431) (lf 85766739034128) (lf 936859780147445834) (lf 188431)) (node (lf 139100906021037) (lf 1080959575597318190) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827035) (lf 1004411579963850794) (lf 1827035) (lf 1827035)) (node (lf 3359007) (lf 7305739396888977145876) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 909817291662245924) (lf 10000343173)) (node (lf 57728186064937) (lf 1135043453861691408) (lf 57728186064937) (lf 57728186064937)) (node (lf 7315628113) (lf 8265123242996786741326) (lf 7315628113) (lf 7315628113)) (node (lf 7584194605) (lf 1004418178241675324) (lf 7584194605) (lf 7584194605))) (node (node (lf 11745222795) (lf 123158389325840) (lf 882808885621522480) (lf 11745222795)) (node (lf 3288719377) (lf 8264916056523206393896) (lf 3288719377) (lf 3288719377)) (node (lf 133605361344659) (lf 990896930509520904) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781975) (lf 115461539594322) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319061) (lf 1080971125435793466) (lf 8117477220718175928376) (lf 1319061)) (node (lf 66524279136297) (lf 819749695013699628) (lf 66524279136297) (lf 66524279136297)) (node (lf 120410684874907) (lf 1004418176631062564) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 8117414143935113560072) (lf 2023663) (lf 2023663))) (node (node (lf 1826959) (lf 1134999473395925008) (lf 1826959) (lf 1826959)) (node (lf 1441222253529727008) (lf 9298140893534214635566) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 942181) (lf 107758515421232) (lf 942181) (lf 942181)) (node (lf 3195179) (lf 8117450179329202356244) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10134560903) (lf 3309929) (lf 7305739406784581795878) (lf 10134560903)) (node (lf 32438747504683) (lf 774704902646890524) (lf 32438747504683) (lf 32438747504683)) (node (lf 131405532684431) (lf 8855446079352376918102) (lf 131405532684431) (lf 131405532684431)) (node (lf 8855513644349823500462) (lf 945863680263340100) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1543675923) (lf 878304193193394216) (lf 936859778536783920) (lf 1543675923)) (node (lf 63225878437907) (lf 8264961092519480180776) (lf 63225878437907) (lf 63225878437907)) (node (lf 14295916693) (lf 81370236190740) (lf 14295916693) (lf 14295916693)) (node (lf 17249018041) (lf 7305577260705321746440) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698127515) (lf 138551552344136) (lf 7674737350748855124028) (lf 14698127515)) (node (lf 11585104750433446281258) (lf 1116987273641525292) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 6241869853) (lf 1004403883113906214) (lf 6241869853) (lf 6241869853)) (node (lf 1056881) (lf 936823496263729160) (lf 1056881) (lf 1056881))) (node (node (lf 1351843) (lf 954858784151683088) (lf 1351843) (lf 1351843)) (node (lf 125357547602052) (lf 8855401025763917086774) (lf 125357547602052) (lf 125357547602052)) (node (lf 1990851) (lf 14966161456) (lf 1990851) (lf 1990851)) (node (lf 3522871) (lf 7231871364596804927524) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605864921497911300) (lf 3539321) (lf 936842186350526506) (lf 79791760605864921497911300)) (node (lf 33538393350187) (lf 837755297430192156) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843434513) (lf 12818677855) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 945864786217418822) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946329107) (lf 819749701120606252) (lf 828760195219259442) (lf 1946329107)) (node (lf 4094107685) (lf 8265069178910537269288) (lf 4094107685) (lf 4094107685)) (node (lf 12618104422856248672278) (lf 1004417076045676564) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68726792364093) (lf 6936723444023752441864) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14832345243) (lf 1117010368419266646) (lf 891820485338775620) (lf 14832345243)) (node (lf 499771) (lf 7822239238048180518958) (lf 499771) (lf 499771)) (node (lf 139103053766813) (lf 990896932522786854) (lf 139103053766813) (lf 139103053766813)) (node (lf 3350935) (lf 801722100888240148) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 927843783054671888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 9298239979323086733370) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274535) (lf 105015306682418) (lf 7047274535) (lf 7047274535)) (node (lf 3260741) (lf 936838887815643172) (lf 3260741) (lf 3260741)))))))
set_option maxRecDepth 524288 in
private def p31843 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfe61e783f887f70f3c1fd442987a210a2215c3d10855131e1e984c68a9b167c2a645498b3e15222a3c59f0a8d152e2cf854aa3a70f448e945bb8b3a16ea200c3cf08014ac61a692b0a5230f4c948527b83c649ea963c5f5248549960ef9264a437079490d51d58762475227bc04d09ed0ace10882170c0e0aca962c03907b14b0e27886a2a583175435047b990f61ee241dc84f10751f6e43d87daa57f01940e052bd8ca619ca95dc2110426004c2e481f4a573059c3d752b78e960ab40e0440180da183420052b5818602fc01643d9878a0f62959c5d700460852958c3b10d72048419652af8b2a1d842d551cf82ca473a956c383255113161e984c4a5570e4c954c56725314a9e0e3838302a605ca94dc7590ace4a6c0e4885102e61e763fb879ca533073c94c52a582ae1ba42528530a05b1bc41ba4f6f9ede40b47b584cf205d16be2ca85ae87c3010c1f052a38b42167429452a18c9e19342f1432987620484194529f82b200b294ec84910f321ec43c529b8b2a07242b385aaa4b317dc92c44c58d2203e426252998b2a1d842d5922707810dde1d78376a52f06940d7814e8f8b1fa43e241ad835a06ec0a743e3809e0f8a94ad28b252707440d7818ea523167c2d084c0a51f182c303874aa51b09941ba528b83a2053a944c3d301de1312824c6f106ed3dbe8248f6f099a3dc2824c4d309a2412290fc765243d4a1e1e984c4a50b17f402c862325070204940c85f0f0f210c3c3480582420cba3e4c8050f9149fe05c82a486f30ebc1bc527d875e1bc41bc527b8c72028413b52798e9e1c0215ac3b3056949de2f48622a4eb0ac4939c65b0cae178a938c4130bd20f62937cba1057e285a936c7510e0149ae1d786830d0e0dd2934c1db011e098a933c1df053207da400c843100149962fb804f03e9498e2fa86a0a4c3011c0f841f7808e07da92fc71524bb13a4351525b90061e5e3f48796a4b3013c05851df8c1a477a92bc10302e5495624981cd01721e02929c755077d49462ca875d092616b2004c0a300120194016524f853242fa926c7bd0f49492e91987630e9549261e785a30b421002923c08f04c1491613382690855490e0ef804b03e9490607c84c8a47f0c748ef42e5805a0494172832ca47b011c058523b812e109a8f3c5a123ce00b40ac81c0a4731fac91bc88f0f9148d64238799910e1e62919c6ed0dd6178a0f9c6310cbd02c60ef81f2815b02b400a80b0842b078410a5231812e10a28efc1e123bd437e875843721bd3d667a48f61086e3d62917c19b01ad48b6377857f0e2d11962d180c708c948ae04b842aa45316540e792250b5a489e3f9884d909e2132912c1cf0785488e02280e900594886374815706c1487e326874aa43b167c1d786fb0e95486e34880f905d9486634085e30d6a1a9290bc60300b60fba441c7a70f0b220c3c2521580b20202909c6f10e95484611d81e8a41f001c3fc5203846a09f40f45201814e05ec0c081c0a3f70da40e0486590e621928fac183014d4756361812d065946ee09d812f0381219e3288676900f194c15a47af8dde152233dc095014d0f7e1e883de8ceb19d4398867a87bf18e4050842881d7170431040e981d603a40e04001819600041ef8033200d0f7e1ef803521ad01e690187ae8003032c05c807900ee02ec0598033006200047b3800110ce47d2232c65d08c91ec61d982b28eef168c32e8468801305ec0c080a3038203a40f080a9005a05ec0c091ba800707948ea4001a3f60f7c01a80311f0a077c01a802f241e09ec14a8dbd1b8241ec00187bf0eee1ec440380010012415490090cb02f6060405183cf00da0704074802ca41f00d401780b10156062404b920da1a610e4866520b8b4611928fdc3df23f548268f281c08f6f17d48f6477f8efe1eda1efc5f7079a00bc1ef52078f6a202e421880a90cf00bc27b48138e5619bc4468805911e219a3b9c8811025001e3b988048003001c00085ff03f9481640292039102216a40cc86d10311ef644087bc8007001c001862d04c1480601a8031005e3e1486b80a9005e009404b8113219a13d48ffc43921a520ae09181c08ef31de44154009801200048fec5fd07d921763bb885ca3f700d486a51f98eee201a27bc3cd09ed47de1e685f707bd47d601a80331ff51df63be87c2902f220c3d844f78be613dc1f042af87660aba3bec77d102d47ce1e683e0a3e322043d751ef879a0f7a3e0c8730f8147b60ef81f6a3d703bc26f8112a3d3212c3c6c86d0f19479e093812b0059049609481250059479608f811d0059478e377815f0a91478605c82bf01b1477e03682168f03212c3c0878d01ad477607682ec8d531cd4398826705651a8e35485cd0d452b861a1833506822b828edc1e1054e09c28ecc66b0cce45428ebc4411eb94756076868705d9474e0ad815f085507a60eb81e8a3a307842ea82e3043147068e091d105e60bfc80451d1a2060bd480f51cf8e6a1cb41358378a37f1cd4396815d06ed24968df8925057e230a8e6c2c123970b4c4ec51c9a392199c33190c6a39343243359178a387470c8e291c79856122450a51c5890212142368a1ea387120c2438471180d470687d901305f2447a8dfc2c105a6228a8dec065237701a40e051b985820b4c4f351b780920f8a8dac04502253fa6143828d051e3fa28d9c1cf077d) (ReplayFast.packedGroup 6 0x4ad415a53b385b2429a9d8c0c705694ebe3598318a67b4cf440f53ad8e5a1cc42a593ab8362482a9d4c72f0e624e7a9d3c88b02e94e9602280a6a747099c3d841158fc21dec1b0811505ae0cb29d0c1b10a954e7610082b1055e1cfc9ce539f84020ad49cec1b7065d4e6e13292d5818e4b529ccc0110f854e5e03881f904b14e5639e8716807f00fc942802ca7274b4c965539180860f729c7c63924154bb60e792eca1bf437c867538d8b96176c352537b84d64dea9c5c83710914e264208846a70f4c9c1e053858f361fca9c1c0bb01ad49d632380bb24e94c163b39304a7031ce4988537fa63e20d442285aea6fb048c289537b85c200b29bcc26524f94dde0ac815b00594dd63c88810a6e70c9417647ff8c3201ec3ff537182ba49f2085c1590216063a9b7c72f0e6e1c5a9b5c76726d54db63aa838526294dae3788716a6d31d9491653678d761d2a9b2c41d26c7192c224468b8d161d2a9b0c64b05454d7e311935d90ba1e9a9add1d308d14d360ae934ca6b31bbc2bb8716a6af099498881b124f94d563c6884b0b514d4e05c82bf01ad4d46025814ea69f15b43a985aca4ab0b0c92a534d84ca4c449a5c73906f14d262a6921b06ed4d1e0e787610b5d20ae2d0882aa68b21cc3f6534383960b1c98a534183964c52407c80f10954cfe086810700594cf641b8500a5fb02cc0cd92fca67701241ee5339855e0ad432b8276a66f066c98a533582ea1e6442385a8a6671eb44015331a3d216ba997d2370f154cb60db814ea657148c35245338dd210742995329824a0cba993c7f30f3605d2992c0bd08954c8e0ea85baa6431bec2a6530fa61e144a98fc3e7263b1acc08d8500a63704841965319857e02e498a5317808a02a298ac3c126274bc406b42e78dea0584173837aa62309943d8530fa4360dea445c79d11154c360ab86e906c54c2e05981c0a613018410a522fa45e05d2983d2f107814c160e985850b754c0e0af854aa603191c22452ff8c1a0ffa97ec36304ba1ec297dc1c725e54be697792f78fe621342d752f5839215ac97652f38ebe0f02978c78f0fe54bbe3b083c0a5db1d841e092eba44e16b2974c76102a64b8a973c8470f3205d2972c86b0cdd4b8e0ba92350b594b86377854aa5bf191c96ec3e7089521c63fa8870a5b74a14044453182aa1b8c2528530a5b3213443752d78ca61ec296ac65d0f6149c614c92608fff0364938866e8ef31de43ff52d390e6211a968d1e901b14b3e1179004a56f1fcc952c84d255d4a363e287a2a50b017402f81c090af068c42b527581ae19b4938c79110e1491e05d80d8a48b01040f8521f8ea615b496552038cf6029c900c0bf055d47f632982b08d2303e434882eea3eb21cc3834009808a00228f0c3b3256d2256022920085cb0ec417242b383c20aca402c3b11009224e1d992749123103494245ab8eb216aa447c5972549223601a9270910f1bb490f488587664a32440c62f248d21ee1e8924490db0f1c8fe484f807a47d2421c03d0111208e2f5920284c7076c131426183b6098220fc3c9083d1fde0e591e08b5b16542d643e9878e0fa21f7c3c707dd07fe0ec81fe83fb07640fe41fb83b207ea256c3cb09590fae1e383ea87db0f1c1f643f1878e0fc2254c3cb095112c61e584b089570f2c25545338b2e14ca224c59b08911fd63fb87f48fbf1fdc3ef47d78fee1f5a3e7c7f70f9d1e463fb87908347213c0d1479b909e1e6a40dc84f10351fa642788228f1f213c3c747ad8fd21eb23c4c7e90f1100464218010905b210c416486b90da21aa410c86d1041203e436880e8f7721b43dd47d590f61f5241bc87b106d21ce44388849083221c4204831910e20c23f1c8870fc51f1e44387c690ab223c42a477b911e1dea41fc88f107d20d64478834903b223c40e47e1911e1f823ecc88f0fb1205643988148fa721cc3e948539102214a3b8c8810ee1209e44088268e572254395485991221caa42bc8930e552156446872a8b8f21542e3485390a6171a3d1c8590b8d1e8642b85c683471e8c0d1479f8f42068a3bdc79f034500463bd80108eeb1dd400847718ee20042966c6e50e0114c62cb853089fb166427e44ff8b3213fa281c5990a0514062cc85008897166c22544af879612ba965c5950b55169e2ca85a68b5316542d452b98b3e4ae2957c1cf255d40b61d7902c87c30f341f047af8b3e1eba1f1c3cd07c541261d79048a47f183491f41f783be07da930c1df24c149460e69250a44b1d8491252698c5e49a291dc3d1247549063489240a4570f44915523187a248c290bc3c7242d201e1d98806a59301248f751e38afe478a158c3b305610ade1d982b683eb077c0fa41f183be07c2234c5a308d109c60f1827084eb078c13a427383c609ca8dbc3d1236d15162cf854487bb0f341ee43db879a0f6a216c3d10859109e1e88426884b0f4421251dd83ca4772231c5a308c511862d1846088cf168c233432b87620caa197c3b1065d0cc61d8833089830f4c260437b875e0dea1bac3af06e90dce1d78372842f078410b421383c2084a10cc1e1043109de0f18276a3b702648ed42e983ca0ba2176c1e505d913261e984c889870f4c261421183c208421ffc3cf07fd144e2d08512865b0ec419646a9817e1aa2178c1e505e10bae0f282ea85df0794177427983c609e21fec3cf07f9)) (q (ReplayFast.packedGroup 6 0x3b1475787a38b6212823d0c7a1190a1e8c652942b049a0bd470647a38f46331ca15824d05ea38aa3d1c437196251d43d1862d191e50ac12682f51b1d1e8e21b8cb10f4619f433f8cb8996300ec69a945b196239d4697942b080a086c6e44cb987620ecc66c821b0422084ca15801d0ba632e42158535088232fa66cd4750076516c1d883b319b232ac6478cb9080a0a140f487ab10020f6422084cb1cb232fa66cc03b1a6a516c1d883b300c208642e485d319b207a43d487a710ca21746cd86651ba21104a278dd69b37188430f8643080a1b1c37e8e7f09ba1a7a6c5ce131b6a1014a3847a3886e00ec1e28d3503ba0ebc2e387a323f21eb46c5821b03d20bd413d82851a5e49ec6c7824d191d362ea2d83b107660844109942b00a200742e98cab196210a4202844510d934d6a2d83b1076617e42fe821900c232aa697c73d075e1d1c1d883b304f633642e9863b043200741384cd9875e0ecc13d828b050a09cc6c54c858f42516c1d883b31a5232146978d4b080a50ac03085fd0436345c10c86650baa188442d8cd9086e34d266cc3c503ba51d468a862d1d7e214a3d0c1dd28b60ebc1d883b30f42086c11d8211042634a46978d4b00a200742e985d50bf20f1420982791a2a18b421b8d350852111443691f91d7e171a3d0d45b0f4239346978e8d19b210dc73a4cd9882600eca2d94751b360a140f487ab0f4e1e1c42e8cd90cca370a66cc3b1076618842fc821900a202023d0ccd91a52352c21b8d350bfa0f1c0ee94751a2a18b472387a10cfa3afe33f8d3b07620ecc2208d4109c2396629a8097098e10ac00f85d30431391e01a840d1a230164a344883806a220a66cc5fd081a0164a2d8747037a00cc66c8e6f1a2251b43d287ab0f4e3654003878710ba51d4436807f0c4211a4330847f09363962688c3af03d20bf417c827b19de34447174d9180b251ba66cc033081a01641e38cd928de223266cc033081a01641d784cb1d7e391c44181e905fa0be413d828519b234446c84883881a01644414e478066103402c8883075e07a417e82f904f6342c6888e469d7f17f41e381dd075e0ec41d994731ac2025413d827903d218a42e985db0f4a08640038853003e0fbc33f84f9250e3afaa3ac3af07665122a39c437012a0ebc1d9827904e218e413d8dc983d21e9c6e4885d28e319943105449812e5122a37c8030f120202a36c059050a51ae44181e8a8d31e1c04054678c5a214a921c249248551962e98428a8c71754178488391060202a30cd470492389aa2fd1f90ee951761388d8ca7b709cc6c651c5a7b6471460384731425516e1d883b328b318340368218a8af174c00e8218a8ab00740545453889a0f7aa28c5fd07d1513e29a922aa89b018c1ff44f38be613ca6c2c6850d3d13ce27983da9acf21943214d61875e0ecca214d5d809e17dc8f94d5784fe0d545a84d11830e0e92669cd6719a634446ab8d609a2335746888d7f8bea499a6b8c1b90356053a6abc3af07620beca1a8d569acf36146ae8d11009613dc6b38441086e35fc6b881892897025c05454498c7209e26aed4371aae0bf466982f51ab9511e26583daa88b06248da5443812a09c2a20c05907dd50fe20285fd24ed50f60a18250a877141494454398be650c2a1bc3af076250d634382eaa867005c0fa5431808647ba6aec1451ab950be020942d8bea07d2a15c3b10766018410853c18c924f02a14c39124a5509e3728854a84b0e1408d86b305b20cd418c925328471f643f553158ebe072c1699314a6674ccc0f444bd8baa0ff425e542183c6078415844bd897a144a347c7690ce51a2e347868aa83f1abc16c8339062d50762d88498a74700b495a93a2a83717cc96454198d2a1a7493954178f620ad413482050bc54d8e35686c8907302f49b148218e5e1cfc339471d817620e441a8821108a112c38e9406a82b05a437d8548a76f1d4c9db5413a5e20f0aa08c153281f1b941b0540d873e49f2a05c6c1066150263b09407839a123c2d7431b8d66046c18d54058ada05d23f2c7db0fc9500e3f18858a803436c20390d4a7ff43d47b28233209d4ff611b9004a7f717c41ec53f9a5a61c1a9fbd3f727f2405c11990baa7f3090411d8ff6a7ef3c3c79982351dd5488e04a81e324454fd6023825aa5cf07240aa855725ce4b2a9f9c6af06354fc630a8b1ca7df04b428953ed8d5a1b329f5c0f701e607025bec63f0c7a2df2551c5690ad6154c5514a9b8ad215ac2b18a9aa7d30ebc0ae81c0a7cf05741bc5373a3a24dca9f2c201056d4e3e13a8655271d4f8e32e80c708cd4ebe08d93aea61b0e0412f930ca7c3124c616436386c64f7e3f187eca7bb025413a537187424dc2977c1cf25dd4f6e23784890902282a824c15d20914f6619a89f8a7af41249eac6870d494f4e0aa855b24ad48be0e2878f0f3648ba9a7c1c509121e049a7537982ba4de243dc65d25aa031c15a887b040608141ff8468a4eb1d740e69274a7a3046c35981a3279f1f7418c420d8186083415a53cd821204440165331839a4cc406c53cb807a029a9e4c05703fd4f1e087818ea76319749d853c5855e06dc19853c38392121c9a753c1858619b2552c5690aea2a929dfc82110954ef616c9220a7770b641b047df82361f7a9dcc0ed05d14ede96592d30e011f7e2cc86b305b20c643ef872aa76b) (ReplayFast.packedGroup 6 0x3a1a96cd2d90cd952269c89488a92b1a1ca49c0ed05dd524618e8002a91f01048f6548d8e2a162294ec05b0c060fb2948c7450e6616742d18673092d3b462619291003e17549244ea1a53a1b423cfc8370f3d39b6a368ea11da20f8421b8e6ca793137c9e4548b80c649221f0c5f309da0f8427b9489835a4a8e36e92a2a90f16842d19386a90b175417644e389c64f22a41c5db099152061608bbea8ff167c2d180a10c7210b2a3ec7150b1951ee34382eea3ef013c8fb54798b3e168c2138425002a172c8f9547790f21b42a31c2d328c54d8605e9360a8eb012c3db525ba4b60412a39c7450e6619caa36c59f0b4648eaa34c3a30e2d518e3af8647039611fc972d2e50785518696c866ea8071ba4a0193bca8bb1d7c1de52e5a5ca1fc2a2dc1cf0ec21b8c2aa83912852515e9a28700a8570a7c0fe53ef81de13229e4c5a10b3e4f229edc68525214f2607784c29a37188468d807ea70f018c1fd536d8ea61c1a99bc575091607143a8839705a64cdc9c353518df605a41bc52ff83c2077c12952bb80da4bfa946c5950aca16ac909d29d0d9947ae3b292129d9b0d241974ec5848251c275fc05b03f93aee39f86709d5f1bbc2a24e8d8baa085a744c639085539fe0a58e758272070272cc58902be1642726c5890b22391e0af854c9c6b00340404e2f8bfa103402c83ec9c430c7410b4e198bfe4f22709c8170ee9383618e82ec9bf3027c05083789a771b0c9f74d298b96172422683fd1a0700742144cef84d605941b947d383fa0b543e987b299d301140898025015d338610e81e8835706aca1b8cef19c20be46744ce199c20c146f24cef835633bca1b8d029a4b1d6c685c3bf05be1b32681cd251a7634a46858d0299df06aca1b8deb05fa33ba6e4c0250155363e36e925e9a1711046854d41838e4e1a69dcd0b05fa380a694c2fd088237e2692c3af031a1c541d44ce985fa33a268dc2c303f9345636e86a4999b1b7435142df8fea21fa0d5d4371a360b7c0d58ccd05f634920d5d4371a5206ac0a28d1e96ff1d6c1e142df9a520ebc5bf83a9031a0b7a5bfc71505bd06ae1d78b7f1b1e06ac68a8d3b09a233340c383a89a2b06ac6c783af1a2a0ea40c68d409b1f06ac6e48d3b1b1e34562698ccd008a34526e4c4cd1b1f1c546a04d178b96176c34f4d15830e47aa5bfcd1b1b1e3334058830f075e0ec41d982f31a4a061c1d483a5052e345468b829f16fe0d0c34c8b869b87072c9b64d8f85ee346a6c5c2951ac1352e8f881fc9a6b00740554cd3802e00940544c9b882a17f402c862100fe11fc1f648838bfa220a647c07f25021882441c4090f4319ac31044e58bfa18821f7c685250d0b7e6a084411a9507762039214835734941da8d168163506c669945b07620ecc3d08dc31b9202c4655827b0356362c10d82491c1a326c7098d35078a323c2fe80591bc20774441800707de13e416f86290ba6176c42982190cfe007c71084dd250d0b7ea2d8e131936016400383ef09f207747068035078a0ec41d982df011600743b8821901ce175471084e501c6339216fce13000e0fb422287bd03ba0ebc1d982791c5e10a46c788531c32023c93482df0ee1220e42d88829c5f0ebc1d982791c26363c1f6862f088a10a470c4df18c5e4a3493441ab83c20ec41d981ab2575330e121803528dd06ae6e18cab1a6a06ac64c829905e632820d5ccab1a6a516c0d58df10532330a6ebc3af0762281416c89f699870bcc71a41ab9bae37246e180b1195607b46618299035506e635286c724ed06ae01a945b191e086c71783d9099606ac363889083570ccc0dc873d0e6a06ac1d883b30d4a1a8c0a785d50e2e08640c494549c5f00d46c84e2b806a2242688cd1110bd375e6558d351bd60a641798e2e9b1707841d883b32575330e1d883b3002607ac1084cab8bea07da647c405082632aa441ce2b1c2617f46c540b1910617d46e180b1049247b40dc81ab26a102c61d883b30422004c05848839d9a37247348dd71b52076ca2d8e891b86330c2038059078a0ec41d9862d191e391c10d82110426220c00e85d30bf237fc21b8e9d085210ac22283ed23f2171c33f84411d7614d47624c8f9cd2516c7448dc31986101c02c81e707620ecc3c18007086e3a7414c8c8f1c8a084ca308d3505e637fa723d45b1d12370c661840700b200d40404dd7a8ea3a7421b8ecc9ba30ebc1d883b304e6515c1384dc99b9239a42f68ecc9b93179c2f48e6e9b87092ca1547a1a8361e846e185eb0bd234a26e1ce690be2351a3d0d41b0f42334a6cdc2bf155d33662d8849c998f14d42604cbf8bb61a8265cc68509cb03bc272928691070ebc1d883b30422084c00f94628f431e8465c8cc728b60ebc1d883b3197e336469a8d1b1c0600ec6cd85d31106084410d8dc303d209ec14293da9b87086c2fe87a710ba18843328db29107366c2e9803b075e0ecc00e806104f232646c6823b11060a140f44d9b80760ebc1d883b30426086410d801d00c2326444181e904f60a14a2e4d35875e0ec41d982eb05d21754697c01f043132fe1d783b1197d33661d783b119b1331e1d783b1198e3366a1a8dea998f516c1d783b1080a32fea1a8df099730ebc1d894351bfd1e863d08c85990a39a2658c09504f132960c6829a991f174c2fc9231088a0fb2642cecd0e8e1cd43398441087a))) (q (q (ReplayFast.packedGroup 6 0x511a041c0312429015602a852b010617a43cf804f0bca47cc04185e90bf5020e04184ed0795020e04185a30b420f8c200879f078a0f2c26581bf195e22343fd885d0826014c7628d5487c71e7c1e283cb099606fc657888d0ff6217420983e28797015429584e307963574921879e879701542958d5d0f3e0f140df8caf111a1fec42e841307960f8e02980831d8a371a1e5c0550a56138c0df8caf0e92385c1e585f507c62e34009804f24921e7c2ea888d0ff6217441186a4971b015429584e30bea0f8c3a48e17079606fc65791f30f3e22343fd885d10461a942ea8df0904706fc657841300a61b1c36e9277048637621f1c7491c2e13441f1879e8e9316842cf8ed08a5716842d192b6856700cc2f58ec5051621843d69210810716842d18e9080ab015427584f1028a1d246ec405581060bf402a40838606376434386dd0b42168c18282b30a56100404145fb89da1e7a295c6870bd606fc65780531aaa17ec6c48ec526ba14aa041c2b3037e32bc0198d6f1b8e020c18e85d305d62e341a983651cf2367c411827d0ffb4934934479f8b42168c7284749808a0bfc17a82b300aa184e0c3861181da044a2fdc59d0b42104c29484ed1ad514ae6b781bf195e00cc908827b050a354c04a836504ee0bbc2e9801f249112b618e8350856716842d18d64837f521c0df92911cf906fea4381bf1c7235bc2578d3305660c1427542b385f20bfc02a94911bb106fea438dc70cd61ccc23587450cf235bc25685d30b3e12bc6998235037e13ac9e4947d171a385c7438e790a562c5c104824d0006376417a8054837f521c6b784af1a66018425685d50e9206fc17e830300aa376418e824d05d60d94159452d830e4e92256d48b1ade12b42578d32895b12b402a86111bb2522c6b7852d05fe13ac6878e38895b522c6b7806103761d0416b814d1bb20cb410b824b05ea34ca029c5f90bfe17f40298caf291617ec275861300aa12b40a28dd88c2717e42ff85fd00a632bca4585fb09d618446ec84f11be51846a458ec28bf717fc2fe8053195e17e46b7852d095e369a296c2fd060601547418dd8895f092ca1744ad85ea0bdc92040838e8a06fc6b78e39063a0bb4175801f06ca1ec410c40558b42168c71540538bfe17f402a84dd1c2e13a4a4b85c309964fbc0a28cd701ca36c4a4e8413006a16f41ec87f9104e12bc29684ad10061e243cb86dd0bf616742c9810502d6014c30994a080ab17f42ff93ef028a335c36e8db1293a104c01a85fb0b7a170c2e0859327b61a8c70b86fd09a203941ec87f910061ff441387970f12219425684af020a0554029821b047618446d385f5247a09ec32194aa80a7020c04081c500aa014c3cf8500a7df17f42ff81bb0b421d042d18dd927de138c2758da709e20bd46f98401065e356e0018d5aa7df01c40d64db18bfa17fc2fc8df11b62376427685f31be60c0c1f18da69be717f427184eb1b4e0bd417f8df319fe38e26d8cdb10bf237c42fe85ff09da1b742f986a50d0e37cc17e8da71ade4b0e1249264a48713449ed8e16a483138c6d34ec39ade3a0e12680611c41359671c84011ac939760c4858a9c5737cc2008d5a9c2f16842d18d7d08023a0a0d6c0fd035937de12d82169be316842d183f8995f16842d18caf080232326ecc5a10b46385c2008d5e9b9b47c43c14dbb844608ec6464db1828a13aa6d3c5a10b46528a6c9c1db04fe0a7c4404d0f81da061c27891b49a0f4f2427881451c460bd417f8df71c7e33fe0768cfb830e46d2679c2350476325a65bccb705ea0bfc6f44cb79c160be46f14c6f8f122032275c4eb1a1d2ef618e82ea8f4317ac11a87a089d7167c2d184eb08664a4467f4b8d8b3e168c21244eba47633ea271c4eb09c6343c2798cf30b46167c91d843719f513ae27181890b3a167c2c584eb09c515560ed85e728cd138e39d873309c635fc38b44e39a0e39b43a2873b037e1ccc2ce81b50b3e138c65b8c6f28ea0a5433987b106f217d4a4a9243177a3b2c6c48ddf1c9636c4703829f06aa2e342aa8b8e977b06d439d8379037e1d143d88bbd1bb237f47218da71b0219941aa829f17212ef60df87450f6216742cf86ff1b7635946c9829f0cca2ef42aa8bc0996f050c65b8259258d32de96187450e664b1c339824b043617d42d185a10802012c736859d0d8e13c48f984972386397465b8e7d0bd238aa637c299030e0eb2271cd071cda1d1439d8733036a19cca3a8dcd18de138c7658299052a1994721837906fe2ffa637c745037e167c63782950f625202271cdcd04f616842cf94af0cca52ac14c829528da392c6d88ea51d86076c1e483d32482138c9f78e071ce619f41aa85e91be152be2ce94ae9b9b167c2d18ddf1bb210e491d8dcca95f154c6394ec39d4a14ac7614d079a0e343c2cf85a3247610e467d54ad89ba4f6aa55c5a10b4617fc2fe8e90a9530c7410854a78bfe015c11781fca42317ac90854a58bd607a2748ce9108023622a3ec18b0b3a167c27a947c9987104c66154a38bfe17f495bcd13080234ca67bc1cf0ec24adc1e14cd78b42168c2ff85fd19ae100467b54a19522155c616549f8bd2104c11d8622a66311f405d9330a93b16842d185ff0bfa39466b584011ca1526e11a8dc0a7df16842cf93eea93316742d186210cc21272a4bc5a10b4617fc2fe8d810802) (ReplayFast.packedGroup 6 0x36ee1c88b7a9b3f172c2e48d9e9b6f012c0f84b4f8b96172477c8061261238841548d99201a3fcc1aa8b4d0c2e2d3a6d3c5cb0b923be40308e211b320b3c6d34db185524f726d3cb7b070a2d3268dc0570ff2200c3fd91f10f12217468d4d9f8552085400e82749b331ce41ba83770552364604e82749b130aa413942f18b9a172418e8e21003e0bc26c0c15901f535f66be828d04fe42826bed1710502423a004c1e1001135e6a1093a29aeb49cca0b4d6f8b324f42172c5df05c91cce0e587329ad71d3c9464d658bce3b1238ec4790e39357e03493729ab711fc93a4d55839250126a9c1cb26310f860e683e0835b17a40d64d4f875e47aa6a2c0bd26c914ce1ce934c82af055c299482383964d4a2adc47725bd14c62ad85308b5716542d541298252208a19bc393066d34fe01992109a6708bc70c4d2d82423b3268cc38b2821345626f943a9a270e7c9bc488d878a2232440c1db1101343e3b091b29a0f167c8f14cff8812103c81348d785720af446b4cf3874e335e1d6815d06f5332e9fb8231047e3bda65ec03d015532be29a842a995303a40894c898afa322264fc6af0631326e1ce8c9784ca4d42646c09501221ec2644c4b3188d31863ae863d27f24f0a626c025002e06140544c4782be152225ec06b07f5049e00f812709792f36318842c971b18141fe488380ce0702429c481090a120c51a4823840e0cba3cfc0710bea4fdc3a4c23d04864ff2399c2bf077648e493f462b8f3e18ac3a4840d0e6518ae3cf862b1e9210247a6479f90461d243cf8732904718ac7a2479f8e9210548bd47338e6646323a4c4110e911e06202840f20691dc62ff81fc8e93104c20391968e671054205917e8c5718ac7af84051ea118ae20784031ea918760588223043e389a2fdc5fb088210dc8b345fba2b210e48aa45558b2a166463044ad8c7202842bf842a888f19542f143e1858602e4249878124a10f1e3b09228866f0b2497d42b3812a09da0ebc2c905a6273a0dfc75927d906b620292c480ab1a1c7064053837e0f8473981bf035a0f8469685eb03ae52b47308447066e01541e380530566039401b84ad03d21e942aa8d9928da395c047877100b217ec6544555806e52b473084ad03d21e940eb947f1cae18ac429867d0cfe37bc2aa83051c6515561b282eb063a0c0c70842b380a613ac0a18ca9081a0acc6e044ad851637020d6c4e3035a0cda223c1bf066e111c25684af195209046e044ad84364992223c1bf088e155407e84ad293634b22aac4eb028a1d22256c4ed2911111e11c82431a5a50e464441bf80aa52b422384ad037e00e42aa8dd5080a17a41ec87fb10ba014c2ce85a3047e18844418661092e3aa22aac055088e12b401c81bf295a388c2aa861d029a32f230ec4050bd20f643fd885d10061e243fc800700a6090464d94991d511556a568dd4895b138c27593c91a0e34fa223c4470aaa12b4275814509e2353c71682f505fe381c67f8e4a895b155422384ad0c3a353a256c055080a014c2f48039037e0f643fd885d0c461b1c19b8d4f06060bf46c88e2d1c0e12b4665461d846a377a2aac44700aa10142f4833709c606fc01c83d910061e2402385f5095e07d410d92151995129e2fa8554888f0cdc223852b094d155612481f4894f111c0a284eb0072015420285e9037e0f64401879701ca129c1be81050e8a1ccc3398039080a17a41ec87fb10ba200c3c4861d0cca34640a68cf30aa91876029859d0b3e18746158c250eb24b9a253c14509d600e402a84050bd206fc1ec87fb10ba200c3c486dd094e015420285e9066e014c18e84ad06a2086c31092150cca325a253c4a71a3a0c146f444a785fa0bec6934447866e111c3a48239048608fc2534749866e36dc1208235193e12bc69146139872313c23e8a28894f34642578c96888f015420285e9066e014c22384e3008e06fc01c83d910061fec3c4885d0c42199490a8c9700c2092c044444780aa10142f48053094e111c275803907b21fec42e86210cca34641818db6888f13c43098441088d184e20285e900760f6440187890f5a07a414581430aab485464b44a7899606fc26684eb008a111c2538e2505ea0bfc6fe86131c85129e022947d0312184465b4447808a348c6a2947d0312349c08982f301da347219bc33709c613ac68981bb0e8205146af832f05ea356a19bc055037e111c6b585e9080a1d241ec88030f121e7c2aa867d066e1b1c35285f51a260c0c6af814d191a36ec90a4337888e35ac2f481bf00aa10142aa879f0e920f643fd885d295a35f42d0859f287e0cdc62384a718990cde0dd87410dba357c1978337179915560df8055088e35ac20287490bd20f643fc85551aea10dc6c4479f8f3e13a46c0455580aa0f1c029947f1aa615546c4479f888e35ac2cf85a3086a48ec6ba4447a522111c2738d811af210c4a368d74888f06fc02a85a3252235e420494791aea111c6014749807200ec2718d12895b093425645fb860650e40a68e108bcb0994a0641bf80aa06fc2f2830506061d24708814d0bf51d2626593db09a6134475c8e3f1b1e388a2fdc4cb27b600dc2f58e61195238cc267823b1122399c363925e8bcb179426593db1a7e06b46be452b8bea14aa2f2c1bf09a234b46b581ad8bea12bc0d6852b84920f8e02381f4879717d468a41bf8be6)) (q (ReplayFast.packedGroup 6 0x24c94f93ca9fc707342d78ebfa3d2034a674c6031d7d1cce81e830302861cca5b9cd7d03de079c7f189d1057e2ce412d89d116ba197424d865d16ce11e41a78b7906922d1c2e68b7304aa33a45a682eb1bf20b648814fe39bfa197424d8d7d03de079c12a8e871bfa19741018b8d0be618aa766c2d313853a4607a8ecc8323071c1cb925282f33a44771417782ee06440bc4fd7806e07a2761c51d13953a4617e8f249b3f040c94d4d7d9afa367c7484db187fa030c15741ef83de3f9c76190351fc638cc32e849b1c66094c1548fd700c219742e585c91b6239e41fe84091fd93f8e1258e33007a3f8c01e8b4f055d410611f82251fc940f68ec91490cca451a719c2c91c6540e681c8f3304523bf281cc241044e418a81acd7d03dd40be8278ef9082640ca814c4e707b93fb67f68281207139e61648e789fe3025c0554d7d859235f27f3c14d1d853f8e05f80aa9fc305a41bd4fdd8c8230ca6f8cdf1208240cc21a904c9faf3f5c8274ee780da0852768cee504523bda761c5f503de0b247688ec31c6539867738e6105023fc42068fec9faf0a047f84e43815602fc72140798bfe529c03c86209dcf3be41408ee69b6336c47a84f55858e28842378a349ea3411c1408fee9da30b247198d7d1da239e27a2c2c708da2882768c65d04aa080c1548b8d1cc20a047f88fef082a3b9a733c1b11cce0aba3ebc06b0a1a0ffa395c7d70e553b361b382ee9cf30b1c50a4e33858e0ae44f24d7d858e0b144dd479f8cca463a399c7330cd6199c7eb47339fa619947e8469b893618aa0f7c1ef0bea39e43998b5d06fa1e7c748869b16f21d6c038825313a20afc0e58b390cba08045b38b4708f20cf41df87f30f1e38ca34dc2530be61a6c6be8b6f07ae40423cfc25b15821e7c6654ec58e9e1b32399c14d0e6539d61b283308e6707bc1be85f51cf23b14199864504aa07e41a78b7916e62ce439989d096e70d245a3825503f20ccc3a387390e8a0ab41548b730386071c535817d1ce92dce357875b06fa0efc3f787f30fb61e6c18b941f05ae2d341bd815d02d20eb45358b7327a61a745b74ec59cf23a4656082cd13a139f6293849696930d0c19a8b489cf317d47488e791bfa197473e83430a4e3862405c7b51016485a761c65d09353ae631e8b609d073ae43338e829d73413c33590469d2317d47484ea988a601b41fe4ea1812605f40574e919bfa19747488e87209e185436e8e189d23199c332849b208939868278e611df13a1e16989c49cfb470c24f8e7d1d0719948224e7da386127c8234e79a032199480b480f901e16ba739c0311ddd399e1b4809d2671398620690389caf1d6470b4e51877e51dc3f74e4b8fea0efa721c095055d38fe1f385009c73073c7114e338176034a715c5870159389e20684132301389695792271a1d388e3b092f71a1d01fe940807e9c330b4c4e94dfd85820b4c4e04bbd831a02b2264d3eb099107be0f78dfd1779385e75085ae9c0f08046964dfd8bea408c1468e170bea408c2f990310e721cc41c88b7b0e2e37e46fe838f14d612b47034e178bea17cc81885cb0cce41146ef8e07886e40fa6f9c6af0da137c66f8902f087240a26f8c437088240f26f7c47d16cd367e16982cf1351366616989d4977b07bc2fa904e957b21e443441ef8b9607bc5de86651b320a3414085f5201e3fac04a823f04ea0aa41298abc98ef190463b4d998cca172c2fa8d99201e367c1298df91b6237f26cfc5f51b32403c56082291fb6367c6fe8df89b3317d411f8ac104a635f619a8b470402355e4e882bf16712ef60f785f5204a0ed480c4b5195822b0c30a8ab485e30e441bf8b5083df172c1788bbd1aae0a3414081ef1b323faa0f7cbbd05e2355c39c85f7049207bc6f88281051a172c6f9843d1afa37bc21b82b3211937ce159908a9aaf19942fa8d571be537f639c93e7071e29aa6f9c5cb0be637e480d8437087a40746ef901e977b0bc42e58bbd0bea409413f8ff31b33025413a82a91b1332f412a4d7d856635f25dec2f10bea2ef46abcce904aa00f46f94ce98b9a172c2e487391b320c74176801f02c208641548378977b17d481285cb0e721cc46fc866b208e2ef412a8ce90f461c5a674d025197a0acc0128ff328f6355c8064bbda04a17342e587390e6236247f98bbd201a355c38b869d05f63dd40c48ce89aaf0e446ab4df986fe2d326f9c7391be32d3c6e34def8b961724227927b0cbe48042144dd981e20bb26e3c37927ce05940574b4f812a02aa178d26105e2199455e822904822d3c14682811fba367c7f54b4f8b9617245a785f31b8e10f42198fdf1dde37648144dc78be6172c1bf8b4d1b8e3f7c7f184371be23f825a7c14d1dd92af62e58ac1051a0a042f9901b1fd610dc21e82b3203a37c480f42f1a4c20bc4812822904823f9c6cf8ff304fe2d3a178cabd05e1370601a841300ae529c6e6807e957b49841c6902485e3498481285cb0e721cc46f7871705e20dfc5598abd1b8137c639c844f1bf210a255ec09504ea197455b83df2082107455e857f015937067f38ff306f20a7c0d882af155d0bc681285cd0b961ce46cf8ff31b820bc45598355201937be9308dd52049377e22792309bb34c2432e92309bab0e445624da780c60ff25a7cda70d2e2d3a6e3c5cd0b961ce46cf8dc19b320de418e80f505d9) (q (ReplayFast.packedGroup 6 0x2caa466cb45089207bc59883430eb22334a478a5b0d5e1b3443e884d0ac64aba466c64f0c9a1cfc0908349065a485ca4788cd16c71a1c2f14b3183ae0d0c598948f057a2962598ca41155e159c1c793ee8893075c5b6864d0ca21ce432281cf16622d8c05e875906865274a50846f0b5e211440e844908364bac5b554a1a8f241345aa549d94c6526e2b58fe6968b37bc0f78b7916ea2dbca478a6b16f22dbc1a19393168a2dea9c9c5652725523e2b38fe786863f9a9ebc1c7072e494c420c2df1d891ba6129948f04b1197e2ea85db0cbd055e2cd81570dd2210259dc64f0c9a075c0f78b3b27ae0afc47d53d78c9e19340eb81ef16764a846fcc2bf11f92dae5b1841d16d52cf659882bf1391222e59e89d482e705cc4459278968b2dbc2b18e2506fa37e40ae93d6897312e46834b4196522d045a2949988de3512a4bc38f06fe2972a48c2bd156536468268b6085c70b8c1ba8d9106ed24063288b6491ff240447f92a0a917193439c815d27ce0ddc0f1827505c600a495053db8ae64f6a743c74f1d0d519e10c82589d0f072474353398c7a4ce29fec153070e495a90bc1e103ca0caa766c63327b93a1e1cd856d10b34ff49654841908221626f7c66103ae37f2223c659088d2d9e0e78761067a2ce62d793c91091075e32981d713a22ce40eb94810cba194c5b380bb0c8a1cfc703851d168e2d745b8847924852ce6a4081d71672194c32e8b751bde2d9c4e880bb0c8a1cfc703851f168e519c5ae4b398cba194c5ba8def13a22de40e687590b5e212443c873f1c0e2d1c19e86af0d99075e59c852703ad2ce60eb94810cba1cfc7438e191c0e3b3435787570c2a2ce41a18df310fa20ec1698ec31c7f046c71f41d7a42e075aa44c33522fd485e0f7865b0cae522c32e8e87053a485ca40873f05a6073c8cd8849106e5244a4b851f2911525e100834b0d0e0caaa48c29d1d0e485c0e7919b109221e43ae94810e7e386430a92291c0e3b32a45c2d3167552264e389c3263e272aa40c6531af9519e9218b70a6f340dc2039030a63311e405d9242a04f185430d8ac08e3707e418d46cf8da61c6c3674ccb8e2a1a8a59dc89f113a178a59bc6ad0da12cd6665823d27ed270615c943a83df2704235867503dd27060f7865313820ae41638d9b28ce4c64a1d865113ba172428e852307f227844ef83e707ae17d43299489204d2cbe59b8abe938317d44e049cd93a60afc59d49c18b9207bc328865328ce42846cd91810cea4de439c86450e7e147429185b129122cbc4e089c71396272405e83e724860f5c8be89c30ab215c41a4931b139a52044cc4b2f83de194432987390c8a1cfc15f8b2f16662cc405d83e724860f5c8be8b290ab215c41a4931b166a520452c5489a7220f7412d825500264b7e1a48218a3032cb415f89c4a1434b7c4e74f51a1423d42813d02705164602a40c4c5188d51fe1a09428a59b0e14966533d8b4a4cf2a3cc37d07220bc41c78a6f27ba4f9aa3bc0c903814db63ac856326d9519e2d281ef288f194495b543b858e276aa0bc6750ca2169424c54118206135259fc6d30d9a1abc59f861b156150164e3847513894ff6424884710f221cc366872124f14fe604c8274a7df0af47128abea1430a2c85052438236490a9edc701111605ca9e8c41d22c94286850827d208d4f2643c93eca7871b941af524387ce1acc92153a3858a0ae456453938722389259bc2bd166d4d969b28ab4a6e708d410e8f0096cb4dcc240846d16c944de8a39137080a44b29bccea91b4e09529b9cb5b08de2d4a9b6d2130b4d4d9615e8b2ca6a74d4c99ec2bd26794d4e55f934d88de2ada99ecb2f08de2cda113c241044e08cc7f253398ade0f5c22153198572278a975c57f26054b9e15f8b2e967b0afc59e52df857e2cda962c65109314ade24c8674a53f1d642d743158fb20c5294dc025003e032218ac7e1062a0a7c1af4b599a8a2d626cdcd9b25360b1415e89c0a537366c4d482b91355366e16682c71b3504b60968330a523153426c8590a51b08cc7b95281a7264db293ac11b09fd49a610082529bdf37bc4e8525fa46a4b2a928c7591645493620190309017202c67452498ea615949655243a67a112a920c781208948e62b683971c4948a619e8df29bfb38cc6fe5217890e2cdc5ad865d08ee2d923c0c781205548462938b78a41340c41198f4ca3d747ac12082351de548063c28774a3eb152c2a28163250d47ae82282331ebd478e1c68e38a3b31d849758d0ea3670f9c3568500a3371d742d7517f871e38e28b3c19f0895423e7198dfd1aad4236209840d204d422e779902b082641120f7c5d103dd399e73381c0a09b11d471c436b86d6070281ac0f503813fb68fa87ec9fcf0e3c7124f658c060fc27a2c85b23e233a26b3c2551a9705341294b739a961e9259cc2d3138d213e7b29195080e466a3d4c3a10e2d1cce6b387a883df1ccc719865d0936173c0f78d7d0e662dcc59c8e3305120a2c13e80851fce197473c8f45109d2ce613e828b03ce38cc32e849b1c66197473c8f4516712dce1648732909f00f43a3874522e2428404a82ab109e482259cd0a105520952399c64516e601c439989d116ba0afc0e58b390cba2d9c05d847901a61e2c3c6881d1096112c1f38b710a3a50245ba473396e607bc6fe865d029a126c3994fe7807a) (ReplayFast.packedGroup 6 0x5640e080c908be214c2d284a117820d0c0e78e23226e0df4814818ea91f029497f80a323ca1d1c3a2948ea70b4e141a1949ca70b1694a5681cf293a1d642d788510fea4e14a4e8df30b4a2f042508615228d37cea4e8333069237cca0292138d5e07343ac8489242616baa51c1cd294537ce6f985a5295b214c5e04df3a93a52b4398834913ae1abc19987391be6073c711936d06fa0e445148a3d0b0e1c5a6f9c7591be621f442681cf233537ce1a489d7066637caa56d49d039e0d244eb83330eb216bc42894ad0fea4e12a56c84910f237ce6f98615178152ae12d825300c22772a02c2d32809528e5558e22a91f523c9458259003e002281ac73f02524c6c064903500594afe3268ddf0e721cc495f54a184b6094c0428218a57f0a640f581ed0e2e02a49508093294142763a38745213a4afc10c54a18d2a1a142a6858aa93b505c5e34ebf9d7e16b25e5c2bf179552460649034a91f028c99f928aa7b30b044cd4bb986864f625c4cb8917522e8c98c8bb89ecb016c7b249f7853e202a4ebc9d713ed385e0e68e16a9170c147de5481839a1abc70bc759091e385aa3cc391071e269aa34c02901512e063578b80a8ab0afc488543b85822302a02c2bf1709275e16089d6a7df0fd4037534d93d20b0451e4b9f85a62e7a8dcc3971ca12f068dc8a14976b2ed49f789e0946b2f0451a4bb5857e2ed25e0c2d317812ed61698bb4946b4d3451a53ef858228aa9e2c2bf17852f0615f8bc0a3730b044ed4bc7a78a46e415f8bc6a78b46e451d538591b226929b2c1cf0b5d29e69a982bf14f14d4e1c789a2a69b0b044f1513da43644f299ec019004e02a28c0c73f05ca0cb48c092a0a5cf2e7415f8a12a5c7004ca2a526399a60bba5cfc2bf173d497e20284e4a06b1d1c3a280f12069490e39c87310b0a51a28fdc75f077d203e127824b065d10664078418a3331d6c1df518180560bba8b3d1710cca45ba25ac4b50a99459634382ec9ca31d6c72844b58a9612d42c8513d8e720a5c1bb904ca14717f46b2509d80d227725efc6ad0d5e2f7a826c63304f13d5630283f89e173f247e984371f790b9609482e482af1ab40ab4a8786fe0e3c1c88a869d530d0c5e94e678eb61d7c6184e6181da46d2725c7ef10f21b3a71fd17122ae10dc8b24dfd886e44f26f7c1c7071e23649c2816e9b230e3c1c88aac9507071c1c7932711b129ee1c7837f14f5271e1bf838f1505047e08f8139138d29c61c7837f14e1355e1c7837f15092aae55582c114f30e3c1c88a7895570e3c1c88aaa96d31d1c39c87450e622da24eec7470e721d1439889dc9aab18c42144b6ba332101c8c94b6984b609541a489dc938f271ca334b678d0e498a5b1c7470e8a2d16049809103812cf6244846f136120d641a948116792d0e3a3874505520aac73348ff8e8e1d1447f93f923f50d9e07a836705d12d0603383fc967b20d46cd4b3b8d5a0f9c8b3850096670b649d748fb9cc209f414590a3213a1034785488b813a070241ac835037e0b241638a3b0e7e38cc70389f70cba222c73c86af067a1d6c51086450a3a0e34515846d1079222e0df88351c661cfc703865d058e0b2451d89f7067a0b2444588fa907b490c71f81951c9620f24eed28f0431271e3038258906b06fc0f7873f0ca6193c3268b3b138e20d41a48121242e0cb415c8b3d16c520d628e86531382194416382b916661d6c4eb89dd13c21abc71f883510ea4fb259dc6530ca206fc4e382b9167650ec16389dd071a0d0c8264b3d858e228a59dc2c713c52cce163833d13ad2cc61778330965f18c491849cd83620dea4e3c2b9058e279a3f2c7e506b905ce371856102aa05ca42cc75910b1270e2b592e2920315b492f8d5491ff18cc13948fd8cc237f247dc2c7146919ee023867a919b0a047f5488b9eaa478a0ebc1e303c207949e241bf83ae06fc29390a1037e14940eb88cd0d0e1a4c958888b167a4e4c19a89c291af0e3c9e948cd9676233225cc52716e911263028ea885c711d41f384b90b5d06fe0eb89cd037e148c4668651037e146439f82e303ae42848c088d726a6112225cd3bf264911260eb84b90891235e247940489732d9c4e1444993960afc59942e3919a19440eb8b2f0972235c171844891af14640df44b9a67a4d32224c1d711ae2d9c25c42e3837e146439f81d70c9e0b8c0a6930910090b8e0eb81ef037e194432783f926ca23ec327864d03ae07bc224834305c523ee964862a85c7193439c846b1c720df4171869505e1235e55d82bd166502f605e8475248506fe0eb89cd03ae06fc46691810ca2147446b834311f5235e46688d7037e075c32891810a3a23f439f8b6b263523f6199834911f71d6c4e186af0d9a21f441d88fb25ce0afc71f8b3291f7271c71f89ca91b3071c1c783be91af075c6cd48cd9bde075c6ab41bf837e075c4e644b996520af455844498892178c46b88fa889323f415e88d8837f075c850834316622d1422488cd0eb219440eb81ef039e4e4c9f78b69120216bc424884510f2207436681bf0d5e23fc5a184b91681270e59482bf13852da6328864d03ae1ce45b494791b214fbe5a2873f26a704841a4832d16d71a1c59d4b3f839a11f42d74b31968a23343ac865103ae0d0c59881cf26a616bc4248879167d2cc61a181d70ca207bc0e793531c460df41bf948b2922))))) (q (q (q (ReplayFast.packedGroup 6 0x18d421252f98e721cb43394b938eae12345c952f799620a6a975c75b16c7073c5b152e982420cc2736d36110721fa43e6405380a639b28c0c7690cf144de52182c114a53f167de84051f892ede89b8bb72266100c89d4d5f81e2357a81dc5f120751aee3259324824f1aec09350598dde4baa773c60d1dcd377e3188ddea0930e8482447ff89221ffa5e9d0bb21621014859421fa0b2087c802433ba3020d1c19d8bd2a5b3114c5c64985844641423dcc4332255091e12387b90fdd25d64be8985094a25d2969caf7090e2bd2967c063171949e6201840f22c53106241848108da3102909c60508b2369a600c607042516a63ae85a8844f089c600518195f20cf456d4f0f9e1e42ec1179050a27b0f1c57a4fe59e3a08ec8034f0194a20e4c55f466d8cda4bca56fcadf067a2c7a438d0bb2162104c787466d90e219b2768c1e303be0a6a113c22726e63b42772cfe51dfa3bdc772822d1dd53bf677e8239043e3c0277ecefd1e653f9689e8243045608dc7f2513da08e3f6c1179016a08f08ec11090629eb73d64217843d1eb540ee2f685e9209d3e262f585ef0be2465278dd047086e40ea77ec2231df937061178dc098033e2478d8c011dd13e267c492cf1fb13e2611d822120b13c5678d82391dd13bee7c48f8f086a3e12600c23b04463bea205cc01219e102c7894c019802102c2018f149803300478b440b88161044865511da1d60a1483f50db83924cd2841d0831e2e43a420990cea107420c20784151e25420e78d841121a940d67f68f1b1e2a10147894feda802103420990ca9fd34df42944bb987062ee27f1c4810906261a728d12d1e5e104c8a34e239f8210447714df39be63d0479b840f1e7937ce6f984150826455a6f9d15b082245ba0f9c45903e5350601b8edc9803101c86c4bc9a16242cc2038f0e85070a0c5e44bcb886610f48664b8197962e0486a840321b52f2e86790d9080a43a2141cfe921060a0c8034bc9a0f243241428ff8977f07249744bbb98620cf45e84bb982a635025dbd137081e10248944ba98eb6392c1e14ba78e8e1d145cad3eb09852a163568e50946728cc535838115092e4e8cd861528c12e2630a866e970f1d7c1e143178d5e0c5a336c75f0cd92e06204840f21952d8e97b92248b534b642d44b39839e29e63b092f8947f1e6c0b74a3387260e0c5a64a318d5a13f2516c26502ba0e741bc4a1f84ca0e7c14d4a0786fe300225ac1630969280615f8ba328d22e6a4ffc1eb010e096a0ffc39103fe23624fdc4e71ab927e6235867493d70e8c9164841908250a218ac7eb0fc227ac18a49f38eb22ce24f8c4570191234624488d093df327c4f5c19906c1275e1698bc89387153c7f348d1839a270a41ec565276d11be23788b28fbf4b4c93c472b857e23420ffc5751fd9070e02d81fe82af50144eb411f906a1d1439f93850ca2047c05280a303a2055c1a4812125fe04a481a80c90b9e4fa48c04157823e20d49c281570532070ca554157a70a19d42358651023e0744a51851d0e72193441a9231172a490c0518645143e07b414a92c927ce20f40f387df0e56055c1a18a330b061a8a0abcbb902ad1cae0f3833302ae0afc0e58b8928521fbc43c8b8082af1d6c4fd872b02ad20f6174801f2921055e4f589ef13e6055c4f8472b87221d6c357883d05b21b946f3872b060d20f641e89fe8fbf28045188bb913f228fc5038a2d0dc61d543ef4a1f83a252ac14d921302ba41320e1c1d101460a640be9212823f047c09094a303aa2d8a08fc835175220d408f81d5270a37cca5893c5034a070c32686751bbe194450f949d0d5e0ce45c9875b0e72191415f8a79077e2e9c5e287eb0b362e1c42a4b939c4619d25c3c6e50dc62e3c9a48bba943f20d408f81d5270a37cca5893c503864d4c4fa8bb923321d6c3578a1f0fd5280615f81cb17962e1c5c99425176d26761c7837f133920f6357875b140220f44fe4ba985322efa50fc6450ca2287c2cd88550c9a19d46ef8ba91472388e7118bbf9fc652aa5d4c7390c8a509c3718a03145e4d440b4854d012a44f25cac57926052e0615f875b27da2e043664a33857e28cc1c885fb224d28ce5d48bbf172a10741bf85fb22d5288e88c9127086e44724fdc75b13f6288c5048a330d5e166c1bf9402a96352c445e41578aba055aa58c2bf123d52be16c8bf4a95b22fc15f8920a947511c9c2549d857e2e0a9e2d3c5146d523e01e80a882e70e6c0b94b698d3a1a549504b6396c62da29c2cdf3106a28d49c292431be628d40ea811f96d22d8c0908137023d2da69718b69015151a63a781cb068650a4a0bc2df27d94e166f98a350a461a8a5b4c047010e2da2985c2d3261521d643a8ec497930afc5e4530b857e2eba95fca290582277a94fc1cd253d484e1a486510c9e1d1c3a2909d04aa021409a94769fc74b8c5b4803d028e04d45b180a89be7505c6f94e2383d651a495f4df3a93a1d6441a87470e8a24946f992ff1c46484c05280a303a2523c8f2848900e202140168fe302b24c2a909ce23091252741a18e231be64e140e6949d0eb216bc425878d10a21fd490994a3280a52b403880d30172236453b54ad8e7e4c6c41a87390e62096c14c81ed0e2e1a1c27486a4a70b0b4c711cdf325fe2494a4e85a5106a1d1c3a29385014a028c0e891e5291e02145e0802d267e) (ReplayFast.packedGroup 6 0x219c9d5450f8dde1c5a0cec5f3236d03ce22c84cb0e4a165c2c9819d032e1c7c2cc85950a1e315c4bc89770aaa03cc54f810317ba0df49ed8c630dde535c34986970e2a31ec8fa8cb9084231e460f4c7b8dde535c34986970e2a1ebc8fa81b30842307e90c874a97eb1644a0a4bdd8a1e166422c859501e62a7c081855509960e3c6758bdd1cc24ac25eec5970b2a166462b8bdd0006379c16c8bf5129f05a437d837681e7143c22c85990b2a164c265859718ae25e44bb855503a2307c631815f01e631ec70086a70722253a700c5990b2a1a1c34192b106ee2f745fa838905b2379a63dc4cb08b2143c2ca85990b26165c62b897912ee15540e88c1f01e60df44a786a70d0616542cc850f08b2155426585930b2e315c4bc897703a2307c079837d129e1a9c34392b117ba391c2109219145e317c32894df243a52bc63d4a2f8b3216542418c1a929f16642ca846b0be628bca808c5f129e14f676084d11ce103ce0e885970b2a166462b815f0aaa164c2358685098a4a1c35392b101e6172ca808c5f0a7a1bec1bb837b27d20e7406393f8983f057c37794d70d2e4164683857f084232e490c818f0e96499c8db930a945f16642ca846b0be6540462f894f1ce234347248cb903163b042668ec8929f199c3318ddc8a7b16642ca8bf517ba0bac16c8e010cc63812287c4590b3211ac28785270906219c632450f8b32149c60f44598b2a165c22c851d1846116428e85970b2a28ba22fd4f52a1e39aa22cc4590352132c235845f0a3616ec2bb86a288bf117c22c83f30a1e132c2ca846b2676100c3388a13091630aa287c7370a1e54721f9c1bd036e164c235874b0a7a0f3c1f9845b0b2a253ca91951a8a7b144c29e846088bf1cfc22c81b708be144c34283d308ba147432885952a463f8aa7ac40f082a329a63fd4f929ed1166265933b2a421474a8a8595024631fc32884592a2630ac29a94f498ff5454a90846b08ce142c63ed4f92a4e31f421e8c7ea9f310eca7c55278b261d2c29c94f6aa4b132c351551588d65494905851d2a2931b66368c26aa2b19442cb85952a29549626585970b2a4ceca93850508065492a93c51d2a4d54a632c83f308cd116622c84038806103c2048e4eaa4f165c2ca8c230b2a165c23581232a2619c46334c6d890631b2a92c51d184553d6a9294f51ce1549621e86631cd5548e2f99521aa423a8c2178e70aa4310cc21e8e54aa3f058c016551d8362116c2a65517836e144a9d5d51718354e86377854c9fc73f8c223532188c2118c39c93a08a8b15142a38739275531060b4932087b7166c2ca896512c6132c2c98c0707b631041eb8765254231f43a5494f929e121445e551b8de61bdc2f155198ca2482aa7bd4f71cc928762cd8599180a16642cd84851439100e74584031cd5289660784851449545e2418c5eaa2b308c633c48318cd544e39f84590a255446286845b0381543e2088cc4aa1b313c2418c129fc73f8c4a7550b890a289aa84cc23145f12145174caf8a0a136429a8caf0bb61302a83c0492895541602380a6aa07166c2cb808f0c5e107aa80c59b0b32165461e855529ff19448c054fd808e02a2a7dc27b015953e621f8e70a9ef10f476454f588763b22a79c16b015953c60a18d08a9df00f4a2554ed808a53ae0c480a8a9d3050c67a54518b361664a2847798ef2539e2cb859901ca12aaa72c05907d533862f88ce09987015c661404f809e17dc8f654e38eba16b28ecc1cf23b1535e3498697088d4de61d886b90e954afe16394d6a37b0b343af92be9d130284744509380da538a6e4c0171b91009e00c8027015542368de82189e0b424c84b840d1e093bc6778908d26f1538e30683fc9de33bdc77784051de13f5634582ea9f9f3f547e184351f9d538614b80ac8d131a34344874aa9bf1a0c340874aa9bb1a8429086a6a82f072c3ad94170785536e2fa86a6a9b348ac37c863906f1535e0e593df872a0f021afd3df06bd5356324927ea9a7194c34754d1869a2012a67c34f04a5381e35c8e0685b70b6c18c4b8785a62e1aa66c4950ca21db433c54c78eba531a211c42308d1532e3ab8493298e2124425887910d61b24a64c7270cdd531e0e684930b5d53063b28676a6171cf40d58189030e1c5a25fc4bf0a994afe32480b90ffd3f66a608ad3057e26ea4c2d30b257d087e4c2821f047208b47ec54c587f23d54a61c6090e9552c619c815697830e44a584b9f973e2f02a60c2d3058226aaa5fd2bb056a19747aa54bd821a041c1d992b50382056c99f54bba84200b495a8061056952e64de82d3164508c610e823120c552de0f082b6a96b00640108088a6934d2457d54b383960f0255ec6150c922af49b154b186fe2fb23e4c649054a1f245c4c7571711528e32387570c2a19bc434886f106e528aa09d41301ad52ae090814e9f8b3f147e84ba983962ea2a51c7e91675527634284c0a923433c87384d31f15500ea01946185a60b1c5b754279cf227141698b5ca80b28ec1638b7896970e341bf8b4aa80728a416489c8a803185436853c5871a0e445b05307a60e036a5a0c5d516814e1626990d0a6e7022402e806308cd4d4e23f9314930b42ec4c28ff6a6932bcc57c9469135d2af655e866ea66b018c04450efa1a6104c78c50eda1de43542688f909f1f434c87684d11f1d013602683dca64b)) (q (ReplayFast.packedGroup 6 0x23ae2ca85990b3645f44b248df91be3104475493587a20f4c49a8c41129511be9d3846ea7b71d642d353d7a7ae26343ae8994a7af1d5c3ac8988a33b10dc8ce53cb87a20f4c75753c1891211cc4b253bf893219e29d6c10327b54e9e32e93a6a7570f9c38e931ea74f0f3c1e880c708d1236e46d82cd057a228a46dc89b057e236a9bec7170e7219ca9b3c3cf07a2194423453538ca211828bec51d12c137e6206917c913f37e444f82b9114537e61638df88eef031c3bb53458b9217544b7468d8d1a13022d4c4870c7a16a2999d1df27614c2e16389b8a60f0d0c56152f183a24fa2969c76d09314a0616689c4a44f0e1441e435f8dca0d7a912c85325a5487616989b8a3ff2b5415f89bca37f1a24263516780c6210a87bc2bf1591410628c8590a0770afc5685033891e402e1a18e389fc748e452446098c121b0ca264dbd829a08c611890411b793f7e2b485631619105e1eb84169fb748e44cb4f89968a51da734c5f11cd1274e1668a3c86d726f416289d2864b0c941b54ebba762355475d4cbf8b9632fa765c9a5057e29da75dc3df05613ab634284c69d373e2481d90330bce40c2737c6930d2e178a734c03b1cdd1e7e734866b0f3d39be99983d89cd3463433391949cc732349e54e61a9720b3c1668a3a9c3350141648e189ca728a41668b089c8f4ec41ef4e41a392459a3b8c281053e18b43b8800b04c1384e127942e9c0b10f421991849c030af416689de9bd73dcc17d900a843b08747ef82292061087611a821d20dd31e62ed8c7893cb0b3c15e82cd13c9379e2398afe9b7b08c47ed8229202d08c611a82309b2b194c08f4d8b812a0a6a694c29527b9342e3978eba8ab702ec2ad93bf298d33ae3b292bc98ff122c9e04c7d837e19ca096c6c3025931ee37c837a98f309a44494c779c5e481ca5345398c6a14e42154c6d889a424a634ce8925aa109a633c09b08a2109a631cd29089a47bc009801528ca0ff262fc4451c5d317610082b498b71ae4a684c5983960e4c9834c3fa5e2035260fc6ad2801306629286a697e70e0c97d4bdd82a60e2c0ba4bdb8b96176c3534b85859e0b4c4df4b7d853e529a2d0cd8b03550d7616c90f6832b16849b340db82a60d7206ac0d5032a036a5b9c7570fde1fc443c886b29921b42418c831108d2cae05d9352965310dc8ff436387064bec0a98362953f1c841b0488b8b921754353445987121162138c2710132222a54ec2cd068e4892204d15b22ae10248a94a2f8e6e0dda512c5f10bd644ca50ecb7d18ee2de24f7c1e3296d25de1d9876d0ca61d2a4b7d2a10ce521d670981fc8e5350dc6f58dbd10ea1ca473783af0e8e1cd41d883b31cd219cc3328b9105b22e1243ac875052a39bc0d58045012a0ecc1d794491ca610e4a758e6290eb35847378dbd1b2a1ca414083b107662ca41d78b2b286e0b646f547d98bfe1882394c0b1053e365238fd47328da3a6c2ce85a31d9610cc24b8eac8cb7025465e45938ea64a022bcc049015115163de826088bf2dcc0f4445986720b6435786e510ea1f643f089ee8807146435143f3a98e489c5c343db82be074c2bc818e833b0ecc32d874a8033067428e8019143906be2bb87ae82cf059ca8f419d8b3216542cd8019187a146400c81af283616542cd8c0708be369c2ea8c370b3230f4285819d0b2e30fc1f9869f0dde0f6a1f9c0190b2a166c2cc851f187906be2cd8595003206bc0ce8599187a146428f86a4835f16542cd8599187a1a14340937c833b17cc2e480190b36165460384031b4e117a079c7690eca1a7a00cc01909da13a463f401980321b6c2a2845907e6164c235819d0e1e396434f95230a6a14a4398872f01e606ba0cecc7f00321164235819d275915161f980190ed61d9c2d98c7f09da17cc34f445988b20d0c2cb85950a8a308c22c871f0a8a00642cb81970b2a319c3b2896f18d51c7e394871f0d9925be43f87f52851151600c85970b321db428e897688b3116400c85970b2a1b6c634445980321dac2cb876d18d90fce00c84590ece1dac34383f30a8a145435145458e5e1ca42cb81970e3e166462e8c5b0a8a342c2cc859706660cf498d8bda8a8b165c2cc837d072e0e1454e91bf17e514ee3809345233111662ca83f30b2e54221f9c0190e5a1a141f99415188e116499d8c7e89671dac3b386a288b3148c34a85990b2a14646318a9f0aea0e6c1d48e4087e713a400c870f0b3216541f9845927561da435144598b6600621f9c0190d0a1cc4396872f0b2611ac0d7951d241614ec079c70f0e6a16cc0798590835f545c23340f383a2544200cc59508b203cc00c84e908d6219ca86401988b200642cb80f30b2a312428c8a248033289423580190a8a14149904019944a116400c81b108ba0fcc39b85070a9100662108a2508d654a40d787370e721a0c25980190ba247bc63e44b387a2178c2f98c7c835f164c51281af08d654a421083d10966178c2f98c7e896711640798595096625ba0d7c6850a9206bc0d9951329bd12ce512859308d612cc2a481af0366544c3a5850b08cd289622c85950b3228945178c5e944b194423586708aab4e9c380445988b213a42cc80f30a3a289222cc46b264503ce2358555264603cc2aa84590b2e1664235857710ce25de62c848318311c9619e93d681e703cc36395248aab16642ca845908d6) (ReplayFast.packedGroup 6 0x23d446e889b11c613ec23584792712239227dc4fb126618bc47944fb91c60cfc28f893311d223cc9d584fb11c9192e05c82bb01b102f632580bc8e3b1b7419f462f811a11ba2eec5cf003607d411344fd8ac60f1a27dd3a711b511d63f883ba88df1d845b143b79e5610147994325880e104c89d402b839e0b8a014c3b7067e316c01492b30ca6149435c92b103f2177c01582ef0bbe173c0298d4f0d4d00a619f852525620d3401485dd1c0e0c940a1846f04b60a5413a4325867e381c19294b711a50c9604683cf079a0cfc1a68bb708d62f4c35c81211c0e11d429394ad1c720c94407928b071e1cac44b4325811a0f3c1e6833f069a2edc23592b118b6149c7038bd3295a38e41be81f900a61da412d814905360cfc35c83b1004600a42ee827906da0c944f8874a88eb02341e683cf113e2f4c469446f8bbe00ac2e7801b022652549b886a6876f255c19f834d079e0f4c69d83b70897023419f83cd079e0f4c2928975083344e4897840522950ede19f92b10bbe00ac1e883d3076d0ee604683cf07a238e4712846b08ea153c99043b798820bba1abc6b31025045629384a0811b24d419f8527022a0f341e78b810942045449a83cd079e2e04235833f0a4a149c08a8935079a0f3c24c93a726ce02cc0d883b70ec24d94425878d011a22d448b8fed0fed0236235833f0a4e12649d39367016606c41db876126ca212c3c684450a3e023445c8823123102363b0936510961e3442281cf022a29e42ca944d04f624d401485dd079a0f3c1e883d307ae432c86690d109f612943bd808d20f609e41a98c411156208c48e408d811a18bc1ab82630efa107a1dbc33f0a4a149c1e9851f022a24d41e683d112f225cc45f83d721a212944c18c41274224ec6e18990822b106449a88c311464e9c47583b9076e0ccc19f83b507a20f4c16688e50a3e149c2928479017652bc47488f311ce1c749d585af11ba211435c881d08961c9c391850109fa0664252811511bd106619f89351186228c9d383b9076e226c459851f0a4e08fc11e88b9117e0f9c23784189187230c499c527067d230e45193a707720edc49a833f128e470c46182d312d2147c703893291874e9c49a91c3067e22cc45f88c30a3e381c8cd88b91286229a4a3c8a3274e25ac19f48a3867e24d449289471146147c2938919295a2584a048845103a252c48980bb07ce112c322896492972ca419f4947924a0ee41db833f126a0afc28f8527117222fc1718b29116524ce499898926fe25f24a1d38b263d24d619f88af0a4e234c169945512ae4e9c4b548d3867e149c4a98525128e22bc0e6896114f2234c1c8895e91a722bc0e689610ec216bc1e98943129624d468388d29287211440e88af12c20cfc980891124aa52644ab8943165319443474995915e072c4b087610b5e265442589430f1a4e9c3fb891091a74ab44694995817611f49688b3e931b104c84d497fa3d21fda4b5c65312cb12648c04961891e547a45dc343282d22ae1e883d3117631044554959a1e62ca4870433f867e177c2e786a492931b940e79226925b17ec8b5915d086a45da494d2010101248605d9342918f1fcc3c788229027129493a452f9e963d4c2028f62867f204c19f88c70a5e148c4c689592a1a1d849b2884b0f1a073c28c897f132a156c4b580d690270cfc4638523131a2564a86876126ca212c3c69405104624a2297c33f0a46263446382d3057e2654a028928867f146429188130a5e2524a8788b9067e4e9c48c82bf06864baa19fc33f0a3214bc29188131292543c45c929f10a21fd454e88e906920f341e7834309322eda19fc52f0a46204c28c89492a1e53d4496892112ca258435789492a1e22e40e6929f067e02ec42588e90f1a0364169897d0eca36549df4965aa1e2592490c0710a5e146449689490a46204c1e683cf0c5624844b2d3a712320cf497582bf117124862918498867f186c19f8e16902714bc28c89788a5f53d429787652a42148c45f93c109d2204c1be837f0e2e1bc449d4813917e24843ad9341257a52b2297c52f0a461282297d4f50a4654844c494f727ae22fc9e093cb13061ab42cc8023079a006c1e783d107a6254c30a862b232e467c8d4808907ce14bc4b28813274e047c23053c18a464f044c4849112a55486a90848113e55486a7a951f115e4a7c422881d2796252c98093cb1296154ca2a834319ed4c0645793a7280a250c4ab80bb2601547e24488ae88eb11d42468968aa2f365433949f3839e0d0c4f953cb8af64f2a55ec757157954562028f84a0ef41dc7fb82852179544e42887f52a230e441a18d0eaa1f123c45c550d891e231a762c3431d8953d62ef85cf0d410b8e32582e28fff0d1c91c42d185a21ffa9e0c46b27124f02a26c029003602aa4b5c8c712d602e4a264921817602e4a7a42c192420b044c45509a16242d421b90bcaa030f9c35d54f98ebe0b0433754f78c8e1924a7ac965274e2482980c41d26011c0637187550e0153ae0da874a86571ae419554d182ba0dcaa64c5990b2e12c2a5cc445093d52dea2a88ae92031d4c48054af91d20f9c47247fd8ffa07a2a3bc5f103d151369d389288387180c0e154058cea1694a00d3a7093131661638c58843f08c410f53a187a20f4c9d05389879e0f449a945318ada07243a9853127124b2a8bec323042d))) (q (q (ReplayFast.packedGroup 6 0xccc7124967818a00b241ec39325d9189e0e6883c858f0b1c4d743118afa0c42312c41726ea034a2d4c5690b5116f631385bd0c49259630294c292c3180c02d829f07e2481c67444b7896e1a1c07d48418686210200dc01b1cdd257e00d934492af006c9da4955803631e24a9c01b2a35252e00d896e82cf006c0b34947803652ea4a1c01b26ed24fe00d94bc927b006c994493b8036535a49bc01b16d124d600d937a888f006c223493380365062498c01b1af124be00d8d749257006c99f492780364f32492c01b2445248e00d9272807f006c01f491f80364a82449c01b1125002600d8008923b006c925491b8036479a48cc01b2431245e00d9232824b006c092491580364792016c01b0059178e00d85e2922718549b143198fde1fac3ed87e1063124460a6821e845b02c46a3822d1a3d19e639c8678836706cca75490183922402287c1cb0a1d243e32494f8921b0e7c9ab490b8eae307a484c03b19c10b6e0e591bc822f045c16d48af915e3bf245acb4311690b962f082e4920f00eca3b49038ca6317247fc1cb170d12fe2ce897682c7058c25f48f5803233f2479c0191b9d23ae00c8e5a91d3006465a48e780323ac2472c0191d55238e00c8d7691bf00646fa48dd8032387a46dc0191b45235e00c8d3891ab006475948d380323a4a467c0191d4d233600c8e7a9187006c14e81d7256907fe3aa81fe917f073475f48b987aa3d6a45ac63311fd0b9635e82e491671d54966478199fe1e02369c74f0da522be11b90468c0f181c84e48ab838e235a44fc75b2451226e88e8ffe804f1df41d18026912f17ec864485783ae0afca1d81d68efb3b44013471d892a4c12336c41d1cd9143e15f83c286bb077c0f0821f029a089a1adc76726b10ae615c81d686b30dfc19a835c86ab07940f0832b86960caa189c0191c790c460af81d1278d0b263a985ae851f3dd417b900c83af075c287877d0e3a22ac24e41d78a1e0c440eb889f062611f445588c083af0c44287828f03ca07840f1942123fa0abc39f86450e7223040d881d706f622a40ef81e3039e0d5444e82c9070241fc7ff82850cd90d564528355066a38e21aac1df03c60df414d428f86220734287828f06b20b4c53c850f06220a3c1ac82d303ca078c855835520fd0d661a981df03c60c4c455835906fa0a6c44d4359a8421cfc0eb89311c720cf44c9851f12aa4eac4bd428f8a1e0c4414781e503c2078ca1091fd055e1ce44e6893c86271df40f081e323fa259a147c1cd05a629e43be81df03c60df444b8937051e0a6c481428f83be078c6ad8287051e3fba188c71d0a1e1df44b188ab130e191c2cd81e503c2078ca1082af117a227c39f8739016606c40eb837b125e24e40f281e103c60b4c3af81cb215641fc82b835906b60c441898856915707840f191fc914f1d5495f48a382a6234244fc71d0a1e1df4451889f1179228e38e850f0efa124c23f89629143402480982f71ed9227e23d88b09137241c1c0893c912f07940f1837306ea06c439c89ee902717842e894dc8efb031c32e89ee8e3b078c0f0850f055e50840d491fd27624cf4398849b03be078c2dd8ca5004d143e28780268e0b123c97546b5919a4092287d33d0e3a143c48f8ed1074624ac2b787048a1f1c742a786b50efa15a42a9892b12361d94287477d8e3a0e8c2b4892a8e3b1df44868ed106fa0e8c49588a10dca1d540e5945710251c1629189148d6b248c38285e10ba21a8435386b512560e440e7871d119e1df448686e510261fb4439856924d9204e1c881e503c2494c1998335065224223bec1e503c60e74a68471d92560e442b68c608e0b248c382871d119e1dec48f890f03c21234805892718b65224484477b8bc21744293932a8e57121c97a471d87463b42383c50b07fd1c160f281e306fa40b41bf890c86332a7c18c46b58a42247a317c7070e321c12304c97f281117c632e8d548bbf141495d45dd8c6e4f722ebc6d50db61d2a2e7c189012e4c5a27dd2bb0c122012225c3a1031d10662f885e920090f4601c83d087e71ad430743d3807203941e8d25b07b10f3e0e4856b09123afa1e6c9e51fb10ee62a685470dde164219fce5305a60b3c4d942c18ebe4b92046c08d1e6e10348ad408d880e10147a0401b803624d4395808d079a0f3c0a68bb6805307341f9401b867e149c19f8029003614944b9401b92a6023419f85df0b9e0f341e783d107a6132c160810311aa147c4bc801b029a1a9c82c8983094a1062160c953011a0f341e7801b029a050c7cf8f9d080a3e9a00dc95300361984046833f079a0f3c1dc834f17920b049d384968773254c00d808d079a23cc30c83d70e3a44ca014c46b0036198424f93a70bb9008e206912880370ee41e783cd0c5e0cfc00d862b0052008c2eb8527069e5004a3343b98c5e0cfc1e883d3029a147c29384fb0896262462083b906fe24fa27dc33f0a4e0534317808d079a0f3c5db8bd3280252b4235833f0a4a147c014808d0ec2073c71c85af109220dc27d88a7117222d41bf86b3102622aa27dc2bf0c5e00a44858919275613ec32889128c5f006c014833f0046175c31782191222149c1a7895304b201c445782bf132918be4ab94d3067d1776492862e89f71a3c19f44758f1a11d200dc01b0046022427d80290bae085c2ee472b879a0f3c31544fb8052) (ReplayFast.packedGroup 6 0x2a4a163c18502fe070213fc07f04fe1ad2144cc8d197909f628c92ba80ff0a24145917904fa424404a827b00fe31fc5ee915c80ff0a2c144865b20d62e1c8bc827d21220a7413d8c7f22ba0b1c7a1807f0596370232dc28b051209ec13e9091170e0a9c1d980ad1b92196c04a873b030201a43a5465b9f6e0c0c17e912700aa4422163c27b05160a2413e865b21210b1616282c69953458c2098f38994b07444154c8f922a25ca272c03b0bd634442724c7f80922d3a60fc9250bc52e1e1c68c1f04f640941408feb27ba172c050901d25922e1a13fc27f051a3fca63cc24d2611143628683fa98c3408c2098eec828f051c09a893898bb051c09a81c080ff015c2ff8241006a17a403f4c1f851609f4144827b212245e49ee80950b964b248ae827b13822f762098cbd1e850aee1a4945880ff01e431082bb00fd2f4e18e9458972b015c2ff8c8e970f10dc80d4b698b4608625b1c137168b24e40554b4382922cfe09b81c0966b250c0e04ab781da00b22aac1550dc61552557c3031ffd15260b38548953f0af44f140bd957e2ac455a8ab7157602f45574a79857e283a4f9c2bf159d226e7a8889a93e3276c15e89ae8d171a2c17645418a8206ca123c247078527be4a9854a93cb279418182f51f2d27967d182fd21f526267fb83011ecd059617f82f5214d04ee0b28161005904be022812f027624e44c480a902f61d124e6d0df1796438c21790d6932b123c237499383524cb24c8c3b1024207021baccd706e9263e1a5939c931709bc0b2934b0f6126260108939008a24ac054498780d201940e04983852a32aa4c0c059048610344bfc031010125f62bb949c92f723240bd81c089eb13d4a22463f813a0702168c0bb0c8e0b42035c06b1d722d72035c63f1fb9014e029806a92cb014c4b245d780a6175a4bcc0531fa925de0298f8892eb014c8df497380a64bc24b1c0531cfd09c60298270833b014c0ce494180a62e5249fc053127d24e60298b448d13014c344492580a6537a48ec05329892416029908c91f3014c96d48e180a64de2464c0531951231602991ba912b014c6a7468b80a61a2a443c05327d11d2e02989248e93014c9f5403f80a600fa3a2c05325091d0602991e08e77014c44a471f80a6221a2d1c053251d002602980088b3f014c48e40e980a603a22cec0530e95070602981c08b1b0ccc3a48b351e2913260298689099113be2778d5c89d71e9c42e84e489c70a549ee85cb03ed10c614a9260865f175435241b5845206d20ddc23b2429014e218871f09d24a8c02941b58826346c446405389c613ac6f184310e3e06ec3a0859f0b461a1c02981f9065e000c1768025036a231438a858d0b9617cc2168e111c5a10dc70e458d8d0e10c438f84e90d4d06d627184eb1bc61a1c3a081bb00a607e419782ed002e0bac2fa91ed0b1a1cec0da829506f113ae3a282fb08621c7c2ce859f09d613d472e474589c6163470584310e3e13a495144e380a6232427182f7060217d40fc833308621c7c2ce859f09d223843a2948d1bd11d16218871f09d217d43a081bb065e077c3a2873b036a1a1ca6d82ed05d61c5400b837923da07d4136801b04b2521c1f948e188621c7c66586a50d0e37a2464c05311920ccc462858d88621c7c38a859d0b3e13a40c6858c91930ccc3a081bb03f20cbc19984310e3e000ca3e8cb71a3a0bcc69348c5918a232467382ff19d9232618183051c1523166918cd10602349a460d483085922f630a861914a922de29283508fc71f8c61b48b1839e1ab442047cb90961e343e548ad807a02ac454c01d011110c6a3694730b3a168c24b8430914b004c69a489d973a15a45d14431886210fc21c8e9488633a942188eb48c3b15a41e3422d8c3a08b244cc92312ad215e3599274902705345e947e388fa11fc62741ff868618f40ff47518ad247622f0c2bf059a2b422e8d21b18810f862478e3886bb19441aac4950ced097e244889c804f1d4431e8c7e8043008442b802104be1df41be8651004e0d541ae83e1118a11ac805435d86aa00840eb85d1057a22621aac021057e075a013c25f299a075c15f88bc8043097c3be837d03ae0084013865106ba17441f08355092a22f44c5875b1aa50d5601083548ba325d43f1435d86ba097c0138021113217444b988f88ba319443be87110ce5009e01085e103ca077c2e880270d4e4cf4409810f094242ac7ff82fd1f151f8e0ef81e104a9009e013933c8f97073406b45d98afa10aa010c46b0bc217443e5932b0042077c0f085d90a42146c36e897526760ffc77292ff170223823e5c46b04be1f2c3f188c10912261a3f1c48b090e22f23e5c65123020f862f085d129821a8212fc25f07c211cc24289408ef707142ba8bdc87c322c412f846d11590ae62b583e084bf4cf415c877b0efa0df412f8b391179097e3be81d712e60d544c7896307420e8c49c890504be39b49b0841b0f9641643f1930d130122762b492ec86ab1df418ac37d16710ae63bd81d7057e0ae43be81d703ca078445e889d057a0e741d18899115223243728315114a04b41aa88b713e6231218ac77d06fa075c19a82d9062a343a4bac1df03c2533ca5a497383ae1df41be88838eaa354a035c06b110525be1a181cb05a60b02050c0a10c7209d2225c15d08950e061c08b3892d710ac31a871692d3)) (q (ReplayFast.packedGroup 6 0xe5c71c4e278e721c5a70fcb61072e297a70ec391071e29ba70bce171c3a408c11b8f409c3b08e41218eec9c2f4494807823b1e4d0ef63ad83bc842707e410985a38162168a6fac4bd1be9384671c8b5a9c17259468e4df59dce502c1fc456d95f62bd42b68a489bd3059c2a34de38aa615ac5274dd18ad237422b1c56b0ac629326edcb150abe29422c6c58d27ed37462ba8a508b2715b42c94dcf875e07026e6c77d0035370e28f8f54948b295419e8a449b831cd43a386709b4739446d18415082244ca6d1cf29081e3cca6bcc4ed0d452e561178b948d3f17242ea869e9aef41b421b907284e718dc1394d758c6e16726b5cb3915e9356e2378af495b70cd456d4d4f8be647ba6a5cb3916411436029850d0381351e8ae8f43082645e269cd09307f212f4a054ae395c60cf45934d3588263c72697d0c71e22104c85f4d279ff2431c11d8f1099271ca464984131bb5348e86490c3086e42fa670cf912a2a3e1a4e0c01d20ed23ee01c8f668a5b24e429642518286094241ac0c7297e1e0625093e28deb0d9417585db0565195e28c89250d8909460a282508893025c2344375a7ba226a03fc6f506f5007600e807f04f6338465a803d1d422d0c04880aa85171bec7f042818f0249049269036849b1d94339401d84f6338401083b9003907be327864d00350076670807f04f6007412687690ce607bc933424d803a338465a8675049a01fc13d88350ce61cb46cd89c1089209641d683a7009e057414583750502357c849845503060702145c27b051511261268ce104f620d4339876d1382007433a8cb500fe0eb41d3804f02ba195c22482808caf09ec00e828b80fe09341454449893211544b1428ba7ba172c933401d99c219d4126828b0ed219cc00e93a3089223ec69192d88893093413d8ecc803b33843b486730c9a1ce4010895f0cea093413d82550cae112400e89c104ea23ea145cce1196a093403f827b1b36095412d8d27075a0e9c0ae83490515349e126827b19c220d46cd825504b62704339872d00fe23ec5e98cf28caf095412d86570431348e13d88a49a3f1a24943498d97ce26345e74327864e1a2a33cc72d0cf1347602983fe9a37249435285c90d8933fe4c3821099c309347194327864e0c8412c4c8f8b462412392cd2f05d9136e26d8d5c8e1b1abc392465783f202c4191834b106a16721d5c70d07550a2e4b18dd103520a2a162d1f509810a2e9fc85d312090936126828b19c2194c32b88428517093467082c5051647f414592d5049a09ec8498c8f24b20a0232bc01d0cad0da62c8858f09b23102145cce1257a1d94397807f04f602541b48cbd05160484a7081d113220e9c1538e74851709ec03f8ce1257a02543b6867508d6194c126837d24e214b414582b5044e264c67f930a851709ec03f824d051533fe1998e3899fb2bec7f18af4851749c463f91df05160b12673ce3915e9338613d824d1af9335e80c8cfd1f5123863b188e084df07240e289b8849b093495e826f0eda1d2e33a92d509311afe25d858884df0934675826e8caf004c3a54195832a1afc2f143cf83360f3a137c657049a09bc12593b119c109be32b807f04f60eb41d3808704de352a32bc24d19d6195c03f827b075a0e9c66b8d1b04b1335e12692bd0eda19d41248cd6970f073431387211ad5286e6e6807c931b11646164657849a33ac13d807f04aa0a9c12d83b319ce0e9a126c27b049a33fc5c38a1b053a075c03f898d04b208141018d1d0f621ce40f789230cae1a1c6794d1d932602fc14e81d712552e3602380aa931b09ec126804f19fe2e1c96a824905620abc0619427171a0a064c68281109d2e1e020824b056207bc8f64a1b84f6093467f807f075a286c12c82050cae1ec405f95048caf0a740eb88350cae006a50dc27b049a09245c3447b943611ec5134d1b808e09ba67fc27b049a011c5a74ced89ba0f2a59fc6890e271d2494343ab8e2616721b4c36902fa0eaa35ec6bd1f823b8c2038fc68d7b1af420984051dbd1af676e840d1f710a2636086bd0bc506763b1829d03ae1b5c0ce801a849b0a2467683b300fe09ec01e8ea1049a094c67f81830a4e2cfc06382a7093e470c7a84d118c6a167267fc29d03ae01fc13d8e6303de248c34983ac849b09ec676803d049a390a144c27b106a0a24676c25504b60ecc03f827b29f605f4a138ced191d1dae3b585ba99fb0bf487f4c8fa5aa424c47d428b9de20a2c427426f853a075c153826f191d33b6153896299d303ec4614ce786d2258a36cc6d90dbe1672670c67525a64af266bd3b1093101fe03f827b1955334604c80c8996f103c88c4cb58e6a1d1c3394ca18e5232842098e448813102493c916f080a457a427c84f1c4e3d3c2028f56931b3c1465a898d1e0d32d620284071e1132a6099813f038131860468ca922a52f7690590930c552e1e023920292d3182c8be43b98eca19cc0f788350d26247a146c3b90b1509fe0fc80b103820494482407f84f601fc13f809512d22e1c1468c7f203632f46304b8784f601fc13f809518fe25a465e902e92d339e413d8b8704fe01fc63f838d2036409404a92bd0eca1db41628641088230bc65e896904b5085e10b8943024a07023a5c01f128d1cee0d881a9031d1ad6285859c8cb7422c32d8eef082a40c232dc40f08223bda165c3950726) (q (ReplayFast.packedGroup 6 0x3f6c81d8ac9253e2114425881d0f1a292c411923915ad0c9677280ad04f619841924ac9889a3a9a441ce7b15f626bc4418ac887570eac33cd3170122024c65a8ca88ce3024465443ab8ce20964410880515c219d42d8882125f253849718d71252e198433c8ddf0756437a33cc5b11cde41841d592d9004519c612c86711b4619e433a8ddf049a437a6d1c2590ce24a5c6d186798a3a07543b685b10cf252ac19d4da3a3c2342c5e2c80515c119c612c8bc323ca025c338846b283a113401185b1178919c66d186710eca39ec75251e5a52e1ee42d887b923c350748efc65125f219cc3b28e6ea37f00846e051bd99a6044a8ddc343146d1b263ac86c8a3570d0c50b4e53827e04cc49c93169c3f0754a55489f913e296a11ec91500dd08ae543822b047a089477f4dc1814a028c31fc9152515026604c863e9a0724e49d248678516028462046798cf2219c6e0891d0c550ede1fc83fb0ba6340a192c8711ca50b2e1658e1e8047008c19283b6a3532c2c4d99417160545f63b490ffa88e19ca844d0851129421e38585d6a10b00840f7506587222c826eac38d1ba941464df8385135934a64a785888c6f18dc694422ba0a608ac7884d758c6248aa095c12b1ae9112604884489ca742c482890bb1fee10642ff8e52a0c354248309151226a419479a908921fe465a830d17d20c244cc82e90850bce465a830d0ff086e45048309087232f0a7c03c517d9e52458e21b8f2ca29f38e44dc4fdb93723f6c4df4d75818a4fba6b0cd611aea0aca011d13300463ca28a1c485090226e2895d3e726a24c92753d143225611047535143a26a453c21a914299ef33dc583515f9fe2288a8a5d2830c4144c634a869d0bc5292e52586bb148544ae8988439225543de49c80a893e327c487b51498d121302795c6531e55451e88c8441224d43de87b89aea28b0afc56a513f8ca6255a89dc34106862be26f3c343163d2cf659e8de713711cce39981e88f7337f489a87b9225944e630c8b78a1c710d487151378b4638f2288c5110e2544be0c480ac95ff39a488c435995620d645594add866a2b72336cad115fe19b458a511d8a9e0f1a2a0c5410381440e32e9102a20f26bc2448af4a207031c15b50ff8bd217b48a850fd806a00e476c50e1803a4f7a809d1471e5e08ec8094e939d260bba86fc4e90b21434658f84931379433654b838317dd430e17e9100a1734fc458f4ae595f60e1457250a787220e3c54950a5982e0e5c544509da2060bf47d846718ce2219c6aa509b9e2a408a848c1670a9942360c1817d0381422e2e492c09d2703c474950779afa201c6cd5075956a2d7c30b8b5ca0e73e9c80b82fd21f9411e2f5935f03d140e600e82351cd13e3631884249cdb3e142668f8c8a8315047365037a2ca1a1c6e7c0f501e2373c175502f8c6210aa80ec30505fa429a806cff91cd242fa7f9c6870d4d3fbe18182f71fe934467fb8f8105fa4292318c6311a213fb65838b09092626ca7f5c53509853f8e36e925c955f2abc7c54fe18d2e167a7eec6370c661b627aecf5d01413f662b58a929fab1134a328da68def355421484270dee1b627e3d33327c529de53b82cf226d3e2629c859c9eeb4b5493d87769ebb4f8c1ef4f5b82ba02727abce89129e51227a9c38515d13d46573838516193d2e586839714993c9e8588f8109a242e2554cf2721a922f645e8aa90c36294a7a3c44708cd3cce88d9125080a4462795c20d1261125e96a849694ef44dc15e8a769e4f41541118ffa85130a2449e4f159e2a0c1417c8f989e2b441c17e8fb49e1f3e4480282fd21593c261c993429e0f15cca084b3182422cc21e9c4d107a524fe0e8893e9e0b0e34a4b4e1d871a387237ac2970de90e0600e838092271d5c4894957a842255a63ec01d18f925562e5895488ef11dca514283803a0a0a497c021125d3bf600e92aa912700844494293803a0a4a148c01d05210b5600e82d48cf70a5433d4ef78392487a4c5c0bf1315242601d93fa8de7007448441638de6058a2d1c1f90b4521d60ec887487370e6c9d647d3803a1f4a03cc22f00f124d60f289349dbf13746c241bf803a06fa75ac2cd08dd27264e48ab8971f2a6c5c78a9693930b344e44dfd9d6a10f46fe4eb5a28610bc8a44e959d6a3a52768cf851ff60bf48544e019c023b42304c48f0c113b464d982bf159927c616689f0915300544544e458d0e391275cc3911d713afe22090e6865b0cb490b81249d673acc85b4eb59d6a10ec21f91349d730e3c553453b8e9e14ea49ed21712793aa619a8ea89d6b4524896844122893ace85e843d21613ac63578840996f32dc8924eab971e2a9c2b78a969d4f10dc89f4ea5a24e447c21e91189d2b453c898843d22893a4e07a81c09aef35dc83a456d8ada476457a4e7f8d0e536a73dca49072e2bea5e2ca4922fe2bd25e1d0391e1d2b6656c833d15d92e3e2b8857518a1049e174812705d52e0e5e28b83178611645c74e798e9e1b2a4c6c98d185d39d614a926b29b5027604e82789cdf4a442c74e6d8e9225d2731c233209539767ae918b082646aa72dc34316bd2d5e97f876512bf32d4410895f0e3e006a0cac1950b392d565aa851916ad392e72595109ca718849ae89069ca31d9438b4e458d0a03ea721cef10d7a0c146304e3d930e0852719c4331e8d14de29b85889c5b) (ReplayFast.packedGroup 6 0x2ddc2b98a68a05b25ec2ce45438a8610aa197c5c9065d409e49d9086948b2ce45b64513948a144a07ac68701e9407e12c92bb18c1407639a939482c3058493586a0a0373e442098ed4a0130e341c78a5e9eab430c80d4f15a5b240d25f0c33506862f82208c4111e4a103c78f4411882a104488749e59f2e0aea450c9e51141108621085e28a97113c2a54ef595ea40246164b5196a241d481391389bd73c546f5909a9663176c59842b7a5760adc8818f54918303dc04f853f118117de2fb943095473bd4551500f88de403a5b9c61516e5403e804901d201d402630d8617185535c623790b8946f28dc8048d71203d407630c8c2c9f9706dc07d8966887710ec86b4e339c663d3a772cee524113d8e22084371f95106620c8ffb0bd64352731c0ad030a2d126e8c2f91efd31d610093b098d706fc84783b30b3930f67c1901d1ff12ab6010802d21c2029a345d02d0d1519e605680450cf12a962ca85990b3630f21e7c3cf11a12a8e7318f62934f268c2b489a695433ffc86283051f1506d62f481b493c337448898a56911331ac5518aa70aba2a8240cc2bd13c11c0e5528aad0ad631d2221c4430e06206444451138ad62c82822c1070011410e11a82411da5404e76d8fb504763da27afd11322da0be48214ef3a02641147af82391de54116121823720893d1e04d8f46a1c3250c07d45618ac232aa272c40509c906d601a81b48ee308a43b84c6b8ad631aa73ac3df22550bc61c682f09c971d5487049558042255268dc63322a92ade0f28ab68caf1cbc32b43278e5e0c9a10bc1e1042d1896242862492f71cbc68d4561853239d22aac5610aa909fe0f0827e89cb08ec272496b808a25ea0dac5ff0369204e40990348fc7025c4b546138686392a2abcb190aae2c7a23dc6130fc611ea6cccd9916f51f8e24987e28587007452c82c314d500a65348a6b005226628b0c1bf0562423a8afc9cf05a62dd207ac2ed05d603d493e515585564fe28a5c3492955121e8a58487091227428a5c9cf09162dd28a3d49323ba04844b950f19186248c3d8400983f202c4004500f88de31c2522c72f14892e3e5718b8e95ff2bfc80748c980962322635c57518d506f60de8747241519ee0d4867aa1df482c231865907fd427676a8f91081a3e1a501c8531405274e5c289d3164924c61018930a0ef005c70685d51c4128868b09175080a4562236c48308da121451045418a12141c2a04c7398e6121c2448a3ca0c3259c233503ba1aa39a4802502d875e0ba2192c16706493f6e1338f6c86d30da45434fd196825162790c4051e41275e4eb934c96834b545a04f97a97e030c06383fa85cf224c1738f6c9dc33ef47e884131dc136c687790f096832d0484985c91b613e262708d8498d7157c63545d18ba20baa11ec23d0059391e7239448946f427418282f91f2d27d64fa8a369edb230c1574ef5848208d477a4a03a38e122c2438a128f971f2c2d349f5947227d422c8a029ea71d643664f2785722b52777c51d10f53b9612082351ddd16ce2d98f8883a7074c0c74dcf9b9e0b341678a149beb37d47c74ea5982a0b4c5064df5899e4e126f1c03500723b4a6edcffb21aa08ec7894dd5814602940164dcf935e0b4c57b4da385f640747fa42bb857609525c5c37f1715291e1bf8a4696834b54849889316820aba674c20104a9247610c834b0429241615781b1036e33a225ec255069624121fcc8c30f610dbe80190f104763c62033c3b107f237d448e84bd07f61754033836e9ae30bec7b64c739472122c63949678182259a53fc37f14fd0586816940d02c2459267bcde31bb53196974835097bf2f7c5f086b318c9058e0b182e888bf17fc22f436f83820dbc749468d8dde1a325feca19091630ca5fcc01f1c411a26344928897873cfc8ac841322e92b8e2b8856f14ad2b7e1bf8bf895b30e441bf8bfc8e371f6c38d4ac99ea62c822a3c15f0a8d292e2378b06948b1cdc39f87430329254e6e782ec92030d0498346358c6a48c2415c92b251519e60c08b448a9b06140bf897683ef07dc1dcc7690a4e43fa192c9530a9908ae1eb8e0083ef08ac0fb81870312043c44186a283ef07dc8df822a83ef08ac0fb83250eca06240c3937c864b08ac0e894ab0cf22b2411581f70eca0ee40c68324877308ac0fb876504ae3b940108d7103a24a5c4c9882b07724a54916854f0b0a161c67b89411e4d07de12c8a4b045607dc087810d020e33ec12c8db71dca37548af41f784560744a558679045607444808d71252e264c41580231a3a172448081f704ae41dc438490184562914480810d03a205ec055809113223aa2480c22b148a04344808ff11d4d291611581d1252e35c44c9882b148a2b2612c9260948b3b9412b9348920309644804433887a10cc8aa4901845607440c494ab067608ac0c489930cea16c42358bc320ee356a441c76526f919ee0d881bd1c1519e612c8ae08adb015c2ff914a875739ec2b6422b8cf20964525822b0eca0eac192c6750ce6377c753422b9ae2264c94b80ad04b20eac192867b053219d440392f9104211ac1bc88051b4608ac5718a45150e2b64441815318c224045648ade9b472a1c5e2d14722450c9612c8325149720845e243259dca35c44c9825907560c9433a880725f227c48ff802314962b2628e876d092a2472525c3e508d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcec68844778a461c2c3b3859d0a3a4c142dc855b02fa20443558021204e1a246bf83a106fa3724452941b06ae347c9c683391a0e1f2491594ab229611dc1998f231afa089c81a86b515ed20462858e0a8f9f1c5c19785f5122d1f261d182b28f233f3c7b18fbf08723eea35ac75f28ba1fbc3f588790fc21b345af8beb184e4c345d046898b7200f45b145a9807a23e22b9c3571afe06aa2adc49b260915466478977027207da23bc7772206197435a92ba882f05146da43e7a03607021abc3570ece16140c3835b0fc50d5e982835709ee028c0bd80450a4e05141d1877d0b721d9c2c29243203a1c5c9b784f1065e24943788917292617d4196814307ce261c6fb43e784ae2b84753412b8256126a1abc1870b0a40741aac1330cf10b8e36e93d483df17342e48bf91c1906be0fc80b103c23f82014caaf216d009e0138a610052298c2a88a6914be0b8c0d781ef082e0f9c2d441ef90221e444cc802714c202ec52f82e3035e072c0694027804e07bc535855114d21db41aa41ef93321f240f78a6d14be0b0e1a186ba835f06bc014c9990a46297c534848f005106be2a88a690b520d5c5358a630ab606bc52f81ef14da29bc489887d10364ce20f7c55103dd06be4cc81af08ee29020d7c55114d21d9c1ab8a6b0ab607540388999004e15cc1d88527229629b452f851d14ca1a243e78a670aee06bc7579415036249ec9f28a5905862af23e7c07114c6156c1ab8a6b0ae60ec4013855114d21d9c0ea914b0a3a1a2453284a514be298c2a88a69009a0f5c2ac91890b62464235dc2d316e623fa2d4c51d14c915ce2a88a6914b616a44cc82d3067a23fc5b98a5e86af298c4cc8a5f00f629042b98a6f0d7629943e7835716ae29b21abca63133215445348a5f00f62904038857314de1aec53287cf03aa0d5c52d83b10242340ca55435794ca046c19e875b0b3226640e5855106ae29a23e7c5991332072c2a88a6906660d3c1a48a6d14b61d6c08d83579176032c9f6887d1076068c42b835702a2128c0d78a668d77154428e8a688ae71544534851d0aa229a42b985a98a4e29b22b9ca6528d226622adc999090a297a2a8c5a5136e00a223bc07b14bd00a64cc81cd08ee29bc16488510fea00a45358a6f0aa254445364551804e1a3a23bc02914d61d940138672805311dc53686610b4a0d0c0144477933207348cd88510fea211441f847714b619842d28335005111de3ae847713320b4c70e94b288ef009c47085250de21bbc5318a5d14ce1544447886886731a8c385902c804f0ce4535865314b2194453089990ab6009c5368a5f037e191439f847714d2147453286ad07ce540498c881f104a296c41b87cf0f22140493f819303f2491c696807b148111de19c8a6b0ca629643288a611332156c0138a6d14be06fc322873f0eb2501c9988849108a01ec43c9237103a290493f86bb03f21034696889e8673156c0138a6d14be06fc3228b8910de21344cc833908ee299428e94c714d1156e2ad8a5e804f297c013855b85c62984328848314d50b8e23c8998804f009c0f7c52714d1009e46585a5004e0b8c53581ef0ae6149453142e39332297c46582e30a3e24ec532855b14c10b8e3228999039a06fc2d440279332073452f88cb05c629aca71884b10d6147c532855b14c2197449d8a59004e29ba171c76113321944530865314b2073452f82e310d3147c53247c98916266219cca610cba296405c8339146229a219cc65d14b2194453581bf0c8a1cfc28e8a5f14ca2e243e4886903f221e44858333100a0ce452d4a3194c2194453581bf0c8a07345c98a5e8b5316a453749b794d212244cc49b193621d7492849b1963a1d5c58f48398c5a098a3f4d18f230610e48c547318882467225fc7311c4d10768f480d4805700ac25f89bc805710744d9802b0a3226d220ec343083a26e433a846b1042453c9a3939323c60df41bf838f108a26fc4d489ad132e20743b288951a2648b432889ab136e35144d844bfa2fa1076015851d136900ae33a846b10424be4010802b137a10743b68495097e19cc4d789b113561fa41f389370d7626cc40f88371462128c25289b70b624ae46aa8eae883b00ac4de867508d626e476289bf0eca19cc95e865113564d1c4d88845103a20e420d841d136e4164a4d89969d8b00ac4de88b1137100ae3b48673257a26ac59d89bf0a4e26e43a989af0ca200ac4d84b3b8ed2421433947e9937e19d459d89bd0ca226c432287e8967726f4356887d1d891fa6235883b0fd22cec4d750b98b3a0c844bc4277806651aa13ac1e3122a09dc13a88c312e508ae11589f0a137005c00f8088819301740644b9b97460afc50c4a7994f22e6a83aca8b15253c368568f0d04763fd20b8c1c502e125a64c389689a6b34d486b4f238b3a0c8c5b44a8b8aea1574545441188223c8c88a84132219395e3938e568e4b02549c746058b92173439241f38c0a07ca80dc5090e25403e80d8f849e37149c8e14ee584924982694d0491a511b3e80786cf1ab539ee4b283fe94ff0e3c53f4ddb9e3640aa2abc55714a935c67728dda8a87092414a82ae836711a404f85430365358673d8d6a95cf0b3c6ab46cfa01e35c210fc6150d9d02f662d821f01790e06583838115cd15ce2b985670aca29ba1b8c37103652dde387870903650dc61b88d608ae7) (ReplayFast.packedGroup 6 0x148c973446388c649bc48589531432169448949538b4a232c5cf490b8b4a2e7c15f890b11962e8a231cb9f0cea1694231494f866a27b2489d26f25ce073c4858343285222c43f98a79109a492428c8a0c92170afc1a1839111622e1c53c8519173123866448a1091971d9487f48c980421d94215c695129510962158f47084922d627b892c915b0e441c78a568bc747442f1820905d9227e91b82a0912f47ec6878c2a8e9300744e446599dc6103c76e45a98eb61d8461641bd8cb2482c0d481b1037a05342d4865908c2183412944c7a89e14d42ed8c67098e31343a4488f889a5072437c6652972215a434c44d1b4d219e01d85eb003a08d4a52935d24bd215e2f482411c5e481492f483f812e008401e94ef122a0b1a399c23b0e65207e4f88041095e426c89f8dce8ba317ac209822082c7486c2e88c4102c51c4e3b695168df71bec2ba856915191bee7ec8c2e80d307e405892e300ca01a4163468b84a6168ca504689821e02b233dc739188e2f321aac21306a919c622090e2825f05140a1867b030205ec09792610042084c12c89870ce224aa33dc0ad025f051409786368cf313c48de412fa58e084c822812f04b1197e109812e8c6f084c72944178e5e1cdc39f8688875f062466984f48427050c10992c7016207e40a28258845b02c4116829f1b5a36346d48665057e375a116c3b10766055c058822d05b232647018dff0bce199403c422d875e0ecc8e58b9084270ecc31b822d04260f3420b4213828618dc39e8735076613dc109422d828618dc199822d0e7a1cd41d883b309ee2b6c10983cd192518de0a280b103f250f22c4c0971fa914de1d781a503620574464450d888a48c21bbd2ed144d03262a9855d1641013606483af026619e429380210192041c0ae83af195204344b391c50932230c292804d028a050c1ce800918b607dc36d850d0e72197c8ee83768a1b0e740ae868b145e0e741d7868b0b3a534431b91c08193149c06484a108c72ca424c445da83607da064c5250a3e149c0e880c908ba143429b84632092162443385619f2e4f8a231c5250a4e14dc0e880c908ba158423185890df6147c2868c411eba06349f3446382ba0e842bf937129b2118a2b0c5370a4a147c293815d075e07442b085890ec61bc4705456188ba147c0ae81d1075e34742ea92bb18b6149c29280c90a1a1beca8e89528a6f0744293851f0a4a032422e850d02ba0ebc0c7933b1b9250541be83a10a6e0d942b092bb1a3a316ca4245619b92149428f85270ac22f6c9154561914a0084877846126a6259c0df8a03008e226ca488a448a6f505429b85611d12118a2b0ccf318f61ce491584608a6f0ebc68e8659103d14360ae83af098a41242868dc909864a1c37d828b2606175468e8f5c8a1b13141d785370b1214d41bd846508c6347402985d327f243ba231c4611a36118a22ec0c90a4a147c293845d098a15842868d288ac313146e488a509860fec37d828b1eba4c0a286c0c908ba14340db851f0a4a1314824852702ba0ebc0e8853706f622d42eb450d8a3e1494262815d075e0744010850d12821c4c4a7828b0baa17347ae818d13dd117629391c5019214940ae83af03a211745a1899112c614342b0818f1cea13cc620862b0b1220fc9b88983005115868e283a1206e1584450445d81920ebc0e881b7168a00f433d40c98a4a147c293815d03a200841ce80a3031e34a405284c5122a25cc22e8e751882162468980c90cf71b744c9445d804207441ce80a3014a24544b9851f0a4a05740c785271a5213141d7845d0cf6162437d85d68cf705743b1857f0de2536433d445d8e72117449d8e4c907f06fc8c094268cf719ec2304825827649f240fd0871115206e9c08884902328342448c128fc704fc09990f68f9352c45e347a1881e1e823d4c061108513ae2f584eb1fad1dde2f5823b081a1cce02c82768e3b4aec8ea8fd0813f027c5a146eb8eca35f2344c59d0bae4e3448c458585a630fc47f455b8be613b419d4551a82e2c3a23bc92320990fde343914687a317b41e84371820e36021abc34115b90cee05291f285bb1d6c36542138762051410981f68443015c110827680cf1d9c19d802112be0dc42918585260a16e41ab833b0e663724a0d86eb0ab61c743b3816b0a3a0fbc683923b07ee22b4a558d9b28f6498403383331df637d48d490351d3635c47868be505ba0f421fbc73306e222b41fb43718e664c14a0d83570b720dc48a583f686e34c141b8868887ef0cec38e93050b721ccca0d86eb0ece22941b883f70e1605f42a843f78676506c2c2871d06ae1ccc6e485230a3a0fbc683923b06e21e4401087670e2e12fc49686ed07ee11da399c33b0ece16141d1937c8dd70cec32987670ce51ad62f787328ab71d9c2c286f10f510bbe6e482ee87ef0cbc2fa8c1e856f0adc3bb433ba60a156c01083570b721d9c2c2941b06e20cec4f583a3248602940c787170fc606c44a1846907ee245c2fa85738f2224b423bc3051be10dc62c2857320390cee2918585067612fc2ad8357260a1d9c2dc818f26de0dc496a8dc906ae0cec1ed85850ece1c5c37584c70fc6506c1ab93050b7216140c7815d211e3bec44b8df516950cee982855b1b92506c0108357074205f48138d7f28f61a2423b81bf08a6115c32c865d211a40d409089632942)) (q (ReplayFast.packedGroup 6 0x3ce21191a1086a46b2057cf5f146e22d46f882f9221a110488b40439f6a04947d881651f6603cc7b480431db600cc8098fb700b63eac05794a50f4a001c96485cb08723ebc631923118be3eb2057c0f31ed2016c7d580af1f6d04967db812502cb016c2798faa815f09ec1428c7f1ef9010e0588fb700b63eac0b29431008640a47d984391f5e172c057416580b63eac0218fb71f6240a4092c43f1f6503ce0b2805b9f6e016c21e8fb080b7049476d805b095e3da47c18fb500b6049476d8fb70cca219c7d6860d10d2077202dcf791f6e3e0c7da85ff00b63eb40798f690de610dc3d287a71f5e1ef48f8885d0ee21e847be94531f6103ce7c18fb71f6a19947bc82290bda260c7be80f30fb2216c104c7bd23e21dc2079cfb71ef23e0c7da84371f5e016c7d6840f01e611347d840f39f06049476d8f791f6a016c7d6840f1b4e4b3c9c38fb10b92175428e851901e6127a02dcfb70cca08a4202805b0b42144414f885b1efa001c4368437088a0f7c7d741dd886e3eba092c12508263ed2092c1dd1ed23edc2f68f831f6a1994220843713063ecc7d78f7d024a465c7bc806904921052092cfb71f0610dc7d7809700e20f5409282590e510496058877d00e207747b48fb708823ecc21b8faf087a3ec40238ddf012e02a40bf8185130601a420a87350a1a0824092827f08a21532286cf831f6e3ed42208fb300d210dc7d7866528b208647d685d30a1a215a39ac9930f6110561f185c90b96105410a47299d7607dc1e641dd9f6e3e0c21e8fb1003a08cc48387ab0f0e10dc7d781dd08823eca0eec035111e07747d645a19e8a1442259c085029d0ece1c7839114f90b9e13282e684db12cc2dd426b84da09ac144437384ca0dcc0d8881a82770214043813a8763362ca47430f882646ba116d0e90bfa4362109c5ef0bd643d20d5d2c5094102c6a0d80b119561efa058c0b1042650dc0d58cdd1b660a6417d8db88163321439487470e6a084c2d09437035602c40a68673061e0a6411684131942326417d8c80861f1d1c39a86730f8502c639e87470e6a1d0c3e08213035650dc3a3873507620ecc14c867302ae1f8c0588e09061e37922d0c2130b411f8e1da8ce505f637823e9c085010e00b23e1c7430e7a31aa3e0c67318d51efe10981aa89931a1468a44538362057c264428d8b6213a4a0e8453051a14a436d867302290a3627485b1111e1414a0e84530a161efc1468455094232d465247bf96ee39623d9c7090e1e168a32cc50507dd180636e8d78884f109c271c5f507c5109e8ca821b0492093c86b90711e9e015c2ff8601084e0a743e986590f3d109e21384e321311e5627482e2884f18041278f4f084e00c48ca824920e2015c86b821b14362df232cd071053a07f43d987c10cb2260c84c4659853a435c00e825d11020ac46ef91868c03093c7a790d7008e033c8c7842701fa09248388057003a086c6bf91951306426414f8b7d0f6a1ecc3c387c11102461c4bf83c9109d16d6291849e884f05147e142878a0a0a1a20ad2d524610f2604b844d015212641ed842686cb1134918428789b23fac0128cae843b185c57d41fb95e20b3450641db838e2dfa0d1cee11c463b8420a865882cb47dc7d540e18ad6009a06fd0af1ff2059418194951f05033600e9281156902be91884512a0e474c5a1408f8b6206344af407d922e1c5a017c09b12ce10a2008c0af005e0044143843700fa023c00b80451f8217bc18282fd0606456c887913328f60d9484b828501bd02be1438437011e01f400885ef019a0ebc7e08037060a0bf4181915b221e44cc057909701bf1a1c0c681e719a651ec7068353043a1ff2066c01d21a902be04a818d052e02ba065c0a91b1602b2047c4f300fb0a1c21b84392836464a008c287086e10e4008919323ee412a008c287086e13cc8188011025e3f02008c287086e242c8ad801122660ed486a4011802205347a640118666260c84b808f03b6456c0238e6b079200c4253942d20de086c02b90d51b260a7c3e187bf0f0e004440b807d01be038407181fd03f6032c06681a30c024f3a273c5b50e1e1642143d41b230a139c8cf8441234a1f8c7e68969031a45a41438305207d0a1e0b584e91306427c143862d0b6246143f18fcd007217b4a0e84a10cc219444b591a309a20394082879510ca190c37e92f91c9925ae2fa84e90d0a03ce079867292d3506c8c28441234a139c8cf87e31f9a25a42d8895f060a45a24b4d03f008e02a404985b1283a477c250495f8e2a437a3f1c189008a3a743f144e79c0a4cec702843f09ce4692485c29917790a1e13d8287177a45a2412c73f12151cc6109896a88ef1df441241e383c611da288c5e924bd0ade06382b6884710f439843718e8625a20d3c1a70a21047608e837081830304211495387aa273225ec4bd04b5195e2928656864f1cfc193490b8e8625ea459c02121e1087610e8aa890ef0df46d146778426340a296c2130a5914460db851088c7122c2398c0886bb2e7c4f884630cee0d745cd46778dba2d5a231c67708c64b9a33bcb9f0e2627c21aec46325ce242c4a98a0d0a4e27c45cf856f0eda0e443aa8d9524de0d0c28e8a790d5a4fb4420887d10ee064c41d887309fe0d7433b87011166128ca0e8a11282a27f24a9c6fd0a4e1474500926e92270e7c1ad490b88c6) (ReplayFast.packedGroup 6 0x342e285bf0b860f641f88405080e202440a841f198a050c47a8cf9107e29b20d6c82923f206b4554ca5f29e2242c662840514f906b641491f9121606b466281ad105247e41fd8d83095e05346a483031c512a962028ece8853345c2144537a92a1a1c00181e50bea4b1ca3a804b29b614dc9ea834b04d650321fbc3f70c212a7626794e694fb514453a8cc48cff19fc07394c894c324ec2eb49758a0e1c3c4ba41ad880a29840d64a79815204c409e88f894eb166c2cc94e494df3a142208e8e94db34142208d0c94d733042208cc894d3386c71d83b51b95299e21b8ec09183343421b8cf8907f53bc41f8a4108a212622dcc01d1b7d0fee2cd85991ec9014e282844d07f62a9446085b900a52996735840d194d298e20284131d0a16246604a61a41e514211bc237190e090c6a44237847208dc6624a5f880a514252ec45112bd296e2f3822528e1242e2cd859900b2101c1f5409f803a08cc0f4409b8136027a433c66510cd15360c2817f0e8a1532261c011235d115e485898708ae126c32984c294b337241f74a57a67618aa261cba72536130a518c52314611a7e34f83fe9483148c0338a318a4e1a8a517c1cb28251e1e01088c304ce1e1a50fc76d0ce5277e0108087010a1d0a41ec02108aa018c3a14787922a07022aac1c50aa91d663c38a1e8e570b0c2938bad0eb21cac5d747598586149c5d6876113be2e64247851f280e2eac422868f103a19143288ba501764b72395c2c313be1cac53a804d1716124a395c9df05a60e3c3954479803a20f2161c9df05862e945cc8479176228bc5d68759039a16bc42887f514822a745668a311b2a0934a888bb2946328c44ef4a4197622e645208bac945f2ec428e8bab0d5a28bc5d989df00ce29d4522c1c506860e3c6924a2f93be2ec428e946917550b0e5cc8bb105862eb45178a4193be2614518c343132928be1618bad17322ec4517903313bd28be4658a2e85870b0ca668bae8587277c5cc849105862ec22a4c02d09761522517c391176525962ce86ef12c9183e9b7860f00f9286e0a9836088a7071c01340b18162114a263c0b1098d28060588c5c882f02c420b483f816220fa2a6c0b10a99027e058809e813302c404c433981620ce24f8c0b1217127be0588e7a93d702c479149d58162398a4e4c0b11c7915060588540936f02c487b45b3816216ca25ec0b1097926660589086930f02c48a4497f816235d2163c0b1058d069e05881a692f702c489b49798162347a4bbc0b11d2525d6058902e92d702c47ee496981624232318c0b10c6125960588f8c8def02c437b4195816206524b1c0b11c15195e0588656864f02c4193495f81622d0a4abc0b1191d25060588cfe927b02c44c342178162085a029c0b100a524e605889648baf02c42eb4931816225e2492c0b112ed246e0588974922302c44b14271816209c2485c0b1128123e60588938918b02c449248b5816223e2440c0b1118900fe058803e8e8b02c43a2471f81621c7a2cfc0b10b3d21a6058891a8b3b02c42ce41c181620702432c0b1167d124e169849316710f9e05883e68e673bd49128dcf0e6644ec89e47338ad22bea374c2f506063e621f9c2f506063e52109d09d1ece3e1c7c88ed504261cca1bac38700850d66058809904f109ce2d890f2817b1b7405e420b85062acc558837f276502f605886970ec6206c010851f041602f42ce859f210e1bc41f994351f2e09cc11386e9247a0d6205ec527004224ec34b86931246082c28f88650ba602f46558252817b470c24f923d06ea02f2432c527004224ec8e1849f0d2e1a4c491820b0a3e006c3198cab10ca226c05e486584a6082e05886930d2e1d8c40d802104161ce449188a516d1082e058802110361d8c34b869310d2147c95d85270d3206bc2ce90870d1a1bc41058205247a3dd424f91c32381082e139820b042222040438864910302c48f6825b0292050c09b89391559082e009820b00c207d42c6835985060d62434c0b105d64594378801f0b3a248c5b448659956096a40fc043215e0c0c7fc481ba5621a1c177804d01591ff61d6804d074d1f8e05881d112711f6616689d48f87072c16980bb262623fa39ed13d15f615a457a41478162051ca47448d972618542468e56802b005439e445f8bd6117a3e0c39d04ca1e1c14d47bf873a0dca3d0cc7509311e1e12481ed03d60b9a36cc0b10db11dc6100939d04ce24f23a3c5b114411d0e05881d116691cf60128fda8967161c0e880a302164a4c05284b300591cd649889568e5350d445046f3802e0b8419645f78b460962286c0b10c66421a1dbc44d076d108e9468ee2881f00f414243df893206ac2344227844e08fc48842858162052447c423f843650bc113423185c201341a8422981622d12112c227029a089c11885f70162089c10d8231045208fc112915122660104044805d086e450441f8441229908fe118821b044e04bc11490631ef6491414c830120d108a6114821b044e207c6de42298436089c6de8229047e459c0a6905f080a47dc82e42278436138c113427f8d0a33b2074c0b10302512472382a701d200220f7c24903de07d20eed0cf03ba35fc8ab41dd828a0772135c935040e09aa0eec3b52259059671f8ddb060a05948c791831f7a10e4092918a82cb03cc0928fc9086e3f4a092c0ed09e9))) (q (q (ReplayFast.packedGroup 6 0x39dc21b8e8e80fb04bc0068d7f00fa2374189830111e901f60068d7f000a04bc03e8cf51c6e0c0470a407d80fa260c5a0407d820a01c40d68413001a17d403e825907c501f62fa8d7f008e077c2cb85950bbe183495d806d18da086419291d518461a1c2db851b00fa1a820d6c0051d16239c14681a19d8e11047674105800a041474588e7032e3312082c005020a068465688e9191631b465984371991068608284af000a35b44718d870b1210dc6b941058342260c08241a1800a23cc6e2819719290416002810511b636746d78c910b1210dc6d04105800a04147478cc911aa065e1f48180820b0a7c0fc823f0bfe17a40068d7f000a065c0d082090cca10dc3e8885b05aa296c30f8a690d8e189422080971d760b0c2748a6311c900362fa8d7f008e384c4c191ed04f600346628c95194606b46488cc904fe05148fb879310c6179c31686651976320c653864309a2039401c8397020902062688779111900360e18047094e17d46bf85970b3200342658081037209fc1e582e30cfa06ec07284b1105e1dfc0ec8d5905f6358a0ecc983008e50b410d80570bfe506c6df942b1b2d06ee9648e5e810300340e184d10376020413f8ebc8377011c253827f1af5020620985e909a20f541e284cb0062260c023942d043617d40ec80570bfe02043c4878510c206ec33e86850b8e14f43168da48387260c02384a7025e070c6848cd519be336c68685e9082619948cb400d808e129c006812f0386342466a81b519bd070e2fa812f259233c2006c5f5008e47b413d8983285a129c6bf800d0372506c4c18047094e35a46df8d9704fe2df472f87b5105a539a0dcd2c91cd5003610d8005001a104c74588e71b0637746d58ecf16820a7c21b872b1d3e11341db851509310036018800d100622341ec85ed1d9d003601887970f8a1e24040800b001a015c0828d511ac6361c1c38838835b011c253898319163254648820919910606010803d122a523c520883d093104ae2dc8d3e81bb165c2cc888d0ff247c441384ab0cfe03746719165061a0c740d6400f81de0114007802d03ee04aa007c04501de4c5c00480aa800b0604002941b03710016007818103860014a0d83f11caa07941fd83eb1ad10796404881503c90fc60c08005080a0042002c181000a070e0e18405080e33120e1d41b14c900160c0941b000a06e65528e70800b025c65e80052836166c2cc81b907ee36fc1f58d691d760fec4b0880d1b2e1dfc14b81c31eae0c3490d43eb8286053425783f119e106e6007800509ba106c0c08405088206e2002c181001e506c0028e5f080e32ec76084371d2e20fc2208eb6830300140c08dd32836397c00783eb1d2e3b042208eb7107e32ec485800710b6428c75e43eb800a0604a0d8a671cbd079621c95031cca365c04783af130638c467883051a550606a0d818103ca329c53a8e71000e216c6df90a31cd507960c0800f28360fa401e80a91482079401e83e90152008426e85970b3216546098c2f18361264611856f0a1212ec7328967058d079601e83e9015232f42cb85950746019c6119369094106060c083e9197a09ec0f243e98122024c4af41e583ca060400783f70952352426e859b0b2e16644838e690f4a001c3b983eb07d253c400585c109a6107c0dc44a98b3212bc4c18d831b5627dc6ee418183ca060426e86850d4a1b747148a7d198a203401a8789242a086c1f1823683cb060426e86850bd217f452f800710b6079435281bb0d8e1b7431182371a42527c64e41e594be001c42d85fd03021374342800f07ca00f41fb80210a2249dc33086c70942126c6c28067088e112405441bb8d4a0f8c363821b0c4506e60dc8e9e8303137400781811d9e004422081b9898e3b1a0c0c5f50b961374342800f14be001c3fc81bb1a9a24240f28ea3012e48ac91881b90a7e114426983e71a1a060498b41e5886a3b2404783af1c920c1468641bb8bea003c21b844103723a6469b808f075e38ec1828cf88373297c40687890bea172c26e800f098e48ac9188d430a7e114401d895f037629aa007d41b000a23ac467800f0b96235421b88d30882513c472400fa83623ac007840511cd003e0dc88e903ca001c42d8005119e506c47588e70bfa0fdc93b86c7001d0fde10d87a9044d003e26e8d8511aa13743428437001d06e6473941b11d6242c003885b080e001446784dd0d0a17f40dc823b0486235c13f88dc83cb506c4758a5f11cd003e4698441012e239429a8975198d0016a0d8005001e33c427881e4801f003c00294e7105247e41fd8d690b3639ac7178ca7029a12bc1f8ce0f060634aa007c0050996079400788eb099e39940478e3107e237b43438305060234ac1e58e0e87e3001447584cb03ca003c2678e65011e0bec71841e5800a128c1f283af03ca05140978e0f05ea34aa0f2c0450b2e16642ca8ded000652543088d3b282a290462b41ad9a663352007d33b19e1001600284cd09a2132c251800f0cfe20a48fc8aa8801f0f9400781ad03ca242c00385fd10b6101c6868d6519bd07962cd85970b3201141d78dfb03ca000c076949507ee34eca0a89671875049646f812511c906b668483af1d8d003e0078c83075e3302007c14311ea341441f88c0800b00143fc8007104e539c55440058b36165c2cc81ad29ce12ac254800f000a) (ReplayFast.packedGroup 6 0x624052829b1b161c24387802100ce2454163813f1a2633ac9d882ab244a12744f88a36827f01bc07d802f0e1e019c87f83cc81f70e8c14d806f0e121c3c2a78333005e019c07d813f030a047c126859d146a2f1c3558f53254a21f20c2c96b1b9904fe07d83a31b160084052806f02fe061407482550e8a00b414d87090b0e17242e985d504f241241708dd927aa153449d86d881f703a412a806f07460a6c3848d131b160084052817f030a1d1401681890e1e161c2bf8a01036e0aac2ce89f101f6141c4c340e980de0e8c0c2817f014a0a6c6c587090e1e161c01780210f6601a40748269054e0aa40ce813f10d21674100882481d3085463c89eb097a047a037c06f0a5601461d180a50536156c74d802f014612fc126827b0042019c0e89045122a1cec0c7874302be0144030806d1d1211a46f884a123862f748f582771eb101be1d1802f014612fc12683330042019c05783cd146a0d3c1a48bc702ae1d6c35780e91c2607ac48a810b0e8601bc1f286cd10fa20ec98e8bb50a322614501936c821704bc39d40e984aa04d40a0873b021502be1d184bf049a156c0338d1305624ec415a873b052a03a4a4a849d238602ba0f2c09d21d610ec879409d813a433c21f90d2813b10f475f402f874600bc05181e50ab60084033816b014a245404e829b26e217d411f8231036205640bf84bf049a08dc265947b03ea277c26e84a11406439484190eb219e3e2c85580e707a108de1d181e5005e08fc118938d23a508c60e8818f0afe161c107d38d2455027604e86330c72083a10bc5872719083e126855b00ce08da085c9df04a9027601083a303a200bc05180a5122a085c2c3869d0d2a042c898873b031e00b44b9809d041e226210bc2950746074401780a5042e08c47ad818f095a08fe2ad8067119608de25089cc84630084051891504621d0c1538d668463080c0428254842f0794197829500420e8c01780a3014a2454033821719d608c400f80c3058e12fc4a3820d06a23702118c021122a07443a1813f018e089c59e849d1541085e0f2825d00420e8c0e8802f014624547ad83592092085c016893504622b847fb8f81060a207a10bc1d1074600bc0c781e5065e2724113857f0042028c48a81c100ce1d140628dc1167a0ccc33684fd149500be0f281d10ab60e8c0108067021e041c086938d005e13d4051817b097e245412681c112ce12744e6402f83a200bc8e981c1014624520f2c6930ec6008434b894b022a1a4c3b180210d2e252c1d1922d0ab6019c50190eb219e11048738709139a298491d41d9956e0cb20ddc0870451015e02b946e8373240440d8341066a2ac20d6c74112f506864e0931b15c104fe15382168257273c1668abe824b52ac090803d13a903de45a899281bb04843a140819bea39b47c7407d90221204a85405389ba0fba00cc09101262442007c3e91979003628583b6800b001400c800d2836393a006c00500320034007814519e9003e00280191d1601f40408e8114de001400c84dd03722332006c00500323a2c466807d001a3a1427483af0375003600280191c2a0034698800f060633d2007c0050032014c03e83d5119a01c465c8021086a39dc04b800e80a7001400c8e8b00fa104c0068d3104763a040d08081099a33d4734804504f63fc200cc07d00e2003400c805301ba235c4738ef311ba506c475841301ee04944678081099a23d473482ff026604fc13d852d0625049626481ac81ef0374473807d283623ac00688d700a6237400c88e509d203dc46785050992131445040f7810223d417a812481bb03dc06e805300fa01c4006859b051a04ac0ec8ec71c523af411b8303099a342427884351d3e1134636825715f90766095828d01ee0374029807d00e200342cd8413047607640d08e99086e3b220d0c23b082600d42cb85990342133444687f91006209c3c48e35095507662268c6d04ae2bba0d0c4351d2d04ae14680f701ba01f4006859b0b2e16646a48d3d1a86104c04084cd199e01142788c03128a303c60883f5089a37a207bc0dd00a601f4038800d0b3203dc6a48d210a0a177c2098243025503de03e807100a603dc2ef88ae81ef0374029807d00e200342cc80f71c5214142ef84130257095c57940f781ee03e626e865881ef03bc07c830305ea338a06ed41b001a34ac0298e0f060633c406e80ed05ea37b206ed41b19e213c40298e0f001a34ac17f8cfb1c61014e03e800d01ba1b74a0d88eb1cd634ac14681451cca33c40298e5f153a20bc3d6812a80a70a3434284dd0a0a196402984c1003e03dc970869e81bb01f400680dd11ae239c0a288f50102233c26e8505098a0bf446f40dd851a03740d041c388aa244206ec145051a1b7403e81c303b2020468284cd01b9076603e8413001a340469e8eb709a640e46e941c389ba141432c8529002e0094082ca41015101f603e8105029a070a082c005020a327446e81971c29041603e8105038723a40028cad051a29aa082c00d020a235c0a181ad860623d2082c005032e53a40068005032e0c0c698407d801a01f4a1c8d2b0286053467883031c1d01f6a0d8ca6801b35fc006807d23ee38c470783b51b7d01f60828005035a04bc03e84e90386233447a8081119e1a142828cc711a610dc46a41c389d2001414681bb99ea020474081b9898e)) (q (ReplayFast.packedGroup 6 0x3b0a170c2c7068e0b549c982c3803a06e43a482c308d600741868ac3158a0c4c170802686270074562851906262aea186c749003a0b1c16a82cd061a14644e5430d803a0c34066c6ad003a2904066802708a6186c8dc431394820c36458812a85c338b4291812a85ab00743ec42c7859a0daa161c6751af90ad6821842285671c24387859c855b1a7446442aba41a435a154c5e1153e26e2036c40100da1522144c7b31115044e02594db005e044a13ccfc7042109d62b091c284d342dc1818f8a84af2ce45ba423f8396349211bc41d253d06862b48b1480bf4b8c02f81a084632b642a9856915bd08b67718edd20723b4a112c2e11ba90856318836484171cdc35b89ee81632e740588a1283c7255414441d7896e1a820ddc04514f106ce01780ac835b00cc6a041a7934e15ac2ba8a38834301744b440f381e61fa20cec943124906261f4948e830b0b4c9ec413f859a451209cc37d02722b9c09a41399afa0f34132829a826b0e3c52341258be613b4352411d805e04741cf80ac823b1a1c01792628217168c10a40f78346196c1828df2816302e451740958042247a01fc29d03ae248a017c10b03a202542c3810f0d2a02c4225802f0e161cec4bb80e8805f074404a8587021e112c085809509da3a6c28c84dd0d3a2324058810f005e019c0b5803f1f2e3dd424f91c3170243947c583d3219d00fe0179443012a1a7446480670942025434e88c901621a640e8810b007e00bc03380f70506226c0be8711244a25ec11340f796a2121c87440b1812a1a7401f802f119235f204ac03f005e02546be86eb18f9025601780b1012a4dc46e4947a812b03dc0e8802f012a04749c682b30de205741d0818f0e1e37248b28991024a346c190859c823b1a1c01787630d2e206c02681e3126102c60178021209202c408e82b30ba6172c319859f2719047607b810b01d202c408e871f0eca03dc0e8810b007e0084385817d015e194c327897b003631944028ae11a21047605880f703a2042c01f802f01d21c44385817d026a04746884135866606e405e81a0823b047409c8184816303dc08580e9209200bc058813f056502c639f87370042062405885f3236e18ec48c40b1831a1a0405880f703a200bc04081a7026a053a0c4c17d031a1a0405880f703a200fc017811d06e20d44352812d0be6296404040b1a09203dc0e8810b007e00bc03380b1023a0d4409080e90e221c2c0be8185064620841138ab91fda0e020c2c1ad18c9047636b8b3b017902c607b810b007e02c41ab8d108163047407b81d1007e4c6c8ea94ab0e5e1cfc058840e823b00bc82480f703a2042c01f811d030a34441ab881b263652ac19486c1271a1cfc01e930905660fe20c2c6dd005e41245a580f703a2042c01f806706a204840c280b3036206241b8872f0e7e19cc1138ab91fda26cc4d89342831306c41978c6513920ab40578c3c830b25a4074413f8a1a4e3207bc107288a04cc0c3936f02f6061c086810703a2042c01f802f004223e4398892b118624f46cd813f26e201349c680f6827f510ca3d8331044e082a09ac03d0451042e01f84e281f74a54949873b13bd00160028854815f1c44385859c8107061c14140519f1608b478b90d9288231bc041403f805e03ec39f803f074201441a4943502fa061c38587111956074401080af026a042c0a6825502721d0209ac3490cba181c12a80871f962802057c0fb00a20d2401f817d005e32ac0e881350cba181c0578254826b1a1401780fb00a200fc0be8cab03a20084085893307ce0534156825482170d243038255010a04d449240fb83a200fc0be802f1956014438888c50e16167407d81c107420ccc1be8067049a042c09f82550a32142c49e91db13d6031c24e91c314ae226c708413f83a206ea085c1d10e222314385859d01f623e41a4834f005e1b143058d8881f70d3c1a4813502461b14305825480df01bc47d8ffa80df00ec01b8f84807f00bc655802100de05ec07d803f1102096a01fc17b020e0744048803f04b503ee0a2806f80de4dbc25f802f19560744033818f0e764a4c0af815d02b2277c94a834f01f63ab49c682b30f620d3c15d8fe881f701bc0e8818f02b20574a3d936f005e32ac03380fb0e3e280c2508a3681f70744037873b2526277c28c9295031e05640ae947b097e00bc655806705661ec414189e501f61d9484780e881f74dbc25f81b316ca126451b40f783a2026413a40e9987a21dc6e88f6680df161c0178dc902fe44bc384870f0e2a0744033805106920d3c9c68cab22ca4124159806f015f021c09a822880df0a0c12a895719d64b54243849d146d0146028803d27e901460178cab005e02ac1f4825a805f019c1d1855b00de03a4017825311960a6c02884a1140612b471f87b905fe376a017c0e9005e0e8c07b84bf00a2093405783cc81ef008407483a3014a01bc6c5891503a20b1c0c4817f01ed03a6037802101d24b1ca178dc081d301bc4ff83a3004203a438780a3021624544ef80fa81d301bc01080e9095e03ee0978dc081d301bc4ff85f503a20e8c0108259010a250c0a181370fc612cc0c7802d082e0a543848e450b3a224c352893b0a9901be037858701d20f2c07480fb03d600bc037870f0d0a1a1c34988c5023e0474461854281f7138c074c0fb005e03a4112806f0746) (q (ReplayFast.packedGroup 6 0x34c58f820d00ce0e3c52a43378392034c58f813f16160cdc1be822503922c8c0698b1f00ce295497d87f30ae20e0691789bc866f29041c0422583922c8c57c84911379083659380d3163e148c1d041c9841a2c044de81c901a62c7c3b68af9257a2b54411878b103a540428e8b12841b034ca668b1e839326f40698b1f08e65334580413f81a6148c58f40d3841a034c52a813f15da054c0e48b2707161d4c46889bc827f089456a81c9164e034c52a89bd017204fc9a7422583922c9c3a980d314aa23dc1328381072e26f496a92d7160206a40db80c3017e11f471683330742249c0a78071079d07260698a550b4a0894591839503922b0c1cf90d11cc20cdc64b8557071e4bb219bc225164626f40698f2714a907260698a550ad6169411289b11646034c52a81c9066e214496543378fea0cda1cacaed01a629540a98383137a169411289b101a6234452a422581a629544de8761044a0e541068761137a034c52a86f1073e39442bd838f16320554468439581a629545858567041a26f40e492af108e1e641c793fd25522bb409f8653121908965768383114508360698a5515860e644de848901a629542b580cd039208349aa80d6841b034c52a819b21b5034e0698ac3019a26f40178b27072a097a069c9bd078a39841db802f164e23dc1d189bd079604fc32983d10ea22b841068121127e4a2c0698aed044a1efa069c071137a0734164884b0f1a21143f086e525fa034a1e8c391164d0f2e4de83c5805e2c9c1c8825e876f12244de43a3937a07340178b270ea612242b485ad10a21fd4199942887431bf43514381964e2954591933713790dc6017873286a7124435d434789221fac91b87f30f1e192493f93970fed0c9e8fb825a85e70e9c01783a485c70a5c7ab405b86060bfc02d42c5871e2a4213fc49f04d7470c00142698942000a131cf152105082e7fd8ee908264012103c9ad05a62baa0f2c2d3189d06f6062845b037a0ffa0ecc525272106be34282c48317506c65b4113815a00745af8b61138a29045ad93c51cb62e1c4588b5482231aac11f4109819a04241a78e18821304240888056821303e419981090722343c0e787f3109a492428c9402822300743ad80f9066600bc0138453090e16bc42887f511b1042607c801d1162272c1698b7081f300748af40ef837e1b6204cc0210222249c084809881171d8c10581ae80af00746cc40518dca0b641c483608097054c9dd403585fa3b52014cee71802119a00bc687023a1a9a001c0350006012c02b84d9002d000e025802909b6012c02b84d91f16000c04580ef216e0e84262850509f2086c2058050805300a4077c0ef00ae363c55040ef84fe012a02bc04b006a136c0f240358006022c12d804b09ba3ffc01a81d91f15005e0778016806b012c26f80ef00ae005e34281128007000c02580f9002e353c01a4003831643a4001804b01163c5c103827f04c6090c85b42638006062c103808b1e2e43a486c840d009617d402884f92866014a103cf8b1ffe0c0c85b8aa11f16132c1038d8f2921062e9638057828a015a001c2e300063ffc07e804b09ba062c2f9826b03b30bf46668aa1023a42aa0c5c04b09ba0764001c08b0316000c874418b89b6012e02584ed09d20792025d0e504c60c9c134804b07463e2a025c4f7219e13348738537215642dc02582f32189012e025818b0cf109a619382691f16015e02b84f7219d09a67ff832701fa09a2193c26321ca05147c584d12676433a131c26305c73e2c27b814504d7433c04590e90006015a131c0fd011643a410390cf0006015c5508d8f03c9081e2f98d5d03b303f47ff8aaf05fa42dc17190aa81170534a1c81431f16433c02b8381285d015e01483d5075e079201ad0cf12a60a1c0f240039e2e077c867888d0ff21ef41a38f8b00960dc485580ed006a42dc661905728ea4b1c2fa86870006525413d826b064e22cc10381d906a6178c83f808b0c52098a01ac04b219e2234209803503de415c113805686e30d1c7c58371028a42da1b8c2f306e10d1e07e83b701fa433c78b888d10061e241e290b71986260482b90d925760c048628687023a0d1c28b94da878b17d43ca81e4876f3e2c85582fb06e10e8e2688d5d219d0e8617b90aa8703093c85b830106e335fc862436b824237621b2d3e118610d6650b82d318610d5e01d8de2806f00e401b8e72868f3e2c55782f716ce42aa198c2bf29650cb624284831479068650b8a1914261ffc4cf4019803202a2064c0c903422c6a194c65126e50c967ef8b210ade2c1a190c3210abe41d2190ca8b18510c4e18e86f51fa10c368a1910685c3012406542c7816628ba15dc2bb04b5026604c83f88587149428f928682570b8409584f31f3904ae7d482c3062643f476c8fa7082604ac3fd885d05c20b1c7d18f8121460c32189c2c71f460b8421b883f1f410c364478f9e85c33e94a0d8f9d08823ea2163c2e11f3a11ac16342e1887a3ea2163cfa91f4610fc2798fa4858710dc7d0412b8bda0f64265933b1f3a10dc220843d1f423e947d180970a72377c14685d70b6220fc7cf8ed91f4e3e04332886f10ae09342228428819b06cc6be80cd0ed231f2066c2c3003a03345618ac5003a26a40e582d5058e04aa16aca4101590b1ea899248819b0b1c1a382cd05aa0074170812b019a) (ReplayFast.packedGroup 6 0x2442108c1b126b500a61088065005107161b28a16838307047908f248383101c20991108277470c0794017829214941258c5b010a01040ef85f50f6e50d481b80171cfe04ec173927d06da29846684133826625620a8c03d07d20412099c6710555030e1aa8b0902a2294c5208b1d01862c5c4dd8133164a1b8c1c88626826705441cb40c3937605445298a41163a07340e8802f164a057c0e29225059221443fa884b0f1a1d4c1aa8b090aca008441188a715a62b0464b80a3014a2bac48a83850382476409980c3066601c441541c586aa2c240a88a5314822c740178b250aca26ec0e6837d038a03341e68c9b15d61b949db41c582a2294c5208b1d005e2c9412f89ba82a30e9c588815101a61ab452289ba82a30d4c1aa8b09074e2c442938b1d02d60544592853107462c5c2518bf482a30d4c1aa8b090a4e2c742b389bb038a4abc77e838f108e2b0494c8799079a495c0a885e486a70d545848527163a159c575810306a50e9e28e83a6876f1d6c1a18a82874f0d545848b1d0ace147c7f380d287473bdc4188f0686ab14940698355164a148c58e88b10a322c421ccc38f20150d561aa8523163a4894017917f14a50e5e0178a5286ab0d0c29280d286a74a9c91a92ae867b18ac1f4803d01560a045c04185830a3b2a194d1cd17220afc50242818c5600f41f480a90cbe05345208bb706520a0414c83b508110ca62428a0309020ee48dd428185020c0c7e243259b160c7e004931685df199400e80e083c74e7413381e285c711ac9128329167907be0f7801320ed095e12b89d1090a2d7212bd4f3004e0c7ca798027148203841c8825681df15d491740e1819a03bc1a480e0847f157438040e1a11e033407781bf01c22dd44e881cb273e1aac1778b79068621045bd806705c608fa177c0e1097103be06682ef069e0c9419e86f101c22dd403382e301dd0cf65bc80e116ea0c940338027038e0bbc1998b4714662d348cc87ef0fd60b643ed87e1062e036c0fc825d22c103be0df80e116ea0c943b3859d0d56019c01381c705de0ccc0778d2516f10c9617780cd069e2dec1c88333168e2de4357823f13a10bbe5a380e116ea0bbc19e921085df03845ba82ef004e071c5a3851d0a4e2de45ef870d16f61d9c692908f019a28cc3788c6b0d021b142fb8205010e1edc12942ef81c229045ba40e181c20d0c19a8b7910362d1a070c2ef01c200bc2b48b7a85df38941778dba863f00bc5bd42ef9c4a00bc171427195363aaa0e4c1c908ae1ce42a541af9c7e10cc8b5842f22b906760ce802f035d06e600481d1031d06be0ce81af14820c920d7c1af0ad206e44dc81cb05de1c8413842ef8a4a06bc0dc856905de41943aa89b90396034c6f392530fd600143568519161d0bbe39381b9035e15a44dc81cb04e3149442080d2837329040ce41af833a29040ce80c9137e2c8424481af164a2c843b089bf00420024188837d1aa62b5c3298d4b1c7203341998c8d014a0a5c31f909b07f106be59089bf06220df4249419d833a04445718a4d0aea2c320cec1110a462782088c1af033a06e467b8571160e09c417789b90eca3c0437788ef0d3224dc0698de702221672177c0cd244a09a2138c1b9033a06bc138837d073e2ba40a98571160e1a640698de70eb637bc08080ff055a26e447888ed163a489498a8585016a02dc1a9892884e306e40ce81af0a9e33dc2b88b0713721bbc34c80d31ca22c746f3851905a615420dcc1af0ae2157c0dc852313662bc4584852701a60d0c1a941b98372148c4d98af1090a149c28e80d3299a2c0c3ad86ad15fa02ec7848ab9122604d41a1823e8373148c58241af833a29442938a49037229342ac8a4f033a29442a783d70a3a1bbc13881af1d5d09c6a0d876726460d6c9c6811d0c6e35fc6ef923129c23b4450f92d514ed06e60ce852314a106762d288cb0ad629242b58a530b4a158c4cb84890a4a034c45e84a1235e1104a0d879f2995064e199813d80123702098c13d026219da0c8c021033905ee41d878f09fe067c0c980d6826702cc45f410f8aea06441cb9326820f3f9412082351df1020e1c88a068013020c0978107001104361e68002820f061c14d40838012041c08681d1010605ec3c340838106043c658802f17b5020e087804d005e1a8a004c10f005e002402686a28013002401783a68013002409981d1020e04340bd81c1118609c40178145019a36dc17890af010606e2128c33506862f8a004c10706aa04bc004825083e302b406e80471fe2506c1cc802f23da07c42e692f91b922d3c05583f901220c7c6798969001e0bba18fcdc7063d037602380ab0122008405688a512862d3c017801d1fe20ee4a0d92f901ba2444753818d27ce0bc451140dd81ba2d221ccd1f70e7235fc3298ecd015a4f9c01781bf008e3fc418fc2f11a450bbe1778dd91abe0c7c12c42e3871e0e34013404b870e012a050c2e301410e5620690a2871711c43e141ad890a118a04fc033013d00ee01d81ac804b00943794381843603320f0c1e10bc50cde0ef87ce865b1cfc32b42238446117a112c01d21410836166881883931504432413f865a2ff2069c1c91cc208940e48b230ebe034c58f820d00ce29540e3838b07821fcc09f854f070104fe1c580d3163e08340338a55066e2be409f8b0b0ae20f5c99d91588717))))) (q (q (q (ReplayFast.packedGroup 6 0x280ca0d802f05921c5438880f305a22cbc4b285d3065a4e321f0d41b0ece147499185230ac2332c9c69231035d0f4e24d84a125aa147414b835b10f50d4e089942706ba0d4c1e9825b005e06221e9c02f004207ac66989330e69078e0f581ed0402078a1a9c35d06a63aa49ce898324d10d4e1e98113005e509c1ae802119a64b8c4ff8735005a197424d835287a735749c8825a82270d7432983d3049a0d74a69811287a70d74a6986750e261e841ae94d30e2616a497c88210ca6093475483d314262f3c4c68c2f0722072c1df8265067e1fbc158871b18350f4e1ae8653049a534c97c867508d63aa41e98a2d214e38e21e9cea9074f2f0471c433fa62209940d881b716824c3a192c4eb00850b2625081bb146d0b0e4f68a1713fa116450c42a78e5e141c4bc4209a1360b0a0f0ce1d02ba0bc20eecb07067e3d2c9764107820e4ffa0c3c6150c32034a0a0d41b206903ae2f380eb0d690436316854480f319d41e9818703c20a5414b902b22ae01e40a0948a80f30f4c0f0829722ae0a540868265231a000c03c879f03ba008412a820504060a9c3eb83a71aad078603c8b410219077603c800322ce030c1208f48830f000c89683d300f204341da9157052e2d02086c1dd021a455c815948b03ba0f4c192810d83ba40ac8c7810d00f207840c38bd3221a0bf41f1418787a60a5c84a902b231a179c10d8003003a41b412a82090f4a3f5c0c481871f7907860ee902b021a44b412d830307d507761e981dd0532455a0eec10d000646348c785e70f3e00740ee912d049241b44c19095041218b443183910c85077618081dd1f7901e603c82c9000501e6001829d07c20f9c8c781e1049e09248c6833d0f3e3d2483685e700f107861f381e1029a3d220f0c003231a19d40f043e787a60f84896800305320f9a1f5c1431f790f8681583e1225a0f941818fbc87cf0ed48ab43e5801218da1f1c1451f790f860a68f49231e45ec001902b0bde027c3d3885d072a46320f0c79f0482030a012c02503c10f4e8c78003231a19d417743d188e64e0a136c49b04d90f2e54782d3133d0a3e147901886df0c0c17a8f9a86c3099414541f38be207ca1a9c0970f710b7e49d859e85bb0b7416f8b7e868f072c0e389a4806f00dc7b542db805e162a168d1c3246203ca123d1d71ec107969b7871e82eb1384263416f88823cc209dc49d027503fe6e7827e80eb12841b740519eb222e4719404b80a200bc025405198a2012c03a8bef144e01445eb8121069a147c1e781152836304c27d833c80a3072ca12851f1885012e0e48a2700ea2fbc54b90cd03ca2fcc3f587e10fe61e6c3f787db02a6289c0e58021165605d461b854f00a2314407f804b17ad03fe5f987eb0fc21fcc3cd8153039605bc07f878f12da25c440d92b1182609ec16b849106c2036c373824680971d8c19a804b16661b8462187170d6e097e49d80ae80a3054c68c805103fb0b5c0fe42478ebe4c546a980d5016a02dc1308001273107f69588bd680eb072451381e51826091c03a872b182601341a78a97071e0d1c97d40759826091c10d81c9144e12443af81cb03ca25b44b8829d04be2db41c692f30fde1fcc41b87db0f3601347038a9717ae31647848335000201d40cd819f016a05bc07f87750a3e205c621831b06a607f212fd39b04fd091e0e4875f144e072c0f28b0705b61864168807b0e5630dc9d881f90682091a0e4ca290392030c19f8341182a0f444ca8c4e8393097c1f581c90a3e31120e4ca2907a2313c3b083d30e5607243f9884d079507260e48a9914520e3c19843d387a2313c27c825f07d628a47038bd9182a3e5c9d5878118710f4612f852707d5097e1e98c5304be1fbc43c875b07a24fb462243d383922a641c78a29182a149c1f08c4e87a3147c629825f0fe621343ad83d114520f2ea038c1484bf1d6c0e488d91531072651483e5005e31540e5875514820724627854f0b5a21443fa942904be147c1f5425f9452072c0178c550eaa290462783e50392153c2d688510fea097ca3f80c284bf29046278c15188a28a40e5802f18aa1d541f281c90a9e16b442887f51c962dbc12f8bd9275630e441a872b0796143a12fca29039600bc62a87551482313c1f281c90a9e16b4425878d001207448a583d300e203642948e07130907265148a41189e073400487610912072462585530b5a21443fa802f18aa0f8c19f83e723b20ccc12f80fa87cf00bc1c88c5487c728a43b08391296507265208c4f001207440af818f04be31540e4905884bf0df451484890ec2354c395875104be0ccca30833f052e4e7419a8bd8839307240af816915322fc41c383f507e2313a0e4c7af07c6313c0ea87670a3a16ec24d845103910f8e1f18a29039a0f942b583f517e20f9c23c85ad16de212c2f2878d10461caa1fac56b07ca0e1c5df43f19452149c629851d188a1ab40e58d2507d70d0c62943e78ec21d6c627852718a50f96514848518290f8e0178a9887a702e405d872b18ea30e21e8c51d189d0f3e004928a879700841998a41027a305462780710c110f1638c87230cdd0f0601e805f01110e9e0528742874708149d8407fa3a201fa1cbc46f17390dbe501800286db2a8c1b743659e0a1bc470e4355873e22121a9c6b10c061402173d23102650b2619e835c85571ab469240c7818e) (ReplayFast.packedGroup 6 0xcf400b80db0436000c014800710b610f486e943f21e900a621e90dd253a416a00bc33d000a147c2938079067a1b1c86a90cb002e3fec01480450436089c11c806121620d3433a8279238501163638029008a050c03740459ff643542fe852700f21b1c823827b071a206c85f82f3009a0eb43788045244a53fc59e40458ec6149c1a7868b16ae09d2014cffb083243547898d710066224200bc079002e01640fc8029043601140978f84805301e402c8f1321aa147c29380f1048642c41a6867504ea00a2078c52700f20ee491240598a4e089c02c822704b207dc91240178a4e01e402084af044e0b8c1a790b102863e1417b8017215103b604b831e81b70cf400240458a4e01e419e800521aa432c82a8045216201661a78675244901162fe80050d8e01142578f13130201643c18789000e21841f685bd088a198478d404586063fea014c0291e35006e2928d5c802b149499d4005800a0d743298a1f000a0d743298113019a006c126867508d64be41998045002a28b41d34015800a044c1ae801b0cea11aca698333002a0eaa00dc00506ba194c08980cd003647f413280db0cea089c2358ae529a6287c89d8ce681b70d746758004808b00140898a13059a2bd200dc00506ba006c3b692bc803700141ae94d306ba00140898ceb0036048c28c81fb227601148538015135e034c57d8b8715e9011600281130f520f3a00dc00502261ea40028113019a0d746758021269204f400ac2cd03410016a138dcf06ba001400a80db003609944c789ed129e03b450c839128521fbc3f987db0f360134292851f07963a9450793d3275e284416b83608037005406d8a15000a373c1ae89fd06fe006c4c789ed129e47ec3f787db1666147c507401b802a27f412e804513da253c00d80db839e071c5098a41133d006e16c837f002a285407891fb14321fac01787e101b60f2a00ac0051b9e0d740e582d302d200541a9801b04ba381c1bf8dcf17a20cd416c80f1186600bc16483cb0256036c08187e11d4a1fac291889681e30b6419a837f06be50a200dc01506a60b4c0e580051b9e0d7496a898f18122f4405d833500362a3c0178c33284a046200dcbd105b2054c111401585a60014a138dcf06ba099407a898f02350016a138dcf06ba00140788201002a099407a82af05620df40d8934a802b0d746e780f1040200141698359003630cc00a812d28d2307200ac359068600140e582d3003630cc1a9837f0dca14ec2a791990fd61f84a13835d1b9e03c4100801518ea0b5c348810124424f0c5478c2504ba151c33d82b080370d746e780f10036509a078c00505a6072c1ac83431b9e086c1ae829d17a2049c1a9837f05b211648cc8c330fde1fac01782c90fb61f841e5941f1666036c078880b04ba2d0487c4127800a0b4ca13835d01ea046e0768391186500161ac835d1b9e509c022800501da286450a811b0f82049a08dc359008a0d74a138343000a03b49cd811b1429049e0ff83ca82371a8c2da903c81db17941cf81a5036240dc1b9400586b201144f680050686399c6e7835d13fa0b0c1bf82d9005e0b241e5812b11b2054c081831907a63a9408d8523141e127c8e1812721f501166e7942706ba00841f081e324d1001602280fd284e373c1ae8ea9061205cc16986e10e7227b439a80ed06560d6435782d31cce509c1ae88d90fd600140aa864713fa4e6c50541739cce0d6402280fd284e0d74754830905a627b40b982d701da4ee44618265145a0abc1e581f911b2508c18b417393da509c1ae81730657267c01787bf058505ce1ac942706ba071c0aa89fd06c20d54508817314310c261ac80fd284e0d7450a8bd106120e6c07a835308b230cc017815507950c2650a8045284e0d7407880ed27722a3c461853282d3011450a94271b9e0d740b480ed11861cd439f8309277203d4299838f07950c261a5877082d3373c1ae816904020caa0b4ca1506ba509c1cd80f506a605a40a9830887370df41bf837317d105a60b4830980122a3a0b4ca1501ea0d4c5e8833501fa072c28f8c1d166628fc3ee415582a60cd47338dee81e30b5c1698bbb17a2399c1ac835d0042486c1c788d901ea1fbc1a982eb05d21f6c0a98b330baa176c2e6801f01e20f4c60e83fd0a25006e0108201069225540f1801a82030b5c1c18153281e1f9c3cd877a81eb509c6e782d303960d741328101079603d44c78bd102aa30940b483610bca0b5c61983350eaa0efc3f787db275e04620aac101079603d4a1382d303960d740aa830906e60e7c61987550dc60e6c2928ea4861304041e5815505a6373ca13835d04ca03d44c78bd12736302405d81cb05ae0cd4111cd6f0233147c60e410185a60d74a13939b18120e745168c9b13161be42168c25093606b49e840f586b20d74a1382651b9e0b4c0e58101273a2f447588c330de20e7c07a83548203399c1ac834311b21fbc43c87db0faa509c6e782d3057e0d7400e875918661554612836105ae0c24183810106922f443578c9f062e39e408c822287c30d246e743d3a7624b540fc825d0fca0c5a164c34f05910d4e1698be880370d74164834f0042094c102801a859300bc089942706ba0d4c16481eb04920cb600a80a8859300bc1a98113284e0d743ac8a7f0376334c1a482e907a60f8450182c925aa0a5c51b42c987c2)) (q (ReplayFast.packedGroup 6 0x1fcc3c780d901a3001406840d9839600141e888bb180903461e88c0a81630ee40588045227600145208c2f01b211ba058c1cb000a011489d83c30fe61e3c1e88c0d0162533437d40b1800a072c022913b07861fcc3c78a9307a2303405882cb245e533406c40b1800a2a4c5dc8bed0396011489d83c30fe61e6c058837d245e05dc06c81030a46305a058c0b103960014022913b07861fac91b87f30f1e1fbc43c8c3515f6325c9a88ba304ba02e415182a101a21c9c11786ca816300140e5804522760f0c3f9878f07a230344268321186a16aca668c2e808b011400b8a1f0c9a19d48fb94cd000a16c417340458cea11ac1dc8025000a11bc022802f185e0ee42d48025000a284c0e583c30fde1f5400b81e707220c2c18380e3077216a401280051426072c1e187f30f1e25444a6821b01aa4d04000c001016a02dc4944045951a011437d83b90b52009467580b0808b0ee42d48025000a284c0e583c30fe60e3c917401787720094002801719d619d495e846b0eda011485381230fe61bec9768a13245e2a32022c017257a1db433a846b19d60ee4012800501e2005c95e876d0cea11ac1dc8025000a011430e8c2c808b005c95e876d0e5a1d3433a846b07720094002804503960f0c3f787db01c202cc0cf8807120607e49f9861d179d038600b92bd0e9a0ee4093401793f2005a06cca19091230ba022ca130dfa22c406c945b11c2283a00bc04514820ee40128005002e11bc50940178772009400283970772009400b837d118e048a022c0ad28364b8c13d821b0cc200140c4825504b603840dd806f008a17e496f40e183124b8c26580a184aa096c1a489dd0432093444540178772009400280170536038485780f505c2348c1a48cd322ca028207ac0e10072005c0028ff90cea362c13d821b0cc2002402184eb2182060415d40e1802e19d4235829b25f20ee401280e101ea429c0ae8005148206e42d4911d016103d697c8675049a3944328941c81c30ee46588a7f01ea2f0200bc1130236005c14140338bd6179c81240178772009409187ed0f8e046c01c825d0bba4f7414982910bce005c05680f501c1005e12e83b9004a048c3f592370fe61e3c01c821b0cc200140e580170172034401982a0802f4f742ee83b9004a001409480b3002e53343928b9d08d602b41e380f5113904a61dc8ba10eb6049e012800513f228ba091c005077a0eec0e58a1682370ee44e28b5f165a1d6c4fc8d5282274f140179008806700cc2b640f5842e3942078c46f185d02c600280b081c327143208a18815702ac50180f48157149c05540c994820eb2060c72705b902ae50a8c31000a03c2048c52300e9013e4c1829903e2013c7729160809f0a6402780471d4202ac048895e809f0a6405681df008e0a640f8812f009e0304064818d01c2025c09940e185322e32064c3ad0c7e06fc00e80e1191a23f2060c29903650226a0d90b080730224a0d803922b502268bc941b22de10f48ad403987aa45e4008844122ea00e444780628073431c8bc844122ea004404b94ed008600e42f68175022645cc89284d107b2200c3d683030192408c017808907720302089d0c722f211048ba8011012e53b402180390a72377c2f681750db245cc26883d910061eb4064802f01810326a4780a91e82011c04f902281831a8c65f85d8811345d404b94ed008e0f5486384a107921d1c0024063907e3182016c089004219d40a881ab049a4adc97c805f010e021402e858f02ce03040168a5d0969017e0cb867480bb19d4031800f0146060402f805c80c7054495b865102320744017884300c61d1465f82108113021c33a8137029226dc02ec1372836054495b89df00ba1144753405f82a24adc3288449049a208408c80210fa613a47f486bf0a510176a0d811902a2197c007802500be017407d82990235017601e93350112044c02e83de80bf009401e807102464cd409b80890f52044c0a4805d00be11ac24c81ab050a221c0af821103ca089c06980c914422b2482883b5046d048e33a849908a204dc4ef411b8f220c0c6f8411982a245f2089c03d266a0cf2080c24903dd03d6002826881e3147445d8c1c81b3285c5098a19141a0e440e7856510b1009675483332276009407880d7a7524af2012d1ab01ae16a47548121227602e4012827b13f2072c78480d900e2021c325878d109603d40e8822881eb4d1c54640d9a356035c2d4802513f202e41998ea902423c241e78343152100964fc91ab01720a7406b85a91d52048489d8333000a396c410880503f203641be802500e2203c3fb829b0f16097444f402590424c6c402812902420f3c12d90a714fe07b438f802481b302e49a040d79d520ccc520876d299a036495e80f52356072c05c80050cea208450f846b100a19140fc80d7265e0a9207ac9db174229cc5cb80590eb60e4c49040d9a35603643b692bd01e30d0c5d040d986663aa489d94cd000a072c06c8b5316be01643ad8a41039600141e88d530f160df4853881d06b62d6206cc0b914820754090867513fe11ac4108a1f100a4c6c32281f9054a1f343c780d900e2053c2918610817700146b54059a35627e424583431861011620c903b0c42217c43088010f5a0f64a528ffa805314bc5b584131bf1005e05c80bb172d001e00384450a4e036c13540078d8e) (q (ReplayFast.packedGroup 6 0x2f1c22c815680ff32fc96a88c305a217cc0eb4073802e002c5208108802f005c33a846b077201bc00b941b001605f433a83331482204c0e192b680df198403980f106a1005e02c800ba836051c03f80ad053209ec050800b200e43d478e877721b9002e07f8349028e02b414c80ff00de005c087800b04aa01fc10d81bb04f65384971821913ba17242e985d50c1602bc35384cb07523b441458e69086e48ac7fe410f815a0a6408d80fe814302b414c80ff028e0954a7080a11fa101be056829900fe051c07f825529c24b8c0a0908304c6424c7e892bb0bbe0c8c057828d199a043c6d885151111002e14e94e125aa02b414c80ff00fe06ec10d827b032a002c220843d20063364001400ba9c202b413d8299037603fc10d807f032a39a421b84410996002c840907d1996025c37b400b883201bc0f487a50f7a11043168261001609dc6c78f18832b10640378ffb20f63c4c0f4862d0f4a1ef4130800b04ed046e669818900aa0952050c34901fd01fe0a38005015a01fc058941b01fe06ec14c94e125c60954050833d0cb6068c18982fd0821028612a84a109361d9c96a870b0b4627ac48e811e80ff006401e941b01fe06ec056829900fe334c12a80552576046c002407f803200f407f80ad0532538466992e306920d3c1d4819525f220846ca825501420d9c176833f00fd02861bd81b10a324b5c050419599a6538407f851d20820ea41a7834928360ccc0d292d5032906968e1849d05a203cc2ed923b05da0a2a0d0c0051fa21a6a0cdc3b90e25065e96b8496832b06144eb8a351d0e2f1a0c9ced51eee17447c840ff9b1e03fa0c8c49b25aa0f32010c02104bd060601082de82f700840c94177804208f20bac0211ba901b6010806c82e70084307413d804204f20b4c0210c7d059e010842482ab008420b414b804242420a4c02120c104ee0109130825b00840ca41298042111a093c0211265048e010859e8227008448b410b8042245207fd41b028e02b414c92e306661b7407f839f0d46422c26e85190a46505444483ff06da00a467e40ff8dba06eca0d94e119a64b8c1be833328f603fc351938d01621c2c388814b02264b541e6810b044e319406980c30d561cfc15387570d9a020443f872b13661fd41984113816248c4136813a81ff334ca3d811301fe0ea208dcef10d7a0bf403b40ffa83602c445b85230a3234e424e833d01fd044ea7092d5075202c41e68090821f0084a0a825507521bbc3888eaf0d3a1a542d1842081eb506c0d7408599ae0dbc1474059948201d2020c2ef0071003e0c289850652040c1ba4007801e043c07a87a313f650bc0a684af00820cf40038005000601647594041852a0a64a1783e9021e03d43d189fb010a04dc0a4814d028601045a0948f1482277c0c88a0308b601e46fe81af06023c2a087d42f01fb053401640f5801e0fa4a17814d0286010414c80fb015103be1f480a681db2e3c0ee40e1a2ce021c07d80ca81b34aec129408d807203bc06c8eed1e863c440468f3f28363cdc43384371e72223c79d408d9e8600e4788866501b23bb411a801d01de038479b84391e76318c0768f39011a0c92070c4411e8503667a180d91e7610dc8fb8f3681b30364023877d1fe2025c09e80a881b303644c18f0281b3038477f80ef01b23d0c01c8f110cca47dc14f8f370b4210dc2208f391e76223c79f40e184924b0c2188f3701c23c0a06cc0d9044d03c602280aa81df506c79b8f3d087a3d0a072c2fd0085036606c821b24ca3cdc788838101c20a5478140e19e8609742208f3f086e01a420a8f3a81b300e406c8eec811b3ce4a0d808c81b308d478840b18cea232c05894cd283903461a0834301a502c644180b116760ab4126938d0ca2365406c82e6816300bc97180d101c2047459d80b081c30f0401792e301a207dc06cc0490eca00841ee85f3085503463b2870b257a042a058c82118c901de0e0910f2216103478f407380ee01cc199834d016203444cf8a17038e0e3c28e82ab141d034633a80b1092a01cc1a68077066600140e5851d01b21d6c06882c508e902c6039834d00ee0ccc058800514262a3461681db071e1fcc07080ef185d0386039834d016200840708c130eca24dc33940e1816201dc5098c2d000a01cc1998a8d03b61fcc3c780e50fde1f541c7804515ea040c185823b175101de03980b1148201dc520834d185a0ccc0028a1303962dfc3f688730b5207441c8823f1846057c163899080ef00bc617407381c6011403b86c722761d6c03980b1000a19d498d80e105ae072c5bf87f30fd61e3c3f080f1151a03d41e88c0681eb072c0028651145e066c0878c2f0eca22542ce8be70dc20e0c50d40f1892a147406c40e5800a035203bc0e301620ee403b407381621ae407180e100e601de03b8c2c81c3038c509807782a218dc70f40738eb6038c02286b922761b0c35580b1000a19d40e580e116fe111424a87ef0fe62bd44a6895118362a3441b88790f1e0354517807700e6066c0cf80b501e204ac368817b0a020394a2f886c81e303f46f740e38242038a070c6b90eb61b0c06c40b1800a11bc0588045000a44ec01786b9211229fc59c40b181620484070833301c701741e740e1800a11ba058c5a5008a00146b083410ec202c4002861c816302c450c40d983960014022913b0786) (ReplayFast.packedGroup 6 0x1ba041d41b01ed01bea0d8fe3029a015c5208061094201e472e8441061e091a030ca411405016602b83331482030c912805901a626c40178061000a48745c28391043e453c43e884d280d0186520805f01a648940618061010601bc39e408381a629044dc896f03960302037c48d039a453a030d2eb20c9017e061818706e1016604f805900af009c0588fe2804f00245208057001606e439d80b102b2057c02f8083004e02940ba92b71e56021c020806f00c23b9ca0d8c61046200a2037c00b0012017c037941b09c615ca037c057001606e4004873b00be020c52080b1004e029495b81591e56021c0ad844d00dd021e32881591a160524a8c8ee71662474a041c3b900be0d42037c14d02ed017e00581b902b202c402b833314820d241a78027014a19d487f81ab0e6a11ac3a6806f0806017a037cb8313ea2b646a9405f9c724d1c041839106fe21249e48bf680af00240e8815d0016063a013c02706fa07840dc40278016053401c8015011a009c33a804188d60ee403740278826506c85f4015819a06fc00a834f004e093402b804100be07c412a86a32836146495d8e430009017e00a80090261015e0058014804f0054020801d02122904013908f028a147429180051f2e500c081933b0d7901060a68015808206fc06680eb010e081402b820301161a3c00285270942005419e4057808206fc347801d04ae1ff402b8e1d022a390202bc0410ffa06fc347801d04ae013452082f109423902020c041019a03bc020801d019a021c06b8b4919d638741d6800500ae017ca0d8f3280af03740664041803a015c020802f004e03e400e8e19090e0e6202bc05700823864017801d04ae021c06685230ece00140758615040200e41b280c918d5015e020802f010e03341d286f100ae148c3b38c6b01d60804064c51d1049015e1be80f9003a3864243900a8083007412b80c91c3201045208e1d028e00e2020c0c9019a03e4020800924ba03ea020c057003a009c70e84530082164a064c0c901f2015c2b4801d04ae1d741be8005090e169c423887302820df450e862e82831d742d3884910f218540a087210d91051e30a800482831f7c9ed4087819a423c04380ef80ba037606e825a810f03340a0825b010e03ba0a0c0dd211d046e99d807880e7071c0e7807280a311b402880aa8223036c001410f9d521af403bc2f700ed042e22a81bc81d7094c0038258817f00ac06680bf04ca334ca3d40bf80561d2c05f802b25aa00145a0849d0af20cf205fc02b017e033413392d725aa027c0028b41093a35e419e402b81d60afc07582bd00560f32075c09f021e279c1e6810b01d6001430d811113c6046c4f483910071046ea66824d097e507433a4111813e043c4f383cd01d604444f4802f049a12fc4e1899a8223027c08789e7000a042c30d8612821f0b34085c111021e26ac0858ad1013e034c0029513281104460858ad11356027c069802f02360014247839882170f34002819d299a2b2c04f80d30eb6290408d80d111b20edc3f781990a3a20dc8d98ace81d703ac15e80eb059a033408580eb073a2904154802f013e27a44ec89e7129222c439585190419042e07582cd01d6042c0888141013e279c1a289e90e9e23643f7887927da083428e8e8713c50506075809f13ce0d141e6837d019a0e7c4ec875b11b2054c3f78879055a38046cf93ed13c614741064111857a03aa085c0eb057a266a075c111013e034c066811b005e0e74520810f02160aa4458894901d61464700411b94860afc4cb411186fa044408d826f013e034c28c80eb0d5a0344692411b8a4604461e6816b019a3804081811b073e042c0a981111c0208ac26b802b10661e740b8411b813e0e84087cad7057e26fa085cac7057e26b2075c9f31369027e1dc809f0799016e02d80c2813f0ee407583b9013d03ae28f8f97022a4f8a04fc5270a3e00547cb849d01b500ce063803280d30ba4175801f1d19016e169899680670a541e68265040e099c06180390cd61994334808d079a0a740199025013e1e943d591f11002529c835805b07aa0b84017819d13a61b94221405ba04a023401c915d111a0674265917729da01a4021805b05fa0a248938e212211031e04682410071031611d8d3f26ba03aa057d22b2476174c2e5938d17b605540c0407f80fe02bc80a8301204102be1828303224501fe7df8f7100b604aa039c1cb134501b625f8172807702b400583b0806f0d5c01d803680a306b42388a0a809f01d42508a03000a01e4261841300a1005e17c8f948017002c520806d002e0df4199807308d64adc02780cd052e4b5471c82a8809f01b495b800b02fa031c00b807308d60df4199804f1c720892027c349002e002c036917d009e4adc05280a3021625a4062814d005e0954845821880e719d4036c017001606340c18073019a0f3414b80a501464b5403f81910ed6470c036407f802e01cc1e680cd052e4b540058a41093a060c0be83511322028c052810b005e0634004807f0d4501ce0058073005e02bc520876e815f1b7c039c34f00e501b6a0d80f301b648ec31a806d1d7501ce0058073073a0a5c00b802f015e126c96a832913ae2f1c22c834902ad02be0058073031a060c2dd800b005e1a8c05180a5073a0a5c00b817d031a00241a4810b12d201fc050c32913ae)))) (q (q (ReplayFast.packedGroup 6 0x14740038003210602ac33190ed12fa3e22020c00d00e900ee01d800d059e0b344d2403b801a016a016d26b0d4900a600687a2804f009c78e81430051009e0168027005213bc016c071020e00a400483af04b606748794029a8363e4c0139007060642f4182800b2191009e013800d21ae01d41398671012e011c0824027801a435c0018953008e0184a254019800a0c346ad400d801a006401e88a90152006402b805c804b10f4833401981620ee43518019001a0ccc3008fe30a461464013867508d6010401280ff1a5e31847cb802a804b22b475c8eb528f100661dc800d004a006401590bd005200b404b90b5086e0222014c03b004a00a409e800d003200ac0588049008e07dc2918ee71792163467e402d80760094014813d0151006601d80250052194c64680190076009402281f7005a001413e8022808b194c6468578805b194c01480b103ee00b498887b1052e2a1c857402d835206dc0328099132500a60478661002a07c434485191fee4a5c0228653191a3e5c01690b3009242c427290ba804b00ec0148689252e0094022c04501590096014803b0a3200540128653191a3e5c0168049206900b604380a6805319d4a0d81f7004a00ec00685190a460f9495d92b70356264c81a844908d200ac06b93110f620a5c01680a50b1a02c4006819d00522a1c0314045801a038c0e8894108b900ee05886a2805b00340158653191a033402380bc80330294043400d8032003402e80ee80330064016829903e100b6006802d04b50066006801904b600f40654019808a001c02381f1052a003404d933b077202c497c80a901ba024c389837904e216445438bc2801b003402380570031003602b809b2676011401d80b125c600342c88a1f0336098a006c67501364cec022803b0012002c19983b90162003438992b704e200a422685728137026c09780f10012096a078c65f0135037e67083031025026e07e809a8077015c01d409ba83602c433a809b01be03c40058045206a34bc44785b100ae0da2078c09b01be015c04d80df0666198400580f1001b4b8c1dc80b1001a34d48078db104c634bc50f816d0dfe1c0c0d38705154d03be12d813d03e1037e12d81f1027a037612d81f10532011c14a80b125f202a4a25809306f22a1c691409b87723654022809b01ba037c2248057001602a40238e4281bf037402b92f9016219d41dc87131b2a19cc022809b01ba005422680df008e09f412a40df801602a404991cf150e351c73785fa81bb026c02283b91b2a02c412c825b130603745b3871c81bb096c02381f10046112405ec17b0151026e1dc8713256d00460ea80bc801b19d4006866101e2026c199806f069e0d2400880b10016377c01c8a1f1d7251e46c8948107650036006814d0135003633080f101ba506c4278675089a003495b876d0429037633080f101ba506c42740dda34e506c8ca843501ba19d204dc661005a0964078809b28364654427867518da469c21a80dd851a46c204dc66101e200b412c801101ba037c011809b04b607ac0bd944a81bf31b433a40dd805a0c9a04dc1f1015a017412d405fa836023c06e90b100be1ee48999011046a44d4332805f0cea030c03c8005067a484c06c809b0a16214c2d98e9480bf404489991350cca037c02f81510931017e512801d226608d40a1812b1fae1e9c42e844d08a244a42fe861f0d8e08d40c4813700ba29044ef805e81bf3a9c3d1805d03110376003808f811e506c794408f9e6a05bc04785cf22c5023e1ea808f008e10dc796809701af021c054408f9e5204ac0b78eeb1e5210f4797808f060a023205ec12107ca053a04ac6550c7501f6055848b133e283c50884a509aa20cc3ce88aa80e7025c634406da9fa0a6a028c7270581012e0e48493009500fea0d9082804300fc02886dd04b6027c36a8b3b00e61d8c03687170042149c13f406d807e014436e825b0b1a027c017870b0de204d406f403f8d3235746bf80730ec61c5c3788d7f00e61a5c34986dd025e011c0fa91ed1676014401f8699005e264c28f892f0d1a003c04040518232025403e86d5287201cc3b1806d12ca014407940959cfa01b6003814300fa175c37686f10d2e1b5409189990dba01cc3b180bd012a03840364095800e0a6c3d483a3196101f603986970d2604a425f811d012a1b7436a8527000e02f495881431e3612741cf872880e713cc349869700e6025409485271b86470c24e811080e71c242eb403f80e6175c29386970d2604a4039876300fa153c38b8699007e02544c2847b062a012a03ec6990d261a5c01f8095130a0724395812900fa035c293847b00960ae41bb40d780fa1a643498697012a0724094802f13422cac54a407d8d321a4c34b8095039200fc3958129005e0e3c4d08a9503961d7c23f807d0a4e2a5a03ed2550b5901ce3788699005e035c34c802f0a4e01cc03e87e10fd6037497c92f3039101f637786f10d3200bc03e852701dd01f6378807c81df31245f789c7277a07f491040d786fe0e3c540407d81ba1a642d2807d01ad037634b81130d32027c97c834f130a081407540d7a68e211491b802f167211bc199899d066a0d0453d81351c0e1ae44028b5714e207e4a6a8d56819317cc27686a6801300240dd40c7813e3982060c11f0055022e0638d26810f00240b4406f805e) (ReplayFast.packedGroup 6 0x10a012c0031461004613280448007000c2d8806300224dac01287670e2e1bb4017402580220d6c008876700d6018c010852300ce0cdc02b8e890762009404e405780221d9c9b7897f0006147415b805680d7018c0018eef00ad018e03380ac8023002c033806b0006015c1f2941b0ece14740ea852700224a5c385811d12c6018c227810f1d4d018e3b3851d0022149c2918338801b186c04b40038a461d9c99185770a9e0f9428e808300ea019c031800500060294245899f02060032031c3d7014e506c03c81a3090a040c03140a787ae120c08d4083813201d43b38067283602b4669800f236a4c8c2bb8083141a122c38a8a37015e0592041ccd3236a02b40078715010501d6033806b83aa04dc47c948e809f19ac027401d84f60b5400e804080630bdc18083031ff204747fa4001814e30bc2938001068630d2000c0750002286405288ff0fde21e43af80a7185e14746108527166e30d2000ca19014a23fc3f9878f0fde1f6c41b80010ebe029c617895d000a0f9428e812b071603546108031104628bc038819f016a02dc00880a917a90006052875f12ba28644ad8005066623fc3f787f30fb61e3c0588c3500ea01ac055861717aa1abc08b80d5000228ba035c00500ea009c50c80a5066623fc3f8886b014e30bc5208a9328c6243c1e28c0d17464b54035825d04ca0d8c5f640b1814e149c61740ab814a0d341a4821d186902a618d86b3275e17fc1178c7710ea039c28140a78b4a0014020409da83604ca03ec0270006198c21e90d480db0084036852900fa119406080a8812f061c04a407d80da118428582b280db01f401484f300da036c054406d8e1e1c54036857b0042025c197809d014e0aca054c0810005029e91692e30e0d01b674487150042029c9c6858700da00840538e2b2719029e03e80a70d3a0b6a053c07d00521c2438782db0d2a04ec49c816680db025c036407d8aee1604010820e801b003403e4033801a00ca025c00d0095029600680aa8147003407640a1801a0d1a04ec00d03e5026e00681c4813300340e44095801a030a049c00d040d024600681388113003408a4087801a1b3a040c00d140501d6006813e80e700347f6406b801a01aa034c00d018d01960068a2a80c700344d24061801a28ea02ec00d18e1015e006849a80a73a6c1138e691e26088482a404f8cc6009a023c31d00d10116007829a805f003c97b4025801a04e4019400f804a00b40074025801e148c00684a1004a00bc669804f00560a64023829525c611dca25800f008a03d2027c025001e0a54023812707f1011601781ed008a1a544594045801a06141c38328804b0114a0d84e3001e132c0238299025e013c021805308d606bca258025000e04f2012c46b0492093c01c91c9011a37cc02b80250062033c2f38b9480a7014c02dc525001d014e02780452836138c007829900a60d240038519203e0012029c04509c607b40078295008e0a6402d824900a601741888cd31ed9014e02d829909c6093c1248045283607b400784cb052a014c02ec00d02c2028202dc00d00b6013c022941b001e0a540238299025e0174030863d17c2288c5e28097289631a429c93e7014101860069171224e1f2400389930a46065a02ec00d00b6013ca0d800f008e0a640308be10c7a0c4414c8047001e506c0278061025e010ca25816305ee442202dc04f2836003c023829900b60174128806194462f142be944a80bb003402d804509c6003c023829904920c4419689d680b7138c02e824900b50176006804f008a506c14c89d704a201cc511405b809e0114a0d84e305320174127805a80bb01741288a2280bb003404b8ebb13ad016e00680452836003c265829513ae014e96a852300a5015e21381b520d5014e00691c3093a48ec03c88b9098606d46bb404f808a013c1c8837f001a28241698bfe809f014ca0d800f052a0a64097935102ba5364027858303a5013e003800d009d014e0068045008e0a640548a8713162aaa024c00d09410116a0d80470092512c09980410b620112024d41b001e0a64006812f00ea160c29083db026632fc9154045801a009ca0d800f052a011c14c8003008a512c21e809d087e493c2c1857d02fe31cca6c863d0712014a022c003004e506c5e5402d801a0242007c295008e0a6409785f5008a003c051833b285a00340178e7f29a2536c342802d05ca012496a805b1209012600689d7065226140ab838905b2010c88084d1220900b61a786a2801f003402285f5052a011c14c812f1aba02a4669804900ae008401684e30d4a1a04341800f0566030496a8f6d0402016e12581a0801f003438b86a9001d015e73f8cef150d0126023944b1aba17d414a8299035e24b42d88048808b0034022807480a700345fd8bff140a12243a980030f96377c05980b90f622e42024c00d0b22162c2738709093a334c971814b012a0fbc3428129025901160228299052a011c097827b000e506c0248053210640d42d883c90265014e0298be5005a39fca6890a480a70e141c18c17005e2a22024c00d0392009c83c8d2f011a42fc8e48039141a4c5444680b9016a04343fc402d804217d40164045808a0a64097941b0102012428d949d00a60f6c6694049853217d476f802f097e1d9c1ad8cd3123501162798027025e00342fa85270b62)) (q (ReplayFast.packedGroup 5 0xc32d403980063a0a01bc0031edd00d600190048067000c80b402f8006413a015c0031ff500a60018244803f000c7b3401d80063ba200cc0031fed005e0018f728017000c80040098032029404386170135000e1f2801703ce0024014858d012a000c017802a801300241f2801c8013005c04a800b0012007a017c0750cca0212015c00300f1007600e8233046a00aa00ec0030052079c00e8f0d047600d200fc00303ce03a4019802f0cca007a00bc1e70052096c00b800b003f000c0f381451bd5007600181e71e1d005e10d800b2836002400e80030052079c0748017003e00dc0198907082600bc3d38e690cca217426580c50b7a1bf436386a280670be4072402f800644241828f9a8057000c0148178803f000c014808d060a0be476b4003a836000a008c0c900420492001c02903ce000c00e802f028a004410d8227011648fc18282b5042500460178145003a000c0158011019a015c55a4011805600bc0f38e9b028a007c0018029008a0044023805301260dfc019402b8006007c01781e7005233a4a1a8011028a005402b8000804f01cc051401f807200ac01780270bde000c00f804307ca014e00e802900ae014c18281931f09014e00e8029011a0884829401f87ca007401c802b005e000c01481e700ae014ca54801f00a9015e0148d2f060a403a01cc02f0072010c0f3802904a9010e265831d0c0a4f540108ff280730f940f38029006e007410d802f0006095474d8bd303d2390c3d38e6910ba00e41828f85045a3ee47e183951f8100e600e802903ce023401c900d22ba0e548a9402f800600741f28029005e023c0958305223200e420981e71c2e2bfc26884d30eee448403f8a23050e446a001c3e500161a1c08e837d0052079c12d858d004a0dac18683cf017e02ec807830310e1000600280a50082009c0018000807b0034034402987ca50e40a6803d005e079c0958305215e00140c58f33223e00a4070403da87205341f2803d03ce021403c80750cca010c03c800503ce0f5c0318076808701c41f9805e807b0f9408e803d002a001414b80430d46148c02b802b01d6012413e8280808704743438e91007a00140f380430103022419e403d807a079c01380830102037a041c0010149020699a80d90a3a010203cc1e71a220bd41818f7e802f079c00b407781020124450402f85fe00ba03ac1e70dd241ca033c0671371015e96a8b4100ad010e28f895f02164e1a00bc017060a3d5200bc0170085000631e800080d70b34169809480cf000c4df87ef10f20034369405180a20b72031c52301310036363800c80af126419e40238d7a01dc011402f8606) (q (ReplayFast.packedGroup 4 0xb3c001806b00d203440038005006605140378017012200ec0508103150a026428c80648013003c0058095000201a43ad806b000603440038005005e00cc333806f012200ec71c806711b1001e0008005001600f2000c0030016001c11381f9001a4b1c0008f9101a242ec014802502021eec85687f105f64bbc1de945d00b9001e001800b001a499404a807d08d6034c00080d100a242ec0e381cb00b2265a000c0010012000c0058333001a001c01f846b004a021a004c00b001a4994003800301a221c40128008801b00040088003001600d404b8187001a018403d814d00390046001800b01a20062005c3e5001e506c0098011001600140a680428027506c075800b002200e40028003067a036484985df0a32147404c803700da1a8a008c0250091002e000800b28360112005c14d003e00640188003005a1a8a001c3e500b6006c04f80350016029436e80190a4e000c02783410175002e1f280210036027c00580070bea49940fa80130db6098c4628c188017027c01a801f00421b7429280230032011c3438011013e0114015820909a2002a011c0990c3226cc293804b004e01347a8401b80020d3c029801b01d6001c1f285250a3e4aec01180211cfd014e12d81d90a3e036404040479fde007a001c00313110116001820a8087) (ReplayFast.packedGroup 0 0x4a000400a80408003003c00580010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31843 : (runProg 6 (evenMask 217) (s31843,get4 s31843 0) p31843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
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
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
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
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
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
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h26 h32 h38 h70 h72 h76 h88 h90 h96 h100 h102 h108 h116 h118 h122
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s31843 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3639,(R Z7209 u88 88),(R u1 Z3 1)⟩,⟨Z948,(R Z4843 u72 72),Z948,Z948⟩,⟨Z1817,Z5707,Z1817,Z1817⟩,⟨(R u49 Z2609 49),(R Z6439 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3866,(R Z7407 u88 88),(R Z165 u12 12)⟩,⟨Z1080,Z5131,Z1080,Z1080⟩,⟨(R u38 Z2041 38),Z5958,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u122 (R u113 Z2940 113) 122),Z6579,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u26 Z476 26),Z4264,Z7578,(R u26 Z476 26)⟩,⟨(R u26 Z1300 26),Z5290,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2214 u44 44),Z6147,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3200 u58 58),(R Z6776 u116 116),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u70 Z708 70),Z4694,(R Z7739 u118 118),(R u70 Z708 70)⟩,⟨(R u32 Z1502 32),Z5437,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2386,Z6280,Z2386,Z2386⟩,⟨Z3335,(R Z7083 u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3684,Z7244,(R u65 Z26 65)⟩,⟨Z973,(R Z4880 u72 72),Z973,Z973⟩,⟨Z1911,(R Z5778 u100 100),Z1911,Z1911⟩,⟨Z2670,Z6470,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z239 65),(R Z3990 u72 72),(R Z7472 u118 118),(R u65 Z239 65)⟩,⟨(R Z1150 u31 31),Z5183,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R (R (R Z2082 u72 72) u100 100) u102 102),Z5986,(R (R (R Z2082 u72 72) u100 100) u102 102),(R (R (R Z2082 u72 72) u100 100) u102 102)⟩,⟨(R u122 (R Z3013 u90 90) 122),(R Z6620 u116 116),(R u122 (R Z3013 u90 90) 122),(R u122 (R Z3013 u90 90) 122)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4356,Z7637,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1371,Z5309,Z1371,Z1371⟩,⟨(R u108 Z2280 108),Z6187,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3237 63),Z6809,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4761 u72 72),(R Z7801 u118 118),(R u15 Z739 15)⟩,⟨Z1536,(R Z5471 u100 100),Z1536,Z1536⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6319,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3463,Z7110,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R Z7270 u118 118),(R u65 Z64 65)⟩,⟨Z989,Z5057,Z989,Z989⟩,⟨(R u38 Z1941 38),Z5832,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u38 Z2773 38),Z6519,(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4038 u72 72),(R Z7513 u88 88),(R u79 Z341 79)⟩,⟨(R u32 Z1191 32),Z5205,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2130,Z6015,Z2130,Z2130⟩,⟨(R u127 Z3062 127),(R Z6667 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4558 u100 100),(R Z7664 u116 116),(R u76 Z605 76)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5344,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2340,Z6218,Z2340,Z2340⟩,⟨(R u127 Z3258 127),(R Z6836 u116 116),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4784 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),Z5503,(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨(R u49 Z2514 49),(R Z6364 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3521,(R Z7134 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3800,Z7335,(R u65 Z117 65)⟩,⟨Z1046,Z5080,Z1046,Z1046⟩,⟨Z2024,Z5858,Z2024,Z2024⟩,⟨Z2859,Z6548,Z2859,Z2859⟩⟩,⟨⟨(R u1 Z411 1),(R Z4214 u100 100),(R Z7542 u88 88),(R u1 Z411 1)⟩,⟨Z1273,Z5245,Z1273,Z1273⟩,⟨(R u122 Z2168 122),Z6118,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨Z3124,Z6741,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z656 79),Z4628,Z7701,(R u79 Z656 79)⟩,⟨(R Z1470 u31 31),(R Z5381 u100 100),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2358,Z6250,Z2358,Z2358⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6867 u118 118),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4807 u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1762 u100 100),Z5650,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2538 113),Z6402,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3589,Z7180,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3645,Z7220,(R u1 Z7 1)⟩,⟨Z952,(R Z4848 u72 72),Z952,Z952⟩,⟨Z1824,(R Z5765 u100 100),Z1824,Z1824⟩,⟨(R u113 Z2634 113),Z6450,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),Z3877,(R Z7432 u118 118),(R (R Z190 u72 72) u100 100)⟩,⟨Z1087,(R Z5150 u100 100),Z1087,Z1087⟩,⟨(R u38 Z2045 38),Z5964,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u113 Z2952 113),(R Z6590 u116 116),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4318,(R Z7586 u118 118),(R u76 Z489 76)⟩,⟨(R (R u26 Z1311 26) u58 58),Z5295,(R (R u26 Z1311 26) u58 58),(R (R u26 Z1311 26) u58 58)⟩,⟨(R u108 Z2219 108),(R Z6159 u116 116),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u122 Z3209 122),(R Z6790 u116 116),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u70 Z715 70),Z4712,Z7748,(R u70 Z715 70)⟩,⟨(R u26 Z1507 26),Z5442,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R Z2395 u102 102),(R Z6288 u118 118),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3359,(R Z7087 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3699,Z7249,(R u65 Z30 65)⟩,⟨Z977,(R Z4886 u72 72),Z977,Z977⟩,⟨(R Z1920 u102 102),(R Z5782 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2700,(R Z6483 u116 116),Z2700,Z2700⟩⟩,⟨⟨(R (R (R u70 Z295 70) u72 72) u102 102),(R Z4002 u72 72),(R Z7491 u88 88),(R (R (R u70 Z295 70) u72 72) u102 102)⟩,⟨Z1168,Z5190,Z1168,Z1168⟩,⟨Z2104,Z5992,Z2104,Z2104⟩,⟨(R u122 (R Z3017 u90 90) 122),Z6632,(R u122 (R Z3017 u90 90) 122),(R u122 (R Z3017 u90 90) 122)⟩⟩,⟨⟨(R u79 Z555 79),Z4364,Z7643,(R u79 Z555 79)⟩,⟨Z1388,Z5314,Z1388,Z1388⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6194,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨(R u63 Z3242 63),Z6819,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4768 u72 72),(R Z7820 u116 116),(R u79 Z744 79)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5487,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R Z2476 u44 44),(R Z6338 u116 116),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3491,(R Z7116 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3760,Z7279,(R u70 (R u65 Z68 65) 70)⟩,⟨Z998,(R Z5063 u100 100),Z998,Z998⟩,⟨Z2001,Z5843,Z2001,Z2001⟩,⟨(R u63 Z2815 63),(R Z6527 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4046 u72 72),(R (R Z7520 u88 88) u118 118),(R Z349 u72 72)⟩,⟨(R u32 Z1197 32),(R Z5212 u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2135,(R Z6023 u118 118),Z2135,Z2135⟩,⟨(R (R Z3092 u44 44) u58 58),(R Z6695 u118 118),(R (R Z3092 u44 44) u58 58),(R (R Z3092 u44 44) u58 58)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4568 u100 100),(R Z7671 u118 118),(R u108 (R u76 Z609 76) 108)⟩,⟨(R u76 Z1428 76),Z5350,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2344,(R Z6223 u116 116),Z2344,Z2344⟩,⟨(R u127 Z3262 127),Z6841,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4792 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5507,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),(R Z6370 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3536,Z7145,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3828,(R Z7350 u116 116),(R u65 Z128 65)⟩,⟨Z1053,Z5084,Z1053,Z1053⟩,⟨Z2029,Z5864,Z2029,Z2029⟩,⟨Z2877,(R Z6558 u116 116),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z434 65),Z4232,(R (R Z7549 u88 88) u116 116),(R u65 Z434 65)⟩,⟨(R Z1282 u90 90),Z5254,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u122 (R u108 Z2174 108) 122),Z6126,(R u122 (R u108 Z2174 108) 122),(R u122 (R u108 Z2174 108) 122)⟩,⟨(R u63 Z3140 63),(R Z6750 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4640,(R Z7709 u116 116),(R u79 Z660 79)⟩,⟨Z1481,Z5396,Z1481,Z1481⟩,⟨(R u38 Z2362 38),Z6255,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3295 127),Z7042,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z887,(R Z4812 u72 72),Z887,Z887⟩,⟨Z1786,(R Z5669 u100 100),Z1786,Z1786⟩,⟨(R u49 Z2544 49),Z6408,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3613,(R Z7188 u88 88),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3660,Z7228,(R u1 Z18 1)⟩,⟨Z964,(R (R Z4863 u72 72) u100 100),Z964,Z964⟩,⟨Z1831,(R Z5769 u100 100),Z1831,Z1831⟩,⟨Z2654,Z6456,Z2654,Z2654⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3882,(R Z7442 u118 118),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1097 u6 6),(R Z5155 u100 100),(R Z1097 u6 6),(R Z1097 u6 6)⟩,⟨Z2049,Z5971,Z2049,Z2049⟩,⟨(R u113 Z2958 113),(R Z6596 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4332 u100 100),(R Z7602 u116 116),(R u76 Z500 76)⟩,⟨Z1355,Z5300,Z1355,Z1355⟩,⟨Z2231,Z6170,Z2231,Z2231⟩,⟨(R u122 Z3216 122),(R Z6795 u88 88),(R u122 Z3216 122),(R u122 Z3216 122)⟩⟩,⟨⟨(R u15 Z726 15),Z4720,Z7755,(R u15 Z726 15)⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5451,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R Z2400 u102 102),Z6306,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3399,(R (R Z7092 u88 88) u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3708,(R Z7254 u116 116),(R u1 Z37 1)⟩,⟨Z981,(R Z4896 u72 72),Z981,Z981⟩,⟨(R u38 Z1926 38),(R Z5786 u100 100),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2738 113),Z6495,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R (R u70 Z299 70) u72 72) u102 102),(R Z4018 u72 72),(R Z7502 u88 88),(R (R (R u70 Z299 70) u72 72) u102 102)⟩,⟨(R Z1177 u88 88),Z5195,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2109,Z5998,Z2109,Z2109⟩,⟨(R u63 Z3035 63),(R Z6643 u116 116),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4458,Z7648,(R u76 Z594 76)⟩,⟨Z1393,Z5320,Z1393,Z1393⟩,⟨Z2318,Z6199,Z2318,Z2318⟩,⟨(R u127 Z3250 127),Z6825,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4776 u72 72),(R (R Z7849 u116 116) u118 118),(R u79 Z748 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5492,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u108 Z2491 108),(R Z6344 u118 118),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3500,Z7121,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3764,(R Z7308 u88 88),Z88⟩,⟨(R Z1017 u88 88),Z5069,(R Z1017 u88 88),(R Z1017 u88 88)⟩,⟨Z2007,Z5849,Z2007,Z2007⟩,⟨(R u127 Z2840 127),Z6536,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z374 u6 6),Z4132,(R Z7525 u88 88),(R Z374 u6 6)⟩,⟨Z1201,Z5218,Z1201,Z1201⟩,⟨Z2145,Z6104,Z2145,Z2145⟩,⟨(R Z3096 u44 44),(R (R Z6704 u116 116) u118 118),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z618,(R Z4575 u100 100),(R (R Z7685 u116 116) u118 118),Z618⟩,⟨(R (R Z1442 u90 90) u96 96),Z5362,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2349,Z6235,Z2349,Z2349⟩,⟨(R u63 Z3266 63),Z6849,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4796 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5614 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2529 113),(R Z6378 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3545,(R Z7155 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3832,(R Z7360 u118 118),Z141⟩,⟨Z1070,Z5090,Z1070,Z1070⟩,⟨(R u38 Z2033 38),Z5869,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z6563 u118 118),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z446 65),Z4239,(R (R Z7561 u88 88) u116 116),(R u65 Z446 65)⟩,⟨Z1287,(R Z5270 u100 100),Z1287,Z1287⟩,⟨(R u122 (R u108 Z2178 108) 122),Z6131,(R u122 (R u108 Z2178 108) 122),(R u122 (R u108 Z2178 108) 122)⟩,⟨(R u127 Z3154 127),Z6755,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z693 u6 6),Z4659,(R Z7716 u118 118),(R Z693 u6 6)⟩,⟨Z1493,Z5405,Z1493,Z1493⟩,⟨(R u38 Z2366 38),Z6262,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3317,Z7049,Z3317,Z3317⟩⟩,⟨⟨(R Z911 u90 90),(R Z4832 u72 72),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1791,Z5690,Z1791,Z1791⟩,⟨(R u49 Z2551 49),Z6414,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3617,(R Z7199 u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R Z7236 u118 118),(R u65 Z22 65)⟩,⟨Z969,(R (R Z4867 u72 72) u100 100),Z969,Z969⟩,⟨(R Z1843 u44 44),(R Z5774 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2666,Z6462,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z232 65),(R Z3982 u72 72),(R Z7451 u118 118),(R u65 Z232 65)⟩,⟨(R u70 Z1119 70),Z5175,(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨(R (R (R Z2078 u72 72) u100 100) u102 102),Z5978,(R (R (R Z2078 u72 72) u100 100) u102 102),(R (R (R Z2078 u72 72) u100 100) u102 102)⟩,⟨(R u122 Z3003 122),Z6615,(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R u15 Z529 15),Z4348,Z7633,(R u15 Z529 15)⟩,⟨(R Z1364 u31 31),Z5305,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z6180 u88 88),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u63 Z3232 63),(R Z6802 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4752 u72 72),(R Z7791 u116 116),(R u15 Z731 15)⟩,⟨(R u26 Z1517 26),(R Z5466 u100 100),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6312,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3452,(R Z7104 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3721,(R Z7263 u118 118),(R u1 Z44 1)⟩,⟨Z985,(R Z4900 u72 72),Z985,Z985⟩,⟨(R u38 Z1932 38),Z5820,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2745 113),Z6500,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4028 u72 72),(R Z7506 u88 88),(R u15 Z308 15)⟩,⟨(R u32 Z1184 32),Z5201,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2121,Z6006,Z2121,Z2121⟩,⟨(R u127 Z3051 127),Z6660,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4498,Z7654,(R u108 (R u76 Z601 76) 108)⟩,⟨(R u26 Z1398 26),Z5324,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2329,Z6207,Z2329,Z2329⟩,⟨(R u127 Z3254 127),Z6830,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4780 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1624 32),Z5498,(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u108 Z2498 108),(R Z6358 u88 88),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3510,Z7128,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3774,(R (R Z7317 u88 88) u116 116),(R u1 Z92 1)⟩,⟨(R (R Z1021 u88 88) u116 116),Z5073,(R (R Z1021 u88 88) u116 116),(R (R Z1021 u88 88) u116 116)⟩,⟨Z2015,Z5854,Z2015,Z2015⟩,⟨(R u127 Z2849 127),Z6542,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z378,Z4192,(R Z7532 u88 88),Z378⟩,⟨(R u26 Z1236 26),Z5235,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u108 Z2163 108),Z6110,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u108 Z3107 108),Z6736,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4584 u100 100),Z7693,(R u79 Z645 79)⟩,⟨Z1464,(R Z5377 u100 100),Z1464,Z1464⟩,⟨(R u38 Z2353 38),Z6243,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3270 63),Z6856,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4801 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1736,Z5635,Z1736,Z1736⟩,⟨(R u113 Z2533 113),(R Z6388 u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3572,(R Z7174 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z154,Z3860,(R Z7400 u88 88),Z154⟩,⟨Z1075,Z5101,Z1075,Z1075⟩,⟨Z2037,Z5883,Z2037,Z2037⟩,⟨(R (R Z2910 u88 88) u116 116),Z6572,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z452 65),Z4250,Z7569,(R u65 Z452 65)⟩,⟨(R u26 Z1293 26),(R Z5275 u100 100),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2189,Z6139,Z2189,Z2189⟩,⟨(R u127 Z3165 127),(R Z6762 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z697 u6 6),Z4680,(R (R Z7730 u116 116) u118 118),(R Z697 u6 6)⟩,⟨Z1497,Z5415,Z1497,Z1497⟩,⟨Z2378,Z6268,Z2378,Z2378⟩,⟨Z3324,Z7057,Z3324,Z3324⟩⟩,⟨⟨Z917,(R Z4836 u72 72),Z917,Z917⟩,⟨(R Z1812 u100 100),Z5701,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2594,Z6434,Z2594,Z2594⟩,⟨Z3632,(R Z7204 u88 88),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R Z7211 u88 88),(R u1 Z4 1)⟩,⟨Z949,(R Z4845 u72 72),Z949,Z949⟩,⟨Z1819,(R Z5761 u100 100),Z1819,Z1819⟩,⟨(R u49 Z2610 49),(R Z6442 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3868,(R (R Z7409 u88 88) u118 118),(R Z167 u12 12)⟩,⟨Z1081,Z5134,Z1081,Z1081⟩,⟨(R u38 Z2042 38),Z5959,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u122 (R u113 Z2943 113) 122),Z6580,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u26 Z478 26),Z4266,Z7581,(R u26 Z478 26)⟩,⟨(R u26 Z1302 26),Z5292,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2215,Z6154,Z2215,Z2215⟩,⟨Z3201,Z6782,Z3201,Z3201⟩⟩,⟨⟨(R u70 Z711 70),Z4696,Z7741,(R u70 Z711 70)⟩,⟨(R u32 Z1503 32),Z5439,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2387,(R Z6283 u116 116),Z2387,Z2387⟩,⟨Z3351,(R Z7084 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3686,(R Z7245 u116 116),(R u65 Z27 65)⟩,⟨Z974,(R Z4882 u72 72),Z974,Z974⟩,⟨Z1912,(R Z5779 u100 100),Z1912,Z1912⟩,⟨Z2671,Z6472,Z2671,Z2671⟩⟩,⟨⟨(R u70 Z281 70),(R Z3992 u72 72),(R (R Z7486 u116 116) u118 118),(R u70 Z281 70)⟩,⟨(R Z1153 u31 31),Z5186,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2083,Z5987,Z2083,Z2083⟩,⟨(R u122 (R Z3014 u90 90) 122),(R Z6623 u118 118),(R u122 (R Z3014 u90 90) 122),(R u122 (R Z3014 u90 90) 122)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4358,Z7639,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1376,Z5310,Z1376,Z1376⟩,⟨(R u108 (R u76 Z2281 76) 108),Z6188,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨(R u63 Z3238 63),Z6811,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4764 u72 72),(R Z7805 u116 116),(R (R u15 Z741 15) u31 31)⟩,⟨Z1546,(R Z5472 u100 100),Z1546,Z1546⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6323,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3465,Z7111,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3756,Z7274,(R u65 Z65 65)⟩,⟨Z990,Z5058,Z990,Z990⟩,⟨(R u38 (R Z1950 u6 6) 38),Z5839,(R u38 (R Z1950 u6 6) 38),(R u38 (R Z1950 u6 6) 38)⟩,⟨Z2775,Z6520,Z2775,Z2775⟩⟩,⟨⟨(R u79 Z343 79),(R Z4040 u72 72),(R Z7514 u88 88),(R u79 Z343 79)⟩,⟨Z1192,Z5206,Z1192,Z1192⟩,⟨Z2131,(R Z6018 u116 116),Z2131,Z2131⟩,⟨(R u127 Z3063 127),(R Z6668 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4560 u100 100),(R Z7665 u118 118),(R u108 (R u76 Z606 76) 108)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5346,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2341,Z6219,Z2341,Z2341⟩,⟨(R u127 Z3259 127),(R Z6837 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z758,(R Z4786 u72 72),Z758,Z758⟩,⟨(R u32 (R Z1631 u31 31) 32),Z5504,(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u49 Z2515 49),(R Z6366 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3524,(R Z7135 u118 118),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3810,(R Z7340 u116 116),(R u65 Z118 65)⟩,⟨Z1048,Z5081,Z1048,Z1048⟩,⟨Z2025,Z5859,Z2025,Z2025⟩,⟨Z2871,Z6554,Z2871,Z2871⟩⟩,⟨⟨(R u1 Z414 1),(R Z4216 u100 100),(R (R Z7544 u88 88) u118 118),(R u1 Z414 1)⟩,⟨Z1274,Z5246,Z1274,Z1274⟩,⟨Z2171,Z6119,Z2171,Z2171⟩,⟨(R u63 Z3127 63),(R Z6745 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4634,(R Z7702 u116 116),(R u79 Z657 79)⟩,⟨(R Z1471 u31 31),Z5390,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u38 Z2359 38),Z6251,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3291 127),(R Z6878 u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4809 u72 72),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1763 u102 102),Z5652,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2540 113),Z6404,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3591,Z7181,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R Z7224 u116 116),(R u1 Z8 1)⟩,⟨Z953,(R (R Z4860 u72 72) u100 100),Z953,Z953⟩,⟨Z1825,(R Z5766 u100 100),Z1825,Z1825⟩,⟨(R u113 Z2635 113),Z6452,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z194,Z3879,Z7434,Z194⟩,⟨Z1089,(R Z5152 u100 100),Z1089,Z1089⟩,⟨(R u38 Z2046 38),Z5967,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u113 Z2953 113),(R Z6591 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z492,Z4320,Z7588,Z492⟩,⟨(R (R u26 Z1314 26) u58 58),Z5296,(R (R u26 Z1314 26) u58 58),(R (R u26 Z1314 26) u58 58)⟩,⟨(R u108 Z2223 108),(R Z6162 u118 118),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u122 Z3210 122),(R Z6791 u118 118),(R u122 Z3210 122),(R u122 Z3210 122)⟩⟩,⟨⟨Z716,Z4714,Z7750,Z716⟩,⟨Z1510,Z5447,Z1510,Z1510⟩,⟨(R Z2396 u102 102),(R Z6294 u88 88),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3392,(R Z7088 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3703,Z7250,(R u65 Z32 65)⟩,⟨Z978,(R Z4891 u72 72),Z978,Z978⟩,⟨(R Z1922 u102 102),(R Z5783 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2706 49),(R Z6486 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(R Z4004 u72 72),(R Z7494 u88 88),(R (R (R u70 Z296 70) u72 72) u102 102)⟩,⟨Z1171,Z5191,Z1171,Z1171⟩,⟨Z2105,Z5994,Z2105,Z2105⟩,⟨Z3018,Z6639,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z556 79),Z4366,Z7644,(R u79 Z556 79)⟩,⟨Z1389,Z5315,Z1389,Z1389⟩,⟨Z2300,Z6195,Z2300,Z2300⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6820,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4769 u72 72),(R Z7827 u116 116),(R u79 Z745 79)⟩,⟨(R Z1550 u96 96),Z5488,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R Z2477 u44 44),(R Z6339 u116 116),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3495,Z7118,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3761,(R Z7287 u116 116),(R u65 Z69 65)⟩,⟨Z999,Z5065,Z999,Z999⟩,⟨Z2002,Z5844,Z2002,Z2002⟩,⟨(R u63 Z2826 63),(R Z6528 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z359,Z4126,(R Z7522 u88 88),Z359⟩,⟨Z1198,Z5214,Z1198,Z1198⟩,⟨Z2136,(R Z6024 u118 118),Z2136,Z2136⟩,⟨(R Z3093 u58 58),(R Z6696 u118 118),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R Z4572 u100 100),(R Z7675 u116 116),(R u108 (R u76 Z610 76) 108)⟩,⟨Z1429,Z5356,Z1429,Z1429⟩,⟨Z2345,(R Z6226 u118 118),Z2345,Z2345⟩,⟨(R u127 Z3263 127),Z6844,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4793 u72 72),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5508,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),(R Z6371 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3538,Z7148,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R Z7351 u118 118),(R u65 Z129 65)⟩,⟨Z1057,Z5085,Z1057,Z1057⟩,⟨Z2030,Z5865,Z2030,Z2030⟩,⟨Z2878,(R Z6559 u116 116),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z437 65),Z4236,(R (R Z7550 u88 88) u118 118),(R u65 Z437 65)⟩,⟨(R Z1283 u90 90),Z5255,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 Z2175 108),Z6127,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3151 127),Z6752,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z671,Z4644,(R Z7710 u118 118),Z671⟩,⟨Z1490,Z5398,Z1490,Z1490⟩,⟨(R u38 Z2363 38),Z6256,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3296 127),Z7043,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z902,(R Z4826 u72 72),Z902,Z902⟩,⟨Z1787,(R Z5670 u100 100),Z1787,Z1787⟩,⟨(R u49 Z2545 49),Z6410,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3614,Z7191,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,Z7231,(R u65 Z19 65)⟩,⟨Z965,(R (R Z4864 u72 72) u100 100),Z965,Z965⟩,⟨Z1834,(R Z5770 u100 100),Z1834,Z1834⟩,⟨Z2656,Z6458,Z2656,Z2656⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3885,Z7444,(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1100 u6 6),(R Z5156 u100 100),(R Z1100 u6 6),(R Z1100 u6 6)⟩,⟨Z2050,(R Z5974 u88 88),Z2050,Z2050⟩,⟨(R u122 Z2992 122),Z6603,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R Z510 u90 90),Z4340,Z7614,(R Z510 u90 90)⟩,⟨Z1356,Z5301,Z1356,Z1356⟩,⟨Z2241,Z6172,Z2241,Z2241⟩,⟨Z3219,(R Z6796 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z727 15),Z4722,(R Z7763 u116 116),(R u15 Z727 15)⟩,⟨(R u32 Z1514 32),Z5452,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2401,Z6308,Z2401,Z2401⟩,⟨Z3412,(R (R Z7093 u88 88) u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R Z7255 u118 118),(R u1 Z38 1)⟩,⟨Z982,(R Z4897 u72 72),Z982,Z982⟩,⟨(R u38 Z1927 38),(R Z5787 u100 100),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2739 113),Z6496,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z300,(R Z4020 u72 72),(R Z7503 u88 88),Z300⟩,⟨(R Z1179 u88 88),Z5196,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2110,Z5999,Z2110,Z2110⟩,⟨(R u63 Z3037 63),(R Z6647 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4460,(R Z7649 u116 116),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1394,Z5321,Z1394,Z1394⟩,⟨Z2319,Z6200,Z2319,Z2319⟩,⟨(R u127 Z3251 127),(R Z6826 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4777 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5493,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u108 Z2492 108),(R Z6350 u88 88),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3501,Z7124,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3765,(R Z7309 u88 88),(R u1 Z89 1)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5070,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2009,Z5850,Z2009,Z2009⟩,⟨(R u127 Z2841 127),Z6538,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z375 u6 6),(R Z4152 u100 100),(R Z7527 u88 88),(R Z375 u6 6)⟩,⟨(R u32 Z1202 32),Z5219,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2154,Z6106,Z2154,Z2154⟩,⟨(R (R Z3097 u44 44) u58 58),Z6731,(R (R Z3097 u44 44) u58 58),(R (R Z3097 u44 44) u58 58)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4576 u100 100),Z7688,(R u15 Z621 15)⟩,⟨Z1447,(R Z5374 u100 100),Z1447,Z1447⟩,⟨(R u38 Z2350 38),Z6236,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3267 63),Z6852,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4797 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5615 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2530 113),(R Z6379 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3547,(R Z7156 u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z147,Z3854,Z7370,Z147⟩,⟨Z1071,(R Z5092 u100 100),Z1071,Z1071⟩,⟨(R u38 Z2034 38),Z5870,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),(R Z6564 u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z447 65),Z4240,(R (R Z7562 u88 88) u118 118),(R u65 Z447 65)⟩,⟨(R u26 Z1289 26),(R Z5271 u100 100),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨(R u122 Z2179 122),Z6132,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3162 127),Z6757,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,Z4660,(R Z7720 u116 116),Z694⟩,⟨Z1494,Z5409,Z1494,Z1494⟩,⟨Z2367,Z6263,Z2367,Z2367⟩,⟨Z3318,(R Z7050 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z913,(R Z4833 u72 72),Z913,Z913⟩,⟨Z1808,Z5693,Z1808,Z1808⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6416,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3618,(R Z7200 u118 118),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,Z7238,(R u65 Z23 65)⟩,⟨Z970,(R Z4876 u72 72),Z970,Z970⟩,⟨Z1871,(R Z5775 u100 100),Z1871,Z1871⟩,⟨Z2667,Z6463,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z233 65),(R Z3984 u72 72),(R Z7458 u116 116),(R u65 Z233 65)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5177,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),Z5982,(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u122 Z3005 122),Z6616,(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u15 Z531 15),Z4350,Z7634,(R u15 Z531 15)⟩,⟨(R Z1366 u31 31),Z5306,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u108 Z2274 108),Z6182,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u63 Z3233 63),(R (R Z6803 u88 88) u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4753 u72 72),(R (R Z7794 u116 116) u118 118),(R u15 Z732 15)⟩,⟨(R u26 Z1519 26),(R Z5467 u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6314,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3456,(R Z7105 u118 118),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3722,Z7265,(R u1 Z45 1)⟩,⟨Z986,(R Z4901 u72 72),Z986,Z986⟩,⟨(R u38 Z1935 38),Z5823,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R Z2750 u118 118),Z6503,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4032 u72 72),(R (R Z7509 u88 88) u116 116),(R u15 Z309 15)⟩,⟨Z1185,Z5202,Z1185,Z1185⟩,⟨Z2122,Z6007,Z2122,Z2122⟩,⟨(R u127 Z3056 127),(R Z6662 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4500,(R Z7657 u116 116),(R u76 Z602 76)⟩,⟨(R u32 Z1399 32),Z5325,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2330,Z6210,Z2330,Z2330⟩,⟨(R u127 Z3255 127),Z6831,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4781 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5499,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2504,(R Z6360 u88 88),Z2504,Z2504⟩,⟨Z3512,Z7129,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3793,(R (R Z7318 u88 88) u118 118),(R u1 Z104 1)⟩,⟨(R (R Z1022 u88 88) u116 116),Z5075,(R (R Z1022 u88 88) u116 116),(R (R Z1022 u88 88) u116 116)⟩,⟨Z2016,Z5855,Z2016,Z2016⟩,⟨(R u127 Z2850 127),Z6543,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z379 u6 6),Z4196,(R (R Z7536 u88 88) u116 116),(R Z379 u6 6)⟩,⟨(R u26 Z1238 26),(R Z5237 u100 100),(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u108 Z2164 108),Z6111,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u122 (R u108 Z3109 108) 122),Z6737,(R u122 (R u108 Z3109 108) 122),(R u122 (R u108 Z3109 108) 122)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4585 u100 100),(R Z7694 u116 116),(R u79 Z646 79)⟩,⟨Z1465,(R Z5378 u100 100),Z1465,Z1465⟩,⟨Z2355,Z6244,Z2355,Z2355⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6861 u118 118),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4803 u72 72) u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5638,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2534 113),(R (R Z6390 u88 88) u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3575,Z7176,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z160,Z3861,(R Z7401 u88 88),Z160⟩,⟨Z1076,Z5115,Z1076,Z1076⟩,⟨Z2038,Z5903,Z2038,Z2038⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6575,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z455,Z4254,Z7571,Z455⟩,⟨(R u26 Z1294 26),(R Z5276 u100 100),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2204,Z6140,Z2204,Z2204⟩,⟨(R u127 Z3166 127),(R Z6765 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u70 Z702 70),Z4682,Z7734,(R u70 Z702 70)⟩,⟨Z1499,Z5416,Z1499,Z1499⟩,⟨Z2380,Z6271,Z2380,Z2380⟩,⟨Z3325,(R Z7065 u116 116),Z3325,Z3325⟩⟩,⟨⟨Z938,(R Z4837 u72 72),Z938,Z938⟩,⟨(R Z1813 u100 100),Z5702,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2596 49),Z6435,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3633,(R Z7205 u88 88),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R (R Z7212 u88 88) u116 116),(R u1 Z5 1)⟩,⟨Z950,(R Z4846 u72 72),Z950,Z950⟩,⟨Z1821,(R Z5762 u100 100),Z1821,Z1821⟩,⟨(R u113 Z2632 113),(R Z6443 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3874,Z7424,(R u76 Z175 76)⟩,⟨Z1083,Z5135,Z1083,Z1083⟩,⟨(R u38 Z2043 38),Z5962,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u122 (R u113 Z2946 113) 122),Z6587,(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R Z481 u12 12),Z4298,Z7582,(R Z481 u12 12)⟩,⟨(R u26 Z1305 26),Z5293,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u108 Z2217 108),Z6155,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3202 u58 58),Z6783,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u70 Z712 70),Z4700,(R Z7745 u116 116),(R u70 Z712 70)⟩,⟨(R u32 Z1504 32),Z5440,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2390,(R Z6286 u118 118),Z2390,Z2390⟩,⟨Z3352,(R Z7085 u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3688,(R Z7246 u118 118),(R u65 Z28 65)⟩,⟨Z975,(R Z4883 u72 72),Z975,Z975⟩,⟨(R Z1918 u102 102),(R Z5780 u100 100),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2672,Z6480,Z2672,Z2672⟩⟩,⟨⟨(R u70 Z290 70),(R Z3998 u72 72),(R Z7489 u88 88),(R u70 Z290 70)⟩,⟨(R Z1154 u31 31),Z5188,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2084,Z5990,Z2084,Z2084⟩,⟨(R u122 (R Z3015 u90 90) 122),(R Z6624 u118 118),(R u122 (R Z3015 u90 90) 122),(R u122 (R Z3015 u90 90) 122)⟩⟩,⟨⟨(R u79 Z550 79),Z4360,(R Z7640 u116 116),(R u79 Z550 79)⟩,⟨Z1381,Z5311,Z1381,Z1381⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6190,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨(R u63 Z3239 63),(R Z6815 u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4765 u72 72),(R Z7812 u116 116),(R u79 Z742 79)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5481,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2454,Z6327,Z2454,Z2454⟩,⟨Z3488,Z7114,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3758,(R Z7275 u116 116),(R u70 (R u65 Z66 65) 70)⟩,⟨Z992,Z5060,Z992,Z992⟩,⟨Z1977,Z5840,Z1977,Z1977⟩,⟨Z2806,(R Z6522 u116 116),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z344 79),(R Z4042 u72 72),(R Z7515 u88 88),(R u79 Z344 79)⟩,⟨(R u32 Z1193 32),Z5207,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2133,(R Z6019 u116 116),Z2133,Z2133⟩,⟨Z3068,(R Z6690 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4562 u100 100),Z7669,(R u108 (R u76 Z607 76) 108)⟩,⟨(R u26 Z1409 26),Z5347,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2342,Z6220,Z2342,Z2342⟩,⟨(R u127 Z3260 127),Z6839,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4789 u72 72) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5505,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),(R Z6367 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3525,Z7138,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3813,(R Z7341 u118 118),(R u65 Z126 65)⟩,⟨Z1051,Z5082,Z1051,Z1051⟩,⟨Z2027,Z5860,Z2027,Z2027⟩,⟨Z2872,Z6555,Z2872,Z2872⟩⟩,⟨⟨(R u1 Z415 1),Z4224,(R Z7546 u88 88),(R u1 Z415 1)⟩,⟨Z1277,(R Z5248 u100 100),Z1277,Z1277⟩,⟨(R u122 Z2172 122),Z6122,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u63 Z3128 63),Z6748,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4636,Z7705,(R u79 Z658 79)⟩,⟨Z1478,Z5393,Z1478,Z1478⟩,⟨Z2360,Z6252,Z2360,Z2360⟩,⟨(R u127 Z3292 127),(R (R Z6881 u116 116) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4810 u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1765,(R Z5665 u100 100),Z1765,Z1765⟩,⟨Z2541,Z6406,Z2541,Z2541⟩,⟨Z3593,(R Z7185 u116 116),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R Z7225 u118 118),(R u1 Z9 1)⟩,⟨Z960,(R (R Z4861 u72 72) u100 100),Z960,Z960⟩,⟨Z1828,(R Z5767 u100 100),Z1828,Z1828⟩,⟨(R u113 Z2636 113),Z6454,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3880,Z7436,(R u1 Z212 1)⟩,⟨Z1091,(R Z5153 u100 100),Z1091,Z1091⟩,⟨Z2047,Z5968,Z2047,Z2047⟩,⟨(R u113 Z2955 113),(R Z6594 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4322,Z7590,(R u76 Z496 76)⟩,⟨Z1341,Z5297,Z1341,Z1341⟩,⟨(R u108 Z2224 108),(R Z6163 u118 118),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3213,(R Z6793 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u70 Z717 70),Z4716,(R Z7751 u116 116),(R u70 Z717 70)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z5449,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨Z2397,Z6298,Z2397,Z2397⟩,⟨Z3395,(R Z7089 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3704,Z7251,(R u65 Z34 65)⟩,⟨Z979,(R Z4892 u72 72),Z979,Z979⟩,⟨Z1923,(R Z5784 u100 100),Z1923,Z1923⟩,⟨(R u49 Z2707 49),(R Z6488 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R (R u70 Z297 70) u72 72) u102 102),(R (R Z4010 u72 72) u100 100),(R (R Z7498 u88 88) u116 116),(R (R (R u70 Z297 70) u72 72) u102 102)⟩,⟨Z1174,Z5192,Z1174,Z1174⟩,⟨Z2107,Z5995,Z2107,Z2107⟩,⟨(R u63 Z3024 63),Z6640,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4448,Z7645,(R u79 Z557 79)⟩,⟨Z1390,(R Z5317 u100 100),Z1390,Z1390⟩,⟨Z2302,Z6196,Z2302,Z2302⟩,⟨(R u127 Z3248 127),Z6821,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4772 u72 72),(R Z7828 u118 118),(R u79 Z746 79)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5490,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2478,(R Z6342 u118 118),Z2478,Z2478⟩,⟨Z3496,Z7119,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3762,(R Z7288 u118 118),(R u65 Z70 65)⟩,⟨Z1004,Z5066,Z1004,Z1004⟩,⟨Z2004,Z5845,Z2004,Z2004⟩,⟨(R u127 Z2834 127),Z6534,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z370,Z4128,(R Z7523 u88 88),Z370⟩,⟨(R u32 Z1199 32),Z5215,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2141,Z6102,Z2141,Z2141⟩,⟨(R (R Z3094 u44 44) u58 58),(R (R Z6702 u116 116) u118 118),(R (R Z3094 u44 44) u58 58),(R (R Z3094 u44 44) u58 58)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R Z4573 u100 100),(R Z7682 u116 116),(R u108 (R u76 Z611 76) 108)⟩,⟨(R u76 Z1430 76),Z5360,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2347,(R Z6227 u118 118),Z2347,Z2347⟩,⟨Z3264,(R Z6845 u116 116),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z767 15),(R Z4794 u72 72),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5610 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6372 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3542,(R Z7149 u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,Z7355,(R u65 Z130 65)⟩,⟨Z1058,Z5086,Z1058,Z1058⟩,⟨(R u38 Z2031 38),Z5866,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z2883,(R Z6560 u116 116),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z440 65),Z4237,(R Z7553 u88 88),(R u65 Z440 65)⟩,⟨(R Z1285 u90 90),Z5256,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u122 (R u108 Z2176 108) 122),Z6128,(R u122 (R u108 Z2176 108) 122),(R u122 (R u108 Z2176 108) 122)⟩,⟨(R u127 Z3152 127),Z6753,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z690,Z4657,Z7714,Z690⟩,⟨Z1491,Z5399,Z1491,Z1491⟩,⟨Z2364,Z6259,Z2364,Z2364⟩,⟨(R u127 Z3298 127),Z7046,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z903,(R (R Z4828 u72 72) u100 100),Z903,Z903⟩,⟨Z1788,(R Z5671 u100 100),Z1788,Z1788⟩,⟨(R u49 Z2547 49),Z6411,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3615,Z7193,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,Z7234,(R u65 Z20 65)⟩,⟨Z966,(R (R Z4865 u72 72) u100 100),Z966,Z966⟩,⟨Z1837,(R Z5771 u100 100),Z1837,Z1837⟩,⟨Z2664,Z6459,Z2664,Z2664⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3886,Z7446,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u70 Z1108 70),Z5165,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨Z2064,(R Z5975 u88 88),Z2064,Z2064⟩,⟨(R u122 Z2997 122),Z6604,(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z512,Z4342,(R Z7615 u116 116),Z512⟩,⟨(R Z1362 u31 31),Z5303,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u108 Z2269 108),Z6174,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u122 Z3222 122),(R Z6797 u88 88),(R u122 Z3222 122),(R u122 Z3222 122)⟩⟩,⟨⟨(R u15 Z728 15),Z4724,(R (R Z7766 u116 116) u118 118),(R u15 Z728 15)⟩,⟨(R u32 Z1515 32),Z5453,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6310,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3415,Z7097,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,Z7258,(R u1 Z39 1)⟩,⟨Z983,(R Z4898 u72 72),Z983,Z983⟩,⟨(R u38 Z1929 38),(R Z5788 u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2743 113),Z6498,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4024 u72 72),(R Z7504 u88 88),(R u15 Z302 15)⟩,⟨(R Z1180 u88 88),(R Z5198 u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2116,Z6003,Z2116,Z2116⟩,⟨(R u127 Z3049 127),(R Z6648 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4476 u100 100),(R Z7650 u118 118),(R u76 Z599 76)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5322,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨Z2326,Z6202,Z2326,Z2326⟩,⟨(R u127 Z3252 127),(R Z6827 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4778 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 Z1617 32),Z5496,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2494,(R Z6354 u88 88),Z2494,Z2494⟩,⟨Z3505,(R Z7125 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3767,(R Z7310 u88 88),(R u1 Z90 1)⟩,⟨(R (R Z1019 u88 88) u116 116),Z5071,(R (R Z1019 u88 88) u116 116),(R (R Z1019 u88 88) u116 116)⟩,⟨Z2010,Z5851,Z2010,Z2010⟩,⟨(R u127 Z2846 127),Z6539,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z376 u6 6),Z4176,(R (R Z7528 u88 88) u116 116),(R Z376 u6 6)⟩,⟨Z1205,Z5220,Z1205,Z1205⟩,⟨(R (R Z2159 u44 44) u58 58),Z6107,(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,⟨(R u122 (R u108 Z3100 108) 122),(R Z6734 u88 88),(R u122 (R u108 Z3100 108) 122),(R u122 (R u108 Z3100 108) 122)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4578 u100 100),Z7689,(R u15 Z622 15)⟩,⟨Z1452,(R Z5375 u100 100),Z1452,Z1452⟩,⟨Z2351,(R Z6240 u88 88),Z2351,Z2351⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z6853 u116 116),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4798 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1712,(R Z5616 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2531 113),(R Z6380 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3566,(R Z7168 u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z148,Z3858,(R Z7381 u118 118),Z148⟩,⟨Z1072,Z5095,Z1072,Z1072⟩,⟨Z2035,Z5871,Z2035,Z2035⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6570,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z449 65),Z4244,(R (R (R Z7564 u88 88) u116 116) u118 118),(R u65 Z449 65)⟩,⟨(R u26 Z1290 26),(R Z5273 u100 100),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u122 Z2181 122),Z6135,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨(R u127 Z3163 127),Z6760,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z695 u6 6),Z4664,(R Z7727 u116 116),(R Z695 u6 6)⟩,⟨Z1495,Z5412,Z1495,Z1495⟩,⟨(R u38 Z2368 38),Z6264,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3319,(R Z7051 u118 118),Z3319,Z3319⟩⟩,⟨⟨(R Z914 u90 90),(R Z4834 u72 72),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1809,Z5694,Z1809,Z1809⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6423,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3619,(R Z7202 u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3680,Z7240,(R u65 Z24 65)⟩,⟨Z971,(R Z4877 u72 72),Z971,Z971⟩,⟨(R u38 Z1873 38),(R Z5776 u100 100),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2668,Z6464,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z237 65),(R Z3986 u72 72),(R Z7459 u118 118),(R u65 Z237 65)⟩,⟨Z1129,Z5178,Z1129,Z1129⟩,⟨(R (R Z2080 u72 72) u102 102),Z5983,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u122 Z3008 122),(R Z6618 u116 116),(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4352,Z7635,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1369,Z5307,Z1369,Z1369⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6184,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨(R u63 Z3234 63),(R (R Z6804 u88 88) u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4756 u72 72),Z7799,(R u15 Z734 15)⟩,⟨Z1534,(R Z5469 u100 100),Z1534,Z1534⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6315,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3458,Z7108,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3724,Z7268,(R u70 (R u65 Z62 65) 70)⟩,⟨Z987,(R Z4902 u72 72),Z987,Z987⟩,⟨(R u38 Z1936 38),Z5824,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u38 Z2767 38),Z6507,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4034 u72 72),(R (R Z7510 u88 88) u118 118),(R u15 Z320 15)⟩,⟨(R u32 Z1187 32),Z5203,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2125,Z6008,Z2125,Z2125⟩,⟨(R u127 Z3057 127),(R Z6663 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4502,Z7660,(R u76 Z603 76)⟩,⟨(R u32 Z1401 32),Z5326,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2338,Z6211,Z2338,Z2338⟩,⟨(R u127 Z3256 127),Z6832,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4782 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u32 (R Z1628 u31 31) 32),Z5500,(R u32 (R Z1628 u31 31) 32),(R u32 (R Z1628 u31 31) 32)⟩,⟨(R u49 Z2509 49),(R Z6362 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3517,Z7130,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3794,Z7333,(R u65 Z115 65)⟩,⟨Z1023,Z5076,Z1023,Z1023⟩,⟨Z2019,Z5856,Z2019,Z2019⟩,⟨(R u127 Z2852 127),Z6544,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z406,Z4204,(R (R Z7537 u88 88) u118 118),Z406⟩,⟨(R u26 Z1241 26),Z5240,(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨(R u122 (R u108 Z2165 108) 122),(R Z6114 u88 88),(R u122 (R u108 Z2165 108) 122),(R u122 (R u108 Z2165 108) 122)⟩,⟨(R u122 (R u108 Z3113 108) 122),Z6738,(R u122 (R u108 Z3113 108) 122),(R u122 (R u108 Z3113 108) 122)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4587 u100 100),(R Z7695 u118 118),(R u79 Z647 79)⟩,⟨(R Z1468 u31 31),(R Z5379 u100 100),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u38 Z2356 38),Z6246,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3272 63),Z6865,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4805 u72 72),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5639,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2535 113),(R (R Z6391 u88 88) u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3578,Z7177,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3863,(R Z7403 u88 88),(R Z162 u12 12)⟩,⟨Z1077,Z5126,Z1077,Z1077⟩,⟨Z2039,Z5915,Z2039,Z2039⟩,⟨Z2912,Z6576,Z2912,Z2912⟩⟩,⟨⟨Z459,Z4256,(R Z7575 u116 116),Z459⟩,⟨(R u26 Z1296 26),Z5285,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R Z2210 u44 44),Z6143,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3177,Z6767,Z3177,Z3177⟩⟩,⟨⟨(R u70 Z705 70),Z4684,Z7737,(R u70 Z705 70)⟩,⟨Z1500,Z5417,Z1500,Z1500⟩,⟨Z2381,Z6272,Z2381,Z2381⟩,⟨Z3326,Z7071,Z3326,Z3326⟩⟩,⟨⟨Z940,(R (R Z4839 u72 72) u100 100),Z940,Z940⟩,⟨(R Z1814 u100 100),Z5704,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2597 49),Z6436,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3635,(R Z7207 u88 88),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R (R Z7213 u88 88) u118 118),(R u1 Z6 1)⟩,⟨Z951,(R Z4847 u72 72),Z951,Z951⟩,⟨Z1822,(R Z5764 u100 100),Z1822,Z1822⟩,⟨(R u113 Z2633 113),(R Z6444 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3875,Z7426,(R u76 Z181 76)⟩,⟨Z1085,Z5137,Z1085,Z1085⟩,⟨(R u38 Z2044 38),Z5963,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u122 (R u113 Z2947 113) 122),Z6588,(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u76 Z486 76),Z4302,(R Z7585 u116 116),(R u76 Z486 76)⟩,⟨(R (R u26 Z1310 26) u58 58),Z5294,(R (R u26 Z1310 26) u58 58),(R (R u26 Z1310 26) u58 58)⟩,⟨(R u108 Z2218 108),Z6156,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R Z3203 u58 58),Z6784,(R Z3203 u58 58),(R Z3203 u58 58)⟩⟩,⟨⟨(R u70 Z714 70),Z4710,(R Z7746 u118 118),(R u70 Z714 70)⟩,⟨(R u26 Z1506 26),Z5441,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2393,(R Z6287 u118 118),Z2393,Z2393⟩,⟨Z3357,(R Z7086 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3697,Z7248,(R u65 Z29 65)⟩,⟨Z976,(R Z4885 u72 72),Z976,Z976⟩,⟨(R Z1919 u102 102),(R Z5781 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2673,(R Z6482 u116 116),Z2673,Z2673⟩⟩,⟨⟨(R (R u70 Z294 70) u72 72),(R Z4000 u72 72),(R Z7490 u88 88),(R (R u70 Z294 70) u72 72)⟩,⟨Z1167,Z5189,Z1167,Z1167⟩,⟨Z2095,Z5991,Z2095,Z2095⟩,⟨(R u122 (R Z3016 u90 90) 122),Z6631,(R u122 (R Z3016 u90 90) 122),(R u122 (R Z3016 u90 90) 122)⟩⟩,⟨⟨(R u79 Z551 79),Z4362,(R Z7641 u118 118),(R u79 Z551 79)⟩,⟨Z1382,Z5312,Z1382,Z1382⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6192,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨(R u63 Z3241 63),Z6818,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4767 u72 72),(R (R Z7815 u116 116) u118 118),(R u79 Z743 79)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5484,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2475 u44 44),Z6336,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3489,(R Z7115 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3759,(R Z7276 u118 118),(R u70 (R u65 Z67 65) 70)⟩,⟨Z995,Z5061,Z995,Z995⟩,⟨Z1978,Z5841,Z1978,Z1978⟩,⟨(R u63 Z2814 63),(R Z6526 u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4044 u72 72),(R (R Z7519 u88 88) u116 116),(R u79 Z346 79)⟩,⟨(R u32 Z1196 32),Z5210,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2134,(R Z6022 u118 118),Z2134,Z2134⟩,⟨Z3071,(R Z6691 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z608 76),(R Z4564 u100 100),(R Z7670 u116 116),(R u76 Z608 76)⟩,⟨(R u32 Z1412 32),Z5349,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2343,(R Z6222 u116 116),Z2343,Z2343⟩,⟨(R u127 Z3261 127),Z6840,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4791 u72 72),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5506,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2524 49),(R Z6368 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3528,(R Z7142 u116 116),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,Z7343,(R u65 Z127 65)⟩,⟨Z1052,Z5083,Z1052,Z1052⟩,⟨Z2028,Z5863,Z2028,Z2028⟩,⟨Z2875,Z6556,Z2875,Z2875⟩⟩,⟨⟨(R u1 Z426 1),Z4228,(R Z7548 u88 88),(R u1 Z426 1)⟩,⟨Z1280,Z5251,Z1280,Z1280⟩,⟨(R u108 Z2173 108),Z6124,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u63 Z3139 63),Z6749,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4638,Z7708,(R u79 Z659 79)⟩,⟨Z1479,Z5394,Z1479,Z1479⟩,⟨Z2361,Z6254,Z2361,Z2361⟩,⟨(R u127 Z3293 127),(R Z7039 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z864,(R Z4811 u72 72),Z864,Z864⟩,⟨Z1770,(R Z5668 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2542 49),Z6407,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3595,(R Z7186 u118 118),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3656,Z7227,(R u1 Z12 1)⟩,⟨Z962,(R (R Z4862 u72 72) u100 100),Z962,Z962⟩,⟨Z1830,(R Z5768 u100 100),Z1830,Z1830⟩,⟨(R Z2645 u116 116),Z6455,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u1 Z213 1),Z3881,Z7437,(R u1 Z213 1)⟩,⟨Z1094,(R Z5154 u100 100),Z1094,Z1094⟩,⟨Z2048,Z5970,Z2048,Z2048⟩,⟨(R u113 Z2956 113),(R Z6595 u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 Z498 76),(R Z4330 u100 100),(R Z7594 u116 116),(R u76 Z498 76)⟩,⟨Z1343,Z5299,Z1343,Z1343⟩,⟨Z2229,(R Z6164 u118 118),Z2229,Z2229⟩,⟨(R u122 Z3215 122),(R Z6794 u88 88),(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨Z720,Z4718,(R Z7752 u118 118),Z720⟩,⟨(R u32 (R u26 Z1512 26) 32),Z5450,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨(R Z2398 u102 102),Z6302,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3397,(R Z7091 u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z35,Z3706,Z7253,Z35⟩,⟨Z980,(R Z4894 u72 72),Z980,Z980⟩,⟨(R u38 Z1925 38),(R Z5785 u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2719 49),Z6494,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),(R (R Z4012 u72 72) u100 100),(R Z7501 u88 88),(R (R u70 Z298 70) u102 102)⟩,⟨(R Z1176 u88 88),Z5193,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2108,Z5996,Z2108,Z2108⟩,⟨(R u63 Z3025 63),(R Z6642 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4454,Z7646,(R u76 Z593 76)⟩,⟨Z1392,Z5319,Z1392,Z1392⟩,⟨Z2312,Z6198,Z2312,Z2312⟩,⟨(R u127 Z3249 127),Z6822,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4774 u72 72) u100 100),(R (R Z7830 u116 116) u118 118),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5491,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2479 u44 44),(R Z6343 u118 118),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3498,Z7120,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3763,(R (R Z7290 u116 116) u118 118),(R u65 Z71 65)⟩,⟨Z1010,Z5068,Z1010,Z1010⟩,⟨Z2006,Z5847,Z2006,Z2006⟩,⟨(R u127 Z2837 127),Z6535,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z372,Z4130,(R Z7524 u88 88),Z372⟩,⟨(R u32 Z1200 32),Z5216,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2143,Z6103,Z2143,Z2143⟩,⟨(R (R Z3095 u44 44) u58 58),(R (R Z6703 u116 116) u118 118),(R (R Z3095 u44 44) u58 58),(R (R Z3095 u44 44) u58 58)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4574 u100 100),(R Z7683 u118 118),(R u76 Z612 76)⟩,⟨(R u76 Z1440 76),Z5361,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2348,(R Z6228 u118 118),Z2348,Z2348⟩,⟨(R u63 Z3265 63),(R Z6846 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4795 u72 72),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5613 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6375 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3543,(R Z7150 u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z139,Z3831,(R Z7359 u116 116),Z139⟩,⟨Z1063,Z5087,Z1063,Z1063⟩,⟨(R u38 Z2032 38),Z5867,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2884,(R Z6562 u118 118),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z441 65),Z4238,(R (R Z7554 u88 88) u116 116),(R u65 Z441 65)⟩,⟨(R Z1286 u90 90),(R Z5269 u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2177 108),Z6130,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3153 127),Z6754,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z692 u6 6),Z4658,(R Z7715 u116 116),(R Z692 u6 6)⟩,⟨Z1492,Z5400,Z1492,Z1492⟩,⟨(R u38 Z2365 38),Z6260,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3316 u96 96),Z7047,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z906,(R Z4830 u72 72),Z906,Z906⟩,⟨Z1789,Z5689,Z1789,Z1789⟩,⟨(R u49 Z2548 49),Z6412,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3616,Z7195,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R Z7235 u116 116),(R u65 Z21 65)⟩,⟨Z967,(R (R Z4866 u72 72) u100 100),Z967,Z967⟩,⟨(R Z1840 u44 44),(R Z5773 u100 100),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2665,Z6460,Z2665,Z2665⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z3980 u72 72),(R Z7450 u116 116),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u70 Z1110 70),Z5174,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5976 u88 88),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u122 Z3002 122),Z6607,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u15 Z524 15),Z4344,(R Z7616 u118 118),(R u15 Z524 15)⟩,⟨(R Z1363 u31 31),Z5304,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u108 Z2271 108),(R Z6178 u88 88),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3227 u118 118),(R Z6799 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4751 u72 72),(R Z7779 u116 116),(R u15 Z730 15)⟩,⟨(R u32 Z1516 32),(R Z5465 u100 100),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6311,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3420,Z7100,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3719,(R Z7262 u116 116),(R u1 Z43 1)⟩,⟨Z984,(R Z4899 u72 72),Z984,Z984⟩,⟨(R u38 Z1930 38),Z5819,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2744 113),Z6499,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4026 u72 72),(R Z7505 u88 88),(R u15 Z305 15)⟩,⟨Z1181,Z5200,Z1181,Z1181⟩,⟨Z2119,Z6004,Z2119,Z2119⟩,⟨(R u127 Z3050 127),Z6659,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),Z4482,Z7653,(R u108 (R u76 Z600 76) 108)⟩,⟨(R u26 Z1396 26),Z5323,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2327,Z6203,Z2327,Z2327⟩,⟨(R u127 Z3253 127),Z6829,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4779 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 Z1623 32),Z5497,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u108 Z2497 108),(R Z6356 u88 88),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3506,(R Z7126 u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3773,(R Z7313 u88 88),(R u1 Z91 1)⟩,⟨(R Z1020 u116 116),Z5072,(R Z1020 u116 116),(R Z1020 u116 116)⟩,⟨Z2013,Z5853,Z2013,Z2013⟩,⟨(R u127 Z2847 127),Z6540,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z377 u6 6),Z4190,(R (R Z7529 u88 88) u118 118),(R Z377 u6 6)⟩,⟨Z1235,Z5221,Z1235,Z1235⟩,⟨(R (R Z2162 u44 44) u58 58),Z6108,(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,⟨(R u122 Z3101 122),Z6735,(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4580 u100 100),Z7690,(R u15 Z634 15)⟩,⟨Z1455,(R Z5376 u100 100),Z1455,Z1455⟩,⟨Z2352,Z6242,Z2352,Z2352⟩,⟨(R u63 Z3269 63),(R Z6854 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4800 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1723 38),Z5634,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2532 113),(R Z6386 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3570,(R (R Z7170 u116 116) u118 118),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z153,Z3859,(R Z7399 u88 88),Z153⟩,⟨Z1074,Z5099,Z1074,Z1074⟩,⟨Z2036,Z5872,Z2036,Z2036⟩,⟨(R (R Z2909 u88 88) u118 118),Z6571,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z450 65),Z4246,Z7567,(R u65 Z450 65)⟩,⟨(R u26 Z1291 26),(R Z5274 u100 100),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R u122 Z2182 122),Z6136,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨(R u127 Z3164 127),(R Z6761 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z696 u6 6),Z4678,(R Z7728 u118 118),(R Z696 u6 6)⟩,⟨Z1496,Z5414,Z1496,Z1496⟩,⟨Z2377,Z6267,Z2377,Z2377⟩,⟨Z3320,(R Z7054 u88 88),Z3320,Z3320⟩⟩,⟨⟨(R Z915 u90 90),(R Z4835 u72 72),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1810,Z5697,Z1810,Z1810⟩,⟨(R u113 Z2577 113),Z6428,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3620,(R Z7203 u88 88),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3683,Z7241,(R u65 Z25 65)⟩,⟨Z972,(R Z4879 u72 72),Z972,Z972⟩,⟨Z1897,(R Z5777 u100 100),Z1897,Z1897⟩,⟨Z2669,Z6467,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z238 65),(R Z3988 u72 72),(R Z7465 u116 116),(R u65 Z238 65)⟩,⟨Z1130,Z5179,Z1130,Z1130⟩,⟨(R (R Z2081 u72 72) u100 100),Z5984,(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u122 Z3012 122),(R Z6619 u116 116),(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4354,Z7636,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1370,Z5308,Z1370,Z1370⟩,⟨(R u108 (R u76 Z2278 76) 108),Z6186,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u63 Z3235 63),Z6808,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4758 u72 72) u100 100),(R Z7800 u116 116),(R u15 Z735 15)⟩,⟨Z1535,(R Z5470 u100 100),Z1535,Z1535⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6316,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3460,Z7109,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,(R Z7269 u116 116),(R u65 Z63 65)⟩,⟨Z988,(R Z4903 u72 72),Z988,Z988⟩,⟨(R u38 Z1938 38),Z5828,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u38 Z2769 38),Z6512,(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4036 u72 72),(R Z7512 u88 88),(R u79 Z340 79)⟩,⟨(R u32 Z1190 32),Z5204,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2128,Z6014,Z2128,Z2128⟩,⟨(R u127 Z3061 127),(R Z6666 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z4504,Z7663,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1403,(R Z5342 u100 100),Z1403,Z1403⟩,⟨Z2339,Z6212,Z2339,Z2339⟩,⟨(R u127 Z3257 127),Z6835,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4783 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5502,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2511 49),(R Z6363 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3519,Z7133,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3799,Z7334,(R u65 Z116 65)⟩,⟨Z1025,(R Z5078 u100 100),Z1025,Z1025⟩,⟨Z2022,Z5857,Z2022,Z2022⟩,⟨Z2855,Z6547,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z408 1),Z4208,(R Z7539 u88 88),(R u1 Z408 1)⟩,⟨Z1254,Z5243,Z1254,Z1254⟩,⟨(R u108 Z2166 108),(R Z6115 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u108 Z3116 108),Z6739,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4588 u100 100),Z7698,(R u79 Z648 79)⟩,⟨(R Z1469 u31 31),(R Z5380 u100 100),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u38 Z2357 38),Z6248,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6866 u116 116),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4806 u72 72),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5640,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2537 113),(R (R Z6396 u88 88) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3579,Z7178,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z164,Z3864,(R Z7404 u88 88),Z164⟩,⟨Z1078,(R Z5128 u100 100),Z1078,Z1078⟩,⟨Z2040,(R Z5947 u118 118),Z2040,Z2040⟩,⟨(R u49 Z2932 49),Z6578,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u26 Z465 26),Z4262,(R Z7576 u118 118),(R u26 Z465 26)⟩,⟨(R u26 Z1299 26),Z5288,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2212 u44 44),Z6144,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3197,Z6768,Z3197,Z3197⟩⟩,⟨⟨(R u70 Z706 70),Z4688,(R Z7738 u116 116),(R u70 Z706 70)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5436,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨Z2384,Z6278,Z2384,Z2384⟩,⟨Z3328,(R Z7082 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z941,(R Z4841 u72 72),Z941,Z941⟩,⟨(R Z1815 u100 100),Z5706,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2598 49),(R Z6438 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3637,(R Z7208 u88 88),Z3637,Z3637⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31843 ok31843)
