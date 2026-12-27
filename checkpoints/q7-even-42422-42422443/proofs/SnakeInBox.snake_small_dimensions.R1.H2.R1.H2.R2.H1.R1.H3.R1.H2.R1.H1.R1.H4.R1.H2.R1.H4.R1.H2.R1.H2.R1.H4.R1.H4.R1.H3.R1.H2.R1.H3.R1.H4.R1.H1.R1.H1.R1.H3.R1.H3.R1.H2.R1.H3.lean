import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s35157 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 108864268189732) (lf 57349)) (node (lf 15944730714125) (lf 7896071233846752313360) (lf 15944730714125) (lf 15944730714125)) (node (lf 9445602264933595545760) (lf 8855419050058031251528) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15503777959) (lf 1099000918181838922) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205143287027277830) (lf 3522881) (lf 8707755008982864412714) (lf 9740205143287027277830)) (node (lf 3557072901) (lf 8043708241229526974488) (lf 3557072901) (lf 3557072901)) (node (lf 50033081294923) (lf 1004413776705437704) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194343) (lf 882808890184990728) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 3375481) (lf 9003074066341757288518) (lf 13892706443)) (node (lf 1581201) (lf 981880382318608430) (lf 1581201) (lf 1581201)) (node (lf 1089990970752647314) (lf 122606686879780) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 2023543) (lf 846777894411108364) (lf 2023543) (lf 2023543))) (node (node (lf 85771907383428) (lf 900825489529700416) (lf 85771907383428) (lf 85771907383428)) (node (lf 11511056563710617616408) (lf 1135024762163740724) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 630813) (lf 891817741525762098) (lf 630813) (lf 630813)) (node (lf 139105067180221) (lf 846777894947979284) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1335435) (lf 3490073) (lf 1044946171204288548) (lf 1335435)) (node (lf 846763051944411276) (lf 9298239956233342550032) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125907571875973) (lf 1117012562409111628) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835899593) (lf 6789032397843495747592) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1006739467) (lf 3293515) (lf 9002920932959310135346) (lf 1006739467)) (node (lf 15503515783) (lf 9297942725255005323292) (lf 15503515783) (lf 15503515783)) (node (lf 1053962173196812426) (lf 1004396184787566604) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507192107241) (lf 666609713080860684) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1187983) (lf 734172510832263184) (lf 1187983) (lf 1187983)) (node (lf 837769598262853778) (lf 9150485876150976970798) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1540295949585891350) (lf 122609640030244) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 9150697582724241866934) (lf 8560172032700990390284) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14429642887) (lf 119859854393420) (lf 14429642887) (lf 14429642887)) (node (lf 32439015923739) (lf 981884780365381686) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 1004411580903374904) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14093889000144529899582) (lf 7748515297854340235284) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 1062952877293404198) (lf 10000343173)) (node (lf 1826971) (lf 9150368770466037219352) (lf 1826971) (lf 1826971)) (node (lf 118211393167559) (lf 1135039055815114836) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726059) (lf 8559955857719852957704) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624369291) (lf 3244381) (lf 8707773031077955321912) (lf 13624369291)) (node (lf 102816082649227) (lf 864776895999770652) (lf 102816082649227) (lf 102816082649227)) (node (lf 1504262753983447054) (lf 1044957718492545036) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 8255332435) (lf 828739301008506892) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570453523) (lf 89620667072540) (lf 5570453523) (lf 5570453523)) (node (lf 11363716797751741415444) (lf 981884780365135924) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 16644751560) (lf 891817740720455718) (lf 16644751560) (lf 16644751560)) (node (lf 17249018101) (lf 747678904554389524) (lf 17249018101) (lf 17249018101))) (node (node (lf 101715094462613) (lf 684626313297985552) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224227824150620029082) (lf 9150485886046581620800) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 127558315638888) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 801731996492808228) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 7231952432688632627242) (lf 11208302727)) (node (lf 532513) (lf 7084387477402337886232) (lf 532513) (lf 532513)) (node (lf 13490512069) (lf 122604673597448) (lf 13490512069) (lf 13490512069)) (node (lf 139104396091627) (lf 7231889363602151653384) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 85771571798154) (lf 3309929) (lf 1062977068025610344) (lf 85771571798154)) (node (lf 11142112669538808283150) (lf 927827290783072284) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16107815056) (lf 882810540257738772) (lf 16107815056) (lf 16107815056)) (node (lf 66528305913909) (lf 8560036924712169029644) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 46731190542357) (lf 5637570595) (lf 46731190542357) (lf 46731190542357)) (node (lf 7010591510958326464662) (lf 109956800512052) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 138003407790235) (lf 1004410480452206634) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599003) (lf 8707610881700160389140) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107144219) (lf 783705505637187600) (lf 6107144219) (lf 6107144219)) (node (lf 516151) (lf 8043744292016778559552) (lf 516151) (lf 516151)) (node (lf 1099008067021611204) (lf 909835989198389318) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17248952513) (lf 103366038798372) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 155659) (lf 3375377) (lf 129754989428772) (lf 155659)) (node (lf 10477894764999764770828) (lf 900799095412162576) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 680003) (lf 113255335444556) (lf 680003) (lf 680003)) (node (lf 66527500755017) (lf 1062972121699680338) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10268778631) (lf 3227973) (lf 846777896961245234) (lf 10268778631)) (node (lf 30239724199943) (lf 1116976278525345816) (lf 30239724199943) (lf 30239724199943)) (node (lf 50032947060747) (lf 1044957718224109576) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040943791) (lf 1098981672299167752) (lf 16040943791) (lf 16040943791))) (node (node (lf 7600842263877932630150) (lf 3539321) (lf 9003056058540317540434) (lf 7600842263877932630150)) (node (lf 1466419) (lf 819750794793762862) (lf 1466419) (lf 1466419)) (node (lf 5704933397) (lf 122607492284452) (lf 5704933397) (lf 5704933397)) (node (lf 7986798679) (lf 7748461250260765179916) (lf 7986798679) (lf 7986798679))) (node (node (lf 1677910023) (lf 107215269232704) (lf 1677910023) (lf 1677910023)) (node (lf 12953526455) (lf 837769591886659638) (lf 12953526455) (lf 12953526455)) (node (lf 1827035) (lf 1004418177570586674) (lf 1827035) (lf 1827035)) (node (lf 139104664527037) (lf 7748461254658811691028) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1089541) (lf 3473695) (lf 1098993765584617508) (lf 1089541)) (node (lf 221199) (lf 6715317487938654404632) (lf 221199) (lf 221199)) (node (lf 1026930679425286276) (lf 1135043453861691468) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712016073) (lf 7453115184498247565320) (lf 16712016073) (lf 16712016073))) (node (node (lf 2885804043) (lf 3539279) (lf 9003056040948131495986) (lf 2885804043)) (node (lf 1908903) (lf 85767007666204) (lf 1908903) (lf 1908903)) (node (lf 42336231399437) (lf 1004403881369075724) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974511) (lf 6789068428839538032652) (lf 1974511) (lf 1974511))) (node (node (lf 10805715085) (lf 864780748316999696) (lf 10805715085) (lf 10805715085)) (node (lf 8929061901273685835922) (lf 963865983540953134) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16577650899) (lf 129757338239012) (lf 16577650899) (lf 16577650899)) (node (lf 66528306077753) (lf 8707754992490189996044) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 13745439023113) (lf 119852807913507) (lf 13745439023113) (lf 13745439023113)) (node (lf 11585104751532957843482) (lf 864793388137316410) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1876163) (lf 1044940129259290680) (lf 1876163) (lf 1876163)) (node (lf 2105567) (lf 8560181044298291658772) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221666949) (lf 3359023) (lf 9002893904764476096550) (lf 13221666949)) (node (lf 1564815) (lf 864774695634239512) (lf 1564815) (lf 1564815)) (node (lf 118211393151111) (lf 14965792804) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250155) (lf 765686706262540296) (lf 16846250155) (lf 16846250155))) (node (node (lf 1140957195) (lf 3440993) (lf 891820490975920196) (lf 1140957195)) (node (lf 1053944579064422562) (lf 9150449837458353291292) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16040714439) (lf 1099000914021089292) (lf 16040714439) (lf 16040714439)) (node (lf 16846332147) (lf 909804095509135372) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161191059) (lf 927831143905607708) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 864793387331960884) (lf 65424633258023) (lf 65424633258023)) (node (lf 136353804779672) (lf 1004418176765280294) (lf 136353804779672) (lf 136353804779672)) (node (lf 17249018089) (lf 103364025417748) (lf 17249018089) (lf 17249018089))) (node (node (lf 88520954912905) (lf 702640710196887568) (lf 88520954912905) (lf 88520954912905)) (node (lf 139101174472891) (lf 963875879145537600) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852630117) (lf 891820491177246788) (lf 7852630117) (lf 7852630117)) (node (lf 8658067521) (lf 1044926379994693668) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208417415) (lf 3277113) (lf 8560118005998136262698) (lf 11208417415)) (node (lf 10805780625) (lf 864774696439644184) (lf 10805780625) (lf 10805780625)) (node (lf 13490512009) (lf 1004396184519131144) (lf 13490512009) (lf 13490512009)) (node (lf 131957302051044) (lf 846774595607740424) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1140973579) (lf 3285391) (lf 9002902928456405270596) (lf 1140973579)) (node (lf 11745452175) (lf 981870486714220572) (lf 11745452175) (lf 11745452175)) (node (lf 50033618231379) (lf 909832138022010900) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582258228) (lf 6789167508031340363788) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 83417800140907063963435012) (lf 138549404860468) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9076653868811560468630) (lf 5637767220) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021967331803290) (lf 1004418177033715754) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846250203) (lf 846770198366470164) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107389979) (lf 79169937899536) (lf 6107389979) (lf 6107389979)) (node (lf 1564855) (lf 9298140903429819285568) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 1044943978019749958) (lf 7047274567) (lf 7047274567)) (node (lf 3195139) (lf 1044932977064558628) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 945863679390810148) (lf 1138821)) (node (lf 88521223348365) (lf 1080943082922934288) (lf 88521223348365) (lf 88521223348365)) (node (lf 1728707) (lf 117653516222540) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040712) (lf 1062977070374420584) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10268778629) (lf 3162439) (lf 909830490767835186) (lf 10268778629)) (node (lf 10847144912193109418018) (lf 9298239960631389061144) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99739700883462732043010058) (lf 1099000913752653832) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8855513644349823500462) (lf 8707754990291166740488) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10035172900632860393480) (lf 3416479) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 63225475784723) (lf 7379562416274619760686) (lf 63225475784723) (lf 63225475784723)) (node (lf 7852433477) (lf 14966816804) (lf 7852433477) (lf 7852433477)) (node (lf 16712130791) (lf 882808890453426188) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838921751) (lf 981890282822516800) (lf 5838921751) (lf 5838921751)) (node (lf 16711622839) (lf 8855301946572114755638) (lf 16711622839) (lf 16711622839)) (node (lf 843877) (lf 1062972119552196658) (lf 843877) (lf 843877)) (node (lf 1153060609606910140) (lf 882808890990297108) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 846770199574429734) (lf 4630585349)) (node (lf 1319067) (lf 8855139800492854706200) (lf 1319067) (lf 1319067)) (node (lf 56630687899719) (lf 1135020364117213262) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742795) (lf 9002641686692668473352) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3277139) (lf 1098981675520393272) (lf 5033517067)) (node (lf 1908873) (lf 7084369465202851627036) (lf 1908873) (lf 1908873)) (node (lf 7315497029) (lf 1004410478438940684) (lf 7315497029) (lf 7315497029)) (node (lf 1974509) (lf 7453151215494289850380) (lf 1974509) (lf 1974509))) (node (node (lf 1319057) (lf 981874338628845584) (lf 1319057) (lf 1319057)) (node (lf 29140480991253) (lf 1135002771931168814) (lf 29140480991253) (lf 29140480991253)) (node (lf 16577650839) (lf 860285396503117862) (lf 16577650839) (lf 16577650839)) (node (lf 13872528070710259417144) (lf 8707773006888699510796) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 31338296188949) (lf 138551552344148) (lf 31338296188949) (lf 31338296188949)) (node (lf 103916399583387) (lf 900822185156345914) (lf 103916399583387) (lf 103916399583387)) (node (lf 1892515) (lf 1098983324787834936) (lf 1892515) (lf 1892515)) (node (lf 2056415) (lf 9002920916466635718676) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1543577607) (lf 3522863) (lf 8707809049979369701414) (lf 1543577607)) (node (lf 2214830097) (lf 981868287690702872) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 122609103093823) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129722712141) (lf 882780298319003656) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5167521805) (lf 3539297) (lf 1062957276816310340) (lf 5167521805)) (node (lf 2885984269) (lf 8855337961075482624028) (lf 2885984269) (lf 2885984269)) (node (lf 113813078204559) (lf 1004393986301149204) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880243) (lf 1098955282677268492) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161240211) (lf 95662008336430) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 105558217064500) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107586587) (lf 1098983323579875366) (lf 6107586587) (lf 6107586587)) (node (lf 2056315) (lf 945837291111481364) (lf 2056315) (lf 2056315))) (node (node (lf 10268876937) (lf 7600761199080276983824) (lf 10268876937) (lf 10268876937)) (node (lf 138551351550138) (lf 1135012667535753280) (lf 138551351550138) (lf 138551351550138)) (node (lf 7852564517) (lf 945863686705791044) (lf 7852564517) (lf 7852564517)) (node (lf 1056881) (lf 828755793682972708) (lf 1056881) (lf 1056881)))) (node (node (node (lf 1122313) (lf 3506491) (lf 945859287249993770) (lf 1122313)) (node (lf 1335331) (lf 9150449835259330035736) (lf 1335331) (lf 1335331)) (node (lf 15638012101) (lf 1004403881100640264) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 8707664918298619166728) (lf 1957999) (lf 1957999))) (node (node (lf 5301723147) (lf 3506545) (lf 8560235113882099269700) (lf 5301723147)) (node (lf 16040452239) (lf 9298140883638609985564) (lf 16040452239) (lf 16040452239)) (node (lf 63227757748243) (lf 1044940126843371540) (lf 63227757748243) (lf 63227757748243)) (node (lf 139104933028083) (lf 8560054939110678544396) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 83418980840616371454885892) (lf 981884785264377910) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 66524279136309) (lf 138546787221556) (lf 66524279136309) (lf 66524279136309)) (node (lf 1024091) (lf 1062972119015325738) (lf 1024091) (lf 1024091)) (node (lf 68727732084845) (lf 6789203541226405904404) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14698127515) (lf 7084369458605781860368) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 109956800544840) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040927463) (lf 1098987173548294214) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 882806686598234148) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138823) (lf 3293461) (lf 1044943972181000228) (lf 1138823)) (node (lf 6936696433977169445004) (lf 1116971880478834704) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 97926090784102505085681668) (lf 138546787287116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136905372803303) (lf 5460866824533992112136) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13490069641) (lf 3342663) (lf 8560172053591711318066) (lf 13490069641)) (node (lf 11745419399) (lf 7600842270470639566876) (lf 11745419399) (lf 11745419399)) (node (lf 129207314800843) (lf 122604942032908) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657386792662171752) (lf 9002956938666584981512) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224996691971768328) (lf 3441023) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 92487031301390908245950482) (lf 9150449847353957941294) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 122608834625572) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 1062952875548573708) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429659287) (lf 109956800512035) (lf 14429659287) (lf 14429659287)) (node (lf 136902151184537) (lf 100061195894838) (lf 136902151184537) (lf 136902151184537)) (node (lf 843843) (lf 122608164470840) (lf 843843) (lf 843843)) (node (lf 1056879) (lf 1062952876085444628) (lf 1056879) (lf 1056879)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 7231952430489609371686) (lf 2483200005)) (node (lf 1826977) (lf 7379481339386699038744) (lf 1826977) (lf 1826977)) (node (lf 56630687883271) (lf 1135024762163740756) (lf 56630687883271) (lf 56630687883271)) (node (lf 7181262891) (lf 846758102933078024) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624254603) (lf 3424599) (lf 8560172056890246201400) (lf 13624254603)) (node (lf 3154468875) (lf 837755298235498524) (lf 3154468875) (lf 3154468875)) (node (lf 1695823) (lf 1004413776973873164) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 9002677717688710758412) (lf 1990771) (lf 1990771))) (node (node (lf 5570207763) (lf 819744752580083736) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864357) (lf 900819985864507444) (lf 64325255864357) (lf 64325255864357)) (node (lf 16711868617) (lf 105015978278950) (lf 16711868617) (lf 16711868617)) (node (lf 16712130793) (lf 9002956940865608237068) (lf 16712130793) (lf 16712130793))) (node (node (lf 10330428900450345598996) (lf 684626311687372816) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 138001260109979) (lf 900825483691229248) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 122608835592262) (lf 1990851) (lf 1990851)) (node (lf 2023615) (lf 8707908119275567382548) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764917767) (lf 3309875) (lf 6789203553321033809962) (lf 4764917767)) (node (lf 4362346521) (lf 819738700165857304) (lf 4362346521) (lf 4362346521)) (node (lf 40136939708425) (lf 1004379691844468744) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389533805) (lf 1062924286098178056) (lf 8389533805) (lf 8389533805))) (node (node (lf 86321394720901) (lf 3309923) (lf 1044946176841678922) (lf 86321394720901)) (node (lf 164933992267788) (lf 981870486714155036) (lf 164933992267788) (lf 164933992267788)) (node (lf 16174882961) (lf 1004400583371014164) (lf 16174882961) (lf 16174882961)) (node (lf 2007157) (lf 846767998806310924) (lf 2007157) (lf 2007157))) (node (node (lf 29138736029715) (lf 100066497314868) (lf 29138736029715) (lf 29138736029715)) (node (lf 100617327796375) (lf 1080969471201902644) (lf 100617327796375) (lf 100617327796375)) (node (lf 67626072694811) (lf 860288695306485802) (lf 67626072694811) (lf 67626072694811)) (node (lf 8255266907) (lf 6789149498030877360148) (lf 8255266907) (lf 8255266907))) (node (node (lf 12416393353) (lf 9297861653864642740240) (lf 12416393353) (lf 12416393353)) (node (lf 138551351550108) (lf 981890277923520576) (lf 138551351550108) (lf 138551351550108)) (node (lf 15638241477) (lf 1062957277017636932) (lf 15638241477) (lf 15638241477)) (node (lf 17249050865) (lf 945849385739436068) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 40133852274697) (lf 3408193) (lf 7305793452179133595690) (lf 40133852274697)) (node (lf 417827) (lf 981868287690899480) (lf 417827) (lf 417827)) (node (lf 1908937) (lf 1004410478170505224) (lf 1908937) (lf 1908937)) (node (lf 7584210991) (lf 7305739390291907379208) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956871) (lf 3277173) (lf 9003056050843736145988) (lf 9731956871)) (node (lf 8781505959233624260750) (lf 837765192095268910) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020455122562727954) (lf 1098983322371915796) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 138555110105330) (lf 7748434228663000907788) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 702645114753925252) (lf 102265520750650) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35737953542169) (lf 119852807913524) (lf 35737953542169) (lf 35737953542169)) (node (lf 696397) (lf 1004403883919212594) (lf 696397) (lf 696397)) (node (lf 8389566573) (lf 7748434233061047418900) (lf 8389566573) (lf 8389566573))) (node (node (lf 14698111115) (lf 837748701165731856) (lf 14698111115) (lf 14698111115)) (node (lf 12953559201) (lf 1135017065582264392) (lf 12953559201) (lf 12953559201)) (node (lf 16040911047) (lf 1044957722653294666) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 1044936275599491108) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3326217) (lf 111063291478052) (lf 90117)) (node (lf 1946378253) (lf 8855301925681393827856) (lf 1946378253) (lf 1946378253)) (node (lf 565315) (lf 9150566955237920948296) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 1044950575089516626) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9740205143287027277828) (lf 3547567) (lf 8707809052178392956970) (lf 9740205143287027277828)) (node (lf 6778429477) (lf 963853888913047576) (lf 6778429477) (lf 6778429477)) (node (lf 58829174317131) (lf 945860934235734024) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175194319) (lf 891816089439748104) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 3424633) (lf 8707908148962381332554) (lf 11745222791)) (node (lf 1974465) (lf 1080959575597154350) (lf 1974465) (lf 1974465)) (node (lf 8929206034056095482002) (lf 105014769303588) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147479) (lf 7231952416195958210572) (lf 8121147479) (lf 8121147479))) (node (node (lf 85772108734596) (lf 105558217064483) (lf 85772108734596) (lf 85772108734596)) (node (lf 11511308769138242404404) (lf 1080983764853276724) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1024029) (lf 1004411580500721714) (lf 1024029) (lf 1024029)) (node (lf 141304224719085) (lf 7231952420594004721684) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597579) (lf 3391773) (lf 1062960569982205988) (lf 1597579)) (node (lf 846764701413179532) (lf 9298275985030361579536) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 125357748953282) (lf 1135026961187029068) (lf 125357748953282) (lf 125357748953282)) (node (lf 16712016101) (lf 846753704886501384) (lf 16712016101) (lf 16712016101))) (node (node (lf 1812045835) (lf 3359055) (lf 8707809056576439468082) (lf 1812045835)) (node (lf 8486322024707295297670) (lf 819740897712701468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478159274122) (lf 860285394758287372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194349) (lf 6124985642184786214924) (lf 16175194349) (lf 16175194349))) (node (node (lf 88520417976457) (lf 89619861766160) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089973376620322978) (lf 95663149383726) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1540295949585793046) (lf 127556167467044) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 2039929) (lf 8707745985290935238668) (lf 2039929) (lf 2039929))) (node (node (lf 14429905047) (lf 138549404860492) (lf 14429905047) (lf 14429905047)) (node (lf 67623924949035) (lf 1116992771199762486) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 1004413779926663224) (lf 1892581) (lf 1892581)) (node (lf 2105595) (lf 8560172037099036901396) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 1098981674312433702) (lf 13221568645)) (node (lf 1237135) (lf 9297942723055982067736) (lf 1237135) (lf 1237135)) (node (lf 127007486189767) (lf 1135043453861691476) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943819) (lf 8707529810309797806088) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624500363) (lf 3318163) (lf 9002956965054864048184) (lf 13624500363)) (node (lf 129205167055019) (lf 7896071240443822080028) (lf 129205167055019) (lf 129205167055019)) (node (lf 13893198023) (lf 1062954524816015372) (lf 13893198023) (lf 13893198023)) (node (lf 8255332403) (lf 103363488546828) (lf 8255332403) (lf 8255332403))) (node (node (lf 10134659219) (lf 837759151358033948) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 1080963973643681844) (lf 1499191) (lf 1499191)) (node (lf 14362935448) (lf 1004411579695415334) (lf 14362935448) (lf 14362935448)) (node (lf 141303956283577) (lf 765693303332306964) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10268893333) (lf 684626313834856464) (lf 10268893333) (lf 10268893333)) (node (lf 9224227824150619963546) (lf 9298059838636526469184) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 129755191410796) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 103365233393700) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355786375) (lf 3473719) (lf 7305739408983605051434) (lf 13355786375)) (node (lf 10805813401) (lf 837753098675372056) (lf 10805813401) (lf 10805813401)) (node (lf 128106595147973) (lf 860278797419986952) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091621) (lf 7305676339897124077576) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 85771370446980) (lf 3342697) (lf 1099005865044639848) (lf 85771370446980)) (node (lf 11142328850567594852366) (lf 7896134290838605381660) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131955221397648) (lf 1004410478975811604) (lf 131955221397648) (lf 131955221397648)) (node (lf 68727329169461) (lf 8707610877302113878028) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 46732801155093) (lf 10939433012) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 1080973869248479284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868874) (lf 891817740988891178) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16980598971) (lf 9002758786880050085908) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959644179) (lf 819734300642934800) (lf 3959644179) (lf 3959644179)) (node (lf 516143) (lf 8855401031261475225664) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 1004413780866187334) (lf 1892455) (lf 1892455)) (node (lf 1157563659344281792) (lf 882803388063301668) (lf 1157563659344281792) (lf 1157563659344281792))))) (node (node (node (node (lf 286739) (lf 3408145) (lf 134153036005412) (lf 286739)) (node (lf 86322065875085) (lf 8855337954478412857360) (lf 86322065875085) (lf 86322065875085)) (node (lf 1614019) (lf 963883575726948428) (lf 1614019) (lf 1614019)) (node (lf 66528037642341) (lf 1098993770618060882) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13490004103) (lf 3260741) (lf 8707691962986127622194) (lf 13490004103)) (node (lf 56628540203047) (lf 1134990677303263256) (lf 56628540203047) (lf 56628540203047)) (node (lf 58829979639883) (lf 1062954524547579912) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 7748515291257270468616) (lf 16040911055) (lf 16040911055))) (node (node (lf 1187857) (lf 3187075) (lf 9003074072938827055186) (lf 1187857)) (node (lf 32439284441139) (lf 819750795330633774) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158341) (lf 105015708942372) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986798647) (lf 8560117989505461846028) (lf 7986798647) (lf 7986798647))) (node (node (lf 3691192343) (lf 927847087293972544) (lf 3691192343) (lf 3691192343)) (node (lf 106115288719513) (lf 7379562420672666271798) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827031) (lf 1044940128856637490) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975724) (lf 8560117993903508357140) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 872488965) (lf 3490079) (lf 1062977062656868388) (lf 872488965)) (node (lf 188431) (lf 7084252369413516525592) (lf 188431) (lf 188431)) (node (lf 125357547602052) (lf 963883575726997582) (lf 125357547602052) (lf 125357547602052)) (node (lf 9150666052579048063176) (lf 7748263089678137262088) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5033287691) (lf 3162451) (lf 9003074055346641010738) (lf 5033287691)) (node (lf 12416508041) (lf 85767544537116) (lf 12416508041) (lf 12416508041)) (node (lf 7315497035) (lf 105015978065932) (lf 7315497035) (lf 7315497035)) (node (lf 16175177961) (lf 846758103201513484) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187981) (lf 89619861962768) (lf 1187981) (lf 1187981)) (node (lf 31339638579237) (lf 981880382318870574) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134423) (lf 134153237332004) (lf 14430134423) (lf 14430134423)) (node (lf 70926621024313) (lf 9002902897670079692812) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 31337759301653) (lf 119857706909780) (lf 31337759301653) (lf 31337759301653)) (node (lf 103916399648939) (lf 864793388674187322) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876131) (lf 1044957721445335096) (lf 1876131) (lf 1876131)) (node (lf 2105535) (lf 8707754996888236507156) (lf 2105535) (lf 2105535)))) (node (node (node (lf 882786900221427845) (lf 3408175) (lf 8707755006783841157158) (lf 882786900221427845)) (node (lf 8191210140627507527822) (lf 83567984410648) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 8486466157489772093634) (lf 122606687084582) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15772246187) (lf 801715503818375176) (lf 15772246187) (lf 15772246187))) (node (node (lf 42333143932939) (lf 3473761) (lf 909834889485434948) (lf 42333143932939)) (node (lf 1053937981793255562) (lf 9298023790048298139676) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 13893165199) (lf 105013292859412) (lf 13893165199) (lf 13893165199)) (node (lf 16443662547) (lf 945832893064970252) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013723795) (lf 107212853379100) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 102260219002932) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16644636824) (lf 1044940128051331110) (lf 16644636824) (lf 16644636824)) (node (lf 141303956185273) (lf 882786895388770324) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 101715631349909) (lf 6862891436130552741904) (lf 101715631349909) (lf 101715631349909)) (node (lf 139100906021021) (lf 981890277923455040) (lf 139100906021021) (lf 139100906021021)) (node (lf 7315693637) (lf 1004411581708681284) (lf 7315693637) (lf 7315693637)) (node (lf 8658034801) (lf 1062940778772611108) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355901063) (lf 3359035) (lf 8707691958588081111082) (lf 13355901063)) (node (lf 12953329817) (lf 864774696976515096) (lf 12953329817) (lf 12953329817)) (node (lf 15638012103) (lf 860285394489851912) (lf 15638012103) (lf 15638012103)) (node (lf 138554573168874) (lf 7231925392399170682888) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1140973575) (lf 3375473) (lf 8560199085085080240196) (lf 1140973575)) (node (lf 16040452267) (lf 1080949679992766492) (lf 16040452267) (lf 16040452267)) (node (lf 63227757764691) (lf 1004413777510744084) (lf 63227757764691) (lf 63227757764691)) (node (lf 112434528969722038816768052) (lf 846770197829599244) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 83418980732527781374738436) (lf 837769597188259894) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 119852807847988) (lf 1515577) (lf 1515577)) (node (lf 9224371956382669815962) (lf 1044940128319766570) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 8560054943508725055508) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537361555) (lf 79170474770448) (lf 10537361555) (lf 10537361555)) (node (lf 1564847) (lf 9150666030031676768320) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 1044957722384859206) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 1062947375842476068) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 3178773) (lf 1044942872669356068) (lf 1204357)) (node (lf 103914654638229) (lf 1116971880478769168) (lf 103914654638229) (lf 103914654638229)) (node (lf 1613893) (lf 119852807913548) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004680) (lf 1099005865245966440) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 13490004101) (lf 3211591) (lf 1044938479589195826) (lf 13490004101)) (node (lf 10847144907794593103878) (lf 783712100559470620) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 860268902083624972) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1974385) (lf 9002902895471056437256) (lf 1974385) (lf 1974385))) (node (node (lf 1224988445433233416) (lf 3359103) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 63225878470707) (lf 864786791067549742) (lf 63225878470707) (lf 63225878470707)) (node (lf 5704818709) (lf 107764957872164) (lf 5704818709) (lf 5704818709)) (node (lf 16712130775) (lf 909830488217698316) (lf 16712130775) (lf 16712130775))) (node (node (lf 10268893331) (lf 1080969474624847936) (lf 10268893331) (lf 10268893331)) (node (lf 136901614297241) (lf 9150449851752004452406) (lf 136901614297241) (lf 136901614297241)) (node (lf 942181) (lf 1098983324385181746) (lf 942181) (lf 942181)) (node (lf 1139548161054703804) (lf 891816090245054484) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 8707628905994274553894) (lf 1409392645)) (node (lf 1319063) (lf 9150287705672744402968) (lf 1319063) (lf 1319063)) (node (lf 47833655336967) (lf 8855401038958056620110) (lf 47833655336967) (lf 47833655336967)) (node (lf 7315742763) (lf 666607514057605128) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 3293523) (lf 7305793459875714990136) (lf 9597722763)) (node (lf 127555698213000) (lf 819740899189112860) (lf 127555698213000) (lf 127555698213000)) (node (lf 5167947789) (lf 891817738975625228) (lf 5167947789) (lf 5167947789)) (node (lf 17248952553) (lf 7748299120674179547148) (lf 17248952553) (lf 17248952553))) (node (node (lf 1204243) (lf 1080953530431176720) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 9298276001523035996206) (lf 64324987412517) (lf 64324987412517)) (node (lf 135804116164759) (lf 1004400584578973734) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554793) (lf 9002920912068589207564) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31337759285257) (lf 1135026965952036954) (lf 31337759285257) (lf 31337759285257)) (node (lf 138001394393259) (lf 102260219150394) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990891) (lf 107764958855236) (lf 1990891) (lf 1990891)) (node (lf 2056383) (lf 8560235087493820203028) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2617319431) (lf 3162419) (lf 9002956955159259398182) (lf 2617319431)) (node (lf 4362346525) (lf 1080947480969248792) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 122609640030271) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194667) (lf 891787497707962376) (lf 7584194667) (lf 7584194667))) (node (node (lf 5167620109) (lf 3162467) (lf 1098986073835339844) (lf 5167620109)) (node (lf 7315218469) (lf 9298059818845317169180) (lf 7315218469) (lf 7315218469)) (node (lf 8781650092016033906830) (lf 860280997248581652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 6272640659568023879692) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161436819) (lf 95668450983982) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 105558753935412) (lf 101717107957911) (lf 101717107957911)) (node (lf 8255135819) (lf 1099000915765919782) (lf 8255135819) (lf 8255135819)) (node (lf 8389615707) (lf 1044916484390027284) (lf 8389615707) (lf 8389615707))) (node (node (lf 12416393365) (lf 702640712344371216) (lf 12416393365) (lf 12416393365)) (node (lf 1135012671898730652) (lf 927847081992372288) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 6778560549) (lf 1004418178778546244) (lf 6778560549) (lf 6778560549)) (node (lf 8657969217) (lf 103365501861924) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13745036271623) (lf 3522875) (lf 1044938479052324906) (lf 13745036271623)) (node (lf 303139) (lf 9298023787849274884120) (lf 303139) (lf 303139)) (node (lf 13490495625) (lf 105015978033160) (lf 13490495625) (lf 13490495625)) (node (lf 7584211051) (lf 9002812823478508863496) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301723143) (lf 3539313) (lf 8707809066472044118084) (lf 5301723143)) (node (lf 96218744414351) (lf 9150666010240467468316) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438020456222141603906) (lf 1044957719029415956) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028069) (lf 9002776796880513089548) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 83418980840616371656237060) (lf 1080963977066709046) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35737953558553) (lf 113255335444532) (lf 35737953558553) (lf 35737953558553)) (node (lf 745501) (lf 1098983323848310826) (lf 745501) (lf 745501)) (node (lf 8389615733) (lf 846774596413046804) (lf 8389615733) (lf 8389615733))) (node (node (lf 12550627475) (lf 819734302119346192) (lf 12550627475) (lf 12550627475)) (node (lf 1441222253865320480) (lf 981894675969966152) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16577798375) (lf 1099000917913403462) (lf 16577798375) (lf 16577798375)) (node (lf 3293443) (lf 891813885987192868) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3326229) (lf 1062958370958917668) (lf 1204359)) (node (lf 720662262378037388) (lf 1134986279256752144) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 97926681079912863791333380) (lf 981902372551442508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915977) (lf 630578717038575624) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13490135177) (lf 3162443) (lf 9002893911361545863218) (lf 13490135177)) (node (lf 15503581351) (lf 783712102706954268) (lf 15503581351) (lf 15503581351)) (node (lf 1053962173398212802) (lf 860278797688422412) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1657395039200723052) (lf 8707908112678497615880) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 79724190736521) (lf 3473791) (lf 79724190736521) (lf 79724190736521)) (node (lf 92487031319405306755432466) (lf 9298023799943902789678) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 65426781003847) (lf 111063492804644) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 1098981672567603212) (lf 16577781975) (lf 16577781975))) (node (node (lf 12282159251) (lf 5637767203) (lf 12282159251) (lf 12282159251)) (node (lf 16711622809) (lf 981884780365316150) (lf 16711622809) (lf 16711622809)) (node (lf 843811) (lf 882810542673657912) (lf 843811) (lf 843811)) (node (lf 1007735) (lf 1098981673104474132) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 8707691956389057855526) (lf 4630683653)) (node (lf 1269911) (lf 783709903146827800) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 1117012562409111636) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 7231790284410349322248) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3473751) (lf 8707746009480191049784) (lf 11476787339)) (node (lf 7181033515) (lf 8855274910680699322396) (lf 7181033515) (lf 7181033515)) (node (lf 61028197556295) (lf 945860934504169484) (lf 61028197556295) (lf 61028197556295)) (node (lf 7852679251) (lf 747674506507878412) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570224147) (lf 837759151089598488) (lf 5570224147) (lf 5570224147)) (node (lf 64325255864341) (lf 100060658843700) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430052505) (lf 122608164323366) (lf 14430052505) (lf 14430052505)) (node (lf 136905775456441) (lf 8707908114877520871436) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10330428900450345598984) (lf 6715299469142098378768) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260044443) (lf 900825484228100160) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990819) (lf 122609104027722) (lf 1990819) (lf 1990819)) (node (lf 1958111) (lf 9003056024455457079316) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4765048839) (lf 3326259) (lf 846774597889441834) (lf 4765048839)) (node (lf 270361) (lf 819738700702728216) (lf 270361) (lf 270361)) (node (lf 57729259986953) (lf 860268901815189512) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584194637) (lf 1098953083654012936) (lf 7584194637) (lf 7584194637))) (node (node (lf 702640716170477700) (lf 3342691) (lf 1062960575351193674) (lf 702640716170477700)) (node (lf 164933992218636) (lf 1080949679992700956) (lf 164933992218636) (lf 164933992218636)) (node (lf 16107815112) (lf 860288693830090772) (lf 16107815112) (lf 16107815112)) (node (lf 66528306159669) (lf 7231871351402665394188) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 46730922074131) (lf 102265520603188) (lf 46730922074131) (lf 46730922074131)) (node (lf 135801968418983) (lf 1116998268757737524) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 1004403883382341674) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 846767999343181844) (lf 8255135803) (lf 8255135803))) (node (node (lf 6789122479188201341064) (lf 783705503489703952) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1564735) (lf 1080969471202066496) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 1062972120760156228) (lf 16443613413) (lf 16443613413)) (node (lf 17249050817) (lf 1044928579017981988) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 9739988966106397196292) (lf 3440961) (lf 8560172049193664806954) (lf 9739988966106397196292)) (node (lf 1368227) (lf 1080947480969445400) (lf 1368227) (lf 1368227)) (node (lf 1646729) (lf 891817738707189768) (lf 1646729) (lf 1646729)) (node (lf 7449960527) (lf 8560117987306438590472) (lf 7449960527) (lf 7449960527))) (node (node (lf 11745239183) (lf 3309941) (lf 9003074065242245660740) (lf 11745239183)) (node (lf 1581231) (lf 864786790262145070) (lf 1581231) (lf 1581231)) (node (lf 1089990970954113218) (lf 1099000914557960212) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136355885498596) (lf 8560090967907697573900) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 702645114753925252) (lf 102265520816186) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524816023605) (lf 131948912214068) (lf 66524816023605) (lf 66524816023605)) (node (lf 1024085) (lf 105015978377266) (lf 1024085) (lf 1024085)) (node (lf 14020102025499227619436) (lf 8560090972305744085012) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 14698373275) (lf 7379562399781945344016) (lf 14698373275) (lf 14698373275)) (node (lf 17248559293) (lf 8043708267617806041160) (lf 17248559293) (lf 17248559293)) (node (lf 16040911015) (lf 1062960575552520266) (lf 16040911015) (lf 16040911015)) (node (lf 3178761) (lf 1062950674377408548) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3244301) (lf 115461338054692) (lf 155653)) (node (lf 2214830093) (lf 9150449830861283524624) (lf 2214830093) (lf 2214830093)) (node (lf 581699) (lf 9298239987019668127816) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 1044957723190165586) (lf 1908841) (lf 1908841))) (node (node (lf 84122371432583) (lf 3178821) (lf 8707908131370195288106) (lf 84122371432583)) (node (lf 10773348927598900822020) (lf 981868287690965016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 43435877294091) (lf 1004418174752014344) (lf 43435877294091) (lf 43435877294091)) (node (lf 16175194287) (lf 1044938476770623496) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 3449251) (lf 9003074068540780544074) (lf 13892706439)) (node (lf 1974417) (lf 1135002771930906670) (lf 1974417) (lf 1974417)) (node (lf 5704933445) (lf 122606955348004) (lf 5704933445) (lf 5704933445)) (node (lf 8121147447) (lf 7305739392490930634764) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 105564055633984) (lf 1237015) (lf 1237015)) (node (lf 11511308765289750364184) (lf 1135026961187029044) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 8389238813) (lf 909832140035276850) (lf 8389238813) (lf 8389238813)) (node (lf 141304224719037) (lf 7305739396888977145876) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1335443) (lf 3359007) (lf 1098989367538040868) (lf 1335443)) (node (lf 270351) (lf 6420169582758764707864) (lf 270351) (lf 270351)) (node (lf 109964384813188) (lf 1117024657037197388) (lf 109964384813188) (lf 109964384813188)) (node (lf 16712081641) (lf 7231754255613330292744) (lf 16712081641) (lf 16712081641))) (node (node (lf 2885787659) (lf 3457359) (lf 9002956961756329164850) (lf 2885787659)) (node (lf 1515687) (lf 837755296490618908) (lf 1515687) (lf 1515687)) (node (lf 5167996997) (lf 1004400582834143244) (lf 5167996997) (lf 5167996997)) (node (lf 16175194349) (lf 6272559594774731063308) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731940489) (lf 819744752043212816) (lf 9731940489) (lf 9731940489)) (node (lf 1089971177395601554) (lf 1116988373153185838) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12618104419007622332438) (lf 127558314950692) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 66528440393833) (lf 9002893890470824935436) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 7896026202252887867526) (lf 113255335444515) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11584834533905444192282) (lf 9150666024534118629430) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1925349) (lf 945860937456959544) (lf 1925349) (lf 1925349)) (node (lf 2105591) (lf 8707745989688981749780) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000375941) (lf 3391789) (lf 7305793449980110340134) (lf 10000375941)) (node (lf 1564823) (lf 819738698689445912) (lf 1564823) (lf 1564823)) (node (lf 113812943986823) (lf 8855419057754612645974) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943787) (lf 9002677715489687502856) (lf 16040943787) (lf 16040943787))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 8707908139066776682552) (lf 7453250302387237781643)) (node (lf 129204361715851) (lf 8043645193033766928412) (lf 129204361715851) (lf 129204361715851)) (node (lf 16040714443) (lf 1062972117002059788) (lf 16040714443) (lf 16040714443)) (node (lf 7718199347) (lf 882782497342259212) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403094675) (lf 864780749122306076) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 1116992771199516724) (lf 31339772796967) (lf 31339772796967)) (node (lf 16644751512) (lf 1004413778718703654) (lf 16644751512) (lf 16644751512)) (node (lf 16712114409) (lf 801722100888141844) (lf 16712114409) (lf 16712114409))) (node (node (lf 10268893321) (lf 9150269686876188377104) (lf 10268893321) (lf 10268893321)) (node (lf 9224227823600260169882) (lf 927847081589702720) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 129757338894444) (lf 7047258181) (lf 7047258181)) (node (lf 8658067569) (lf 882796790993436708) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 7453313361573549899818) (lf 11208351879)) (node (lf 10805813393) (lf 837753099212242968) (lf 10805813393) (lf 10805813393)) (node (lf 1646791) (lf 1004393985495842824) (lf 1646791) (lf 1646791)) (node (lf 1135039063399416036) (lf 8560054936911655288840) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 85771571798148) (lf 3244397) (lf 1099008064067895404) (lf 85771571798148)) (node (lf 11142328850567594819598) (lf 8855364982673246896156) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16107765904) (lf 891817739512496148) (lf 16107765904) (lf 16107765904)) (node (lf 112434676557187077582389332) (lf 9002758782482003574796) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 29139004465157) (lf 119857706909748) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076653869361651925142) (lf 1135017065582231604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999919527894007962) (lf 1004411579963850794) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16846315739) (lf 6567806583544469602324) (lf 16846315739) (lf 16846315739))) (node (node (lf 6107127827) (lf 837748699420852240) (lf 6107127827) (lf 6107127827)) (node (lf 1581247) (lf 9298122889031309770816) (lf 1581247) (lf 1581247)) (node (lf 7449944167) (lf 945864786217418822) (lf 7449944167) (lf 7449944167)) (node (lf 3162371) (lf 891810587452260388) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457297) (lf 891820483057057828) (lf 77978150488493595035746308)) (node (lf 103914386186389) (lf 9150485859658302554128) (lf 103914386186389) (lf 103914386186389)) (node (lf 1630403) (lf 981897974504865868) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 1099000918718709842) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 84122371432581) (lf 3293509) (lf 9002839868166017318962) (lf 84122371432581)) (node (lf 56628540137479) (lf 9298140881439586730008) (lf 56628540137479) (lf 56628540137479)) (node (lf 50033081278475) (lf 1062972116733624328) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911023) (lf 8707745983091911983112) (lf 16040911023) (lf 16040911023))) (node (node (lf 9346855575561) (lf 3219847) (lf 9003074085033454960744) (lf 9346855575561)) (node (lf 30240126951443) (lf 9150404811357684154414) (lf 30240126951443) (lf 30240126951443)) (node (lf 46734814781461) (lf 122607894986788) (lf 46734814781461) (lf 46734814781461)) (node (lf 7986667575) (lf 8707691942095406694412) (lf 7986667575) (lf 7986667575))) (node (node (lf 5838675991) (lf 105564055699520) (lf 5838675991) (lf 5838675991)) (node (lf 136902151184567) (lf 864791189114060854) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827023) (lf 1044957721042681906) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345131196) (lf 8707691946493453205524) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 1099005860212703268) (lf 1409359877)) (node (lf 516119) (lf 702645109854011416) (lf 516119) (lf 516119)) (node (lf 1630279) (lf 981897974504915022) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 8559919828922833928200) (lf 1925227) (lf 1925227))) (node (node (lf 2885902347) (lf 3195219) (lf 1044938479991849016) (lf 2885902347)) (node (lf 1515657) (lf 1080949679992504348) (lf 1515657) (lf 1515657)) (node (lf 5167996941) (lf 122608164110348) (lf 5167996941) (lf 5167996941)) (node (lf 16175177961) (lf 7231790286609372577804) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805715081) (lf 927831143100301328) (lf 10805715081) (lf 10805715081)) (node (lf 31339638579221) (lf 1080959575597416494) (lf 31339638579221) (lf 31339638579221)) (node (lf 16577650887) (lf 134155384815652) (lf 16577650887) (lf 16577650887)) (node (lf 13872528070710259515496) (lf 7748542315054057996300) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 31337759301641) (lf 119859854393428) (lf 31337759301641) (lf 31337759301641)) (node (lf 103916399648923) (lf 9150449853951027707962) (lf 103916399648923) (lf 103916399648923)) (node (lf 1925351) (lf 1062954527768805432) (lf 1925351) (lf 1925351)) (node (lf 2056439) (lf 9002902902068126203924) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 3457327) (lf 9002902911963730853926) (lf 1105927)) (node (lf 1318945) (lf 83568521281560) (lf 1318945) (lf 1318945)) (node (lf 7896134315035445444742) (lf 122608700391487) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9224444023324234301610) (lf 828737101985251336) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1946296333) (lf 3490145) (lf 945863686504464452) (lf 1946296333)) (node (lf 1053944578863022218) (lf 900805692481929244) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16040714383) (lf 122605478903828) (lf 16040714383) (lf 16040714383)) (node (lf 16443662515) (lf 1044912086343516172) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161207443) (lf 1080953531236483100) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1080966172666970164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1794139) (lf 1044957720237375526) (lf 1794139) (lf 1794139)) (node (lf 17249018041) (lf 891794094777729044) (lf 17249018041) (lf 17249018041))) (node (node (lf 10805780629) (lf 7084252365015470014480) (lf 10805780629) (lf 10805780629)) (node (lf 139101174472861) (lf 1080969471202000960) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315693605) (lf 909834889686761540) (lf 7315693605) (lf 7315693605)) (node (lf 1056889) (lf 1098969576328445988) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13356032135) (lf 3391803) (lf 9002839863767970807850) (lf 13356032135)) (node (lf 12953329809) (lf 8043645190834743672856) (lf 12953329809) (lf 12953329809)) (node (lf 13490512009) (lf 1004400582565707784) (lf 13490512009) (lf 13490512009)) (node (lf 138554371817700) (lf 7305712368694143107080) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 3154255887) (lf 3457393) (lf 8707773037675025088580) (lf 3154255887)) (node (lf 11745419407) (lf 1134992876326518812) (lf 11745419407) (lf 11745419407)) (node (lf 47834460741651) (lf 945860935041040404) (lf 47834460741651) (lf 47834460741651)) (node (lf 112434676543674628493180980) (lf 7231889365801174908940) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83418980840616371656237074) (lf 864791194952532022) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 35737953558581) (lf 131948912148532) (lf 35737953558581) (lf 35737953558581)) (node (lf 745557) (lf 1044957720505810986) (lf 745557) (lf 745557)) (node (lf 9298289549712696230074) (lf 8707628896098669903892) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10537361547) (lf 1080943082922737680) (lf 10537361547) (lf 10537361547)) (node (lf 1581121) (lf 9298239982621621616704) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 1062958376529264710) (lf 7449927719) (lf 7449927719)) (node (lf 3227907) (lf 1098976173398310948) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 1062957271447273508) (lf 1335429)) (node (lf 103914654638221) (lf 1134986279256686608) (lf 103914654638221) (lf 103914654638221)) (node (lf 46734412161093) (lf 131948912214092) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282196226605860044872) (lf 1099005867393450088) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10268844169) (lf 3260743) (lf 1098981675117740082) (lf 10268844169)) (node (lf 10847144912192639614982) (lf 7084333436405832597532) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233316286277107722) (lf 1004384090159480844) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 62129856946281) (lf 8707773004689676255240) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224996691971784716) (lf 3383707) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 92484965266054652776169490) (lf 7600923345159537033262) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 7852433429) (lf 122608700391460) (lf 7852433429) (lf 7852433429)) (node (lf 16712130743) (lf 945859285236727820) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893319) (lf 1116998271643877440) (lf 10268893319) (lf 10268893319)) (node (lf 12953526425) (lf 9298023804341949300790) (lf 12953526425) (lf 12953526425)) (node (lf 876647) (lf 1099000916571226162) (lf 876647) (lf 876647)) (node (lf 1153060609204256956) (lf 909830488754569236) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 8707664934791293583398) (lf 2483134469)) (node (lf 1319055) (lf 783709901536215064) (lf 1319055) (lf 1319055)) (node (lf 56630687948871) (lf 9298276019115222040654) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449960523) (lf 6567707497755597504520) (lf 7449960523) (lf 7449960523))) (node (node (lf 10403029131) (lf 3342675) (lf 7453367412465659838520) (lf 10403029131)) (node (lf 1400875) (lf 819740899725983772) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 1004411577950584844) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974505) (lf 8559955859918876213260) (lf 1974505) (lf 1974505))) (node (node (lf 1812111379) (lf 1116982327450206224) (lf 1812111379) (lf 1812111379)) (node (lf 64324987412501) (lf 837769590141796404) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 860288695038050342) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130805) (lf 8560235083095773691916) (lf 16712130805) (lf 16712130805))) (node (node (lf 31338296188937) (lf 1135039058432458864) (lf 31338296188937) (lf 31338296188937)) (node (lf 102816351084699) (lf 981886979388637242) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925315) (lf 122608701374532) (lf 1925315) (lf 1925315)) (node (lf 2023663) (lf 8707809040083765051412) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4764803079) (lf 3195187) (lf 8707908129171172032550) (lf 4764803079)) (node (lf 270365) (lf 1116976278525083672) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 127558314950719) (lf 1646665) (lf 1646665)) (node (lf 68726792478797) (lf 909801896485879816) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 81000833945388945089052676) (lf 3195235) (lf 1044943977818423366) (lf 81000833945388945089052676)) (node (lf 7315218445) (lf 85767544733724) (lf 7315218445) (lf 7315218445)) (node (lf 16174932169) (lf 1004396185324437524) (lf 16174932169) (lf 16174932169)) (node (lf 16846315699) (lf 6567788564747913576460) (lf 16846315699) (lf 16846315699))) (node (node (lf 7748434236364146507923) (lf 95663149137955) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 963875879145439284) (lf 135802102669491) (lf 135802102669491)) (node (lf 6107521051) (lf 860285396771553322) (lf 6107521051) (lf 6107521051)) (node (lf 8389615675) (lf 1062930883167944724) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805780617) (lf 8855139796094808195088) (lf 10805780617) (lf 10805780617)) (node (lf 1135012671898730652) (lf 9298086860234290741312) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906709733) (lf 1044942878508122180) (lf 15906709733) (lf 15906709733)) (node (lf 1056833) (lf 882798990016725028) (lf 1056833) (lf 1056833)))) (node (node (node (lf 40133852209159) (lf 3350935) (lf 1062952877561839658) (lf 40133852209159)) (node (lf 319523) (lf 900803493458673688) (lf 319523) (lf 319523)) (node (lf 15638012101) (lf 122608164077576) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 846777894142672904) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301985295) (lf 3178869) (lf 9002956971651933814852) (lf 5301985295)) (node (lf 131403384971431) (lf 9298239962830412316700) (lf 131403384971431) (lf 131403384971431)) (node (lf 102157552558725185994768402) (lf 1062954525352886292) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135043461982863588) (lf 6789203536828359393292) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 86321931657363) (lf 1116992774085738550) (lf 86321931657363) (lf 86321931657363)) (node (lf 66524816023607) (lf 1135020364117164084) (lf 66524816023607) (lf 66524816023607)) (node (lf 6107537437) (lf 1099000916034355242) (lf 6107537437) (lf 6107537437)) (node (lf 70926889558125) (lf 7231925398996240449556) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14698111123) (lf 819734302656217104) (lf 14698111123) (lf 14698111123)) (node (lf 12953559225) (lf 1080973869248512072) (lf 12953559225) (lf 12953559225)) (node (lf 15638257863) (lf 1004418179181199434) (lf 15638257863) (lf 15638257863)) (node (lf 3318163) (lf 909828284765110308) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3375385) (lf 1098987168514752548) (lf 1335431)) (node (lf 846764701413228692) (lf 8855401004873196158992) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 97926681115941660810297348) (lf 1080981565829988428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712016103) (lf 6124949611188743929864) (lf 16712016103) (lf 16712016103))) (node (node (lf 7379382255801213173892) (lf 3244363) (lf 8560181060790966075442) (lf 7379382255801213173892)) (node (lf 12282290311) (lf 8855220867485170778140) (lf 12282290311) (lf 12282290311)) (node (lf 981897982089117834) (lf 1004393985764278284) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200723048) (lf 9003056017858387312648) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956877) (lf 3506559) (lf 9731956877) (lf 9731956877)) (node (lf 102816619585683) (lf 900815588086579246) (lf 102816619585683) (lf 102816619585683)) (node (lf 47834326425623) (lf 122609103093796) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 7305793435686459179020) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429642899) (lf 13086916684) (lf 14429642899) (lf 14429642899)) (node (lf 1116998273120780440) (lf 1080963973643862070) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 942187) (lf 1004410481391730744) (lf 942187) (lf 942187)) (node (lf 1007727) (lf 7305793440084505690132) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 882808892198256678) (lf 4630814725)) (node (lf 1269903) (lf 783709903683698712) (lf 1269903) (lf 1269903)) (node (lf 98531217821732469624815622) (lf 1135026961187029076) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846266603) (lf 7305577260705321746440) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624270987) (lf 3490135) (lf 9002893914660080746552) (lf 13624270987)) (node (lf 32438747488267) (lf 7379562406379015110684) (lf 32438747488267) (lf 32438747488267)) (node (lf 1504245711217672206) (lf 1004418175020449804) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 7852679219) (lf 765688905285795852) (lf 7852679219) (lf 7852679219))) (node (node (lf 3422773267) (lf 864780748853870616) (lf 3422773267) (lf 3422773267)) (node (lf 64324987297813) (lf 100061195714612) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711868569) (lf 882810541465698342) (lf 16711868569) (lf 16711868569)) (node (lf 16712130745) (lf 9003056020057410568204) (lf 16712130745) (lf 16712130745))) (node (node (lf 10330428900450345582600) (lf 7084234350616960499728) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 7010609527555859234970) (lf 8043681241621995257920) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 122609640898642) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958079) (lf 9003074038853966594068) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9597689991) (lf 3424565) (lf 9002812842170206535722) (lf 9597689991)) (node (lf 4362346513) (lf 8855256894083166552088) (lf 4362346513) (lf 4362346513)) (node (lf 57729259970569) (lf 1004384089891045384) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389501005) (lf 6789167505832317108232) (lf 8389501005) (lf 8389501005))) (node (node (lf 702640716170477700) (lf 3178857) (lf 1098989372370223178) (lf 702640716170477700)) (node (lf 1433647) (lf 1116978477548535836) (lf 1433647) (lf 1433647)) (node (lf 13826064528) (lf 105015978131476) (lf 13826064528) (lf 13826064528)) (node (lf 68727597867093) (lf 7305658327697637818380) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 29139004465171) (lf 105564055535668) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968418967) (lf 1135012667535654964) (lf 135801968418967) (lf 135801968418967)) (node (lf 120410684874907) (lf 105015978311722) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599027) (lf 7231871355800711905300) (lf 16980599027) (lf 16980599027))) (node (node (lf 1269787) (lf 7084333429808762830864) (lf 1269787) (lf 1269787)) (node (lf 532543) (lf 1116998268757901376) (lf 532543) (lf 532543)) (node (lf 15906676933) (lf 1098986074036666436) (lf 15906676933) (lf 15906676933)) (node (lf 17249018097) (lf 1098971775351734308) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9740205138888510980100) (lf 3473729) (lf 8707746001783609655338) (lf 9740205138888510980100)) (node (lf 1400995) (lf 1116976278525280280) (lf 1400995) (lf 1400995)) (node (lf 15638012041) (lf 1004411577682149384) (lf 15638012041) (lf 15638012041)) (node (lf 7449731119) (lf 8707691939896383438856) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 3342709) (lf 8707908146763358076998) (lf 13892722831)) (node (lf 1433745) (lf 95662612316206) (lf 1433745) (lf 1433745)) (node (lf 981902380672499858) (lf 91263693275172) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 138554908754148) (lf 8707664920497642422284) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85772108734610) (lf 1080966176089964602) (lf 85772108734610) (lf 85772108734610)) (node (lf 66524279119897) (lf 136347495596084) (lf 66524279119897) (lf 66524279119897)) (node (lf 696349) (lf 882810542271004722) (lf 696349) (lf 696349)) (node (lf 139105067245805) (lf 8707664924895688933396) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8043618171440365453450) (lf 864770298393133072) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953526433) (lf 981894675970031688) (lf 12953526433) (lf 12953526433)) (node (lf 16577781959) (lf 1062972121162809418) (lf 16577781959) (lf 16577781959)) (node (lf 3211529) (lf 1098979471933243428) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155655) (lf 3326221) (lf 127555966140452) (lf 155655)) (node (lf 1946329101) (lf 9298023783451228373008) (lf 1946329101) (lf 1946329101)) (node (lf 614467) (lf 9298276015816687157320) (lf 614467) (lf 614467)) (node (lf 66528037642343) (lf 1062964973599031378) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9731907719) (lf 3195205) (lf 9003074050948594499626) (lf 9731907719)) (node (lf 1368103) (lf 1080947480969510936) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 1044940126038065160) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943823) (lf 1062952875280138248) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 3506553) (lf 8707908153360427843666) (lf 13892968591)) (node (lf 131954281660560) (lf 7084369475098456277038) (lf 131954281660560) (lf 131954281660560)) (node (lf 7852433491) (lf 105015306240036) (lf 7852433491) (lf 7852433491)) (node (lf 7986896983) (lf 7453313345080875483148) (lf 7986896983) (lf 7986896983))) (node (node (lf 1677910035) (lf 105558217089088) (lf 1677910035) (lf 1677910035)) (node (lf 11511308769138242387992) (lf 1135039055815114804) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 12839492371139302883356) (lf 1004413779524010034) (lf 12839492371139302883356) (lf 12839492371139302883356)) (node (lf 141304224653501) (lf 7453313349478921994260) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 7158066364012550996100) (lf 3440927) (lf 1062964968028782628) (lf 7158066364012550996100)) (node (lf 221207) (lf 702645108243398680) (lf 221207) (lf 221207)) (node (lf 1026930679425286276) (lf 1135039055815114828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175145161) (lf 7305541231908302716936) (lf 16175145161) (lf 16175145161))) (node (node (lf 5033271307) (lf 3490127) (lf 8707908135768241799218) (lf 5033271307)) (node (lf 1368201) (lf 864776894657495068) (lf 1368201) (lf 1368201)) (node (lf 59928551710789) (lf 860288693293219852) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194345) (lf 6567707499954620760076) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731940489) (lf 837759150552727568) (lf 9731940489) (lf 9731940489)) (node (lf 1089973376418857106) (lf 1135002771931103278) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14430134471) (lf 129755190755364) (lf 14430134471) (lf 14430134471)) (node (lf 70926621122665) (lf 8560181039900245147660) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1253401) (lf 1080977171206242382) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957909018) (lf 9298276005921082507318) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1990885) (lf 1004418177973239864) (lf 1990885) (lf 1990885)) (node (lf 2105583) (lf 9002893894868871446548) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 7748515307749944885286) (lf 13221601413)) (node (lf 1826967) (lf 837753097467363352) (lf 1826967) (lf 1826967)) (node (lf 127008023109831) (lf 122605479125012) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250187) (lf 747672307484622856) (lf 16846250187) (lf 16846250187))) (node (node (lf 1155085) (lf 3408225) (lf 9003074058645175894072) (lf 1155085)) (node (lf 837765199679471754) (lf 8855301932278463594524) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 13893197967) (lf 1098983321835044876) (lf 13893197967) (lf 13893197967)) (node (lf 16577896691) (lf 891789696731217932) (lf 16577896691) (lf 16577896691))) (node (node (lf 12013707411) (lf 89620667269148) (lf 12013707411) (lf 12013707411)) (node (lf 31339772796951) (lf 1135007169977434164) (lf 31339772796951) (lf 31339772796951)) (node (lf 136353804779672) (lf 945860936248999974) (lf 136353804779672) (lf 136353804779672)) (node (lf 16712114361) (lf 828743699055018004) (lf 16712114361) (lf 16712114361))) (node (node (lf 12416393367) (lf 6420169578360718196752) (lf 12416393367) (lf 12416393367)) (node (lf 106115557187741) (lf 105558754033728) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258149) (lf 134153237921908) (lf 7047258149) (lf 7047258149)) (node (lf 1056893) (lf 909818389160312868) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13355835527) (lf 3522871) (lf 7748461266753439596586) (lf 13355835527)) (node (lf 12953329821) (lf 7379562404179991855128) (lf 12953329821) (lf 12953329821)) (node (lf 15638012103) (lf 860280996443275272) (lf 15638012103) (lf 15638012103)) (node (lf 1135039063399416036) (lf 8707628889501600137224) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 1171471) (lf 3309933) (lf 8707755023276515573828) (lf 1171471)) (node (lf 11745452199) (lf 963856087936303132) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1004411578487455764) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389300) (lf 6567806579146423091212) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 46732801187861) (lf 131952334995508) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 113254932774964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126021967331868826) (lf 945860936517435434) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16846315707) (lf 6789167512429386874900) (lf 16846315707) (lf 16846315707))) (node (node (lf 6107127819) (lf 864770297587728400) (lf 6107127819) (lf 6107127819)) (node (lf 1564859) (lf 8855419045659984740416) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 1004418178912763974) (lf 7986815079) (lf 7986815079)) (node (lf 3187075) (lf 909824986230177828) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3490065) (lf 909834881834975268) (lf 1106053)) (node (lf 103914386186381) (lf 79170474967056) (lf 103914386186381) (lf 103914386186381)) (node (lf 1663171) (lf 1117005965339246668) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 1062977068226936936) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9731907717) (lf 3342661) (lf 882808893003563058) (lf 9731907717)) (node (lf 10846928735012479320070) (lf 9150666008041444212760) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829174300683) (lf 1098983321566609416) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040714415) (lf 9002893888271801679880) (lf 16040714415) (lf 16040714415))) (node (node (lf 18143082815497) (lf 3391869) (lf 18143082815497) (lf 18143082815497)) (node (lf 63225610018867) (lf 837765193840148526) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327135158293) (lf 12819333156) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130803) (lf 9002839847275296391180) (lf 16712130803) (lf 16712130803))) (node (node (lf 5838659603) (lf 105558753960000) (lf 5838659603) (lf 5838659603)) (node (lf 12416639129) (lf 864791189650931766) (lf 12416639129) (lf 12416639129)) (node (lf 23623368736) (lf 1062954527366152242) (lf 23623368736) (lf 23623368736)) (node (lf 1153060609606975676) (lf 9002839851673342902292) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 1099008059235991588) (lf 2483101701)) (node (lf 10551816850932691550222) (lf 702645110390882328) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 47834058006599) (lf 1080977167783460942) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449976939) (lf 8707493781512778776584) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033385995) (lf 3227987) (lf 1062952878501363768) (lf 5033385995)) (node (lf 1908921) (lf 1134992876326256668) (lf 1908921) (lf 1908921)) (node (lf 59928551710733) (lf 882810539720867852) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248952557) (lf 7305577262904345001996) (lf 17248952557) (lf 17248952557))) (node (node (lf 1187977) (lf 89619862028304) (lf 1187977) (lf 1187977)) (node (lf 64325255864371) (lf 1116988373153251374) (lf 64325255864371) (lf 64325255864371)) (node (lf 14430036119) (lf 1004396186532397094) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259515448) (lf 8560199054298754662412) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 18143619751945) (lf 131952334995540) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001394393267) (lf 9298023806540972556346) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990887) (lf 1062972119954849848) (lf 1990887) (lf 1990887)) (node (lf 2056431) (lf 8707773011286746021908) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1006706695) (lf 3506479) (lf 8707773021182350671910) (lf 1006706695)) (node (lf 2214830105) (lf 963853888912785432) (lf 2214830105) (lf 2214830105)) (node (lf 8486430125394151096454) (lf 122608834625599) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 103363220111368) (lf 1941613) (lf 1941613))) (node (node (lf 42333143965709) (lf 3514795) (lf 1044942878306795588) (lf 42333143965709)) (node (lf 8633913991695749628042) (lf 8043681221830785957916) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 131405532717255) (lf 860278798225293332) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577880275) (lf 1062926485121433612) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013756563) (lf 1135014318951071772) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 900825483422728244) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6107586635) (lf 1062972118746890278) (lf 6107586635) (lf 6107586635)) (node (lf 9445854497302812360888) (lf 909808493555646484) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 101715094446217) (lf 702640711807500304) (lf 101715094446217) (lf 101715094446217)) (node (lf 105565801365660) (lf 1116998268757835840) (lf 105565801365660) (lf 105565801365660)) (node (lf 7852564549) (lf 1004413780731969604) (lf 7852564549) (lf 7852564549)) (node (lf 8658034753) (lf 801734195516096548) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 7305658333200028598407) (lf 3440955) (lf 882808892466692138) (lf 7305658333200028598407)) (node (lf 864779649611399312) (lf 8855301930079440338968) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1646789) (lf 860288693024784392) (lf 1646789) (lf 1646789)) (node (lf 138554573168868) (lf 8560090965708674318344) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5301739535) (lf 3482023) (lf 9002920942854914785348) (lf 5301739535)) (node (lf 16040452263) (lf 8855419025868775440412) (lf 16040452263) (lf 16040452263)) (node (lf 63228026216531) (lf 1004418175557320724) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676557187076642734132) (lf 7305676342096147333132) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 83418980840614172431630340) (lf 900819991971561526) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 31339772813337) (lf 136347495530548) (lf 31339772813337) (lf 31339772813337)) (node (lf 745549) (lf 1062954526829281322) (lf 745549) (lf 745549)) (node (lf 2072701) (lf 9002776801278559600660) (lf 2072701) (lf 2072701))) (node (node (lf 12550643867) (lf 1134986279256490000) (lf 12550643867) (lf 12550643867)) (node (lf 1441187619047669792) (lf 9298276011418640646208) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 6912794663) (lf 1062972120894373958) (lf 6912794663) (lf 6912794663)) (node (lf 3260675) (lf 103366441500708) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 1098986069003108388) (lf 1597573)) (node (lf 103914386137229) (lf 1080943082922999824) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681115943860034904130) (lf 136347495596108) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 13282196226605860028488) (lf 1099008064269221996) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 110511187435657) (lf 3293511) (lf 7305793456577180106802) (lf 110511187435657)) (node (lf 12282355879) (lf 783712102170083356) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233317385788735498) (lf 105012755988492) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 70926084186217) (lf 8707809033486695284744) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1224996691971784712) (lf 3408255) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 92487031319406406334308386) (lf 864786791604420654) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327135043605) (lf 108864469516324) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880279) (lf 1044938477039058956) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282175639) (lf 1135012670153392192) (lf 12282175639) (lf 12282175639)) (node (lf 16711688377) (lf 9150485880549023481910) (lf 16711688377) (lf 16711688377)) (node (lf 942183) (lf 105015978426424) (lf 942183) (lf 942183)) (node (lf 1056887) (lf 1044938477575929876) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 9002812839971183280166) (lf 4630618117)) (node (lf 1564833) (lf 7084333434206809341976) (lf 1564833) (lf 1564833)) (node (lf 47834057990151) (lf 981902372551442516) (lf 47834057990151) (lf 47834057990151)) (node (lf 8255266891) (lf 6789068426640514777096) (lf 8255266891) (lf 8255266891))) (node (node (lf 11476770955) (lf 3359063) (lf 7748515317645549535288) (lf 11476770955)) (node (lf 3959808043) (lf 9150404801462079504412) (lf 3959808043) (lf 3959808043)) (node (lf 7315496973) (lf 909832137485139980) (lf 7315496973) (lf 7315496973)) (node (lf 2105585) (lf 8707529812508821061644) (lf 2105585) (lf 2105585))) (node (node (lf 3422724115) (lf 1134996725959720976) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 864791188308672564) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 1004403883113906214) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554745) (lf 8707809035685718540300) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10330320810210796666888) (lf 5756068777307456864272) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 138001260109995) (lf 1135009369000935482) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925283) (lf 108864470483014) (lf 1925283) (lf 1925283)) (node (lf 2023647) (lf 9002956945263654748180) (lf 2023647) (lf 2023647)))) (node (node (node (lf 4764852231) (lf 3277107) (lf 9003074048749571244070) (lf 4764852231)) (node (lf 2214797329) (lf 7084369463003828371480) (lf 2214797329) (lf 2214797329)) (node (lf 57729259987013) (lf 860264503768612872) (lf 57729259987013) (lf 57729259987013)) (node (lf 68727060930637) (lf 1044909887320260616) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 86321394720907) (lf 3260771) (lf 1062958376327938118) (lf 86321394720907)) (node (lf 7315169293) (lf 963856087936237596) (lf 7315169293) (lf 7315169293)) (node (lf 13893181585) (lf 860285395295158292) (lf 13893181585) (lf 13893181585)) (node (lf 16309182643) (lf 6789149493632830849036) (lf 16309182643) (lf 16309182643))) (node (node (lf 1220629) (lf 95668451049518) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 981890277923356724) (lf 135802102669463) (lf 135802102669463)) (node (lf 50033349713947) (lf 828755794152849450) (lf 50033349713947) (lf 50033349713947)) (node (lf 8255332411) (lf 1098959680723779604) (lf 8255332411) (lf 8255332411))) (node (node (lf 12416458905) (lf 9150287701274697891856) (lf 12416458905) (lf 12416458905)) (node (lf 138551150198940) (lf 963875879145603136) (lf 138551150198940) (lf 138551150198940)) (node (lf 16443580645) (lf 1044957722250641476) (lf 16443580645) (lf 16443580645)) (node (lf 17249050873) (lf 891806189405683748) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13745036271621) (lf 3375425) (lf 1098981674580869162) (lf 13745036271621)) (node (lf 352291) (lf 83568521478168) (lf 352291) (lf 352291)) (node (lf 13490495625) (lf 882810539452432392) (lf 13490495625) (lf 13490495625)) (node (lf 7584211023) (lf 7231952413996934955016) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956875) (lf 3195253) (lf 8707908145663846449220) (lf 9731956875)) (node (lf 131403384971407) (lf 819750793317351470) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438002440724053245970) (lf 1062972117538930708) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982863588) (lf 846774595876175884) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 86321931657349) (lf 864793393975787578) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524279136281) (lf 117653516222516) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389353501) (lf 860288695843356722) (lf 8389353501) (lf 8389353501)) (node (lf 8658067573) (lf 7305712375291212873748) (lf 8658067573) (lf 8658067573))) (node (node (lf 12550627467) (lf 9150404794865009737744) (lf 12550627467) (lf 12550627467)) (node (lf 141300197728441) (lf 1117002666804346952) (lf 141300197728441) (lf 141300197728441)) (node (lf 15638257831) (lf 1044946177043005514) (lf 15638257831) (lf 15638257831)) (node (lf 3326211) (lf 945857082320945188) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204363) (lf 3424537) (lf 945866977925742628) (lf 1204363)) (node (lf 846764701413228684) (lf 9150666003643397701648) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 97926681115943859833552900) (lf 1135024762163740748) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 136905372803301) (lf 6272523563778688778248) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1138699) (lf 3260747) (lf 9002902918560800620594) (lf 1138699)) (node (lf 15503646887) (lf 9150368772665060474908) (lf 15503646887) (lf 15503646887)) (node (lf 1053955576127045770) (lf 860280996711710732) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1657395039200706664) (lf 9003074032256896827400) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731956873) (lf 3539327) (lf 9731956873) (lf 9731956873)) (node (lf 133603213631667) (lf 900815588623450158) (lf 133603213631667) (lf 133603213631667)) (node (lf 1540295949585891398) (lf 115461539381284) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 16577650871) (lf 7453367388276404027404) (lf 16577650871) (lf 16577650871))) (node (node (lf 12282159239) (lf 119857706909772) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 1116992771199696950) (lf 1531963) (lf 1531963)) (node (lf 876579) (lf 891817741928415288) (lf 876579) (lf 876579)) (node (lf 974959) (lf 7453367392674450538516) (lf 974959) (lf 974959)))) (node (node (node (lf 9463472261) (lf 3260711) (lf 1044938478783889446) (lf 9463472261)) (node (lf 1564827) (lf 8043564126041450856472) (lf 1564827) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 1117024657037197396) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 7748299118475156291592) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476885643) (lf 3539287) (lf 8560181064089500958776) (lf 11476885643)) (node (lf 58827831894059) (lf 864776895462899740) (lf 58827831894059) (lf 58827831894059)) (node (lf 1504262753983479822) (lf 1044940126306500620) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 7986896947) (lf 801717702841630732) (lf 7986896947) (lf 7986896947))) (node (node (lf 5570256915) (lf 1116982327987077144) (lf 5570256915) (lf 5570256915)) (node (lf 11363716797751741530132) (lf 963870381587218484) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 16711753881) (lf 1004410480183771174) (lf 16711753881) (lf 16711753881)) (node (lf 141303956283625) (lf 9003074034455920082956) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 84122774184073) (lf 7379382255796850196496) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150620029098) (lf 8855337980866691924032) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 127556168155240) (lf 1876069) (lf 1876069)) (node (lf 1827007) (lf 765703198936973348) (lf 1827007) (lf 1827007)))) (node (node (node (lf 10134560903) (lf 3522869) (lf 846777896424374314) (lf 10134560903)) (node (lf 270353) (lf 9150404799263056248856) (lf 270353) (lf 270353)) (node (lf 13490512069) (lf 105012487553032) (lf 13490512069) (lf 13490512069)) (node (lf 110016824881924623630630988) (lf 846770197561163784) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 79174300680324) (lf 3211625) (lf 1044950574888190034) (lf 79174300680324)) (node (lf 61026049810471) (lf 1134992876326453276) (lf 61026049810471) (lf 61026049810471)) (node (lf 131955221397648) (lf 122608164175892) (lf 131955221397648) (lf 131955221397648)) (node (lf 68727597867061) (lf 7453232280287582666764) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29139004497941) (lf 10939367476) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968320663) (lf 109956263641140) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407855771) (lf 882810541734133802) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599019) (lf 7748380189865518874644) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 783705505100316688) (lf 3959660571) (lf 3959660571)) (node (lf 516155) (lf 1135012667535818816) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 1099000917779185732) (lf 16443547845) (lf 16443547845)) (node (lf 17249018049) (lf 828760191729549348) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9740205143286557491204) (lf 3506497) (lf 8560181056392919564330) (lf 9740205143286557491204)) (node (lf 1466531) (lf 1134990677303197720) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 909832137216704520) (lf 1663051) (lf 1663051)) (node (lf 16175194347) (lf 9002839845076273135624) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 3252619) (lf 9003056051943247773766) (lf 11745222795)) (node (lf 1974447) (lf 95663149187118) (lf 1974447) (lf 1974447)) (node (lf 1089988771729391762) (lf 105014500835364) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 138555110105316) (lf 9002812825677532119052) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 83572884127876) (lf 1116994973108994106) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524816023577) (lf 138546787287092) (lf 66524816023577) (lf 66524816023577)) (node (lf 1024077) (lf 1004410480989077554) (lf 1024077) (lf 1024077)) (node (lf 139105067245757) (lf 9002812830075578630164) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1286173) (lf 864770298930003984) (lf 1286173) (lf 1286173)) (node (lf 17248559289) (lf 1117002666804412488) (lf 17248559289) (lf 17248559289)) (node (lf 16577781927) (lf 1098989372571549770) (lf 16577781927) (lf 16577781927)) (node (lf 3227913) (lf 107764756545572) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p35157 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13f2228c40d08a114de2c5853686c30fa41b0436587d20d92194c27f06510c8e13f8322864f09fc19342cf84fa0b3a229c40d08a5113e206844e88971034225444d881a113224fc40f093d128620784a08a031044280440187ca10022b5c5890ad5159e2c485668acb16242b245698b1215a2893c40f224d48862069220a08f0e4c82351f9882247e28edc27d23b5466e13f919aa2eb0fa48ba523b808e451291cc049114148de464881f920a207a91ac20d049548ce01d841c917b233c45e4861920a2182918c065049548be375841d245b206447d5053826e482a7aecf5d20a548ae17480bb059548a635988faa44f17fc2fb874ea44b198433185bca44707e40c1522180da1804229521f820603fc013441d88061072823c3e90e2a065c1b24f5f8ec21e3a27fc41109fd3d767ae8f5f0a2e411a7aec50f0a163d7290ec5170a1e43c204bc097243709a40ed52198ec60efa8f7d1ef202214247a54429808610a290bc58b0a814856340867f0b79484e1f4819706c148464648903920a240a907c2e705913cce25384b51e6548363d287ad0f15482e201803b02de474420e44ff8dae13fa829cf6320a61434824520999f638342868dde89ff054c27f5207808a458a1e0c3e707814816118823b03b5480e29d84faa40308e412381daa3ff47d4131823b043947f60a48500a3f7162c2a251f98b12162c27d51f78bfe17ec3e0431984f20c628fac26303b547ce208814909fd47c63b183c0a3df144c2828f50a33f1f648cf51ed8fb610028f5c41109fd47a62f480550c26479e03f91e591c220064618800a3c7103423585f5089d47862d082950ff2236a1e1c3e70785477e1f38763078547760f7821ea3b7192c06182cca3b317143094f1f8d1a1a242de4419880610625a2cb451e3e12947914f3188ba171420e4f1f89562d125adc4c509452d1679884b11e3d295652f8a5516b62cdc1bf8b4496b70dcc1bb8b5a94ab297c52a8a4506ea29228ebc037111b172c20f481991862232359c8c310311a9e35986a70f8147562ed87890ded474e20184b3040e16e48cc91d1911e206e43a881aa39f14542848e98a39b16b42d7876ca3971f6c3c851c98cf20f8c07682e2a38f19e432c869aa38b1f241f851c390a6204a8e0d1ad0fae1f028dfc40d0b1a162c22948539216214a8ded1bd0ba2173487d51bda02a172480b51bb8b7a1bc433251b982a6140a1a6c3e1069946de3fe8886a21f0f7488751b58062106a8d9c0b9093946c60f881ed093946be43b8849922a2122411c911104546b63af875d0b790396321869081c3038400880e4a35702e424f51a98ec21e428d3c0b9094146962ea863f0cd1468e43f88cd919e23328d0c75b03d20e9a8cfc67f0f8146762c483e70ed61f02213c049084d466e36b81530649088e36385bd0e221bea110c2210462088a8ccc3350a2e04dc0b851978b8e0a128cac5ef00b610f28c9c07d121b20c43fec90d0ff9464609380dca31f051c8c6c045042e06028c5c055034e01fa8c4c12b01bd461e139882f110a2374142841d0dc2184a8c2c7630f81460e3ec878aa30316a42d18469089d45fe3bc85150dd945e601f9178a2fb036c1058211049545ee1d8824a91cb23fc4725179824a037a8bbc26304d60f3a3f8c7f111f21bb28bac71f03460d928b8c0b522e1226e44d890b110945ce0118011085145c600c80110166049c04e916f839206fc12545b98b9e00ec28b841e885716e42d3842aa2db1b543b58326a2d7143c09c8170a2d320d440bc8e9102d459e399873f0f8145960238426920f1cc4410c821119e241a0c1c7610acd05f60c1801302f9458e05b80daa2c311e4315915f8e721d243e05159881e192c061849ea2a702dc17382caa2a305140a1824a9077456441d48438216454c8a888428f2b163434784d28f271e4c3d18794a25b09fc8964843806200bc0168f4b0052039410b8ffe8ff31fe4421515d9082225e4618896884b102c21248919216226a3f3c7e71121456e4489159921623728abc01f030145562ee842aa2a700ac01780311d8a45462058029084b11bc212514f8332092a458c7f1116145362f4843a91bf184c3f5c7eb11bd215e3f8885691271fac449514b881610928a4c40b0851451e205842a907b243441e51458bb2102c23884269143102c2ef842a8feb1fd4450514387ea0f3a8a0c1d302f144fe2058465085144f676285d91d9944ee485883aa27317ac30951378292060289ac8cb101b23bc406466f84ca036410d419d833a0684013466b8cde16943355133833e066c0134193832a064c01351318ec207c42b34b9381da045a1f9c3dd07e51bfe05d82e9059d023e0a38324810f021c04780268df31bfc2d386f894bf297c5c9837d06e2295a5c9ca5f17260dbc5384a5f86f60db41bc8a5ea25f09ec17982c6a25b051c3668324a25708cc11d821ea25312b425990b4a24f07b40f884a0a24b449486084b52169449625784a92175448e25a90caa24308d411e821ea23f144428290c2a23b0d441ce511984f616bc18f82a2a22f446488b4ef79dee3b0c1998f1aa2334464805832b2129446e3d587a303de0f0288cc32f06723f8288bcfef21120ccc858511580ca01a41255113808a0602888d111222600ac0178ea0a227444471980351c31444601680330072386a887c26107e1) (ReplayFast.packedGroup 6 0x74c0e882b2a62708f491583c2a5d31d6c974531188a2134a987c7ef116213e293fc25f24fe045a986c03f01b5471e0c691c70b1d4c1e98381f506414c2e0298294a60f466c9838322a6131924166516d864e45b436b8566a60f1b542b3530580820272981c8a511954c0618591a0a5ff0c2c1d3485f90be234297dc19125f54bf60a38320a5f70f7c386830b069a219c48b52bf84ae4afa97cc411081e1592974c2b723924ba41d452f78d9a475297ac70d06994bce0fc8568a5e3006c0bc52ef819a2042976c82711514bae0fa824aa5d321b442552e7903e2092972c1d302f94b8e3f588d4a5c3184c96fc7eb110d4b763d98790a5b7011c8aa52d98082471401352d78086452a96ac81f10f60fc2969c5fd08a14b460e8817ca59f16942d986faa4cb0b2c163864b24c94b36182866aa59722e446451e9a3d212fa964c3030cd54b1e2eb86faa58b44d494c52c381de0452960d28108394afe33b80ef10214af632b929aa57722dc462858e810f07ac0f68086a57307ac0f680268377062c0dd52b783e2087a95ac6cb23e54ace1ac83249053203441452b183de477a5bec25f0b1d2dbe5be8b6e837b163c91b81bca55f163c952c67901da23144658849101a23b48e492a502294ab63d287ad0f211c5e38b87c0a5571204954c67d097d1b4636887c0a54f19f417152a585aa1a6a951c61325431fac418529fa24e134a94ec649059d4a6e0768679102147a68f48114a53303b408a529783be1d541d452958c820b228a7c58b229d4a4e12e80d1101d4a460bb8175004d4a3e15b83a8a51b236445c8522a51701e408b5245a48a1a6a944c58f246e06ea934c67924d14a1e066927ca50b011c8a552698fa649a2941c285250320e4447527fa26a163a93ec0ed056e04548e4927b9092202293cc24303b549de8998366898303d4260527584a2033407686790f8a196440852738ed615aa938c70d0322148a937c19706c9492e33b924aa4db03b4407526b808a0372407c3f3101e0452934d25924cf491c34d526583f615a2931c1e90eb60ea2930c19706cd497e2ee8422a4bb1f241f9525b83e215a2907c60108a1246e3aa891b0cf20adc475884910d6483c171469f83f61dac2b446998d3e1e6434c525984a6495e3e983f2901f203c43f4b7d8af22df292ac26124a71f541f9925190fe211e466858e85b70fcc16d884710f9493e3ea83f2a49b2334427524b81de12fa924c80d022d491e44088f2a48b480c2c7520f84520ea2901c8cd11e147a64518808a3af19f417251d39162222a8e3c7f71189471602e805f049546ee3f9882aa36b08bc46d4811822a1a6c40888f2a33f03bc08b51999c66143c72d519790e623428c3c15322ff1b5c193517d801e006c0c051538b9e461a8a6c04522f92d6e2078b5a9e631044901491f8bb646ea48ec45b23d1246e3e291c6923317248bf4915896a475a488c0311e61243e3af919e921709ec907490587ba4712446c403111923fe20191b491df00ec8e948cf880a4532461c273232d229e01d9198910709f48a9431584f20c52171c3e305c5125e2038496887b101421e434f87c20d3a14ac27505290a4613a8290852709d4149428f84ea0a3a172c3e305c90b861f182e08927101c249434b87c20d2a142c27305090c6e13c831a862f09e418b43f187ba0fc21f7c3dd07dd106e201841a882f100c20b441f8806107a27bc40909ed10ee202843a887f101421f44f3881213ca27ac40909e9209e44188269103220c4404873910621ca433c88310cd217e441885e90a3220c428481191062042117c8cf045d21d646788a6901f233c407400d90ea003241cc8751071201e43a8806900721d4401485b90ea216a3f9c8c30fe522ce46188b291db23bc47648a591de2292426c8ef1099211e477884690bb241442e48b9920a22e247cc911121d21b6488886c908b244442248d7922a235a3fbc9150fed22de48a88b691472454451486b922a21aa474c8e911f121a64748868918323fc460489d91fe2272402c8ff1009234e48588d28fcb242c3f248ab921622aa3d0c91b0f41245e48f87a09227245c3d048db923a1e8246cc9190f41235e48987a08b43235c2d048d591aa1682469c8d30b4120b646d85a0905723642d0422f905608ba414c829045d209e416822e904b209c11747f7904a08ba006c7f700191fce3f9800c8fdf1fbc00647ed8fda00323f4c7e900191f963f2800ca48701248a343a587be0e921d3c3df074d0ea61ef83a88923101c2484495880e125227cc40909f148ae13e922aa2ab102c8aa52238b12488a90cc3e7243110a62058428830716240c151ed87ca47b28f8c3e723e147f620891fca4831f5488751b1881e46c28d9c40f236546e636b91b8a34f103c8d345b9880616e28c0c063230145b613f916ca3430f7c8d051ab881e46aa8cac405232948fe023842a884f102c21351658816459291ec047228d1096024842485f30fac17c44d38b1a134a163c27d058d0b2e13e82ca859309f416445638b12158a211c40b0845128e20784a2893b103c24e449b881e126a047c27f011d0d8e1f4836286cf0fa41b3436987d20da227dc41109f50f161f383c4877f0f9c1df43bd87ce0ef2151c27b05450b3613e82cca25f02ec89746ff84fa1bfa190c27f06410c9613f83248a07104428144fd8822)) (q (ReplayFast.packedGroup 6 0xfac9eac64b01860b3a9e9c4b5094e4f4c05b80c3196d4f4e1f383eb058d4f461f483e5111e221c40188390fd601fc4618613034e0df4391839d1b614f3e3f588cf087a1b1436186bf00fe18443098677269a1f2c9e6c8bd11b54f1e23793c6a7970a149d6d3ad09ed4f26017833311854f1e1d0939507d60fa42d182a3001e452a971d2e30c254f169508610a787003c8a453c18c72124a9dfca7d276f4edc5cf53bd8026451a9ddc7e5105e0a12432c5ad093d211e4238864a773153c56c53b786e60ddc5e752a38b8e4a8c46153b58ba20ccc142490d921a01fa9d9c8930fd126ee4dd837513794ec61638d54a75f0b246aa537f826e0cc49bf53ad916620da9d5c3e907d64ea6300806d05454e9e01c833703664dfa9d2c5ad00320a8a9d1c63f234d4e8604e801901b94e7e1f583e50d624e760958306a73720e414253998e46152a9cbc4c322b14e562378422a727149c9c8c06308a14e3e058863909294e362938542a7171ae427c53898d5a19aa9c3c5df24794e1623a8422a6df1b2c37a536988ea4d9e2ec8422a28b0f9c1f48d5182a61b5c1944d4b809245126a3c3eb07ca1ad4183485190a2245a6a0c3e707d64e0269ac3e707d64a52698c16f24521baa67fc217079d333e3668322874333fc9b48d3107420cc4667832b1a6a0ccc6a88d3d87d20f940e98a458e8e0e721d0c3a1055e291264dd36f0509318e3c486f8948b0e849b48d3107d20f946a585c7193634f401e88c3106e20d440c88e91a82117463181d9073a1c8c3a38d510d7a1bac28b850b199e29146a34d41883a35042888d509a830fa41f28747073a074c2898cce99370e849b38c9b08aa352c2e383a107d20f9401788c3106e20c440087eb1a821c8c1ce81a72709350622a86130bd235029c2c07f00aa350622f8d40a7070f9c1f283d0a70302dc163537f82de45a446153778e460e7264dc3a119364d9e1568c6299370e841f283e919360e746a585c726d234c401788c3105e20d43f388e90e464d9c6a38d4b26ee150a9b3c6c50846177c6a885070dd5326e6a583a1034e0e6c0ec8c63005e230c41788370fce1acc9b38d510bbe1bec8a486cb0092011c6a38ccf193604e41038168a6cf352c1cd81d918c6069c0e98ccf26ce05bc2878d470a824dde28c85271a822d2622d85e900aa10f21d0cd3507422d2469e937716de4dfc6a582b30e52026c6a885df08514dfe23a9364a6fb00e49bdc16f26f345a41425377a6ee18a49b2c5d9048a08dc9b253778f561ee43a7937390520aca9b8c4570bd247625a4cb49199e00f42e98285106e1acc1d081a726ce144c0b7531587d60f941834b49807a174c142882f10a60e8469a93691a620f9498a8b491aa21d142eb8b6f0df61ae43658d4702820c641ba850516a52d261d093691a62174c01e8285105e20dc40c81d118c64c544008853034e34d45a4845508b2350435a85f526e214f4228804d00f6042c27253718bea2dbc31585a70d7a0f949ae8d470282142c18c837516a54d7629391f2969300f42e9841d26ba142c02680551a8e350459ac52708d61b9e2fa8450874334d41f483e514aa1b9c3a283a0948b01040a4817e87430fa41f28d3514aa1b9c9b8872326d234c46a582b30b8e230c41788371062214c35987eb26e60e8466748298bbe1d5e23b842887434d9c03883e907ca295439183e707b60fac09783a1149229145238a35137205a41a380ed04ba045c0ef882887430f9c1ed83e907d606ac0d883a106e62cd457b831913c6165c3ab86bf01da045c30788090cf21f4c46b43a187ce0f6c1f583e515f62d244f380ed022e202442487f707420b829b9c04102fe006c69c8d3d26e64dd6097809ca6e7115423691d90bd2350269cc0411a714dc6014802f007a318c69e8d398bbe11dc8a446e787d20f9469a8a550f561ee43a786e7005200f48a28d3c8dcf34d46a883e907ca29549b48d310d7a17443918285106a23a4373876f07ce0f941e88d38a6d30f9c1f483e506460c848cd92fd0d9a04cc6a38ccf1aa2143c19e80390ba20a1441b88350d6623a40b79369034e1c8c1ce8a551a694dbe37588e910694db635e86eaa6d71e241e8536987ce0fa419186b90d9a1bac6a8536787ce0fa40998137064234c29b2d14926ca01240ed53658bb210a29b1c6cb23f94d8689a8b7c8eab0f7c3aa88d6901f097440746d18daa1b42954c0f525514d7e3cc8b7ca6bb00bc2e8833926b701fc9acc90d05094d5e029803100fe46dc20c5355831a1f349a9c25b0372207c464858e81ef07ec3b58566811b03dc07c8026810b07b40f5808d010a009a9a8c7d516f94b0e12f92c2a69f1c340c8834ea69b06343818520a6972184437534990da244a9a3c5d308394d161bb818b0e0a0d3a9a1c1a30a6d4d06381872e829b05440a6824aa67f196c548533d89a6136a99dc47325ad4ce62bf85810af22bb299bc7cd2513096c944533587ce07bc125533383de0f0a0ddc07903754ace88c92b2a64f0adc9935331852e0be2927c26110ee493a97ac19125e9498e15b9262a65f18ac159532d84264542995d2fd222d4ca6024817ea64f0c2c82d532584c20adc3ad81e9249e0ea61d4886d10f14c8e05b9320a5c34b8420d53218c820b2a98fd1af05c54ac61e592b0a63b0984927531b83de47c298cc36d13ed4c5e36686faa62b) (q (ReplayFast.packedGroup 6 0xfac1f28125060d50461f383eb0c821b0aa07c12b2629503641c88c2a817153c24a540988b64faaa03c07d23ca1842a02ccaf05a2357aa01c0a709255006a008031005632baa00cc77006e315a9ebcc9f27ae32da9ffc5e90c214ff636591eaa7f70ce419e8cda8d2b0a14940841a87430e841548694a7f304e41f383e9228a0ca43668e0aa7ef04dc09c8d07228a347a9fad1b708394fce19c8284a7e300c420e91b700f94fbe355862aa7cb225c41553db8062223c44388030fd601fc1bb91d8a78f0f9c1f483eb274b0b249d282c68d2b4f1c34a8dd59baa171c2e28d129bab37542e98d228d2b4f1c34a83a0a7b316b433248bb88ba4762452c8a511754f463498668a757176c9e852e58b4616b4334505387ce0fa40a383289be3049c6f4c04103a211ec04e4d9f831a4d04410c821037131fe31f91aa98f723a437546958d2a31ec9728d1318fe367c39193ab054e345c6898d2308ae17a462f803100aa4dc446e88e10fce200421d807d0972042c6d4c6b109c1367e37c87891a1d31fe9d58d171a46115c9ed8d0707d20f9469593ef16de1ca4685839d034e074c8298cca98f71a5497293ab0f560fa43dc83eb18fe36a46f48dc91be2100c01e8d9f0e461d3c1558c7b08ba0a1441b883110321fac48891d90a16145c2f18de519ca0a8c0a481d3001e05fa6cfd3ab27b636041f483e516de1ca46cf82ab073a074c63d81a719ca11748294da9a7b64f649f28e131b164fbc6d481a7007a0a1441b86b3100220649f88459190e07446788517026e05ba9f8c1a7083a145c67881d127d6321a6d4c3e907ca29541ce8da8a7df1eac3dc82a50e9d414e28b9052a7cb4f9415593ef0e464f8e01e93e305094fbe22b803d07d20f941ce81a7050a20dc4008819083a4fac647851703a6316a9f5c05500fd4f9622b85e9007a1eac3dc874f16de0a9c9f28055050a20bc41b87e7100210f403f851927d3069c2a253e5991e1ca463753d98f561ee46ea8ddd27ca31dc1558d9b27a71d3c9e7c72916dd37860d38a449b6f00e40d9935a98ff1a5497293d318fe36dc6f093e71b7d378622c8055007a100c2ed83e907ca0a149ec88371062244440087eb00fe4dc40d38723073a1bec52a86cb0a0a36926dbd3ab27ce36da63fd3ab279e31fc6f053cf854e321a63fd3d308ae4f3c01e84030bb609cc3d9823f07d20fac142882f106e20c43f388190fd6106c9b887230df616bc35c85b30d960a8c4698567009a0064030843b0942120c63f53d3a75637246ea93d327cb17a41f483e5005e116c02a8285106e20c440087eb00fe184c0d3872314aa0e746cd53d18cca4e0e2d986f6a5cb4f6c9728d131afa4f94198832b1bba36cc6708d9b0bb61e249f752e5a7b64eac1f483e525ca348c68b8d0708ae4f4468582ab18be00c402a93e91a561af468793830ede144420e888f1116200c474807f0dca4dde0d39376a7d34b9468793e78f124e0a9e8c3e707ca0cbc695936b1a1d4b969f393e906620cac97293eb27064f429f7c3e907d61bf437c85af05460e6c9f6c00f003605fa9f5c78927a3365c69e8cdca5cb00f49d58df11c26371c67c8db10bd2115c1558c8f00aa4f4420d92e5042e12cc66353e9a7b6364c1f383e526d635ea9f3d3db06660ce41528d76a7cb344c1998d7ca5434a8430753e390621fac9b853afa5820a1234ac695275d4ec602a81b300fd4ebe1f383eb27b6341c6c793b10b5a0b4c9d753b187ce0fa41f582a300320b4c9d853db87ce0fa41f58323064216bc6fbc01b05451afe1f383e91bba333c6be46958d2a37546918e0f054e321c9d58de908b200f435f8df7094e23fc4478839054a0a141958da88d8702dc16746bfa7ae0b4c6b546958d2a1b0c35f53d3854e31da361c6c3054e322a361c6c327a60a9c63f53d3a7ae0a9c1698c668d8711fc36153cfa7560fa41f585e30bd20a8c0308c7a8d871ecc1f387bd07d20fac36185ad0c9a0a8c00c82c69bc30a9c63d46c387ce0fac16982c9054e319a35fc695054e317a34ad3ab07ce0f9434a8dc91a2e37b401e845d0d7e3784253841b111e20e4461833105ae33946db8cff19651afe9d593d705a6358a34ac3db27a6344c69386bf0d2a346a35fc0310bd2116c02a840504f2129c318841b110a223c44387e711a6200c9e74695806217a422d8055080a09e41ed93d71a0618cc9ed88e11056184430986c50d861afc3e5869511b622f4258841b110a223c3f38803087a4d3403f53e18b5a0a8a9edc45b103212c447f51e98062116c41b881911fe12d425391e8a7a717a422d805527561ef4124802f27a637649ed82d3106e20c46af88010fd64f5c03e861109a6042c34984e0a7b70f9c1f288c3066233846d983cf05ae085c65753d3a7b2116c9e988fea7b300bc2f4845b00aa0fac1f2888f110e200c3f5807d0c22042c3498306a7a700bc1f383e527a64f6425a84a723d2230c19882d319a6357467f8c9ea3d317a422d8055105e20dc41887e710021fac467807f00fa184412b80ef0d2a47a29ecc02f0bd2116c02a8d6f27b21f9c21e851927b620dc41888010fd601fc30993df834e4f763918544a7b70f9c1f288c305a20cc46618cf519fe370a9ecc02f0bd2116c02a83e907ca1fec41788dd00fe230c30981a706fa1c8c1ce8daca7a74f4c9eb8dfb0952350466153d787ce) (ReplayFast.packedGroup 6 0xaf415f85851b160fac1f286b52739161666b8d93067a174c01e84030f561ee43028285106e206420e891108aa115c6358d81007e049c031809d03b24f4c6bb42bd857e174c01e84031b0a0af409b8b8926fe0a140d38837106a1acc40c88e902e2107420f891103fe115462d86bd0b09316e647941727412e2615f82bd1b0a316c70982bf07422e241a282af1b61316e2e9803d050a1af441b88350d66206447488a7083e16162c286ec857b361467c86bd057a33c49dd8ce905a633d435691a4857b174c01e928318b50a2615e828898b7174c201891119ca316a9ddc5d3007a4dac252841ea6d7174c01e92829b0b0ccc1988cf8857f0f9c1f282bf1b0a0b4c1e8878919e9361605883a107d60b4c6c28331026e2e2457f82898ba600f4201827505124eea5c4c3e707d20fac5c482b7161536161f383e526d6363a15fc2bf1b0a33a41988137284e0b4c6fd54278ba600f41f383e50f12509a15fc2d3282633d46c785d3007a0cc41428403057d509e1ea81ff284b4de40b854138f12504aa08c14128210afe15f882ea8231b1427c4cdd8f7e121c6d98cab19ba35046ae4cdd99ba0b4c6e14cdd807a174c6bd8cdd06620a1441784032822357428982bea847176c37e42bf874209d41f383e907d62cf45a58aff06260afa145c3a104ea0f9c1f5828b051220b43f2862d013e0b3aa09c5db0c7e19b29fcc45d00fd382e2d286fa9bc31d1c37c47bf8f7e343a641c31b10b620b23dfc4871a0e344c6418d0b1c16347c64b93f907ce1efc1f283d1079e085c8988ccb1bc2349c3c493a31a56346c19a93fb8a9e2de26f0c7b30f56193c6f0878a9c17325c7058c9727f204dca0988fb1bc234ac35e833527f5378601d813727f20f9c1f483e507a20f3ca1181ff111e206c6f0816aa82700ec1f383e50d662064a098d2b07a2508e3c48d27283b12c4446541387ce0f9445381ff079d4fee2e7803b07ce0f94376876f07aa07fc0b888171232222c693841d083e12943358d1b0d5602e431f8d23093e115c2618d16a7f34fe4286850b199634f46954c83992e320c687850527f3347c2898e0b9996011470553838b4a4e0a705c217226d380e2a784f89907325c6418ccb07ce0f9467f8d0e9907341c1d0834507d20cb459e4bb58ff2223a595c1272741121e2438c97228a0f9c1f483eb07ca0c8497e8323003e16cc36682cf1a06343c1e88d1f1a26332c28687b307ce1efc3d583eb07ca0f3c898878b2746346c2a78bb5056e2caa35fc1b308ba482a243c309090e174c2e886be890f121ca09941d284e320ca12941d2826121ca138c83192645149fc8cba990745149fd8c831c06382c9fcc03d2845382ea0f8e129b4b007c06f4c83a28a320c2868517283e382a641c03d228a0abc9fc833d050a20dc3598819083a115407081ff22d605cc6d281a70366320c01f809d2857006406f53f9807a4fe4a158285106e1acc0b8943183fe03829d0c03f274150be009942d803e0372a15c3e707d20cdc19186cd1b614fee67893fb055e336aa0ac01f0026037a9fdd14507ce0fa4667836b19da00f467c93fb0a160a1441b8819083e50542588cf4a7f304cc9fc542986ee0dfc5c75427a83a00f4a099145025632ec6499423284b507c6635423867a508a9f7c5d527dd507e1f383e9199d5076a099145061237446708039283a507ca11c2850d76143c09c882f106e20d445586b311d213e48b594218aee1bb2a0fc3090d7d507619e86bea82b0fac1f286ad060d504e1f383e925f90afe14582bf11a54dd69cd88fca3230e8414382b29bff014c03f448787ce0fa497e84869bcb095c3e5929a9b9b142c3754d678e521baa243cdcd228a0f9c1f4848719da324c6b3850b1bc9359e01e8403074217ac1f483e51ace316c029845d1222221444788872276200c41c87eb052a01fc46191d906e2069c391839d19b5359e1f383e91ace37966678cf89acf4514676803d074217ac1f383e90d7633949fd83210036359c20e88870fd6504c3084d67807e11540938d6699cb00fc01e88c3106e20d440c88e9083a1bac22a84570e52339466d812700c6359e0ec809c890f373401e8403074217ac8a283e707d25054461882f106e20d4359881911d2359c28b85b91222107422a8457090e37fc6418de5007e049c031809d034e07640b78da502661ca419486b90dd537fe45581390d7645ac2ba84f8890f22ac1d082751976315c65981390d76018c46984f709f21464243844d098632da6b3c03d118620dc40c86b3080645141f383e91ace32ec66381390a1a1b34488841d02de0ca462b8455034e004c00d93749acf00f4461883710321acc6ff8d41080645141f383e91ace35cc09c850d0d9a05c4488832903fe319c009801f232137fe01e88c3228a0f9c1f48dff199e382a6ffc8370d660e842f583e707d204e4286817103fe37fc194941b8026007ca0cc12b01b9505e0938c8e9bff1ae43668dfea82b0f9c1f483eb067a0c84191801f0b661b341678cc71ae60b4c9cf8e169bff100c1d08275105e22ac46984f90c6618e42a68e17274637fa6e6c30907ce0fa46e692fd0d7e0cf46704dcda28a37442048caf074217ac184827507ce0fa41f5832125fa0c8c35f8133003e338435c85b30072143c16788c31abe20bc45588d309f218cc31c854d1bb24e8c6e654138d26)))) (q (q (ReplayFast.packedGroup 6 0x10ce20484f709f214642a684510942394c72a85e9014e18c42578bf1133610cc8dd40cb8d7604e4065865109f21534250854f1c51194619e865081970cf40658651a81a22d2065c2d70d7604e427c854d0942153c74a40758d7604e42d385bf0b46205403a8b610d7604e42df80cb17120cd44b086b30ca12e262d285a3171222b44578893113a31ac2578fe7093e130c25c8fe518ef17a422d8055087531ae2d18bf108b63f9422785ed09723f9c053863109252e2627b84f90a32153422884a11fca31dc7f3496191f61aec48c80cb8d763fac19a80cb11f61bac3918b89116a206c328c20722d5032e35d81390d6622cc0b78c7b09ed01d62d185bf18d61aec09c85a70b4a102403a833b064a0c9c0658899116a238c27b84f90a32153422884a112c217a422d8055087618444cc8bf1090220b4328902292c3400480d83ab0ff30b547eb40cb86861fe466d80cb06a23fec7f782d507563f42065cfcb05aa3f0c1d58fbe80eb04e420480cb11f623f43598074819716fc35d813908121bac3918b89116a206c03ad16b02de338403a8b6912c2032c0064ce181a62fc25c4c6bb02722e2427b4c77895e116c5f84c6b8d7604e45b0c33d18ed205635d8139081220546358b6118ef0a144178837106a22ac35988e918ed2d8620486bb18d6338435d8139116a13dc28c84511d8e116c5b04ce188121aec635813910361fe40b781b31d820c941a183511d76336e2f5930a98d70cf419d8325064e3b3c7618ec106860d441d58ebb1d7a09d42f580530c66478240ac815066a0cf475f48158d7604e4635816f1026205440b88ab0ffa20d427b88c30a321144a048ec698d7069c35d813918d622ac47a93990dd513d609c85a70b7e168c0148013001e13d47688e3119b63bfc362833126fe0a140d3882f106222ac3f584f70a3211442a38f2b0e4633762f4845b0c25336e7688f3f064e3c6c1d58cd385a63bca27ac1390b4e16fc0148013081213d48178e9f04e64e9c8638cd321560c9419390e506860d441d59057210e17ac02980a5052a335e41e87e899a704e401486c506624dfc14281a7105e22ac635c4f70a32150a27ac4f505ae396a27ac1390b4e16942d1802900260044007840905ae31ac25790250942127c2f6854d097240742f4845b00aa10ec4cc8899112a206c00688b1019613d40b58c7b8a32069c2a14c6b82722fc422d901d089e114426184b90a32409405386310926227c45884f70d8a3fb4193900b07560b547ee45a1895e124a218cc5b08621226886902d05ae3cf2218c5a50b7e168c01480130022003c218902b1d363cec19e8cd70d7604e40148011001e13dc27c85190a9a114425090fd220601540538cd288631aec09c85a70b4a16fc2d1840918d644f47168273067a336c6698cdd09ee13e428c854d08a212847938f2f09122fc421885410e4618c463d85a099bb0cf466b4cdb8272015479384510a324f2a66bd39b1169334e19e82730d7604e420487e5001a204c47a88b518ef05bc37584f7034e31da635c2d718d60cd47f49007064e0eac649c2d51fb531ae16b8e570d7604e463584f7115623d448c4c6b85ae1aec09c84090a32114480c805519262fc44cd843118d613e42a684a12042029c31891ba98d722d4455881b11ea05bc37581a718d5324e09c84af204212842a6854309f2069c45a8c8f903605ba63bc51918d71c8c2a34c5b9f723d4c16b8eb4971314642a04af9896a106a4a8c71f268517b62d285a30986113c00c849e869300d40178e248513328c144832b06910e8e8e9841e86270c4c14242898ba600f41d083a327ae0a2465d86cb1a7a4d746538cb3068a17bc02d8285052a20f441842898a0a050414443a38f6608fc23f856926c632ec28293fa869334f465342bd8ba600f4142428b8f7e121c66e828b1afa32bc6708039066204dc15e83151bba0d2441782850b9a37546ec87450f121ab49d54349874244ec42983190b2e1ae436282951ba2014c02d8c771b9200fc09285271b4a47aa18ac5d10d7a0a1418c831390a620ba15ec7bf057a32bc6a08d5f090e35f41988039074209d41f383db07d60f941a283491b360c5428a8ddd0e8e254457c8afb0df22dbc1d183130f121f3c6ec872f0b9a18cc480828511ae20bc2f688d2862b121c6be83a1068a366c6578d411abe04dc3df833100720c546ee85d10d7a0a144178853056e0c6a18ac03907ce0fa41f28747079e0e740ff81a7055e05a46ea9378857b121c6be8331195e0af42438d7d06620fac57f42bd9a82357c1f382b716950a2e66e87bf090e0af46498513090e328c18a8c9f026e0cc42e9803d08060f9c1f483eb167a2d2c57f8313050a20bc41c828a9657129c6614315826e0cc42898288857f1fdc43b428987420f9c1f483eb167a2d2c1448afe857b0af415f851319ad0afe15e82bf062a144c288850519e233e467685d70d961d1437d43158a260e842f585d3007a14442828cf919da1b2c5958cdb068a0cac142882f2276214c1488295000e0adc18a4b2b8e8e47541698cf48b0b04ac07042bf9a82144c66942bd9a82174c01e8403057a35546698331026e0afc9bf8285034e20dc359881902e2107448881ff08aa2cac63342bf9a8235546b582bf1ab235041578d6a857f04dc19885d3007a0a1441b86b3056205bc0d98c66857b) (ReplayFast.packedGroup 6 0x162c11c82410b12451c91c801319e6086c27e8207277238128f0c5dd2485474e254841ea387470c01991d319e5470e70a91c323a730cc70a8dc91c0a141c6fc87b116c1470e67982070a2a34942e8833d26f205ca8bfcdc919e5323e647888ea00316242c680c30c96128a7ebc1471f571b341934eaf9c523842622cdc91c0903ce2c4858d093a126c00885a5228d03c607880f30fc90ea61d485890ae23f5a546c3ab07a10ea62c483a91f562a321d4cd2523320ea4679917f1d5e0cc46c68a471c0a14246e0900107961b341918c4507222a228ccc72323f545fe1d48cf31c2a0cf47575001875233cc75783311b1a291c70285090b124002523c58b0b1233221d4c3a902f923ee1d583ce8753349447d8d8d1b82085c66083cd079631141b583a9066645fc70a43a98b1229445238a4903d21d6c3ea826105a20ea41f8517f842e33043c482d71c2123ee6e0821719820f2c3b78147064e45fc35c86cd1c0a38542838d250ba200d48fd87230dca23ec40c91852652375a8c2c4b3083d44f691486ec988b1ea43db8c450e9e47ea622cc451d5d40065428573145d3f5e2bd8a849f5715b45454eaf8b1229442b68a4c988b36ac6228d25066e0cac6e08cf31b1a085c366814719820c9c1d582d11ad931166928dab066e05f46794a83950633ca619c5890b1a46cc8ac8e29198235b416a8e1095af03d49534a83866e3492240c4810b1616242bc856d183520162368dd0890320142c58a830902375c99d8425240112062408df90b162b5c60844818b12162c61b858d185612046084be1807a3492402c805060a2f8260fc0f50cfa4c7a60ec1390d7646ea5f0cc1d0b12162c5f08c1a983b163426e846f1817375c56b84a51bf12b5e2c4858d236638a466084b51c2120162c58589100a306c2bc8c36900b162c2c4858d100a46cc6fc8ad709022f862b68c1095af162c2c68ad6900b163460e836b0b16201456bc56f181520163e8858b0472090433b869d11e622042b8856f0ae6307c5f08ad7079a087a3ffc8050ffd30762c585890b1a30cc60e8c45090237e426d91b31c52330470884b508de375a753d2030d393a8e3ad934926012f862c5858924822f842b68bd69d2b1134225800f0b464522725c88f1006392c9f54e558292140a631ccc118c632b26e4c58b0b12372271ac1a723f5377636591f89b93052427e4db18b164f749174cc9882246e2631cdb11c6a37742e2841b111e221c41c87eb1b921c8c72a8c9518c6332464c8e67867a0a1272acddd1c6a171420d88870fd63724391888f1006162c72a85449c97221c3f5888f100622143f385e918ee015430892bf00f932d67258cb49cab162c2c681a703a231649f5807f196a014c725d221193938d601e8c989b6336c4714c5890b1a384e31f849a9bbb162c2c6845508ba115c62c8cb51ba3018c2264dc98b8a162c2c69371196a488464e85eb0c26115422e844d00c631626d8c4a5096632e2576caed0ae22ba26d2c76b03f60f0a6cdc06d241d362e3ec91849b0b0e3c1b34d81826e1af419a816f23860c6a6bec12d09c535de96f86109abf05348f54d5580b60a4a678c0a7095a502a676c2d11ccd33a66748333066a38ca674ce35067a392a672c59d09f1338636086c5074d31ee19388b38b660b3242cc8b310b131ae27b800708792256320889498b70fd41e84b6189ce2d825c4c7610ac52d862b1854f095a304a4cdc54f18252666320866c92c3190433448b585ce4c8244ad3d10c2110863588668862718fc24f40cb8c96128203ac0470086012400980110826177c2ee84210bb201d4065850f06263a7c8cc82d71c610c4e00880130052032c28788951e7e143c2df8ed10b4a04e41698ef31e360b341cf83ab06263bfa44ac011002600a4065850f091204e42d28409112a40bc16a8fdd20160b34165839f07560b741738fed1f9a09e436285eb00a60a4c420883f10021fcc42b80c90636058c03d48958022004c065850f0b4a16fc16b81390052004416890e5210e0b341cf83ab21560c4e362833106260c6a065c0cb18b5028e204813f01461f92218c54b0ca21f743e040cb8862032a2d0c1d7038e092a218c5a10861195616b8f568ca3152c38985428b4316842838fbc8b430b5c2838f568863169475b8ea11d721954417913b112901d62d285bf0b4600a40098011001e102421880750196168475b8ea11d7209cc35d8655105e1f9c45588b51d6218c446985e91d5e114428c8650916b128424f854d097213cc63b851908a23aba44ac2d31d4a0b2c16e82e71d4620562f58053052519562d393c91d563a9c16986551d4916862d385a50b7e168c20485a11f7a3d5435d8273102a3eac22d805517e222543fd80d100f922562f487e711a631dc24184b9093e3eba40ac4510a32225440a8f7c912b1aec0a093ad279120561688f991eda19561d583268b4316942df85a305ae3d5c35d85a11e9a113c22885ed097214647a78433113e22c4328c54f09e5168635d84090bd2116c4cc8bf1095e3d3c250849f0a9a12e463b8895112623a445888d509e6195428c86e50e46150227ac3cb064d10ce05386310b41032e7218e3305ae386203ac5a70b4a16fc2d1802900260044007813909ea1aec03a80cb1cb2386c7278433115623d432883351c960c9c1d582d51c91194672c86bb1231)) (q (ReplayFast.packedGroup 6 0x1fbc630400b9b92000c2c58dcf1bbe374c2e186bb0a0e1dcc39187291b3a074c2a4847b104a002c3d08d148017153c2038cf1113e1fd4458882b001613e2412c58b0b1a17ac2f487ff9a7e48846e547a1989a18d400187250e4e18dc3d088ed0c62165401a84550a0e1aec2e18c790fde22b43f5869b0c211fbe31a863711b6233422a854f095a029c27c80070b1e015e102810f00ae03523b9cddf1b92374c28386bb0006170c62687ef0ffe35fc68a82730ee6165431c8d61104a237c47b48258dca1bac3b783391b6a36741d58c5a8ee7141c2a786bb0b86101c678889f0fea23a4458882b0dca13cc27c85e50bce17a43b98777031e4a323ffc5070d7602bc45588f50dd60ccc68a47ef9bbe37246e985070a9e000c05387a90f6e11543ff874f104a372c22d8c79055634fc13a805b113a35fc3f780351a29227602081d3018e08e4120814702f2087c44e8391064122761d58d6105a23452412cdc91ba6029c2c5858d2442112c2268d3f0b5e0134031827518f200ac3f78d7f0722023a3f7c407015e05043f747ff8b1230ea2aac5550aa646d2242c58b0b1a354c9108df283cf1ea43db846f188a485c055c1d30e9d02a600181e7247202ac3d887ff104a377401b85c5095a13bc642845d0836222405484851c1120962828b608fff12b46ee80c70f6208e412085891ba6153c5b0857b0afa308c56c821f0f12376c16b8d1489df162c0e8847b0a8512162ed8d2105a236f46b48789133110e63208666886f1f4492240ab9bba37d46e785c5006e14148c28885115602ac6fe85db087250446c386cd086e1bf221ccddd1bea14146fe85db0ae210dc68e8b7f0dfa1be43668d8706561d1c6d144378f1236ea054c89d015110d617382a283cf3774063823904821624675821b19de153c0f38ae90a0a338c13bc829174231120f3cceb1bba33bc3d8857d16c102be2a79410815b051c19340ab85ae3472054c63119e20b5c690409f8b1216348d940578ffe01f2001cdd7104a3774702850500ae2f8400140578ba63492001c8251bba381400181a700ae04cc09c814119e63634366832702fe01146608d2505a237046b640579816107444284351bd620942c58ddd1c0a10242c4858d00ae30b44d48c3701e210dc3f2809f015a02bc619409f8b12162c61b8003031a1634616825b18aa209c45491c70f3212fc2428c1280af302c20e8885086a37ac02b8003104a162c0d385450e8e36ac6ee8e050a9e22ac4128ddd1c0a37e48008d6d04ee027c27b86b90d8a36342c585710ae630e457392b116ee0c9c0a38a82813f1024277809e80af470c00188250b16069c2a287471b56015c67981b308f6322202bc8251bba38142c6858b185613bc001818d134a302c20e8885086a37ac12d840918aa16240ab80a900ae015421c81b711a6207431687f70aae126c6fc40a982ae000c2c6858b185606344d28c0b083a221412d88251bba38142048c550fca079c61781b7103a1fdc05580a9186730cc6fc4c2f8b1a162c615800304b6302c62a93f101d2471c3e887d5185e0c0c5e9448d80b617bc21d443588ca470a04fc5890b1a10dc21a87e511a6027c246862d094637e28e1c003034e45fe2c585429817000c0d3858b08aa150a412c82522fe302a412c8251baf375c8bfc003034e3112757c58d08de04ac26e47ef91621fba622c58b1889385626e8d4d860a136a3f6c7ed113a10ca622c46f0a85209670a8c4517c22092619d0011ad922be9088730904b000c0d391991c2a209435d83a90b9e107c44588e90dca153c3bc8eaf1bf120961d48e150b9e107c44588e9111e162c2c48e05082246e46c6917f0d7a206c2e783352842229a240c8b910490ea62c48c12800730cc6fc84810c6235346eb84a7238638142a7850500060ea470a86bb09f200240028495113622321d4c3a91a49000e2538631115e22c444e888b092a000c44643a9875233cc6a68dd7238638142828c331bf2153c24084a70c6200f44468885112222ac24a9411016236346b686cd028e0c9c6e0c3ab1b810ea66a68dd7238638142828c331bf2153c24084a70c620ea401d8139111a221444788911156206c24a941109f205ac0b780b11b1a1ae40ff8d6d1b820eac1e783231a4a0e2c19b8daaa38712046198df91a9a375c253858b0b1210448dc8d8d1b9233cc01d8513026e2234447881b02de0cc4692514780c646fa622c5170a1631146794d4d885638146a68e150902193c6198df90f621ea42c4878b0a0e38462a78779187910ae2c5858909fa47e4009842a9a9b177c1d4875724722e86900874708de485a3f8c7f1111512062c585891742381420891b91b9213f48fc8ddd1b1a33cc0098133003616bc2d38e15066a46fc6f58515186637e4240858d228e375c2e784a5241610bc6044ba1a38638547088c331bf216242a78507174217746a651c39c22176c6198df90a9e2e84284850519e648e46eb4ba1974233046198df90b1248f46a6cc13094a375a5d0ce11186637e41d482470b161edc2c4858d2386176c25692031bae00dc6ee8e050a9e483c2828cf303a607446d58c89245211646f592211a9a0d9c8968ba1068a3632914cddd1c0a162420c8bfd110a14fc455931728223632901c5db1866480c6fc520f818e08e4120858902ae081c10d854f0a122ba2901c4ad018e) (q (ReplayFast.packedGroup 6 0x106a415c589274633ac20385c704e61544442888711a61fac31c8cd50b8e154444a46338c72335405b82cd050a0ccc4568cd88523002c64a88b10006002c64a829100b23abc6714291999a09cc319829119f6226c00185510b8e101c41588190f2e338c01e84a708351e5e0058eaf19290a460058c9500060a4402c88a90bbe338a148c633000633342e382730aa2002c64a87970b4a177c6718403007a22f467584a708362214447913b11a620e41698cd519be220c6688285016e0b3416582dd075633641878290917b16242c680b9094518ce318863319d6400466a48a988aa01648b28ce28f2f1e5c666800b192a000c454923d19c522a645488b1813e33aa456c3ab19bd22a613985c70aa2102401e84a70836221446986b9110e1fac8ec87230df5227e09584e09137162c2c486bb0d7a33bc6648cd891270c941e2481d86f24b540dc4805a47232c2392c6b10cd5002e0058e290e491e5e6ee8cee8e4b1e5c392800b20020b5468247efa5be47623cbc7251a51167e2c5858d0bd617a42cf4759803e05e202cc05908ae339a392c00b0e4a40043ac4773860e0a9417c475985ae0b446b847259c52002a31bc14702f118d622e88fe839f073c0be459f9bde48846a7459d88ba4f6a2aac5eb0c21154e2e385c51a29147e32082cc885717ac2f483a99a02488468c42798b16079e23d81d90a9102a62c5858d2786113202cc58b0b1a115422e844d00c63172005c0030152002c67581e719f6338c06382390482086c02c8cfb19c6144425683a880b3154428885c3006e461444588e9110a1f9c2038c470b1616242a7855319de10448dc8cd904f21af421587250e4e234c31a848b11b622f42aa851f0a42115c02c843a8aab162c2c6857315c515462c5858d0bd617a4668922119cd10ae35e86eb066633320f3c4ad0b1616242c6842b19de153c23781e719ce306c606842f17e5079e2c5858d1d2904ee3f4889318ed02ae3d4858b0f6e485c0558542801702a40f3800a80af074c8fd400b8152000c6e4800b0806171401b84b300ae04ec6fa8e010a0a1aec20f8885040a234c1398d1c840b162c2c685eb0bd235149108de2827712cc01b80030b8a100c6e4858b0b1a029c2cf8c531c1a1674288845d122204ec442888f110e1f9c89d88911006201c3f58495092608142a985511bce48846a485eb00a6336c14993570c261844382867903161c9c2aa45518bd2015425d85508b3f12cc01b850519e2226c20f459d800617146e4858b1c1a321428881d10eee107c6f388870fd611ec2a482038e464dc202bc0a9001612cc01b80030b8a100c6e4859500ae37d470680a70c6218d431b85111c12107c442888f1116201c4748203190a1ddc6f384570b3a016c3cb8d488b3b37243bb8de70fce37d40538e0d0b3e16743f288cf026622a2101c4b3006e1714288841f110e1fac4478803110a1f9c6e48c530b1a1174101810b0d62138c2328de700aa154621e861300fe1c9439393cd2699080e2598511027600dc2e2841f111e201c102845d110e1fac62980d5040622ec9f887250e4e01448da413b88ba171402787ee80af1674054800b096600dc00185c50a0a107c442888f0fce22ac403805718a238043b98c8108ba154427c8009000e04ec09f87590cf608143d087ef821a4fc23d0d2ed097d08162598037040a043c06a47598b12163463b87ef17f5154622e8c51096600dc2e28505083e221c3f5888522761f9c2ca858b0b1a1d642a887a118ee378c9108d4500a6336c14993570c264fc430887050cf2062c393810d021e46d23d0cc510f411fbe2328de28f4319ec3ac84b3006e1714282841f111623a42ce85710dca1c9439388d711b623143d082250b1d1dce05480571c02002c259803700061714282841f111623a42ce858b03a21dcc2b887ef0dc91e8643a84be8f2f11ec0e887a90b161edc2a482ab0e9d1dde2c5858d10091dce0e88071096600dc2e28505083e222c474888f100e221445585890b1a13cc27c80090266063c44f8a8104b606dc23d881d103e2fec45b88c908ae163c3cb852280af02a400584b3006e000c2e28505083e2214455913b0b3a165406387a90b1608e412087b7014e18e42a780af09e613e400381330ee635d46ca8d2d00ae324402081d108f615243a782ab02f2354c10f829507560d0c1904057910e1fac4478839100612cc01b85c508ba22ec461861100ae01fc3e5837d1b3d1dce2ce80a90016141425980370006171420f88851156153c27c84f30266001c44880a7092202bc31c88870fd6222c474888f100e18b42ca8773115222b437583390f4222ec6368c7518d21ddc1d5801105991e8600187a90f6e16240e987a10e9e31c422e8c02915b171420f888f10061ca445681a703a64fe463848ad8e5216249aa8a789153029c44fc58b00e201040e887ef0eef1b943bb817903fe035444ec0ef24fd1dce2ce80a90016141425980370006171420f88851156153c27c813f09e6063c0998891014e124444588e9111e201c3b9804103a22274372877702f207fc06a80ef04be163c4628c490fed22760e8858b0fdf1c8c23d85488ee702a400585050006153c2c4877318c211745fe47738152002c28284b3006e000c2e2841f110a22ac44387eb0b2a11543b986128f4314fc61d477380061c9c392859d1892) (ReplayFast.packedGroup 6 0x17a42f5816f048e162c3db858d0c0a266c40284850c120164215832b102e48841b38a85a25a34ca304c5e90bd6266c0388157240206cc2f485eb100a121413c882508ba00c42c885891bba06c42868139083a2a14447881b0ae605aa13cc5e90bd6178c304827913362014242881716c3055c13b481782de17a42f58605001601644d4842b0656360c8c78db8900b05bc19c842a84f3181413c805908de015c05542798bc618240b785e90bd609e424287470bbe1bec3668d83066210aa13cc16f067a10aa0b7c5e90bd6178c13c88250c12350c152816e8c13162c2c68461089509e62f485eb102e09e428b850d100a121213cc817007616440b785e90bd61824242874704f210744478839050a10aa13cc5e90bd605bc22e827915c5182640b803b0c1210aa573c58b0b1a313c9108c4a8c13164430448178bd217ac0b785910c0a01642158dc900ae00f40d884850a1618269d785910b2e182464d48059bba06c235fc2ab1a850e1e6dc92211a75094e472865e8357360c9108d3282df17ac2f4899b0b22094c523816f15c606ac0ab920103620e1c6228824870f04e428686be8363162c2c68d492442379a0d5c1ab0bd617a44cd816f15c6094c2c887b10f5218140058059135210ac4028147225a011401781a7068606041428217106a21a41c287230df20a443c841ab8bd617a44cd816f15c6094c52385910bc6181424281ab001601644d4842b100a00bc0d380ab050a2b9c41b88350b3e200447492db16ee302c412850b1bcd06ae3d487b70c0a1d3c0b7858b02ae48042a2416f82de094c2f48b610aa217ac4cd86051806209452385e90eee379c5f083870272313c2f385910b2e16642cd917f08aa10749058885111e06c40d588ab103613e427b81710a46078445f882701e216345b9416f84a6291c2f487771bce2d842a88be1070e04e42c8858d0c0a069c0b788171116300c412841d08aa303604a84dc981716442cb8d66980711dc3d487b710521d3c90b4be18bd217ac286850f104a20a42424b6183a22012129cb610aa2094c1c3c0390855094e2158b610aa217ac2f4899b0b22178c2c5858d050a20dc400825324421ddc63281b316ed094e2f585e91336164414288310fd620d4434883710021acc417885316c22f842a885970b16313c6c1813706360c641a38c0315c606cc0b491fb0a86077c39184550c2e0e1c0418db70fa6094c07582bf07e5300e2f585e917f70a9c6a14be18aa21edc2f487a90c0a069c90087771b06026c215937f242e1d3c6ee88291bce14344124b61848e1edc1b285eb0bd216442f1860502ae002c21589a9100a069c0e88ae3005e0a1441b880116ee350c5f08bfb08ba2d825fdc58d00fe020c026810b05460bfc2714be18bd617a42f1860502ae10ac0d381d115c600bc5bb800b13521154041810b1b722e8610b80e096ef162c2c6844b237e1154026807e95c7162c2c68c7d24423192402c5eb0bd218140ab842b001626a42c58ae30a861154402859f15ce00f4017882508c234e463e4ae788aa1644142883710322b9c5b0ceaf10492b9e2c885890b1a106c25391b304092b8e30287a90b161edc3a78544950701640a3800b13520ce44cd8a81054a350a540c58b0b1a48848c68d3a9337162c2c68da1244234da416c58927460164540899b052220b432080b705960bf4541482d800612145718003090a170c6808d451a8634cc6978273080e1af431c882d10724f243bb8c6495c7170c2c5858d244234646f18d831aca09cc20386bd0c7220b441c93c9055631f2540c99b0522016400580030b12178c2cd85990bd617a4215848513524e8c1028a811a8634cc8df804d0032018c632802f279220bc41b880100fa042c5418d2f01621f940a08dc91a912a0e02287b1048219041669163042e0f02540c0030b16163491088db0bd21ec412083c51b72085c8a149a98b16163465a499b80b2074c4cd49a5a2761fea4cdc059028e002c4cd8c63265232c24cdc147133301140bf48f7807a4eba47ac0530c2620ec149442b8b16163421548df816e0b2a46dc641110521566e480571b4e0cac6c4918f1b790a4600582910c67226c31940578e8e015a415c8031131201602c800b1056226c402482b90561c8c00580030b12318c9d1885491631414252899a90ab00f42e38285106e20c440c87eb0836184c2528204905720ac42a48a988ca150242ac8a900b2000c91c85c71b92091c3db88251ba634fc02b83671b3a44b46bf86c502820d1418c885510ae20f441a829500020a12456c02f00a64d6a454c58d0b1648844158059001622a41488cb0915348e46e5800323f6074463c802f104a171c2c68285106e20c440087eb0c221a4c270812723f6462c63c482b8006171c02c8dc90016162401e8c63050a4e8c41b88190836107428284a51be918ce6318cb0852348e402cc00b00063254666829119ee01644158632912b176c37d482b8b8e016496d8ce3007a225444387eb0bb6154441586b923b21c8c8ea8cde91371634358889e912b16249d1889519d5016622a805919c61e5e2ee91648c6733ec44d8589001632541488cf7274633ac2038003199a171c13985510f2e338c01e88a90b4a169c456841d110a223c46988390c6522b628591f919dd22a6666803d19f6226c2c493a319d6171c4158895894a))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc17382c68357115c2e281ab11ee080c01884ef18c1080e22b85c5009e1074447888710061fac309872323f613bc0d393eb18c106ae22b85c5009e06ac68684b1082e223c44388030fd6184c1be84ef18c200c49f541ab808a193c22b85c5009e1ec43d4803d083a223c44388030fd6184c169872323f61be40d381d10f224fac2cd8c68813f02a4202804f048e1edc30282030016016464e8d011b9209cc2e38d49040a027c13b805706ce44b469986c5070e34fc0d58291050a353c41785e711a50e1e302820300b237246a4809f070e09de2838d52813f181410180590016327468082051b9235242e380a9091e354c13b86bb034e027c69f8457035636c204fcd531b9235243d887a90b12027c96d8d451a9e1e2c708448f8c0a080c02c800b193a340410285c70152123c69f845703564eba247c605040601641c3c05726e509de302820300b2002c64e8d01040a171c0548d5304ee34dc39493e31a7e300c159427783a62932102c045040a354c19983391a6634ec69b8147042e4502102c2470f6e015c69b836706562a12101c0a90156081413b8d3f0b8a115c0d5841d111e200c1c38d530406482c68083371a6e06c42cc4203815602a413b8d3f08ae06ac2e2841d110e1fac0d3820323f50e1e05580a904ee34fc22b81ab0b8a107444588e9070e352410286bb091e15422ccd3eb18c9154690586eb034e4662247c33d1a0112161d583d68753153c6728cf084ef055c13b87a90b161edc3028c4508de15041cd874e870f0e1c1d4846f1a7d0ea61c384550b16162420891b91a66081405585c5035637748fc8d530d720cd491793df24150e1e05580a9070e34fc2e281ab08ae0e1c69f858b0b1210448dc8d330a8237748fc87231aa61ae419a922e870f162c2c491f909fa169c13cc013229108162c58589027204dc6a48cc91a6506ae01e8d00815702ac0d585131bba14246e941e78a8a026c2a041b18b161d1c0f341ab835600e405580a9009e162c2c4858d040a34fc6ef833d0a1e374c27e91f90266007c35c85b30946373c0d88c790556377c3d487b70c0a1d3c9e78d9c840b06ac01c85c70156055c054804f0b1616242c68517241210448dc84fd23f23654099801f0d7216cc19884a31c024f8c39185450a8206c404d8c908363171c139840500aa0a1441787e70fca234c2478c76835702ac0d58d150a2e34b20d5c1ab1bba34820d5c0ab0a1a3452055c0ab0b4e47e42ef81aa8157055c0558277035714542848e0c8157162c2c493bd09f902a6054858b0b1a0ea2054c60504f201640548dc9036102a63028279001626a42cc8ae3005e171c139804f0812179424286bb0152350c05588d3105e0a149e48a83035502ae31688bd040a378a054c5e5090a1aec20482790156181402c800b1352171c139859915c6013c2c585890b1a48842cf93a31a8a02a4469862d0c7234bc05b82cd070e20dc40c891123c21542304c3cb0f1d0e1e2cc8ae3279206ac1d58386815302ac302800b13521664571802f0b8e20bc442828512220ce42a8899b0bba20b422a80a88bcf18b431888bd1a89179613c8605001626a402c858b0b1a0a442cf92211bde0e1c16982171aca04ac903459f8c0a09e402c800b135201146a782d31a5e0e1c2cdc12b042e458a2a8c58b0b1a1ffa055c60500b2162c2c68dc9036202ac91085510a0a372a2a8c60500b237240d892390a0e1212055c60500b237240d88d430aa212142858d3f08c202aa2a8c60500b237240d8800b135201142a885051a7d15466a185df227d09e613c85510a1206c22a8c58b0b12377427e91f9090a004c00d85af0a2e46fc6e5923f22aa26a416b8dee84f315442cc8ae30b364e9c13c82a51335154609c81370aa206c436b81aa84f3350c206859915c600bc2e3828510621fac41a88e9106e20642c593a726f6266c0d3859f08aa15243918747090a09e4375459f809e162c20e86131a7e1c8c23085488b370cf419b8331090a266c0d586cd0e8e0e1c8ea82a51a9e350c16b82d3135234bc05b83ab059a0c9c2d6801b237d0e1e2c5858d070d16663bb8bfa8aaf4f1414245518b16162409981390a0606c2240c7890ccd10ae10b926a84f3162c2c486bb0d7a06c48dc81aa840b18e44418d6483c300e4733416f8a1a474a0acc21702f9013e2f185eb0bd2013c571914702b205bc40b899a82df451c35f41598bd617a40278ae302de350c21583370556266a027c16f0bd217ac302860909021214027800b00b226a421581d3008a0ccc0d5814702f2085c5408db8809f17a42f58481090a09e4412845d006205bc57385e70b22165c28b8335083a221444788ab1036200c0d58a470362013c09c81e0809f17ac2f48481090a05bc19a81ab148e06c413c882508ba00c42c88517083a2214455859702b213e40d785e90bd609e44128481090a05bc28b8159009e2b9c0d485e70b2e11740188591083a221445583350356291c0d884f70a4622fc41388b9110e1fac2f285570ab2081446c8e290e4e167c34b86168357162c2c681aa809f11740188591083a22142cc859b009e1f9407493f0890317a42f5860900ae15443a38279104a11740188ae70bce16442cb858b1bba15140d881a70a1a04e420e8885111e22ac40d880303c313dc27c816b03c2020c03f825100a2013c24085228c13) (ReplayFast.packedGroup 6 0xcc473943d787ae15a2680c3331df92fde53a8bb906fe2fda67dc9f106e2279a67bca6f06fa2faa679c3351e8533be80e8f4d066a3f92644c0b5191133ae80a8ecf0952408a673cc150cb23062672c7cd115d338e32c8bd099bf196432d8bf899b307ec1e24c5998b2408c2529014920f46dc04141bb8e0a241c0dd4cd580a6315241dc5eb102a20ec3084cd199d2396a660cc6517b532d67498e9d08ae3a3a1ebc1fb03e20f5a656c06b0a5e1142650c3ad064d327612d870503161f342c788c9103e2184481882d03720cd43974c9b8ff601f264ac16313fd0d060b186e1068132463e68c8d84b6163a644c20f01b531860228c60990b210444b91949877004461d4c8380aa4fc2640c02d1ca131f61d882cc98eb058c0dc4c6d8372089c1044c6584c23192634c45b08ba439a632c7d524a24902631d1e500f9318610b942d02f122be457858e98bb0a5c1b34911852e244262dc7050e61316625884ab201d3156018807d18a746dc47f4c51a422163a627c1ef0781313640c863485eb0bd43484c4b9e26129c7884c499892403c2578ec4989312d42538ec8988f12a478c4c45816e037a61dc019013930e687d910509523cfa61bc35302960c92619c03108ba30be0298815134a01f2616c265043130ae26291aa9837018c227431b8d7a04dc18d4c0b9aee106a601c13704092fee05f82ca97c30bd41644b778806454a5b0cddd1abd06f612d81bc96b7190c5ad4289890e0a220b7c03b02dd0c56199831495cf172c8f44ae38b8a4f8a542c069256506ee12b81ba95070974936438780720e1a240c5db0901027e284809e815717140554a8188f635f24d4c3e71b15266e01b9184922b03d495548bf8ba622fa393c19f0e4d24460cb8d84869300f41a4490988062452480c403122123662c49130917f00f420d48bd84fe09f41e883d903de0f1231ac5c50c6921568a881808be701040e8817e8be317c42f987c0905b1c141a6482583e2159a40dc3370676396a40bc06b0899201611d823304351ffe2fc844e8eef019c1254727853a0d9a25ec0ef09791bde0bf821a8d8304dc0d546bf8d7e0ccc1988fac8d7f3ddc19e909e8bcf179c854833d1ef5179e19983311f750a261448cae8bcb1b44193459f8b1a03f4125459b84b206e2206c27b081a18048d64599896212ac86545598ab216645a9815f14d516660b38161149115665158aa702c62b022a8c6870b79146e32c87c50d3513be05b82cc891f1e9c3d7878a882f162497542ab84ce100213bc7cd2681081635e831884071f3412d92bb269906a619e83351a1102ae22b9232813f04e4701405982724df202bc60500ae06a402c8ddb052206a402b80591bb6176c68a85c71bba374c0558139013e32c46da8789040e06ac19b83311b3a35fc3a381b18d9a1bda0d5c0392849027e02b81a900b2226c6ed405980ae06a468a85c71bba374c04f80a9080a013c02c813904e60b5c1698cb11ac236d405b82e711060b1c316839f075635fc362833119050166302800b00b232c409582d31ac236d410b920683532d842ef8605248601620b5c53f0df5015e0b58057035618140d4800b195906a605484570b8a02ac01d841d111e20e41c38d1082d7015c0d58605040a06c413b8057040606ac05484570b8a013c055803b027210744478887103620e43f583870c2606a40b5427789de0162102c0a90b8a18140188205001601641488c99198a47a4142832b05a6329465083ab1fad081601880a908ae171405593f5276106c605484570b8a181462c8c61001600cc1c380ab258105ae0b5837d02e106a61038c9880af06ac05484570b8a013c30281a9007a015c654800b015610744438d990fd60b5c16886111b5e356c34981af8bb619042404057835200f40d580a908ae171404f86050e8e015c02c80ab083a223c41c8285066206bc0d882d7055631d463692f7191906c61558c58835f06a401e85c50152115c302805700b202ac0d741a9835606a464c41af883a223c44388030fd608120d4cd0d0152115c02785c50c0a002c01980ab083a221c3f586130c221f2c4478803110a22ac3f3820302721b6462481b118c2015463b93eb087a4fc433b81a9035e146c9a080ef1202242441388d70ab21b0427c4205809e184c3918e3527d5080e0d58ddd013e32f41028605001600cc05484570b8a02ac20e888f107200cc20b41ab8152115c2e28ddd0356080c055803b083a223c41c8277082f34841c3c337050909de0d5809f1bba08161528da6840717142c5860500b20a446e48e091a4200f442a828527c647a43918c8503a215120d5c0a90c0a06ac10280590522015c6948daf04060cac6c8918f1b8908160d5803b0152115c2e280ab083a221c3f5888f1072221445580c7013e013c30986110e461a4c3e58387040a09dc68883371c9636641558c74870f02a422b804f0b8a00ec055841d110e1fac30986110f96223c41c809f1a520a1419b8e4b1b5e0aac64642778bb647543c485b30ccd08162c493a302720a1468e8d110a9e4e2c8ea420388ae17142c5860500b20a44694803d050a4f8c41b8723100215140d381d127d632320d5c1ab054a027a0d5c0a908ae171404f858d0c0a14140d580590076107444788031072080c686812b09ba11ec9d88c6084070a1419b833105a635e46ad8d990756)) (q (ReplayFast.packedGroup 6 0x430e2e990c2a37f193c8df4c478e3e311a260c67d09812f863228be0a51b00bc46152838ec2496a699c71f1a6530ae3218c2aa4ff0f2c98d526d9e163c1422b8f02a36f46dc6af47ff89921ffa83ac2d71fa106de12d81b69fab392483a4eed9dda0b5c16a8fd49ddb3bb41698ec49c5f40ac7178f3a9c93392476182d31dd5392616b8e48a4af018c3ff5251a00e3c5c1689072a48f2b042b98bd8885317742144bbd8ae62ef2922c7af0f6a14dc11d85669183230444446958ba600f434a5109a21214347dd5003a0063b0a901d24524063d5a922c50b0a2e3d42835d06b1fa545068a083f085eb17ec17a506b9fa20b547604fd39ff63c34168906a9c930b547e94e1f9c3e0b5416b8e48a48717e42648690a47f450492b4e959d2a36f291bc511083d48ce71384571c5943fe22e845921fd45069239140a46302c49e0522f9fba3f542858fd8a0073ffc2549002a447488c18952298346151290dc5dd1b79485e0c9921aa41f173c816520b9f063e3c2858f88a413171c88650c38b9617148154e998b8e17342e990f69d1f3a3c28b850d21853a3e85e850f216d3a2e7458e3b1c7e142c7224e8b9d16145c2868e989d173a3c2878e8aa407143481452018d7a1bb28fcc6bb0dd947a68088f4b0a1e405a842c54b0a82066429b4e1f9c3e0b4c70d4e2f85a24212676ce2f19da39628c9c0532325475602985cd232700bc8c98284a3a7133c072490791fe00c448351258dae44928e3c0391c75470e2e68284a37f172c8de51b9a0c20b4c7f851b78fa23a9a8dac86b24c5466623c82b2a32f15cc609519583b606642a04ab7a18a0b5c7fc482186ee2082514ca29156d462e3e8918aa31f3c5c16b9006a0eb3c6483a82d1201113f60a684fc94530dfc514518b8cb649128c2c2b715ad45fe6af860d1d4d34163de87bb1a0945ee2e98cd494b30dd41bf8a58a2ab1164793515384f60aca8a3c25b086d450e2f592a29bbb48646ee91f0a2831f4c34d4ab7956e0dcc5194c518f9a314413b50ed899a042248bc23b048603140c948738c86131424d43df87be1c141b8830b122e219c439882d044e0e9a5a2cb45095a12dc25990eca27f461c4a8486380b60a52426c84d10c520ae66885e70d7e35fc4154b9596ba0dc45ca50899f0242241988feea26309842c74f778f7a1eec7bb9231054522be3e68703115d44960a9850095ef0dec1ba8af6961b0db45864cfba24a33ec5025125a24a0dec1ba89e2a24b4c645b749f7832e3dda4e2c03f013926ee4e289bb06fe0ddc4f849c5940a27141b989f69bdf11240374c6d849e057c6364445888a01ba674cdef19d134fe22b93fe945328ac1ba8a2899431ef43dd87b506d2092c65087bd0f76052c69f43f18fa60fc2865c5731795408e37d878aa03b17e4229501989523e92800cf55066a3faa7f2c6cd06493dee1998f7c81f303e40374f7780d23822577c5810ade2bba7a6c26104aa096c5154bfd8ae615f45fe4cf799ee2d62789c5f908953bf607c819f00dd3a562d18e949d47007400c800f053a44cc0374e9da1623e0419a9088972f0dec5cb4e958b4a1a42749c5cb18a938263de87af0f761e9c7044e67816a02cc1254e5b808e036a725c7bd0f7637d46ca917a9c6b053c1d683209c2319141654e0d817e092a704d1f7054538162dd850081c701143ac80e29c072a9c3708ac09c0309f413f899119b225da6fcc019089d37d632282c89be70df46e04def82be058c55a4deb8cb2196c5b843a584aa077c6af91970749379e1ec83c09bc709fc1b4442f885e163c98184c09bbf16bc2d986909043062c382882097f70de45b743bf877e2fec1e04ddd83ee0b2a6ebc4650a6d374e31d86669b9709ec13f83629b8b191446f4dbd8c7619a22a8c68b0aa106de91b81b6988f068c6de89508047436c62390d0802f005c01180e29b83058c37088209b7b1b5c1b44dbb853201ba6dcc36d18c9316e3068c5a9b6f01140bd4db584fe104436b85bc98b70dd462d4db1a03211648094daf8d961bea6d5c00f0545369e0f885009b4707c410d4da18212092a6cfc255139936661e5878c9b2b02ec165456ba3d615aa6c8cc290dc22dc26c6c16302c22a4a6c5cd8b165e1b8e3718b6e9b171b7c36e8afe8f37240c47c86df0f352086410872e9b130eac1644d878f9a163a6c2c01f003604226c1c1a306d135fe2f386bf08b633426bec1910a4135e66be8d79155935f60af816116f535e60b18aea9aef0f847514cef871a1d3a674caa302c22cf22f3c5e719de35dc816482b80aa2d24415807c99a333a4668479b8ef61e6c3974d77866a0cf47f44d7587920c9a6b8cc851a2135b61bf8373174935a6132859e8def007c0f686f69acf1ff43f44d658ad2158c0fa91ea908f1f344234d618e06148a423c25b108d357e3e8858e99df179c7a946bf8d7e33ba423c8472689356e22e845b2019355622e8e5e80f74d6403d4d53807a107a6a7c05518c64ffa6a4c3b50495351638283770e61350e97381b89a7f053c1254d3ba24a3c3478184a71e0d2236253888c9a7307ec0f985009a6f237489d8d109a67068c1b34d2f80360272694c02f006a38ba088c7cd0221349674d90f708b243f268cc7af0f4e0f2c3c8411184be163c89a81109a2317bc6aa4d0da2063cec25490f69a13053c6504d05829a1402674cce91c8a) (q (ReplayFast.packedGroup 6 0x4529cec6250e9d4d669ce93588823099c1e691ec881f103c2088b88a8a319dc21b494b8b0615ec4a544ed91962034961418f831e13b4290544f901a232c97d544d847608cc10e52f983e24be2205c40b081e2d144ce527ba58649ec56b4795820e1e52a25c2fb05954d169a283f2a8930bfc16554479f56461c0a78182a88b1b4c27d4ceb84c64cd2624cc4919d5368e1318da2a887176c33454419f32402419e90e48ab71f042ad9404a87f065c1c583670bfa1c7c9c8543d8ade16042bc8ae8a87712d42548dfaa5ef17f43899390892712e424952578d06495a730ce6125ed50e631d863d0f8136867338da09a930d646a454359af228c40b38a5294bb2974a1a837306de2d6274cce99218640542e09012a86f1bc437985bca86b294c1b68a6e94bb2d0c52e8379172150ce16582c70c920f02a16c03b0835509e2e285eb181529ae34d8a6a91ef174c47b4075a29601d42115303a6064beaa12c64109dd361e12f8d86914b1c0c0c6867701de12fc4528520a8431af419783189b071c7c6c147ef88ba1fbc31a52f7a5ee405aa0bc26b25d54d2e185930126964bd2a08c601054a45d4151540da3ca184aa05cc7722ba2052a04c4c32229192e061864b059550169ad8500a7f702f4263849c90cb17b42619149001e0044432844ea7f3130c22753bd897231da9cec333067a3dca9accf9b066242526b0c7151ac1033e12880cf253545061b99140a57b1f7c9de513fa27e45d291ac5a50b661bf2698c51113350a3642982750d7a04dc46987e5051a081238bc58b0e2d209e36883288ccb169c332422583461c7c14b836883031aec09c8d30823345440bf8181038648d2089c113044a04621f0c3e10316209a34dc69b145e160453b4d2d88ca134a666c763239506a666681a91a5947262d185af0df91a6e17d8a77147a1a6c54583010606270c54380d10f8a097c95e438d8fbe0e3234dc69b0602270a34dc3030d3523ae0f89283043a4e7410f469b879a099c8f68a870d360e5c544469b8f960bec51e867926b2472442488eb0d36196c53b5359856a0adc9588a649c1b0b1c05d8e0c9d4f1f4475392faa50f1f44957520b84a24a1a747ce8f241536469ac86dd1b214fd68928950931326244c28026a7e34fc45fd8a7ca7e30dec1bf8a4aa5ab096496a538b82824e2a9f1c63f09414f7e5348b8d06de2d429edc61d0c4616f2144c289192d4f662db85ab0cd938160a88e0525714bde730909b06623e9a907c5c5241d41f632d865d18813bb62d685a50c55376613e92f69b671c541b24d13a572086267fceed20fa40541688f2299af335c1494caf995e344c1454caf87ce0f946898db319fe32ba689cd13018e0b5ca028d351bb14f4e89d828ea7a304944e2537595aa160c60c43198bd60d1430988dd2276214c14a8007063147e62c6889ea347175432086ad0cd124162e8937523f121e62ea86ad0ccd1e6e3e4837b120a21ec3cd8878a14b04e428786bb09f13de68528f7f0a163de2852c5170a1a42921f8d2fb23460fc29e6c3c923e14f2e1f5868d0f8107e62fa844a83eb07e40fa53c988c24ee29e2c5db0cc90e361c682aa89331d942de84990ad14f0e36486cb10494f060fd876b07814ef61cc826b08014ee62ef8422a75f103c2ed93ae88c7118c21141f583ea009a0ddc3770375020e04185bca4e707ec93947658eca1da42de475980221d629d8c30501c14ebe31f85bca75b1a943e0539388da4e4a9d3c04103a202729cec0b9008a037a9cdc0b901bd4e6619e928c8db71b6c469538b8d8a0c629bfc01b053a0c829bec63109294c2e015807c8b3b17ac02988850b3a44ec98552cb9abe4b2c291537b8de21bcc2a8537987d21c543e040cb8186032a88ac06d26f541ee389874ea0f3005401080de9fc744541514e619fc60cf41998f749b6341e483d845b1cc1356e9bc8d5b1b614dee300844ea6f3395c72884571ca54c261d993089fc73d2c19a8fe2a6e71b4419146e39f4a12947d746dd8dba1b8a9adc6d30d9e1f020d5c33d03554d6660c8b690dbe305a9abc4b30c694d5636486c70f814d263b183c4a5df094497751d781ea475a9a2c87f119a2df29a1c5d50c554cbe388870f0b7948963ee92250e1e1bc43a74d6187264982310c18d1ac1186e30d8620a5f71f445be46218c4246b2396c7d70f151a763e58b7d1192232c48188ed0e5a1e7c34e513d9d420cd475f4cf399e63f3a460c2650435020e01084a081030db497d40018106000404045878a2a16e44608586914f173c45386bd22794ca62fe87c0a63f17c431550238b4a16cc811531b8bba452295ac8d90ec24ad43c5531982ee05d41f5921f049607b494850238ebe408a97bc27b05f14bb68ed82f8a21f0a948874dbb84ba48fa428c0891b75019e033844c87e709741f942e587c619f442882e4a5d7065c0ed416980720a148b48168a5cf0ac415781daa1e3142487852df84f616c42d5932ea58f175c31585af258d4b0636584faa213442487c52bf85f20c1a95dc5a327b14ace024914aa557191c24d52678c7a199a8bfc7cb22fd443e15381da8c3f187c30c91ac90eb12ac25682d882e72b5c9548875109d015e02b800282db1f4c933910e80b3174c2868058800b05cc002816ca54f1f443e38bec958b15f42b68ac4950b052c54242f58c8a0bd2951c6a32435) (ReplayFast.packedGroup 6 0x49de06b80d9032548962088306921b00f448682bc8bef4f9421d44f9827213e22d8c5b10bee17d40378026a43f03e40134c85a27e445469946178f6a1e9c3a74615990a218a2c8c6170b22185290cc5f92651485e8ae8d10802f005ca1b4e05802e381290ac01727b5020e00b80828933005c24c4765802e1d920fac01703e9344e00b8d12a41f005c95c461b802e186a8e0c017244946b600b932ea27b005c98c5133802e49da898c01726f541fe00b9216922f005c48b4087802e021a751c0171d45154600b8550810b005c042408d802e0232835c01725213c7e00b8f1ea0b7005c96c5033802e48527dfc0172381247e00b891e8447005c1114f77802e46b2725c0172265064e00b8192833b005c0ce4027802e009a2dec0170b79370689e8ed092db009400a817e928f09fc13d894712d934c616982d71da5327675d82d51f7d316e81982d11dc525ee13e906a85bf0b7c4bd43a3847e0e8a057c505015d2146036941087e309841f841038206214249ac2eb126922f645e81e896ef1f548984b618b9e34c2514c5d3241d26ae1c594168bb3171c1c344638bb2118a4bfc5dd270925ce3ea92a692e302dc984486588be21924b5c01705ba1f1490f4965807a2dda49dc3ed145124d63228e4a8f9f1f3c62d434186fa0d02499c6cb16c124c62fd8f76888b0414222492586fa32721efc7c5056e256a0f4c27d03d21ac4a3f41e984fa07a42d585b70cd204ac7ea42df8f8a26ac992898c83d324ec3e2827f04fa3bac0f4947912e64c9c4b341e987be0b7c9ec8eeb04ce23ac49d87c504fe09f4a3c82b720b607a44b8830b12c907a60f492e887bf4f6416f8eeb08221f144998679072e0f7c3e5893487bf24ec16f93d904ce23ac498875b08220e5ca3c8935124a0f7c491493b8f8a0b7483f9485060e09fc13e93d9243252144be907f124e0b7c208836b07120e5c1ca896b12fe24ec4ad818b0e0a1f2c12b8dc0a90b1ac483f827d20f23f52a41c7d5150541fe3e2827f04fa4f6490c830512fa0c044bb867920fe25e2a40c5ab0b6e10826e0cdc112f55066068865b102143be3e890eea4d30dfc632523f932a51844b64947a42624f24a1c679247d0b7e4a3827f04fa4f6490c87c5004209ec00a82b71286506416882d324d2036c4938fd51db203b416f86b112fa1f449775269860a09fc13e93d92432250c13f827d27b24864a4187c504fe09f49ec921924d225f2a0cc7c5056e008400a94192901520e1808976a90309fc13e93d92432250c76180d312f13bae3e282dd060d251e13f827d27b248644a389430b0225e24a3c947025609f418285ab0b6e19a47ea49478042005406d94812906248413e8eeb01a2251aa41c27f04fa416c77580cd125251e4492830b1245520600a802101b609f43e282dd07da1dec7ea53d984fa4f64a3fcfd5025641e2a30c27f04f60e44a30547d84c2096c49e547b9236256aa3cc27f04f60e241b183610f4a08cc20052b784ce4adaa3bc943019a249a4a9d07927b2254a41fc26b23d91f163e282fd107d26160688984a6933d541968fea907f1f1441f82ff09c124be2bc892ea61f15ec49752f9a6920f3a1f9c7c907e526be2be89aea39715f44974dd98af626324abc57b135d254e13e8c5290af360c2a3483f820e1a3c6ec47c592a615e44ab47a18cee098491f477b8d620c1a0b5c5bb0b5605aa353c52d08a119ee3e286590ef5187e1688efe890709fc7b883331e8d0c5e0fd92f8840b1a2417c41e3802e187c3534165879a472a0aec15d02ca4c3a0d6c6bd08b217bc2e780310806014c13a832f068a218c420883f107a225c400881910ae235424693eb00fa106c10283170cf6120c07781b5035a078c3d054758a4e366a1dec3c1077a517e32488dea2e307bca2f83c30daa1e8c19283890555453639a87410f8137c66f8812722e2017c02e914ca8e717ac2e38612a73b1c4430152f984fe09f43b583c4a5374a6c740845b219d4a6e22c84571d09494e2e7841c87330e6420850ef84be4a6a86dc7d126a542ce22d90b29cf7115c7824e799cf2115c73d50bf88b2117485f44e98e1a13a21d2c2b706160e9283fc26123153de63ee939c9e6741ec2a14e1f85460aca676c25924a5216e197885a98a7387c6764c398f5e1e3a4d9c45d20fd26c638a836693430f1c155499d84d61f6c1e48400929f00c4629494b87920c1a2dac0d12585103e3d6878e802f103c2bf80168b5330e479990ef095e3c92207c40f1296005a2cccf792135103e97c899c802f103c4d880170ada26ca00bc40f002e4be44a7440b8b32436c25290d0802f103c0ff85a90b6a19b400b857d0815103e20789a09acf359c03f41bb8f9618340dd40cf8f96033aa38c5310e4151be3da8536a58b097c6c380d1258913a62748d7c935b12e427049a1933a15bc2bc89ac933b26742b689a0a8db456c66e546b9e863d941998f6ea8bf0f1ca2f528784be4a1aa34c3f51f35519e1fa8fd4a68b1f1c9a2442f8cfa10baa32cd7523d9518e07e84d2a1bb0f2495e4dcd8952437247ecffd20da0b4478743a384821f02057c03d0ba612941d180ae90b7173c35e938b10b623f46e654618e2a0d8aa2fc1ef077913b627692fa8b3b167431a545d842e036a629cc5300fd516e2a7938e90c717bc43154598e9e515e3d6878ca8ab19e48c5545384be)))) (q (q (ReplayFast.packedGroup 6 0x13640b280f30b1a091c040864f052215b460a8c090f422f1a148c0f30b120a4460943198b12348468a88b11a39020607981650f621ea43c883cb01020a4607985890ada49545e540818b161edc2c4858d182a30446098c0916d22f1c5d987d10cee1d6c9928081164624445cc424789b2203c8fd8633001748e43918dc902ae1ec412387a90b161edc3a287470a86000c02b800b08aa154c143829106ce1e448968217194a32a465e8c990d8a0cac18c4633901e03cc0b281570f621ea42c585890f16193c319889b0ada29e46768bca913730546088a77178e1f4443bc18d103b096c40e416581e616243dd87b1047209040b283cd1136087a3ddc7bb0af615b4611484f831a4d4a407c241047247e410d84d88f7730642b88c128caf15cc2c18c228c6716345b68b670f422d4226cc0f30b12105620a857d232d105656c856d15a90f7e2d985a70cd103ce1ef80f309b10f7e20a858d09b6129425584ad07be376c44d8cb087bf11c407984d9095a0f7c32b86328cdb17749ca43df87be03ce71480f289b3195c26c8dcf1bfa12cc44d8cb88caf10542c6846f09b50f7e20a858d113e0f7a20ac5890b1a105424d86570d620f7c6fe8eaf09b1195e35884ab0b1a162420a849b094a376c75783de882b1ac420a44f7801e50aa20ac7bb0f6203cc32683df082a13646fe84a51bb5136625884ab1b9d105602385a522ca136462243df87be33142568dfc87bf12dc2558cb881e716242c691b301e60f7c6ed84b719610f7e25884b319890f063868d7c86c31abc9d64347a0020cf47bd43179d6e0cf47674311a05e0c3679f82d1210d0aee10a9162857351b45a44181867606cc0c042718272143427b402183f61dac6d283c10c96466c939401d84e2248c00e82710f8a0f8c0f4827f004209ec13e801501da25a415d895d07920f341ef895b1282036c0ef8251019a0ae477383f5045e3ba40c2834706c2256215dc7d50f8a03b4949895e85731f1415b884f10e20096171879d251d0076012801d0042005498782b9060615fc92a898885730ae4138896685731dbc13887c505720aeca3d81e9078e195a15dc27112810ae693a87c484e30c4420a827f04f609c41b5830305720aec186894706f624fc9098974861b0d0c1b8899285770ae41b5827f0b5609ec00a862528c23de4159893901364bdc0e886bf0bce4524730845713020db44b742b986fa0dbc1bc923e84e30c44181831110ee0c5c49b880f082a07a42d585b704fa005449383cb20f219b449582ad055e254c26a91491d3233fc2018031117a1f1413f82b9057624bc13882d31a0109c613f827104f63aec75f8ecd00a617ac186492f9da20b4c79f492b882a25ec78749278f8a0c4443b831712560adc493948312ed24ae1888877062e105483c88bd84fe09f47738ef306663af243bc7e111790c5e1888303125624dc20a81e90f8a24bc12f83170f160f2c3b0898507de034443b8979236a267a18bc1e907a20c5c06889a30ae2267a497c6b1062124ae497892a917b1e8c3ec88bc926f0c4420a81e906060f3c1ec876310971f64358878a89073b0478783331de90c46188841503d209fc77583f5126e0f34241908d1ffa265c198894d1095120e188827f129625342418335067a3f7a4a5c5ab0b6e199c4ca493783d20fd418884150042005406d89370792265c4be947712963b024cbc27d11f924de010801501b6105418889370b5616dc3338997218e0b5478749978b5616dc3338021002a036c4cac31112f7252c4bd497d92fa24da49ec33d1ee124e649e836d1271264e4ba836d13290c463e282dd03d216ac2db830713260f3433390790621264e2d580210b6e005406d8669062309fc13e831106720cbc75f898d9f9e0b547f54311882a0c444c682d113230b54817498d882a09fc77f8415065a0cac7ab894d1da10c4613f827d20ba0cac7ee430d8622336c186830f23750c46420883d0fe60c4446a498b8fd6336c1a1894892af097c628494d83d2008400a945c9297105449b81e904fe008400a82d106660cf477a945d090524de13f827d20b23f44199906c925b360c1ce4415925a0c0c40786b109aa41e400a85ab2292009400e802104fa49544c0898919fe10544c6492d8b5616ec37d84e50c521f1416e827b060e0e5c494c47b056524861fa8306909709fc0f48f571efe0cac1fa8f8e901f212c40792870f89212e4a581e9126e212c49483cd1241212e4a5892d0f8a203c98e887710922b5c42582b7124d252e987880f0f8a19e412f8659086d195e3e2867912d225744af86571b752526309937700fd25160c5818d0c29212e34981e90f8a0b744a58936901f2524407884b12ae253492a8944929b097c3e28573019a4a64406887d0b064c744cb89770ec63802407c80f1293212c490d1cb1241203e3e280ed1096253418189911292262c3ea880e93231f1415b927b15ae0334424924f1289212e425895786062532425c95724aa07a43e2898b132e0f2c4bb82b702e62b5c23f884b250621b4931899092fb0adc3e24957a4aa37624a6c9af129a269c4be8957136925f60f487c5079a0f2c4c9897d263a0adc60f53278bae1bf23bbc06b0eed4c660fd876b01ee13fc1e0480f819a203a974d20f04354b669d184a10c8e1e4295cc263240a0862953d00b066a3f82948c105004d) (q (ReplayFast.packedGroup 6 0x1c8289ec76125562d1289cc7a1116137de6fb8324a1974f1c11a90caa1af359427d50cb9b2a16b445850c98e3a1632858c7ad075e0d927fecffd1fbe0cd47a34f1d9e3a48cc22e91549de73fec7798f8c9e3b3c74790845b1c49422e5ec856f178d421e28989768e2f1c5c38d85bca103160c55449e393ce26e41b989e2a0f33ccc2a549a5934a01fa836c25b1379416e00b86168573170c39482b8a0330b343a1c5ad0e85400678684ab1e0d3fae2a187d720f53f8e79287291e413f3e4878fa9829a47aa604cc091f513ebe80c8fae9d633ab475b84a71d613ea61bb8b8c9f3b197499f4e418a26145485e4e3d92ba113a71dce3b1f46390422c8fa89c7738ec22e84571c7938ee71d845b1f391c7638e87190b793efe0c9824a9ccb3a6c73282d31cad3ede2d983289ef7191c2c641b7836e3232779c33121153bbe3b18e048e8716cc39047378e6e1d0c2c64eeb9fe23fe422b8ff29dcf007c28f4ebd9cc2334422e85e69d5f007c0d24d9d901e084c1068d9c9d230ec405f851e9ccf0ec41254e638a620692714c7810f0e1632706c5a1073a381639e874d0b1937669a186270c7a37625c5cb8b06e22f0229ac06b0a6936fe05d81089b63098c10c4d25806e302a639ccaf18e611746df4c699a4a31a474684571d2126ce6d88e051366398a702c45708b239923fec7fd215d38068d6874e9bff070c0e6824a9afb4a6c6be90c89bfb1ca42e194209be3180c7bb4ddb816e0ef41634dd99a3a199a3fec7fd21c1373e11e8235043937263d687a30e9d371e38f894a8bff14c42ff835f034a36ee29f87209a9f116c6a74bbd977a2af26d0c047188936760d2824a835704e40d54d7da1aa11747414d7b8a2e0cf447b4d5384c6453a6a4d0b1067a3e02690c5e9181534768d6875a9a2b1e0c45e4d018bba19a2226c52f0899302e2e28c0a99df014c2f5940699d707140ea824a99bf0cec8054b21962228e41bf8b209993248c06f4cc58f420a8a65ececd0e523b4265cd20f049532c60a38026995304a408e824a994b329465489b902ce26da654c16102c62722652c9c313d6057c4e94c9999323b3c2e08ecc9933171c2e68f3a991f09940f7821a98f33ddc3c54b5586ea2dba2b3c1f50acd2cfe11f8237043507862e881e0949f2d545278373167d0c5e18b8f3e98e31b4419247f98ff231c479482d1210131c616982d71ddd157e2af83a298470eec1664c218eca15a2409c3bb059d0afe09c820700660afc4098170983f461c34f8cc8982f3b041038f468ff33b1c3fc901a959f160c2b88ace948f07dc3d8c1f3004d14d629a92d2839301140df81c91246291c06e820b0f61303606084a098130dcc1bf8b9e980707c47024b9b846a49e25b3c3e9032e092a56cc2650f8129e69ac92a71e91291e00e8923008a41ac06e49b58b1a000c3ff49af8ba6354a4d4c96b05f1269e173864a934701a4032824a933f117447b47fd9f323a1c86b89950ffa20c42ec9008932b015422d8994932f170c89c4995836600b403f4993876a092a4c4c3351805261600f817e930321544bec20b049525ee252945a92f3371c1998d7a92ef25dc7db85111f4125de28285071f4d25d63b183c90f1d25be05f824a92d31c54677496784ce07bc1e3821892bf337c5fa865d18091dde2ed9423246a1b1c36483610ccd000e001877692bb000c90c436180060d824adc0031be1078e00181e292b3000c8a6495380064dca4a6c0031b41252e00194388ab7000c2ad4947800650124a0c00319d524fe0018d488233000c08c49398006457a2d0c0030b4124de0018e0c904f000c413492f80064f2a27ec00309f9179600185e49257000c98f4927800644f2491c0031ccd243e001935a917b000c9aa48b180063f8a453c00326f121560018854913f000c8b745f1800617c244dc003135110c600184308da3000c368480f80064cb23e0c00326690536001814c8f6f000c82d47b1800647123d4c003121d1e8600191f68eb7000c7df46338006459a313c00322c1189600191508b1b000c3e0424b8006092a2c5c395082116260018777089d154e01a80331e8d13662d786fa883300bc6ff43a9803e0b3218cc00f25e10afe44888ab075109760178904848f0cac9c541a98ba60cdc0d44241807605c48e8841884731744199920083534dac6a94165866a229a079c5b90076323a054c45711ed020615e85d32502354a027c3dd01de0fcc12e82be8007000c26c400ba1962afa001c16500160dac00180f30b121044027824701e616241bc8a790ada29da027c0f30b12013a02bd3f1179e29a41be8b508017059400187b10f5208e412080570f1e002c10e4057879a03cc2c48c65009f2f2c2b68bc68017002c8fd4003834e020434980f30b1213643dd8057048e154c31984550c4e000c237804f0c4a162c0d485c70c2223844008819117e31e401793eb00fe014c05441a983520c622c5c7b10f5216242c68e2909364b3c3c541a98b1616246e48a47258206a2312c7230c4a0e6c0018d9d18e2013c3f746338b1a0c1426e45538b1a026c6064291979615c45e8405786d6015c208816480af0dac04080f30f6e162412382910ada2f1c1bd836d182e015c5cc429186d61edc2c48bcb06f60db46108b9b00af3de46b08625050e015a123cb6b0ada2da2040c08102cb03cc2c487ba8103) (ReplayFast.packedGroup 6 0x3f667ec8ecb05aa409a162c2c505f14bb63478795020e4bb2a36d46d0495205e2f885bc8bfb34cc22588170bfa0d9aa51c9611b7a0be2626c815186621040688c4ca4e71a3c08382f89fbb00640fe89a293233b444c88fdca36704ac272512f94f6196453f46338c8a19243194db7a3663c02671cdb70eb205140a18ca924d51bbe6718bcc8dd30fec1fc9167274a37d4897858d06be399a0bdc217008a49cc0bd811d025218922c9c6ef0b261ba2a50c4110df1527e2ed83df0df5527605b867b85d6384228dc67b0a35526e32c86988cf71e7433d54998cf210da7f7c14f078535266a48fee8fc31f841555497a76e0c9a136c26d01c252563ef82aaa15f3c047f782d7215d09b613687df08012bc62be857b15e151ae198908e99e751ac6798331067a4172a49d18f21c15246790901305ae43da901c3312069433628490cca3d3480c8f445578b8e17ac2ab4df1891e37c2a47c3b307a119de33c8677153152360b381631459522e1a983ad0495403e8079006a9131e0c3be8ac0a90f147c17c45ff847617faa42c215041e092a091c7b50245520e9fa8544a8ff0c9c6ef85e4a8f706742368536a76f052c9db5411a80a19aa843c62502fd25de4bb8515210d40963dc87ab0e9d3f9e62483371d6133ce6798fdc9f5f44a4a0884a51e0d3ac67588faf095e12d47cf46678bb6252c3be86669e9f3d3c81283351fcd126e7bd849aa8f331945a754779a722542a36c55f029951767f286cd17fb053c0a58bfd0645516e7bd84a0a87b1f5c3a753738fb64dca7bdc6431ef550e632186471c0950de91a93c497f70dfc5fd542b8de61d6aa10c6490c8a1cdaa0bc3e90e2a252aa08d1291e0500d601e8034a1931f5c70050618fae1e3a560c3e921912ad655a8ac1145e2bac8a08a9a9d5b00dc8304035806a00e475653c181964f049ea51478cf2451aa03cb23182a2f1c5cc914114ed50162ed878327cb252c33446658b661992807d09306623e5a764cec9094a12b47624ec99d9212cc80745ff84660862034c0690bfd097619c825c8303143c0c0495b88f6256a63ac25b18e9450612c91409a2707a4689492784c6249a8ddc2452375432e17990ca8caf160432b41658a2e05929bdc6d526f525d63ed8974a68f00f49a34103832a040a214c47308514f6e049808b0132007401353d98cc61984182801d0b791e8614387a099af09d466b51418cf245028b8c3c722e124fe1f4893ea47f0c1400e923e82ab1b340aa53cb97a2160c55f50f58f9a1f1c5f74e4b86ca372c72550878a12421c87a4d398dae34e48c351339b9644ca9dfc56f16ad36e61be8bdc972f0dec1bc8a8897172e2c1b68b96973f2e7c59d8b5516a12e7e9df8b9f1b722f3a9dfc37b06e22e329dbc14f04954eb60f4808c9127007c0fb8892a47f40cc91f53758af62f4299cc25b14d10b3e05f82ce95bf4ce456f414d829a251a56fd3750af615f456f4acb8afe1604565412d8afe15e45ef411f825a047c12547178e2e16329c2c7d90f2105563658154a6f70ebc191449d818212729bcc0d701b2009a56cc3d915b20f42949c76325254dce3b0858ca6d71ebc3c852f9a5f20f62523d20f148d4d6e07b84ff19b11e861d087a0991f323c1e85359a3622d129aac1f50ac9397e1688e5ea67f2b1492342bf8a120afa062c23b018a392a99ecd35265d417e7808fef05a2417a144c28905154cd61f48e4b004e092c0a78368a65f343c65582d11ab90c4e00f831285cb03d417252a1a542230a996d255178d4ca696d828a882b50f420a5325917a1bd2830c03b1d411c6e38d86029fe3418478182d11fe12ff61f3824a95a7401c169907280f700bc03d4acf959e2ff45694af18ada2bc2818cfc305a640c298fd05f1fde0b4c8574c5b98b63f2a987c03d284d3bc616982d71de14bde72782d31cbd1ec649b80bf0f61291e52383d4830300b40c052f18ede197a969c64905914b0616a82d71a05448e38f8544992719242c64c4ba246312a226cc931d99000e001844d049545262d29148a24712bc89152aba4aa2f0a8d9d0af05aa417a8cbd25516a141d683a83e922ce0ec48d9507587d20b2449b8649232d264e1f481a3132645d27e9cfd325560b5483a52ab9d820b4c774517385920b1c2d291729bf3459c6fc83e712ba37e41d88588a54f356c634929b85ae3c726fcc2c9058e16b46fc52938fb21e3293dc6610cc63ddc86452798e2606925f9cbf3163a2ee49928bb08c4329a45e78621179149d66328bb894b34efc6048a5914d1302660493b6a4e71d642154c7d817e31f2931c3ab064616cc27740f38a2e03ca91fc64d0b7948ce11b824503b5486605f82cca40317548fb51fb8baa19a2398c7cb0e6136366c68a2502ce28d28dfc5cf0ba646fc8174cd18bae1dfc4954c838d7e39846688c830d7e398422c8cd0a38b17549a192bb0f0e1e044954fbf8ba63152091c7ad2389021608d8123007e021406b8fbe9ccf399c49b51f999d630ea8fbc94b0ccd472e913874f0e2a0a8a8b3c64922cd4716326871ca377052c6384cd98ed633621e2c1a3049507ce0f9824b02960f12757c0191d5d46d62968548a367092c8cbc3570b1945be1078923129a003c06f516787660b228b1c90f23d545866bc9435150d457e0668aac92d31f7c4b451559b364cf28a8c00308a1453645e86fb0b46))) (q (ReplayFast.packedGroup 6 0xe3c192424d8116505406383df0cd6193c126927f14f22dbc28f84110fb60bec15782a5055a3d7c96d84550a02184434d8b4b13d62dec57f825724f9184651491e91d163e8c7ae802f050a17ac4569193105e20c489d87eb102a3794308451f81164b6c045824d14f20c1c5b7866b24fe5094a0a83df29ea147c62e850103e2087262ec545044a0e7452a8e8e8a3f2dbca7a823518720be414b8a552a2d0936045941507be19ac3278325064e0fa495887632646258462288db05d60ba42ea809305660d4c1aa87c10b1a09343e182b5018e147c463858e8a3f211416c408b8116147c0ba817704c60f7c335801d0b160c1c4b58c5d24fe44ac61c821f124e07b414c948698bb02b404781971281147e10c808b0bfe25046d881ed0a3e098c335858b221e06f6a728306811719ac045826711d619ac13391211872087c6068d2c81170c1c16e822102ae19ac1ef801d18ba0dac1ce82a5224244ac61c840f29460be41b485bf0bba02b40a394df0ec60b04126878f0f86138404580270052546c1a184550a8a119428c951d29c6533c3709049083622143f3913b18ca29a44fe8bcd037a1a745a48cdb20995476632858f119620342bc8a6b13fe4d4c068822b28a5533ea678a1307e22f3a62ec30704420f7c335912b081e31740478a55222e546ea808b6f0af253d2a8cc2971a65265e3948996aa07098c00e91171a9202b40a3808f02ee07bc5b3929109c1533e6328beaa28345045b7548398ca540c57d4d499a92337ea678cdf1e911c5e3d28716888b1194a41408b81160a740cf84449b3f097c6cf40cf94aa033ca8bc5792a01533e19b83391f3536ae6d582b29d3b533c74e5141a1fe0dfc51a4aa7954e0dfc5134b83a76e0c825a0ca4b16762d4457e914116d929465c18b57168229448a08b009c33386c70c833d1c6143e62c089c8a02f342410d4d2f802634ba514d0f91452405c2e19012a8db14ac294946caa2b0d541d7858ca1a73e4419e90d2aa270f9c1905511830610521fbc3f70fc5543e28880809cdb115c736550d8efa1e0c495550b9546211c513550996da526457e55078f9a1cba167c21f23ba0b3aa82c031007638caa81d49916b154065b689e907e22d429dfd3bf16a10f061e08b36a7971bec4bb528195964f2a848cc6516a524b649685449a5b34b42704bb5976a336a10cc23d046a0862801c23b075a0da21dcc35306aa0ee41d1824a9def4a044cd4dcda0063bdca7984a91b9a0ccc84846778cee10daa7dd4fb0b194a460809290a9ff252c921858c98731e9c61c4827a76e209a207c7a5081d488e9118e128e37111c38d431389f647ac1898d649b9b373478d54fd9d163e8c66d8f5c930b00444c254fb8f421a42874c8e9047141268748d71209153e665d850b198d53de4568f5ca9eb29349348b52819f2dbc55589eb15fe2dec0678b68a9e73ffc847833321a54cce36a9332a9e315e42b68bca8773092c1dc9496a967149ca5954458ec2511287cca290ba2171c87c54ef8642254c19193b7099a377a487c90f23e553b65bf857116f153ae5bc856f16d153a62b6857b1709539e2bc856d16d54dd62bc93748acb07c42b254e5a4e61382a71cc15178e0fc450754e1a256537c1b454d5a9aa2da2a6ed4dd2249537e11091dd015953766d29186a9b73aac2548f94a9af0c8c6ef8952a2bb457443147178f5a1ed43dc8716981b18fc6064bfd97fa0c92a6ac581155549367a482071d85487692691d68c8f191c8d55109a0d647d287fcafb16320df451b5073842233226aacb4517e735545f94fb3841a48127d1d109243a3ecc2858fa2996b32d487f90e908b643e26aad4bd29aa35548394c23817e308a1d4c649076e0ea44134ba3a9ae53441bd836d174553665ca8beea9af53445c7837117b95356a5e906e977b49545de51e780a617ac8f354d385ba20eaa68cb6f16a60dd459e54cfa99e0cec1978f72a99f3e6c1969094a99b02ec6ff4589899616225c5c03b006238e25a7cf770f191c7638e926090672e2c4194b39817625ba419cb6f16720dd45a7425384a620caa65cd951ccd49ae0e190bf924649aa0c0c7290b86060273cca8914d60dec5264e779cee42fc73c54c997460dcc5ee54c78a52156a71ec5431c7a14daa62c01b02124edaa61cc6913660b4c6ad52f7a34e42d290bc67f11351a063bf89588cff0c1400e867f0d02416a221c443088e150a3b6c3b70ed942e697b8e8683433dec8d34105834204126f7cd330a8504160828dee9c83485c2464c939c823e0c2888f8e941b350464984ee937f28341bf89bea167033449dc93b156228ac1bb8ac89cef42e48598e76a9831ad415940c584860312a5ac0bd04953c36a5a84b309623c32a5fc0d101a649544e654bda4aa2c4c15b8ba8a9771d8c1e7400b98ca002aa5ccad7249a3242a5bcd330a8943064bb932ca16b430425890b4a18342ec25290c0936f097c12a89b6a37346e485d406f847a01ba8f3d1e70c2142d625590b481bb248c06e54b5a17612dc7814e7f9cfe0cf471b54b3921e13eaa58c00f08a13f7600d8fdca95f0c9c53c4ad595aa034c06889d295ab2b540668a0e8edb19243b64ab7956e3c2a299c5331f5117f688a85fca95b4edc19254ab8efe45368a6858ca95314d42695277842e07a493b54a78fae4aea8a8c5f522a152964d982d318d1) (q (ReplayFast.packedGroup 6 0xf3c1f38119049601241d682b322ea4ea4a6f47b1819e09a40ed8195232a48cc90292eb05fa0c143d888950baa1ce43a493e4912b0acc8e594a711611ec60678269232a0bf41808121060a3f54919920503b64bac97c83d904fe2ff43eb85a70da22b149ca84c50096245a38bc305293d1b5605f83b51166525a2b3c7170a6d07d66e182d71a1d033e6ef81d3038e09a497382fd0242033c02582a507360e541c7830515da119429d80f90ace0f7c5fe81f5112a29e20fac1e90d364cf40fa85a08acf07a43d884ff17fa517436a87930ace195a3d8c1e903a631cc37c92dd1faa071c3d885a098e71e4c53c8dbe95db2bb4a2e949f0a820dac7ea864b168a49d46be8c730a4e4f042d04aed83a60daca728a7915da539e1ef8bfca9cb1504a3c909112ee149c6be4ddf872a0f3c09083e70b422ef60fd8414819f0e6c1ca838f08de033c211914b24be169400882cb1fa92b169db8dde819f0f3c1f385a11c6a07ec23781d306d64ee418280cf18ca2b12067c0cf212233042f3860d1779538ea428ad90f561ecc3c554df9fa6536c4194de39bc64cd2a35c3b517054b763d592dca10347940004ef1a8d63ffa5d2cba50afe3bc25d2d08116e12d561b6837b17492d0e5aa8b42a95b0ea421c4ddfa95a377c63854dda15e3f545cf864b1689536e6298cff08b21fe29e7c33b279d53565a28b9f1fa553466ad89b305a23c72789ce771ab60ce465a4c4b9b360be49398f128047312c01147f18b9e1fc2a67d4cf1e4212c479d54cf896e12cc87b4721a7560f7c39053c19faa4f0405f8769168a002a333c7ad0f46199a7dbc44d18a6116c3fc4e1f8b5e169c3158e1e9b130eac7db8d889e9f33cca5e83171b8212b47a7431785a20b4c18b531ba62240ac2e4902ca623171c2e185c1205d39c67388e5906663a7a778c581155d1da607b91db059a1da42b14e2f8bba19a46de92e5263618fc007931095db1e4c5764ad395a64382226ce2f1de21132a5ac5dd12c13bc67788e2ea90f52b46ca8ddca0db0984836537585923f52940c3470b5141be3e3858e9ddf0b4c8374da98626488a194c3290e8e0ca4358949e86531ac46d48725072e0c1c98a846509c21a3c77783289b531ac4a43808b1b5211941839315054a0ca4939810707563a442d0892c8e434b943909404825b04b49ba8bc685230a442bf9280a0db097c8364c71aa2631c2839c0e1008a41caa51c68f09c105e61068178a90f0fd4045544b816604229f1cc6513fd01be0258805043601bc974537386aa46729acc509216d24be00b91ad125d4cae3d082a2a64714fc37c5281852215bc5f44aed98ca4a0232bc65715d94c4e2c686030ec92a9e5538b6e9b7f36fc5b4857b16e136fe2bc857f16fd0bce1798dbe936305f44bb40c5818a26c296cd4db1f214afe9d593c50e821cd44a5527ba9d253b261ec56f0afe30f28efc3e923bd432e9958d488e371a2c38d42c587ca4dca07fc0ff058932c611e90ca85e31914178440984fe32c20aec40902b90a3619a828c8bef10142fb51df8fb249ea8ccc20f26b133463c28cd0a27b1e0489e4981808a2602845c0b925b12bc6a78908a95db2bc457651218ce619d446950779e3641dc168900aa23b35240479116a17b483c10f504d85360be2824c47b23313fbe1529273060d3b9e33d858c9bbb0c947f783229a73447c85e4499818a0d921d4c6411bba4a52194c307054a4bb217bd41501c24ac4194425187521632067cc6517b9022e335825118ba094404581d3019d022e06782f70932022c22a864f23c2412477342f784a2026c17b4c5d872a20fa24cc0cf07be19ac128809b03a620fc88b808f05ef11e417b4251819e022c0be40cf88de033c29d8499011631741ca81d70136069c22a864f04a20f7c18382af054a0fac5148d391f520ba4a724d39a3d253dc7454499819e19ac41f8d39019e026c902808b18ba14ec22a8ee707be4b94335864f003a1a6c3b08183062612642ee90498af20942773cb9f2a0134e6067809b173626ac183829705661754a514c5d87be35241ca838f03ae0c1c1f58a7909c2041ca5645758c824a546ca94ad1bb913ee27d8976819f15d4067808b0c9e0beca6a89b70af254224dbc25b136d2de61928323029e477a2bac0cf07be19ac53c8d4907120c94191801f029e477c320944a819f11bc06742f785660b6e14b8306819f022c17b80ce84a3038455589eb16f62d4c56a82510fa60b6c47b8f10878b2aac06fcb690aea2de2067cb6f0c9e09bca7a83c514aa0e740678e8f07d61514295852709c2041c3ca824b0aba037a1e2cb6f29ea09bc1ef866b07d2103c4bb8307052e0f14112836904863ea21e2c3e929ba13fc69c82e9078925e606889c885ef022c53c8d49223a0e746a48a7906a60f7c335826f12f2190417b8ee7064d0bde1f482f692f329e41ef866b29ba25e4193814f2a2125e63358c3923be08f495f42f78ec60ed4989824a85e30bdc6ca424d85e20c1a06fcc0d296a4f8a045c3df0cd6022c12680452736311494192b118ba4b6c2c5820b0422011406f80b316ce25e434d4de5a9ce53aa4bcc0ad008a037c0598211018e540c0e0898112f21efa62ec08b049a147e022941502fd0936045941507be19ac12682630b16026c29d851f0c2247ac46c869ba9ce53448484611871e4baa28fca791a92) (ReplayFast.packedGroup 6 0x46c675408d80020b3c10785b1011a0c449b380d701b209a4182810b173647d483f914f032a16dc13f85bb25be1b9c8fd8fa90e8a25dc4c9885a8b630abc04642cf811a0c1418882cf05bf1d1496342cf811a0b3c311861d0e2e000413482fd225647746ef8937259a3f52167c71706220b7c0468121012a0bf400083051dda07a40ba817704d242f489582cf003216c49f78fd48e2f09a4000812105be05dc08c44fd8672543a188c47901190b7e046809500020abc542408d812a02320b5c1750e410236095816b05be4acc00082df02ee05d4046812103a637fc0f684fd0565023600082df02ee070c0e9808d02d609a417e9153024237fc08c894103e224dc9b183110df21c5c2a092ad0a6d0c4618284db0d163f52046c2df0386074c000817702d609a4182808d09b603f42cf8941023207b40f881e92212112489f90cb1bc9023616f81c303a600040ba817702d609a417e9153011a37fc4a0811903e224dc000894106020bf40d383050216150426d8dc920c24b3418884c31aa90b7e576839b02d609a416f919493031e9c3d7878c85bf071c0b5800104d20c1417e82df1b620a940f78541126e136c0828d130096497c7ea42df872a09a430882fd038e05ac00081211282092c7338b8305be00040f8842324be4ee42d291271e9e379216fc269024200040e38941072a092c152804b000205ac18281f109b61504082920f180616ac2dd93cb05bd05ae29f816a8e4349dc4c0918d275905ae134816b0a760004182812b02420c0417e8b79056609ec0bb8119038637fc4a081f1241e24dc14e937f0d361c8488b4b7982d604ac576c001150b481446047218e423f520b5c4d7071e0e54000826908ca11bc0e981c70256048417e82a51282168407c804b126e2e0c0f891b1241e1a6c0b594811e9d258e4ae8450923f07a42f08b4e90b7320c4b14731a4221cc2345c7410e6a252c48f92bf0d161df44ac4561868a216a1d1c4c5018303042b083a2902702fc1d18649102528a6053937c8003025400049f7a7ea45d24cbc46f25090006095800083f707ec8ed4993a37e46f24b7c513219913f613d806d004d109e07c8de2876b177c21340cf8f0e2152000c3b500020c1406783bb8c8247ea067c12100020ed423c80cf09fa09a417e83bb07ce0b1c48bc01122ad241e70382d71a3d0eee0e18dff126e02fc1dd867b127113f61828eed05fa0b2416583e7017e37fa067c3b508f2000413e8121019e09a418281db240a48cc8ca819922a21d149b384db009641fc06183010f2a134c6fa93670d3e2d1427e90c0916749545df43b580020bf43258121019e09a418282b3278e0ed429e853f1b36136c26989f712de19ea1dac0cf0242000418082fd05660c14134891711660acc9e38269076a0acc13484d9112922ce3258305120e22ca48bc8b525ca006405f8b670545241e29e853f0c2e4552459d3c704d20c14483846f09ae14ec17a89170fc622cc0e1890f126e03dc20a48b3a5d622cc8b394dc922f4f1c3258b450f26399c8b3932d0476065c0e188b10ad225dc2d78f30876b070c6ff89371cce0ed41dd92cf077d241e9e391950a82070c6ff89371cce0ed44c983bb077e45f49f048b3a5d6076c90293a5150a379a44ac28707424bac90288b090ab0a1c1d0894b093916663c594bb0f250c467db831118a600c467f431194523f4c6298cff089a2bb43fc8d4f120e1ca432d83108ac31584250449d8f0e1e0471482ef29f5025e6298cff08ba113200acd331ac21502000c121019e0c04000801508de11e404b9049050e0e846ff853f09ae11540d3810b0e2e3a647ea83cf03f612745a28c53120e33fa04bc015000209a4067847905fa48cc90292eb0a7e025c26cc5a309b1005600082fd019e0c1400a83ad03d216642ed943722fa1e0c3be88550e8a0acc3d08735050e005c1d0894a90ab150498b86fb22ea387a2ccc3050bb609a491991950e821cd49f243ad8f1250da04bc8b105650056067812106020bf40008fd504d20c1426d83d9079e0f9c04b81c310aa00541d68cd111290eb68988680812f4bac902945d25f1000617e83010242033c1d680970b3200023d8c7611ac90006182866b25ca0f7c29d853f08f211bc22a8269021600040e1917d20920a1c15183a1081e0d9448b94968003069c975920524662de44588fa900022e8c74e90908b330c1433583df0a76135c3c08da91aca105204bc3ad05fa0c0409080cf012d00067ae8e8f1d163e8c00087fb100644ec47194fd132e0d142cc40979faa0f3c1f39049012e2ef46ff4097879e025c9028a8525f10eb609087b111660eb4639853d060a45f437390818baa136c8d28dbd09a5377e0f48f7720c131ce1d680cf056622cc3d882fd22fa472c3eb92cc875b22cc18283ad25ca4d0a1d6c7b10386048413480cf05660a1c1d0824b1166150492f82fd06020c148be83ad18e653446a58e1f10664474a3c4d4ba8ee45d2639c30510a20f7c05689179b4a10521d6c28707420f641e783ad0f0e1e048ba8cc491670c0445989171faa1d241ec83cf0ec61e2a48bc8b30f620bf418080cf122d2bb62268c530ff23edc988908119b9245e8be82b323961f5c1ec8fd491671ec418080cf0a8222cc1548d331a9645f4a6f91e309865352459c0cf0f620bf41808121038609a47ea88958a82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17d423393f88aeb14144d745498a2612c404044db8b1a0d544a9446382ee05d413e8027241e533218dc335063501ae297806a86231ac498a417b9c46397c72740218dde1974010416d8a96375c2a240f9a082313486840838a5e1522005c00b084e020c182831101f204ac231826505fa193c1c883010cd60f7c3eb8f5f011e15d48f084db02da135c70994f300020c146e694070a2241da0b6c64f060a19ac3eb8f5f07be023c132857523c2136c182866b24fe1f5c7af8265043e30346e68bf281f30c14005842701060c44327839106020dac000817b08c619ac1ef8265041a1e041e5878705fa4a54090824b23c217e42ff87131c5226d407c8671248a5344459816d15e117fe005842700020e442ff84628bf3000438b44db80020c145a0856f14a10c46311873b0e964f92041c2af08c604ac13282fd0622118c132812b05fa109c1c8830100160dac0008305041a17e439087d70e5a4834247875f0eba1d8415281210bc21c5c26d86e7168a020c261939c84d309a45fa472186d6002c213839108c604ac2fc874d0e7a0c041e8820d04ca0bf400083050bc20a94090871709b61b9c5a29439098a130c702919d273a1d9c04146e7a4ea1b9c8b380968e2f14e49f68d9c8dcf49d44da92a68bff4fb40908d9c8bf31094005453580fa479466e44278602109c18283df0cd604ac000839d0a6a118c13282a5081e538229ac001073a002c21383050cd6048417e813108c6083412581a306ae38a474a852b89ae1522231c00b000205f2213c12b001600040be826505fa109c188c3111fa9109e005800102fa0994106830102420e74914824a86d30b2c1638649189d0d4632482ca862344ac8ee893680170abc00542518f3e33920fbd0d31ffd07ce2d185a71bed04162fc91d280d701ac0d2406fa0fa339a010c65b17d9002e010806f001607cc128839106a20d4c1aa8121025604c4125804b03d20c141ef949703ee4cd4082842684a307cc0108305024204c4a7341f380de29e4010864f06d60004182830105fa04ac1108f4d2905002e037802106d60c142ee8d0107be258431e863f03e637741c4839105fa048409581310442525c34f846f001649420f9c02100de00040f98391054a360c237854883e70c14972866b0bba00041808ddf0739002e000830500162bbc6328462812b096c1308a4880df04c409082a5060204ac17e8021060a19aca4087870f0209441c8809509ae3a54714907506ae092c23781f3079e119403741f3809607cc0fb8027020a3bf204ac3050cd61e043c383df0002136c188852b118220140378d09194202541b4452b80020f3ca458856862334046e38e2e84a30084182866b0f0252040988121054a0c0409582fd00020e7418884d704a10c4618280010cd61e043c3911124be012c188852b00dd0c46182866b0f0e00041ef878106d60c44295c65129fd0c460008f4d17fa193c182810b06224c847338eaf0a3220aca414311879e2ff497c81f3112608ec90f42519d2a3812010c301054a048417e812b026200842958311072211947ea85b10e9a1cf418284db09920944702881314f24b4c8f88ba4862311947ea8001073a0c442a4452b80421194010813102560bf4090830104ba0e4418285ff0fae353426484c30a5638149bd87631e9e14d492a8b588a6b000492a8b51149214d457d45ff860a2b6403587ff09b6130c2ff91671c0917fe03587ff06d61d3465691bb0b464e5404b927512be4a04a3c446388c6096c533860d14e114d612d94548a57459c73385350b19118e231860d24ea51545884463979e515458c42698fa62072010c13102560bf409082690a560e447ea85b10042135c182874d158a118a2d8c5ff0b6224da010cfd50c960c1426d9463130237d401086570b6317fc3e0452b84d207a4098812b02420a941808001073a3a8c7ea83110a920b3c23784630096483c61642cf86a60b3a231ca790f262e92188cd8303460b3e36a824a84d304ac0988121054a0c04000826907220b3c42b8353049634246238548859f0b3c13f835306aa092c80183cf08de01ba167c001125909a6095911102620bf409083010002042c1ce872304d2459c733823b04361cb41ec42699f6e1fe42268c530bd2015403e931128190976000854a82d711bc2a5411b80020c147ce8001060a44ba082c001060a119426d81050a9103e62958fa8812b38148da408d8da21db42c640858f1648346f8407b98c6184a000c16b00020c1423c82de8003046c0f48095000202340ba808507420a1c12287b307ce1eac1f481a7060a042c0b5825d018e35049bc878f009a03e4335846313261efc13490cb00f642e2134c2af02d50976042811b04d2000411f821e82d70254046808507420a1c0e982b282370214046809507420a1c18281d30566412416f8085011a074c3d587b30002092410b824507ca2b6404a83a1050e412415993650ede0c143c58d35195e092484083df234a4d7408d8faf1d9212cc62b8cbb198e53e412e411b87ce0fac1f2932d297a14446b9408d8002021411f808d1b62031c4cb828a811b0214000808d010a000411f88c0811b031c06c811b010a091412483e500020234a71411b91420a2a046c0c7265102160008269059e03640b585b100020b3c06b80d9011a07a4042907e811b0b3c000820f011a) (ReplayFast.packedGroup 6 0x3ec4045866b07be30ac3c394c723d512ee25987ef06fa1a547ab41b580aa00c4630807d01de12e47c781b50bd2193c0638c7f1f62129425d87ef18161cac4084c6180aa17a42e287fb10061f9c447843b26ae23fc25c8eb9094a31fc7d84c4b80160ca2609c05527662d22608c68308612ece11e82350435019e6cd927300ce312a4c5c7dd239524a669c911f0a0e42da3dcd13b1006262a36ec6dd168d1d5e95686e70eb505fea0783a1050e05fc15782b1298105fe182817f12521ee41d08287018e0acc5d99053090e169c3ab4bb383a23042494cd41060a4e7c0e98c611a1e370c1698d5c82ff04ac6a383e9225a05fc4948bb3182600041cd86f906524b72609d40f060a147a608c3e907ca2ecc52a8d9692530e84143892902ff0e8414380451a7a0acc0e881251a5e05fa5d9cd41047e0f9410b92f8968f2dbc5a3837516b9205e2de871d853e1c7220fc51302e300ec0b891d1083d1d262ed88172a1918ae2ea92bb0e9218aa5ccc00109bd18666098bb317324d2c60842f181760bc226ec001060d0406000853f003a04040ba81ef07ce37fc0bb929109b904061cd826307ce07bc29f8e150c3233ac08091790435186629f800109ca530429f800109ca098c6c987dd0c321c449139217239136e61838db185ce0aca3a4c7490e7248026c9c2ff1129355622687f908ae33fa6a7c309208d35365988c41250e286a3dcc7b91ef24c520bcc23b047e399a0a2c14502f134b609c93b287731b441dc4ce5a0820b5c76c4ce38c7e3402242c4851a91328666f93ab1f3132267578b3898e73254671485190a2366a452c33b01e522362e8802f27e5187e66e93ff18ee2d2445293ea88cf176c9338dd30e6e4eaa0dec30707ea0aca03fcfed00fe42ac0de812b08cd06f67f6807f215606f4233c2d71dfd06f67f68ca1213600f403f90ab037a20dc40c861f001e00fc0228e731efe119c85085131119119e7f68ca1213600f403f90ab0b9a06f441b881908ce12c420d446788ba11648548467213d187e7f6807f21563114169905c8857117c942407f8cda1ac403f842b1dfe04ac2c2866b0c3e1394270832924e64892215d09b1fda10ac168905c913f1ac4272442b837a20dc40c91a321523fb42e984b313364d5c45f85131ce6115c6398063213d06f644f90a91fda06f477f82d72156175435a82d112c241720dec89f215201fc7f6812b2476426c2e99095037a42ac169905d016e10ac7bf8387055e42320dec12b0d6a16149c4861f079a06f244fc07f1fda1814650909b057a339477f8d4d113e39cc84a82b302560fd469684a5096242848558c7f0d62187c7f7489f82560ab401f8fed1b26423488b85d919123dfc630842b0166227a6a6c12b1fda115422b845d213e39cc03189c518e607646a64ce59942426c7f68ce508ae117484f8e7300c60ab46398d4d8bb24232672cca121363fb484a84b319ca0af401e807f206e17ac2e3841b110a221c89d87eb23b234b473982ad211a17641b88f7f052a01346f44d2d9fda00f42e3841b110e1fac4478803110a44ec03f90370bd6014c2ce8cdb211a0d0c1fa894899cb01fc81b8fed021604bc739845d22f532ee194904899433fb46508eff05a20b5c82e90ab0d6252d2650cfed0256368482e82d325b642aa30fd42501c249fc33543b380aa1164985407f80fe0aa4854407f87660b9c82e8fed0c3e0ecc17e82a5211a0a9c739807f1efe339c84a407f9fda06cc19b943100fd32560e68cba8eb31194a0443b3992a0ecc7bf82a921523fb41528ca121190ece6728eff1fda0b5c16890ab20ba22d44c28d9319ca3bfc6968fed212a0b4482e82d72156190445a83b300021dea1d9c3b307620f1c1fc83fb0eb2532c0cb91389a5b3fb416b82d121564a5482e4ce599ca425268ac715287901fe7f680390b8e4a340b48837000e200403f845508ba4a1484d4ce599ca339e10b858499cb0a9484682a71ce60aa48548fed1efe32862ec883710022654650909e997700049354ca18c0201b4428846508a132561538e72990745a40024c739efe318e0978de88b1308542c49484844716344ac92cf0445313e69684e4988f450487f837b06f229025cbce79188e2e5c6dc4c4796de0dfc5a94c39825e13925a7c1e90fae18743118b4e985b1bc490a4c0d8f4a515a5abc56d16ad300e00e8013003650549744bf3977a50541934bbda02e08825bcc4232296168ca5849bd93ce32544de4a7196de2f740b18a70968316b42d292cf18f11b8e37184b109563e7a595c299060d2bbe1838aed85da0aca4c0c78b1302294256cc721083d2a1678f830694eb0a949ce426994ea09a45dc4a67859a0b1c2d6864507d61d6a528cdc90f1526063af875d2429257e824854689f31ed43de8c39280a1b9a178d30905e2163225fc30709170e5c20840f1827200b42f487e7115644844698c7709f2122c07884be9283090ca54492d872a0c1a449c2d120d1216e12f8b9287730ee45fe47d3855e1f4a40bc7d90bae1df433086a11a2a205a42bd19b01ee4c1a415c00109c909ee14383a104f650aa40ec6ab23f5204e45392788fa70aa4a6047b3919608ac924476da9561be23b3c63f28851d2e9848ee68e773a9475b82d31d411c8601a8eac8e2f098499c46efa8762cac65b46e78f4e4daa2ffd4691f1d17e689a811288cf)) (q (ReplayFast.packedGroup 6 0x222c127820110a623a44c4831b26da062c94b870510de21c44368861045e244c1a780a10c5e0a32375c41d110e1fac44588e90dd6165c8ec4ccd88ba509a3f8c2071e2d1bb63f89252884318fc210453588b6015429a45b18b921bb49168908843308642d84cc59dde3ffa1a3cb1d0f750c5e67983171322370416a8346992b192c49b92d31bea25042c64295860a0c8471a94d70296167a003c315000e0a5248cc39126f638122dec5bd1eee252c3c8449f9d9a325417888651e4e4cec716805508de4ee403a914b08463cf479a8011002616942d3833d093e47ac25c851903c220bc41a87e711d210fc2cb89189977269c2264c95884a3ad2630c34305450bc6255902105e20b5c7974c4b8d521392178c997096243aa124c24905e105e611e8178987b05fc64a482b8a7e20aa60dc5c51a7d2fd60bf9072963b15e461e4533846614ca0e4c17f0391256e0bf895a92fb0d44932407d88d201f23e9c2b10fa525063da89408e430f24666468988261c82179c06505e503fe34480fe84fb0c1413e40db808a036c49fc21102fe25f2497c2611e9a00046cf46518ca238f20aec16702b912666e58498921b531c8b148bb82fe42fa299c2430a65224e2ed948890f34574246485596720b2a2f8c7b3266d14ae0f482632179141e28380510a123ce2283c5070a2a3aca21cc5071c7d109e2138f570a1240a2213c5070a2a3d4213ec2fd04fa19aa1ddd1190b7a0a7c192427d825e19041dd8427087247ec94a827d0ec6418432082cb003234d42954427877609f432082cb003234d412e847925ca0a8c21382b28a571d8c3c38cc505650eee13e83bb000210e468a912304fa4a5432082cb017e10e41dd8d15056636542958131127d14ae00091f122ea1e1c2958854887309f469a800a8753190469a94ca84fb06bc2ed864104fa10e443c8d350efa1e0c2f885bd0d9a0bf41d4443985fa06bc2ed843911264c5ca56489384fa176c3eb86410efa24bc00b87a1025e52b4165801f1fca0e4415947b986061ee2408cb1d24162fd23dcc30109c91e5e4498ff88d2f098c97446558f9a1f545e045ffa6c2514a238cfb905a63daa0dac03f024a4e6a028c4711f4e01447de84b1036912ee2328477898638520dac1b51ead0bd602980310b9618d422e85eb110a509c62a894f0fde44ec34b82571042336a0dac2f51c8a11c47d380511f7a172c0da845508f2119445f8fbb1f5a221c2f4881100aa1fac34a88bb1f1e0df44a741b5836a11dc0958eb8836b06d4272447780a232ea17ac47b036a30e2134cf770c4d01f62618c1a80a33d5c03e812b1d7211c47d3812f1c8a11dc7dd845d036a0bd425d800102163efc34a830100a209a225dc471097511de17a81b519f21754a4092e51b7a376217ac479036a01f41ef866b09ae04ac75c812f1c8a04c40908f5719f23eec2ff82d11ede3e6c74888b505ea38a4125801f00d101f67ab84711f4e06d423b8e450caa0dac3cb8eb90b0a19ac27283df0822115423c83071f7610ec14b82e708ca0bdc7d6807f00aa0cac03e890c8f2f3d5c3cb85d50f711e5e7ab84771c8a3eec2ff81b50cd61e5c16887b91ede3e6c2d283c912151e5e0da84771c8a3d5c2ff830705ce0b447b7465588ee39147c782af0f2e3eea23bc1b508ee139227ac66b07be505427a80e088e3195423893670cab195499d8e448cab19543368fbc8f7306d416889611edd1e5e3dc8f8e8cab1e5c32a8eb88f2f3eec3dc8071056611bc3cb47b9854a17fc7ab47978f2e3ef48b285a51eae220c1698f6e836b1ac47de8f570f72312c0da87d31f7639147ab85ff054a3e3c7d3845d05fe1ac47de8c611ede192c9c08fb1094e1a546a4832b075601fa625cd3918963ae269ccc611ede0c146d04c619eae1ac41698fbc836b06d40318fad18c210a47ab8fbd0f7206d4680c30509ed06d623b81b51f5a31842148fbd1eae4a143dcc2d71d7106d66808eb908d206d43dc92851f4d34062348f57036a1ee47d3842919770b5c7de47b9860a33e46258eb9007e1ee422a89c503aa07141828cc88f733d5c1588fbb0d261ee2625c655189506d696b8fa7082631847d684b3036a3ae2630cf571f4e00f41588fbb0b8e1a4c22b8d3f11ba2384471913b103220e49a388c3054e0ab47b18f8f10c60cac1a1807f233625da625c6b11f79204615285fe8f734c3c1538f6288ef1ee423b8fa68f730a9c3dc8fbd013232ea3dcc09908aa3d5c16b8eb9007e204415682a71ec61ee42368fac902312d42538eb927363ec23dccf8f007a174c20d888522761a5443182d705a6352419583431d723dbc931807e8e5700fc9cd45ff9ec61814038872b0bfe3ae416b82d11f7a3e6c7b786b10c8234047d3845d189a45ec16e810b037917fe3958f630c0a01c42ff843b1f7917fe09585c7005e014c2f582d31ede36847d3845d0c6a1674442888f110e3e3c2ff87b88e573d8c30280710e56204475c812b08763ef41698f6f1b4212c47d3443b8d6210ea408c5c7005e034416b82d119de3ef47b7845d0d6252d47d3472b8d26196c7de843b1d720b447b794b5097712cc7d3443b8256139419482b2836b12c42528fbd1f62130c63f407d9f4e1714018807108aa33e42f4805518963e3c630807d021612ec75c9415036a10ec3f3888511ba23fc20e93711a7e12944bb87230d26) (q (ReplayFast.packedGroup 6 0x172c201930f0bd60bd4a3986530db50c460058f9905a63da417b8f9708ba172c253865b1f2a269c32594d31eb50bde14586b508f21392145c12b1d56002c7cc82d71e910a2669b8c1a80170a2400582451c710a26005847b1c7109163588c3883eb176c4b0400b80163aac038824503ea0a9421d41f59f0209147cb800b1d5601c4358812b0cd603841ef84e508223d2421d84e105b6236c25c82f71ee60cac946882f0fce31dc2328f9280173d2433682451f2e3e4422e85c700e207a435884b30d2a002c168917b18aa3da47ad80550c820b9c7c982a503ea4ea46a48893278909164bf8f910baa10847ca82b105520a2409584a504890a267c88f491d564b64122827d05a23da2122cf5b048a115444f4245800e3d242e98e3900a6193c0f488bf0d2a253c442913b0d5a0abc7c08d4906de1d144318ca11f2611ac3a4400b882638e41448f5b0b3a3e040058244851338e47a488bf111e20e494681e905123aac1688f69116a0b9c3208019003e0a9494a8f811a920cac2ed83bb1ee50a2671c8f49117e223c41c928d0216221c3f588851122174c5c588db0516164460593ff0bc63e4c00388db1ed207a40709415062212e49188f9527460a242678da50d5e179453c93c3275d0c460368723089e4884194853b1f020df402b87e114f50a2e7b4810b0d260a247ca89ad24610a269cd93a300260f7c3b38da5295d091671c8635111e2e2c44387eb1006221489d845d0b8a014c2f58cdb06861ee44a4400b9f221154194810b013238e42328f9300aa002c62a85d31e91002e0038329060a0264122876700150916122832884e3001c005424582564b6211fcf1b20160b5c8724237800e21520edc08903b507e61ee83e3162d07d63549242835b06b4a148a5b06ea29aa0d6d4c9151104ee34294a282730bc487b4007846e001a014d2d50b35001e01481ad2296001a014c23f0276158409d823f000e0124021804700521a4c0fc8007074209d43588cc31c1e322c67a8e172622014c0f0882f10621fac2aa845b1bda21946fd8407014e1f9409b81391b1e4514703413b83f2001c0248043008e00a40d683a104ea0f9c1f58e150972091464b8c5f1996348c9fb805303ea346c9ea88651a06345c052840502750916003804700220f9c1f582d705a60b1c64f423fa62a00441f383eb058e0fa43de87ab002631c40038047035a08fc1f2925f048a4be47ea4245800e012411f866e846f06b49dc800683f3001c0d6936683eb101c05387ec835b11bc003417f8e0a541a03dc1d10b6100260448091004d001e004800700f60a2c0bf8cbe80f7001c004807b190e0c4400380090512348a003c1ad000e01ec0fa8245046e0fac1568c5f03f2322c1d482d118cd07e603d8007055a317c16b81ad800e01ec145817f055a315a003c00709fa001c68581ad05ae36b20d6c00700f6142a003c3db0622001c18a800107b6026c65781ad2629001e145817f000d06b600081a707ce0fac0d681f9096a50ec9ea82d11add07e60e882d719ea0cdc2898080835b00dc34983a107ce0fac69384b5284e115c0fc8d1719964fdc4528d2b283e341c1a2832d04e24e442d6831a800f06b43df80070672331a138c5190a4e347c9c586c510b209c2003c3a10bd632bc24381ad0f7e0a2c01e88c302fe20bc6638ca322760d14003431580120e841438315056518be2e292e08b634fb46f4431580120fa41f28a55204a06b406381f5062a4fb4631431587ce0f9459f83ce80f732bc018800907420fa41f28dd500f6121c0d687bf051605fc65f8cc7194611741998dfd115a450c9bb8ca680f700241d08caf00e20a1c1f483e5062a16c4085800100f61c8c1ce82b28b6332bc0048dd503ea0c542d8807107420a1c1f581bc8b630e8422e80310d2633340688cee8ac31ac469343159a460b446b58d3505130b5c70741f583ea34d418a82888a170c4463744fd851605fc6534311825e0c42249c47b1a5d0f6e0049190869f29540008cfa862b031c997407b80a600c42e285eb08ba01ea0fac1f505130a2c0bf8caa83f3115c68b80631bd106b61a78288801306b40048d0e835b00242d88cab001216c416b933d1b8500262d88caf048a08dc1f582b11a8e0abc3e9810b0012325c62f8d0b035a17541d484211a06346c76481f927ce34aa0fcc6390742014c2e78b6118aa221422a84591122345c67892311a3e12e429381f8835b0e8402983e707d20fac69384b525823a4c16382c908aa116400c801f1dda345c6c487230e8a2cd46838d2b0ac2241a004cd4702161f4c15782b10b6232bc1d083e707d20fac27e800905ae0b446458dad1ade4f5416382c90dde006400f917b1b12115422c8d8f1dda37b41958745166a020470b850b1c0d0026a008caf07421eac1ed823707d60a246638ca7090e330c62b8ca3067222348ea82d3068a06b44178455193e4f5c18a8cb31122129c3188009092637e227ec2b10b62351c08587d3055e32bc122823707d617541d4842109fa0a246638ca7196e144419c93ba89fb0e8416884b318ce35648bd845508b2358c2fa93430e8a13f46b945b1818e0d3e0bf828a86370b241f583e5258252f46b7428d8bb640cc4ac424f8e523372100ccc521a105c62d984a081e7130c8d540a18a2e00ec20186bd026e12d42d8890901e605c43ba8771110a) (ReplayFast.packedGroup 6 0x2cb40ae8a3d1346278497d88cb11da231c47c88231192207c5978aff06fa0824598831b15360e9c208415d965a268c4f08b2f072a09ac0dd853b16524bec46588ed118e23e43818aff02ba2a6c2c58b310413362c28d415d9346278497d88cb101a231c41188c510d6232445c825f12aa160c0668b3128a615cc8f68229045603ac07483c9041214845878ce102b90e9e1c48aff124a2c2a0ddcb2f136a2cb44d68b2f163e152c0dd860d134627843e68b7d119623b44dd860d134627843e68b7d119623b4462886b04be526c8db869d04a22cc43ce83c908222bfc5878a9b065e0e9a4ddc83f29362cc24dac303165e26b658b89ad18c906ee4d189e107120e5458581bb147926b61bd8afe86e70dcc52d836d14991b4682d86d086e70de41b98b3c8c3318645b449a3a4aa268a24dc3bb0ec2126a4d1c30105fa2c5a078c25b031a1c0c3e58d5f25964a2446488c500aa240c451818d0e06096c96582030f964d04457884f25121aec305802d01e2326a0d6c36b2a3206b2301c3ab09b516f695686030b792626177830692c72b04638496186560ce403f495da16626ea4acc73b05aa0b5c7a149539fea153c7fb468d8d1a0c1a4a6c2071ea124f67fe893d00a20cc403f493d866624f21d3c1df074d252e47e833d12933d9c1688ea88d1b1a348264947a3420e9c0ef8ae88873473c21c8050926f109c28382d105ae24da49cc907261124de7b68509210524660af800a800f001c48c45bd800e16f2146c007051924ce0038c94852b001c14a492b800e35a2491c0071821244e0039086921f001c644490d800e47e2315c0070c551d5e003875684d3001c1344909800e31ca2c4c0070b11241e0038b3891b7001c8b7476d800e1db2111c0070445047e003811e88cf001c23346e9800e1ba23a5c0070e950866003821889b7001c26d48d3800e258a167c007059d0ee600383b888c7001c231449d800e1272345c0070d1522f6003914c916b001ca3546d5800e1b52458c00715890236003808c915b001c5c148a5800e5452449c007290d22360039312910f001ca3640dd800e0372438c007121d21be00394b2904f001c413486d800e53ba42cc00712191a0600386808343001c0d04651800e194242ac007199114ce0038532909b001c8b14817800e525a407c0071fb918ce00386328ffb001ca2d47ed800e4eda333c0070ccd1f8600394208f7f001c7d447bd800e51fa3dcc00729091ede0038f7a8937001c24d47ab800e50420a6c00702991ea60038e288eef001c9924003800e000a3bac00719a11dc60038d9c8eb7001c6ff4749800e33aa39fc00723891cde0038e0c8e0b001c89c46ff800e1cda377c0071c091b6e0038d528da3001c68e46c5800e268a357c00713691ab60038ca88d0b001c3bb466f800e25721b0c00706c1078e00381e28c5f001c4ac4627800e254a312c007129917be003894a8ab7001c2ad45e5800e251a08cc007023116c600389388b43001c2d0459f800e24da2cec0070bc9166e003892a8b1b001c4914561800e22f2285c007116113f6003859e882f001c20b4431800e10c226ec0070da1133e003880e894f001c3db4487800e1ea2203c0070eb50f9e003862687cb001c31243bb800e1632125c00704950ea60038fce874303bc2ff43938672014218fc00728fe007ca62427b819a2b4212bc2572515019e033839b2879019e1cd80070de61f5c000801d0a7e14f413d83930b1a1d6c34087630ebe4e7495e830700ce0b3490c86ff23f20aca13dc53f0002007418f800704f61a0495e829b09b90e4e29f8001003a0c7e89884e2829f0f9495e83a9000e053c1c9871507ce50f437990470d9a000400e87a9102d053e82383a10d9a4c9c00383a1208e0c7c7d58013029e006c00f8fd70d9a0f9429e81971ac20e4c000801d0a7e366ca119235059a0eec675830f0ffa50bc724431f863e0e861f292bd07410c7e823831f0dfa101c1538d60880f101c2eb85df07ca4af40808d610e2a000416d87dd0a7e467429e8d9b1afa2b3a203c3e5257a358400086a905b50f960cb90470726000420386cd0a7e1d041f284872162312c453448784d6065c6b09047015a443a1f2d0470d9a00041f287451ac20e4c38a800102020f6490b82da87cb0f3c19380ad07c9101e1f383931a2a25a41f5c3d907d304041e843e7855235821f2c26318050f6e131910e877708d488743a99ac2000416d43a18e2a35841c980011ef20b6a18ac301062909468bf860d04a10c561c4831513e62e7494382fb16110c6e0668c6c862b0e5418a8a7b13820bec9438a3a862b0e5c18a8c2514260bec9438b24862b096c0c58705062a2db43e68df318290c5649289e9250e0c4617d8afc861f001c1318cb882c307fc0b08a77291a292a0b0c15f02c22da217bc92517190bd6003852712650a2e00385d50e7e1ccc30e894b002e47da005cf4900163e6414582d71d550a2e14589971f210a2e17a8e390516002c7cc8f4905ae3aac01f8c4505ed016e2f7805b007a09d42e58403117e4c3c3178695110a194c16987e72276234c467843d1a22218c56b8371061e0644426882c85ef0b4c7b442f59e920bdc7cb831108ba1a540058f9905a63da416b8eab016e19ec17a8f5b05ce220c1a880070b6616941528d4912b21bea17ac635110e1fac442845d04e6)))) (q (q (ReplayFast.packedGroup 6 0x35d4135838b1fae511c00f87ed25d64fec15092e708f60a9c18182fb168a50fc67f844d0ff2115c5d88a0910222b320f3c4a3029e1e240b686cd1a121e1447d83cf063a4c5c2eb824d09b6260438f835b0a56079ca60452b860e26a404882b289b71ed4354898924c1093645285a10d520932251c6cd064a128c264c13102421fb2251c78910ae05b420a4353946628ac1bd8a26840b1b341028353064d0816102835380262282102c3c90bbe1b3413f8353150a0d4c366832507920eac2ef8d090f0a1dfc13f88a713022b046d7835b0246060c9fd8205060d0d4e36683250bbe1e143bf827f2066229c5a08ac083e703840b6c6cd02da0f2c193941502da0f2c0f986cd064e007ca23878501ae09fc1a98b4109450d4e0b683cd07963f5c3668bbd046a511c193801f03e62d6c8ed832313020d6c17c83070f0a1dfc26d8013003609fc34b80d709aa34bc98b85d7056507ce0b686cd07960c9c191801f0f0a1dfc1e681f306aa136c3a582c18d523fbc27041f38d9a05b41e58327282a07ca150c2e9058d07ce0b683cb1fae1b341938013003609fc34b8785079a035c3668327003e004c13f8b4111420b345a280571fa505b636682a10b4a05b4193801f059a50547ea416d8542169436692b10ec607bc0f982c1099205b2160c26705f60e24449416d83e6035c1b5816d05822dbc63294f5067f15e45a842c18ec64e1406b81f3073a0c74366850110aa0d548ce836b0db20b0463287c320da29c42c788c912061cbc3cf833f02c62f6c8c58bc6867f29bc8c58a6885831f0c83682c110be163a160c3090db20cfa0b6c1f301ae0e741aa835302d907ce0f7876325620a842eb85a501ae1b3413f84c903e60a9c29582c1296e0c948cd80131a5e1514956947a8a5710443b19385060d07ce2088db105660c1c0f987d906b6142635483ba8993098c9158b6728b9112e07685fe8543035c98b42238f061df42ed80d90d550496264844a81b31b1c2ed86fb01af1bcc00b877d0f1207a406b8661235a0d8206bc7d7002e1df406b878903d21bcc11140d7802e1bcc6de4087860a00748194017802e1dfc1e586f10de61f5c3a387350e8a18bc33f809d097e021c13280d901ae0474092820f102e0acc7258704813b0b743e28f1e810f005c1e5877f0c5e02cc39a87450e8e19fc03384bf010e25b489893ed02161d1439192391d32113467f809d013214e4629901d006214d43fc40878e8a1d1c00b877f0c5e19fc25f8087025e454a043c7450e8e005c3bf862f0cfe12fc132898b0de223040f88d05100a2ef46d9873500ce03fc1e580b3079a1f5c8988087001e19442379199265a52f40f18f670a12419a0f1d25527bd021e460808703d6201408583cd004e0acc026806d0a6e150c22a846f23324cb46298cff1f7e47ba07fc0110ded02ce1758df4802f1bc437987d703d2005c3b192b102021d1c39a87450446485c78f867b1b8a12fc4c282650431005e00b8221002e1d1c37980b302ee07a43ab852b0112187415082b281671cd400b81e90de626145338fd4802f005c3a3812b082207a437987d7055210d4183898905363ddc11140178c661d1c20881e9002e04ac37886f30fae0acc39981e3060e30b478f875f0f6e193200bc6330e8e1bc437980ff03d2005c092841122f202cc61684350d1903fe09285ad0ebe45e439580ff247e12fa319c747270213bc17380b70c6645e4159498b847a086a3ced1ff289a1e724c0c7850efe0eea42acd19230d1b76131821b100a08f436e46098ec618222a3c7d71301113e3b18d9880bf017c98243b582ee0c3a0a1c197061d047e10b8792813b05f404e89990422011410581430d5a215204ed3ed02fa3f541068213013a0ed4629409da7da01042f9809d0286047a1dacfd5076a151c3ff86812392113c65687d38996092a2a3ccff006201c416f844d0ff2536c2a393eb034e152c391937111ba1f9c9de8e1485bf1f4c16f45479006238c3fd87e70b8a2d2463b8cdd1836146425c87230d262e642a3495b9fc623dc65e47ef85fe262a21ac747045308a43bf8305003a1bcc7bb86f1206610d44ad847b0db64c34a268dcf074e0a9c4e2939c886b0c1400e86f304523ddc35887dd0de240cc91e87630f5a28343b081a10bc61dfc39182012172102c3f78ad284531bcc37887dd060a007481983bb0e22229c3588435247e0c1439584f70452530221ac711060a02dc27b9179086a5302146c77d0519162626e94150b120e4463845898e9e1c5419243b9877229e218dc20f0b110bd623d82f4824f1b6c093801d138a11a401f8193261a0c6c70a49e188be45924e2c46900c62712351c6a3260926ee23d890da2f21b6e05980b512190bd62938dd109960bd22adc7130e82156c29b44818db605dc948428b890216dc1458eec927f1ac41d6407b825e01ea355c63d07751a8e02f805d127d18f63518dbc87cf1aac2ea881d25ca36f431e83e68dd7173c37549b58d6246ca4d6c0370b962be21abc35f06ae53024aac66b0f5650f247cc001060a46dc52e4823a22e1a6a3cecdcf074d1b761d392048a371b745d1448ba0321d2a1d3c001003a0244044830e8637000400e84cb00c60c3a114c2ff0545082616289f682bb057459141bb872e52520aec15d24aa2c5c2c08a9b0afe122c598415d936a05744d1830682bb) (ReplayFast.packedGroup 6 0xf47c684b100a20b04447883905a63d9c0cd82bc8acb02dc44182e727060b1c3908306808f02e40239188825338dc20981291f01091623d824489eb1e0c1dd44738a7636ea1aec001003a168c2d6871c85770b4405f8f66835f11a47c284731f0611547c68f591f163d1c258805a825304a422a81af1f1a02fc4da8948835f0b4c15d8f6682530aec7b385650d6a3e0c09491a5094a3e1a094cf8305761ad40d78695127a252c335824707be13d43d48d09023a04a4356835d17f90aee0d78577057602fc7c64589875624f22bbc6b51f06115422c8f850bea32b42bb8935127216c4776922b18fa092a2bbc6b508aa04c427242bb9f060b5c75484b10abd06be35a8577035e0aea2bbcf670bae3e0c3a285650f12504c9b781b11f0e3e240578f708acb0b4c7c642bb9f1a0aec3a285d712e211e42cd877507f61f8a2afcf471f061a54169819b1ecd0aee16b8ea88337352449e83ab09de02dc93185b305420c9c68488170026066c35682ba8a8f00dc018803d1c3514de29b83931cfd14de726881b1c650f061e086b506d614dc06b83c1060a0074146855e87830dac208858906d61044299906d0a6e035c2bb943d0e1e185c3eb907b1a2a236494186090abe139c6a891f3109a338ca0a8a5d03c6357c92a88c911720f041c98e61096637021e0c3c1149d14ce29b836b01ae15dca1e870f0aca37243eb907b0132454c2c688d9250607c42a38533125636a22c6c36b0822162692a8af08aef159431485368acb13942c485370c3a188c2b2871528c20694203456589ca0bf42bb85890a6e181406b836b082229741b585470f8a51f42b245778aee162430283cb0a6e1f5c1b584110c9e46948fd9283282e17bc52e87010fa21a6447888f3119a2204646931d146e29b452b8a4914c219e46bb45898a6e035c3eb836b1e6515de29b836b01ae1f5c2bb86230e722d3c2f786688aef035c7f545658cf223e22afc01d0a8d036695680d9081d14de1b58411172e15e402b45358af629da012c1df056e0092238c2ad04e10fce5928c2923ae46bc1f9443585fe2c4a215c53506062b6c2158001145a10d49348301157d10d621a8a2d04b614d429b8adb0fa20c0417d89cf255e2a5a21acadd029e11c421a8abe88e32acc238853715b600041f889ce8a6f0c0c29ad255157d0a368e086610cc616bc14690c888e30db4554443586062b6c000842b939e4a1c17d8a96870b13fc0facd332335079e02581e702f902fe1c286b10cd64c8405f827d0d620c1c32082c90fb607d49e6438585ce09f4824889e83eb0eac3b1878f0d6207d2123c7a70f6a17bc8fd41a5860219c430281a51c2a1314343812b103a4d9c5a241a580020c1438b91b724aa2f32079c5f91b0d005e18286b505fe34044dd8017029e0e6ca60842b086a0a8a00bc1a5060a03cc4cb89bb01c2340417f86b50fba1aa418184bb0f5a0e1400b84710a6e091a1c2c471060a00743ee86b101e61ad44cb86a90a6a0bfc4dd81a50606340425d945f070a14de2bf92aa8a6b1a0452885e1054a0212238c6b105fe1f7435a8d01060a26ec35480f3132e12eca2f94c2870b530c123d2551771069618280f3132e26ec3ee86b10d6a50540708d0105fe1c8c349845509aa14e4a2586a90606213425d864728be14dc10b87b9034a0d0c1c882b306b20e1499691ef0a6a091c2c88470848f23744708853103222fc7d08f75048e3e0a29ac5350b2223844718819107222fc2ec91b88a6b144c87843859d321b8c62c90b5066e0e1c41a883110d21fac1c285910a6914de18280e10fba1ad417f84bb0f5a005c29b919d068d005e35a86b10fba005c7bc8a75123d14de3ee86b50d620bfc25d86470a720c14a0a884d0606102c99694bd04021414838453583660bc474d44bb914e1bbc99582b288570c1427b87ef137653020e4c0652895049e8e482a281e7119418280f30392049c108820b085653046cd91150a5e1f4a215c30503a6147a093c90901e703cc182941481e734043ee84650a6a1ad40798127060a038417f839107360854107806b0fa61892093cd0108ca1f7429a86b501e60e5c68084650ffe1f7429a842b060a049c35a80f30e8e1ac4152836b01c2373ca2684bb0a6e16242938a79045325dc84840f38fba03cc1828465024e53043a7822928ea03842b283468a6f11942a144bb8f7235848fa8101132e11943a3853d0b4212ec1b58c4b109a07c44bb840b0c3110d621a91c881e71edc07945358f5a1c4c469452ba7b21e2a02ec05d09a5094e2e681e10ef2094a0e4c1c90d464e8227ec02f238d09e613c84fc89b700e426d44fd90b221342f28c210a52157a26dc1e1106e1acc41788ab067a2414852857722d50e4e19b839286bf0d7c12544c98532249a251c1c3039a163400e8c3d01b6019483542c18b9e48da00fc0b30b3a007c15087ec84ff0b3ca2e424da0624102102c13109f9031606284a30d9a3424264813102423eac12583cb03464ff4a8841e78eb61d2402540c5840a03140f384a30f0a1dfc12688a713021c7c1ad895e849b1aa418382db0d1e412426f42058f1205b406283cf11f6128c3c282c1114903161fa86cd1aea006c00f80130792511c0f3878903e6128c13f83f90fda4fec15080c506b60bb48768980818b0314a5b41e78f1208140f9816d09461b340cb81e70792)) (q (ReplayFast.packedGroup 6 0xa3425f4035a2221a2499d803481531b2c86b4035806a3b140198f4a814705840054025909221ac012407d8df21782026c6b118fe06d48d2866b07be26d40958585087630ac26394150f7201a43d440418e2a44ca01bd05f1fa61ac401b83ad11f900de7e980a9084a3fc403e80b105a22d8444287e7112203543cb80370c5a16cc31f906519e20694833403796c2222c474888f1006221445587e70a220b443588149008216bc2d385bb0cca1d74210876f0f0e419411c9059028e1b5c4b19067006e153c83184f308ca1464092404191221f9c25982d10d620694833803720c6119423b9065014e153c057849120b212e42fe808e806f22ac3f382d11aae09cc01b815708ae17a4635851d009a233c05184b9008239741d9810d27d6043c6a14041825e07440208a8108f6124c61d801d028a129a026c04d00aa318c72e41a5a3e64d7428c906308ae17a45a4843d1cba013463141498d721aec83391f326ba1464831807b1692397206acb61111623a428885d30d6211e4315873f0ede1e043c387230e7216c437285ef034a1ae400e9214816301f47e986b1015210947f884b31fa219ac1ef878911fa14445b088850fce224405885d50f2e03540a48ff5271e15348fe895282933f4c2ea807d084a3fc425985ed1dd62fc206ac47b08ca39347f98c77169212e428c91f31fee488c4bd8ff481631ac433583df084218f47fa87a9271e15344a985291ca902a67e986b100fa02a4214897f19c64a8c33583df0f121e1c3d480b1182e3fd4256842b079a0f2c8cb893d06460d6c15940b180fa3f4c35892e5290217749518ce302520b444a59065057e419c2378278815304a47e9807d1fe202a42e985131336223c41c80b103c223f2058c12905a2144c10386b10bb617d482c8137066202c2054cfd30d620eb405440b18966107c12085c508aa0a2c3cb40a99fe201f42598fd1014a305c054855302523f4c47e82c111de22144478fdf1122201c06a810b016210840a440b18d62169c05841499fea4e3c2a6912512a502c6335842b079a0f2c16d832281533fc40948fd30d6201f40548421234a16fc2ed866b0f2e23f4649876f01623f4460b84b30b0e10ac2a683cd079621cc9fd82f9297902c62a9894b1dee230a054cff100fa04a489480a911fa16e4442888f112220e40f08fd11fea25ec4778ff71fbe07d460f40a9927e3f4a03ecfd309a23c0c26d8f0f0a221ac40588421234a18fc2d185a70cd63c2c760876f1e020c9c0a4894b133e388403e80a91e090c9e760803d1e1e120c77a899f0d7a3884376807d1cf505260a3808f1a1235d41a183270796052476b85b725a238820a4c6b106b60b6c1ac8205093902c67878f030d623ba47838faf0a0e04a47608639016214444d7888511162244474849512f615347848149224a140477a86650ede08e2283cf031e1e3ebc2dc888f1072078476044db9d82176c2108f070d6213443338f031e021e246e9862f03624dbc77a80af1e11134635892a30cd652049728f010f0e1e2476085dd1e1e11bc21282790252141c26d8f088893117401885cb108244ec40c88dd0836196c2aa42958ff6221498580d1083506760ce802725221124a3784d281f70a5407d88ac83bf077c97f4417a2b2032c2688416841712dc21541e983d2481c05b820b042210240138ddb05d20f92091c123093117e60059089066e0cb47f0405d80c601722fac6cd018a1bf22f2c03d2839175e39486ea8b6f2ed448045ab8b6e16ac33445cf8602138227ac77d09e9166e000892c8b271a948ef45918c5234522c6c559001515de4bc842a8aeb05f42ac81288acb144c9ac455f841a084c125403b807a541201cc03b0072320223ecd7902fa002a230cc8f0441109e4ac873b1eaa0b447b643f78e9a0fda0a8c1511b4d0f56190933306490ebe1dd83af0b390ee61dc8d4884a7118494283d504a6118492f8075204e3cdc21382d12105109e23093c904a60f549b4933b2296004403a925f084616949598fb52216441c74b9027273220bc89d82cb05ba0b9c40a905087ab11842938b7884a7118496b847d2792118494280750846168c8a5800f08a2149c2af80110b4a4acc32782531d96219480f84af084e2534215877918323f641e582cc84a74f24230928500ea4da421185a32296003c228852725660b5c1ea8f350a0e094a2afd02905ae3ce223ec461250a01d421185a32296003c2288527200a0b5c78a446981861da406542539d963ce47598e2b10ca1de419e93991e5a20d431888e904a6164c3068b5e87ab12ac25b88651e590bd674b8e4309b63a7a15dc3af07a909166988c5a835f11a423b419b88ae509a094c1291d523d1c16b82bb1f1904a60cd8245025211f415381ae8253265c7c1819b08aa09147c684b11e8e22fc44488e5025215942af42458d620f7c33582f51f16091471b89971f0604ac2c280bf282a3d1c11192b119260c9c49e899e85eb11e40cdc9b5132e3e0c7c684b102563d1c0cd857711ce206445f85751f120b7c7c5863508ae38dc7c289c503aa0bd22b2cf470256265c7c18f8d0962172c15982d31ece02dc33d85651f024c243174577932e3e0c7c684b11e8e066c2bb812b0b960b4c7c08f6712e202dc33d862f0aca243415945659106159431693830d264bc22bbc2b10251066e4cb8f831e8e) (q (ReplayFast.packedGroup 6 0x50c0b6c4c90565050e000814324aa279c57d928716b1050e0a1810303a21dbc080850702ea098c000801d0fba1674823816d0b4616b48e48e0082db5304285925503e24efa0a1c1030a7a141c0ba861727fa1ebc92a8b53104a2d5a081c16d06c20d740e1810309b2050c0fc829d0af62d4a14ecc650f9a0a1c0ba81770002007414e92910a3615ec0ae853716e50a763ad81f124f507e60a1816d09b21f341b081c302060d74143817502ee000400e8b5d0a9e4a44632830f053a0db20a1c16d09b21f341b081c302060d742408287076a05d40bb8001003a151c29d81f906f62f7c5038b1b17ca1b844ab8b95053a050c948853717a90dee1bd84d883f313640b683b50902151c29d85330af613643e683610386040c1ae83b502ea05dc000801d0a6a07e40ae8bd713fe2e8c381829d0286483c8358463252202f45e98d870cfa231446b85710eaa1d445ec8bab0ad6446466c45478a8e15ec2998bba8a8f2f0c1bdc37b18c914ce130879a89b30ed40b684d917fe15ec60344d986c2070c08180010ef60d7426c8b6f06ba070c0b686f904c6151c03285328a8f0d740ed84631fa913660ed817704c6000400e820d02321b1483580bd08de2d1492a8bce8903136424083b50af6319429ac00113fe2d4c5ee8bbb04be1b7c29d8c5117ad136624083b502da000426c853517862f7c5ae8a070a761b8412f8c5117c914d62408c648a671f0414e90ca89b312040b68c6517dd12061ae828706c20ed40e8816d0df2141c0ba8177000200740d38481052e0a740ed906b02864a4405e84d90a8e13cc29a854f0a66288c5f78a83166514ce1bd86e10a662f0a29ac4d9000200740ba817709020d7414e814325220a5c143816d09e614d461a8a230a6e2cca29ac00102da0d741438481052e00740ba8177053a050c94884d909e6153c2a3846303b61be437085348a9f2dd44f785371609151e5bf8c4306f62f7a26cc35d09020a740e8846303b60a5c1b083b502da1be426c87790a6914de90e8b7c8a6b193c16b89908a67193c7958f3d1c6201542e0846f1e4a16a44a744d98a0e00040d384f309b2146e2bd89eb14320dec4ff44d98df215ec0ae87791e563cf471880550b8215fc4a78a831e4a11bc5dd448182da2e8c2bd836d968e53641b6837b174d0d760e8835c86c3074428388a90a760d821dac1d10a0e11541da83618566366c0cc8360876b115495981d10a0e11540b686f902ea000400e8e77196a3c4c2a0851b1a96120470a436182ea05dc000801d00da445494883b482db0744000801d06c2065c1ae829d02da0ed21aec507056505b6000801d02ea05dc948896b06c2136429d845506ba141c0ed829d24420bcc183906b25621a4c3ec8593017a14cc0b681230bbe03545a2844d0ff2348467f453382ea4834937848f0b3913660ba81770002007400a8541053a483c2318481256232121b0c50709b20acc2a081c309924ea4299820d03e20364842936306c21e4a299d3a90386098c000801d0eb61b14285906b0b4616b42d780bd0ace4a0c8fe44d984c614ec28381750002070c15981db09920c1c35883070fb21a4c22a82bf09aa4ad42cf832109b2208c106878b0a1611bc2f1913d0d36049467f8d250899136626c850b041a3f52264c001003a1322283c4790a0d040e000801d0206249a28ed29109c5141e00086b509c90d8600081510da61b3c1b084e489fb153451444f38faa43d209bc13702d1128e1c8859083b700042514195832a076a26dc0311999093e2e1824e89a30b9c37440c18f6e030215fc3cb057d0a8605d82a0895b088c0b644a7860a14ca123c03d09f908c6350824682f308c40bc4429847a10a2210c23d08410d761c7835c893b4cec4b74495842a236a249c405182512462098ad88907204c1dd443d8fae29421d1c7b7074510ee44383a8885308c445a442184621b5220fc5891a910ece4bb89a2875b31c41ad83ae86e30cbc19d8f44865b014403f832d12790d269c88d9b29810c9ea338fd286470fd4092c48312c204947684315819a27a2166c0d30aed0b0606880d313ad0a2e17582cd0ebe0eea0b5c16b0a6a29fa051c0a3085505ae0b5830113820a2c53d832314fa1f2c17d83151476104433c80ed08564bbc90582c086470c8c1458327097e0bec0b54327860205aa191c42b0afa29da160c64f0e42298a051c17d01450afe93f830502da4a4a056c0ad17e50a2e181816b94ee05ac2bd8a7e82d705ac53b83c10afa10aa0b5cc6514d100d6145803502d50a365e78a69178a52e4589428b88de4acc01a825305fe4cec8a584230a8253045cd800f0026168c15189510d521adc70a885909a500d6237803484f3314c7e981b3084d00d69b3933b2772265c959803504a6108c8a585bf0b4e003c009827905161f5c3ee882b0a860a346a48dbe851b36fc6bf83251a12385427281a304090a2e83c882b0fde530213ccdc90c2e1c8c5f88b5f0a6e09e4453907918e2069c2f3891d0d7d09e63eb857b17f109067118e4f05ae3a1a11cc33b06723d520faccf717f6294c1bd8a8e834b484c38c80ac82c305840d241bf837e2bdc5868b6e837f2c1c57d8371163106965c88b5906e22faa0b0cb55168505265198379159105160568960824b0cbc75f40d58a8e0d24728802b1d8901ee03d803480bf06fc02f40b1803a) (ReplayFast.packedGroup 6 0x1b5c2a585010c2e134c2ae8204870b108c8a585a31b550dee1788d0c848b316c1228c9c86e300dc1d891da86db0004182816b0e2e06e440f887b2482436c5e641b780f206da19ac0b10781037618080dc859f0fd40a388fb0756084c15082cf0641028619a80a086cf0c144b943619dae40ec25a903886bb3c3405f803686a704ac0fa432fa6923fea196c33706563df2194c6b70fc50c661bc836f15610526553835306fa052218bc6f5062b16cc36486cd077d0c4e2bf816a861f44c420342df825634ea168c0b118790b36070824085631594094403980723d2a14ed2ad090d070623c82de828b05141c9414f8abe1e4a06ec0dd053a053c4db81950fa22df495281c0853b037414e89d281bb03740ca87df072e0bec4d0841102ba27e448d8a1a81bb03740ca41f9923605720a7c14f073204040fc8bb70afe04920fcc14f07320bec0ca815d123635320a7c14f05f6274c0618194829f0bec0ae82b121ba053c0ca81f9250e27e41d289f4856307fc56f4195832a2bac14ec581024906560ca925517b506de12f8c8d0f6606da0cac12505f606542bf8c40832b05740ca8a17097e4b1461f427d8df211c20cac001150e0c045ed819506023302111c17d22c204a2106c0b123e906561bc8b7a80b31ac402c819483eb19ac11180e083b304740b680e2832b065427241af98ca2c420cac29d08e105ce65a85151c7505be03188d2821302c4131819525720244689400380061392003c7d7169e5162001c0d70fae1ad435480170d62460c3c9843d0ec20f341b582ad05fe001c8b3816f0d6a035c358843d07360a943c982ff02e61f5c106898527da000c95985e08007007463c808508860424001406b80d6092a0b9c6b101ae1e4c10986b5230610f4156836b079a1d8400b86a90fae0bfc003916702df0c5c00b94791f6e4244437893682d305f46528128824b49545e3812506063052092d255178e0c0450780dd85f6030e943815c817702ec06184d2815708f494f400983aa241c004407f80fe39b4737407f88b2117484e40618862150c2a5855b1b91016604c832880a31924611403f803600f64c882d719a5009e3258e1100b9006e817933b08f643ec00d81a703a207640ea8051218e0e4c02c910b004e0ac4886845722024e4c29385af1ba2132c3df4027a1f6144c47b401b804e43ec00d847b025e4e9c0288f3f007a264c15882ad054e443486390570bb220bc41b87e72276206401f910108ae344420d848d09520b440b9403f88f606bc882816f271a442a013c01b08f64f4423d801b007e264c0d3800103a207640e281d5003a1b6c02890c7004e0e4c099816903fe037200dc01b267643ea00dc01b00a2018482b80632202174c15690c7070e20bc41b913b1032218c1a2807f03ea02ac09241f580a214341c2910a8037006c2f941258562443207dc5cd241102660008305013219ac3d5876704461cd42a285291712105204cc3050cd60b341ef84790c9e07d43eb861720f6372468a81250c7e435c18080fb013209f44d182dd06290266182866b0fae11e404c800106320c4a13ec46f12ed03ee182866b07be04941808479059a07d46e487d720f618fc86b874f081e345404c827d0002129c13292b101f60c3c6e486170002268c84882dd03964fb425d4315860a4cb4000858115690c4e17e84ba824b0c1497284790cd60b342d581f50da217743eb8dc920f60f7c26b8da90626049400084a7082204ac7d789292659049623c83050cd616ac0fa87d7059a41ec6e483df09ae36a46b2831325ca1b442ee8d150002193c0be897707660b741808121025604c455a932d078a22c4069812483eb0b34000827d06020c547a68001060a0bf409581f5006d0c56182866b04fa0004253812b006d0c3e2378928859b02641388305053b0a743be878909f21bfca4f429d860a119a0fac05703ea5154623421d893e3cea108c577059a0c520fccb7b250e27aa0edc3f9060d072e49e832d06720dc20e0c2fb02b90696213851319fd05de13381f1256e047410e41758e16335a0b6c0010396070445d415181621b720a1c0170a89048e058851e823b084405880451226090c08e8bf482071f0445640bd92c204944c8832f131902c60e980b105f6074428382b3017a048c058826308021e940e1858b02061be4181800103b64ea40a1808f2236167c7ea92bb0116142c0a89084828702f405881db0386162c18182630b66199411b8fd48247098c05884010f4a05dc000801d24c21c9c0ed90bc817b070c05883c7028602f408cc1a506cd02f60a18001003a05d40bb826302324a4405881c3078e167c10682170b16040c28386c520d602f40b6830300021be400e83fb0f7a048c8ba85e108de15020b6c0b10b164b220a1c0b1000200740ba817704c60464948830309c614ec0bb8263023202c41e3820d03a2162c2838001003a0acc1fd850b0d8a24c4382906b10e2473405e9354820702c4181817502ee098c000801d257a14fc08140b182da02c2081c51d023102c60e181d10002141c08180b102860404131814f07a2167c86582b30d0a076c7ea41438206141c000814302da14fc29e81f90163035ca1e80b1241907e60ba8177000200745bf8b5d160a2d945c087d504c210bc2b68b75170a4a440f8875a82db141c0e881c302d9050e28381d10386))))) (q (q (q (ReplayFast.packedGroup 6 0x244044830300f6018c182801d0d62017c102818324ae1adc0a7877f148e1d2435882050306495c35b84cb0ac2460437a41999d6a0b5c7dc4193838a075421483ab0542092a0c1c8291aa904c61d591770756007a088c07b0d621aa435b81110ac23f5403082ff00be07140ea8e0b046d044603d86b10d6a524c031823f0e5206646a4802716dd01ee03d80cb854e0054030407b860a038417f830300c601c406383050d62005c67d81bf022603b4404880d0222212443e931d0bfe1e6427982e3057e01ea031c305121a01840ea8e150d06018c0308305003a1ac40c1819902521ad41818091026202ec99d81930196131c69d842b24ea081c93640cb89a6092c01b81fb019506660e88060830701840e880610262060c1a485ad033208ec12187488333241ca2441839c2a0184182801d0d620664223800925ae4e4c20b8d3b05620492031c0610122060c0318e1500c20c1400e920f09961d220c1c06104c602c470a805f038a04c4110933b0d0602ec3588183020e131c1638d3b078e0afc8cb86f9083d060e125837109a504c63588fd280f70adc5d640618a96017e35a802680bb0dec75893cf0b51009e99d805d004e005c1828c4b0d6207440e2853d03aa049417f81a5120e0b2c1a8897d0b6618bc27d405d804e1f7400b8e1503a214f402e84c70e920e8c3d687350e221c3c295815115bd017600b87230d621a4c1bd8d3b00f631247f381310bc617ac2f48349054e06bc82584b51db9009e3ee80171c2a0c14358807b1d320c0c17f82a71876312c391869304c201740138de900be33fc122844d0bd6183c4708819034a124202fc351114e078a013c6b10d26009c0318cff0ff209140cd844c80bb098470a830506060bfc1538d2f1876312c0388183274e017c031806100b9060e6f783050fba312c35882710c5e0d4439a80171c2a09947f3885907461ff492a818302590996358830513c6099440688cb0afe4d445ae89811fa909c600e874f0bc21c543888c710396278c132880d119615fc9a88c7916b90996068811284c3005c1ae830506061ac417f8c3b002e312c70a8037215e0b1c1a88027075618bc6f481cb232d097624e800a84b70474903425988922052040c51703c2020441a865d21d108162a0820517ee081432a883306d65464590830504b226fc2258205060a096406889be84b30c144fd8bc110660daca8c820516424b145fb420590660dac92a81dd157a16045dc41dd9a66068c05883da837302c46d141af8bd217ac822418983660cdc1038515190607820b7c5af053e023a0a7c46d077614b40b7414d85fe4ea2098c5c7254104ae8af89ec8237173c18340fd866a1b741e040fb80b202fa078c5d101f502ce0c381890fe502561e9800a80af03c402b80950602097400083c101661f5c2cc405780ae02541808001060a03f406b8f4d023615e40ca89a30cb6250a090c5810af228ba08dc09501fa035c09740fd816603c663280568167015c04a830100020f0408d93f080af000402b816b00ae00042bc8a6a80af0c0402b80a3867e2d4a02bc25d0146025402b87d701ae113c090812b0002129c13280b304b60c0407e872d0ea21d840788d5f1192231440f886b026223041d9897703ba4a3c5d5413182ae053c0c281b88147015c04a87d704ba0c042cc80a30e2a00040be85590016260433880b304b6462c097c42b0afa0492059c301060a02cc5f3856d032903c606b848f0fae0532059c09500ae1f5c12e87610166035c3c540b3860a0654180857d158d015e051809506020c1402b8beb1922232445c80b317ce03c4563810b8afa0652078c301060a099446c81f10242139c125934d03462f8a059c05706020c142b78bcc80af02cc12d8d5f118a228c42488c910ba028c1a18095060200040858057025e135c0988bcf130e260c5e2945105fa0a3458982d323ae13041a080f10c2904c6180865b026104be1808bb928aa06ba059c25b012a0c04000805704a22f3ca2a80b280af0f0402b811b8b020522059c2fd1631028e12d830100020c14051839d14be046c0598d5f119623b412e80fd025e042c32d94551cfa42ec34c8c3302560b7c1b089a7006d046e5f58925172102ce17b8bce814704bc051874704e1028e04a83010002028c1e0836f063215f45c740a3812a1f5c180825d000215d413280d7089e04ac09088ad006e072c06b87d7089e02cc1f2814f130a4fb4906848305164a7204ac09501460c0408d857b178d04c617e820482370c045e840a38146025408d837916e2046c12c925d10fe233418083671919046e04a800102d5028e180811b07b2000404a80a2823704ac1808461026202541b6821f03e21eea04ac30502360c0400080950afe2e1c17e94551609046e13e825d01fa046c0958f0c82370004182857f06260de408d8a9105fa0982189c00106020c140108bed14e6096c21b830517da19e4189427d860204bc000827d148a09c213ec39104f90e1e018841c84bb4b341f3825d01320c143eb8e150b56026402c8001060a1a2c83c425d813209720d7c2fd035d0c4e17e8b1a84c3000413089430626290a1b6c15702420c042af818506d90e16487874a840b5264a288b1481fb11bc07e812f277209c207ec0010a860bf407e812f26d20e1207ed3b904a6385407e9369000245d40d1895102a6) (ReplayFast.packedGroup 6 0x15ca5f431380ae13da186c05715a90c1e00e8ac0860b007482d430180ae329217ec01d0ec90bde02b941485bf007430d42b1803a44c214ec01d0aa10a4e00e8406851f00747bb428d80ae0c1a137c05704dd0a2e02b89c28507015c4f5428180ae279213fc05713dd09f602b89b884f7015c4e3427180ae276a136c05713bd099602b89dc84c3015c4e9425b80ae286a126c05713e9090602b8a18846f015c4ff422980ae2872111c0571405082e02b8a128413015c4f6420580ae27a20fdc057139107d602b89f083e7015c4e641e980ae27520eac0571395074602b8a1e839f015c51041c580ae28420dfc057140106be02b8a048353015c4e841a580ae27620cfc05709c1065e02b89fc82f7015c503414380ae285200ec0570039048e1e3911b134103ee694828481c3196c09240999de60cb4197408180ae137a03dc07b048203ec0bd407b80ae0384091800b132e3a0403d80811d0d01ee03d80570d6226d41a9808a810312c404c407b80f6016402b80810016096c85c40819c9e01ec02c90b9293a015c6d08e8100f6016474387470e7a1d343778e89141a0cf404083b71cd101ee00b87230286018c02b8e75032e3a244cb8e811c9e0ce4571807a832f005c1a990b904da050c02b8db880f701ec741414388f21ad406d4001802a000205fc71f0411017e26a805e807b264401e830c810b1ac404293850ec20a748d387630f261f643738561060a007435a82ff0d86050c15682a503b202fc2ef89e10b7902fe35a86b10d26080485c824d0816136c05f4143860a1ac404280e1053a4e143b182ff0d86009c0cf931e810b021418286b1282a2e8418187d90286460c906848f0ec20ebc0e59255277d050e04286b5060a038401382b309ee1ac43ec82ff03e61dfc995816722ea050a042c0850efe1f6418280e1032e069418284f705fe19bc0d484d5092a14bc22941a98cde083c10a8e150d5e0c6c2618940834b1ac417f830501c20afc9c082ad0d6a0694a618014834b0c14070820f09ee0bfc156830309aa1254a2585a10d5229141ab8980832f4e1c042c36b055a0a944cb83050d6a1ac48c180e1042a1d743b180ad282a2e843b0801d06061f642f08c79010a119400a8e151d7a1c6c281822880ff01fc84c909708b639aa09fc3e3109222dc8eb861510c625149a688410fee04fc3f9416d8be232420b3c197004e0832085cedf1f8e0b5c82740438b8e17048044015860649545dc8579177500060008015008622cc1118043034a065200ac001021606541e0816c8003042c0ca80150002000c0b64015802a042e0858ad0802b010c0ca801502ce0696208816d8af6301200ac04302da30142088015106505b62bd8194802b152c02182630162065c8878014808722cc1fa836b0086059e6328bbe80870c040218ad104ce06542bd8c0511d615b46004043832a2d8c0b381ff001605f40008a0b04f62d8c0ff819502ce002c0e7817d034e01640b68f191c46166c7248ec305ce0a0c1408ed923ce0abc021419f86d60f0419a91fe833749fc1e584ad0f25064e0e082b283070dcc5358b8f06de2d4a0aac0b10f39053e25784fc822304444cb8ec2822310943369009018e0884926820a81971a7c4be92d325e5018e02180c700c642b402c9492817f002c02180c700c642b402c80bf21c1010e0218f168133144c09240438086265c86740438132018c856900700b2438402b8c45008a002c02185488133018c856805915a5018e031800b0222032c86785130131044608880cb0962433a088c11121c1026606590cf00c60264005411181121ac4335809101b1036e02b84e481b3032c867806300163c5c3f88221096610aa065c0cb0cda4382065c99700c6002c78b80bf8fe20884105407b88ca1392031c36b00f6018c35889b5012219aa031c36b00c62b4a04fc2ad004d02660d4900681231ac402c809901c207d406c943d0115022602b889e80f7524c05f925080c702fc870918f00c3015c12d4043a31e02dc8038043008a0764856832b0672424c8718409084244b40cf86ad240e036c256922b00ca01049c14043a31e401c005900f066e0cf421090ad21c61b340218c370d59010e19b90ad054a40fc19e90e31b42433c030827f07fa193c25885130bca221489d88ab00c60b7468890d5272e43640218e8500a60a4c14785970686027c8cd90de80c7527405b945f05960c1c37f938527050186366922b0b4a1f8437d405d808a07a2021c513055a06a48564033860a0242013c02701360022013c47b00c1002603080cb03a2069c35a807b0222009c0ea80431ea63b3401986b1089a064c01f81c5060a007417f859f00120e7c81685151b01010e35886b500f6009c0308063054e044406581d1089a064c01f8199066e017416b804320a901767708043868a0c0c92a8b36807f3fa477d82d7214d009e013807b0d62010c01f86b100f601840e88043084e018c02f93ce8087018402181d100be009c03d86b500c61ac418182ff0196192c02e8b9e8087018404481c503aa241c02191492891022603081d100be009c03d80630d62109c9e7803e804f1ad401380888123000c1f4408985fe022415a83030196018c182807119f606fc076885b1012203442488cb26be0b8a004d16702f207140ea8009126a08dc0aa862f1c15022635a811100c2)) (q (ReplayFast.packedGroup 6 0x5f404380950f5a019a04ac05f01ae05f41cd8193001e45f437886f30fae1e4406290472656027431740878de21bcc043862f01ae1d8420a405f81ae1d1c0db830300be025470a41b781ae4b44110862f0d02037c0db853d288a09720dbc1b704421bcc39a82930d0213d40e086f10fae110c153803a84431bc4379829d010e06de23d808082bf0c04a1a92871b19037e06f862f24aa1bc43798087032a1f4406e829d01ae08dc99f8bd32606492c23f87b10a7a14e42ac8a6b036e2eea06fc15f01ae2aac3b080de82bf037406b8761248e057c435924e82bf057c06ec30301b9057e3bf80d70442057c0be858c82bf035c11086f3051e1d843b1877f0ea21eb40af81df86d631920afc17d0016057c4a381df046233a452d415f94ca057c55c423186120a7c1b142218ec21d8c3a880d724aa2eac5ec81df2342353c5c741df83be4c04574405b88ae016a105c0b10ee10076379801c817f143c05f41e7823a444a0e6c0b12571071605891fe82e705cc91a411f801e047a00dc01b1d3d015e00780568357069c196419d8d620afa0c1c00f079a1f6c8d4414588b6187a09bc43905e9046e1f9820a820700c414a40a18b920282069c4850395033e0d3847c817f17440d540ab89aa248a048c3730b09022e21385170079020e1d483b5109900ce01980b104420214045404b8d6e1422019c6b50606020c01980850fb2385434180b104c6086c0f681eb100a06e45d9800f074e1504811843b094202ac0ce82530095022e35a8083811602c4131830307a207bc041821a811702c46e7944d074e02c4110800f00c6010ca268dcf00f602c4005869304c607fc0d38001071e117408189971de23ffc09b908e8113513ca29404d839a0fe4109826e801f1ac406d847b0e4a1ac4972800f009a1754134404d8e4a01343c486b100b2022411a91ed06e1022602686b1001e1d9c1b6404d8e4a022400780910f5a1e9435892e50cda022c29f804d051a0d8406e80bf0f1e1ac40ed843b136102fe02c8d15047a08d428582b2809b0bec02c86b106e20acc14c800f0e4a022404887a5011614fc026866d0a72016468a80bf04de10ec06781830e4a0224026866d011614fc02c8d15019e15e40f140cf86ba24a409240bf8f5a1e9402c83c106ba1e3c09287711925022e392804d0d620164045841101fa0a346d88036811702243588725001e024402692e507be0164159808b05f636c414b8473006e29642c0893a811701643588725009a0a344ba9295006e1c9404486b101160a34067804d001e024402c82b303b625d4069832316de1194143866d25ca0f7c22a8fe3197a0af441a8869017e11cc1a2950a817f0fb41a180bf27d20e02069c7a506b621b2067c0590d6202240458725001e02443d2804d25ca0f7c067811b03b6084439286b1051a25d494a866d001e01341ef80590c9e00dc0a280d30856033412a81c5293209b2069cec901a2034c26381d504f60adc21d922f0619033e15982fb1b620a5c23983a5006d0246358805912aa1eac3d4808a801f1c9404482310d6218ec3da87ab25ca0164182808b0122486c3d7804d07be1154159828707460bbc067897507f2242c26284cd102e079c2b48b8904760d94151800f226e22540e5821116de542c01b834596de15f44ad41e7899a1ed4407834506ca126411d81e681231ac402c84110121013639286b100b21614208804d046202461d182b2809b0224392839f05520eac026809087571ac439280590b0a1044146839f05da0db21cfc08900b24122160c2c10856033410543458d1e3822123d255046d04460888ffe842b05f448c40cb8c96032a07bc3d100150256123853f0e6a1d0429c80950de2085407b862f0562067a10ac4d5010e126c3d8841481ef1d8492a933e812b05f437e82150d96025407b8656848f14fc0be86f30a7e08541ec800a842b49542ac403b8dce0e7a01cc03b048e00e209dc13b02ef05dc1d7858482ef49fc2c2413b8276016403f86e70b0a04746e7808502ee134c22080da82ef1614042807f23b60d4c1ff8177211504ee042819e80ff161409d805900ae020c03f83b7054a067c0cdc46525d905ce06b92ce827701fc1fb808300fe0edc1fa8585042a11940cf813b06a6041c269843b08d1020e06d807f932e005c35b82ff055e0ab42c2811d042a07fc0cd8345002a385403f820f09961ee42d0808280ff016474c8d5b1c7632d40b9833d0d82529403f83ab12650d1602c8997055e066c2f086a9002e1adc17f8085054a0c4c2c2811d042a119426a8373076610ec0e389770a8a049429883451639066e00b80850df1015e02b819a80bb015c02e430f80ae1a3208dc057023504ae02b812a859b015c166401d803a0c3a1e2c05727c505a602b81688007015c00141db80ae076a1dbc0571241067600e819c8583015c16043b580ae3612108c05704210ece02b944a8393015c0e443af80ae12b21d2c05712b90e8e02b8988873f00742de431f80ae0c7a09dc05702750b6e02b82da8733015c72d4269803a09a20dec05703790dce02b849486e3015c577436f80ae26f21b6c057189d0d9e02b8b2a86c3015c25f40ad80ae02b21abc0570ee50d4e02b8fee86a3015c836434980ae2fd21a2c01d11190bce02b82f28117015c045433f80ae43e2197c01d25210cb602b89b68633) (q (ReplayFast.packedGroup 6 0x1de17f807308aa530435a86b101060534036860108a201dc0ee93b1156d020e34186b5006a1ac46348d5b010602c45cd84d305a6192c4d940838b0a4a6a03bc6b505fe0c0c039845529820534036860108a221440ee871f2762012c341807711360f3c06c40778d620aeca49407380e6530401a86b50d620bfc35b86a9156e021c03b8ecd1e421a54031832b066e11340cc916701063bea043c6a90d6e1ad435890f720561a54031832b066e11340cc9167214e020e0a3804b06b631c203bc30300060bfc03994c1006a1ad403b82d7202501de06a86b10d6a3a64143869305ae106c442888905aa22444728fdb0c964084318802b2806197c3a994930f92459c025870105ca4d141364073a9820bfc181808500060c4c2c2801509aa0a1c00b86b70d5201dc632800309aa00d435a807306fe059c0b540778236303a039c2a314b2168c29d80b104c6020c5d187771f4501a6349805f0002009c17f86b50d62265c63482f10c96530a02fc6b5004e0acc17f86b1132e017c26a82f70c8e46ac02585b300d20244031405f82720bc4020c4a5220500ae2578a28801b117c7944003832e000c00684d5178a03bc22a825f001e260c4c3805f119223144658903101a467c961802b008205ac039846f00ee2f3c21a87cd114621243498ad723ae1304052813f124a35142ab82d5284e405203bc003032e0034020816b09aa2f1412f805f119620348cf8071118a2124464881f0a720bfc5e48b13024a06348eb828729820dac63a80a280bf065c6c38087179d01060d38003001a13545e2819708aa260c4c3853f0a7604945e78bc90f9a361c381889d1192231446588b910922034961802b00822c4c56b91d7014a014c0c78d6680830bfc006c12d001a000c29f8bcf01362f340cb80b30856017c06680f2801b2f343e8819704be163c468800d00822f3a006d3dd032e000c5e6825f012a2c4c0978093179e0034a288437178a19c4220879500ee0a5c4a88d8325da054c42c80570fc501de0018095179a065c12f87d10b1e23240928093179e0034a288bc508de110409781ff0a32240c430816b08aa003c5c68c09108e062c416857b02fe4d4c6b8816521cd00360b5819704be04bc01083c102da065c0b5807700e62f343e880950006097c4c383c1001a0324086808b0fae007430484a30b1e2ea40518b8d11922344185818b07c221841a5834d26a604d40ba408b832e003406483c102d601dc0398bcd0fa2097c4c18987179e324404088c90c0e182c481808b1792080c13b884f183a031432994508117022c28c8bcd179e065c001825f07820204305816b19222344462800d021a032403b8073012a2c4c3e884551306261c5e2844101ae4d4c113822d0316061c04e8b8d0fca124c14b846f0206411206bc003178a110428c8197019205ac03b807308aa260c4c3846f024a058c0ad87f30fca124c41b8103251a4032006c3c1032e05ac03b8073012a2c4c5e687d10006115412f8983130e024c5e780890742020411580e9178a181c3059353018a1464220846f024a056c0068cd70926223c423942d171a0a5c82240c582d6000c5e78c91119222e422a8983130e18845e488cf1a5a080a049cbcd0fa2065c12f858f0082234202fc071179a017c5e7809317a204bc059c003032e14ec13180b11792184497d8703171a23240c888b90a42139c46c8bcb09d20492049c05f179e01c40cb800308aa097c4c186590b0610ac29d826301622f2430892fb0e06514421b8b8d1192232c3398675032222e447685230a42526c02a860b024a13ac2fb405f8a7e000e06d8bb900be000c5e880930153160c215409380be065c5dc80170006027c049807902d604041cd83d10399024e02f82ff1626065c5dc800317a21f1c12f93611725017e06d8093032e2f3c6c388cb101a097c17f8b1301da045402f8033019a10aa02fc19717722f3c6c388cb101a097c02f807105fe2c4c0768115018e1ad44628849001e00d4a60828705c20ad404b405f832e2f3c6c388cb101a097c02f81168127065c5dc8bcf1b0e232c406816b04ae017e076805f1625021e0cb825f1abe41bc5e68bd1010e212c3b08af08083067c06d845502d602a45e4818d0e46065c12f8bcd1abe232445c8983130e010421685230f3e1c1c38491b7086e170432992e280830254589868f020e12e431480b307224cc414b80bb0082024c6d840b388aa02a45e4819704be2f346af88c91172219c04a8b8d24e239040f1934e815314e406d409d87c21fdc66d80b3108102565e69287032d022e25c819e81033a9c6af879f0e61000e22a800280cf0c64215405f85fe036a001c7d7001e0074001859880b3022c67f403b803a1f5c3c582df087900e600e87d7001e1e2c3b08de4800f007400380590f25001e00e800f000d00760e08735003a00e416280d7082900e604386f30de20a7404e87d70f5e007400786e700be035c04a873500ce03140de87a101ca076c3908df501be057c040874707da1c8c29c8d650152203c630800f025200e404c822106560b4c7b24039801e0e0c4348835044200ec88889970071088623791ee8077230c8e18fb8803b021c0cf800f00be1bc437987d705621d1c340862f0ec60074110803b01760b9c94e4221881a064a00ec05f010e1d1c39a801d036f0dc4187409581ae) (ReplayFast.packedGroup 6 0x1d40fd8411078e09fc08082fb04e1042617d8a92820b11ec019410192360a02048c2ef012103d640a8053134903c634781070149030623287948137072c20f8c7a812f406c80689ad1d8d015e02b80c1011a026c0da8c2b0032131c04b933101e214fc29d80f502021e143b640f5813630ac060808d00ae0064263933105ee4ac419080f481e3015c060809b003230ac04684c72662025c17b8313256203c43dc83211cc6260407a40f18782015c007931e81370304046805701e2042411e81eb03da07c49ed8b5b01360be47d9810482130424058826304350426060808d00ae04149398018820b0f04152803681e3030402b800f01e2006404b8db68183003c1e692ad0dce060c3ed82672116030410f405780ae476a080c01d038a151207ad27f23b6047c00c80f5012e072c07dd255014503d600783cd0fb6060c60681a081e30dac08483c0817f3ee4815910d017e441a072c0cf186213b412d40e180e619640d240df9516196406740db81c2033a06cd34f0e1a4bd42f5940b19ae05042924001800206da06bc0010255033e0008194819700040b040c78002033a062c0010b3502ce00083a2815f000418f40ab80020b6a054c0010379029e0008370814b00041b6409f80020d9a04ec00106c1026e000835680df0004037409780020d4a04ac001020900860008020812700046b6409180021a42046c0010519022e0008aac810f00045a6408580022aea041c001160501e6000822880ef0004111407580020822039c00103d101b60008a5280d30004518405f8002074202ac001039d013e0008b868097000454e404780022b92020c00115e900ee0008af28067000406d402b80022db2013c001184d0066000819e802f0e4c11c902e801b0d54046400995be496c1a34001800200244688881263900265bb80018002002418180030af22f4a000c2ff06060064132800301a2005c40688cb1016211440488a300121ac42bf8e151636021400084bd08fe12ac0068b4480031ad435882ff06060994068857f1636021464c845500021a4c9ff88dd11c244ec4008d1100660ad4325802710ea042a013c2ff0606099401380071b0e2c62013c2a5054e0bfc32580850606099406880090d6e1ac40bc91670096009c119802b041a400401d8c4680570bfc181802a8067091415382a518a63f4c4ca8427066a00ae2c08a948033005c40488a310920c0c001867d01ea461417191d7122a4aa415a847f00120a1c70a830300061ad42bf8019010a2ebc5f4809f056601fc6d240198d6211bc5a240178606000c2da83030af208da00ac46f2029002692a80330056135400a86b505fe1aa418186b10012005c01a804102f600640ce858103e5006626a82c9058e16b424380190d4e02ea020c30305fe1ad426a8015005600cc92a801700121ac401a86b106060bfc26a8015005600cc92a8009002e01043258b45019645cc0ce933e80832b2c14880cb0372314c03c8a72802f021400b817b16364b145f74035812e094c7db403386064954001402b860615fc00187c900560d440b5925d10fe2334646402b8afe13540158033015100ae2bf802b09aa005417f94c1010605340b380a880571354004402785e61b141af932a80270c5c11f4009855a0022002d3111fa600f462987f90e522472000c6b5004e00d401382ad0002135403691590026001422a86b50d621a4c18182ff1d320354a49808b2922106c4478889107223940158f3b1d9a3cbc34a86310cbe1dbc546803f276a0cc479e8eb507ae02bc9b18f348057000422a841b11122394442889108060c0c0018027054a135403691590d6a1ac434980412056395c7e4902104ea335402980a70c6200ac219894f0fca197c0f28187009d010600084550836223c401888508060c0c00183dd0d6a1ac40139493054a1354036915906d609cc16b910320aa3a6c053917b00a6106408787e5021a0fbc0c386b70d5221fc1178603027a00fa009c46f0001001600280010d6a1ac4237837a800b000426a807280031ad400082ff00821614009800480830bfc01386b5006a00cc3588e15011602aa01ac07f00c5004e178864b00d9000601382ad00020016181800303be009a000c6b50d623a6c34980010026001423b8c68800b1ad435893b925663ee435a86b1132e0874815910d0d2600040f088370d660cf41038515000a01e414140138d621ad48818e9b0d26000401a8c6921fa265c9dc92b300aa40ac10e910d1f7203c419e80fb014e452c70a9395105e01d400984b90b4e1f9c44891070a0247ac2a68519092e165421f40358d621ad48818253094a43da013c6b50d621a4c01a80272982017c0008077008e3cec4cb90f718d21d64020404780ee1a4c02f8001004e530401a86b505e2011ca0480691e39011e03b80350d6a1ac4023821c80ef1ad401386b1010e3a6c01a805f00ee031ca6793b9256640ac88681891f71021e35a803505e2009ca6086b1018e32ea03bc6b1096e431202fc46f00ee017c01a407789aa00d435a86b106f601ce8ac806d8d6a1ac42264035804e01cc22a8e150d6a0c0c00182ff00e600d403b816b00da39dc1bc919680db05ac22a94c1006a1ac40a6806d0c021144265871f0346012c043808b06920c6ca2f800b263e06cc732408ba926459c226408784de16141258051012d)))) (q (q (ReplayFast.packedGroup 6 0xa7420085df04d601c40d9802502fa3ac448c842a802300140008795054a42bc15494930026005c0468087047e1ca401184d30f4e1ebc322867b08020efc008826b0c6d008e6588969004a0b0419c8ec28027005c0008795054a0234002841112ce048c1e389a1028e06ec3d384d324560cbc2d280490026008c6c8403598a61fe401b844d006a31dc051803c802f00045f082a109a5001600b804d00ca339c02c805d07ea134400782f70b0a3eac2088005004a04a48dc80990a2601ba02cc08d05da0162032c2a5002e0194040806b00ba3eac667941b071a5282035c5f900490196046801703820a9c576805981660004052404da70e005e4cb82a5002e021c040808d05ce0aa405580011212021c040811f0162003c98f840b14b237240044017854e0aa41528001009a023405980a705360b9c2c281ff042e1ee4022814b011e1e8c4cb800f008a19342f08db512ee049406d90b518b204dc05f8059002e267a026c2fb009a072426682a501020bdc04d4059a1e63a3487b8fa5030243ea026c2a5010201141fc83fb00ba0bec026824b06b224c4413404d841e0a94040804507f21fb402e80b503fa0aa41fd8399000201343d791870ac5013604080450fda017426e882728ca0a7c1ad83bb05fa1c942f0404583960092002c36b004d000600c8005001e0a9c4d380010b0a027425c803509861fe201ac1c1001e00d4629844d0bd231dc44c87e7100623744ca842724723a6406a80250c260df49f540018002190c2fd84c50121000602282a7054a00140e08001014e0bb4032841107f601343d6932b0e2a1be2026c001046a001402282a703820a9405383fb0ac20f1c05682ed00ca10441218365024d000602282a7054a00144d3805901721ee402680ab00021eb43d1877f0ffa1dac1e840018382000403587850c5e0ca2035c56107761cd4a38404d80b200141528411009a1be202cc045054e0a94002800f134e02740a880fd00e209e437c9239099e084c3a0873501fe216467f8025075a1ff466c83d101ba14147ec832b1df20b5c8514045854e0a9400789a721723f5498f80b923121614022800b03660554038404d8e8e009c2c240058116269c0078095054e314c154809d06d6023457680ab013e02cc01e844d000a3f5401280bd028e38d402c80b70ff201343ad8a54809b1f5c1f5804d00d502de0128fd505721464105875b07b21f5c52f4095801e269c154844d000a02741b5803d1faa0fec15382fb18a6009405e8147075a05bc3218091012a12e43fc8c770147456c1274059813a0dac7ea8025075a02f2002c2a9054e003c4d3844d007a109c04e833b06d6444413c805904a6001204ec2a51fa5016688889a7197600f401a8cff00b2175a045c0b905ee4624615808b008a01fc04d80ab004a072c192885702e1026e1fd808f804a0eb40e5408b8172462402282a5010d009e04584110df203742bc857b004e050c94382fb164d022e2088025132e020402e81cb230e25dc045872500de005a045c9970116020402e80250396461c4bb820f0822099c17b8725015a04948b685b325ed022e2088081292a022a040c1d9004a0b440ac80e3292a10440f381470df2445a02ec05d078e161202ec58503de01741c482fb07fe0ef417b8c711b8a45c202ec58505f607bc4d087a30786237c3d281230376020404780b70e4e0c74012938300ba337c04d408f8b0a07bc4d087a307860bec46f85b30246023c2c282fb03de26843d183c311be06ec0409383010d022e37c80879a920092041caa1250e0102040c7db07921d8c00781770f1901d61d7927e80e305ac036c06d0af2033a036c02b01a20484015825f0cb643bc036857f14860f0404e8a4100e2094451c40718056196c877806d024215fc52180870ade28fa036c019006604842bf857901e2015c545402b851615e40b54025804a020404180a3005649a45b780070211013e2bd80ce8057020403680830146020403a8025005603442c0808b00e22dbc003857f009d01c613180b10e46361c46588d1101a2204089924100e218440654083810201d417d808301862dbc962802a8187020401292bd0fbe0e5c03682ab018d02060768081250e030c0858a348187009406b8007250e2dbc061865b24d20c4405140818102030c32d842b0afa036a040c08101ae030c32d8b5f010e2dac2b680da81db030c32d82048103030c32d8205004a035c0038b6f0c1a030c32d800f04be1a7404092fb0db20dac4648c0d107e240c051808d0f9e244459d40d79bd6030e6df8025001e1e4c36c92ad0dce001c5b780c301ae028c046926918ca09f4488834e81af0bec62e8271228e09f2061c00716de097c6c39287086e2324468879f12062204a83836b01860bec20882c5152615cc58040c386d6001c5b780a3011a0dd492c80c307820522061c91102aa2a8a043c057250500960128205004a04040ff833e804b042c08080250afa030a012c10101f60bec041807501da07fc06b82550b064a640278809079200940434101820203ec1fa808b08220426027857f0055040607d83f5021a04040fd841104fd040608687d1020203ec1fa810908220bec582867901da50645b8410981f6043455783c9154a0404108927d021104363b78ba501f60f1c2bd810b03f22d2a085c2fb01f5040607d83f504be) (q (ReplayFast.packedGroup 6 0xc1c3bc85110f86037c0148bde8043005c00790c30002002423d82b3011a0b7416b82d30042008c01582591da60bac016948f151a1bbc76a83330df23b92016c009011a0b7412c82d7006200041428ae708ca3b72015c025004f0234007844d05d6523c54686ef007e0ccc37c80348047018c12c80228043005c000800908f60acc04682dd08aa00640318259206201840058d7b1bc2410a00fc031108244ec40c882f11fe0e1c142816300d90066000847b0091005e000847b056601ec00b807f05ae002404682dd000211ec7168e1d08ca389c02d865b0511005e000800908f60acc04682dd08aa391c03f8e1b135a2214232913b00c9004629f81a70012023416e800f000211ec22a801700320ca400880b104c600ec99182af004a0f4407b806314f2510403d802d01ea007c81840118012069c00840198012069c02a8011802200ea00bc0012092071c0eb8017001202343e081070031005e00481a7002301ac004853f0022077c7018ac8802300241b5853b0a7e31944978ac918a22b0a004c00f004e004402e802b04d614fc01080091faa42bc1ff80c503a60e2c17482eb004a16841dc805111790026010802b0022017400b83f507920094991800901a600da004c01107f60fd4010802b00ba003c00481311fa5002600883c900564c8c1fd83f500110086008802b06d6267401e9323004a0fec02e8041039600941b5813100410106008803d07f600ac1b5899d004e005c020813126b6195a020c01100560dac4ce803d26460fec004c53f004e000490980410eb600241248743245500260048024808300941d88008807b0dac00b80110056267401393190cad0086007803d084e0cec7e94011804e005c01087db0022011c020800700720fd40be804b08ea345430b86270089012e003817d07ea037402584ff0395012e00383f51d1e0e4c8f4404180220102023c0110042009c00e854480230e5402380210a7e09ac3ed802708f60e5441f804b13560042025c025002e000448b81c302324bf42458009801e011404080088083009c2a24021802e013c01080410afa033a010c04f009600842be825a80434a1c0668057004215f40ae40578afa0392025c01705f6012a027c017009e19642c1857b1572098448d825f02ba51440108ae08057009c23d8545000200aa025c0830349011e000847b032500ee0009048805718a41cb82b2804f005c29c802b004e00ec039842b258a0bec0254027802e00ac29d80270356011c17d827b28aa10aa023c0170a7200ac29d8027008e110425c800f00024bec94388cb101a10ac2c2847901a2196c7948ee31e76502c089404783560bec0238d5f0cee232446288cb10ba2124406805715324a1c0d4405780ae4a1c02f8a9e80af09ec0708ad7230a0ad402b81d480bf4a1c961815d05ae01da023c04b019e00ec02380731b0e23144248ad7230a0ad404280570af6020a013c2fb004d00ae29d802b00e1015e007805d07923f52015c53905f600ac2be8056805714ec17d8017005615f40008d33019e0574943824d06ee05a202bc0cf02ba4a1c120402b87ea08540124027944a01a4943802a802f0bec00b8027001e3f54019826700020864058898506d20b2c0a385b3064a0e24824402780660f1c01383fb04ce007c01283f5000211ec17d8193058e072c0588984804f0bec0138025078e0fd41fd801704ce003c0008327048a002401e80af067612e421392fd068600cc22a847b10f20acc23587f8804f0bec0e08001020a02a200bc2fb05ee01749c0808100aa009401383f5072e0e241ea801680ab00cc02a8411055e162c17d83cd000e1f6c007800108de00642a2871b123e01d40b9813b26e9015602b80870119008601980010335000e02a805f000601bc1f8400380aa017c03c8021011a00cc22a82dd001e0004001858501a2196c77184651c823ca2010c08d0066008402b808781820062010c05500be4bec46388450fa2069c1a8808d0002021c2ff80e7000600848c5867105f20ad416c408780aa0344001407980aa017c97d88cb101a16d4001407786820092037c36b034e02340008545035a34cc2bc8a5880bf017c06785790005017e0d38545000231941b58d3301250156019806f00ee0154934805e80ab1f5429c80cf00f215ec02a803902c621da037cced046e021c0df806f03e61f440d3836f0af605ec1e0884e810f023401982370a7206bc03781f30fa2069c1a8802506de1b8441081f5044a021c2bd817a810f00cc29c805725061112037d2550afa08da035c92f00ce01ac2be80cf00e20dac046803305ba14fc29d838f078a4bec92a808911922f744c78bd7171e03cc457822b01d603a407788b910c2210c06c406b80ce15f4067806b24aa08dc2768bd280d70234019847b000249cc23c8db080cf019c06682470afa019a032cd111ca501662378f10809b003c00080f8809301fc1594035801e1222011c00f000233947e140178df229e2009c00f000211340028244802301145cd88ac801302f47e94005811a0b742f588f4800300042328032800300140078019097200043ca82a505520a9c01a8017002202348b383c9001100460008795054a0234008801309a602ec11e8235245650cc8f684010b4a1f7c0d8401380021e5400b8011062a001415290af054e004c166808d0f4e) (ReplayFast.packedGroup 4 0x205400f800b023a242200bc2b300fe4022006c00108f60acc007800d0042008c03f80168047378498d4017802e008401182750012023416e800f08f611542378e5101aa52447628053102a20ec61785eb108244ec41e86530192225c40088190fea23742328097080a35c446a87e90a321ae409984f1202205140a78502804700042378fc48043005c00082d70042008c2378eda80470024046801705ae1734010802305d60034000847b05660044007845508de3894a4880050e4600a619483d1073a523c161807d060d008e007846f19fd008600c800d802e000408882d7001a3b644cb903c801b11ec03d8017022200bc16b800f00c6010c00080090566004404682dd08aa2054002913b0e4620bc142839d00b2265c100808d05d6265c03081f700160ca49c18ef1001a4dcc27740178012023416e8001002e0084011806304b23f0a011c021002e003c8618001001211ec1598011011a0b7422a802300a6096401482e905d60f641e8948f00fe07bc39b8ecd06864f4c08140298012023416e80170022000423d82b30042008c12c800f00fe1132011c07f001e000475d824500ce023417582e905aa000467e836b07a2523c54681ef05861bbc39b8fc100463d0405086f91f99008e377841306d6003c00081570df2157c2f08fcd030a))) (q (ReplayFast.packedGroup 3 0x3400580051d9e40ac7e58e59189a0052002c46f00160034007847b000200241598011011a0b7422a8e99002e006400f800521ee3cec013869501a2464a00cc47b0012023416e800d0016005c00082b3001e11547468c531bc2006c6bd8e43059e39c40124005801e3a6404682dd003e17ac40a8005003244ec3918f2312ca1be479f401f801e0004122801f1ec200945469202803f02340078001048a0bac01282cf291e40d437783330df2415a00cc00f1d32023416e8005189a1c8c67f82eb0051005e007806300f6013478c400b801a0004004847b0022023416e800f08aa265c74c80170032018c03d90d12082) (q (ReplayFast.packedGroup 1 0x440384007800a015400482af00ce0044137847b08aa1c8c29c87d70072001c00e83910e7a05f41c280131c31001623c8009011a0b74007800108f6) (ReplayFast.packedGroup 0 0x66001402a85850012003c000846f08f2412474c80070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35157 : (runProg 6 (evenMask 217) (s35157,get4 s35157 0) p35157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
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
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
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
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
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
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h44 h46 h48 h82 h84 h86 h88 h90 h102 h104 h106 h108 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s35157 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,(R (R Z7239 u30 30) u82 82),(R u1 Z3 1)⟩,⟨Z676,Z4853,Z676,Z676⟩,⟨Z1655,Z5780,Z1655,Z1655⟩,⟨(R u113 Z2636 113),Z6628,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3619,Z7459,(R Z166 u20 20)⟩,⟨(R u22 Z881 22),Z5031,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1873,Z6000,Z1873,Z1873⟩,⟨(R u127 Z2837 127),(R Z6829 u30 30),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3858,Z7796,(R u79 Z341 79)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5426 u90 90),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R Z2134 u106 106),(R Z6172 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3018,(R Z6971 u30 30),Z3018,Z3018⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4514,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R Z1415 u20 20),(R Z5576 u90 90),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u48 (R u46 Z2363 46) 48),Z6414,(R u48 (R u46 Z2363 46) 48),(R u48 (R u46 Z2363 46) 48)⟩,⟨Z3212,(R Z7107 u30 30),Z3212,Z3212⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3437,(R Z7269 u82 82),(R u65 Z29 65)⟩,⟨(R Z722 u110 110),Z4902,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1754,(R Z5809 u102 102),Z1754,Z1754⟩,⟨Z2687,Z6719,Z2687,Z2687⟩⟩,⟨⟨(R u1 Z195 1),Z3668,Z7611,(R u1 Z195 1)⟩,⟨(R u84 Z953 84),Z5101,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z1922 u102 102),Z6044,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2886,(R Z6884 u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3978,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1282 u90 90),Z5471,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6212 u82 82),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3068,Z6998,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z556 79),(R Z4604 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1464,(R Z5633 u106 106),Z1464,Z1464⟩,⟨(R u49 Z2524 49),Z6460,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7131,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R Z7351 u30 30),(R u65 Z63 65)⟩,⟨(R u79 Z750 79),Z4964,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1796,(R Z5851 u106 106),Z1796,Z1796⟩,⟨(R u113 Z2733 113),Z6745,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3745,Z7665,(R u65 Z238 65)⟩,⟨Z1063,(R Z5141 u106 106),Z1063,Z1063⟩,⟨(R (R Z2002 u40 40) u47 47),Z6092,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u49 Z2929 49),(R Z6905 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4134 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1314 u30 30),(R Z5516 u90 90),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u112 112),Z6258,(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R u108 (R Z2289 u106 106) 108) u112 112)⟩,⟨(R u108 Z3109 108),(R Z7037 u82 82),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z594,(R Z4742 u102 102),Z594,Z594⟩,⟨Z1496,Z5715,Z1496,Z1496⟩,⟨(R u49 Z2542 49),(R Z6524 u30 30),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),(R Z7175 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,Z7424,(R u65 Z117 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4991,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u108 Z1846 108),(R Z5964 u82 82),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2781,Z6783,Z2781,Z2781⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3799,(R Z7730 u30 30),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1150 u24 24),(R Z5165 u106 106),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),Z6130,(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2981,Z6929,Z2981,Z2981⟩⟩,⟨⟨Z472,(R (R Z4393 u90 90) u106 106),Z472,Z472⟩,⟨Z1388,(R (R Z5544 u90 90) u106 106),Z1388,Z1388⟩,⟨Z2341,Z6312,Z2341,Z2341⟩,⟨(R u127 Z3153 127),Z7066,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4806 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5738,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2593 u82 82),Z6570,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3299 127),(R (R Z7216 u30 30) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3392,(R (R Z7246 u30 30) u82 82),(R u1 Z12 1)⟩,⟨(R Z692 u30 30),(R Z4859 u102 102),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5789 u102 102) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2655,Z6668,Z2655,Z2655⟩⟩,⟨⟨(R u84 Z175 84),Z3635,(R Z7567 u30 30),(R u84 Z175 84)⟩,⟨Z934,(R Z5040 u106 106),Z934,Z934⟩,⟨Z1880,Z6020,Z1880,Z1880⟩,⟨(R u127 Z2847 127),(R Z6838 u30 30),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z349,Z3864,Z7841,Z349⟩,⟨Z1235,(R Z5434 u102 102),Z1235,Z1235⟩,⟨(R u46 Z2143 46),(R Z6184 u82 82),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u63 Z3035 63),Z6976,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4520 u102 102),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u84 Z1425 84),(R Z5591 u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6428,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3221,Z7112,Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z35,Z3464,(R Z7282 u82 82),Z35⟩,⟨(R u15 Z732 15),Z4908,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1762 u106 106),(R Z5816 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u84 Z2693 84),Z6723,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u1 Z206 1),Z3688,Z7631,(R u1 Z206 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5106 u90 90) u102 102),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1931,Z6056,Z1931,Z1931⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6889,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u88 Z393 88),Z4006,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1287,(R Z5488 u106 106),Z1287,Z1287⟩,⟨(R u108 Z2218 108),(R Z6228 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3086,Z7007,Z3086,Z3086⟩⟩,⟨⟨Z567,(R Z4653 u106 106),Z567,Z567⟩,⟨(R Z1471 u30 30),(R Z5654 u102 102),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2528 113),Z6482,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3251 127),Z7142,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,Z7361,(R u65 Z70 65)⟩,⟨(R u79 Z754 79),(R Z4968 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1809,(R Z5886 u82 82),Z1809,Z1809⟩,⟨(R u113 Z2744 113),(R Z6749 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3760,(R Z7688 u30 30),(R u22 Z250 22)⟩,⟨(R Z1071 u86 86),Z5146,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 Z2009 104),Z6100,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2943 113),(R Z6909 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4158,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,(R Z5521 u90 90),Z1356,Z1356⟩,⟨(R (R u108 Z2293 108) u112 112),Z6272,(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,⟨(R u108 Z3114 108),(R (R Z7042 u30 30) u82 82),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z602,(R Z4754 u90 90),Z602,Z602⟩,⟨Z1530,(R Z5719 u102 102),Z1530,Z1530⟩,⟨(R u49 Z2546 49),Z6534,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3268 63),(R Z7185 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3585,Z7431,(R u65 Z128 65)⟩,⟨(R u79 Z789 79),(R Z5003 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z1851 104),Z5972,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6807 u30 30),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3823,Z7740,(R u15 Z302 15)⟩,⟨(R u88 Z1158 88),(R Z5173 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2084,Z6138,Z2084,Z2084⟩,⟨Z2988,Z6934,Z2988,Z2988⟩⟩,⟨⟨Z480,(R Z4418 u90 90),Z480,Z480⟩,⟨Z1393,(R (R (R Z5552 u90 90) u102 102) u106 106),Z1393,Z1393⟩,⟨(R Z2345 u110 110),Z6328,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3164 127),(R Z7071 u30 30),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4817 u90 90) u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5746,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6590,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3319,(R Z7224 u82 82),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,(R Z7251 u82 82),(R u65 Z20 65)⟩,⟨Z708,(R Z4873 u102 102),Z708,Z708⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5796 u102 102) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2670 u20 20),Z6704,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u84 Z181 84),Z3642,(R Z7580 u30 30),(R u84 Z181 84)⟩,⟨(R Z939 u20 20),Z5055,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1893,Z6028,Z1893,Z1893⟩,⟨Z2855,Z6854,Z2855,Z2855⟩⟩,⟨⟨(R Z375 u40 40),Z3875,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1245,Z5454,Z1245,Z1245⟩,⟨(R u46 Z2153 46),(R (R Z6192 u30 30) u82 82),(R u46 Z2153 46),(R u46 Z2153 46)⟩,⟨(R u127 Z3049 127),(R Z6982 u30 30),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4534,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u84 Z1429 84),Z5605,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2509 49),Z6444,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3227 u110 110),(R Z7118 u30 30),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R Z7296 u30 30),(R u1 Z39 1)⟩,⟨(R u79 Z742 79),Z4918,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1773,(R Z5822 u106 106),Z1773,Z1773⟩,⟨(R u49 Z2706 49),Z6730,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3703,(R Z7642 u30 30),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5116,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u46 Z1941 46),Z6064,(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6893,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4030,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1296,(R Z5493 u106 106),Z1296,Z1296⟩,⟨(R u108 Z2225 108),Z6242,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3096 u44 44),Z7014,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z577,(R Z4672 u106 106),Z577,Z577⟩,⟨Z1481,(R Z5663 u102 102),Z1481,Z1481⟩,⟨(R u113 Z2533 113),Z6490,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3255 127),Z7151,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3543,Z7386,(R u1 Z90 1)⟩,⟨(R u15 Z760 15),(R Z4974 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,Z5922,Z1815,Z1815⟩,⟨Z2756,(R Z6754 u82 82),Z2756,Z2756⟩⟩,⟨⟨(R u22 Z263 22),Z3764,(R Z7695 u30 30),(R u22 Z263 22)⟩,⟨(R u22 Z1082 22),Z5154,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2016,Z6108,Z2016,Z2016⟩,⟨(R u113 Z2953 113),(R Z6916 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4315 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,(R (R Z5533 u90 90) u102 102),Z1369,Z1369⟩,⟨(R u46 Z2302 46),Z6290,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3124,(R Z7047 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u108 Z606 108),Z4760,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5724 u102 102),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2550 49),Z6546,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7190 u82 82),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨Z141,Z3595,(R Z7438 u30 30),Z141⟩,⟨Z811,Z5010,Z811,Z811⟩,⟨(R u104 Z1856 104),Z5984,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2806,Z6816,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z315 15),Z3831,Z7756,(R u15 Z315 15)⟩,⟨(R u88 Z1165 88),Z5186,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2099,Z6158,Z2099,Z2099⟩,⟨Z2992,Z6943,Z2992,Z2992⟩⟩,⟨⟨Z484,Z4450,Z484,Z484⟩,⟨Z1398,(R (R Z5558 u90 90) u102 102),Z1398,Z1398⟩,⟨(R u48 (R u46 Z2351 46) 48),Z6344,(R u48 (R u46 Z2351 46) 48),(R u48 (R u46 Z2351 46) 48)⟩,⟨Z3182,Z7095,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z648 79),Z4827,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1629 u30 30),(R (R Z5754 u102 102) u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2621 113),Z6598,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3324,(R Z7228 u82 82),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3418,(R Z7262 u82 82),(R u65 Z24 65)⟩,⟨Z718,(R Z4887 u106 106),Z718,Z718⟩,⟨Z1734,(R (R Z5801 u102 102) u106 106),Z1734,Z1734⟩,⟨Z2678,Z6713,Z2678,Z2678⟩⟩,⟨⟨(R u84 Z186 84),Z3651,Z7594,(R u84 Z186 84)⟩,⟨(R u84 Z949 84),Z5094,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1911,(R Z6036 u82 82),Z1911,Z1911⟩,⟨(R (R Z2882 u24 24) u40 40),Z6873,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3883,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1259,Z5462,Z1259,Z1259⟩,⟨Z2189,(R Z6200 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3057 127),(R Z6990 u30 30),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4561 u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1439,(R (R Z5618 u102 102) u106 106),Z1439,Z1439⟩,⟨(R u49 Z2516 49),(R Z6452 u30 30),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3234 63),(R Z7126 u30 30),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,Z7333,(R u1 Z43 1)⟩,⟨(R u79 Z746 79),Z4956,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1785,(R Z5842 u106 106),Z1785,Z1785⟩,⟨(R u49 Z2719 49),(R Z6737 u30 30),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,Z7649,(R u65 Z227 65)⟩,⟨(R u22 Z1026 22),(R Z5131 u106 106),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1977,Z6072,Z1977,Z1977⟩,⟨Z2912,Z6900,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z415 1),Z4070,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1303,(R Z5511 u90 90),Z1303,Z1303⟩,⟨(R u108 Z2276 108),(R Z6250 u30 30),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u108 Z3105 108),Z7026,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4737 u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1492,(R Z5708 u102 102),Z1492,Z1492⟩,⟨(R u113 Z2537 113),(R Z6500 u30 30),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3259 127),Z7170,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3560,Z7411,(R u1 Z103 1)⟩,⟨(R u15 Z764 15),(R Z4982 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1822,Z5956,Z1822,Z1822⟩,⟨(R u22 Z2768 22),(R Z6762 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨Z284,Z3773,(R Z7709 u30 30),Z284⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),(R Z5160 u102 102),(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R u104 Z2075 104),Z6120,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2965,(R Z6921 u30 30),Z2965,Z2965⟩⟩,⟨⟨Z462,(R Z4370 u90 90),Z462,Z462⟩,⟨Z1381,(R Z5539 u90 90),Z1381,Z1381⟩,⟨Z2314,Z6302,Z2314,Z2314⟩,⟨(R u63 Z3138 63),Z7056,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u108 Z611 108),Z4767,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z5733 u106 106),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u113 Z2570 113),Z6562,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3292 127),(R Z7196 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z159,Z3615,Z7444,Z159⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z5024 u102 102),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u108 (R u104 Z1861 104) 108),Z5992,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,⟨(R u63 Z2815 63),Z6820,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3847,Z7767,(R u79 Z331 79)⟩,⟨Z1181,(R Z5419 u90 90),Z1181,Z1181⟩,⟨Z2108,Z6166,Z2108,Z2108⟩,⟨(R (R Z3014 u90 90) u106 106),Z6965,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R Z506 u90 90),(R Z4478 u102 102),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1406,(R (R Z5567 u90 90) u106 106),Z1406,Z1406⟩,⟨(R u48 (R u46 Z2359 46) 48),Z6404,(R u48 (R u46 Z2359 46) 48),(R u48 (R u46 Z2359 46) 48)⟩,⟨(R u46 Z3194 46),Z7101,(R u46 Z3194 46),(R u46 Z3194 46)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4842 u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u88 Z1646 88),(R Z5760 u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2632 113),Z6620,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3328,(R Z7235 u82 82),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,(R (R Z7240 u30 30) u82 82),(R u1 Z4 1)⟩,⟨(R u46 Z680 46),Z4856,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5781,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,Z6662,Z2645,Z2645⟩⟩,⟨⟨(R Z167 u20 20),Z3620,Z7477,(R Z167 u20 20)⟩,⟨(R u22 Z882 22),(R Z5036 u106 106),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1874,Z6006,Z1874,Z1874⟩,⟨(R u127 Z2840 127),(R Z6830 u30 30),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3860,Z7815,(R u79 Z343 79)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5428 u90 90),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2135,(R Z6174 u82 82),Z2135,Z2135⟩,⟨(R u63 Z3024 63),Z6972,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4517 u102 102),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R Z1416 u20 20),(R Z5578 u90 90),(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨(R u48 (R u46 Z2364 46) 48),Z6416,(R u48 (R u46 Z2364 46) 48),(R u48 (R u46 Z2364 46) 48)⟩,⟨Z3214,Z7108,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3452,(R Z7270 u82 82),(R u65 Z30 65)⟩,⟨(R Z723 u110 110),Z4903,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5810 u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u84 Z2688 84),(R Z6720 u30 30),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u1 Z199 1),Z3680,Z7621,(R u1 Z199 1)⟩,⟨Z969,(R Z5102 u90 90),Z969,Z969⟩,⟨Z1923,Z6050,Z1923,Z1923⟩,⟨(R u104 Z2888 104),Z6885,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z390,(R Z3994 u90 90),Z390,Z390⟩,⟨(R Z1283 u90 90),(R (R Z5474 u102 102) u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2214 u44 44) u47 47),(R Z6222 u82 82),(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3071,Z6999,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z557 79),(R Z4618 u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1465,(R Z5636 u106 106),Z1465,Z1465⟩,⟨(R u113 Z2525 113),Z6464,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3248 127),Z7134,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R Z7352 u30 30),(R u65 Z65 65)⟩,⟨(R u79 Z751 79),Z4965,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1797,(R Z5852 u106 106),Z1797,Z1797⟩,⟨(R u113 Z2738 113),Z6746,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3756,Z7677,(R u65 Z239 65)⟩,⟨Z1064,Z5142,Z1064,Z1064⟩,⟨(R u104 Z2004 104),Z6094,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u49 Z2930 49),(R (R Z6906 u30 30) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4142,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5518 u90 90),Z1341,Z1341⟩,⟨(R (R u108 (R Z2290 u106 106) 108) u112 112),Z6260,(R (R u108 (R Z2290 u106 106) 108) u112 112),(R (R u108 (R Z2290 u106 106) 108) u112 112)⟩,⟨Z3110,(R Z7038 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u108 Z595 108),(R Z4744 u106 106),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1497,Z5716,Z1497,Z1497⟩,⟨(R u49 Z2543 49),(R Z6526 u30 30),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,(R (R Z7177 u30 30) u82 82),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3577,Z7425,(R u65 Z118 65)⟩,⟨(R u79 Z785 79),(R Z4993 u102 102),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1847,Z5966,Z1847,Z1847⟩,⟨Z2790,Z6784,Z2790,Z2790⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3800,(R Z7731 u30 30),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1153 u24 24),Z5166,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u104 Z2081 104) u112 112),Z6132,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z2984,Z6930,Z2984,Z2984⟩⟩,⟨⟨Z475,(R (R Z4394 u90 90) u106 106),Z475,Z475⟩,⟨Z1389,(R Z5548 u90 90),Z1389,Z1389⟩,⟨(R Z2342 u110 110),Z6314,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3154 127),Z7067,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4813 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5740,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,Z6572,Z2594,Z2594⟩,⟨(R Z3316 u112 112),(R Z7217 u82 82),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3393,(R (R Z7247 u30 30) u82 82),(R u1 Z15 1)⟩,⟨Z702,Z4865,Z702,Z702⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5790 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2658,Z6670,Z2658,Z2658⟩⟩,⟨⟨(R u84 Z177 84),Z3637,Z7576,(R u84 Z177 84)⟩,⟨Z935,(R Z5041 u106 106),Z935,Z935⟩,⟨Z1885,Z6022,Z1885,Z1885⟩,⟨(R u127 Z2849 127),Z6842,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z353,Z3866,Z7842,Z353⟩,⟨Z1236,(R Z5436 u106 106),Z1236,Z1236⟩,⟨Z2144,(R Z6186 u82 82),Z2144,Z2144⟩,⟨(R u63 Z3036 63),Z6979,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4522,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1426,Z5598,Z1426,Z1426⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6438,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3224 u110 110),Z7115,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,(R Z7290 u82 82),(R u1 Z36 1)⟩,⟨(R u15 Z735 15),Z4910,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5817 u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2694,Z6725,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z207 1),Z3697,Z7632,(R u1 Z207 1)⟩,⟨(R u84 Z1004 84),(R (R Z5108 u90 90) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u46 Z1932 46),(R Z6058 u30 30),(R u46 Z1932 46),(R u46 Z1932 46)⟩,⟨(R u104 Z2897 104),(R Z6890 u30 30),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4014 u102 102),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1290,(R Z5489 u106 106),Z1290,Z1290⟩,⟨(R u108 Z2219 108),(R Z6230 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3089,Z7008,Z3089,Z3089⟩⟩,⟨⟨Z568,(R Z4654 u106 106),Z568,Z568⟩,⟨Z1478,(R Z5656 u106 106),Z1478,Z1478⟩,⟨(R u113 Z2529 113),Z6484,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3252 127),Z7143,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3538,Z7368,(R Z87 u82 82)⟩,⟨(R u79 Z757 79),(R (R Z4970 u90 90) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1812,Z5890,Z1812,Z1812⟩,⟨(R u113 Z2745 113),(R Z6751 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z256,Z3761,(R Z7689 u30 30),Z256⟩,⟨(R Z1072 u86 86),Z5147,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2010 104),(R Z6102 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2946 113),(R Z6911 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4164 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1362,(R (R Z5525 u90 90) u106 106),Z1362,Z1362⟩,⟨(R (R u108 (R Z2294 u106 106) 108) u112 112),Z6282,(R (R u108 (R Z2294 u106 106) 108) u112 112),(R (R u108 (R Z2294 u106 106) 108) u112 112)⟩,⟨Z3115,(R Z7043 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z603,Z4756,Z603,Z603⟩,⟨Z1536,(R Z5720 u102 102),Z1536,Z1536⟩,⟨(R u49 Z2547 49),Z6536,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3269 63),(R Z7186 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3589,Z7432,(R u65 Z129 65)⟩,⟨(R u79 Z790 79),(R Z5005 u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u108 Z1852 108),Z5978,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6808,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3826,Z7745,(R u15 Z305 15)⟩,⟨(R u88 Z1159 88),(R Z5175 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2086,Z6140,Z2086,Z2086⟩,⟨Z2989,(R Z6935 u30 30),Z2989,Z2989⟩⟩,⟨⟨Z481,Z4422,Z481,Z481⟩,⟨Z1394,(R (R Z5554 u90 90) u102 102),Z1394,Z1394⟩,⟨Z2347,Z6338,Z2347,Z2347⟩,⟨(R u127 Z3166 127),Z7079,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4819 u90 90) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5750,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z6592,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3320,(R Z7225 u82 82),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3412,(R Z7254 u82 82),(R u65 Z21 65)⟩,⟨Z709,(R Z4874 u102 102),Z709,Z709⟩,⟨Z1712,(R (R Z5797 u102 102) u106 106),Z1712,Z1712⟩,⟨(R Z2671 u20 20),Z6706,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u84 Z183 84),Z3644,(R Z7585 u30 30),(R u84 Z183 84)⟩,⟨(R Z940 u20 20),(R Z5088 u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1894,Z6030,Z1894,Z1894⟩,⟨Z2859,Z6855,Z2859,Z2859⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3880,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1248,(R Z5455 u102 102),Z1248,Z1248⟩,⟨(R u46 Z2154 46),(R Z6194 u82 82),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u127 Z3050 127),(R Z6984 u30 30),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4542,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1430,Z5606,Z1430,Z1430⟩,⟨(R u49 Z2511 49),Z6446,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3228 u110 110),(R Z7119 u30 30),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,Z7305,(R u1 Z40 1)⟩,⟨(R u79 Z743 79),Z4919,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1774,Z5825,Z1774,Z1774⟩,⟨(R u49 Z2707 49),(R Z6731 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3704,Z7643,(R u65 Z221 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z5118 u102 102),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u46 Z1942 46),Z6066,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u88 Z2903 88),Z6895,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z406,Z4038,Z406,Z406⟩,⟨Z1297,Z5508,Z1297,Z1297⟩,⟨Z2231,Z6244,Z2231,Z2231⟩,⟨Z3099,Z7015,Z3099,Z3099⟩⟩,⟨⟨Z579,Z4708,Z579,Z579⟩,⟨Z1482,(R (R Z5673 u102 102) u106 106),Z1482,Z1482⟩,⟨(R u113 Z2534 113),(R Z6494 u30 30),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3256 127),Z7160,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3553,Z7387,(R u1 Z91 1)⟩,⟨(R u15 Z761 15),(R Z4976 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,Z5930,Z1817,Z1817⟩,⟨(R u22 Z2757 22),(R Z6755 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u22 Z267 22),Z3765,(R Z7696 u30 30),(R u22 Z267 22)⟩,⟨(R u22 Z1083 22),Z5156,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2029,Z6110,Z2029,Z2029⟩,⟨(R u113 Z2955 113),Z6917,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4334 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R (R Z5535 u90 90) u106 106),Z1370,Z1370⟩,⟨(R u46 Z2303 46),Z6292,(R u46 Z2303 46),(R u46 Z2303 46)⟩,⟨(R u63 Z3127 63),(R Z7050 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 Z607 108),(R Z4761 u106 106),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1549 u90 90),(R Z5725 u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2551 49),Z6548,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3273 63),(R (R Z7191 u30 30) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z146,Z3596,(R Z7441 u30 30),Z146⟩,⟨(R u49 (R u1 Z821 1) 49),Z5011,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1857 104),(R Z5986 u30 30),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u63 Z2808 63),Z6817,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3832,Z7757,(R u15 Z318 15)⟩,⟨Z1167,Z5190,Z1167,Z1167⟩,⟨Z2104,Z6160,Z2104,Z2104⟩,⟨Z3002,Z6945,Z3002,Z3002⟩⟩,⟨⟨Z485,Z4458,Z485,Z485⟩,⟨Z1400,(R (R Z5559 u90 90) u106 106),Z1400,Z1400⟩,⟨(R u48 (R u46 Z2352 46) 48),Z6346,(R u48 (R u46 Z2352 46) 48),(R u48 (R u46 Z2352 46) 48)⟩,⟨(R u46 Z3183 46),(R Z7096 u30 30),(R u46 Z3183 46),(R u46 Z3183 46)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4829 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5756 u102 102),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2622 113),Z6600,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3325,(R Z7229 u82 82),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3420,(R Z7263 u82 82),(R u65 Z25 65)⟩,⟨(R Z719 u110 110),(R Z4888 u106 106),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1735,(R Z5802 u102 102),Z1735,Z1735⟩,⟨Z2681,(R Z6714 u82 82),Z2681,Z2681⟩⟩,⟨⟨(R u84 Z187 84),Z3661,Z7596,(R u84 Z187 84)⟩,⟨(R u84 Z950 84),(R Z5095 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1918 u102 102),Z6038,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6881,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z380,Z3884,Z380,Z380⟩,⟨Z1260,Z5463,Z1260,Z1260⟩,⟨Z2203,(R Z6202 u82 82),Z2203,Z2203⟩,⟨(R u127 Z3061 127),(R Z6991 u30 30),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4593 u102 102) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u84 Z1440 84),(R Z5620 u102 102),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2517 49),Z6454,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3237 63),(R Z7127 u30 30),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,Z7341,(R u1 Z44 1)⟩,⟨(R u79 Z747 79),(R Z4957 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1788,(R Z5845 u106 106),Z1788,Z1788⟩,⟨(R u113 Z2727 113),Z6738,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3721,Z7650,(R u65 Z232 65)⟩,⟨(R u22 Z1027 22),Z5135,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1989,Z6078,Z1989,Z1989⟩,⟨(R u49 Z2920 49),(R Z6901 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z421 1),Z4074,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1304,(R (R Z5512 u90 90) u102 102),Z1304,Z1304⟩,⟨(R u108 Z2277 108),(R Z6252 u30 30),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3106,Z7034,Z3106,Z3106⟩⟩,⟨⟨(R Z590 u44 44),Z4738,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1493,(R Z5710 u106 106),Z1493,Z1493⟩,⟨(R u113 Z2538 113),(R Z6504 u30 30),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3260 127),Z7171,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3561,(R Z7412 u30 30),(R u1 Z104 1)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4984 u106 106),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1828,Z5958,Z1828,Z1828⟩,⟨(R u22 Z2769 22),(R Z6763 u82 82),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R Z294 u86 86),Z3774,(R Z7710 u30 30),(R Z294 u86 86)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),(R Z5162 u102 102),(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),Z6122,(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨Z2969,Z6922,Z2969,Z2969⟩⟩,⟨⟨Z463,(R Z4374 u90 90),Z463,Z463⟩,⟨Z1382,(R Z5540 u90 90),Z1382,Z1382⟩,⟨Z2338,Z6304,Z2338,Z2338⟩,⟨(R u63 Z3140 63),(R Z7057 u30 30),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z612,(R Z4799 u90 90),Z612,Z612⟩,⟨Z1553,(R Z5735 u106 106),Z1553,Z1553⟩,⟨(R u113 Z2572 113),Z6564,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3294 127),(R Z7199 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3616,Z7450,(R Z162 u20 20)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5026 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5994,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨(R u63 Z2820 63),Z6826,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3848,Z7768,(R u79 Z334 79)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5420 u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2130 u106 106),Z6168,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6968,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4486 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1407,(R (R Z5569 u90 90) u106 106),Z1407,Z1407⟩,⟨(R u48 (R u46 Z2360 46) 48),(R Z6406 u30 30),(R u48 (R u46 Z2360 46) 48),(R u48 (R u46 Z2360 46) 48)⟩,⟨(R Z3199 u30 30),Z7104,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z660 79),Z4849,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u88 Z1647 88),Z5763,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2633 113),Z6622,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3351,(R Z7236 u82 82),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3375,(R (R Z7242 u30 30) u82 82),(R u1 Z5 1)⟩,⟨(R u46 Z686 46),Z4857,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5787,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,Z6664,Z2647,Z2647⟩⟩,⟨⟨Z172,Z3632,Z7486,Z172⟩,⟨(R Z888 u20 20),(R Z5037 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1875,Z6008,Z1875,Z1875⟩,⟨(R u127 Z2841 127),(R Z6836 u30 30),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3861,Z7817,(R u79 Z344 79)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5430 u90 90),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u46 Z2141 46),(R Z6176 u82 82),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u63 Z3025 63),Z6973,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,(R Z4518 u102 102),Z512,Z512⟩,⟨(R Z1418 u20 20),(R Z5580 u90 90),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u46 Z2368 46),Z6418,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨Z3216,Z7109,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3460,(R Z7271 u82 82),(R u65 Z31 65)⟩,⟨(R u15 Z728 15),Z4906,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5814 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u84 Z2691 84),Z6721,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3684,Z7622,(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5103 u90 90),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u46 Z1929 46),Z6052,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u88 Z2889 88),Z6886,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u88 Z391 88),Z3998,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1285 u90 90),(R Z5479 u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2215 u47 47),(R Z6224 u82 82),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3073,Z7000,Z3073,Z3073⟩⟩,⟨⟨Z562,(R Z4621 u106 106),Z562,Z562⟩,⟨(R Z1468 u30 30),Z5650,(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2526 113),Z6470,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3249 127),Z7135,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3528,Z7353,(R u65 Z66 65)⟩,⟨(R u79 Z752 79),(R Z4966 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1798,Z5854,Z1798,Z1798⟩,⟨(R u113 Z2739 113),Z6747,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z244,Z3758,Z7685,Z244⟩,⟨Z1065,Z5143,Z1065,Z1065⟩,⟨(R u104 Z2006 104),Z6096,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u49 Z2932 49),(R Z6907 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4146,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R Z5519 u90 90),Z1343,Z1343⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),Z6264,(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨(R u108 Z3111 108),(R Z7040 u82 82),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u108 Z600 108),Z4749,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1499,(R Z5717 u102 102),Z1499,Z1499⟩,⟨(R u49 Z2544 49),(R Z6528 u30 30),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3266 63),(R Z7178 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,Z7426,(R u65 Z126 65)⟩,⟨(R u79 Z786 79),(R Z4995 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z5968,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,⟨(R Z2800 u102 102),Z6790,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3813,(R Z7732 u30 30),(R (R Z299 u86 86) u102 102)⟩,⟨(R Z1154 u24 24),Z5169,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),Z6134,(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨Z2986,Z6931,Z2986,Z2986⟩⟩,⟨⟨Z476,(R Z4402 u90 90),Z476,Z476⟩,⟨Z1390,(R Z5550 u90 90),Z1390,Z1390⟩,⟨(R Z2343 u110 110),Z6316,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3162 127),Z7069,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4814 u90 90),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5742,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2595 49),Z6578,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3317,(R Z7218 u82 82),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3395,(R Z7248 u82 82),(R u1 Z18 1)⟩,⟨Z703,Z4866,Z703,Z703⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5791 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2664,Z6672,Z2664,Z2664⟩⟩,⟨⟨Z178,Z3639,Z7577,Z178⟩,⟨Z937,Z5050,Z937,Z937⟩,⟨Z1886,Z6024,Z1886,Z1886⟩,⟨(R u127 Z2850 127),Z6846,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z354,Z3868,Z7852,Z354⟩,⟨Z1238,Z5441,Z1238,Z1238⟩,⟨Z2145,(R Z6188 u82 82),Z2145,Z2145⟩,⟨(R u63 Z3037 63),Z6980,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4526 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1427,(R Z5599 u102 102),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6440,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3225,Z7116,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,(R Z7291 u82 82),(R u1 Z37 1)⟩,⟨(R u15 Z736 15),(R Z4912 u102 102),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1765,(R Z5818 u106 106),Z1765,Z1765⟩,⟨Z2700,Z6728,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z211 1),Z3699,(R Z7640 u30 30),(R u1 Z211 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5112 u90 90),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u46 Z1933 46),(R Z6060 u30 30),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u88 Z2898 88),Z6891,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u104 Z397 104),Z4018,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1291,(R Z5491 u106 106),Z1291,Z1291⟩,⟨(R u108 Z2223 108),(R Z6232 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3092 u44 44),Z7010,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z573,(R Z4656 u106 106),Z573,Z573⟩,⟨Z1479,Z5661,Z1479,Z1479⟩,⟨(R u113 Z2530 113),Z6486,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3253 127),Z7144,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z88,Z3540,Z7369,Z88⟩,⟨Z758,(R (R Z4972 u90 90) u106 106),Z758,Z758⟩,⟨Z1813,Z5914,Z1813,Z1813⟩,⟨Z2750,(R Z6752 u82 82),Z2750,Z2750⟩⟩,⟨⟨(R u22 Z261 22),Z3762,(R Z7691 u30 30),(R u22 Z261 22)⟩,⟨(R Z1074 u86 86),(R Z5148 u102 102),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2013 104),(R Z6104 u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2947 113),(R Z6914 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4178,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1364,(R Z5529 u90 90),Z1364,Z1364⟩,⟨Z2295,Z6284,Z2295,Z2295⟩,⟨(R u108 Z3116 108),(R Z7044 u82 82),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z604 108),Z4757,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1542,(R Z5722 u102 102),Z1542,Z1542⟩,⟨(R u49 Z2548 49),Z6538,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7187 u82 82),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3591,Z7433,(R u65 Z130 65)⟩,⟨(R u79 Z792 79),Z5007,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u108 Z1853 108),Z5980,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6809,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3829,Z7746,(R u15 Z308 15)⟩,⟨(R u88 Z1161 88),(R Z5177 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2087,Z6146,Z2087,Z2087⟩,⟨Z2990,Z6936,Z2990,Z2990⟩⟩,⟨⟨Z482,Z4426,Z482,Z482⟩,⟨Z1395,(R (R Z5556 u90 90) u102 102),Z1395,Z1395⟩,⟨(R u48 (R u46 Z2349 46) 48),Z6340,(R u48 (R u46 Z2349 46) 48),(R u48 (R u46 Z2349 46) 48)⟩,⟨Z3175,Z7080,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z646 79),(R Z4823 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1606,Z5751,Z1606,Z1606⟩,⟨(R u49 Z2607 49),Z6594,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3321,(R Z7226 u82 82),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,(R Z7255 u82 82),(R u65 Z22 65)⟩,⟨Z711,(R Z4875 u102 102),Z711,Z711⟩,⟨Z1723,(R (R Z5799 u102 102) u106 106),Z1723,Z1723⟩,⟨(R Z2672 u20 20),Z6708,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u84 Z184 84),Z3647,(R Z7587 u30 30),(R u84 Z184 84)⟩,⟨(R Z941 u20 20),Z5091,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1896,Z6032,Z1896,Z1896⟩,⟨Z2860,Z6861,Z2860,Z2860⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3881,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1256,Z5456,Z1256,Z1256⟩,⟨(R u46 Z2155 46),(R Z6196 u82 82),(R u46 Z2155 46),(R u46 Z2155 46)⟩,⟨(R u127 Z3051 127),(R Z6986 u30 30),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z543 79),Z4546,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u84 Z1437 84),Z5607,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u49 Z2514 49),Z6448,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R Z3229 u110 110),(R Z7120 u30 30),(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,Z7330,(R u1 Z41 1)⟩,⟨(R u79 Z744 79),(R Z4952 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1782,Z5837,Z1782,Z1782⟩,⟨(R u49 Z2712 49),Z6735,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3706,Z7644,(R u65 Z225 65)⟩,⟨Z1023,(R Z5120 u106 106),Z1023,Z1023⟩,⟨Z1943,Z6068,Z1943,Z1943⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6898,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z411 1),Z4042,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1298,(R Z5509 u90 90),Z1298,Z1298⟩,⟨Z2235,Z6246,Z2235,Z2235⟩,⟨(R u108 Z3100 108),Z7024,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z582,Z4726,Z582,Z582⟩,⟨Z1490,(R Z5688 u106 106),Z1490,Z1490⟩,⟨(R u113 Z2535 113),(R Z6496 u30 30),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3257 127),Z7161,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3555,Z7395,(R u1 Z92 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4977 u90 90),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1818,Z5942,Z1818,Z1818⟩,⟨Z2761,(R Z6756 u82 82),Z2761,Z2761⟩⟩,⟨⟨Z269,Z3767,(R Z7702 u30 30),Z269⟩,⟨(R u22 Z1086 22),(R (R Z5158 u102 102) u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u104 Z2062 104),Z6112,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u113 Z2956 113),Z6919,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z455,(R Z4341 u106 106),Z455,Z455⟩,⟨Z1371,(R Z5536 u90 90),Z1371,Z1371⟩,⟨(R u46 Z2304 46),Z6298,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u63 Z3128 63),(R Z7051 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u108 Z609 108),Z4765,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R Z1550 u86 86),Z5731,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2568 113),Z6558,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7192 u82 82),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨Z150,Z3613,(R Z7442 u30 30),Z150⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5012 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u108 Z1858 108),(R Z5988 u30 30),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u63 Z2811 63),(R Z6818 u30 30),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3842,Z7758,(R u15 Z320 15)⟩,⟨Z1168,Z5191,Z1168,Z1168⟩,⟨Z2105,Z6162,Z2105,Z2105⟩,⟨(R Z3012 u106 106),Z6959,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z486,Z4462,Z486,Z486⟩,⟨Z1401,(R Z5565 u90 90),Z1401,Z1401⟩,⟨(R u46 Z2357 46),Z6348,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨Z3188,Z7097,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z657 79),(R Z4831 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u88 Z1643 88),(R Z5758 u102 102),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2623 113),Z6608,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3326,(R Z7230 u82 82),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3432,(R Z7264 u82 82),(R u65 Z26 65)⟩,⟨(R Z720 u110 110),Z4891,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1736,(R Z5804 u102 102),Z1736,Z1736⟩,⟨(R u84 Z2682 84),Z6715,(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z189,Z3665,Z7602,Z189⟩,⟨(R u84 Z951 84),Z5099,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1919 u102 102),Z6040,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6882,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z382 88),Z3885,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1273,(R Z5464 u102 102),Z1273,Z1273⟩,⟨Z2204,(R Z6204 u82 82),Z2204,Z2204⟩,⟨(R u127 Z3062 127),Z6992,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4596 u102 102) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1443 u90 90),(R Z5622 u102 102),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2518 49),Z6456,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3238 63),Z7128,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R Z7343 u30 30),(R u1 Z45 1)⟩,⟨(R u79 Z748 79),(R Z4959 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1789,(R Z5846 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2731 113),Z6739,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,Z7651,(R u65 Z233 65)⟩,⟨Z1037,Z5138,Z1037,Z1037⟩,⟨(R (R Z1999 u40 40) u47 47),Z6080,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u49 Z2921 49),(R Z6902 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z423 1),Z4078,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1308,(R (R Z5514 u90 90) u106 106),Z1308,Z1308⟩,⟨(R u108 Z2278 108),Z6254,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3107 108),Z7035,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z591 u44 44),Z4740,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1494,Z5712,Z1494,Z1494⟩,⟨(R u113 Z2540 113),(R Z6512 u30 30),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3261 127),Z7172,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,Z7422,(R u65 Z115 65)⟩,⟨(R u15 Z766 15),Z4988,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1834,Z5960,Z1834,Z1834⟩,⟨(R u22 Z2773 22),Z6781,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R Z295 u102 102),Z3793,(R Z7711 u30 30),(R Z295 u102 102)⟩,⟨Z1129,(R Z5163 u102 102),Z1129,Z1129⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z6126 u30 30),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨Z2977,Z6923,Z2977,Z2977⟩⟩,⟨⟨Z465,(R Z4378 u90 90),Z465,Z465⟩,⟨Z1383,(R Z5541 u90 90),Z1383,Z1383⟩,⟨Z2339,(R Z6306 u30 30),Z2339,Z2339⟩,⟨(R u127 Z3151 127),Z7058,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z618,Z4802,Z618,Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5736 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2573 113),Z6566,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3295 127),(R Z7201 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3617,Z7451,(R Z164 u20 20)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5027 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1863 104),Z5996,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u63 Z2826 63),Z6827,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3849,Z7794,(R u79 Z335 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5422 u90 90) u102 102),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2131 u106 106),(R Z6169 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z3016 u90 90) u106 106),Z6969,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4502,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1410,(R (R Z5570 u90 90) u106 106),Z1410,Z1410⟩,⟨(R u48 (R u46 Z2361 46) 48),Z6410,(R u48 (R u46 Z2361 46) 48),(R u48 (R u46 Z2361 46) 48)⟩,⟨Z3208,Z7105,Z3208,Z3208⟩⟩,⟨⟨Z669,(R Z4850 u102 102),Z669,Z669⟩,⟨(R u88 Z1649 88),(R Z5769 u106 106),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2634 113),Z6624,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3352,(R Z7237 u82 82),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3380,(R (R Z7245 u30 30) u82 82),(R u1 Z9 1)⟩,⟨(R u46 Z689 46),Z4858,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5788,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2652,Z6666,Z2652,Z2652⟩⟩,⟨⟨(R u84 Z173 84),Z3633,Z7488,(R u84 Z173 84)⟩,⟨Z917,(R Z5039 u106 106),Z917,Z917⟩,⟨Z1879,Z6018,Z1879,Z1879⟩,⟨(R u127 Z2846 127),(R Z6837 u30 30),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3863,Z7840,(R u79 Z346 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5432,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u46 Z2142 46),(R Z6182 u82 82),(R u46 Z2142 46),(R u46 Z2142 46)⟩,⟨(R u63 Z3030 63),Z6974,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4519 u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1420 u20 20),(R Z5585 u90 90),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u46 Z2373 46),Z6420,(R u46 Z2373 46),(R u46 Z2373 46)⟩,⟨Z3218,Z7110,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3463,(R Z7281 u82 82),(R u65 Z34 65)⟩,⟨(R u15 Z731 15),(R Z4907 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1761 u102 102),(R Z5815 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u84 Z2692 84),Z6722,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨(R u1 Z201 1),Z3686,Z7630,(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5104 u90 90),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1930,Z6054,Z1930,Z1930⟩,⟨(R u88 Z2892 88),Z6888,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 Z392 104),Z4002,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1286 u90 90),(R Z5480 u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 Z2217 108),(R Z6226 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3082,Z7006,Z3082,Z3082⟩⟩,⟨⟨Z565,Z4638,Z565,Z565⟩,⟨(R Z1470 u30 30),Z5652,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2527 113),Z6472,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3250 127),Z7136,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,Z7356,(R u65 Z68 65)⟩,⟨(R u79 Z753 79),(R Z4967 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1808,Z5882,Z1808,Z1808⟩,⟨(R u113 Z2743 113),(R Z6748 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z247,Z3759,Z7687,Z247⟩,⟨(R Z1070 u86 86),Z5145,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 Z2007 104),Z6098,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2940 113),(R Z6908 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4154 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1344,(R Z5520 u90 90),Z1344,Z1344⟩,⟨(R u108 (R Z2292 u106 106) 108),Z6270,(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨(R u108 Z3113 108),(R Z7041 u82 82),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u108 Z601 108),Z4753,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨Z1529,(R (R Z5718 u102 102) u106 106),Z1529,Z1529⟩,⟨(R u49 Z2545 49),(R Z6530 u30 30),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7180 u82 82),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,Z7428,(R u65 Z127 65)⟩,⟨(R u79 Z787 79),Z5002,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z1850 104),Z5970,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2801 u86 86),Z6791,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z300,Z3816,Z7739,Z300⟩,⟨(R u88 Z1156 88),(R Z5172 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2083,Z6136,Z2083,Z2083⟩,⟨Z2987,Z6933,Z2987,Z2987⟩⟩,⟨⟨Z478,(R Z4410 u90 90),Z478,Z478⟩,⟨Z1392,(R (R Z5551 u90 90) u102 102),Z1392,Z1392⟩,⟨(R Z2344 u110 110),Z6326,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3163 127),Z7070,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4815 u90 90),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5744,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),Z6580,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3318,(R Z7219 u82 82),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3397,(R Z7249 u82 82),(R u65 Z19 65)⟩,⟨Z705,(R (R Z4869 u102 102) u106 106),Z705,Z705⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5794 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2669 u20 20),Z6702,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨(R u84 Z179 84),Z3641,(R Z7578 u30 30),(R u84 Z179 84)⟩,⟨(R Z938 u20 20),Z5054,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1887,Z6026,Z1887,Z1887⟩,⟨(R u127 Z2852 127),Z6847,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z364,Z3874,Z364,Z364⟩,⟨Z1239,(R Z5447 u106 106),Z1239,Z1239⟩,⟨Z2146,(R (R Z6190 u30 30) u82 82),Z2146,Z2146⟩,⟨(R u127 Z3045 127),Z6981,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4527 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u84 Z1428 84),(R Z5601 u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z6442,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R Z3226 u110 110),Z7117,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,(R Z7292 u82 82),(R u1 Z38 1)⟩,⟨(R (R u15 Z741 15) u47 47),(R Z4914 u106 106),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1770,(R Z5820 u106 106),Z1770,Z1770⟩,⟨(R u49 Z2701 49),Z6729,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3701,(R Z7641 u30 30),(R u1 Z212 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5114 u90 90),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z1934,Z6062,Z1934,Z1934⟩,⟨(R u88 Z2900 88),Z6892,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4022 u106 106),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1292,(R Z5492 u106 106),Z1292,Z1292⟩,⟨(R u108 Z2224 108),Z6236,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3094 u44 44),Z7013,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z576,(R Z4662 u106 106),Z576,Z576⟩,⟨Z1480,Z5662,Z1480,Z1480⟩,⟨(R u113 Z2531 113),Z6488,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3254 127),Z7150,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3542,Z7375,(R u1 Z89 1)⟩,⟨(R u15 Z759 15),(R Z4973 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1814,Z5918,Z1814,Z1814⟩,⟨Z2753,(R (R Z6753 u30 30) u82 82),Z2753,Z2753⟩⟩,⟨⟨Z262,Z3763,(R Z7694 u30 30),Z262⟩,⟨Z1075,Z5152,Z1075,Z1075⟩,⟨Z2015,Z6106,Z2015,Z2015⟩,⟨(R u113 Z2952 113),(R Z6915 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4188,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R Z5532 u90 90),Z1366,Z1366⟩,⟨(R u46 Z2300 46),Z6288,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3119,(R Z7045 u82 82),Z3119,Z3119⟩⟩,⟨⟨Z605,(R Z4759 u102 102),Z605,Z605⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5723 u102 102),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2549 49),Z6540,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3271 63),(R Z7189 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨Z139,Z3593,(R Z7434 u30 30),Z139⟩,⟨(R Z810 u112 112),Z5009,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z5982,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6815,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3830,Z7747,(R u15 Z309 15)⟩,⟨(R u88 Z1162 88),Z5184,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2095,Z6148,Z2095,Z2095⟩,⟨Z2991,Z6937,Z2991,Z2991⟩⟩,⟨⟨Z483,Z4430,Z483,Z483⟩,⟨Z1397,(R (R Z5557 u90 90) u102 102),Z1397,Z1397⟩,⟨(R u48 (R u46 Z2350 46) 48),Z6342,(R u48 (R u46 Z2350 46) 48),(R u48 (R u46 Z2350 46) 48)⟩,⟨Z3177,Z7081,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z647 79),(R Z4825 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1627 u24 24) u30 30),Z5752,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2610 49),Z6596,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3323,(R (R Z7227 u30 30) u82 82),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,(R Z7256 u82 82),(R u65 Z23 65)⟩,⟨Z714,(R Z4886 u106 106),Z714,Z714⟩,⟨Z1733,(R (R Z5800 u102 102) u106 106),Z1733,Z1733⟩,⟨(R Z2673 u20 20),Z6710,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z185,Z3649,Z7588,Z185⟩,⟨(R u84 Z948 84),(R Z5093 u102 102),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1897,(R Z6034 u82 82),Z1897,Z1897⟩,⟨Z2870,Z6872,Z2870,Z2870⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3882,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1257,(R Z5457 u106 106),Z1257,Z1257⟩,⟨Z2156,(R Z6198 u82 82),Z2156,Z2156⟩,⟨(R u127 Z3056 127),(R Z6989 u30 30),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4550,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u84 Z1438 84),Z5615,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2515 49),(R Z6450 u30 30),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3233 63),(R Z7125 u30 30),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,Z7331,(R u1 Z42 1)⟩,⟨(R u79 Z745 79),Z4955,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1783,(R Z5838 u106 106),Z1783,Z1783⟩,⟨(R u49 Z2717 49),Z6736,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,Z7646,(R u65 Z226 65)⟩,⟨(R u22 Z1025 22),Z5125,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u46 Z1944 46),Z6070,(R u46 Z1944 46),(R u46 Z1944 46)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6899,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z414 1),Z4046,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1302,(R Z5510 u90 90),Z1302,Z1302⟩,⟨Z2241,Z6248,Z2241,Z2241⟩,⟨Z3101,Z7025,Z3101,Z3101⟩⟩,⟨⟨(R Z587 u44 44),Z4733,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1491,(R Z5692 u106 106),Z1491,Z1491⟩,⟨(R u113 Z2536 113),(R Z6498 u30 30),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3258 127),Z7162,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3559,Z7397,(R u1 Z101 1)⟩,⟨(R u15 Z763 15),Z4980,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1821,Z5954,Z1821,Z1821⟩,⟨Z2767,(R Z6761 u82 82),Z2767,Z2767⟩⟩,⟨⟨Z275,Z3771,(R Z7703 u30 30),Z275⟩,⟨(R u22 Z1095 22),(R Z5159 u102 102),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u104 Z2063 104),Z6118,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u113 Z2958 113),Z6920,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z459,(R Z4342 u106 106),Z459,Z459⟩,⟨Z1377,(R Z5537 u90 90),Z1377,Z1377⟩,⟨Z2313,Z6301,Z2313,Z2313⟩,⟨(R u63 Z3137 63),(R Z7052 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u108 Z610 108),Z4766,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5732 u106 106),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2569 113),Z6560,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3291 127),(R Z7193 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z152,Z3614,(R Z7443 u30 30),Z152⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5022 u102 102) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u108 Z1859 108),Z5990,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u63 Z2814 63),Z6819,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3843,Z7766,(R u79 Z328 79)⟩,⟨Z1171,(R Z5418 u90 90),Z1171,Z1171⟩,⟨Z2107,Z6164,Z2107,Z2107⟩,⟨(R Z3013 u90 90),(R Z6960 u30 30),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z496,Z4470,Z496,Z496⟩,⟨Z1404,(R (R Z5566 u90 90) u106 106),Z1404,Z1404⟩,⟨(R u46 Z2358 46),Z6402,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨(R u46 Z3189 46),Z7098,(R u46 Z3189 46),(R u46 Z3189 46)⟩⟩,⟨⟨(R u79 Z658 79),Z4836,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1645,(R Z5759 u102 102),Z1645,Z1645⟩,⟨(R u113 Z2624 113),Z6618,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3327,(R Z7232 u82 82),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3434,(R Z7266 u82 82),(R u65 Z28 65)⟩,⟨(R Z721 u110 110),Z4901,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1737,(R Z5806 u102 102),Z1737,Z1737⟩,⟨Z2684,Z6716,Z2684,Z2684⟩⟩,⟨⟨Z194,Z3666,Z7604,Z194⟩,⟨(R u84 Z952 84),Z5100,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1920 u102 102),Z6042,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6883,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z386 104),Z3886,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1274,(R Z5466 u106 106),Z1274,Z1274⟩,⟨(R (R Z2210 u44 44) u47 47),(R Z6210 u82 82),(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨(R u127 Z3063 127),Z6993,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4602 u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,(R Z5623 u102 102),Z1447,Z1447⟩,⟨(R u49 Z2520 49),Z6458,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3241 63),Z7129,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3503,(R Z7350 u30 30),(R u65 Z62 65)⟩,⟨(R u79 Z749 79),Z4961,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1791,(R Z5850 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2732 113),Z6742,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3724,Z7657,(R u65 Z237 65)⟩,⟨Z1038,(R Z5139 u102 102),Z1038,Z1038⟩,⟨(R (R Z2001 u40 40) u47 47),Z6090,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u49 Z2927 49),(R Z6904 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z424 1),Z4114,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1311 u30 30),(R Z5515 u90 90),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u108 Z2288 108),Z6256,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3108,Z7036,Z3108,Z3108⟩⟩,⟨⟨Z593,Z4741,Z593,Z593⟩,⟨Z1495,Z5714,Z1495,Z1495⟩,⟨Z2541,(R Z6522 u30 30),Z2541,Z2541⟩,⟨(R u127 Z3262 127),(R Z7173 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3570,(R Z7423 u30 30),(R u65 Z116 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4989,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u104 Z1845 104),(R Z5962 u82 82),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2774,(R Z6782 u30 30),Z2774,Z2774⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3794,(R Z7720 u30 30),(R (R Z296 u86 86) u102 102)⟩,⟨Z1142,(R Z5164 u102 102),Z1142,Z1142⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z6128 u30 30),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨Z2978,Z6924,Z2978,Z2978⟩⟩,⟨⟨Z471,(R (R Z4386 u90 90) u102 102),Z471,Z471⟩,⟨Z1387,(R (R Z5542 u90 90) u102 102),Z1387,Z1387⟩,⟨Z2340,Z6310,Z2340,Z2340⟩,⟨(R u127 Z3152 127),Z7062,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4804 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5737 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),Z6568,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3297 127),(R Z7215 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3618,Z7458,(R Z165 u20 20)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5028 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨(R u127 Z2834 127),Z6828,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3854,Z7795,(R u79 Z340 79)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5424 u90 90) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2133 u106 106),(R Z6170 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6970,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4506,(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1413,(R (R Z5571 u90 90) u106 106),Z1413,Z1413⟩,⟨(R u48 (R u46 Z2362 46) 48),Z6412,(R u48 (R u46 Z2362 46) 48),(R u48 (R u46 Z2362 46) 48)⟩,⟨Z3210,Z7106,Z3210,Z3210⟩⟩,⟨⟨Z671,(R Z4852 u106 106),Z671,Z671⟩,⟨(R u88 Z1650 88),(R Z5772 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2635 113),Z6626,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3353,(R (R Z7238 u30 30) u82 82),Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35157 ok35157)
