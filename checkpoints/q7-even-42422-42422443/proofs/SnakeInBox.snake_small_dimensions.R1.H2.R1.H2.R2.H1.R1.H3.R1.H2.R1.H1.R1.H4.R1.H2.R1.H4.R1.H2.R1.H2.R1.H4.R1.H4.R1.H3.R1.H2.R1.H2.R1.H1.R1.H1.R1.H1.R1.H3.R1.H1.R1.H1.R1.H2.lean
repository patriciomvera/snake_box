import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s30845 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 134154378182736) (lf 57349)) (node (lf 100617059377319) (lf 1135030259721961496) (lf 100617059377319) (lf 100617059377319)) (node (lf 1695823) (lf 108858027065356) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 1062930883167813644) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 107212853379100) (lf 1098997064119582808) (lf 1138699)) (node (lf 129754989961386) (lf 8855256902879259574312) (lf 129754989961386) (lf 129754989961386)) (node (lf 48933972254741) (lf 860285396771553322) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577896681) (lf 114359142055956) (lf 16577896681) (lf 16577896681))) (node (node (lf 5704491029) (lf 1135012670153392192) (lf 5704491029) (lf 5704491029)) (node (lf 35737953558553) (lf 8265123224305089069100) (lf 35737953558553) (lf 35737953558553)) (node (lf 778327) (lf 129757338239032) (lf 778327) (lf 778327)) (node (lf 8658067569) (lf 14093533220) (lf 8658067569) (lf 8658067569))) (node (node (lf 103914654638229) (lf 138548129792016) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581247) (lf 123159664394326) (lf 1581247) (lf 1581247)) (node (lf 16577798375) (lf 1099000919121363032) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 115460130095146) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3539313) (lf 882803388063350834) (lf 1597579)) (node (lf 57728185999399) (lf 8855220867485170778140) (lf 57728185999399) (lf 57728185999399)) (node (lf 8781650092016033906830) (lf 14966489108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577380161132323242088) (lf 891806189405683724) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 837764099630121004) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 8855364989270316662824) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 13154115652) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599027) (lf 846758097833099284) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159239) (lf 981897981551394894) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 864791189650931766) (lf 138001394393259) (lf 138001394393259)) (node (lf 1013431976446263456) (lf 1004418178778546244) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3293449) (lf 127550328602660) (lf 3293449) (lf 3293449))) (node (node (lf 1319067) (lf 819747494782369816) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 981902372551442516) (lf 680003) (lf 680003)) (node (lf 132506789404841) (lf 6567707497755597504520) (lf 132506789404841) (lf 132506789404841)) (node (lf 3342661) (lf 107764085456946) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221568645) (lf 3539327) (lf 891820483057057848) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 113260167282716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16175079633) (lf 1044916484390510612) (lf 16175079633) (lf 16175079633)) (node (lf 7986896947) (lf 107756703383564) (lf 7986896947) (lf 7986896947))) (node (node (lf 9346855575561) (lf 11678277678) (lf 9346855575561) (lf 9346855575561)) (node (lf 7852236851) (lf 7084387488397454164012) (lf 7852236851) (lf 7852236851)) (node (lf 1794139) (lf 14967046232) (lf 1794139) (lf 1794139)) (node (lf 68727329235005) (lf 7748569341049868779540) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 84628054252200188107194376) (lf 1080987068958376032) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 68723570860077) (lf 8855301948771138011194) (lf 68723570860077) (lf 68723570860077)) (node (lf 1892515) (lf 1062972120894373958) (lf 1892515) (lf 1892515)) (node (lf 3375389) (lf 1098992666072973348) (lf 3375389) (lf 3375389))) (node (node (lf 2214830105) (lf 1135001672419213336) (lf 2214830105) (lf 2214830105)) (node (lf 12027736550504854511682) (lf 122608163479612) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726059) (lf 91268592222216) (lf 15906726059) (lf 15906726059)) (node (lf 3260753) (lf 15838576696) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1122313) (lf 1335320) (lf 9002983988851651575868) (lf 1122313)) (node (lf 33538124898341) (lf 9298140883638609985564) (lf 33538124898341) (lf 33538124898341)) (node (lf 1089990970752647314) (lf 114355585286180) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980549875) (lf 882786895388770324) (lf 16980549875) (lf 16980549875))) (node (node (lf 5570256915) (lf 12483584058) (lf 5570256915) (lf 5570256915)) (node (lf 65424633258023) (lf 11543412780) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555816989) (lf 882803389875388466) (lf 53332555816989) (lf 53332555816989)) (node (lf 139104597409980) (lf 1062940778772611108) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 12550627467) (lf 8855193839290336739344) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021037) (lf 8265123235300205346880) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852564517) (lf 114362027835472) (lf 7852564517) (lf 7852564517)) (node (lf 3227943) (lf 107763280150566) (lf 3227943) (lf 3227943))) (node (node (lf 1008911880453062800) (lf 105558753935384) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 15772278987) (lf 74773166784520) (lf 15772278987) (lf 15772278987)) (node (lf 16175177963) (lf 846751500763332616) (lf 16175177963) (lf 16175177963)) (node (lf 3244381) (lf 127556503011396) (lf 3244381) (lf 3244381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178861) (lf 134154512400466) (lf 77978150488493595035746308)) (node (lf 127005875314855) (lf 756690504942682140) (lf 127005875314855) (lf 127005875314855)) (node (lf 100949364644899552838074382) (lf 122609640030220) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194343) (lf 103358119837708) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033517067) (lf 1080971123422527516) (lf 5033517067) (lf 5033517067)) (node (lf 61026049810471) (lf 7600923341861002149928) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327672045589) (lf 936853737262678058) (lf 64327672045589) (lf 64327672045589)) (node (lf 135256306680024) (lf 127553281785876) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 10000416900) (lf 1597524) (lf 10000416900) (lf 10000416900)) (node (lf 3825541145) (lf 9298167914032467279916) (lf 3825541145) (lf 3825541145)) (node (lf 1827031) (lf 1004413780195098684) (lf 1827031) (lf 1827031)) (node (lf 8657969217) (lf 15838576676) (lf 8657969217) (lf 8657969217))) (node (node (lf 103364630364308) (lf 9298140877041540218896) (lf 103364630364308) (lf 103364630364308)) (node (lf 1581121) (lf 131956025983066) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 1099005865245966440) (lf 16040911015) (lf 16040911015)) (node (lf 3375425) (lf 129753781469226) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3449251) (lf 1098976173398360114) (lf 1089541)) (node (lf 57727112224777) (lf 7600896313666168111132) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843434513) (lf 882810540257738772) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132188991568) (lf 458764) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 5301985295) (lf 11543273516) (lf 5301985295) (lf 5301985295)) (node (lf 133603213598867) (lf 8265123222106065813544) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571222) (lf 14966898758) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846315739) (lf 972858889278521364) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759301641) (lf 117660831105108) (lf 31337759301641) (lf 31337759301641)) (node (lf 9224227824150620029082) (lf 123157516910646) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 876647) (lf 107758515617860) (lf 876647) (lf 876647)) (node (lf 3260685) (lf 103360267517988) (lf 3260685) (lf 3260685))) (node (node (lf 1826977) (lf 92364614205464) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 1080983764853276756) (lf 1728707) (lf 1728707)) (node (lf 15638241449) (lf 8707529810309797806088) (lf 15638241449) (lf 15638241449)) (node (lf 3342663) (lf 127555295051826) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617319431) (lf 774708755769425936) (lf 1098986069003108408) (lf 2617319431)) (node (lf 129204361732267) (lf 131951865233436) (lf 129204361732267) (lf 129204361732267)) (node (lf 1080987069898670224) (lf 1564708) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16846332147) (lf 972880879511109644) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035389081661512712200) (lf 1135014320159031342) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 4094107685) (lf 8043618180232095678508) (lf 4094107685) (lf 4094107685)) (node (lf 51133398212635) (lf 15570821224) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672658288700) (lf 945837291782946836) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3959660571) (lf 864770297587499024) (lf 3959660571) (lf 3959660571)) (node (lf 8389140541) (lf 138550948364346) (lf 8389140541) (lf 8389140541)) (node (lf 1990851) (lf 945866978798223434) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 1098993765584617508) (lf 3359007) (lf 3359007))) (node (node (lf 2214797329) (lf 11677319192) (lf 2214797329) (lf 2214797329)) (node (lf 127008023109831) (lf 860280996443275272) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 9127264264) (lf 16846250155) (lf 16846250155)) (node (lf 3227987) (lf 114361826410556) (lf 3227987) (lf 3227987)))) (node (node (node (lf 22541129293829) (lf 123156241842200) (lf 972885277826285636) (lf 22541129293829)) (node (lf 59927477723179) (lf 6862963506918730334248) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327403610195) (lf 122610042732580) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986896983) (lf 972858889278357524) (lf 7986896983) (lf 7986896983))) (node (node (lf 12013707411) (lf 981891933633462330) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 131952938975276) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057749) (lf 1004418177570586674) (lf 68725987057749) (lf 68725987057749)) (node (lf 1007727) (lf 909820588183601188) (lf 1007727) (lf 1007727))) (node (node (lf 1286173) (lf 8855211853688846254096) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 13825114190) (lf 139101174472861) (lf 139101174472861)) (node (lf 15638241477) (lf 1062972121565462608) (lf 15638241477) (lf 15638241477)) (node (lf 3195179) (lf 129753513033766) (lf 3195179) (lf 3195179))) (node (node (lf 352291) (lf 688152) (lf 352291) (lf 352291)) (node (lf 15772246155) (lf 1062924286098661384) (lf 15772246155) (lf 15772246155)) (node (lf 15906726061) (lf 945830694713180168) (lf 15906726061) (lf 15906726061)) (node (lf 3375457) (lf 114362497499206) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 134154915053656) (lf 1335429)) (node (lf 8486285992611741450374) (lf 94568469331996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858267791) (lf 127550328922124) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943791) (lf 114354578292748) (lf 16040943791) (lf 16040943791))) (node (node (lf 909820593553129611) (lf 864783498371137576) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 131403384971431) (lf 9298023796645367906344) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106587207) (lf 12819251250) (lf 48934106587207) (lf 48934106587207)) (node (lf 16376463576) (lf 7231925398996240449556) (lf 16376463576) (lf 16376463576))) (node (node (lf 1677910035) (lf 15033720928) (lf 1677910035) (lf 1677910035)) (node (lf 67623924949035) (lf 113261375242286) (lf 67623924949035) (lf 67623924949035)) (node (lf 106389051217826615441096736) (lf 891820491177246788) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3219847) (lf 936846584397053988) (lf 3219847) (lf 3219847))) (node (node (lf 270351) (lf 864776894657298456) (lf 270351) (lf 270351)) (node (lf 11806492703664705601568) (lf 138554572243056) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 9076870068535266164902) (lf 9126903816) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506497) (lf 846770194608521258) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 3391869) (lf 8707908135768241799218) (lf 4630585349)) (node (lf 15570641062) (lf 9297996768450533867548) (lf 15570641062) (lf 15570641062)) (node (lf 1513271052884099088) (lf 909808494965243924) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507057856721) (lf 13959299084) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 13892722831) (lf 981879287706239020) (lf 13892722831) (lf 13892722831)) (node (lf 1089973376418857106) (lf 9298239969427482083368) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332287348821) (lf 13959299135) (lf 53332287348821) (lf 53332287348821)) (node (lf 16846119099) (lf 1098959680723943444) (lf 16846119099) (lf 16846119099))) (node (node (lf 48932092846101) (lf 1008923975214694486) (lf 48932092846101) (lf 48932092846101)) (node (lf 4362575931) (lf 1008906378532257846) (lf 4362575931) (lf 4362575931)) (node (lf 1892581) (lf 1062972120760156228) (lf 1892581) (lf 1892581)) (node (lf 3440913) (lf 972885277557686308) (lf 3440913) (lf 3440913))) (node (node (lf 1826971) (lf 819749693805658136) (lf 1826971) (lf 1826971)) (node (lf 1459221259480481796) (lf 8265123247394833252438) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315742795) (lf 801715503818375176) (lf 7315742795) (lf 7315742795)) (node (lf 3260747) (lf 13153894456) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10134560903) (lf 107212048072720) (lf 1062964968028782648) (lf 10134560903)) (node (lf 129205167055019) (lf 8265069172313467502620) (lf 129205167055019) (lf 129205167055019)) (node (lf 102158438020456222141603906) (lf 12818251812) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 115454895603724) (lf 16577880243) (lf 16577880243))) (node (node (lf 114358941237384) (lf 107214598209590) (lf 114358941237384) (lf 114358941237384)) (node (lf 7852204053) (lf 105564659515436) (lf 7852204053) (lf 7852204053)) (node (lf 138003407855771) (lf 15838576735) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245805) (lf 1044916484390486036) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107127819) (lf 7084252365015470014480) (lf 6107127819) (lf 6107127819)) (node (lf 4094009373) (lf 117660629778496) (lf 4094009373) (lf 4094009373)) (node (lf 7315726437) (lf 122609103241290) (lf 7315726437) (lf 7315726437)) (node (lf 3490079) (lf 127550328897572) (lf 3490079) (lf 3490079))) (node (node (lf 6509830161) (lf 1135002771930857496) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575395639430) (lf 860285394489851912) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930667) (lf 114358336749576) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178841) (lf 129754989428796) (lf 3178841) (lf 3178841)))) (node (node (node (lf 92918464454791) (lf 774708756574732316) (lf 1062958370959097926) (lf 92918464454791)) (node (lf 59926403915789) (lf 8043555127638289121320) (lf 59926403915789) (lf 59926403915789)) (node (lf 51132995624981) (lf 129749620613156) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023655) (lf 1098959680723779604) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 1135009371618508858) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220161190) (lf 963864884029325356) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12839492374438441861204) (lf 1098983324385181746) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056431) (lf 1044928579017981988) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569877) (lf 105562780467216) (lf 51131384569877) (lf 51131384569877)) (node (lf 1135012671898730652) (lf 131955220676686) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1099008067021611204) (lf 122609640112210) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3375405) (lf 1062940778772758566) (lf 3375405) (lf 3375405))) (node (node (lf 1466531) (lf 16912449560) (lf 1466531) (lf 1466531)) (node (lf 15906513099) (lf 122606955347980) (lf 15906513099) (lf 15906513099)) (node (lf 16980517101) (lf 81366276538380) (lf 16980517101) (lf 16980517101)) (node (lf 3490145) (lf 118760812511306) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335431) (lf 3408241) (lf 129757942218856) (lf 1335431)) (node (lf 31338833174565) (lf 8855211860285916020764) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125297862) (lf 105013292859412) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8855513644349823500462) (lf 127550328438796) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9887652990688889487364) (lf 13087604776) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1071961176664260774) (lf 123156577386536) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311441748167) (lf 1826872) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389615707) (lf 801722103706828820) (lf 8389615707) (lf 8389615707))) (node (node (lf 3691175955) (lf 16912449571) (lf 3691175955) (lf 3691175955)) (node (lf 103916399648939) (lf 131953073193006) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709622460577) (lf 909834883244310596) (lf 123709622460577) (lf 123709622460577)) (node (lf 3318163) (lf 103358120001572) (lf 3318163) (lf 3318163))) (node (node (lf 778267) (lf 1008892084880637976) (lf 778267) (lf 778267)) (node (lf 12953567392) (lf 8043744299713359953998) (lf 12953567392) (lf 12953567392)) (node (lf 1621353597059760168) (lf 74772964802568) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3195205) (lf 8707836073776157229098) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 3359103) (lf 103360267518008) (lf 2483200005)) (node (lf 15570641032) (lf 8043645193033766928412) (lf 15570641032) (lf 15570641032)) (node (lf 14027448465) (lf 945837291984273428) (lf 14027448465) (lf 14027448465)) (node (lf 132507124957392) (lf 15570108428) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 13892706439) (lf 1135001675037114412) (lf 13892706439) (lf 13892706439)) (node (lf 3825623061) (lf 819749695819005996) (lf 3825623061) (lf 3825623061)) (node (lf 1549291054346977364) (lf 14093639762) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 68727732019261) (lf 882786896999645204) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 84628054144109948558278664) (lf 1080983768276009050) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 4094124077) (lf 7600923351756606799930) (lf 4094124077) (lf 4094124077)) (node (lf 1876131) (lf 108858027245638) (lf 1876131) (lf 1876131)) (node (lf 3375385) (lf 108857825738788) (lf 3375385) (lf 3375385))) (node (node (lf 1564815) (lf 927836086473162776) (lf 1564815) (lf 1564815)) (node (lf 125357547602052) (lf 8855446081551400173658) (lf 125357547602052) (lf 125357547602052)) (node (lf 7181262891) (lf 972852292208590856) (lf 7181262891) (lf 7181262891)) (node (lf 3490127) (lf 14093533240) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13355835527) (lf 107213926793240) (lf 127550328897592) (lf 13355835527)) (node (lf 8633859947400709554314) (lf 1080949679992766492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 133605361344659) (lf 122608700391460) (lf 133605361344659) (lf 133605361344659)) (node (lf 9224480056519836713138) (lf 134148203970572) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1204243) (lf 1080963977066709046) (lf 1204243) (lf 1204243)) (node (lf 11363716799950966112276) (lf 8265006130714777223212) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 1126021967331803290) (lf 105015306289202) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 139105000128748) (lf 9003056024455457079316) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 12550643867) (lf 6346436645261274316816) (lf 12550643867) (lf 12550643867)) (node (lf 106115557187757) (lf 138551351017536) (lf 106115557187757) (lf 106115557187757)) (node (lf 7852630117) (lf 945870283775557712) (lf 7852630117) (lf 7852630117)) (node (lf 3227941) (lf 1099008059235991588) (lf 3227941) (lf 3227941))) (node (node (lf 15100813469) (lf 1135007169977434136) (lf 15100813469) (lf 15100813469)) (node (lf 12175256455500754599946) (lf 909801897895477256) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314407980) (lf 127552476479496) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3391835) (lf 114362363281476) (lf 3391835) (lf 3391835)))) (node (node (node (lf 756683911430455428) (lf 837759151358033948) (lf 972892974407680082) (lf 756683911430455428)) (node (lf 12617883818) (lf 100066832859176) (lf 12617883818) (lf 12617883818)) (node (lf 51133264076869) (lf 122606687322150) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880247) (lf 9932570644) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 12885450816) (lf 1220629) (lf 1220629)) (node (lf 4362543159) (lf 1135001672419541036) (lf 4362543159) (lf 4362543159)) (node (lf 12839492374438441811996) (lf 122609640030264) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2023615) (lf 13153894436) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 117657408552976) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 532543) (lf 15033172052) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 1099000918718709842) (lf 7047274567) (lf 7047274567)) (node (lf 3440943) (lf 103365502009386) (lf 3440943) (lf 3440943))) (node (node (lf 30239724216359) (lf 1008923970718318616) (lf 30239724216359) (lf 30239724216359)) (node (lf 13960298692) (lf 122607492284428) (lf 13960298692) (lf 13960298692)) (node (lf 15906676909) (lf 891794094777597964) (lf 15906676909) (lf 15906676909)) (node (lf 3195235) (lf 118761215164496) (lf 3195235) (lf 3195235)))))) (node (node (node (node (node (lf 90117) (lf 3211625) (lf 118761349382226) (lf 90117)) (node (lf 96218610196615) (lf 6862945485923151052828) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535523139655) (lf 122609103093772) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584210991) (lf 93461307228172) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885787659) (lf 963877533110681628) (lf 9003074076237361938520) (lf 2885787659)) (node (lf 15839232173) (lf 9297978760649094119464) (lf 15839232173) (lf 15839232173)) (node (lf 64327403610133) (lf 1004406082405629994) (lf 64327403610133) (lf 64327403610133)) (node (lf 16577896665) (lf 115458653700116) (lf 16577896665) (lf 16577896665))) (node (node (lf 85771907383428) (lf 13826023502) (lf 85771907383428) (lf 85771907383428)) (node (lf 31339772715033) (lf 8855419034664868462636) (lf 31339772715033) (lf 31339772715033)) (node (lf 778319) (lf 134155384815672) (lf 778319) (lf 778319)) (node (lf 8658067553) (lf 14496235556) (lf 8658067553) (lf 8658067553))) (node (node (lf 846764701413228692) (lf 981863889644453904) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1564859) (lf 131955757547606) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 127550328922204) (lf 15638257863) (lf 15638257863)) (node (lf 3391803) (lf 118758665027626) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3277173) (lf 936846584397103154) (lf 1335443)) (node (lf 57727112241161) (lf 9297942725255005323292) (lf 57727112241161) (lf 57727112241161)) (node (lf 1712209) (lf 860285395295158292) (lf 1712209) (lf 1712209)) (node (lf 13577312605488510992464) (lf 972870983906312204) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1140973575) (lf 864785697394393132) (lf 1140973575) (lf 1140973575)) (node (lf 3959873587) (lf 963862685006069800) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 14966882372) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980599019) (lf 882786895388934164) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642887) (lf 1008919577168183374) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 9298023804341949300790) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 972885278027612228) (lf 843877) (lf 843877)) (node (lf 3326217) (lf 129749620293668) (lf 3326217) (lf 3326217))) (node (node (lf 1319063) (lf 864783491727163416) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 1008923970718318676) (lf 1614019) (lf 1614019)) (node (lf 15638257833) (lf 7305577260705321746440) (lf 15638257833) (lf 15638257833)) (node (lf 3162439) (lf 111062620389426) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13221666949) (lf 10939293720) (lf 945863679390810168) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 10469670940) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 15101206673) (lf 1062930883168428052) (lf 15101206673) (lf 15101206673)) (node (lf 8255332403) (lf 6174474252) (lf 8255332403) (lf 8255332403))) (node (node (lf 44531361882121) (lf 11677491246) (lf 44531361882121) (lf 44531361882121)) (node (lf 3422855189) (lf 102266124582956) (lf 3422855189) (lf 3422855189)) (node (lf 51133398278219) (lf 1564764) (lf 51133398278219) (lf 51133398278219)) (node (lf 68726792364093) (lf 936830092528189460) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1269787) (lf 1135030264486920288) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 12482936890) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 1098987173548294214) (lf 1990891) (lf 1990891)) (node (lf 3391773) (lf 972892974139195428) (lf 3391773) (lf 3391773))) (node (node (lf 2214830097) (lf 819750793317302296) (lf 2214830097) (lf 2214830097)) (node (lf 12027664488512300269574) (lf 74773166129160) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943819) (lf 8707610875103090622472) (lf 16040943819) (lf 16040943819)) (node (lf 3293521) (lf 16375513144) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13745036271623) (lf 1597464) (lf 7969939303522319876164) (lf 13745036271623)) (node (lf 24741897609229) (lf 8855446047466539712540) (lf 24741897609229) (lf 24741897609229)) (node (lf 8929206034056095482002) (lf 115455096930340) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980549861) (lf 909808493555646484) (lf 16980549861) (lf 16980549861))) (node (node (lf 5570453523) (lf 13087752250) (lf 5570453523) (lf 5570453523)) (node (lf 65424633159703) (lf 117659287601196) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725718605909) (lf 1004410480989077554) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056891) (lf 11408850980) (lf 1056891) (lf 1056891))) (node (node (lf 14698111115) (lf 94567664025616) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021021) (lf 9298140903429819285568) (lf 139100906021021) (lf 139100906021021)) (node (lf 6778560549) (lf 114355585384528) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 114360350015526) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 1008911876090232856) (lf 1335331) (lf 1335331)) (node (lf 13893197963) (lf 122604674056200) (lf 13893197963) (lf 13893197963)) (node (lf 132507057873069) (lf 882780298319167496) (lf 132507057873069) (lf 132507057873069)) (node (lf 3277149) (lf 129755526299716) (lf 3277149) (lf 3277149))))) (node (node (node (node (lf 1106053) (lf 3195245) (lf 14496268376) (lf 1106053)) (node (lf 127005875364007) (lf 8043537106642709839900) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912858300615) (lf 118753631862796) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194319) (lf 107756703219724) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 1134996726765027356) (lf 11476787339) (lf 11476787339)) (node (lf 11142328850567594852366) (lf 864783493069537320) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327135043605) (lf 122606955757610) (lf 64327135043605) (lf 64327135043605)) (node (lf 16510779624) (lf 129752305074196) (lf 16510779624) (lf 16510779624))) (node (node (lf 85771907383428) (lf 14362894422) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953443865) (lf 102266258800686) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827023) (lf 1004418178241675324) (lf 1827023) (lf 1827023)) (node (lf 8657838145) (lf 16375513124) (lf 8657838145) (lf 8657838145))) (node (node (lf 103364831715476) (lf 756690501989793816) (lf 103364831715476) (lf 103364831715476)) (node (lf 11806208975238779568160) (lf 138553095848026) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781959) (lf 666607512983797768) (lf 16577781959) (lf 16577781959)) (node (lf 3408193) (lf 134151828045866) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 3187075) (lf 846774592655032370) (lf 872488965)) (node (lf 57728185999369) (lf 837755298235498524) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192721) (lf 882786897200971796) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192107241) (lf 12616957964) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9731956875) (lf 13087637548) (lf 9731956875) (lf 9731956875)) (node (lf 837769598262853778) (lf 9298140890235679752232) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061472918) (lf 13557555274) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846315707) (lf 81370034929684) (lf 16846315707) (lf 16846315707))) (node (node (lf 48929945346057) (lf 119852807913507) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150619963546) (lf 131953610063926) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942183) (lf 122608700588100) (lf 942183) (lf 942183)) (node (lf 3293453) (lf 1044938474622779428) (lf 3293453) (lf 3293453))) (node (node (lf 1269911) (lf 963862685005709336) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 1135026961187029076) (lf 1613893) (lf 1613893)) (node (lf 16175145129) (lf 9002677715489687502856) (lf 16175145129) (lf 16175145129)) (node (lf 3162443) (lf 129754318340146) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4764803079) (lf 837759150552727568) (lf 1062960569982206008) (lf 4764803079)) (node (lf 102815948431499) (lf 138548935098396) (lf 102815948431499) (lf 102815948431499)) (node (lf 50033618231379) (lf 778276) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 103360267517964) (lf 16443662547) (lf 16443662547))) (node (node (lf 114908697059465) (lf 837769597188259894) (lf 114908697059465) (lf 114908697059465)) (node (lf 7852236857) (lf 8264979109117012951084) (lf 7852236857) (lf 7852236857)) (node (lf 104576584825608357357961242) (lf 15570108511) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672121417788) (lf 9002956945263654748180) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107144219) (lf 9663873040) (lf 6107144219) (lf 6107144219)) (node (lf 35738221912093) (lf 1008908577555513402) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990819) (lf 1004418179181199434) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 118753430536228) (lf 3408159) (lf 3408159))) (node (node (lf 4362346521) (lf 927837185984806936) (lf 4362346521) (lf 4362346521)) (node (lf 1035945575865442498) (lf 9127321608) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15772246187) (lf 103363220307976) (lf 15772246187) (lf 15772246187)) (node (lf 3277139) (lf 118759872987196) (lf 3277139) (lf 3277139)))) (node (node (node (lf 22541666230281) (lf 138551552344088) (lf 9002983993249698086980) (lf 22541666230281)) (node (lf 59926403964941) (lf 7084324435803647606824) (lf 59926403964941) (lf 59926403964941)) (node (lf 48933972369429) (lf 6376095780) (lf 48933972369429) (lf 48933972369429)) (node (lf 7986896951) (lf 81370034765844) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161191059) (lf 1008913531397734458) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 138550008840236) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555767837) (lf 1004421476105519154) (lf 53332555767837) (lf 53332555767837)) (node (lf 1007711) (lf 936842186350477348) (lf 1007711) (lf 1007711))) (node (node (lf 51129505521677) (lf 95667175669776) (lf 51129505521677) (lf 51129505521677)) (node (lf 139100905906333) (lf 117661569302606) (lf 139100905906333) (lf 139100905906333)) (node (lf 16443613413) (lf 1099000918584492112) (lf 16443613413) (lf 16443613413)) (node (lf 3244331) (lf 6936777503711955402790) (lf 3244331) (lf 3244331))) (node (node (lf 417827) (lf 14362001432) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 81370235961356) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091621) (lf 9002956938666584981512) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408225) (lf 115462009143366) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 15570108508) (lf 1597573)) (node (lf 8486322021408760414342) (lf 7600833263271384809500) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405532717255) (lf 129749620613132) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911055) (lf 115454224138252) (lf 16040911055) (lf 16040911055))) (node (node (lf 15944059559947) (lf 11274616867) (lf 15944059559947) (lf 15944059559947)) (node (lf 131403384971407) (lf 113260972589096) (lf 131403384971407) (lf 131403384971407)) (node (lf 65426915254355) (lf 14966734898) (lf 65426915254355) (lf 65426915254355)) (node (lf 2056315) (lf 7674647256766074994708) (lf 2056315) (lf 2056315))) (node (node (lf 1677910023) (lf 15033983072) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550665770) (lf 11677630510) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106390194929471084095537184) (lf 891820484734795844) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3227907) (lf 1044932977064558628) (lf 3227907) (lf 3227907))) (node (node (lf 778273) (lf 10469212184) (lf 778273) (lf 778273)) (node (lf 11806492703664705568800) (lf 981897974504915022) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1908841) (lf 74770548883464) (lf 1908841) (lf 1908841)) (node (lf 3522881) (lf 8707755008982864412714) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3416479) (lf 9003056040948131495986) (lf 1409392645)) (node (lf 127554691580040) (lf 105563585773596) (lf 127554691580040) (lf 127554691580040)) (node (lf 12396716473473078771728) (lf 1004413777510744084) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1085498367919587536) (lf 14093533196) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11745222795) (lf 981891932693938220) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 95669054717996) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106603545) (lf 13960208464) (lf 48934106603545) (lf 48934106603545)) (node (lf 9298289549712696230074) (lf 7969840197942238478356) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 31338296188937) (lf 1008923977362178134) (lf 31338296188937) (lf 31338296188937)) (node (lf 35738222026797) (lf 1135007169977679926) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925349) (lf 1099000917779185732) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 107758314094628) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 837764092583575576) (lf 1237135) (lf 1237135)) (node (lf 11953940565910645915652) (lf 9298140915524447191126) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 74770549080072) (lf 7315742763) (lf 7315742763)) (node (lf 3293515) (lf 13288128568) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11208302727) (lf 981891930814890000) (lf 1098993765584617528) (lf 11208302727)) (node (lf 129204361715851) (lf 963856087936303132) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438020455122562727954) (lf 122608163455012) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 1098993765584617484) (lf 16846315731) (lf 16846315731))) (node (node (lf 114359947894926) (lf 963870386754863158) (lf 114359947894926) (lf 114359947894926)) (node (lf 4093943829) (lf 7600923344060025405484) (lf 4093943829) (lf 4093943829)) (node (lf 1126021967331868874) (lf 16376127604) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 139105067245757) (lf 1062930883168403476) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 6107389979) (lf 85771570872336) (lf 6107389979) (lf 6107389979)) (node (lf 8389107757) (lf 119859653066816) (lf 8389107757) (lf 8389107757)) (node (lf 7852597349) (lf 1044946171204460618) (lf 7852597349) (lf 7852597349)) (node (lf 3522847) (lf 134148203970596) (lf 3522847) (lf 3522847))) (node (node (lf 6510092321) (lf 12214255640) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 860290892048072712) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930661) (lf 115457848393736) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211609) (lf 134153036005436) (lf 3211609) (lf 3211609)))) (node (node (node (lf 92918464454789) (lf 878296495806578716) (lf 945870277131780176) (lf 92918464454789)) (node (lf 59927477723149) (lf 8264916056523206393896) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135158341) (lf 129757338239012) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023639) (lf 747678908178284564) (lf 2023639) (lf 2023639))) (node (node (lf 14161240211) (lf 1135014320964337722) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220161174) (lf 981879282807242796) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12839366271999406669852) (lf 105015977410616) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056415) (lf 11945787428) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569869) (lf 8265006115321614434320) (lf 51131384569869) (lf 51131384569869)) (node (lf 9298023808194401632412) (lf 138552290541646) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1892455) (lf 1044950569250971730) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 7305793449980110340134) (lf 3457325) (lf 3457325))) (node (node (lf 3020234789) (lf 119852807913496) (lf 3020234789) (lf 3020234789)) (node (lf 15906463941) (lf 1564684) (lf 15906463941) (lf 15906463941)) (node (lf 16175177901) (lf 765693303332175884) (lf 16175177901) (lf 16175177901)) (node (lf 3514795) (lf 13556744266) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3457393) (lf 134155988795496) (lf 1597575)) (node (lf 22542605918217) (lf 9297933718055750565916) (lf 22542605918217) (lf 22542605918217)) (node (lf 8191291231262545068174) (lf 81370236092436) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1974385) (lf 91263223513100) (lf 1974385) (lf 1974385))) (node (node (lf 9887652997286160605194) (lf 1008898686447255592) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1071961176664260750) (lf 131952670539816) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415315) (lf 12819333180) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389615675) (lf 8560090972305744085012) (lf 8389615675) (lf 8389615675))) (node (node (lf 5838921751) (lf 16912449603) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648923) (lf 138550143057966) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709958062288) (lf 1004413780731969604) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326211) (lf 114354578456612) (lf 3326211) (lf 3326211))) (node (node (lf 188431) (lf 1080949679992307736) (lf 188431) (lf 188431)) (node (lf 565315) (lf 8265105228598277226574) (lf 565315) (lf 565315)) (node (lf 1621357445551800360) (lf 1062924286097981448) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3227973) (lf 8707908131370195288106) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 1044938474622779448) (lf 4630683653)) (node (lf 1400875) (lf 8265006121918684200988) (lf 1400875) (lf 1400875)) (node (lf 132506252353743) (lf 1004418175557320724) (lf 132506252353743) (lf 132506252353743)) (node (lf 132506990739664) (lf 15838576652) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 13892968591) (lf 1135014320024813612) (lf 13892968591) (lf 13892968591)) (node (lf 7852204083) (lf 8043600165833586163756) (lf 7852204083) (lf 7852204083)) (node (lf 1549287205854937112) (lf 14966997074) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 70926889558109) (lf 9002893894868871446548) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 84628054252200188107210772) (lf 1080983770423492698) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4094124061) (lf 864793388674187322) (lf 4094124061) (lf 4094124061)) (node (lf 1925351) (lf 122608834805830) (lf 1925351) (lf 1925351)) (node (lf 3408153) (lf 1062958370958917668) (lf 3408153) (lf 3408153))) (node (node (lf 1826959) (lf 94563637493784) (lf 1826959) (lf 1826959)) (node (lf 1630279) (lf 9298167939321234718810) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 74772964999176) (lf 16040960235) (lf 16040960235)) (node (lf 3178833) (lf 14496235576) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11208417415) (lf 100066497314840) (lf 129749620588600) (lf 11208417415)) (node (lf 8633913990596238000266) (lf 1134992876326518812) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1089990970954113218) (lf 108858027065380) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2007157) (lf 1062977062656868364) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 1135007172595253302) (lf 5570207763) (lf 5570207763)) (node (lf 1499191) (lf 8855301941074556616748) (lf 1499191) (lf 1499191)) (node (lf 9224371956382669815962) (lf 860290894866645042) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703804) (lf 11140382756) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 14698127515) (lf 92368640737296) (lf 14698127515) (lf 14698127515)) (node (lf 106115557187741) (lf 981890277923520576) (lf 106115557187741) (lf 106115557187741)) (node (lf 7315693637) (lf 945870277333106768) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 6936741474914936373286) (lf 3309861) (lf 3309861))) (node (node (lf 12953329809) (lf 12482723864) (lf 12953329809) (lf 12953329809)) (node (lf 12175328513094792527882) (lf 936823495659749384) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13429788191944845590572) (lf 129751499767816) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3490139) (lf 115461874925636) (lf 3490139) (lf 3490139)))) (node (node (node (lf 92368171745412) (lf 878304192388087836) (lf 9002984000946279481426) (lf 92368171745412)) (node (lf 129754989961386) (lf 7600878305864728363048) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327672078421) (lf 1062972118746890278) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577781975) (lf 103364025614356) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946361877) (lf 13087801408) (lf 1946361877) (lf 1946361877)) (node (lf 3825655849) (lf 8043744281021662281772) (lf 3825655849) (lf 3825655849)) (node (lf 1826911) (lf 118760074313784) (lf 1826911) (lf 1826911)) (node (lf 1958111) (lf 13288128548) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663780156267462668) (lf 119856431841296) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 516155) (lf 16107044948) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 118753631895640) (lf 7047274535) (lf 7047274535)) (node (lf 3506479) (lf 107763548586026) (lf 3506479) (lf 3506479))) (node (node (lf 56628540203047) (lf 1008926169741606936) (lf 56628540203047) (lf 56628540203047)) (node (lf 15839396042) (lf 12818251788) (lf 15839396042) (lf 15839396042)) (node (lf 16980484269) (lf 945837291111350284) (lf 16980484269) (lf 16980484269)) (node (lf 3228003) (lf 13959397456) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 90119) (lf 3309929) (lf 14093615186) (lf 90119)) (node (lf 127005338443943) (lf 7084306414808068325404) (lf 127005338443943) (lf 127005338443943)) (node (lf 100949364644900102929465358) (lf 122609505796108) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 294924) (lf 7449731119) (lf 7449731119))) (node (node (lf 5033271307) (lf 981891931620196380) (lf 5033271307) (lf 5033271307)) (node (lf 1433647) (lf 102265856147496) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 882810541734133802) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577798361) (lf 118757188632596) (lf 16577798361) (lf 16577798361))) (node (node (lf 85771907383428) (lf 688163) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362543145) (lf 9298140892434703007788) (lf 4362543145) (lf 4362543145)) (node (lf 1843423) (lf 1004410481660166204) (lf 1843423) (lf 1843423)) (node (lf 8658067521) (lf 753700) (lf 8658067521) (lf 8658067521))) (node (node (lf 87971467575444) (lf 1008885487811330064) (lf 87971467575444) (lf 87971467575444)) (node (lf 1564855) (lf 138552827412566) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 129749620613212) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 11409260586) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597587) (lf 3309941) (lf 972875381952938034) (lf 1597587)) (node (lf 31338833158153) (lf 819740899725983772) (lf 31338833158153) (lf 31338833158153)) (node (lf 62128917192783) (lf 105013293023252) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132323242064) (lf 93464662720524) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3154255887) (lf 11543085091) (lf 3154255887) (lf 3154255887)) (node (lf 133603213631667) (lf 1008898681950863400) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571270) (lf 13289119814) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980599003) (lf 936830091722686484) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429905047) (lf 1008919579315667022) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 12214501430) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876645) (lf 1004421477313478724) (lf 876645) (lf 876645)) (node (lf 3178765) (lf 134148203675684) (lf 3178765) (lf 3178765))) (node (node (lf 1319055) (lf 11274616856) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 1135024762163740756) (lf 1630403) (lf 1630403)) (node (lf 16175145189) (lf 7748299118475156291592) (lf 16175145189) (lf 16175145189)) (node (lf 3227975) (lf 114361155321906) (lf 3227975) (lf 3227975)))) (node (node (node (lf 107762072748165) (lf 734172510832263184) (lf 972885277557686328) (lf 107762072748165)) (node (lf 102816082665643) (lf 119857237147676) (lf 102816082665643) (lf 102816082665643)) (node (lf 16174948497) (lf 1099000914557960212) (lf 16174948497) (lf 16174948497)) (node (lf 7718199347) (lf 127550328602636) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035389081661512728588) (lf 13087653934) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 7852154917) (lf 7600896322462261133356) (lf 7852154917) (lf 7852154917)) (node (lf 51133398278171) (lf 778332) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658419804) (lf 9002947938064399990804) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1946378259) (lf 1135039060579942512) (lf 1946378259) (lf 1946378259)) (node (lf 4362575917) (lf 123157785346106) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 936859785985917002) (lf 1925315) (lf 1925315)) (node (lf 3490077) (lf 115454895603748) (lf 3490077) (lf 3490077))) (node (node (lf 4362346525) (lf 837765192095219736) (lf 4362346525) (lf 4362346525)) (node (lf 12027736546106338197510) (lf 666607518017028104) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 8707628889501600137224) (lf 16040943787) (lf 16040943787)) (node (lf 3162451) (lf 107764756545596) (lf 3162451) (lf 3162451)))) (node (node (node (lf 22541129293831) (lf 117658683621400) (lf 945863680062013508) (lf 22541129293831)) (node (lf 59926403964965) (lf 9298167905236374257692) (lf 59926403964965) (lf 59926403964965)) (node (lf 51133264076883) (lf 122609640030244) (lf 51133264076883) (lf 51133264076883)) (node (lf 138554908754148) (lf 936830091722522644) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10134659219) (lf 927848738104918074) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855638) (lf 119858310889516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 891817741525762098) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056879) (lf 846770192460890148) (lf 1056879) (lf 1056879))) (node (node (lf 14698373275) (lf 7600833256674315042832) (lf 14698373275) (lf 14698373275)) (node (lf 106115557073053) (lf 9298167925027583557696) (lf 106115557073053) (lf 106115557073053)) (node (lf 15906709733) (lf 1044949469739343952) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 11140825126) (lf 3326247) (lf 3326247))) (node (node (lf 303139) (lf 1135012667535654936) (lf 303139) (lf 303139)) (node (lf 15772377291) (lf 1044909887320743944) (lf 15772377291) (lf 15772377291)) (node (lf 16980484331) (lf 1062924286098341896) (lf 16980484331) (lf 16980484331)) (node (lf 3342685) (lf 134153572876356) (lf 3342685) (lf 3342685))))) (node (node (node (node (lf 1138821) (lf 3244397) (lf 127557845188696) (lf 1138821)) (node (lf 6715398561535624495238) (lf 8264898035527627112476) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 131405666967755) (lf 122610042732556) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194287) (lf 108856349065228) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476885643) (lf 1135014318951071772) (lf 11476885643) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 8265006128515753967656) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102762974726248130400518164) (lf 1062942977796333610) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16510779608) (lf 134150351650836) (lf 16510779608) (lf 16510779608))) (node (node (lf 10470203524) (lf 14631067738) (lf 10470203524) (lf 10470203524)) (node (lf 1531963) (lf 105564793733166) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 1004421476776607804) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 97860293378084) (lf 3162371) (lf 3162371))) (node (node (lf 270363) (lf 774704900767711256) (lf 270363) (lf 270363)) (node (lf 11806492703664705601592) (lf 131956428636256) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781927) (lf 74769206706184) (lf 16577781927) (lf 16577781927)) (node (lf 3440961) (lf 6936777505910978658346) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 8707709977384637136946) (lf 1409359877)) (node (lf 128104447402121) (lf 8264979100320919928860) (lf 128104447402121) (lf 128104447402121)) (node (lf 1513271053890756686) (lf 1004410478975811604) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 132507192107217) (lf 13153894412) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 9731956871) (lf 107213927120940) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376620322978) (lf 8855446054063609479208) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798001593970114710) (lf 13556768842) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846250203) (lf 1044916484390191124) (lf 16846250203) (lf 16846250203))) (node (node (lf 31337759285257) (lf 131952334995540) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227823600260169882) (lf 138550679928886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942187) (lf 1044942872669577284) (lf 942187) (lf 942187)) (node (lf 3326221) (lf 1098981670956531748) (lf 3326221) (lf 3326221))) (node (node (lf 1269903) (lf 1008898681950502936) (lf 1269903) (lf 1269903)) (node (lf 1459221260487139394) (lf 1080987063388209236) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1080992019110461608) (lf 765686706262540296) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3195211) (lf 134152364916786) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4765048839) (lf 864780748316999696) (lf 1098992666072973368) (lf 4765048839)) (node (lf 129205167038635) (lf 927827290783072284) (lf 129205167038635) (lf 129205167038635)) (node (lf 63228026216531) (lf 1826852) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662515) (lf 1062958370958917644) (lf 16443662515) (lf 16443662515))) (node (node (lf 114909770817673) (lf 864791194952532022) (lf 114909770817673) (lf 114909770817673)) (node (lf 3825508373) (lf 8855274919476792344620) (lf 3825508373) (lf 3825508373)) (node (lf 104576584825608357357895706) (lf 15571083368) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852565098911132447113276) (lf 972858889547218964) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3959644179) (lf 79170474541072) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311917) (lf 113262583201856) (lf 68723839311917) (lf 68723839311917)) (node (lf 8929278100447367282850) (lf 972888576562495562) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440927) (lf 1062968266563715108) (lf 3440927) (lf 3440927))) (node (node (lf 6509830169) (lf 1008901980485435416) (lf 6509830169) (lf 6509830169)) (node (lf 963883583311200390) (lf 12818907144) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9224444023324234301610) (lf 107761266884616) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342675) (lf 12617220156) (lf 3342675) (lf 3342675)))) (node (node (node (lf 9740061023700435124228) (lf 756694358065217564) (lf 1098986069003305028) (lf 9740061023700435124228)) (node (lf 33538124849165) (lf 94569274638376) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132995625029) (lf 14966030372) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 1044916484390027284) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013723795) (lf 1080966176089964602) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 8265069181109560524844) (lf 135801968320663) (lf 135801968320663)) (node (lf 68725987057693) (lf 122607492628530) (lf 68725987057693) (lf 68725987057693)) (node (lf 115457138689183988937637950) (lf 972870983906312228) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 33537050976269) (lf 8855220860888101011472) (lf 33537050976269) (lf 33537050976269)) (node (lf 864795044787617948) (lf 119860592590926) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15906676933) (lf 1004421478253002834) (lf 15906676933) (lf 15906676933)) (node (lf 3309867) (lf 846767993437749286) (lf 3309867) (lf 3309867))) (node (node (lf 1368227) (lf 15033171992) (lf 1368227) (lf 1368227)) (node (lf 8634058124478159274122) (lf 14965571596) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177957) (lf 1062924286098636808) (lf 16175177957) (lf 16175177957)) (node (lf 3440993) (lf 13288308806) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1138823) (lf 3285391) (lf 15838576732) (lf 1138823)) (node (lf 8486322024707295297670) (lf 774704903452196892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 113813078204559) (lf 129757338238988) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911023) (lf 118753161674764) (lf 16040911023) (lf 16040911023))) (node (node (lf 24740957921293) (lf 11275624488) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384938639) (lf 11274977320) (lf 131403384938639) (lf 131403384938639)) (node (lf 48934106587159) (lf 1564728) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389615731) (lf 7748434233061047418900) (lf 8389615731) (lf 8389615731))) (node (node (lf 3691192343) (lf 16107462768) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 119858445107246) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095471648) (lf 1004411581708681284) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3285391) (lf 1062947375842476068) (lf 3285391) (lf 3285391))) (node (node (lf 221207) (lf 85767544340504) (lf 221207) (lf 221207)) (node (lf 12953567420) (lf 1008919572671791182) (lf 12953567420) (lf 12953567420)) (node (lf 1621357445551800420) (lf 882780298318807048) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3547567) (lf 8707773023381373927466) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 882808885621522488) (lf 2483134469)) (node (lf 127554691580040) (lf 7600923335263932383260) (lf 127554691580040) (lf 127554691580040)) (node (lf 15101206735) (lf 936853735786283028) (lf 15101206735) (lf 15101206735)) (node (lf 132507124990184) (lf 14496235532) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 13892706443) (lf 1008900885470511148) (lf 13892706443) (lf 13892706443)) (node (lf 4094107699) (lf 8264925065921484406828) (lf 4094107699) (lf 4094107699)) (node (lf 53332287348761) (lf 13959422032) (lf 53332287348761) (lf 53332287348761)) (node (lf 2072701) (lf 7748515297854340235284) (lf 2072701) (lf 2072701))) (node (node (lf 48932092846089) (lf 1135024766928781398) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738222026781) (lf 8265105215404137693238) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 909835982755938374) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 1044942872669356068) (lf 3490065) (lf 3490065))) (node (node (lf 1564823) (lf 864785690750451736) (lf 1564823) (lf 1564823)) (node (lf 11953940565910645915652) (lf 8855446079352376918102) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960523) (lf 846751500763168776) (lf 7449960523) (lf 7449960523)) (node (lf 3359055) (lf 13556596792) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355786375) (lf 1135014318145765392) (lf 118753430536248) (lf 13355786375)) (node (lf 6862972516324592599178) (lf 981870486714220572) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 133605361377491) (lf 107764957872164) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 118753430536204) (lf 16846315699) (lf 16846315699))) (node (node (lf 936836693155233928) (lf 981884785264377910) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7852236837) (lf 864785692092792876) (lf 7852236837) (lf 7852236837)) (node (lf 999919527894007962) (lf 16375513183) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 139105067180221) (lf 1098959680724238356) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10537361555) (lf 702640712344371216) (lf 10537361555) (lf 10537361555)) (node (lf 8389107741) (lf 123158187999296) (lf 8389107741) (lf 8389107741)) (node (lf 7047258181) (lf 1062960569982378058) (lf 7047258181) (lf 7047258181)) (node (lf 3178789) (lf 1062977062656868388) (lf 3178789) (lf 3178789))) (node (node (lf 10805813393) (lf 927841584031383576) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 882810539452432392) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 118756383326216) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227993) (lf 108864805060676) (lf 3227993) (lf 3227993)))) (node (node (node (lf 756683911430455428) (lf 819744752848519196) (lf 9002956978249003581520) (lf 756683911430455428)) (node (lf 11068532865973856059404) (lf 95668786282536) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 46734814781461) (lf 12819152934) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023607) (lf 93468420816916) (lf 2023607) (lf 2023607))) (node (node (lf 14161436819) (lf 12885426211) (lf 14161436819) (lf 14161436819)) (node (lf 1107989974220062870) (lf 1008900880974118956) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12839492374438441861148) (lf 107764957872184) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023663) (lf 458788) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 113259361976336) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1135011022429847708) (lf 14362001492) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7449944167) (lf 1062964968028889170) (lf 7449944167) (lf 7449944167)) (node (lf 3359023) (lf 97867943788586) (lf 3359023) (lf 3359023))) (node (node (lf 88255274378863047984037892) (lf 123151745450008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906513093) (lf 778252) (lf 15906513093) (lf 15906513093)) (node (lf 16980484325) (lf 9932275724) (lf 16980484325) (lf 16980484325)) (node (lf 3539297) (lf 134153975529546) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1204363) (lf 3482023) (lf 134156257230956) (lf 1204363)) (node (lf 57727112241189) (lf 7084333436405832597532) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297806) (lf 12819005460) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722695761) (lf 11408850956) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9887652997285959254020) (lf 1134999476013858856) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664227982) (lf 138549740404776) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748119) (lf 12617244732) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255332411) (lf 8707664924895688933396) (lf 8255332411) (lf 8255332411))) (node (node (lf 12282159251) (lf 16913031292) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 8855446057362144362542) (lf 138001394393267) (lf 138001394393267)) (node (lf 123709958062240) (lf 936856481008582724) (lf 123709958062240) (lf 123709958062240)) (node (lf 3350935) (lf 118753161838628) (lf 3350935) (lf 3350935))) (node (node (lf 778255) (lf 1134992876326060056) (lf 778255) (lf 778255)) (node (lf 581699) (lf 9298140911126400680014) (lf 581699) (lf 581699)) (node (lf 1621357445551783976) (lf 666607514057605128) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3260741) (lf 11945836594) (lf 3260741) (lf 3260741)))) (node (node (node (lf 4630814725) (lf 3473791) (lf 1062952873400696888) (lf 4630814725)) (node (lf 32438747504683) (lf 8855301932278463594524) (lf 32438747504683) (lf 32438747504683)) (node (lf 123709085573265) (lf 972858889748545556) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852679251) (lf 16375513100) (lf 7852679251) (lf 7852679251))) (node (node (lf 7600842263877932630150) (lf 878304193596047406) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094058533) (lf 8264961094718503436332) (lf 4094058533) (lf 4094058533)) (node (lf 15101272279) (lf 14497079384) (lf 15101272279) (lf 15101272279)) (node (lf 68727329366109) (lf 891794096254402580) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84628054252196339615170568) (lf 1135026963804553306) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 8389107771) (lf 8043645209526441345082) (lf 8389107771) (lf 8389107771)) (node (lf 1990887) (lf 1044943972181205062) (lf 1990887) (lf 1990887)) (node (lf 3424537) (lf 1044946171204288548) (lf 3424537) (lf 3424537))) (node (node (lf 8191210140627507527822) (lf 963864884028997656) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 56630687948871) (lf 1564767) (lf 56630687948871) (lf 56630687948871)) (node (lf 16846266603) (lf 1062924286098178056) (lf 16846266603) (lf 16846266603)) (node (lf 3211601) (lf 753720) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13355901063) (lf 102265520603160) (lf 134148203970616) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 8265105201110486532124) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 981902380672499858) (lf 111057050353700) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8389566549) (lf 9932406804) (lf 8389566549) (lf 8389566549))) (node (node (lf 5570224147) (lf 1135014320695902262) (lf 5570224147) (lf 5570224147)) (node (lf 31339772796967) (lf 9298023798844391161900) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555817045) (lf 1004406082942500914) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105000128700) (lf 91263223513124) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 12550627475) (lf 7600815242275805528080) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472891) (lf 1008911876090396736) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693605) (lf 1004418179583852624) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 11140530214) (lf 3326245) (lf 3326245))) (node (node (lf 15100813457) (lf 102260219002904) (lf 15100813457) (lf 15100813457)) (node (lf 12175328519691862294538) (lf 972852292678778888) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 13429788193594314358828) (lf 134149546344456) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3178845) (lf 118760409858116) (lf 3178845) (lf 3178845)))) (node (node (node (lf 92368641532038) (lf 864780749122306076) (lf 1098993765584699474) (lf 92368641532038)) (node (lf 15839109290) (lf 819747496795750440) (lf 15839109290) (lf 15839109290)) (node (lf 51133264076821) (lf 12819185706) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781943) (lf 107762072190996) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 981890282822516800) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655833) (lf 8265105209906579554348) (lf 3825655833) (lf 3825655833)) (node (lf 794719) (lf 122610042732600) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 13556596772) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736230924) (lf 123154966773776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 16912449620) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 122610042765400) (lf 6912794663) (lf 6912794663)) (node (lf 3391797) (lf 111062083518506) (lf 3391797) (lf 3391797))) (node (node (lf 88859811084653856798556166) (lf 1135026961187029016) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15839346884) (lf 14965735436) (lf 15839346884) (lf 15839346884)) (node (lf 9298240007368016167084) (lf 972858889278226444) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3309923) (lf 127557308317776) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 155655) (lf 3342697) (lf 129756465823826) (lf 155655)) (node (lf 100616656707719) (lf 92369446043676) (lf 100616656707719) (lf 100616656707719)) (node (lf 100949364644900102929432590) (lf 115455096930316) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 3758391308) (lf 16175194347) (lf 16175194347))) (node (node (lf 2885902347) (lf 1008913529384468508) (lf 2885902347) (lf 2885902347)) (node (lf 25841409253391) (lf 105564391079976) (lf 25841409253391) (lf 25841409253391)) (node (lf 51132995510293) (lf 891817740988891178) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443580633) (lf 9932865556) (lf 16443580633) (lf 16443580633))) (node (node (lf 10470203538) (lf 688195) (lf 10470203538) (lf 10470203538)) (node (lf 4362543129) (lf 8855446056262632734764) (lf 4362543129) (lf 4362543129)) (node (lf 1827035) (lf 1004411581171810364) (lf 1827035) (lf 1827035)) (node (lf 8657969249) (lf 15570108452) (lf 8657969249) (lf 8657969249))) (node (node (lf 103364831715482) (lf 1134986279256752144) (lf 103364831715482) (lf 103364831715482)) (node (lf 1564847) (lf 123159932829786) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 1062977062656868447) (lf 16040911047) (lf 16040911047)) (node (lf 3350935) (lf 127554758180906) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3252619) (lf 1062947375842525234) (lf 7158066364012550996100)) (node (lf 57728185999397) (lf 102265050841116) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750412305) (lf 81370236256276) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132323209296) (lf 11945787404) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 5301739535) (lf 11544059948) (lf 5301739535) (lf 5301739535)) (node (lf 133602945163411) (lf 8265105207707556298792) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191327264458147414166) (lf 13288333382) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980598971) (lf 945837291111645204) (lf 16980598971) (lf 16980598971))) (node (node (lf 963870385950048390) (lf 1135020368882270286) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150620029098) (lf 117659958689846) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942181) (lf 107764958068804) (lf 942181) (lf 942181)) (node (lf 3244301) (lf 972880879511109668) (lf 3244301) (lf 3244301))) (node (node (lf 1564833) (lf 927833887449874456) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 1008926169741606996) (lf 1663171) (lf 1663171)) (node (lf 132506789388457) (lf 666607517815701512) (lf 132506789388457) (lf 132506789388457)) (node (lf 3293511) (lf 11946131506) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 878287698908119056) (lf 107758314094648) (lf 1105927)) (node (lf 96218878664843) (lf 123155772080156) (lf 96218878664843) (lf 96218878664843)) (node (lf 132506252353681) (lf 122606955348004) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577896691) (lf 129749620293644) (lf 16577896691) (lf 16577896691))) (node (node (lf 10035389081661512728584) (lf 107214061338670) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 7852154901) (lf 837764094328520748) (lf 7852154901) (lf 7852154901)) (node (lf 67626206978123) (lf 1826908) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658419772) (lf 7969939277134040809492) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1946378251) (lf 702640708586242064) (lf 1946378251) (lf 1946378251)) (node (lf 4362575901) (lf 131953878499386) (lf 4362575901) (lf 4362575901)) (node (lf 1925283) (lf 936859779543466058) (lf 1925283) (lf 1925283)) (node (lf 3522845) (lf 1044950569250865188) (lf 3522845) (lf 3522845))) (node (node (lf 6509830173) (lf 864786790262095896) (lf 6509830173) (lf 6509830173)) (node (lf 12027736550504384708614) (lf 74773166325768) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250187) (lf 97865662087176) (lf 16846250187) (lf 16846250187)) (node (lf 3195219) (lf 108864268189756) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13745036271621) (lf 117660831105048) (lf 9002956971651933814852) (lf 13745036271621)) (node (lf 33538124898317) (lf 6715389554328785485864) (lf 33538124898317) (lf 33538124898317)) (node (lf 48933972369477) (lf 118753631862820) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 945837291111481364) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 981886984287633466) (lf 10403094675) (lf 10403094675)) (node (lf 93696104730989123407757334) (lf 123156845821996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605853) (lf 1004413779524010034) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056863) (lf 891806189405683748) (lf 1056863) (lf 1056863))) (node (node (lf 8043618171440365453450) (lf 8264916043329066860560) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472877) (lf 9298239982621621616704) (lf 139101174472877) (lf 139101174472877)) (node (lf 16443580645) (lf 1062963868517261392) (lf 16443580645) (lf 16443580645)) (node (lf 3162411) (lf 127554489745446) (lf 3162411) (lf 3162411))) (node (node (lf 319523) (lf 13825064984) (lf 319523) (lf 319523)) (node (lf 14698504331) (lf 1062954524547579912) (lf 14698504331) (lf 14698504331)) (node (lf 139104127639725) (lf 8560136001704948105224) (lf 139104127639725) (lf 139104127639725)) (node (lf 3318163) (lf 111063962566726) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3260781) (lf 129756868477016) (lf 1204357)) (node (lf 8486322024707362447522) (lf 9297915703657241051164) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405666967751) (lf 6376095756) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943823) (lf 111055640756236) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624500363) (lf 774711505823563816) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 8855301938875533361192) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 1062972119015325738) (lf 1761367) (lf 1761367)) (node (lf 16510681304) (lf 6936777493816350752788) (lf 16510681304) (lf 16510681304))) (node (node (lf 1237015) (lf 14631329882) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 7600923345159537033262) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332555800657) (lf 122608163717180) (lf 53332555800657) (lf 53332555800657)) (node (lf 3187075) (lf 846774590507466788) (lf 3187075) (lf 3187075))) (node (node (lf 270359) (lf 783712100156669976) (lf 270359) (lf 270359)) (node (lf 96718788228421268288241696) (lf 138553498501216) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15503777959) (lf 765686706262343688) (lf 15503777959) (lf 15503777959)) (node (lf 3473729) (lf 846770192461004842) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 3375485) (lf 9002857882564526833714) (lf 2483101701)) (node (lf 11342758024) (lf 8855274910680699322396) (lf 11342758024) (lf 11342758024)) (node (lf 1513262256791076880) (lf 891794096455729172) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 132507192074449) (lf 13556596748) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11745239183) (lf 963864889196724268) (lf 11745239183) (lf 11745239183)) (node (lf 1089971177395601554) (lf 9298167911833444024360) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777753) (lf 14966931530) (lf 1777753) (lf 1777753)) (node (lf 16846250171) (lf 1062930883168108564) (lf 16846250171) (lf 16846250171))) (node (node (lf 48929945329673) (lf 981902379597906006) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548349) (lf 963870381587464246) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 1062957271447494724) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 945863679390810148) (lf 3375377) (lf 3375377))) (node (node (lf 1564827) (lf 1134999473395925016) (lf 1564827) (lf 1564827)) (node (lf 1459212463387459588) (lf 1135030259721961556) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1925227) (lf 9127100424) (lf 1925227) (lf 1925227)) (node (lf 3244363) (lf 12616958008) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9597689991) (lf 13087408144) (lf 972892974139195448) (lf 9597689991)) (node (lf 102816082649227) (lf 8043708243428550230044) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033618214931) (lf 105015306240036) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577880275) (lf 1062963868517138444) (lf 16577880275) (lf 16577880275))) (node (node (lf 87970662170760) (lf 13087719478) (lf 87970662170760) (lf 87970662170760)) (node (lf 7852204069) (lf 9297996777246626889772) (lf 7852204069) (lf 7852204069)) (node (lf 138003407855819) (lf 15839256684) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792886373586534460) (lf 9002983966861419020308) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 6107127827) (lf 1008885487810838544) (lf 6107127827) (lf 6107127827)) (node (lf 68723839311901) (lf 12885590080) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876069) (lf 111057050501194) (lf 1876069) (lf 1876069)) (node (lf 3473695) (lf 1098997064119549988) (lf 3473695) (lf 3473695))) (node (node (lf 4362346513) (lf 1080959575597105176) (lf 4362346513) (lf 4362346513)) (node (lf 1035941177349128326) (lf 9127583752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 111059801817096) (lf 1941613) (lf 1941613)) (node (lf 3424597) (lf 127555966140476) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9740061028098481635332) (lf 878294296783290396) (lf 9003056050843736145988) (lf 9740061028098481635332)) (node (lf 59927477723173) (lf 774711500521963560) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327672045651) (lf 127550328922148) (lf 64327672045651) (lf 64327672045651)) (node (lf 2023667) (lf 1062930883167944724) (lf 2023667) (lf 2023667))) (node (node (lf 14161207443) (lf 1080971125435793466) (lf 14161207443) (lf 14161207443)) (node (lf 855784546461073558) (lf 8855364991469339918380) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 68725718556701) (lf 1044940128856637490) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 93464662720548) (lf 2056439) (lf 2056439))) (node (node (lf 51129237020685) (lf 100065222246416) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898730668) (lf 123159127523406) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 16443547845) (lf 115455097012306) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 1044926379994841126) (lf 3326251) (lf 3326251))) (node (node (lf 1400995) (lf 16107044888) (lf 1400995) (lf 1400995)) (node (lf 14027415749) (lf 105014769303564) (lf 14027415749) (lf 14027415749)) (node (lf 132507057823917) (lf 1098953083654471688) (lf 132507057823917) (lf 132507057823917)) (node (lf 3473761) (lf 129755660517446) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1204359) (lf 3375473) (lf 16375513180) (lf 1204359)) (node (lf 1384489) (lf 8264916049926136627228) (lf 1384489) (lf 1384489)) (node (lf 131405532684431) (lf 134155384815628) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040714415) (lf 6174310412) (lf 16040714415) (lf 16040714415))) (node (node (lf 9887580933094851559428) (lf 11274838056) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 855780147877691534) (lf 119858042454056) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426780905495) (lf 778296) (lf 65426780905495) (lf 65426780905495)) (node (lf 8389615723) (lf 7969795161945964691476) (lf 8389615723) (lf 8389615723))) (node (node (lf 5838675991) (lf 16107724912) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550600218) (lf 123156980039726) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471083827036192) (lf 909834889686761540) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3293443) (lf 1098976173398310948) (lf 3293443) (lf 3293443))) (node (node (lf 221199) (lf 981870486713761816) (lf 221199) (lf 221199)) (node (lf 106115624304800) (lf 1135020364117213262) (lf 106115624304800) (lf 106115624304800)) (node (lf 13282160193960349040680) (lf 891787497707765768) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3178821) (lf 8707800044979138199594) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 3539325) (lf 972880879511109688) (lf 4630618117)) (node (lf 127554691580040) (lf 864776895999770652) (lf 127554691580040) (lf 127554691580040)) (node (lf 16174948559) (lf 936830092729516052) (lf 16174948559) (lf 16174948559)) (node (lf 132507124990160) (lf 753676) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 11745222791) (lf 1080958479508570156) (lf 11745222791) (lf 11745222791)) (node (lf 3825623077) (lf 7084369473998944649260) (lf 3825623077) (lf 3825623077)) (node (lf 53332287332377) (lf 14966980688) (lf 53332287332377) (lf 53332287332377)) (node (lf 68727732084829) (lf 7969876226739257507860) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 84626873552489231146975240) (lf 1008926176385433690) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 68723839311931) (lf 105565599039546) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 936857586962661446) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 1098986069003108388) (lf 3522833) (lf 3522833))) (node (node (lf 1826967) (lf 11543085080) (lf 1826967) (lf 1826967)) (node (lf 15369543813) (lf 9298167937122211463254) (lf 15369543813) (lf 15369543813)) (node (lf 8255266891) (lf 882780298319003656) (lf 8255266891) (lf 8255266891)) (node (lf 3457359) (lf 13959299128) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208351879) (lf 94568939094040) (lf 1098997064119550008) (lf 11208351879)) (node (lf 8633913991695816810658) (lf 1008892084881096732) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605092909203) (lf 107758515421220) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 1062968266563715084) (lf 16309182643) (lf 16309182643))) (node (node (lf 114359947894920) (lf 1008913531129298998) (lf 114359947894920) (lf 114359947894920)) (node (lf 7852040213) (lf 8043645201829859950636) (lf 7852040213) (lf 7852040213)) (node (lf 1126021967331868826) (lf 16376389748) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139104664527037) (lf 8707908119275567382548) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537361547) (lf 8264843985735028801552) (lf 10537361547) (lf 10537361547)) (node (lf 68723570745373) (lf 131954281152576) (lf 68723570745373) (lf 68723570745373)) (node (lf 7047258149) (lf 1062972121162809418) (lf 7047258149) (lf 7047258149)) (node (lf 3195173) (lf 1099005860212703268) (lf 3195173) (lf 3195173))) (node (node (lf 12953329821) (lf 100061195714584) (lf 12953329821) (lf 12953329821)) (node (lf 12175328519692063694914) (lf 891787499385962504) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 13429734148749317144620) (lf 9127559176) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3277145) (lf 111063828348996) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79174032212100) (lf 878301993364799516) (lf 1098992666073071696) (lf 79174032212100)) (node (lf 130304812884139) (lf 9297942731852075089960) (lf 130304812884139) (lf 130304812884139)) (node (lf 64327135158293) (lf 1004406082137194534) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880279) (lf 97866467393556) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 12886237248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653868811560468630) (lf 1080958476085788716) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12839492372788973043740) (lf 122609103093816) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2023647) (lf 12616957988) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280084) (lf 9664364560) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1135012671898615964) (lf 14630469716) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7986815079) (lf 1062972121699680338) (lf 7986815079) (lf 7986815079)) (node (lf 3408175) (lf 11408965674) (lf 3408175) (lf 3408175))) (node (node (lf 1368103) (lf 138546787287064) (lf 1368103) (lf 1368103)) (node (lf 129756332376260) (lf 1826828) (lf 129756332376260) (lf 129756332376260)) (node (lf 139104127590573) (lf 81367618715660) (lf 139104127590573) (lf 139104127590573)) (node (lf 3162467) (lf 115462680232016) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1335435) (lf 3506545) (lf 846774590507515954) (lf 1335435)) (node (lf 31338833174537) (lf 95667980976156) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125265038) (lf 9932890132) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279995991999184976) (lf 846770192460890124) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 9887652997286160605188) (lf 819749701120606252) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8781505959233624260750) (lf 8265069178910537269288) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415303) (lf 13154902084) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255135803) (lf 9002812830075578630164) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429642899) (lf 113262784577614) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 105565330604086) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709957996704) (lf 945863680263340100) (lf 123709957996704) (lf 123709957996704)) (node (lf 3211529) (lf 6174474276) (lf 3211529) (lf 3211529))) (node (node (lf 86441664369572614215221262) (lf 774711497837576216) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 9298167932724164952142) (lf 614467) (lf 614467)) (node (lf 16175145191) (lf 81372987424776) (lf 16175145191) (lf 16175145191)) (node (lf 3293509) (lf 103366038880306) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 1098981670956531768) (lf 10000343173)) (node (lf 58827831894059) (lf 9298023790048298139676) (lf 58827831894059) (lf 58827831894059)) (node (lf 132505178595473) (lf 81370236551188) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852679219) (lf 103358120001548) (lf 7852679219) (lf 7852679219))) (node (node (lf 1187857) (lf 11677319203) (lf 1187857) (lf 1187857)) (node (lf 4094058517) (lf 9297978762848117375020) (lf 4094058517) (lf 4094058517)) (node (lf 15034163414) (lf 14496292952) (lf 15034163414) (lf 15034163414)) (node (lf 68727329366077) (lf 8707754996888236507156) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 84628054252200188107210760) (lf 1135026965952036954) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 33539064438813) (lf 8265006138411358617658) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892547) (lf 1062958370959122502) (lf 1892547) (lf 1892547)) (node (lf 3490073) (lf 1062963868517138468) (lf 3490073) (lf 3490073))) (node (node (lf 1318945) (lf 1008900880973791256) (lf 1318945) (lf 1318945)) (node (lf 47834057990151) (lf 122607492390962) (lf 47834057990151) (lf 47834057990151)) (node (lf 15906726091) (lf 1098953083654012936) (lf 15906726091) (lf 15906726091)) (node (lf 3244369) (lf 15570108472) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13356032135) (lf 105564055535640) (lf 972880879779774524) (lf 13356032135)) (node (lf 1417261) (lf 8265123215508996046876) (lf 1417261) (lf 1417261)) (node (lf 1089988771729391762) (lf 122609103093796) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 13724936101522781798484) (lf 81367618846740) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 3422773267) (lf 864793393975787578) (lf 3422773267) (lf 3422773267)) (node (lf 30239992635415) (lf 113261241024556) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057755) (lf 882810542271004722) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105000063164) (lf 846767993437601828) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 14698111123) (lf 8264898028930557345808) (lf 14698111123) (lf 14698111123)) (node (lf 103916399599773) (lf 1135012667535818816) (lf 103916399599773) (lf 103916399599773)) (node (lf 7852564549) (lf 972891875097378896) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 103365233573926) (lf 3162407) (lf 3162407))) (node (node (lf 15101075617) (lf 12885426200) (lf 15101075617) (lf 15101075617)) (node (lf 14698537163) (lf 74772965220360) (lf 14698537163) (lf 14698537163)) (node (lf 139104396091627) (lf 9002812823478508863496) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195229) (lf 13154091076) (lf 3195229) (lf 3195229)))) (node (node (node (lf 92368641532036) (lf 13087506460) (lf 8707908153360427843666) (lf 92368641532036)) (node (lf 129754989961386) (lf 8264961092519480180776) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327403610181) (lf 14966669354) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577650871) (lf 108861583835156) (lf 16577650871) (lf 16577650871))) (node (node (lf 5704458261) (lf 1008911880586788928) (lf 5704458261) (lf 5704458261)) (node (lf 35737953558569) (lf 8855401020266358947884) (lf 35737953558569) (lf 35737953558569)) (node (lf 778331) (lf 127556167467064) (lf 778331) (lf 778331)) (node (lf 1126035162746568894) (lf 13959299108) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 103914386186389) (lf 131951059927056) (lf 103914386186389) (lf 103914386186389)) (node (lf 516143) (lf 119861129461846) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 1062972122102333528) (lf 16040927463) (lf 16040927463)) (node (lf 3424567) (lf 114360618450986) (lf 3424567) (lf 3424567))) (node (node (lf 88859811120682653817520134) (lf 1080987063388209176) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15839396036) (lf 107764957872140) (lf 15839396036) (lf 15839396036)) (node (lf 1957999) (lf 81370034634764) (lf 1957999) (lf 1957999)) (node (lf 3342691) (lf 129756331606096) (lf 3342691) (lf 3342691)))))))
set_option maxRecDepth 524288 in
private def p30845 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x135628384d489b3141c26c451b8a0a146a28fc5050a3d464e1d29192a2db0ea48b6514d83de453289ac1d72269434e28490d2a1ff07c487f50dd870a43728d4c60d0c71469e09d91a58fda1cf6414873ca3473c2c35e8f048e971d2c0cf51a180760eca3bfc8290efd467e3068634a33b01ac6e4519b82b2060a412c79f104946662c685850d15465e2ef85eb0a99465637f82950379464e02f858f07a5464605b80b3004d45ee88f917a87670e6c1d9518f8a7e006c108518d89fa1c2c28951879d0e3f340b68e369d6f3adc234848308fe3ad275bd18708ee11cc75b51879d8e122c831515fa30e457c8c5c9a5060229e28afc30b22bd462635286dca30f277c58f8303150d117e1d4845ea30b0e1c057810ca30705240bb5181838e1fd40bb87478f2a1d1a8bfc6a7064d145e27e8516877301041dc517d8c12181c2a6517b89fa071c2758512a2f3014c01f80749d773aec835846b20cd45de37786d888bf195c22f51759fca3a3423a900888bf03d422f47ff874e172c2a6432987060ca23b7c5b3010614bc12087ff0f0e1dba8b9c0eb08c145c6009801b00e931a66368c6508ca31a28b7c053042545b6283850908b545ae2c685890dfd45a61228326a2cf09cc7025165875203ac22f51638d4e0ca28b0c3a908bd457e4e982ff13bd45762bc804b0b3201bc8adc8050e431f9c3905159807e01ea8abc3a50b060f3a8aac1ed0b0a083a8a9c0a505190cae1c1832aa2a30e0c353832aa29f05640c3514d8b96023c12d514b83aa034a14ec3870539425e1c09096a29315542cc51478532451630a86110a990ebe1cd83aea28707a404182428ecf09ac3b3440d87da10341ff51418f961c9289fcdc9018638a289ece791b9204bc7dd509b8dde1a3a6f7c3830c9219341964deb806e0ed26f4c1e90112090a1dac55b07691d9e2ad85b3073607a4041803704861d9c1da479f8fce1e7a3fdc7fb091211c46f547fb9bd211dc6f747758a7614f4359476b8b1e426a3b0c10102ed1cce2b285852235046621581d10e0e13f4301837f014a0c343f487ef107620743a4877510721ccc40d9139051a031406386250c4e08ec2bd8049010600ac2d9855104861db43b587e7104e1c5c3fd8761001214bc0ff81190cd6067c37681430d260caa89dc1df072d44e6301837f014a0a2a40cc8311066206289bc0af01a544d61b48396a2671c141c7513189fa1c1c2158514a25f076c1cb512d8736156c1d8512ba2361bfa894c3a50a1614241e940d781120902068c0d7034a0342172c37d05c91c7e38f8798a2130de4884512780620ec2892c02721460a9c17951238f12448641d8774a23f1fac88ec8330e85430686087b4a2371a8c350854ca233170c30c421183da084284dc1ed2135445e1c08398a22b1a9436f51138c06189a20ec50b01761072888c0af01a1443e27e81d322121454886c7910fe31fcc3f8510b86fa0bfc884c1d30725441e34f8153062944161c186af2207181c37f451d8a0a1472880c50707061ac437f50ff8cae03d415750fd815e43ee0ed80ce8317191c338854c831306240d0818aa1c714bc87185daa1f315f402683c6a1ef3c3403687570e3f20b438f50f58c1a18da879c6a70dfd43c64068758a1df1a9436c50ed84523c32875c6bd0bb543a601580c30131439e3878796a1cb14bc871c80910561fda870c0bf00ed437e18f81bca1b70ec42ed879b101b209c4064767a1b61d9a86ec67f024a0bca3d5c7ab21b720ac3cb50d9802a003403b50d78f5620ac3aa41f5806e07a4131856303e9435631586fea1a719fc09284a8a1a31a0437f50cf886e433630586368bbb06940d1829d0dea0bd2086c60d0539041e35284d680ff0434007810680fb01fc005807c8a43141429045d98d0a1bfa292c5dd0a4a1762865d0bd020543262d885daa18f153430c86490dfd43162948596a17b039c07281bc8ebf166485e875e883b185c20e429b870e0a6a861c50b0c2e1082817c1f1205d1d96285841c8e3b1c743b247a78fce1e9a85ad0b50ecd430641d88168f4720ac3d5470f8e1e1e8a85fc7a3217b20ac40047cb90561d9a38ac7150f95200e2cc87118e22200a295c5990a56197a85dc7190ed942e62ed90b78f5642d641588088f671c043134297870e0a5a38cc7190f6542ce415875ea1630e8c1dc50af8af61662856c0eb021542ae06490a98fde429e40e8732a14b047c0918026a147048408e8026872f0e041cb50a18d4a056c26b509f814a031a84ec6370aca18e284dc05f042542661ad909783ae0e5a417c781107620ba1c8c3790721425607482aea12701c40398026a12338741388f88a11f3814784826b1dc52cf61388e3c95932cf41a2833115922b2c26e8ac6967b423459e833915ae137456c4b3d967e137459e508d95aa0ce459d502f81d219341574f2d834606ac0c34f2583da006c29f82149e2f06940d681869e1b07940fa42c183da14f41528214856b0ad47868f251e5a0adc81742b585820b2c15a82c91e2d40a684782cb05923c2a792c2bb059e3c3a786d08d05833c9416082d51e193c9679282bd2051423e77a82d51f85423678c901f058a40fa845c05700b606f2844c46708f23b226c5c39b09020eba01cc0391b1600ac0178df09b1700e46ce80351b1500e6016803300723632843c26904de3b8a842c1d3071d) (ReplayFast.packedGroup 6 0x31a931c7450f2149863058638a46f09141cb81a1034a48da92fc15502ae424a919c149246549760aa8157004d496e0fb8236a4670d0c919525982b6061a92bc1f705e9495640b8624a2a305648a852438c0602943f487ef2242429c40d913924860312929c6ef0dbd49463968812a49f0974140524d847a3de2925c6770dfd49263028404a48f194437f52458c0a0a2a921c26b0c4949062cc923f8e221d5a3a8c7910fe2145a38cc7190ea148f602a8076a4770d3c3828390a47313b438183c6a2271fbc40d90a70fd244840528603222620a411180c6a46f482491ac6f1065548ce34d8316a463170412b522f8ade42c2916c70524570e44365922990461e2a913c23d062d48960ad91f0a393472431252238b9e0ff28d9c707236644c2903c709240d488614b829d0c22096a90fc75d0f4148768548516a43709242e6521980e6034290bd0a305e9476627691d8a42b1ac426d51d9838e10ac04a913123b21fbc0cb90a7018917be2f7854ca42717cc31d5211885647528e8c60123a1483e1c891e101894836355815d05520cb2905c0af2413091414d5207a3ca2084312483782ca13623a3c747106d48160a9869f062d388e71182711f31480e12e827ca403014c10851ff87be13528fed0e7078947ee8d983c6a3f3161410851f7a3c20e428fac1d90a3d47ce0ad84d8899b052c2738699099947c61ef84d8a3df43c42ed51d9838e47628edd1db080947b61f18090a3d70f7c8f4c1650d6213628f3c0fd02ed18a637a84aa8c4718a43728622a3cb07148f1c7090721478639a8790a3bf02bc14d51dd8e160e428edc3d507f94766898911f02f1475e05791c0a3ab1c2c1c891d3a21a0f1a8e8c0a70809473e40d8626a39b1a9426c48218f2620828e5c1dd0886147a8e4d1c50a2d1cfe39f8790a38f0f1c8e2c7f1103d470e3da872ea383183414d51bf8c2e0a6a8dec605051946ee6ea8dcd08fe37728dcc0c70e6e189a8dbc4430a4146d638a879ca3671b2c8d8c8230fd546be8989195a152031a8b4c2231e0d0e661c08398a2cf1e7c3a851538e361fa28a3c1d7222d44ce0278051037942ae21590ab22611fe60cf87f88e6f1cdc41051278c16107a892c0a7018d443e77c855f1e15442e2398e7ca20738e480c826b1f0d43ae40d8624a1b7183414c509f81ea195c15850859bb6156c6e64ebb8016362e00b810a82330e0c08c4841870e46523b7c1e90edd10361d3840c907f0e14892483d8736436a295c5530a5520ee1c3914690733adc75d48338ab243aa418c379221d20b63519102905709bc8b3482986fe454a413c38722d11cce0f68732903b0de489943b587360ed23f9c39b224d035e2dc80d68bbb069c2ee47e78e16442a1c9c37907250a2e1bf828a848707a4121424183d2090228ac1cf213d0f1e27e851487830e741e042e7873a0f1a0ffc37d05cd079e0f381fe83fb079c0fe428d86fe0a321edc39f07b50c4e1bd83128fb70de4842438f86f20e3a1c6c37907190e2e1bc838a87630e6c1d847958076362a1d6c39b07590f0e1ce83c2878b0e741e2445187421142266c4ff0999101628184048e9b1e543a647938f2a1e4a39bc7950e6d067e3f9819e8e8b1fcc3a247b98fe61ee23c3c7f30fb51cd63f987348e7f1fcc39f40098f0e00223aec7870eb91cb63c3872c8e471e1c39147178fce1c5a3e1c7e70f851cae3f3872a9037207440d47b7903a1eda3b9c81d0ee51f3e41487ce904720cc41847d990661f623c1c8330f051df6419877c8fef20ec3fb471b90761c6a3dac83b0f691e0641d8780902b205441147e3902a1f8a3ebc8150fad1f8641387e08f7f209c3df47af904e1eba393c8270e4d1f4e41687d28f7b20b43de475390561d4a386c82b0e191f1641587c48ddb20f437647fd90821bb23fcc83f0dd91fde41c86ec8a5f1fe429747538fee14ba3a8c7fd0a5d067e3a8819e8e9f1d3c0cf474d8ea6067a3a4c74d033d1c6e3a4819e80131c6c00447178e2e0022389c71300111c3638680088e87071c27e85150fd620cc3a1814902ee20c434d86c90fd220ec3c082c7062b0dec18a431786f60c5a265c4ff099510262818408880f140c20343d9873e0f621eec39f07b90f5e1cf83d688a70e84229451389fa144a288c4fd0a2142262409088a31b074c8c6517f870645fa1dcc3a30771041e28381068733077c1cc516f83da45ba3ffc1ef0ffd458e1c19162a2e70ea48b9513183a244c2884c70b221137a62dc8de8a26f076c89b51ad83b21472883c37b220d43e61ce90f8821b0e1c08651ab8ad242c214cc38705310a7e1c3829e8843142c210425583de095212cc1ef04b1095e0f7825689a7141c26943ed874e0fb284ac1f12129106e285841a8833142c20c441f8a16107a178c38505e10bd61c282f485ef0e1417b445b8752116a196c38306590c9e1c18326864b0e0c192421383da084a107c1ed041d08560f6821484b707bc12d42ab83e20aaa157c1f1055d118e1d4846288bb0ea422e420d83da08321e8c3a507a112b628484ac8957142425544a98a1212a2177c38505dd0bce1c282f2a1330e0c84c42b383e20aca156c1f105590ac60f882b084bb07bc12e43d3874a0f4a1e7c3a5079d0f2e1d283ca879b0e941e6446187521182252c5090949129e28484a6872b0e041ca44db8a0e136a26bc50709ad)) (q (ReplayFast.packedGroup 6 0x974040809d198605cc64d4bc9841a0fd46128cd91892313c2ab8383070e2f3411493551e1a1d6c395935d01322f240408cf49793309466c8c49189e155c63a935317de321c5e48c89009608a406190f6841b309466c8c49189e155c63a9353041a08a4786875b0eae1e7c3888c511a222f462bc8598841b33646248c4f0aae31d41c18385070e2ffc7868bd1042e089c15e820d041e449c5fd8bd3002a14ec5ea825d07622f243d0879b0b66020c396880d263d2ffe66c8c49189e155c3ad879f07621d6c3958c7517fe2f5464280530132027405f8d2702de4a7c6144be7a24e2f325e8cc49189e155c60c8c751e1a085c5e8912717cd100e2dc840307b530966128c4899b3312401a8bf298a3312401783b0989f30646644c2380a64a7a3b6c76d0e564cda60ccc75189e308c60c8c509847313c6118c74984b31d412f8cdf18fa098c5f94c23a6be308c61282c319b1308e1668c229a87192c8b04d178ace42c2677c6f90d19313e1c28c75070e16146774c23856e4d7c6114c1998320ae49af8c4e990b020c0428c8526b2345a67fc28304f233d62e0825c99e74cbc7864cf18f321c448a44cdf87060e141c38257269e095266dc0e30e193156025806e97a34d7c5e88c5519be0adc67a4bd197a23122640c64b22c92f469b18bd1057a0b0c15b8c810ad6336c60e8385070e199429e8cef842a339600580170211336e36b8cf29903320401e93531a8636242bc92729903085c8938cff04522f325e8d35f26a633c46728cef1902085c114912717a13206640803d26c23c32640c3830702097c99f8c8104c24c6466d5363a6be0b1464853618eae1c44994535f87060e141c382ad055614f400b821499cb0e0c1c28ce52676350a9aec08301314d6e29d8214a6b30e0c1c393578b96023c12e452f8a5e16626b0c5b907b535662018d610986356261acd6102de30d29aac0c319654d4e1c2838726a3163c02f8214a69f14ec00a8214a5af021496b809ca69b04d40375343810a4d0a1e0c57907814d2e30e85d6a69312649a3c05507a14d1604485b907b94d0e3ad872b01394d0602191aaa67f0e0c1c39230a67b1114069533b8c9a0ab299cd25101394cde041809ca66b007408453338e4e1d62998c043245d4cbe3ad932d8f3e0ec2995c57900960b9a994c57922914c9e24c9164a64b12642c183d0a64700fc990c0eb02114c7e1c183810bb6027435a816906e14c7602190b0a63715bc1dc53198dae0dba98bc56907714c563259172a6271be43455127870a0e1c029820c887f10fc893531186f61a6c3fb530f834a06b40c1530d867a0d2459b530b8e12483e0e7920e92eb4c2c4ba8b6f085225f24bac42b084a25d2985c97f16e2109c5c6521f807a0eb490f8f0ca61314f41e79304a60f07bc0f68298a60b115c25653038b5618d2923c655248d1b2e34d86caa6033a9482682d71e354a1e0139191250d4bfe14d829d049208142a652fd83ba111c29052498152492297dc6f50c694be60ea8186a5ef0124018806f0e3e0eba97ac1650d62135a8d8c70323614bce05580ad004d47868f08392a5e3052434d8314a5df17ec1b086dea5db0d941cb411b8cda046c0ff52eb83b6445a974c2251e0d4b9e2b183b2a5cb37247df82291de94b8e71482711de937f60b881731bf94b86781900f04e238d296fc1250959267626f899ca3f71a648fd4b3d9e162cf480e40f382aa060a077c0f301de06f296ec04100f54b6e0c3914f02ae096a96cc00d002a01ea96bc4e707b94b560e583490e0a0c1c1c752d3870605640de52d182b20caa967c15b07ca1362966c6ab0d5e42742a6526b84b2183c93548258c2e02ec20f465f8abe0ec4412865ea597098c62451ed82ae02d48f652c99dee38ac1318f78a58f0ccc11e9204a58b0f8c1fc52c3830242f2960d2bd0721477611e83330d3e054c8ee92bf862e4af63c1878aa4e749cc1d852bb8b8209628a8d12305151dce1b191508ee3074c8ee4275847a0ccc13a87710ee644843c7828b0dca0e4295cc36b0bf60a0a95bc15922c54ad60ec914ea567073c89c8709256344843c48392a55f052c27287608eef1a7c3bb52558fee4952956c0a70386109c955d239215203128a9c4fd096a045c8a98516a5434a840af82aaa55301240f3528f8c2e4a3a950d0ff25420ab2953c5c904b54a9607d81c102ed4a8e1628ddca543195426b529f807e01da94ec35f229d4a6e1519106a52b13a40e69294a53303a41555297824a12aa94ac4b72363144c8d886c8a3f71c0c8fd529387520e9c26a52918de20a72947c0bb05391dde11e91390eee0c5a946c1f31de94a2e20e914d237d0f9e1f3816309b1362e01f8d8b00ed3b5632e81011da9470e8e180c6a51313648d9c1ad0ec944c63a287848eef1e0c3bb47498e7a1d22875c5d508561c0c89891b30fde1ba487547478e8e1b223a1c4ed0e854a1e123829aa50b0a8417952838296132a940c1ad09b114be388852ea4fb080414c82970dea49f238cc407080a15e438c83dca4ff080414e927d83660bd293dc58f00be0f4291bc359246d49e612291bf817646fa93bc72d0f4149d612180490e2e1db2939c59924e31c443cc526f807e44cc013526d8e7a1e341c9526b8b961d928f8c6a523e147560e991d4a4d303a4084483784b209542e58836a4cf077c28f526580d6) (ReplayFast.packedGroup 6 0x1cfc1c7444d9aae130c6bb4007800e31320f2c01d0215001e0038ccd18da31fc0f2844d0a12142c2bd857912551136285855726c231dc01a8505089a3c343ad87570e561e7c388935d0762165c05f8d310c360fbc62c444d844e34020f2cc2118fe001c9b08c6d18ee333437d863504fa07947928cba83cb07942ab8035089a4d2c654444d874216cc2bc844d196e0fbc6518cc7107a0ec423686bd0f2e1d9c66b8753061a2f043228c92889b0e8428485070c3a336457f844d1605320e3d0872d26b931fe0038c7ba6c231fa63bc27104c6323a636c00726c231b41318c7e98db00d4666855718ee1e841d88c6c98ef141c003850b0b7e0fb400e8081001a00d4396809d02d2040c6104c6d800e0fcc6514c5992ea35a2629c0e902052fee9208f0c977f49dc04e45958b2a1e625d5c55721d92bce2ab8f0c925735048c98c7a906b170412d47cd83a61c2c1c9910d231916e693b83b08b6f1424283916c88a7003c8584007800e4cb2227c427014e07441dfd21d018d0b6602180e18ada42c2003cccd1b8a308499880071ae234ac070846708a503866668c2126622eac0038d2b006e15546e28d71010a06a40d8850707661e5c3d187c501c20f745fd85b919da322c5e0831918da061c68782d906a22952070c0e11b8a35c41cf83bf0a122dd21dfc44f0e1a0efc69d849108a74d546be43bf808e142428583cc81c307946364007800e03840b5c46d08ca4d5469240e19b8a14142848d2108f212fc6b640079756371400384c3197503762e085fc800f371465d83fd175606a40d88507000e03740c38d0502e6295206ec5070a122e84495850b172615ac042839f0dae316433280350a7a19346718be301c61f340048047077e44a468a40078a16141c5c98505174e0ff42b585cf1756021432d81a9036213ec2aa803707661e5c3d0879d0f461f1439687e30bae2f8c29685b708a60374070800714aa13dc04b81870d6a1c0c05381d1065e1b1c33288350c9a2efc0cf4007975616d42dc85050a0e2e9c1fc842307fa173c6e2816902e605ac57984ed26c61b5c2f88c5319062ea40038707095e47225d5cdc51a96354468d8555006e11b41d987970f8a488c6ab856b18ee2fec673864d0cca1b5c5d581731a1131de6a88dc51a9611b46ab8c7718f314145bc4c779aa215ac2708bab18be19943268ce7056e33da5d5c1a9036217ec36b81871a12317c1368a1495e714142838c77174e2bcc27685fb175531de282850709d613bc58085fb17752f8e2618bfa8b2b1c442ca4bc18c9a03a4158477d84e2319216cc0350aae1e5c3d087a30f8a1cb43ae8f0d042e089c10e822919ee021404e8099017e1df46878d0b0986196c67b8bfb010a0f6404e83dd013214b405f81c3014e114c06e80e105b21df60b98be322f231e216cc4fb17820b643be874a800f00d42ab85090a1609b49b78d051a1e34346858d0909860ecc3cb90b30f461f142eb8bfb0a5214b466e845308a240bc003849105b6341c8c98d1118ed4dbe12f85570b8215ac36b85fd0c36328c1d987990e2207cc2ce4c898c9a32229b6c26b266e49dc1da536b970210945c15369a34e144a8b6c45d22da003c29a90b0a6cf10945d453658a7a0aba419c26b10654d8e282850714b62eac2708baea6c3141c285935f811e172c1f653598c9a0ac29aac5050a1212fa3cac79d0f294d3e18c836ea63f1414283931ea6971424283850b07960f3429d801507d94cbe0218108a5ef086c97b532d8dee1a2a4cbc997265a27ec27689fca65b13842738a00a63f27cc4fa84e1132949160549244a63317c422452e78e4e0f1a96fc5090a0e137c2748ba0a5af14242838ba509ba2eca3e9c7d30f314546054860522a14ad63848601039e10a4954d1cf07251c9e8e286268e271c9c389522b8e120e328e7d1cf0f1d450e91486c8a1cb014c03d50b9a65a2012792c5090a0e36c26e2c64b22d936c6075845c9b4301541e64d9589be29526c4c6b102ca0caa6acc7050d3248aa6a2c44123e926760f68230932f265c4ce89989a6f49c42cb4d27844216620fec04d03f9344610e81e699eb098c6e24cdf99be0b141638d9c99bf368416b8db081b7036c0b784c3266e114c3e2872499b343949a54cb38d4a134a5e9c55117a648fc7864431880210c2652c0c3013d326e33984be99130c641584c87810a321a1e2c57900960f12643c5b107b532162d9826b228531d62bd92a898a319fc96f4c4f810a16c485c83da986b0d8c95a4c29806a00bc6ca4c25a36a0eca60cc03d25cd2ffe38d878897f7038c322845297df15ac3324be78b66176a5eac5cf04f51c7638e87a0934304b44d04bc984e23c32419c5b31065175e04284c307b908361068c9126be31d2201d0f10bad083663a9353080608346524403989e312463a821704522f9a106cc4f0806309466c8c490aae3c343aa875b0eb21d5c3d1872b101a1c445e98403184a083466c8c49189e155c5f98cb307de32ac5e48cc297a715e430e8596979343242d892d68807333c5f981b9041a0fd41f98c2519b23124627855718ea4d4c1c283871e4a07b40d78bc9224e014c0208217042a3c3429d87550eb61e8c3958bd30122009c63e8083266e100c69b8d45186a16e407583dd1ab20f6a201c08318ea4d4c652840319552f4e6128cd918ea0e0c1c38cdf04ee))) (q (q (ReplayFast.packedGroup 6 0x6f2a14d16b0429447e0e3911ea107420c1678f4ca84f15fc2c48236a84b04044cc53ff83464ffa94ac69b06824a52417c82f0d95508e2209266a843043c17b541f8296067aa0ec82f2535506e2e28256a83310944f353af89d64ebaa0bc6f5024a505c62883a5228a07b40f882f6a82f184430a86f507524f8c8a281ed05ed50561a392aea82712dc4db54119156229c2a653698e064da2a07c6d70cc950362bf85aca8171bc431686d8a81307b411754078a7a150c30c5405874e0e8c2f883f682430bcc17881210421500e0b08258a7ef1bc49fb54018e0603ec27693ae81ab06cc06a53ff8366034a9fac6f10dea0a949fa82f6a7fb111406853fb868e2b429fcc1a1072d4fde2f886d88ec3052419d8760a6d3073425b80ff09d24da29fac1ab06594fce0ea80b10872034a9f8c5bb0bf94fbe0f681f105e14fb637886dca75f070428987ed0fd61cf488e93af0275338e3098ce2a34b13ac07e8511234a04e29f5c301157d4e3608a81cd05fa4e329f4c201276d4f9e25484a502460f3a9f2c3a9074a12929f1c1f10752195c2a653e1a22e08042ee53df90ae21642a653dd8d3e054c265498d83de07b49bd409f813e26ec080898ca7b7429425553d98bda1e0a9e4c4ab279212929ebc08b04b11e0e222863a8e971e0c3a553d583ee08c2189c69b06254f4e12c808b019d4f4607e81408e271c4c04e53cf8632095a9dec12505ed447e1aa911ea73b03ec07f8a58813f03ec04f5181a3020f1a4b2c42b12c93c4e100823092cb10944b2495f839a07244af4d0d9a1a4ef47898f568f53012c99587a900d905f60be939c9e270b1c16b8f129a0b075468253cd89da0d3c8c653cb839a4eea9e4c11f08c1344600e81571a214f1e0d582f6a78b1364269815f22c14f0e1a29392a3a71c2c8e987daa7831cfc68053bf8e0e145a9decd0d1cd9488691081bca7771c1c30f85168e931d2409d53b981e206f2401c16502ba11823b4c8030ed14ede09282f4a76b12f434753b3808231b29d8d0ed2737005c03b5333a22e075c1ba51db8de2435e1b186de99e700f467941fd8afa07f26efc7f10f72145c0c891da9b5703c49cd481d838a0d3c40e47d98fb21e2a66fc1dd0886034a0c7c03526ba4ccc786418d81f604da0beccdf1b560b0c6ef417ba1ae0f720a0c17b031a05f209ec141031e04f29d7c19502ed447e2769239223e05f23a1c7030e8502de1e780b7052d4d2e9cf805f26954eb65ab8b2b060227ba4b0c15d212525764b0895d275710944af53a980b6084a540ca8f05f22a029d3c9a5274b03ec50353a3839a47ea9d0c16506594e7e02f8210a73b337c6df5221835a488414b44a180ba12841e8539b86360ac29ccc05300a20bda9cbc30714d543e65688307136d1e9e3b187a721f14e56018883ca727074c3a853918e1e0b9a8dbc1dd236d488618f808d24414e3e18f825aa71b03ec8d3d1a70a2d4e2e1ae82b0a71304ec0ca8174a70f06cc067518da31a44343ed47518e161d443ed5385a2b601b29c1c57b24e54df6025937ca703080417a409f81fe285204dc09f0006026a9bec03126f94dfe02a915695df109c577537d80da1c7e38f87f2a6f702bc14b461f8fde206c30f53798dea1a2a9bbc35316b14dd6568834915d52b3e148861895832b041a48331159d2b06560833d15b94dce0d081ad019d4dc607682aea6df01541e7534b8c2e34c269bcd3707614cb62078d30a613075406753058de21b7a939c55524e54a1e9839286a5ff451497f52cd8de24b328a9c1cd22a51dbe135876e881b170c206483f8a9220fa41ec55b10792f4e01a8bd2a5e300dc1d84ca5805632928fdc4df23f5487e2b1921ea52b1c0c94a4ed589de3b523a1c33d0e8534ee2bf8d3a9a1303c46844bc9806a2f228d0c555234143ce1c190f2a5bf00dc1d952d7a5be4b5a8ecc35723b148460e892108ecf158c3b342078242081a5d5c02f175531d61118c74985300f461452ef8cee4c12976c34325e14ba635392eea477071491d529783b2496291cc1c7247137ae1cd8dea81af07a406b47db8e161f6a66ec43519b910fe058843ea143141c8505223834206b4069521d83e207bc8bcc36f22db0ddc0ac832ca25315543f950ed807e0422855c67f252d40ce2bf85810dfd3b660eb92ec9d37056c26b4d7d83b214826b8c04100ed35463548d509ad301741e64d578356068c0c24d5182b6115426b4d4b802e047c9844d418b860fb269dc5bb0aca1532698c587079d34ae02c81bc840f081c17a4d2584564ba268dcb8f1a2b2df425b89f09a2304240c24d0f83aa02b40de4d0d9a1a40cc16b8e9a9a1b0b141618ed89a17083410d8bcc9a1306c40d78d07a48e0ac2682c50b016206f2680c1cb0275219e0f683a50b1e446a432c86510ce153267bc1c5039e072c4a34ced8fc21f224f0cced020203ec4f04ced932203fc51b4ce7889613947644ce38c1e153266ec3df19b3147c0d081a509b2335e378876490631c2c4184ccd814e10a430084069953077c28e4ca38de21b62649c4390162323e0ed80d29917071c0bb4c7f8fea1e4c8844c6d80a601da62ccb75096a2de2610d31d18412f4e1388bd297e31e9c3ad4b9d88fa11c46b64b0386c61b7257fc00b21611ea639187a892572e4c2748b9c8ecf00f41d8475397e24d84601464583a242aa2cbc3070276) (ReplayFast.packedGroup 6 0x2092983d307004e4644029829ca9eb0e9c1d183fca9e7073c1c854f196b20cc45a445a78c0a49242d3828ca97b17f41fe54b7886a10729bbc64b08b54236846834506622b1a3f0c7e109f1387e70f94bd296d4dd69ba91f7868a4dda064d1f7019122ae45388ab004d2b065608e14a9df14f402c4f4d9e9a3f7c80b848b1d0d53b62438fdaa9d714c429d85fca9d310a49854f9b9f7e3e6c77a54e780aa01e2a72cfdf200a11d474354e386d617ec37054e18b7a17f2a43c78d0f121dfc3c0948705c9537e3788634a9bb1bc431b54db8b4a167c88d45a78f721dea2d0c5a10b4e446aa6cc5ab0c71535e2c185aca95b05bc0b98e7a96cf2a145038335150d2abe383870316cd28e627584dd1471283655784e714193e1e71c82631f0d526e2ad92f0a3bb074c8ee4acf8b8a2b3a4a8c1c912a14fa633a93e89a9719dc6a54bc98aba2f229dbc6a523e54e7e33f93b6a697163c9cf52ef823e4bba967c6ad259d4ade1b192b6a123526c9df4f679ece0864783508f8b124d2a843c62b29593e6e10e8f5c9e7f077428f4c83806e320c1d84eeb801e005c03d4e23a11e388c84882631c75393e2bf85690b59370e6e18eeb1c9e098c79f49bb93762bd425a8af09c3f52dc23f84811d1926f625884b7137909ce84382729c133d547cd8e5a84e709cc70482651c3d09ce1388272a99f004400c807aa973015469854af8afe1862a47c8391d6e12042338ecaa38f2d7451b84e116b545d68a683f8a217161c209936e9f33014ca604f9789e21f863f0879a9ee352e488591749c2b38547e74f4d9e9a3a342428e7c9e9b12242438fe49ddb3bfc7fe821d1ec5385677b821d1ebd2cfe70a8b3e9dd7370c7cb4ee5815e033a770c589041d3b76a4794949caf1c1c8e386249c23533ca4a4aa789662a9a30fc7070c3e0f1a567c589159d379676e8dc89b8752bc708826b1dd536f66e18f231cae36f26e1cde51cae08646e14de59bca086c7b84e57844a087c7704e23a11e09948484dad9b5a4062139c26b04e63b926d6cddb04523c226c7cdad1b1d38567118eed04d638526d6c26b04e236b259fcf991cae098c7a6440f8b0e103c30c4a17942e2cfaa47c821291d53565438a6d0696281aa69d4cf23c5534624283b2a83350644f754cf904252426b0c0891ac15336235847d20f93b26241847b08d23b2256dca1915b5532e7028e5d02de3c12a64c1ef04f5531e2af8f56a98b3a8c75884731d4d530e1128dc09edf158480e4edd9ede3b741118f209edf08a410d8f6ea9831624108510fa21e15842b18fe4a0a75304245847520a553068248477208552fe30e8ddaa97b40442458e84a96f3f947ee84831cf945a68b48dd9296e36ba8b4d4bd22d23b6aa5ec22904363d9aa5dcdd9044e36baa5cd17508ee122c7ed54b7845208746e054b596f62da42128b78a9673d746e4821b1de952c67ff94af84ca3dfaa56c57f295715942d6500d9baa3c0c114900ca953277ca53c4b7169d52965c084b313d94b9e38392e69b1f363c1328d8c9f37098c7cd4cf59b3633d46de4e2384ca388aa51ce69025a3c72a50c4132231527e13891eea8d7195ca354b3f967e28eaa4eceff04e238c2566cacd29392b0e5618a3315a20cfc59b4f89893212fa566d0871f120984784499993322b32a4ecf791fa2099477b549b8e0e1c9aa1ec709239e479259fcb3f067e2b62561d43d06960cd4561543d94220ccc51351c98e0e07348e44acda89a50f23a7c81b0e9d28be077845c94332b3450c8333145d52660e981cb13d9525e0e981cb10d1322e0a584e1191544365aa910d16ad52563848392a9273f746798f02a9231c24312510ba2163a0a886c42516992b2e38391c8945b074c3858517221a1dc250bcacb145a0ccc50b548f8e121882a46c3df0835522e3848621291320848f14acd86960cd45664acb86960cd4565418f84c6063aa01d17f2806458a4ccd44d039607144cc44cb8d32052c27384caa55f03ac32c51318676441c89892aea8af0dac88a46fb8dfa1bec2e2825d28ae022c0de5487832a0c52a42c44107fd520e03b8232a9034364119547f8be650eaa3ec1ef04f151ee84f8c50809b01340f351e789de479a417c82f246551e6220897c92a3072c0e08950a8ef137c51c54759d42407c1618f18a8e7074c28b5471885627baa37c5f70a991b1641186c4a8db0d9c2fd86dea8d703d4230546980b212b2679c56319e5519e0d0851ea713070407d9388a8cb445ca31c1a305e9518613e80152895517e9ff82f6a83350644f6545d86762cda9dcc6fd0df603b49dc545b849602424b0c16112c110f60ee80b1087a034aa2cc709071d515e046944aa8ab07c40789092a8a701fc07b54519cde0b1c78a544f8c9a0aba74ec2c51d3943de01790f6a89b074c0e381cd1321512e2e2825ca89313842758b76a88f13945b054458b0e0f2a9c3c1a3270d510e51f84e116c52c9e08b8115164d5106103883ea7b74f949ed4a3186620d1c1a48a3081ab068c06a543f84fa0a0c1af825ca87b278c0e08a3aa87707bc13e5439868e292aa1bcb5d16ca3b5451d4a23868e0d2451154298dfa1bc437d9428a86b0cb41b85433881a0ff2910c6fd0df60a441499220a1bf1bf437d941b27ae437aa18c00b001a02f218dc0f106360aaa02cc059079d50be22180d0a85b171412c542b811a)) (q (ReplayFast.packedGroup 6 0x1c3c1e08bd70972316a228c3c10f4a1efc21643c399aa020420a861d0aa6000c28184fd197e10b43e087d7078611ec22887af87722f8425c8c6a88a31f241e144158aa618f43de879918c502063d7842307f202043d78cd50aa61f1c3e883ad0f2e1c3c1e08ca719aa2fd42a9955701862f3c2a983ad0f2e1f142288cb9177a10523e8c7af1941105602a84ff09f6140427e84992692368429e83df082a2ec423180ef001e554a3e3cca10aa6140c27e84850916303c61f803707621e5c3cc870f0f7a0f043e3842f1a7200fc02a90e08f9311ec6944081997e1ebc66a8553010232823d7c0030fa233441f987af1816353403a87ad0f7a2f0c1dc8bdc8f5f000c66a87af0faa1eec3d18bd900ea303c24487c897b3353c244931d18611f5600187af077233543e384890f922f0c5e247c9a63a2faa3e3cc0f17862f823d7c00319aa0ee43ea84510f8e1f243de87af17ea2f0c03a8bd88fab2fd41dc8501180201d46a48bd917861eec387932b0faa34d2600c3b90f621eb43f187bd17862f841dc84ff09fa13cc0b78bc5a63a2f125e1c50309fa2f0a3eac49916e91f4666883f30006335428184fd0fa211ec6078d4f00ea1eb43de842f01860ee45f047d18006140c27e83c30fa21f543d187bf085e2fd403a80c307722f625f2c5bf0a992f0e061842e8f8700dc03a87ab07610ed660383b518022f0c29e9349181512e6114861d0a0613f421687c3100a16721dbc50309fa0f5c21687bd0f59000e00184b9076d2e26281850109fa2e6c305863296e319cc34444b98ad215b45b884230c76187425c4b718ada334225cc50309fe13f45b88b8d19ba2e221e1c50109fa12e21dbc00319aa15a46378c11006a15b46c382710a0613fc28084fd076e319c0b48d830d7a13d43ee87e50e1e1cb43ae809d194a026c5e4800517ca02fc10b83c329ce34f2633c4231822361c28184ff1b060fec2788d7318ce29041ef8a4498cf05bc8568c4097e316cc8f740038006328238acbf10781011e28184fd0c3a13c42168d1f0f761f0438787e3078207d4689848908f630ac9938d228007335400180468c7b140c27e954c800714d42a7850309fe020463187970e1e1e8c1e0871500ea0f64001863d18960b5c1da4b7f89fe14045bf4c638ece0eb42428c6a8e2b329c2a78081195a32fc60f8c672a461c546314c67807a18f465c4c1f89fe140424c8c1307be2dfa609c5030a022daa38ac4510e2a2fa63ce83ac8103140427e847f075a1f4c25c40758a0613fcaa8404799aa011c665856500ea02021dacc0717d630049938c0a8103153c3f98be9178e00f489640758f3a1f8c03a8be917c212140fa40758f2e1c3c29a854f0a061404018863d00ea11fc242848b1af635bc61f93272a8e34e203ac79d0fc633440fa8cc4808f335403a854f0a061404040804700aa0ed41d687970f3a1c3c3f183c303ea34e21dac08100aa011c03a85030a02121460987970e1e0f0c1da8c5a98271d9c635408198ce4a7c0408c4a83eb13fc27e955481030b5c60f407598ce153c638803d0c7a1d9c3cb87a10f461d743878ced0aca35d469f807505ae310a03ac5390a6e140c27f803f01d6009c04083d91aaa023c6098c8d03ea085c03a4d3f8a0614040238055078634fa676cc7105ae31042a7803d0c7a35cc01f87670f3a1f8c27f84fd1b0612142798169215918f6239863c98e331c46374c67817e14d4281850109fa46d423f848b08e633b4aa2842f0f761ef43878799225a00041e18c5b1836318c9938c6699db02fc2a7850309fa33b4a8e83b0a36b02fc2a795568c7b0ecc8da845189fe140431e845099db00f46768c718aca31c2aabc50309fa10bc3cd83ac99db00dc60844f189fe140431e846f09e233b422844f189fe13f435e846f09e1554e0ee8076876b00f427f84fd2aa60ed43ce87e31a72555635e84f0aaa7121469c43d78a0613fc2d883d68783140c28083c0aaa302141ec554f82de13caaa6c61d0859552e387932aaa93140c27e8b6eaa8f012c1e155458a0613f43b3951d8f3610ba0a6c50309fa5472043c7cb010e090c0a6870caa8716c41ee554189da0d3c908553f8e0e0f1a2d3c0a90b4d474e0e991d2aa7b19843318ce2aa770e1433a86fe8bdf199c37a81ff03ee0a722f1c5e30bdd54e630694d8aa63017ca9855378b4a167c2a655358ce61a2aa99c60b0a3e069420f508ba1160852a98c58f079d54be4c0806b13e1547e33d84aaa54f0c84953410d8c1a0434a8f8298aa5b491c156552b940e01ac4c95529802a02cc109810c8c9f194c32786feaa4f19dc37f8653095954962378f2eaa471214a90c4731e89547e059825aaa3b1d9c3cd842caa3716141095131854644c23cdc7bf0f3554662208638aa2f192432386fe82f3070c1ab809502f15456353832ca37b073c1a6839099fb02a48de4cfb99fa33ec0de55138ce219bc2a6546f8bce51ba8cbd1970cde198434555118c0210a431251e1839e47828dcc1cf014e1c2430084292371543e0e7806b23c34784063473f8e7e5252a86c4230c71542e38381d10856145aa84c1d50309541e3308688a02319cc2554f9ba022405c23c8fe49ecf3e6c7b3822704423b6aa82c5bf07d9540e1e594452a03162c37f54ff8a660fb2a78d30d29e153f61fd80e107f153ee7de94f99f821af47e154f7886a) (ReplayFast.packedGroup 6 0x46ce2c58673268d44b62e4832104b9438602a92dca16b182ca5c50618b7616f437f433d867a47ea829c56b209f192c3324f43859e0b248304f318bf217a42a64aefa28a15342e0829a93374e74080899a955b16ec2e091de905f1c0c276882e92d325a45778b0695432a842138aac9cd33cc47a184751cd13e2632584609d531bd43474de98cc2198c2a64d8783ba034a6c2c3e10b990f4e2c5867307a535d633984a89a7b170469e4d7384ee4aea670c54319c1355601d83b09a9300dc2aa857b1a6d34fe37a86389a7b20d412b808b053934d66b090bb01ad349e70c816f1cd9348e84f90dc9a3f40047fc847f1fb13466057829c905720ac784826d1c7533b6536896300d626da33fc67f277932167d682c31d191db63b68c8499c3092441d4cd98af6349a66bc049043e4d32668c40b2a61332e2d29512997f084c8aa8057053532e620083c4995b080414e4405814e07141bc8503292a4ad43c8941f0f1e206c3c887b90e6a1c240e795110c02029c2a88405018a16c404a80930bb642dcaa140c9839e0d2c04a80c8994f0c04708426984d2176c85a8de8994b51ec86e4c8d8a66150c3324c71801a480a637c48525bd2fc65f88f0c98d70d9c1cb4c678546407a631c509249531760578c5b83aa4cf2613c07f1e99304e21494d2982302bc66f4c0fa17a0422605d2b706521aac332437d86fa04543a64c07814e53a2600c1cf17d7029c8e18ccc97cb0cd48f28149257d2f863058bdd886e18e25ecc36707292f5e1638f0a978f3b848aa8638978b14c429e866497870954045942a8437086410d8dc8977b530c7ae4bb58cea1a3a393c6030e0e542c2158726973f1c1ca85842b24852e6e82994c4973314ec2a182b102412e26a358c5096ff04f459ac1cb24d929762d5863a93f3168c2d4854c812f49dc04b493187f254141ff45b98aaa531a04dc0370b72026a491d045209e11d475447dfa1564d2c9cf47d78cea0bca3ead17d0c69100e2ae840317911f4613b933e8f8f072c0e7894e8f8351bc36d47bf85fe07e47ae47afa95a37d40b88e2a8e1b07a4041870c8f5b155c1148bab247e2f423d2d34b017654c23a3c4e525051bae0d191168c7b19cc252460f870e185437f4455a2fa18e20b1c4bd1731000e00187a502c50fae2c183ca82c7108c28d800282bf058c0af43d78972020426c4003800655220ccc1dd0a41053691483908007053400187ae832712e42a683eb09b1053600184ff19ba2dda023c6490c963a6a001c3d7008e140427e89f9008e0f5c27f84fd0a022ec4001814d14ba03fc0c98bb72142320422a41938d6a14041eb84fd008e000c07f814d14ba13fc5d881930cca192491241938006140427e84230ade15ac2b38b89176a064c6978c43190235d42368d8483271874665414d8a0213f407e81690cb61bac0cc81930dce01fc22a814d176d115628084fd126224cc27f8bb109f61a94a9e953b166a0bf461343d799ba0f5a1fbc583268d0f5e5bf80478846011c0d283d7077612f429043d787ae108c1ef841907920e940238cdd037213ec001951709fa19cc37f86ad076a0fdc2b589110a9910b688b837087af011c0d981ad0006196c375819903261b9c27e86f50de2105c25584bd13da48948f88a47171e05361aa83d6808f053421187c9029a011c216849908261efa216c42329190f5e277874723cd0ed62b790b1002215320a6c42d008f011c211851b077502061d3856b17c9011e21187c9008e0f7c04040478006108c1da864b0dea4f943078613008e1532040c0030ade159c22a814d1a320204696414d8c7a0f5c6a98c5d0c3a053231ec7a30f2e1eb43de863d0ece31ba22ac0030ad633421dac6f50f8e12a420987d0808f13f466e89108007108c023851b0005057e0af80268007140c27e8b6f0f82011c00184fd08460ed41d487d508aa244467187d7079212e42a683eb25111f5e6718419083e0fac0d9951f0a991f5628084fd17010ed63e083df08460ed43e047d1835606cc66b84da8f930f7c3b247c7894e12940d986f5083d1f061dd80470867108c28d40478f4a13fc27e8b87008e10cc21187bb0f4a3e243e047c58d4a136a3e0c04708661efe21183b48f77106420d86f125010ed626984d50de246ca023c50309fa1e9466a87bb008e0ed21e1c1652429011e3d28433008e000c66a86a509a613640d7850109fa140c5cd845509361a94492892309f60f0c36c8d3b0dfd1eee3d287af89fa2de23d2c4bd16fe10cc2118cd9097a304a278d467239912e635486ad0a9910ce280850308660f7c5b584bd0a0613f421983df16dd0f0e28184fd07862e52228c0b1083d10ce5bf842d89fe13f425e8b868787360c24284891a5a4c7462043bb89fe13f45c343b78dea104c25643b58cba2e7a0fac011004604120f2c00d03c9020630e83b6808f011c0fa808119aa154c00187ae83eb020430e8cd50aa6000c28184fd076a12e421687c10fc607d424490b10086306a1dac00319aa0ed424483b917890ed666a80810c3a1af4278845107760f0c257850309fa07d43ef87e30f7a203c2198525017e10545e382d704e20ed220ac0412479011e66a8081082a34a466a8081082a13c468f80470cae33841628c5688a3335404084150c3a140c27e87a508a2344a3d2c0810c3a33542a980030a0613f41dc842d0f76)))) (q (q (q (ReplayFast.packedGroup 6 0x16ac48b4761847223ec00d801325d601da39cc22d0b5914de2108448878713ac3b04105820a218a10dd1cf0721041608292eb060e23ea094c21b177904160828129231e2264185830311f6445c0d183a7119d04a618382b2820b04142a4802502520acc18088cf040214da094c545020a0e941d488bd0786314409488e3109e231448588530392029428081170e361ce409c885181fe2422099cd8f19e904a6462885103ee04a409983a507520f0c6288105117a238c427890b014a140442a891710a6067c3bd8cfd10d6240a42ac0a50c060a343bd819f10a7054c0a4892e90a30f0c0828549004a14de15888d687870bf446740d5888a0352082c30711f604141ca43a78cea0bd2082c8fb2132041444083a9074e0f0c1d282b311f647ec84c810506b214dc628892900260094081832f038203ec97588530296214443988c9117621541bf80a5012a1c6c3a0817490a7214c45980951be921460e0814b09ce4a943a093bd118e214448f871a90ef1c0c289453785fa2342082c025002604148fd83a9074e0f0c2a48537074a199443b8c5101fe23744468885110619742258eca91bb009400981050a9214dc33283a91daa24fc673893490ef0bf42a48025055e47ec29b86650026041446e88770cba03f474f82b71ce147ee8d388fa923f028448f51a786ba0e5238ec0310e39231e1bc837f118d460e37786dca17f42fc5e84fa788561892645c0fb191531fe63f94729f0707348d34f75909e109c21589031d9f21ac48b493ba8f6108c2129405127522f61bd837f117931ae0ea8ee483bf077c6354847838207244234eb59eee3bd41328fc0973f07445cf4cad822e3402609cf771dea098c714494183a24652499c0af195924be487940b10fd24a628084ff125d22261bc837f11110e8e1d183a707f10d0e1a1918290e70e941d48117022a21ca362c6c50fd5151625793e50a89249e235906490cb18046094545895e249c4a08933235a250444185450a7e14dc2a48865004a0e8c00983a91252041407e90891d7230962328eb497c73bd44a2ccf31f611f4e3e983ae92871c24313494190c612cc4844937884a180430f4927921612d443149258cea1a32490c1c5029605da479c6990e0a1b22477d2bd25d923ae7818f8304c638d2474c1b10dfd239601e8563184a2f8a46bc67505e1231e15988c6915b05641924119823210ac889488985662312443d54b0f2d1c7e2b18f0c8e3b1c7c037457d8dde1a32026c57d009907f638e81fc90f73b3c23a907a90e7237462889348f8b0e9c1d487c490df12bca47486b886e0e941d3941e85670acc42cd2eb11f520be25f8c9b09591b2e1d383a911c60f0c48742b3909e23ec8a382b311f5125e30685f326050ace43f82b329ea51bc24b94230be6009400d802100262474455890312260254956449783860acc1d383a307f2108ca7a85cf28de14dc2a285fd246e20bc13b8859073221ac365849690b30e9c1d4929309a606b4378829a892f070c1d283a9124a250c4758503014e1804380837b0292189440f88170f72067c9888ccd021e199c24b942a905f44ec42c882e8d971b2c472892712420d0c8fd482f838609e411d882e90d725144778743128121669fc9292905f216441786cb128a1d0c47746cb8c021b2a417c8e5124e0d0c41748599286530c1aa8fcc8d97395c27684e1127d0ace15994f50bf651ec2a480250d961b5c9c5885910d622cc4378fa7202e0b14782486f89ca22b2435c0951c7a389c1628e0490b30e9c1d4887310de22140f98f051dfa130c78046cba9ea17c41d383a307f251bc89d8448867b180456542b387460e9c1fe833d05664f8400d83a300260e9c1fc86cb0c6201dc11c46cb842e0094009888902061b2a19ec2b307460e9c91b833d29ea0fe42f98423111223bc4a287430732250219ec5fb29e90ace9f083a3074e0cf442c923707fa00942a482b310b217ec47988dd05462234012801310d6040c07d8e7690b3186c10b8549004a14dc0108545002653d42fe82af0206216412d88870d9621ec43b82a31eea389c1318ef2910f004c01281030d9621ca42cc35d27f2458a365c549004a0abc1d186cb012a216407d8e5d19e639f2365ce271c0a0b0c6fa433d8c3614dc2a283a3074e1ad4a5e83a3074e0ea41fe83f90b9e108c1cc94b9067a4a4c26981a1035a1bc41cb827705350cf691b870127c20cf40e18887126e23ac46b8343283a1b2a443c3c70fd6208c36588e906aa47ea19ec88710f622140e8833ca987530c27384ed126d530e44384df110952e6a61888709be52e444254c389ce13b449b94b9a526068488b53e58ce64f92a56c673097a4f92365c3430d9551ee1d383a9196551be30b83a5074e02ec2105467874a0e9c3058420a8b741e48348473210150ae2568932a83f182c20c540b82b64a4a48fc3a5074e0294053891ea77b0e941d48115022e4ef2861c0bb21854ef64688c511251247e48f90c3118d4d3695e9106a69319d437582f2a67b18eca058634a5bb14c429e859f0fa94afe33a82f123320482944c65308b51e963d2829aa50710dca98481da57a2072940c6a508c149de9478d31053949b637f84cf2479492e13b8376a4870dc4141523d8c9e1182914d35707f9466e1af919aa42b0584a2d51e5940e1d0c54251c3884a2a4a8dac4bf0d1d) (ReplayFast.packedGroup 6 0x1ff4787902d0d3a0a1a1d2c7510c0602943c491210516050c0f881ef015245fc08a81171196234c11e84bd113e10cc35c42dfa8fa07c40f780a922fe237c16f88a286830b841a08335067e0e921a0c1f103de02a48bf82e111be51f43df42e1a276050a144c27b0bf602a2143c55d21c5050e0a180a90bf653240a1c14303e207bc054917f0ea207b417088a110e222d40a481c70cce21cc7af831105120a1c151889f06822194451466783e207bc054917f10a50d0627e875106fe07c40f6870b0ee21e443c4819f0cce1fda170c1f103de02a48bf88530e75050e0a1947d10e207bc7bc8e1d02e63e120a1c25f03e207bc054917f10a6050a16fc33f0e75050e0f78f78815302a439d82e0815302a4170825f072a07c40f7834d06ae0d04456887c81530b841ca81f103de24040548333069623c4456888a81530b843a88395120207c40f78875047a23c4054832510d6056449e814311b6222c27f81c505f20b7c3c8838a90eb07c40f681ef1eb63e347c782dd10a2236a3e2c4e725491ae63c7881b03de2f54a48438d86620e3216fc75106fe07c40f681ef05f2407c7b68f8f05be0a1c0cf42e38f1244843c8837f014a073c41482e3033d0e3617c8c6685c31f14a3e88b90e0a0e343a8837f03e207b44ce859310ae072c46b85ab113e22dc1808603292a3ebc76e8f5d192e3e743c486b905c21fda439c1f11f3d1f161ca83a4871b0e541c683a5a8fa228a1c6d47d10e60e941ca854b0a72151c0f68541117222843e287051ebe327477b8219071a1e443c4887503964f7a42fd49711fe073442f47c58f8a228a43ac75106fe07c40f681ef1ebe3de47cf81f905120a1c187889f2622067c333c667284121b63c887b924910e961d2889d10d6236c0f881ef064a0564445875103f20e5448081ed068e3d7a1d2c1f103de0c940ac8395074a21b41a4887c90df00dc99b486d8ea20e540f881ef064a05641d2886d10d621bc0fc80a9069e23f427381ed1ec921be466834f10e921b6448834f10d90e961ca875110de0e940fc8873a8fa223a437c1f103de0c940ac83270d2621ac05488cd113e235443a81c509ce21ba1d2c1ed1dbe07c47b581ef064a0564193869301520e54a3e83a490df2f5491643a59146223c458887105fe139c16283a490d707c40f681ef064e0c9437793c690cb07c40f682ef03460e5a431c1d724b1216629c85410b59214e42988a106a221e2429c339067621c2428c1f103da235a3fcc31105be0b843fc484faa2a0db2426c66705ed212e38291bc908f029c8f048459e223c6c15c8e6490732134425833510891f9e0e984251cad1f1619b88a08f7f1efc438833511411efe199834b10f10d0645189010682237a3d7c1cf10c91de619b94f28ec30c2ca87475191821cfe0f681ef131a436c00c81ed002201dc39f874b8a7207b42a0822f0b591d262a585390a8e1504a08473fa2d208cc44a473b83de4b2209ec0fb00d604f2363d11d0f160e2a0b2c7010baa1b1a054c16501511b3e0ec81848d9b1b3c37186cc8d971614116916e8933126493d4605896a32b22a4c6830dfd151631695168a7f2e3c52384e7170d125e2b185551e0d11a63388590887f3adc41c886f10f50ea60d281ad03090e96382914307190e8e00986ab0d5e54da159c47f08d2419209dc47b08f21194833411b89ca13bc2758bba820b1ebc8c340d5838e07140e18972815307c40f786b1065902861a4834714b5009609681311ba9008638492a88037072c39f8d0080270e8c00d94ad0042502c0098025021204141d4890b10c6242448780ff08963a9a010c44310fe004c0128109295a04142a283a91216218c4848117108e03ec673813b121e1b2c39d947b10a60cec88e91e71239006e489801b00c2008438384230a8a02843b0884f0566542c0e888c50fd2444c3018727014a448444c859324b60a3200dc0a1020a006c00980771b91028642c84230ec1008643189170042035400d853f042a046c2d58013014223ec97594828143035446781150a8a072c050891d06921c1442885968143072c76789030a0603544678115122e008446280a10a920094157843f10fe4adc1d2833111c5028605080a928ce240a21fc889020a151407d87490286052c3e2890e874b035446788890a92009415783a9256e4284471890f02a61d2c94d40218236245c0828545004a006c0108013056654e421183a511564f0c43543a5922e125c08dc9170f7e22643a8801b01aa14fc1098873020a0e94467884f087e461448188c5015218140fc828d0ef244843bf878902361f9c48594ad122521ce00d853f0426004c15988cf118a07e403d8dc08f7f004c00d80bf00f21d440828dc88ec304142a284468ea303543a8891725d623ec00d853f0426461444c88cf0f7e2312223c70b18fd035648b844701aa45c40828dc90ea3213c44c806b10c50356223876110e60e9421f801b002601ec06a83a7231e18348e580af020a1514012801b0042004c455890312265264984920b10fe238c9e68335123a46343a884e112750356009801b00f60352439c447020a4a3444c44478ec219d41d283a918a2245c2d58873236a111c1d14873909e04142a281cf10e61c2c88487910fe23dd428b4873874621ae220891290ab16ac11c476191f60acc3b0918f0dd71bac1d347618ec2)) (q (ReplayFast.packedGroup 6 0x1f6c3c6873d0c0a27da1c7c98906d60cbc1b48ad50a122bc428289bb137a1c2c1b18ac70d3e074c1c78ab9036e1bdc17982a12582441a4decaf506d62eba4ddc4df18f126260d481b1030d112e28285090a0e2bf4580844b15e9261e28285090a0e2edc5dd844b175d24ae285892b09ba137c5cb8427130d24ae283850b1312109c4954989930613a44c447538a0e142c9b38b92871f19b417c82a3290e0e3a226c753089a4d8463b8c7304d6311a226c44d04e226ea3a9cc1517da302413284c30ea526ee62f84c318c926360d481b1030a2fdc07c800692c3045c7c149438c0224fe0e994d2927b118432586a10db91b2632e84ef0d9124eea2882d71d3924e62f085ed0a9924d62f285f5115524be213842917592386118807c91a34cac11590be894f234408f84a6909b2134470492d812a4aaa494c725266d247e339868c923b045c2cb47c582961f1242bcfc300f33bd41628f9c8033247444a801903da004403c88510252215c77a491d803207b40088077045d245e76690891d7103160e880c492271c1c313490f9b5e4a8c6e3490d97ce42dc9a2490b9d1a39dc1628e5c82f344740bc49098882146a481c1af034e0612480c56b281d23fe0ad950891fb159c33248fb8aca17f2478c9bb137a26fc2598afc80bb017469548ed812a483a474c87d0309239e0ea88e591620612471c08f0b96096246fc0b9004d23760cd813e91b7137c54b48d9a6961074a9848d5885607448d748d388524eaa468c4a5215619dc15748cfa6f218d2466cca52a624e7a465c0ff060e12cc08b93c1071523262d59260918f0dac0c447a780864c82026c7a700991ce62c281ed0ace4344a8b859d8b9215322cdc5850e71148e2ce85230b3523162c395008027004c57748c1802637a245ec0131e6122ee00992dc9173004c66548b78026338245ac01313f10ed600983b487af004c1eb47c180261f020c9c013032512e600984b88fab004c3ea415f8026057a22ac01308a922ce00993069163004c92e45a180261682457c01329b522b600991969157004ca8948a38026485a450c0132a79227e00995368bc7004c2f1489d8026258244cc01324bd223e0099454911b004c671488b802634ea444c013250d221600992f29107004c97f48818026451243fc013259921f6009926e90f7004c8be483b802620ea399c0130e6521e6009912a8317004c0c548758026446a439c013218d21c600990a290d7004c85248658026424a013c013004d1536009854c8a4b1af4292486197ae3bca42ec21703da533c8b4485b86be040a42bc2fb0612216a429c6f10c7121363a888f7122247744864849835e23a2177c1ed05dd0b8625b82e08ef31c143bc43c3838e0f0a159c47b0565210e23688e4907f180c4a14839885230023fec037075d0a269108288850f152c14347f9a43a02a211fc54b047d1c7e01e871e8f8f1c2ca3947bf9a1631223c9c55f18dd16e62b185b88f0b074c3e34777839e525221dc43b2a651d2633795068e771c2c55746e5800630da35cc00319691a760018d1c8cff000c5ed46678006359229cc0031ac5120e0018c608867000c6b343a58006351a1a0c0031ab50c460018d5e861f004c14287512321036e23880da85c7071c8c042e18382469216fc1c123cd0a262e290de850f19e4a20427586aa500211fc679107d08f624194cc83f717c4a4241e3838a5052085c1291db63bd410f8dae815302a408585f1222a14e400f85470022078c1f6843721620ffa0f1c10b015217c411e410b83c607ec0858275050e51f4428823f1146227c14488b50ee21e243c092f902b64a6c4584289a39609d2143d12f04eb042c054913504e9054e0a9877684eb07bc14481fb10e608fc0f1875106fe07c40f681ef109222dc45180a50c06073c38491e31ef23d7c64e8789061e0c4438d87f90fee043c426889e847f078c0fd875103de49320fdd47d03f61d2211ec539002242c41fe41fb83c61d4411e81ef03f609b470e41fb83de3b8a0efc0b10ec9050e70e82611c09042e0a1810b28fa1cec438414383e207bc054917f021621e40a188530662077c43e410ba8fa042c0f881ef015245fc17081fb109220e439d41fba396050a085c14322760d040f881ef015245fca3e81fb28fa042c16f834104ea052c27f8751038602941bf823f0e36067c42887890ef61e1444f94f30716441c37282dd105108fe0f881ed047e227c33f88af022e215a11fc11510ad042e08582df068251f4054823f04ea22c42f8911484eb070c3a880a503de02541398274847f02a40f881ef22fe07ee39d88a083c707c40f780a922fe2382085c85105be0d04054814303e207bc8bf80230022078c2e781fb047e23b446c892d02160a8c0808e8e847f1d4430192070846152c011851b0a3e12f40d0890d22c2041a0fdc1e30b9e1d4416f8341038602940a1837f09fe052c0fd860323c6481c3c88423033e146c25e8b2710c107ee1a080a90bf61cec45b41e385be02a488a81e3047e24e20f1c2df03f605241a08c9d03c508fe0fd8149038613fc0f188d9226224b20fdc0a9222a07c40f7917f11da239c27f814b03c7070c1a0875123c61e44052837f033e0e943a8860303860d048f18789224220a4052828b0f261c240f881ef015245fc35a837f03c6217442d8843047a08fc17181fb0ff2) (ReplayFast.packedGroup 6 0x1c2a44a51800e54b2527c00720c128be003926c9417001c91e4a01800e303a4fec0071785183e003860e93f7001c51749f9800e549a4dec0071a0d193e003864e9377001ca8b49ab800e540a4c6c00721152626003953a930f001c6874985800e40ca4c1c00721e5250e0039246925f001c961492b800e4b4a077c00701dd21f6003887c923b001c8994841800e2102416c007105921e6003916a90e7001c43c484b800e434240bc00721a91f6e00391048bb3001c2ec47b7800e21ca3bec00721951d4e00390bc8dff001c37f41bd800e06f2363cd252975078e0e283470d8e078a258c4b10ea62a9425a8aa28ea712dc55344b1935226ac25889ac8def22ac34646f3883a49aa376c00703da1b442f2916b0a991a7e25e8b708cdb143c7cb83ac8c0b170413b825711c647a2003c007198d16de029822d23f1142e1a791d28a1310ac54f45078a7a14d42d64505a94a13ee25884b713d5131e5a884b513bd1316025870c892b178431b449384e233ca226c56b0321112e233921e881309945f3438f850609f4126837087170e2c184830513bd0e2e4d28307150d06ee01f8102836f16142d641a989be282a0c8c5c10dae09dc2fe416b8b66438a003c5070a0a05ac00381a9222e471c0c88307193106460b58007263d05ae0c8816b0ade06dc2388c2082d705ac0dbc1911b8a001c0db8d21090e01fc61d41b7832237142b781b7263a30ea0dbc1911b8a4d545ce4191836e1bcc28485070a161b640c8950507e6007422e81bb071635e42368d32871711bc30241bb8de606dc36c819107e2142c1ea85cf0be206ec28281a90a0e0e2c5d38b93175206c406989828717001c37981b70db217c42fd819107aa142c1f8838b037614140d484e1172a2bd4204892f071d10260dd85050352301404a838f81a626121c5c5cf037614140d4850b14ae293452c81b101a625520dbc007036e0e3c9b141b78a0a141c08d81b709ba138c53241b78a0e141408d8a6109d2297a0c8c0070a0a141c0db81910716102408d84eb0be22ee2204c50714890e2e26e84e309ca29942f88a62832306dc2828507032213942758b86832306dc0c880070a0a0e2c2128a4687171414283850b14a21374527419188960e2c792840909120642204cc451ad6121c204444b88de11b46b5840987ea34ca1c5cd791aba12141fa8d20836f173c00386f30a0a141c285838f26c61b742f8832f0716102452b8a4d14aa296426384c9084a180449f91c706ba28ac1bd850b149a18042828a57084a1c1c2848a53036e13ec37b862524aa205c3368781144a4a1418a4409800e0e3c9b185f10b9e141c63c84e1038e1d4c5d487070a0e14245d08409103e1fc428b84b513e51026283850b172618043838624871f001c2828507071e365452b438f8a0a141c27684e7174d0e2e0038c030a0a0e2c52b816f00fe30ca1c5c5072892001c52141b18c02109438391d121823e9a003c1a90362001c0c24369a69a0e2a0c8cc4508de121461d85b71859001e4c6800703221df496b84b126aa33020c8c38f04be001c0c8840906d211342fe86310895113637b8c8d26aa1a32225c1bb0352034c4958cb68813388c9b0931d07f90da64c48369071e001c792832f0a0e142c2e785f108122e4c5ad875312862ea2204ccbb189a2fdc261826318f632ba0c8c5650ad20ff49b08e22800f14140038409175e112c5ae870501f226240c8850917460cbc22641918a0a001c0c88b5d089706a488b41918a0a141c0038ba713120e3c7928409175e1a642848ba30a162e5419781bb09f61c140c88bad1976131424a844b18b62612225c379014e212c0e78bfe83230de427d8601032110262848505000e2e8c2838ba70a162e54792898901f20e3c19786f309f60d8c1b48b4b16ba0dec34f844b0db217c45d686010e121f6c0c8ccbb0986124424987f70dda1e243db8391032210223edc5090a0a2e8c226c7db13e9112e36b844c800f3c944c480f908960d8c3be8007181211bc48e8bfc8efb3c944c4838f0efa1194237846d130e4d043438d32930f30346c086d71afe09c4634477d9e4a26241c78c09130e35b423d8d790dae1df46bb49879e4a26f2225cf2501f2112c4c38c09000e33e44dd8f2511fa319432682b719d126f634389bba68235e4302c4851a41112e792898901f21974302835b08963c9448e89bb1af211b49a08d3293773c945e0868718d20adc674846519d5247607c800717da305c15b8bc117f11816283850509c62d844dd865d1e4a03e4225c1bb036e06a40d88cf917fa340c23280070d0e33ea1c7c38f035206c40c2438f8c0a26242828f25071e0dac1b4844b15b233e418389be871f3c944c4838f123a138c30285051612261c1b28cf90a0a2d941838a00923b18141c78989065e14140d481b10a0e2c041b2836b030a2d8448e89bb860e27ea48ec5070a0a2eec3828f25123a119467c491d81f2141c2828509176227ec3edc1cb123918161c789890a0e13a426e87db0c0a26ec582836516c526ee1b5836915ad1f6e284850717660dac57d4605871e13744c4860506d6141c5724605871e12c426e84e913120cbc283860527260c1c4fe46058376108c8a5892a871f0e3c2838b76871f26241978505035206c44dd89bd071e2be41b2818516be181418389f68c0b2d7c2848ba501f2))) (q (q (ReplayFast.packedGroup 6 0x2fba692c44523522ee42f085f104be4f5c6924f5b9a7e1a3a4f9c9f313ea137c4fb4a7f9a7e11542b5868a935b26b4546830114fd29f6545830114f93d1e27584e9141d1b1e36392e49e8327e4a8f854c90873ec47da8fbd1f3a3ee44218ef49e7b38f478582631f153a3e5dc86311d1e034279dc8ab174d3cc677f8f6304323eda747d2eb177217843188c03244618ac2b2828904be4b6477594cf11563a3c0ea88e89e4b0e0c0de4f1f9c5a3be41318f7a9e2317c45dcc445177218ea10ec03d0af60872787d31b0d15087610e8c649de32bfc8ab4ee7870a153467a894302412ee6222828904be034471185a521ea4b645dc4edf950e28b454c4edd950e111c54c4ed5a3162a1a704c22b044a382470c826b1de126ae63c95351355333e5f98ccf04e23122757d00f04de3c0a144d3fd05121e0c2d58071015208c422294d92a724ffc9bc94290fae15ac326845482874b240a1826d04ce3b8a442c25f267e3b523fccfaf1c5209b477a478390563bdc71582711fa10a269fe82890f064bac2d5825f00e6111442994d90c1216ec9ec85f106de0ddc3fc888518b50a263c192eb04be11149ff94d90512075475747838b561e0a76acc7d25962fca63fc55d1edd2f6e63f8bdb059e3b12767c449097a3b3a4abc1c912ad3b3e1f88519239a27ea765c943113d3ade67a82f29d5f17c49254ea5811a4e3a086c25b021a1614a944e9f8b9a1532738ce71045d3a76046825a910b153490688849d2715946ce4e8f8b3e2e9c43983729a0f0cb43558d069ce316144c641918b82064437b4e65852208ba72fcd191c431bd434646af8d561abc45a4e0d8b06547a0dac6f9036a12aa6f4c6ab065936063778d808d1322ac3444dc5a1b250b26e0c4ed28ed36e636b856b1b3b293c2fe4d95a7e64dba6c7d1990d1619d410a43218b920c826c0c5cd19e91ac635893a09aff19c410a45458ad615143324d798bea179467a4cc1802a33026bbd0dd24f50c8619082569adb193c8b041a7834e06e40674d239a46434a6b5d365079d359e43c898c9acb33d437f4d638dde0c741794b0186de0a945804d5f80ae084a671cf2319c63aba6aec60d050a1d441c38d5b91561bfa6a3c301150534ee43c8212894f43fc2534d378b7a1aac2a64d3398c619ec2a64d2b93e20bf45964d2598b60dda690d535097d34760e689489a1f37bc1ba4d0b91824de2683c6af0a99340e07791608917122c24384892091122e823848b20b933ee2428eaa99f323141e74cf58cfa19e42a64ceb897233a60af84d88b8f171c37f4ce38586409a670c3190cb1332e69e8298998f17042a64cc1803a049a18fc31f1977023441a44c7898e2d524cdd39d133627a265bc6d50dfd1ace32a86b2996b2c7c17e89de9683022c05e4a3d947a0cfc5a046fd8dfa18d2657c8ab0d1532b69bc9302993b07dc10681bd10e2263264cc35315390d361a68c8d86a228ca1a6c34d0696292a642cc85069a0d2c52d4c8596be0d5c51b4c7f97b6399263dc0552a6249da3cdc6f10d0e1b72217c5650b8231ea1d7c50f08f210bc3cd83ae90ff15942e08631045a21fc96c825a989b17ac2a286d1189931ee63b85fc98f31bbc3454c77870e0a442c28c6898e70aa42a64c6f8bfa31a6455887298cf15e4632c5551a6d3186a03888a98bf21e410a4c4d90f21532623c68f0d2215ac4554c4581d2009a61dc4450bda178444f845497af1af43618fd290c32f5c4304c378ade413a619cc3301fe04044a34c33929a03ec4aa40db9de23cf470c8f4701b63d42616c1d5184305640c24c17a6b20ab408e83a6982b21d436c4c0f89722122606c2cd1dfd2f565ea8962981352747ff42d1859a0b447854c0582be135a601c1a70372034a600c3a722bd2ffe25c84d297fb01449ff807697f31bd431b4bf7874e014403b4bed8c9a22d25edc2cd05a23d025eacbd515bd2f5e16b8c8497ab109c5734bc3a5c63f025d9c25f1c462ecc8a64bbda1e2149252fc5c114bd2eee33993e6873b0e741d08fea82f716c40bd44958c0e12525dcd2bb04b250b429d86370b592ede9ae870d8e1a1c925d9d2f526bd2ec64a182ae96c32d845d88e4d04c63e4a5d8c26504e23882424c5c707d91346268884884d316cc1344baf92b6109c5494bad93022dcc2138b8e975312e426c40db8066036a5d3c38307461bfa5d1cf0316c63a125cec189172f04145084b95972a0b3415b8e92972b3a9416190229727381c78f816f1cbd2d9616482b71f3d2d8e16182cd20492d867068f3b04d63b9a5aec4ed09be29125adc16102ba009a5a5c60b28192c9e3888522960b16ac8cf4b01a2da0c9a57ec0b50156112257dc1d512552bc654d895b153211448e14aef896e03fc183870b068e4eba56bc24f02c248d414d4ac78aca535a55cc05b00ae06f2037c04b045601ba557c553215d01be096802d00dd1e9684787a52695047e254811f02112a9e01f877c954b1a9c1ae86dc954743749a84a9f8c1610dc3b2841d27ad21fe2c286cb10fe153433c86fe94cb02340de4a638cea1a2a0c6c1c5060e0632530cf0b203608a46ee4a5f84ee4f3a52bc5650e665382529c4450be60ffa2cec381269226244a1859c80bb01745298135025e397a529cdb30262367202ed4a31b71001e003805c8e73001c39c48c5800e2312474c00711d1151600385448a93) (ReplayFast.packedGroup 6 0x430a181c30316b93fae01e8fea9f1715e477d4bd39f8238a47db8fbf1f662f4c77a4c7b8a7614cc2d647df80aa31ec3ef83cc86573e2c240832a9bc3023c5664ab7a5d601f2181cde1156e0c0c4da50618dfe3464896505d89d613a45254af188462bc2827c1590bd5412602a932ca08f1bd43788659111931ce4718e229643172c1fe4a7b88da41ea4d3c9a714f60c04544499589da265253eca7d18e62c8418189e8a08b15b41dc503b9f6239e423a8fb89f373e6c81d8fdd090a402a81dc47f08f63f7a819c885196e050a550c6032391257629a85fc91a702041fc450992ba2a844ae88d30a1140b6446841ea04f220414e50259c5a00cc73e4feb806e3812394c7e30e513f3e105854c9f97111403e45958aaa16527e3c0d721764d122cac59507653e9e99b809d010a3df27cccef51cf23e3418c8f9785863e72376c5f50dd9258625a896091db0d2c47646c986aa1b227c9c6a12501004e39f8012994f072c6534c618c563182204c55d081122de29988b695f700dc9b648838e7e220a41dc73f1075086610c8c9495af195457d40b381662b5a49cc10d12713e4621491d0863f09dc18f410d821a0062465c1f7119510162148404981705646054ca78c06329a043c1e9010d1f9e30087e68edb09ac3b6409b8aaa026a201c2710805098e72e8e7504c637d27c7d0dd04164f8a7c6cfaf1dea0b4c73c4eaf9d5e3f2a154c2a906513e2e77c8fe304e238b2195ce5d1d1609c46fa415d82ba0caa753cea71d4611ac8214f799cfa3be41618fa0905b111400c882c9d4f119c2408ea69eeb3f9477c82d71cf92f6e5ed93009edf05249524eb794623ada795c2f327de21c275bd30d16b10bbe1778eb69e2309f412e8eef84fa0c641414ecb83e218ac7654ee190f6262274fc6571006427a451d3ef1145385678e921f2089379e125832c9b6b0be418389d29a8f0c045984cfd965227b41808b54915b2304346432b815222b41954cad81e206f25dbce251532474c5434a7d94fa26a2071c0e3176d08661068219189131ce18582ff13ad30ee4c58bc7860e2812591ca07153a0d3c5434b1f97de414c25f853d26de12b2556cb2313c9294e6a389ae903b2e3c5238b55103a294a52ec89d0bd5294e5239233168922b61268c73065121e643584a8905b21ec74f46fd80e6219443580ef095907e65438b0d03f22c7a2f5c08d04b90436a3f810c888b11142f546c581de282a1e3c7030d8a0f1a2f5c0d1021a17ac98b8a528bd7484c08642898ce61a3a0c1c5ab0306267414485eb04610a264ce86fd1059060e31c88790c7504360868183051211142f88a5c905b4bec45d8cad105a23022f5c1f7041a17ac2ef8c4d195d21e63049379115a1b5c054410d888a21e48c2860d21ea54e431c8aad021921e661d88789193033406581bc90f3111443c8db503ee4bac14488c9136e2acc5688adf15d633f489192d490f336d422281f7041a07b45e3863b10a634fc53f88790d1619340904a5d94ba29b26dac183051230ec1188a6c9a6734cc37f4c3b8b5630ea430c0f910c1316e9dc82aa98770a240c18a6c985b2b9c2238ad096031834770468991561a2436886fe95f70c741564af5957208420c1c4450306034242ed0291f5e0b4473d4183842e060c42e8aad0c6e43d47cc81830cea4ffc17a4aad8c62034433a8385149e18ac318859f0b4a4b64a67889f1e76250c41a939923ae0844a2f485d830619d41c28aad105a2bd431a860910ba4de257ac5f1155b11145564ac186ee2bec1b74aad81a218e414481830c7646a442992eb042e4b64a678f99257630ec9fa8b011581217642e88c083074bac0c1828915a1060e2228217021a3d9c1448de1155a060c7dd86870d0a16942cf8c95296620b4a678c690c56328a556c4af25fa36d20c1c2891bc2060c50d83890b2f0ddc7d7410d83da2f1c8eb860d21ea2ab48d4909d1e7604320c1c4450b2e0cbc0ea821718b606b4056818301a1165e6a28389051237846da85972726108c6168c5b06de3c5a2cbc9bf157a2c2457a81cb022a1c1407f8596985b085c62d80ad185a45640684de186160bfc4d84db585123496570941315cd286e1a483471435317662e8d251e5608946f34d25844e08ac6da4c5da0763c641148de0909f213c1bb4bb98c9a21ea5aeca6b133e0c0453348d995a228b457348cb841a21e243fcc2d06dd1ef60e588ca88631bc43194289a7fa3c441448d25225e47da144cbb90be22ee469281430b822214054825f0bda0a24315887f1e7634f2144c25f1a4a050c5dc85c116ba1114911861b1f9e214c1448fc708623f141f991cb1f9a136429f44318af23bdc715803518ca089c3fc42899a4a097c0a18bb90b822d7422282890c3602fc85a95191f9e3f2477b84311f8a0fcc46c8fcd1c2a3892218c767043a1e647af87bd086254c25aecc5d27ae316a29fc53f16ba292c2708b8a9c4b2a7454c84ed140d09b60548187031200fc458415f82be1352133ce1704ce3bba130c26d04c238927b6c1ab012221c204bc037012e1ff2725cf911c96098c7944f6b870a21c401381bd01e20bda0c1d159030534969758d249ecb13b45214275940e269454e827515313a3e4d28a9d14f22a6454a811526d12c8e5488303164534969fe8bb90bda17842f88e8f0512097c69294cf195e0ddc1b781591bde)) (q (ReplayFast.packedGroup 6 0x38240994819a3f2005c5cc47bf8d0221cc4dd88fc85f726c47c7416582ca0bec6928fba85f705944cf8fba82cb05944cb82fb092b0c244db42fb892a05945d180190ace0e2c3df82fb061207cc4e988190b3e33bc25c88af11b520662b387bf281a141c2d6881913de212c2c285d511ae27c43538c16932f2ed44d848db9e0a445c0eb899690331efc2b38681281a16b437f85850b3636f20b2c4950cb6205c65e881900320e2c4ad8a6d134a2a640e882fd14f22ed42b381650b3e33bc4578a9d1932236a677c56710962ee49a448db8d2612e446d91b082cb159c2c9865b281a141c2d68a9b10961614215869311ae059460b86a71539206640b8cbd092a11141c589a5225e0bf453c8bb50cea159ca0685070b5a1bfc2c28cee82cb0d4c2ea81651032188a677c8d7063a305a565c6031595125624a8fbb1a4a12544cfd28d102f269454c84b7152912563488cef1c4215f47938ba30032267c7b588170c62125445c499f8afa1b647c68e21133e420c7cf81f306123d3c7a586bd13e13e7e2be8e2113123e3e4d282fd14f119be33789389f1b38842be868d131219cc25889b186120bec4e942bb85763bca4cfc989133e0c2417d89b0933f267c17e8a669ed731ec2b285fd0b5a160465b4f43815e4f5a793cc25072a0e2a165cf431e4e0b2c7a74f25859e3bda78ecf1d206e0b5482b4eeb81da0ac24dac9b521a930968148fae9463223420c41f9946207e25d0ceeb16b20d54519492796be13b451b432b8cea0caa48bd089122e11f46124917a112249c48b418fa5ea063a4f9c9f3096a2e82195c881065525762a1895c9dd70d24a1c4e9f96b22d5426f8b5289bb13742748b8a814302845a7404d89220132642d2b124890cf6212833c86570cac4394ad5a57a481250acc8515f22b541a78a14974b1b446b24ba1974a137c5d04d81a2be3252656c6751ed52fee25c84d6978f18747454b1f8dea360256dc2b1280e26f253ed21f1cf928f690f8ef481db03b46564a19943228f456d47df8bf609f22cdc56b149e1b442fe432b841611a2191c55717f5046e13e90bf050501ee96c807b007e3bac084407b80f64c6c865407b80f601f486584431dd6046c25f92eb0646166a08dc07d00f63bac21c84432196046c06592eb0656166ea27859a8f4b1a9442483fc8b370e2c7cb432b9dd63f2c1c286750fbe0cac2b3940d1096166c4dd82f111fa1a9c158466d9cfa11b47414323870a04949cf90dd11924d6474f83230f4a314208dc07d00f6432c79286870d06533c97583f1088610e425f866d02361b5c36885fb0bca3e3446083030c1e428a08dceeb289e29f4a67856b20a62fbc58f903b29ca14f49d48d5717fe3d9c4cb811b178d19b62b5890b273e54c47c7866c9e4b432c03e8eeb1e4a513c9758a7d0716448a53eca7d1f2d3c9686583850cea1a3c843884b13761b445f74ba3a5d60e2a078d44f0c9a03c40768f2505590b1e73c8fc3058e3e7239bc7372a21026e169809a86571a44855832b21263e5c5d184b1060a131a74dd0b71cb90cae754909b21563a6c83292e106563bb67a084b09d373eec5e188f097a72bec7bb49b586120c144da47679c460c643c1418f9d360dc204dc2c31f3d01ee04d807b1c62063c7ff8eff21c24c5c7fe85571fd215e43b3924117911d9e03d809b262e01048728eec831f026c1f990bc8137026c03d90bd1c623f6403e80bf226e44bc8798f7f1f6e3bfc2b1818f1e62089c2db8ffc875f155499480372171026e1c58fb700f7026c02090e1262e01f4601922300f60ebc22886f51e1d01ee0ee807a875f0ebc03e93ff2446300c04d8041215e010498b8fcb21ca1d9a1d7c09b0082438498b90bd07e62f4c8728f6681370ebc04d807d1806488c9ff90c722671a1c865c2d121952ade36b839481372adc04d51318bf609f4141836126ad44ae3268664a24f0b3485bc2b91de53e664f480fb1485026e1c5807d27fe488c60180bf217a3ec424b8feb07621e843968f99017e431c04d4f99a25638a204dce791f623efc7148fbd1f3205bc8a6825f013519b689392010a7a1bb45f743af956e01f43368401017e0e2c7dd8fb11f7a3fac1d7466d87fe01f405f90bd1f9606648869419060e19b23b3cf67074e42da336cfbb1f6238a401b8ef50ac61d9c3d0879d0e5a1f8c336912b9eee304c9ae466da6be13047de850f08f219b427986b502d205cc9258faea2473eec7d8911b890239e27cbcef51f2e39e2882d0f10cc943ce471835926ad43c6a0389ba8b8f170c2e350e3a6be09f2431c36510c5316662c89e898e7097c63950258c9a2fba01dd025007600dc6fa42d185a2437e72e90db859e3a3286ad397133d43460ea919aa18f3bac863807c9f1f3e3c6284c0d981a3a02865cef51f860b5c73c50c7a2b2261c0dd4f8d8dae3e32860c9891a7542fe1228370a17b0fec82283f88e931d244408688a17721cc65b80a8a16f4eb44d38425135942d63318872a15f076c03dc91d00f51bee20d8419104a06940d986faa14b3bbc15850a3a576050a84ec61d1e11424e77793589e830c244f4490b870a19d4527486190c2242a314c6291e81423e51a92491439422e80888f09437286c5685067834a10826b2c3851ac90bfe18582ff13b141964c483029cab39540b68ecc94a7294c5564fcf84923f3a5aed1bf229a) (q (ReplayFast.packedGroup 6 0x428e54e91e515314226812934aa107192c3269452a0fb076494e492b92560972837c07f1cf517ae2e085eaa0db07642f5c187229e17aa0eec1dd1dc93f6e7ed8fe508de3f7a835d4e508e253b2832c91729ca400c2368fdca0c707bc102829118d1415e0258579091e0b9a774cee916f90afe15f809b1de5413693d90d326a12cee59d833b146d40ee20d84190172530281bd1651b6214f45d450299e1633cc7f25025a37e54c441d94ef052d02860508eb7064e3dc262dcc5b1ea5408e0fb820c9fa745a41198f8c88cb11947ed4fcba7262d3a7e3d3732a113e7e14c883b052e1bd4378830f01d24aba7ceceff1ffa08a46e84f539e0a33cc7ef4c5b9e0a404c1148dd685ef3d7c084887101d20bda513c95b153610ac54c48df9ea61bfa05ac0b511bd103e527840f0dfd27ee1988a26895338ac254465998b627ec32c4f6d950e2a741a48f8c9ebf003499a4f53919618627a4cb69169e2dec95a89769e7721d436e4f33a532425432a92d094b3296451b89550f5e2932751c6a5251115862dc85610aae41ba6f2c981172210a45b94a7b94f63a8c6f24a7994f2269454d8a87194e29d2159cb7d1486139c5bb413b82760aca6f2d5251e6d29ee7a995211e6504ee09d8a7b090a379253dc13b14f641aa774c4df16ed200e4f48a9500d625da329d18912790c9e6c4946b064d0acea2d82b320da119c83e4327864e0c94329880289ab056c26a453787e214da758c4491261104e1fc841312613a8e242846d1e91390699b809d010a3ba2715c6ef0dea1be46994e1b88562de26f2c46f20c53196462854c95bb2b7431a44db8972136a5dbc0151069109e5238427148129965918bb6925b07444964a1b9f823ec477a84931c5122e67158fc90186372a1e9c4eb0f990f360458a64869b03a44de40e38ce64ed203ccde50bda111400c80e30bc232bc2f88079204a235a03cc07901c60e641a6823722bd0dce1e683d327690d360718c6483f30d3450d40e3845e01e46f281f9073218ac22280190bc222e407141f980f237942cf83990aca18ac22280191a8a17c42f985e11e76332c1b98ee703f1038e2d5915f070a235c1d3811d01c53796a4280788b43168436c4a2f893628ba10ec4bf19f212b203cc079043a4e7c6dac6752369087603c823705f6186c7df8fb11eba087477a4d81802e02f40764cb59b6a32d24c1cadd130533ee369854895bb111400c89098c0e182468545e3879212fa0b2c9c127d62b7203cc079070a235c33a83a7023a038c317862b28ca16ac1c58e4081c7111400c8ba7137901e62d580790702360203cc5ab00f2457c6f285a50b3e059422280191f761a142f186310c5642ec5278ba706de227c12f827701c5178e0b285ab00f2457c720842319f501e62d582fb222e075c03c862b0b4a167c2d581651f761a1485d8e1a80f337942f185ab12123f0c720862f0bb22b5c03c4e41888a43347db94b3175d37962d58165072a457c6f2862b072a16942cf844500323eec7d7868521762e9ca784de58b562424342839522be178c2d2859f088a00647d78de50c5e2e9c43994f09bcb3f047e18faf0d7e37242228fb729ba433436d952f175d178e2cf85ab088a00643438909112a18ac4dd85e29a933f4c7e886bd1f99087e7af821f1b9507e67d781f91eb931966f2861b1a92319267dd4b31db9122e2458ea319f63ac26a4cfb11eba35247df4e1ba96609d2632cc651c89364e0d98f6c98cb364c72080311c3615ec7228c651c813e3e353836c94e729ac5168a72929f070c4a7494783a2071c4a341a989da06a20b2c22f1f1e12bc2f9816481c73ec464a8dc91eba3edc7148f770736193c4a18031009244fc7dc80e31f393e3e257822f1213242465ed2fb0d1d2ee646b915e947b28f47d8490992122ee222dc64f08b53166126854c9773111400c889511762ee462c8cbd0afa38847e34cbd98b216942228019197a21ec32688d705f532f67c78cbd1f3d3f1e4c482fa9f1f316408584b1273e0bea62cc445003222ec44a8f8f17732ee43178fc718b12ee62d28445003222ec87a8bf90c6e45540908bb90d19316622280190afa1a344c488b918b2083a7e3c62f03ee08347cfc5a5088a006445d87be9f1f3eec085881698b3092465f4c17802a3c424d8d0ab13612ef64bb8b79084e2da2282c50518b12ab62ae8bbd1e191f4e00b87d2912b05941cc8c170886225467689b51b91225655681651f1e2ed4348868f0ad60e643638895115617048af8c129f1f2ab47c78631182d3e3e84385650b5a1604a75868d0da222144254c178a360592556c16507320e2c5e14a53834a147217fcaad05fe294a012d13d182e00927c6c95b150e2a4c3d78a9a9e3b17545be4a6791962bd21e5d5310795265e4cb9022871b29ac533838d14d10b2e1658f1c975f2ebc54c4f6ba9aa3b7a792c1ef0f7d30968148c251e4a3f4a7a7c57d0db13c9e37f89850c3100967dd80251d09377e6ef881e9e37130c7e34d699dfe37441128fb68b1733d417a43cba73e0f2c6b4858b05e933be30b8cee9c13030c4ad4cef81760a7a46dc8db1d6932fe2c28cbe99330fa441647d3802a059c55c44bb8fa612ea60bc1350262367a5d1c569036d2e66090915493a717142e4884a832307bc0c849b1a75212aa4cfc1cb292919be338866e932f41341628f1a91b7) (ReplayFast.packedGroup 6 0xbdc2ff86031a32271a22bc44516ad0bde21193cb0bfe180c68c8b0c85a3115c03d822d11ae21440fe80230b52168c03983f1189a331c2e0864d05ee0b4222bc1fd25d6472c67e41fd80f608b42d185a9004607f477a821712890ad642e82b525f2314a0fec07b042e111412f8c131786221406e8fb11eba38a40f78cc70b8224d43308c6908723e3c7e190491f7a0a147d981fd0f2504de222910d088a0c1ca0c402380f608b49ff83a700464dfc97591cb026e1a1c8088cb5082714147dd413780c201ec11691cb0046104c9ff83a70b52168c03992eb088a32d422b9419221a52d407f84db03962ca45c68115026e1cf43c692d528b22e3c1978f3a89b71114a0c80ff221a1c2c25b8b7e88af2f6c934899688274bac2c9885f11ee0ffa011c0b100f616a42d191cb24464ffc60180d303aa152c841913d1c42008c446801d244612fc97784572216136c209513d80f6488c9ff8c030162034c0ea854b004611441fb91590a86115c03f913ca2b3077c1f088b4a107008c2d486812106077c4dd85c71169420e01190831119453e13e8d24a29709f4141824b06e124561bb885c8a9701ec2d485a300e201cc962802703de151c2a5891504fa388ca08491580f601cc03892c5004e02c406981bf25d6164c47bc5cf11ee2454054832f0ea2180ca45514598e60ff28a1cfb11dea3ef47e19141890a487a89ec02301ee250c45a51039fca487c7854f5780fa2252779c56518d12a7e01a8f0c863f185c13b8a9f063e506c52f835d06c60fac13b8a9f0dae3bcc30b8a5f10c13bce13b8a9f0fa207bc761c935196d2a7e2e08a9f01b93b06574896308562b9a759cb69085225da255c3c9095539567d48dc704523bca724cb7b169e2da43d789769c7338146c882291c7127f69c380cf015e27f26fec9a7097d0fae0f283ea943301b48ad8bd0942f4dac5b5433f9432285c19e833e96e3172412c4b6196c237f472a4b619d6639240b7905e90ff21fc1bb4ad595aa516259cc4af16e223c251cc60329a528a62c391e8942728e47ab45878b0e52823d4cec11d850d2e5b091030f5204ca19fca13067e28a41998a34867f0cfc1a58b389a074734a758ba897af127468146c18d822f5c80e46bfa02a1afc80b4f95810a020c7ca490d898624320f3c57b03cd44c68088504909343bc42486d89d4f4e142cc49239d4e248a736c55d293e2f2206dc0db1cd932ee3c18cbb02853b165a7883116f127ee762834713f5448e98b8f0ea17717ec89883fc9f973f2c5bc4b8997124372738ce71047132366468ae0944b13b45124f8f8c3242ea569cb8f145a2d62562c6d91f1e1b82509cad314260cd456250598d4a4f1281ec0a91e750b8e27582e29eaf511c51d4e2b9c5612b2762d45d14653ab664693fb142138fe5368351140d32361a28c8c87d735cc4274233a4f60fac1194cef9d8a03725cad03d206a38fc2498f18908b2e54422429fa4f60a7c67794448b371bbc2cd4e45a0b23ab40b78e4493c7278c54c4f559eb23d542ac8f569eb3155c2a985511eb131fe63f8f090aa23c1a5d8d2f5229a096c35684d293c72a5c2708a068f0b1e145d849738f0a278c0e48972929f07044a749e38f0a2ec44f150f38e06145a6e0cdc1288543964ae8bee892f125c77c85571fc13e1e7c38f06894f42ac2534d1d9d8a050a15ec2bd1ced2ec60e88d1c813739ec04d8ef685570aac5d84c65949e3192870c48508da402286ac17f02050a668e08d5f053142e6475949299ef19f4307499199ee2642839cffd1dfe089c7db502b9bde0dc2813c60d29813ca646088ab0c1d2d06465821482bb00740ae825c9503119c73349ada0ea3fea4d3c109264242e2239d00508e6405a49bc999135a269c54081a9126d0a3e1478b4092c31c1c4b04e8f977e4bc22f3c5e718d13966794902b056e40e2626cd93074d177e2ef8c4c955f08845574e51a18641ca48bc4af122d333e39f9026910b221466748bb8a8222ea45bc73f116d0a4e2e28292988b07c46224cc783de331a48ac019088a245208cc7070231392e8438c689b630bec7474c7783da31da4d5d313135529fe53f863a989b07b46264bed83e22fb264ec1ed19390f5e2b583d68f8302a43e04287850e082445e4969a4622a9406e4967a3d21a941f3883492cb36c429a916482e73f2471881731ff5099e4b4896512ce10a4576426184c2099c7254df7812a38a20b8cea102e605c46fb4dff9bfe396423b8e50a18f0a7466581ad22c509060419337228209026dfcdbb1b7e12146db50bf9162061a85ec5bf11f53a86750903902de38fa85cc0e5095942de6c982f29d8b1704a019230928f07344a3429385264f5a130c2611c9519e629e867902410c3e187888105352efe01b8bbe8c271d9420d861307a13b06762848908de3b02840c29123f140ee20e934b207541e605a888d0ec941de6d58184a0e7106420d805728513b0e762907308ee3b0a83acdd7018638da7c5d0051d0e11dc80b4ec59d8a41d423890769d9b3b34840847720f136c66d8815b206d19de6ee8dd708de374a17bccf505ed047e33b811e9e6f3e2c939483b90760a5c0d68de89e6b06040bf891c8b73003c9cd45618ac216e479b85531e690aae1c182aa90f307948568878a04b4d4405bd1bf204a54c429880b69eeb33cc7ba46fba6ae1bea857c5052925)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x198445a4409915e537a14fc6a721ad0a5683b8188835f0a7c86140bd873e0a540d78ca308120d8c05e91f5235a14640c28d0910c106be0d7840906d60d8c8fa91ad052a4c6c2b784432162006400686870d06055411c86c508ad06be05e8189017a47d48d68519030a056c0ab81af052a0ff46a08cfb1091131636c80d90d461a8445a4295817a240c6a284090dae1b541b1839f052a4edc8fa91ad0a3213142b289850bb216b425e86850b7652bc2218019030a355c2a681ad27021962329cea50309131620491f5088600642fa85e50dae32ba204c0bd03110e7e21a91f4817b47d405e83f123ea02f41f780bd073e47d4204911528ae0d8c8a64409886a4d7a1cfd1ad073e102425e8c8088130e7c8d6850d0d6a102434384968813388c0b48653098a3fac204871e898b388c7168fe31ef63be45f38083006a4ce2204ce2308da3c047198f81200e1314204465382d23f7c80a8f8513fe38da262d25110dd0e7e28686b50db21a943509173073e11ce7ed90e108e50e7e0b4839f09f21f8c3ce880f098a194c7f28fe310663dea329cdeb0f264072262ce3d1c5a157c1d6439f82d23f7c80a8f8515f638da16acfc11c522f4c7d8429587e247d212ac23100f502f605e836b16c217ec05e415584b6095429d85c5070e21ca06ccc790db1035e1e58c50817b4edc8fa91ad0a3203640c38155017a4c5432940bd81ae2b848d691f501b22d841fa80d7017a05a453d86871dfa381477c8497010a3a3a06cc0bd01ae4edc61a86b501b21b4c36a86a30d420ff48b993411ebe3d5412d8efd1e0a3c24780890d1dc503668fa80bd01ae05a426283f50dae3bf47028f0b1e0a3be40428bbf0f25035e06c8c3501ae1b643518f5f04b6388a06bc0d923ea0fd48878169235a47d405e80d901ae05fc16a83f5052a3be216ac5f508861e743f183f50a1a1ad416a84f91e090b5600c87e114f50a567f583b081af47d48d68c350a32035a06cd1f5186a46b428c933107fa1b5c06bccbb030d02f616a801d23ea46b428c84430032003c00b90bf02d230d406c85b9073e1d4c3868b97086a02f406b8e2320661b5c2fa82951f3d1c363778935098b2ca436c40d7a3ea10d422182d5003a005c8d6851902d230d406c85b90032003c85f839f0ea602f414280eb0a1a1ad45cb80b701ad0e7601a9343153d035e1ce872917b63e9c39287cb01ae3f9c7be84c51b9d035e06b870c97b738dc70e8e2f1e3638ca394c035005e3642386ce1d0e1a00d43948fa6972f4a9c14986fe8e1b3e047c284c309e90e7e1c3820d17e6095401a888519562f3463e8fa7073e012438642d5a3ea46b428c816905aa06bc5f98187006a22146618cab010a4cbc04e83fd193e1cb436b87a10f26334a16ad1f50886006461a91ad0a3244d416a933117820ff436b85e5030e3cb45cb8cbb11821f5c876942717b60e3216ad1f50886006421a8d45186a46b428c932f07fa0b542fa93ed02fe3d7c67290ed106a4de437886f5281a318425e822f24fa049c4204bdb842e421c36247e1897a40da38fc7e107650b568fa8443003230d49db91ad0a320ff42f282d51d86061a362c2170cef01ec36342d582d206b40bf8cbb1d3a0b543628fdb007a19dc10b871f0eb61cac7d38e3708da38ca33bc07b19da19da16acbdb042e01ec6768dcb05aa37725edd103243e0b547e24b978da215225b0c6e116534cc41fe49ff93fe21ba540d33713ff49445f349f382862e5a4e5c89900f5271e7628ee916f1270e2b585650d2126e601f93b0932f00fc4a2c07b18da08c21bac375228e0dba48ac239112923be0c48b61142111ae2358481150111ae797846b1cc121a687f92f5254120fe0fb820d03da42d2410c07b1ba919be03d88948c671a2c33786328f9b01fc742454b971a1f345ab454786be480a27dc07b01a111661ac90a288af388c53642f7a7de0bc4326854c85a3171c793401f8a8e007c1f642659be638041328df0843723bc91d41fd84fa2452011d31709f601ec1688851004607f410d827c83fb07f497582d105ee388c56842f780f6008c42882d1043716a42d1807b087211620fec2f705a207f401180cd0196108c03d91cb045a164c222854b107e21a44ff8457043626fc13e828310420cbc3ff89cc907f0c1c0fe4821a5d601c40398247195a33f23ffd489107d152e0fe859300f608b48e5802305a20bdc2a584fb10a2032c0388073019a32b41838423088a27bc41084571392086c9bd8247136d1166038807307fa023c3ff935f10ca303c22c8c049043108c41f86031042207c10d832f0fe20a0c47887c68a97008c21c867300f608b49cf82f705a207f4011842325d6472c2c9937f19fa0c1c4cb827d28760a0c4a2832f0a96208417c89c2932f4bac22293ad0e16108c22b821b1372244c6928dde904320fc4108770928b03340658387048e1bf210dc7091056086a17bd1cb29320bdc8e588f7a5d62d5217bd2eb11ed0b4697582f705a223de0e981cd13bd22b613b80dc90bf24d42f288ac8a9711149d642f785ee13ee0fe84dba5d632d217bc2d10b9e07f4011807b0b524bac2d191cb045a01c40398593273e0bdc183844513de19d446b939f10a20e142e7842308ae4eec30f84af09f60fc46758c4d198e1934710887313e5115e2ff86030c02346421c89ca85ef108c26384572776) (ReplayFast.packedGroup 6 0x3cc25781ef085e1b147b542a9811a346409190fd01e60bfc15485fb06da4fb2154c08d1a3243f4009842301e612bc122908722d23daa127c5c1047208bc2b28c768027023409185fb01e612bc2e7913701a22664009824f251604dc19f836d1f91004e04681230bea13ec0f780d110ca17ec41a9223015e0e1c2e088ab0026418c6678d4b097d004e35383870c2e297c65b82a90025048e091849f84ee0bfc612412385fe048c7829017059e3ef2091c0dd0ada048c8ba8123011a03cc17f81ef049e14fc97a80d109f6219443780f510c1076e8008eff034f0b3c7db412387e2170447d82ff024647a474e8c7909b1048e079853e811b17040d38259002a048ca7588e301ba15b41fc8443011a23ec07982ff03b6232412a8215024a12fa0edc5c104b2023400687e103b6492c15a41a784ee097c09180f305fe17040f785cf225e069c03d84fb270e108c1fa849f0c0a164c2b281b7281a22ac221843902160e9c88085eb126e1632302c2ff18f24de44c482ff01e6048c13b81a709f60fd4302912f22bd1816362912f04be1636591858c8bd72a0c4d78a911562329c53b458da07240d481f91411e31127e2e081a700f64dcc13b82ff04ba003415a41a785fe17042f5858d04ba005400e849f034e4e1c11c822f0b0a10e410a8adb0fad16362f582ff0b8207bc12586050046095452e80730196033464e858d0d1518161c185c103de08e411785650b0a10e469b94af0bb117ae068807105fe034424fc0231b1e0952091c5fb024510762d1823885830b042a68209055d048e2fa85c105fe048c01181ef195d048e91886a711c6170412c933f01e60bfc0f781230dba079424f85650bb21a144c28f8f0872107420d449fa4620bfc35386dd0b824f3c12c8015267e317c552849f02e32ee4163416d82e23a84721816d1d55127e3538c5f0469048e17f8a6311c617040f7856519ea48c43538259002a4f5c99f81230a7a0a947c790dd0872184a091c1ef11162622079c1230bf607542e080f306c620d47af86528247170409180f304ee3a940579309015e0e1ca84892f03aa07bc43e824f222e0dba079c12303aa170496d80af070e07540f79309048e01ec432875301e5048e2e0904f25f209dc09193d72611048e32385c101c2048c83685eb1ae6110c962849e8bd7181494b41238c8e170425f81230bd5191e2e0800d007e4aec868825c8247075400a80ad024624aa2f5c1ef116207542e085eb04ee1f449eb8a012a1117ae0ea85ea85ff191c17f415f83de4bd49ab815e85ff365417f46478c8e27fc5f7464783ee0834323829113752ff603881d504d9191e323864d0a7a0bfc03d81f7041a15ac2e0807100e607bc10a82f317fa10e43db49ff8bf60bfc011844d19dd0bfe17f86d11bbe17040f785fb267e261446042ff889a44bc6ef856b0b8207bc2e780dd285e097c068938726e6069c211843907ea4be445582ff1e4a52ac73287b685ff1a1c45589990cb626142d18585121a1a4c4ff858b15320bfc7a3915f1c290bfe82a83c705fd377e226856b1bbe33bc06e4ddf8bf61b1411c844d225e03442119373285e4be4532c38b14c9333e0578cce99df07bc2b585c10da23ca446088ab267e33bc12c88e3118a259ca35801d289e31448e591b49b2b008c12a4d5f9e5232ba6a4c5bb0c31349e011953104a904fe0578882826f04fc21193ff00f604dc0118673095a285ea988230826f01ec03992eb026e1114a0c94b5264203fc73c413f9a4e1114a0c92eb221a04fc39e878d1a9104fe9758445283244340e58a17022e0184282813e9a93267c8848b8c9a4f1114a0c830725d64432684c1e5188933ae4f694711295336e5aa842b16ad2386470823694bf4a3c2c788248de708f476645b1a1363aa42e644e788164dba20ec417083a297c3799047002a4c920bdc085179205ec2d88271073a139c7364cd799b2456c66b4cd3845604d48ae44038aae187486284029987085c03d4cc189222dd2656c2b71f5932ae06190f698c712f48084aa39a4e3d424f9c18913e5127e9af83f887a315ac02f858f07a2127c1e7935303da293c2a686490c9a318c30b8aa297af192c5eb4c7d83660bcc6af486b90d638aa636c4c32a8531862d585a31e762a22360c4350c2507ae0f58cda8d7f352436086be96672ccc1808b5e88cb31842328fdc98c311b423c900284d3156c13447938c221e4a629d253260a21ca626c6ef0dea1522607d35b04b923260118c0f119130d67828e3704e24052607d02304a9300e5f983b90a62472c64d84bf007e36544d34bf38b724cba3afc2230ebe31d222fc4a708bd2f6e5ed84870902402a5edce8508f23a1a235c46b1cd12f4e23582cd056e3a442338e94972f022c5cb4bbf810a4ce2547d17328d637a2192c1591e660c9220dc4190526106a544c6851d25039e07390d49347111454489a28d133aa4344485b81d2216c94c4a8d896e45ec1e144258c02109449f4a89951e2a3454481cd06792ede66083cc96c3426c75490c0965316ac57dc5f3088a3d5a44fc4450032227a53dd51b176e32fa4ffc4af09623834347490d8d8a16140854903808649a2437c03f2159212639590e89067008c03e480f9572546a3f0c5c127a51f2e9cf934b19491e4e351921a8e4b1b145f1470d8e1a231a38fc88128951c3699894e28cb3)) (q (ReplayFast.packedGroup 6 0x292227bd379194616eca5744c995c22b8c6738ae488bb01fc619897912a6339c4bd43dd820a2b3450843d9841a1bb21dac3df21850b4610682d08667111430b8acf1cca008c11842b38cc6198409f4247840249f412388a284df13b428540b9841a441204bc7831739002600480971bb5002613785f315c217c45be844512ee002452180951b2100266eb8445001237448fa8b79177a143c26f860b1baa2ddc3e483df23e613543dd80b9264a214a137c0091ba22dec6c880d112ee3acc2158b7919ba375c8fa8a43056602542fd8ae0812f002406889770b9e374404b8b79177a10ac8668b7a812f002404b91f514850026004809782d2375c6c8816f00fe367a004c09707ea00246e640979486108c6ed80970886110421a80bd12ee2dec5b48dd716fa27a42ea80a70e021b0c0e48ae1018e3b648538b4f0f1e0e4204bcdd70e9e2de45218423012e137c5be83331bb609bc89a8b4f1b961dc451683630f1212bc5a18781258e4a6c22e8b13164a08ec05b90aa84df09bc6d7433396fa4ae4570409794862ddc04b8b7d09ee25a43f18dcd210a2fa204bd2cf0e9e35445bc8ddb08461ad436186bd1bba025c5bd85d515c2218c6c88b4f178a23f451683b50ce636bc2578dcd07fa124c7b3821719a226c204bcb790846111421b897716d2074489290a70f1e1dc48a38b4e8013290c2e783f11bae36446e780370ffa02143cb87a10f3a025c3d1872d0fc602fc04e800906660f741ec85290802112430d86310b2a3762199cb791b220fc46e780851bae173c21184c109be130c5be8dd3263244d42f8946b08022d3c5bd92b707b62d0c2da8333127d002648389050a1a110427c84f316f627a438084c90222044c004496987ea1c346ed8d911b5e09c4570474f897e14146ea44c99bb62f3c5e583f1088610d46e7897716d2132405381c90e9e544207bc0f709b24dda4b3c3df08412546326887b2605253e10685650d02168c52788c11b391aae9a890d32325106e41288e30835100e201923f17910576054854d04ba1aac0ae49498046034249bcb6908522dea495ce231ffe38c477f8f7f006a1574540475f8af61d7a126ceb703f20cbc13c8245049a52ba442cffd0af23fa237cc55d0aae40622b1c5631e110e16080898a8703097c6e28e2284434c7429a932684332cd468041c1838225444c8420d992a0e141c0915f0442332410c820d03ee0e0e98b822e84430e0c1c2822119224cec37c42218432088499886f98b264c4a110c20d05ba164c10c86f91e1e307410682210b2607dc1c2823713422f3210cc219110a31246798c9e910f16cc736487d809200c42aa857b1d4d21e6325932690ef16145cc486f83da21ec30686791601217e75f816f1c9920de1c39508905b05bc6f646f387fe0ff421b935e847b1bcc11e848908e241ea40cd52b12a51f860258a188fa3111457389b715d22a8455947bf9f5e309477b8b65059a2f0473d47a59b923ec47d98fbf110e44a23cdd03b12e900062bc8bd106462004000939087432ca462341eb874207aa0bdc55d02f506e60dc8b968e3f07bc38f41af817606ba3c2c5691de119ee5b88836838b13a40e244ab8cf612aa0b0c1611bcd1d364b9850d0f09071e0e3894e851f015c1474013888a004a10ecc9b0439028619780a08233074408c47498ace1efa39fc81922a90cae1c2832a8d831594725465380462fda323d3ef216d07d60fa88788c5328bc6b64373a2ae0dca302c6d10f4906d60da86288b3b07bc2ce430f8e7e0c3a09ec30902790afe19782be8bd7159c792458d83de3f3a24fc56b1749117619c920487cb230436c428d8a9a0f94416410f8fd244843fa837f0e9a0a34087925687d711141f58282885f0f2c85543eb802609e21c3c89926e50cfe3478bb51afd0bfe17c896e838b073425b887683870a0c0fc4123808642b2079ccdd152d023604684bd01e502362fa85c103de070c37881231e520232091c1c305261bc409185f5002617042e7825911c600543608acf038a25a436e832f1fa5071605e8013089a01fca40810522d2281a0e1c5f5267e17040f781c324621a9c6ad41c3811a17d42e081ef0da23ca20e0c1c1038607144a4408d8246023215acdff056a3a342388e52856b11bc2448dfa855311bc6d241238552147c0d192670bea02f407985c102461b5c15a831900fe0b1c1778cb4856b453441a800d29f9048e28f81a50bea4cfc2e081ef0f363bcc29e85830b0a261481686a71996048a154d33f01e610d40f780bd0026170415486f50de21a1c149879b11160e64752836d1d9e3382154d33f086a048c0f7842f0b823bcc4c286a7199503ce99f81ef0a3a0694154851b086a03cc091842f2522093e4c2885e82474cfc2e081ef246252bc35389851de503ce154851b07e2259c21a83f50bea14740ec81a3195203cc99f80130b8207bc2e782592462005400e81e50d4e33e4314845d20ca323472440f3a67e17040f787488027004c079849f0b823d0c09190fb1d4a0bfc06781d506da0c6412783eb10c1093e009849f112a127c09185c11e8643ec06781a3049e2b02154c9c301b9048e068937325f20fd417f812300fe0112091d373056903ce17f80230d21004e8e581230026008c17f808d8b8207bc2fa8cae8027048c009824f0119004e09185fb00260aa404690fd0846) (ReplayFast.packedGroup 6 0x40b4533854910ce08d48b48bb902da280c502833128e901be8e58019166a038c007800d0016198497485fb017a0fec82c84350a32059c1b9806f0f262204195854d14ce049c2c88281051e06f2037cb35001e4d64006800b0072097c35a9431060606f42a481272896235ca6088df042e16bc15a806f011239bc15c8f14811302247ca809d15e60b3476b409d81121d543ad872b013a1fec06d87ad009641fc0f5903081b7217c83840899c9a366c3d68e5a80df00e419f803901b6176c40488110f461c8439584310112390431f806f02de175c731406f9cd636ec0378f388113380c30980891c1d10c65518e411c310ad667182b5086215742a88f208863176c40888130e561d747868e411c0d0e0e0b584e52162003c04692e926b20034005931b266217ec8e580190732146c3478bb507de22ac2d88793181e08e45dc8f96867f15748f78f0c86071a8c369924e81b7149c2a880da856b2e4c722855715e61d543ac87a3101a176c82d90511c8e175c825408d811a11040b5851b0d0e093e22085f12396006431c84310c12181c1f2417d9e06403c71a900b02f63fc2046c16b266205f404686d709ca02f412782b50d0e0c0c11a916908ad0c0e7118239013e422428742b5811a05f4127816b26621b5c154ce2304a300944db424fa63605aa0bed1cb02fa08f6020807700fa4c5c029823082fb05ac04686d302fa1524046816b09ca472c2e286d3003248bc0068f2904b105f60b584e5239600641cc851b086a05cc567896f0da6232c05e90b1001615341b6874904a20cfa0b9c22f112902362728173011a1b7c35186a704b60034858408d82d64c6c046417382d613948e58019017a0e640be823d0dbe17941fa851f02864c6c0d18a11045e042c2c5817312b20c0c89f423d82fa05ac27291cb003202f41cc859b0d4e1a9443a8acd142208f403d890d14de29a45358a71066a093a11ec383046105f60b591cb003205f436f88cb0bca23020bec16b0b3605f4021809682fb48bc0b541719f161224741846f1d1905ae27290b1001e05ac0b885fb25d243bc482417182d613940be90b1001e4c5c05e8399158a0fd41f985f1011a147c27881a1127a51ac427416b82d605f498b80bd00fe0e648e582a902e22b141fa83f30f5213c403f823d097a0ad20b8c0bd00fe05f427290b1001e472c00c83990bf64ba46518c1512e605c211ecb65047a3b2474641718b0a168c0b8417d82fa02f40b5807f09ca472c1cc83b9120e1a9c97486dd0db20fd41f9808d0a3e13c40d0884f28d60aa43d4869f00fe0ad2483c9070bf60362483c4e5077205f405e807f07320db4370808d13e5241605e8399130e24f465185fb06d920b69d9823082fb11040be463f9e8a05bc73346139c1e384c6368e1682fb4fdc31c416b82d602f41fa83f30be217ec2e783991d5a147c0d2851b09ca0e648e584bd21623924005861282d718fc36c86e102d62b5c27291cb003230548bb86a3003232bc2d1912302f918fe05e807e82d7472c0b58593073218fc2208435105a085c1c58f48905b2a540b584e5239600642d18c148c7f13948e58019182a16148bb94630a3d05ae36c843107321b8405e86a706da097c27291cb003230542b98693065e328c87786b5038201fc8588b4f148624145a189e916f6241c007830701f625cc746836917ca343449d863f1eb205aa3fdcda9105a366a18ac14906291176883831502922952154c7fb1d1a0aa46d34431888210c21b4cb4f16ee0da45a142b5856a030c22e417d900605f25b2c23d1d9a3a342378ec689cb02f403f856f219512267c5847109124022127c4e51f990836106824e96c308345eb4b35841a313257ac20d1a092b8e1068bb68d1308343444a89841a2a2256fc20d18a52b6e1068c609573083479a43cd841a0f32558c20d16c1203e106880e954f083477949fd841a27f2550c20d1f1d2a461068e70950708346324a77841a2bd22f3c20d0bcd237e10688de8c530834314440f841a103a1a6c20d0699299e1068cfa88b7083422d421d841a087252fc20d14cd1d26106874894bb08346b64a51841a3baa3e9c20d0fa517ae10685ea93a708344e940ed841a03b2527c20d1b39166e106859a8b8f08342e34a2f841a43c250cc20d1b71282e10690609403083476549ff841a32da37ec20d0df91516106854493f3083469946c1841a1b024e1c20d19f126f61068d669377083469d45df841a177a4d8c20d18d126be1068c6e9343083455c4991841a2a9a003c20d000d1ce61068738918b083446248e9841a23a22a4c20d0a9126361068a50931708345274987841a282a4c2c20d140125e610689f892e708344de464f841a193a4b7c20d137525a6106898c928708344c3493f841a2612497c20d12852476106892e81df08340774873841a2472431c20d10e5212e106884a8bb308342ec47b7841a1eda3bec20d0ef91d4e10687528dff083437f41bd841a06f23e4c97715c2025452147bb80d6277a153c445003218ec2d2863710f6181c2cf90f50b562fe4543874f160221dc108864d27c60a9c00590b102123dc45a7474f80f6042a396cba10a7e141482f46ed841a0a4439c45a795be169c55946c3841a501c32745b5841a2b6c00e8d808b2b15745f844f989f22ba2287ce5d1cfe3a243d68d9e8a1706cca3444f9812a))) (q (q (ReplayFast.packedGroup 6 0x34c05584fb01a201cc1d280b12642428449843a583aa034c05580b109f6034403992232a121e9c85082d9216253fc1fd4387895e1a421b9c373171e291c2778b7886e741747b28b7c867f083c03c43338d1619d415743118ace25bc2a643039aee4092113c2272291058e368884a80eb222c2b384250a99000e00183e50d71000e001831102c6121c23a8d7b1ade01d469c83030666360a181c00302c6121c18883bb1af5058e1888163000630fc61e846d187201d461783330606310203acc1f00e90cce001855517ea00dc19983b086070c0c0b183110d0e30f2188c1630622000a03ac16300060cfc03a8311890211e461f407597ea0c4403a87a30f2e1ff40014311867e12bc0b1800317ea13fc27e8d4f18620c440b784f30fc61e5219fc16317ea000c18184ff09fa0cfc6a78c311a9a05bc24384f30fc61e748d086871aa50cfe5fa830300ea1ec43f18387074a1a1c0018bf5067e15540b18d8306e631021d2cbf500ea1e8c3cb816300060e941dd8c410aaa1f0a1ddc68706050e960018303090e0e943438d82874b000c2aa8d54870f058c0018bf51af630f424383728623058c001831118610e0e2b585e5118a15321a0c07b12190c462408d4c82c7058c18183830622000c1d5905307f9058e18183830c9645941a081630622000c1d5850309fa1a941fe856b03ae179405489f9111a2dba1c1c3110682000c1d583031966134c1fe864917dd0d061dd81638d7210d4188800307560c0c28184ff0a020ff41a081d700fe13540b191ac86831ae421a850309fe2db494b807e86231ae41e0843500fe0f042818501235a12f45b541d78c9624020cec59b27e21522001c3110a06140427e8003170210d45b5419382b61b3a001c457068230ac5fa8003070634a2023ca4702022de2001c34106220c0c28184ff09fa000c0c98b8716de2444023815b08160f241eb83fc83270c4422b83a480070c4422b850309fe000c0ec818502b60e1a001c3411a26115c6ab8bf50606000c28184ff033a1b9c27e8b8716de2444023815b15ea06144f6897d034a075c5aa8761032615ac2b38d2f1a5a315c38a8bc88327064c446853b0956108471584cf0a910d0618884570606140c27f850109fa15bc1a083ef08662e1c5b78b811222011c0ad8193111a06141e4906688670d041d2c1d9030a056c28184ff070f10d45b6434197ea0e1c1a0816f19890e1e1f783f50a0630fc6218c3106820f942778c1b0aba0e92188c45717ea1a7437283110a720e0e0b783418a0613fc27e8a41148e3374522431182d22fd4372846b062214e4181931b0cfe0d043ee87e50f461d741c1843309060e1c343866686830c0c27f84fd09ea13cc35a8471068111ae29c846b0cfe4c6c181446b895e35f4372847d09fa04bc4fa4341986e0d0222bcca126620c0a218c555076510962de884a87cb140c27e8b79086a2da21e0c4ff09fa55241ef8b86874b09c4627438784e22eaa1c1c3f300ea0e921b9c4ff09fa553a19fc0750f564b7a199d0e707810c0e66a8c4b059e325a180c4bd123d0ad63eb915e856727c41858b58851f378c6798db285031114101d3ad212233f20ffc92308d62f4c15b8b631d2d05b645a909a800f001c8ab40b3962602cc03d816d01c630448889387084610e4182810b16f254c422384af226105b60598a9482d7175421240b381c61d445898203016605b4057844516f627a44cf878d0efe05ac0f58b25022a17bc57082810c2a18440ff88c105663eba140c44516f6477c68c8013040a3f0441f8f1c83ff2b845bd86150c2228644608f1d1f8107ae100822e82d705ac98d802302da085c2228fbf1f621554570834503d63bd40fb803d16f62c944f483b3245604543cc878d0e221dfc8a4857703fd05b60b3820103d505ae0118f128167080c58980e30ea202cc0b5816d056a059a0b6c94901a211147db8fbf026e46fc0098bc31f82187457b416b815e361c059c4430165059e0b682f913ad02ce05982810712108c0b38fcb095e349471091df00262f0a0b3c423056a059c14784af1c4215f48ef91d500261b640b542b5a7d2080425f8e5e851f28b40b34281815e4c2444c81d5015e06f40ea80af013a355a059c389211a0a0419780b3051e0ace1a2834915f10a3e0ea80af256e4c24076886485030d1c1a28a10849f342c4d84203962602bc3a8824f16260a041018205015e038c1c48751051e008c03982b307d60ad41b842b3804602bc159868b0d22337c64d42b5a41209145ad937904fa37bc45e428f96260a041018201040a02bc07183890ea208e42d488830a860a3c0ee938726e60fac15a83712412091468386171a62388487f8e2b097d0ad663b87de851f02bc2d4888305661bb49b9902b07d50a0658980e307121d4414080af052e09140098d190c2a1bc445b83e524850a0658980af0ea2093e0ea8387013a54220f5c0af1a320ccc14b416d86022c920b5c38902d60c045128b3282d726544fb41679a8e27d2071d2eb169d036e4d089ba813b261401f80ce811b0cec7b74089811205ac343806e8113472c0b5806f011a17ec00c851b08821a040448e4f0dfe1b4c14140898cb2274c13e406f849e0234974816b09ca472c00c80bd07321984998931b21620034007935901c6350c1c18b3500de0fbc2e3851f0342069408383ed1142) (ReplayFast.packedGroup 6 0x1b4c32681f104ce0d8c33a89890d0e171c440887b11be1124451851921b216d41b09169046a1d9c536426782460ff432686d3055e21a400e840d0a91048e326812304ce0ac2091c12304cf003c9174123853e19342b781f104ce223422b812284cf048c32682af063215bc0f88266853f048c32682af063215bc0f8887b04cf04a41f78b1e82471934157856f0da607c4770864d055e0fec044826706c20c642b78dab011607c41f4888d053e041c711812308490fa632682af0da62622133c56f0c9a1b4c0f8826711960bac2a681290fb6223422b83e884cf0d8418c856f0da619340f88433127e231433e859110f6223422b8f671c461ad404482671c623ffc77f88871efd10ce326856f03e2153421983e987d20fea219c1f10c9a1b4c2b78319086615341f485cd111a115e0448448886732642a64427884e254a212c09f04ce3a0220bcdcd243e36ba1f3c567127e16b2108c8cb04210f5e06983a5804a27a21c6ccf31e110d8e44683e11ac90a7e32681f1081a35042b7888c84b742a4a85410f888a006443d40f7850a1d4444040ad801a3442045d2b901ee01ec44a810f01ee4ae404580ad003244d405e825b06c60a7c56e838d08922284533438d95ba01ec363832f095e0064331866114ce228444085092836370c539429f8d0e022a12dc10f053e44d40879115257202f43df8ac902873c141648fbc821f022c36b8f2d031203dc03d856b0da24ae40568019226a22542a48f5f0b7619843438f2907b21b1495d83a5074e050c5e0838c81ef022c07b86d71e2e043c12d86f50536022c07b86d703120f5c12d43e5846208e40298b4087af1bd4368884b19ca08c44c48b4084b7022c330808b01ee1b4437f898b0ad602b400c854d11161624118410f811603dc36b81890ad61b4495c80ad00321704087864d205e331c24f857f0b1233dca40942c821f03dc2e092b9256e3d7c12d40038006043a1e0c00324a90df6001837c8777000c988419f8006067a129c0030e35062e00187f682531b4c37f40f782524c0c1dd808b01ee1b4c0c440f7853e022c3318129015a006437f884b1312062c3388673046208e44c68053042a0eec09492b9011602b400c8d57078222c447281a50536453412980f711650f0695c808b015a02f4006800f0082350c9a390a116ba3ac21ddc08b025202b46728019253e08e411785850e9104a61e080ad017a0f5c094862f089104a68ed83d707824ae404580ad017a05a42d585670de2006435a83bb02510f061e083d7815a0064450808a87831bc404580ad003208c411c88cb00a635c433081830cc6220488c83fc8777184479442bf81360af615f82bd1cb9022ea71808a874b1dcc7af92ba86d734743c1408b8116432a094c3fb229a31cc1b5408b811604a4056801909890a766228f2a825304a41e083a5053a022c0568019017a0eec0c0817f0dea38841eb929f097e2a440928ca5082e06f21ebc18102fe2ae41038a9082534fb41d2808b015a00641eb83e702520f941f3cf17083d0f96118823900be4a7a1ebd3ed23060e9405680191e2e0fc421081290d150f061d2829d011602b400c877306c64aec47193ed1e2e108486c812904710e9614e80ad074a022c00c8c25078226e411743c18bca05fc0c086d511be35e44de429d81164ae414e8ca307ae0f0493e8201106a00341188653045d0f0614e86170c1a02b489a80bd040717fc3a693791c42164c257844912ea080c7db429da5720f0414e43d78d4e2c0a1e0c08b24fe08048bb918306c6332a14ec29d011602b400c84c5077724d44ff429da572022c37083bb0a7a0814863829d212a4c3a1ddd183011640f42d4868a874b17c404580ad0032168499e436b84ce24aa176c051253d061e35283e6825317942c18aa68117022c95c9135136a02b495c808b00f633b46e4408b82524ae4865913506d6061c1b1818102fe1b544ff834d011601ec0de889509460e9441a8d3d05da2b8a1d2cc130536297c5dc408b830e0d8c1b590cb02520d3495c91350366022c15a8c128117022c41a4187a572061c0ac8cba830f0dac09491350ff2061c0d1918322be0e9c345873313110dae09485bb0de21bd405680190d1624fc360426d8d4e0d32094c1290dc106e65df90c8825309b495c9135136a4ae4865836322ee09b4651834d037205fc0c080bd02d245dc03d889506d606cc179812926823482094c07b0e4a3bd48a1880f02510dae3a9932f05aa3f0c7de84851f6106e60c0914d03721d4c99783fc84db432c8bb83632572388c8a6868b26820ff20dac4091311055e2f889748013200c00440d3a0d619b4a7240ad82ae0d8c19780ad0e1a034c0ea9135017a09b4984937313fa02bc0c283f52662388c9a08043084645dc59c823914e63d9c806934b1bf9055e0ea80a91e2e061c4e59308815b055c069842303aa44d405e826d26124e1c9b980b1015e02b478b836b06c627f41d285cf0daa17942fa83f1138647341dd83c111d621340da850487834c2405680af01624e1c222821d0d8645ca1ddc7d1095e422a1d2c32f088a0ff41ea8e23077634941d243bb956a26fc5838ad915da072c43691e2874b28b4568426d82ae075403d807104da034c065891d00e604220abd5090312231c9b9815700f6272c44781ef114e388c36b886081a70754911818503aa)) (q (ReplayFast.packedGroup 6 0x3204278cef51f763ec42258fb889cb084c42b85ab042e07b44a78f9701ca4cbc50d44d38d0e159c02d81b30402220c09384c90c9618f2109c2130b0a01ec02d91f90d0e06d43768895295609f2109c58500b6084c174885688af03dc14d442d82fe06040de4327a1a6348c1af8326874712f48d64375981a3eda16bd39d20dd06e68a58a0a812f4d041fa810d0c5e176445783a303720dd404b41b987ea22ec2b4862f0bb2043437788af0506115c21b8785074611041f782d7085a068c0dc44d18506025a264d3510dda4092256c6ff063a25ca08ec271023912ae1678cac8953304c51e44a38aca08e224fc8250df5127635785d887bb49ec11743a19696106218fc7d304250a6603d8008836b0c7c2d28b290c1a111400c82990cea06d44c4868d0c92199214cc31f0b4a167c2d5860d088a0a642f5857d1aba09247ab4381813e39ea18fc4450032467c2f083a085af18c445d85a5088a00643428d4507fa4d0422b8d57037312b425f416f82de4c6c7e1416f8cb60fd45e183ef07ea3f0c73c816f05ae3c8a0b7cfc30ab239e47148fbd1f6a00cc0b786bd037108a61148402863714fc78240db95ae0c6c06d42d18b0624fc4b3877485531a042e38310850300dc018803d1b19099607f81011325095e975839908910476061855d153e43dc3ad8005109100568a3824f088a006412b80150a8614d4657864d196a355c3eb4015823a095c00a8d5704ca08241d34265a28e32d208ec9390239095e1278015088a08761188c2304710476127919f0c6a181c08e821d1ebe50fa10ec24f25f6005412b8207023a233c31a868f0c16537c0c48d5706be1f5c84f864d052a076410e4257849e467ca6f83e500290476127919f29be00541f2824f119e111400c801504ae25443eb81ab0346047400c823921b223a212bc24f002a233c2228635233e15bc11882390702093c31a863b03ee182c211919f07fa0f542d34015a28e093c222801900f6095c97d94df1176233c8cf863522be181c090864d10f615bc03c8211002a005ca1f82b10ece26d212bd147049e022c8af867512161a2c2b585450cea1a2c222801910a629fc6ae864d0cf1093e8a385ab0715093645785d883cb17d42f2824e820b041404581e52575041608286310499041695d8015001a07bc2e082570d4e238c674808b003a004c1fa90d904721b1c86586d71f1204140698a08849b170412b86a7127e159447181ef29560834553868715b60c7c27b41fd8026477a0c8c53d0c92210410a410789ae041c5e284b8813b07f413283fd013a110c21c819125d6111401184af08461bc42ff86f50b260b44057930913320a0404e92eb00464e1c37a93810715027613284430872064497584af013a07f421186f10dea008c22283fd05a2328c7de80af29f24c241268ad284cb110c21c819125d6111401184af013a07f4211857f0bfe164c2e794ab0026352410b927d1dca06fc1328c13228509962228cfd27764eb20c8ce21013b07f404e85bb02c3170c1fe409d8046111437883e72812159c2bf86f50322058403f81d50139064622280b1015e1eda0b0c57f0046111437883e72812159c34381fd08861534325864d11824bac378844526e64e1ca8484d709521cb41bb837102c237bc0c8943283fb15fc37a8023088a393c2b492eb26e607f4a0493312a1210e41fa82a90f6e15343268e6504fa213c13242a98b8a07f4343802307ea4cc413e82a883fb0fd422280231c9e4bac9a0843907ba328c9b995091cca07f21eec4450046328c9759373268254242bf86190b8a09f41bb83dc8937127425f44898c7a192c9e44485953a0d24543420f841e1cfc77344838b5620ca240c3731f9911f67b38db088e32f6c73e847d1fb911ae69891570c69013e027842088bf0dc4777837688af114c3148a5d130e2ea424d84d0886724bc8524425807e4a7c55c8102881b12b4208850a87f70b3486d43e98abe53421b1c6630cc222044c4429f83e2232406580cd113a2942132c3eb13e504ce75788ee82470bac117406f8dae1b4c331813313120a7c13e806f02661b4c36b89890cc6099414f8363024646dc7118d2486c71b4c099898900de193433181f110f622041b180f5213e117c514846086c71b4c36b808b026601fc132866313120a7c48b8e2315c1099633186d30266262414f86d700de2cfc03786d70cc61b4c0998989053e022c132429f8c9a0c64644801d0e3d099613e809f0f9904ce04586d700de19348179371267643fc4348d7506c20c640998b3f1422027c26441338c9a01bc87f93711aea04cc8db850482671b5c87f864d26760d8433182af001e42c4817891715c20c6404585b9026625dc52189e9012a04bc1324267a0d233cc7a5406f84ce111414f84af0dae1b4c19781f106c64c6c06893870a92108c1d392eb0d0e2284567806f0d8e08e4711827d14e50d8e1338445053e1b5c369864d07fe472c21c83fd0cc619d44c48687236a505c2e388df273d099e36b864d06c60d84158800f04cd0d8e36b8267001e4d643b38c890052048c04586b500fe011403d8217013e3a2c73a85951cb90a7e36b864d055e003c133829f1e7e1934157801721fe4dc436981f10cc61524446821c853f1934157801721fe4dc4369829f088610e410e429f8c9a0abc00786d704cf198c09183ff07fa) (ReplayFast.packedGroup 6 0x446c7dd421188ca401480584671fbd080641f868a82c72c9417c8b4e824f0bfc4b840f1889225d40264011807e0044004827d0506003407885c51cca151c03f40f1807e0044117800904fa049c10080f10472085c12f80430e7232d48a14127807e004411c822f0b0a0024141827d001a002c10a912d0e7219d42ec868c81e33b6403f4011807e0044363810b0016002413e9081001e10cc01f80110d8e042c2c2800b23f2049c15d403d9aee235a008c00b001e010c0048011007a286c17d8539071500f613e86f126f2424c50d82fb11ae0a441084011801209f401f8043001e002c00886f1210201e428383e700790046004803f0086003c005801102c603c428390a511fa0aea078c0f100f1058e004800f050610cc15d8681025100f685282ba8023003c0b14009801e00240089087007a058e3438685184a12b415d403d807e002400890870aca173c59494ab036e19c4085803d0d1a058ca1785970a4d00f6008803f00122ca45638565036e042c54d90870b262a64193803d140e022c76c8817090a3b7a193c42b15e100f62e78623103e1fc491c85fb1539004600880090aca00fc117803d09a6085c12f8043001e0034005807f1db2524c5f18cb506520c9a269d1ad00fd00f60088009007e17ec42a85cf00861a1c01e83f10b2a15d41cc8301086a146403f929d12ca11cc26945758b2a00f401f88550aea11222cac03d001200fc117858500160fac9c3809d0ab217641a682148aeb1654004803f0aca00f41f88011045e161445e85e9001e003400590c3042a0ca42ba8ca5097d165601e8009007e1a1c008822f0b0a22f4005932d125e0aea01ec009007e21543438011045e161445e821704be010c01e80d10a4e25d461282bb04ee165449791bf0b0e0fe22cad10f17c640a41678e051df236bc77d80c326f90c9e03f83270a090026021803f04be1c9436382390b9e17cc2fd859518b60024a17838b1db23892004c03f04721b1c54e8597153213a40044597873210d47b64595807e00f40688a270b170e641c544ab92de2fba15dc85709560aec785457788160ff22bac2010022003c00582c10ae637a2194c20104ee170467f86af05820ca42b9c1ab0fad157e27591d28ab3034404e81fc8aaf1b4c3318f288a8b10e49af434d8dde358c1a682f28a730e549a48989063a0d320e1c32f038514ae2d5807c8a4f47d403f4509850230a46db802b1c15140e15483fc8a030f8421044f7926a1bfa279c57d08f2426a23dccb5147911e62d1874888a32b141bb44318506075e0fc837703ad0f062288136822f4e1c1d3401b822e006a137caeb15ce09bc568414d8e0a0534479414382863f321bac44517190c3e71f93a71cf50b6e416807c844f0fd402641f1964e202a0edc783013d075e0eb8e7b008203840c487830506027a0ebc07f00f62ff45f9404f80aa013a0d3c64d00de199207ac22d01e901361ba803d807a01347d2403d807a3bfc1628538809b240c01ec04d20e6069c77f8fd9243e30247fd8fd9034e3bfc026850318321e64388879d102a00f48398ffd1962173c0eb9001086215d42bb852b0a461aec35b83c083af15ac0d38eff1fb201342819073243e097c60c87990e2200f47fe85571f6e245427b8227056e0b240eb803f1ec6148c2b988851f4a3f240f6861b01d21934226808109e5069e2818ff9034e3f6423c8ffa834f140c7fc9331200211ec7fd404d8a063fe42848ff7009a119c293404d83b6159c77f81a71fb200f42818ff91f6e01346e88d69026a306490f82b705924bdc3d08fa51f923d8c39181f101d219348178bc119120bac280831d150652c2026cfb703b6159c2848ff71dfe140c7fc803f056e0b247d28fc901d219348178c89061e0b6c86985b707ee3d8c798804d1fd1069e77f9331034e400229cd3312001142677f8fb7059e0adc16490011f4a3f24325806f11f9075e2848fb71dfe075c1648fc88a4f4d047ec450f8d0e08e2284c2cf2001140e0ed85031d024cc434385088a0314046e845099fb241cc7db8eff19e60adc16782c91f4a40047e4864d12023022218c65b1fb2347c67884308a073bfc1668fb68a0331547f444ff9e9a45cc23944698cc217d42f28019111a15341ec816308d1107e29b841e89fb1b4437f44f799b249c421844f59ece1e6c7ce44f3a0f20c3c35544e58e0e144c8e2862088c701fc22dce7904cb09947cc445380fe278473c43b5a89a035451d428f813e01fc73c420383f2165a07ac483036d017610190cb01ea1b2c343805d13d103d61da90cb0406005ca8d85ab042e161410a86cb003a003c0f686870d021bb426493db01ea097c4a78eb481eb39e4147921f1c2a0b0c4f590412042124407a9042876b432c2b38452851f385473c805d025e487c6f14213825e0a3a101c0172a3616a4101800f2162122a101c0170ace161410a800f00b607b410188811a2e1a1c26489231096404425c845a8407159c007864b21621a1c49141278ace1a1c0da85ac824b192c231854d0b862ea2078c1b523f103b61da844880b7084c09281a3045a0ba402d81b301da049c10182af0ca203c43464203834606cc0d58a9101da0abc32a80f10b56033c88b85d9097a185c101412590ae1a1c42b84e5024a3e5a269d4f11c91049612f82130346161410b81ab01ca4cbc2698969024a)))) (q (q (q (ReplayFast.packedGroup 6 0x2e6c0d844d38b5212d41b3838a896b159437044098aca0d861b086e0872f14d42c285a923f2455495f801705621a9c1b087c086bb1a3418ac67522a90a662228019115e212a121c05b05e5071e318862f088a0064204884b0db106c600c86d905a20a620bac8a10251051e8a38a430732451c4f481c712ee06c45bc807f01f62dec73c81471dda090a0a3ce7913d2051c58993e1072e12d412140c1818205d2121c4bf1d09051e10b8e7908561c1c4f4837f0c0602941ae877b103e20a489c83150c4a244c2d985510af60e5c25a9153173e051c0a4876904850e5e17e8b2e86bb029421587f10e6a542c09a80c6862b0d74301882903ee0e9c46b81a3072e0c540d3435d897e249218ac5a91b6906c61cc8b79072a25dc5bd842b073227a48a381c7065e0c541ae83590362134c04f8af90f92447a269cb7b0732451c4bb832f13d2071c18a835d06b206c48ec8b7c8363296c50890eb0baa06c429f431580fe290c1978b7b0ce6134c6918ca521ba12bc1e582a12a161fa43c08b4302920c5434986e90dfe185c58980a50005134e59289e901f60bf473c44cb8e6e099a0d8d1e923d60f540d88a4c89873884346857d09ee45da252c07f133639e223dc6e30dd2189a226c4cd0996130c6ac442191c60fe2137c26f14210f5e8f491f306d90ede226943487430cbc18186dc865b2acc57389b712c62bac05281cd232a43ca194c1af00990c46305950c86072b0c35381f885ef387c05941c7838e251c4ab42d18d461a8445a8c78852f01fc6198e78815702aca1f42678852449212bca9312b610a454d41ff86ee22e20d7c1af0e9e06bc33785f9036e19da0d7c3f1030a173c33785fb0bf206bc0ff91ad23962c8c7c641ff9536108c2e780f100f64dcc9c381ff213613645438a99153a2a4c54b84df0fcd07fe2e79087036e07f40ff41af8cde17e42fd8a9b07e2108c0c285cf086a10e40d78ac7210e06dc29b90c3036607fe1d38a78835f1a4484d865b150e256c54c8a9d039e550450391f3152e137c19441ab958e0e820c2c185156e0e5497586d5003208343484185830a19bc0ff81af0be617a42fc8c93035507fe298853b0a7a15040c281ff111a19bc1ca91170b6a0d640d282d0847f223429b902c83ff32a433785f303fe13ec07841af9952061433785f3035e07fe9758448835f06142f985e90bf213ec0d5d4ab003216d20c8cae715d626dc9d18ae4830b06142b585a90d21061688b81a525d600640c88ca9030a16fc2dd85e1131646cc21080f08323445c0d292eb094650246548185032216ec2f085c1121614dc812822e8323445c0d292eb0946502465481850b7e16ec2f0876501e106162da80ad0ded05fe5ed84711fbd03960119408815b159c2d585db0b461a04343898b149e2fb412f83d7115a134c00c88b50622192432580ad262e08b417b80e507e241245ff85d7094a352421a817f1db232d4421417fa62e085c13340e5845a4c5c2d588ad04be168c10b825701ca05fc88b81a3034a35d414b83dd1a925234133417f845a4c5c2d588ad04be168c1b8883b065a35240d583f9076e1562072c25f1db24c5c10b842503fe11ea056c5ab0bb61a044c584d3003222d432586490d0e159c52783d7115a2fb41178303094a06bc12b8521015a06ac0bf80e4815b16ac2b385db0d0e1a0452783d709a6262c00c822f17da22b418188b50c9612940d7864904ae148405681a303020396177884512ea39441f985e6815b06144d080ad0012042411f80e50321148645685ef06e2445c0d0807f09ae14fc29045ef8d6214fc03f8521935a30cc74c8e79056e39aa12bc399235a17dc29041af8b56176c340898b09a6006445a864b0d0e2fb41eb8567115a293c1178303094a19242d1831107e217bc0d7844904ae46b428e85f786e2068419645ef87ea352421a85e684cf14fc28282668bcf097c2acc217215d134e2d585670d02262c2d1802301a21564a04843905810f5e340898b0b4602a418883d70046027406843f7996a3eba1ebc4d30b5603c42d585db0d02262c2b38a4f17da168c0548311072a185c13c83d721b20fdc12e43d78bb61a044c5856717da0e541eb83f7981601fc2f743d78b56159c2ed8681149e02a434385a313162fb4188861709a622d432583950bce33fc7af83d687bb0fdc1ee44d38bb61a044c58687072a2fb48d684d30bdf2e8404d45e78ace02a41f9933117fe062429f8eb71cb1176e2d585fb0dae02a44a745d7a6f64a3c14b8a5308910b0e6cf8dc7058636ba0bcc4ed02f1173632e92948a8752fc6ec45338a66150c2df8a308b8b15ac05c45c38a860a9412e450fa636143a0b6c6a90d5a05b2212c5b90849013e03b804f08910e169d283848b6f10b475d45b591561a3a266d23b0fb213322d8c82924ea0a2a170c42b05c2066c46a45a783360b820f9cbaf03e62f522d0d3790c6513564b284d484d700ac13543c188460f022cbc3550f891656111887c83f702240fd42c1945e1532146c56515b507b60f682c0821b0434146415583de05522bac27913e509ae1358a808467368411945478bee179a256c1b316c10bae15582eb095911968438a890d0a27fa219c96f0cc90f9e4ae94eb11a505e64969239032e05e43f543c79d76004468442dfa4760d3c93182de86531a641e3432786de022c1b642ffa43e) (ReplayFast.packedGroup 6 0xe40fe8443097e4bac21186c500b21f2c9cf934b18a20c7c8688a6480b3173c211844514f100e600f80cf0472033c00f9409026613cc25192eb0026110c22285a3007226bc2df843909ee4e1c9b98d03014234940968ac122f201642538504825b4be429f82608143033c10b8013001a42e201cc4450886007c06781332812168c2a383f100264dcc01c9387015a164c27981fd25d6173c00684230bd21364096853f00fe266405082f71c3e2dec3ff86030c3e50da099c09d1d5104b600f94090946075441b894300e60bbc54840cf888a06ba059d4890c4502465c684b70a95010e44d8447112100e657e8090801b00340219321003e4e1c22180b3001a12fc64d931d0a6210e4417850b079e4c2475d4033813a4de2016c02d1b4600ac6fc402d805a00cc6cb400d87ea04cc711801f007204cc0b7812d016648bc00686870ade10cc12f83f50872007c2228293285a2b3c87e82391786033c36285dd1da904b622180b3097e123c64d922f001a002c343856f04be04b41fa8439003e02fc330817102aa1a9c2a480f7285905c613988db069634c4094416f82660fd40b78e23003e05c40579309003e05c487e813304be0fd422841718266097c1fa92eb06421b6443f413382e206e405983f5003e0fac09f94090a1e09f4262813283734bac0b883f5003e4e1c14190cb0ade069c15a8f9682e34bac05984af0886108c0b8850f219505c64da8c2c82df0fd426841338266007c7e380b307ea111404e92eb17461a140dc4133803e3f1c0f78133027f007c11c413381660274975849d06e1045e2608a0d0352138450740b3a5d602ca066c42f0a0902ce0668fbb07ea110c08b914f022e03347dd81332952045c099823b019a10e40e9870b027e02cc4f38c85139102ce0668fbb07ea110c00f8423050a02bc9848d2501660a0c197855f132504fe0668fbb022e04cc25b870b03a608ec21c83930f1244845b49245016504ce11d80cd0872110c099844306ea2d5400f80af019e06fc9b98443261208ec06683ef15ce291c122881d168a473419a8ad5170d04ce22289ed16aa2c5c5c68b6f22a2267a08bc3f51786033626d801f088a04fc0668ba3022d033609f8439085e110c28291ab001e00349a0809d12660fd433a93ef0ad205c42d1801f25d604cc9c3827d019a1f5a099c87f026504fe33a8443087210bc8da412d803e04b409f816f1d52426c97589890472457a096c16f0886076c096856f1a41076e0b7813f07de10e4221801f097e4dcc9758239239a457c1e58b8882bf2b2c19e8b0e825b4c740b7801f25d608e400f93732a12057c09f83f5088630ec3fd89a51c4a04b476941718b46131415089b082df05bc04e813f07ea007ca0493411e1211e41fd416f8b2604fc22292eb174605bc9cf915e82df057c2228a9b0846188c40f87f10872110c25889a30f8e2a620afc3f5003e111410b815f174636f20afc13f07ea007c80c822b1bb504fe1fa8fc0826319cc24440ef8b1a346206bc35b064903362e18c590561032e2c0857f13fe53aa039c011188901c612182f0804f04c425d401f80e2032c013801f00464de414d8c7907ca01ea038c01f0046298a013c02707de110c00981ef003e01ec10b80cb019a008c03880ef10ca0f3424d838702f901c60118255004e10e4221801f00f601c403980cb019a04fc85884bf0a62035c10a8285016605c4601877c827f008c00f8690804f007c03d807100e6032c06680230872004c0f783fd004e023c9af86a9099e2ec40af8571027d009e21c83fd011e4d7c01380ef1809007e0ed801f02de0ff41b4807b00e6032c066898500460a7c4ce807111ce007c5e2868325d6076c273839706e2227446484ad25ea10e4871439780f6032c066827f011e110c37e84be86d301ec03980cb019a2614011829f133a01c4473868325d6076c00f816f06ee07e4221836907fa39ec25f809f1bc21bf214fc29f003e01ec03980cb019a26140b7817e853f01ec03980cb019a2614975801f084627a45a783070886271c76288ff06e5076e00f8bef03b601ec9758023133a007c0388073019603343258649180a261422188e50a7e32d47de41db87e201ec011899d002601cc33a8d930c8e193414f401f819603340458991003e004c36b8574803f01ec039922f0cc2198c97580cb019a022c4c88397003e0c0c36981db1cf5007e065807b00e6198c330922f072e007a204cead1cf5007e21c807b00e648bc975808b07fa1b7c0378327003e07bc47185cb0aad007e42786b1003e22721cbc88321750da621c8d2682df05bc03d807300e2008c4ce836882df01ec0398071019a4cc4011899d11ca05bc1fa912f086105be03d92eb00e601c406688e507de032c1b8889d242a232443892eb196a05ba1b4c0cd2662239497581d6863f004499043019e8226a41838a8a81cb00640728858858f389c15c8df4855b03fca1242a18d46212a0f0c66101ee218a04cca7d1cb90016002809883bb03ec73c41b1836e042a02dc5850b5a016c2b2821709a615a450d405b896a0e5c2698367081215a42b285350b0a4ae40d88ca30db21a940ee805b03c20c7a02dc05b065e0d343eb848b05422de4a26836883bb0a1402d81dd069a122c05941dd855a546c75d82c683630e5c26985690aca4ae441981dd060243bc36c928900fe)) (q (ReplayFast.packedGroup 6 0x15b41dc8423047213d451340cf8ada026c89582d9219503361cc85f323ea07e41bb81d718ba0c3a04dc09b000e15b41dc80d08137033c43080cd057a026c36b80e50ada0ee448083f50c92211411c86c7144e499c28f91f503420eda072c0cf019a218415e80ad01361b5c071cbc5295503362b680cd16524c743438860819b089c06680cfa6620aea066c861084634fc22286391d523c3c28782c30d8e3e5c70482c681573d9c11b8079144d01b60558fe11faa15e402684971df21b142cc8801100a1c3c39080cd1b9a08e402583c5005e2a6c214806c819b3ec40508e7d04aa014c94f8fe1092e3f542bc86c50b32201c3ae8ef91c5a2f2454f8fe300263c7a055cfb1002a01fc1328e7c81430b3477c408f92a625c44c084cd12f5016608881130e2d010e5c8808b149100ce0a4819e806316aca6f83e4803f001c026400d81a2001e02c80070d0a19cc221841300b219d426d4007803e08e402c86f50dde4bac2218007001a1b1433a86730a92023a003c031000e007c63583eb04fa0d7c9ab80a0801b001c006857100b200cc01892eb0886108c33a915f0d8a1a442578043071e22aa047d15f011d0276122927c80b70dc475b8e7a80b3001c00683fd00b2001c018801f00b64c2463580aa80b7016c04e80cd003e4e1c019803104be4bac003800d07d6046c2b8845f056a21dc0859142819b001c00685a90ae1027602d801f0ace08e402d8567000e00cc975803107d6117c00f938708861b1415a8e251f79016e019809d0a7a199402d408f89623eea02dc09d003e107402d808f013a007c018825f25d60034066915f121a450a066c059003e4e1c01882ef05ea0f1c105825d0632217202dc05b0061027602c8007006250ec00f937300664bac2a6809d0c962fec2a2902b04fd0276019803125d6001c03f83eb08be218202dc00704f901660038031001a2c8413e4033a5d6110c01892b91332108c222809d0dea17fc01984a508a600842c9805a806700cc3308663013a03dc37a805900624bac003801f088a457c05b93ef00de22849c3827b159e300205bd15f0dea04842c48bb8815f111c067409d80624ae4019807f00b24bac0068443003e108c04e86750d06457c0678453106211c41d2409d80624ae401986610cc601649758007001a110c21181290dfe09ec35392291a3203bc39c915f00b71a3c05780cf095e111a02cc033003e502404e813e806700cc01892eb000e110c00f844522ee1a3425f805b00b2457a02dc0d922ee4fbc9cf84c500b500ce97580330062538c0038423016e0cbc2299393095e3d3a05bc0070dc10286003800d07f90166a0484c480674bac221808b000e43bc5bc8b55148e078c5c34031816e4bac1c58059011600cc01892eb0846028425780cc81430164045803300624bac21180a1019b3ab451640a18886028428240b7806600c4003800d003e108c22384af112a085c50d4033887201649758443016e12fc64d80cd00661bfc35388cd19fa022c067c07f008e39e2066c443016e12fc975843900b21114045807f019a011c73c8cfd079623349cf90dd17122b3c0378d88819b02dc02c844325d6022c03f8c9b097e10e437f8a670d4e0c0c73d88cd26760ab467e901f168a0a8c59840b788864bac00f8895014214147dd8cfd0cea2144346809d236902862228289123e039404ec09d08f100c622188f725d6277c02c808b00b2001c9758031158a198433180b70cea01fc4f080a1025203dc037836d0886033427580e2819b28dc50981870cf61ac2050c6df060639ea018c0cd016e02840e680590d6a4bac00384232a7e1fb43f487cf22421ed40678031065e0c0c19c835101521b6c4c48a370cb622841b189e1091a28d40af8a1d211e09a49224031819e02dc805867500b24bac003800d003e02fc562868700fe27847688eb91da6114c9f78e7b1b4e16542ad8031061201bc0948e730fc2437445091931d79033e25b80e2819b11149758b56816f4bac65a805925d602be045845281434bac5684059a5d6110c02c80a1016e03345aa8439015e0754975844516ae4bac2ea89df25d6110c0e680cf095e131c2178cb4819f4bac00f84231dca057a066c0cd060e0162066c439016e01649758443088a0be41a280cd275a33f44ec816b13a9033621c8443019e12bc06640cf8886108c51689ec816f016497590f88143016497580a121f102be9758b5880b34bac9ba92eb0886108c02c826f01434bac1bb80070f0501669758007001a110c00f8423261202bc8a28d2511b100e62b285a30d0a2a82003c443003e00e464d84bf00b21a1c04e85d9014210e49b980b703aa3f1c0038011134d02de221803900b2111400f874b013a176406780b7270e159425792eb06e20c743578d37056a243413a40cf80b2110c01c8c9b097e1a1c04e85d90142004c13c40b7888600e464d84bf00b21a1c04e85d90bf602864c5809d25d6111447d8a57011627fc9cf83a107ed01662218039097e123c64d92eb0026007c222805901424394a7583f1270e4dcc63c84d9016e2b041b7887f151e103205bc01f26e6110c97c812d00fe07e41c040a1a5d6003400f84450d16198436b856b0da213f407b80a9081e07941ec93870f4a509c60040598bf6016401c80130886007c2229379178a414c21c8d49270e02dc4174059827e) (ReplayFast.packedGroup 6 0x5ac0aa801f012a0c244a540958122055c0af816b003e01f404a817913da01ac6c8416b803e256c5038a9902f229b20afc091009a00540af8a9d0cea071c4c1919f0f9646d20afc04d02be27c400a81c715b9057e184815482af055404881571db20e545ec83592146057c0b5830913e105ae18489ed0e86264a0afc30913b5055e0aa80910cea023400a801f150e25c45aa813d13be1d3412792b900d6467c3478b59161a12bc38180a5077d05560aa808d0122013400f8157150e25c45aa89df00d6022c5ac8703086e2d34a53844e82af451c0aac13d0122007c03e815502ae2f641ca93491b920f1c1ac88191cf203ec4f8874313b5055e00f815f12c6055c508415f802a2f0a0abc091003e055c6fb8cec82af024400f807d1b910556048807d153225f48ce89ec827b007c04683b512e20244543804d13be01ac09e9125026d04f604689df14662d5400f897101222a1c398873d294e04f2046c08d009a007ca3c808d012203440aa8a9913da03f6185919c811b02341c4804d0116071c33a868f130612bc4fd8a2c811b0e24048838b003e013438580fd106213a4048861b086e02345b48803108d03f64c08157009a005422280fd219e2eb207ec38901222a7415989f100d6055c6a28a4b16fa03f45bf84af0a35055e2118091153a10dc5b980a70ec227c20aac441009904fe0e489de826f10dc5a6413386ee04a603f82651cf502fe021809181a22152046c043088a25da021c12901222e444f7804316f60d4c0468b57060e1ef405f84a48253010c094839916ad04a60488b9115d227bc0218307069212940948fae812302345ab8043017a27bc18384a4811b0e64021c08d171a27bc02184a516f644d476c9099026e2e42021c08d16f62e344f784b716ae02441e984e9008502365c68b7b13de04cc524808d15de2d5a046cb8d026629244f7813f1722469c5a3814916f613ac18482fd151a023419d8a9b16561b8c3a08bd927c21e045749227163104fe4f78b7b0266292407e84eb039a07143f5911d06862d1c52489ef16f60d5416b806d06b24bac27c897e826727bc5bd808b172204cc76c9099026f2ba42e68b46826727bc1838b5682530cbc5bd836513de2d5c3de80bf87462e0a036c4ef27a100d600a94f7083d008e08a866b0316190c172400d800e0032009ca6322bd001e03d821700da04a400f825f0046004c00380bf1f823efc7148ef51f86187401a8aad1f7902fe00980bf000f001c03d921901c102fe011807b042e01b4094801f04be02fc7838f0b1e1218740f8861d0a4a3c1205fc06d00f6085c00f80bf059e38f4201901c825b1e9c80340bf80da008c058c2cf2035004e094825f00f6085c5f1802300da158403d82170252097c8148013059e3be2009c07b042e04a400f825f004602fc7f58cf307623c1c702879919061c44771852300264272036c02301624c6c003825500da0f441ff406d80f6085c094825f0046001c0368feb19e63cdc78340b1800e007c0588199026d02c698d812904be01ec10b8be30252001c03d9219087a008c9ff80b1191e267400f8ea90782077c8d983e307c232d412383a7007a0a1c7884129800e01348e5813700f6008c0038445133a04a437a937911423c3c0964129a396008c1e0812904aa001c8d98023088a163c100931b025b43941ff4129a3960f048d980230d15048626e8ee88227254c2158a48819f005406740e5802a233a068c44500fa16ac2dc80d1002a018404d94df25f6108c3478437160a233c45d8183095e4dbc25f83e501ca43746528767065903961f2909321b9034622080d080630054582803081a31114295809a819b123c46840a9802a18da050d28f01e1026e00a863a811f179403885fb0dae02a4368808b002a023c2348d5f0582232c00a804d11c23d9c12b408fa25e01fc132840880e31b5c05486d1127e230200ac015165202842118f5a802b17cc03880a1088a023c00a80cd0732026c18880a0819b17c41c5820281371b145d74015813601c4072861b002a1b14066408f80e2026c047821701ca186c00a80cd9c523ec401b80d0811f01c42f680a10846111400c80cd0a3e0684047885329b2115426b864b26f1023e06680a10846026c1fc83d501ca10ec2f8839903f21114498808f21b207fa066c09b00e217c42f680a108460334306810f0842044c1ca91170342343c2d04113888a0284066860b084e17c45d68bd506ae0ddc24040cd8142108c03886388137028421180e50be20fcca0f85ed263a41140388445047203343638bae80e317842d5862b0bb201ec0388a01013501c637785ab0c561784222801900f228045d38a7b00e24d241c540ef8af215ec7b940a181de0394222861b00f6085c2d59045137200ec05080d081df089c07741118da2232a077c04d0c5a01e4077804d0c5a01e44b785df17dd03be61290cb057603a417540e581ca16ac07740e580f60394a9883cb00f20384005800f1ad6026a077ca1701cb182c072807b0b562f72072c8550c162f8407285d90b7a280401e876b013601e2072cb2901de484c3378b2901ca0a2493d40ef95f64a0c072cb29046102860508e7d1cfe319c74440d19f663efc6338fb0814302841668efa8143028463382cd1e0d033e21180cf0112055c1f980d1268215b40d580ad21950346067808907e6))) (q (q (ReplayFast.packedGroup 6 0x180c55940b5819e089a022c045016a08c42fa85e503ca04440ed40b5808a00fc00a8261052609fc0788617053608dc19785ff095e164c04585cf008602d488b8aa5037e06848f880d327761394089842b09c2046a069c0d3162e2e1c5a2815315cd02d605a8999291502d65688b0d02de2e7c5aa409999b605ba022c08b007e005407885f5042a0114345829b08ca421c03d81b70bb20e5435386a515863ebc7e6821f13c5011633086d104e609ea01fc015016a17e403d85fb01ea07e401f83951db2116201fc015016a00fc03d85f901ea07e42f480f10bf612bc022832f1dbd011602284850f7d011613c91eb008a02640a14045849609140c48f2d008a0c7c41784bf0792057207ac01503621b1a05ac03f0bf6005407880b5020e1a1c11c80f504d2143c10b825f02aa28f47bc921f1d3503d62fc864d03a606e410482010555039e0278238816b005407890cb00220aec61280e904ee040c05a885b01ce06048f681870379013e13490ca808b0044084403f802a07bc2c98565047e168c0568e210afa080c07a842303060fd42f48185038a3e6c01f8045009e082c00a85cf16f22dec311881f0fe24efca9f85051a3607d426f922516ed013e7cd83a4808b0024022403f802a0fc4056804f007e432a07ac04d056a00540f7856501ea08fc0678185042e097c0218be3024e10ac67e939f215d0ad600a804d0552033c0f7823f015a085c12f949317c604d48dd8416847f159400a81b700f608fc026810b03f108fe00a81ae83df00540f78329002a1b140fc41ef847208fc78982ad042e1a4412f81ef215642ba11fc2ad042e097c0c28cb517c5081630b942883df08c4104904d0c96074a093c1ef030a049a0f7c1ef0aca005456381b70a0e03c41d381b3047d07be0568924801b185c05d800c83c300548cf40ef856a3a22057c66103de078407b8591040a457c0578452805b2044405879f0e2216642bc80ef005a0ec2005c00b245d0b0e00a88bb0bd609f2124c1b5097e00548cf85a5117618340da85d9038e2e2465f93a9049225e444f429d82e606e4280401d8022222400e829c858327c454e806b02c10ad65e3804c85672e8409442b193c22cec73d4035871a3f8a00cc0190fa9003600680348227003408940cf801a033a0bac01902e90ab600682da8553003467540a1801a0282055c00d0155078600c81e08547003420f42a1803214ca14fc00d065908fe0068019047d095e0068256852f003414b4147801a051a14dc01909850a4e00c82d0851b00641f34287801a10920b6c01902d907ce00681f2850b006426a404f801a013a093c00d024d03c600680f084ff006427b427b801a11a2076c00d01d9093600c824c83cb00640f2421d801a0872107c019041d09d600682ec80eb006403a427380320e0a137c019098909a600689b884c300644a7425d801a200a12ac00d1d81070600681c0841b0064106424f80321a22123c01910d5090e00c8ade847b0034704423780320a32119c00d1c9108ae0068eb2842b006449a420b801a1d32101c0190a8d080600685b883ff003452c41fd801a379205ac019016907e60068a2683e300345d741ef80320caa0f1c00d1f19077e00c8d7883b7006465741d7801a362a0eac019174d035600680d483a7006445e41cd801a33b20e3c0190971020600c8080838b006445541c3803222820dcc019111906ae006895e8353003486c419f801a25d20ccc01910c5061e00c8870830700342244179801a25320b9c0190a9905c6006897682df00344b84161801a26020afc00d12b504ce006894a824b00344b1411b801a25ea08bc00d12d5034e006897c819300344aa409f801a25b200cc00d0031026608b8aab03522aa203eca9d140e13bc54a40778716118a028c68702e500ce1bd80328083005465e4007800e265a014c0070b7201f41cc8051007e01040148683097a350c08380d100ee15ac21a8099149e19841ec40998d0e15ac08385fb0132069c05c8f1301a6058c7cb409984f22b3c2554077800e01f401484bd0b72350c341805121b2010401f8399086a0ff45d985c702be064c97a8053808200fc10b80070032034c2688099013e31c42ab811a80530144020800700fa006401485a3015a10d4281800700fa16ac8d680ad073200640b08659295e046c02940299d52546421a8051008200fc014800b084646b428e81a300ee001c03e8399042e05fc0648b7a80ef001c2dc807d0466270c03b8f931ae903260bf800700c2318c5218977169e2dd45b494cb0e1220e41de91b901920c8a03bcbc5079d014e0e1813280a3001c03e807700a60144083c687046101460ab800700ee014402a8c630b72436403e80190a3a06840b785a3015a16a434083fd0552057c092810682df001c4a2415f8b8e10d41f64157800e08f20aad05301a504f60038414826f001c94f4095862a21da046c39b22ce526a002c02f01860014655403197b202342228019002a0e5488b806f034600c43378687121218d2018c0150b5600c497d82f2811b005499e84450032005445786d8803f01342208157011a0244026801f1eae12bc04a8a8712e22d5409e89df011601ac5ac8703089e04da04ad14702ae0554048815f02d612540af81570122007c7ab84af009a0254523895310321c0c227843714810256048815702be) (ReplayFast.packedGroup 6 0x384343931b01ce15240148639086e06a4302402981c200a4073868309fa4c6c1ff402981c2039c53383950052038c070808b0846039c2a486a30d4a1a9c33186830332299c27e8687095e198403d82010352178c8da897308c202bc123809d00a5039e33086630372043c071808b00fe198c33081b90012043c07086870086099407740e38052060a070c6630772022c03f817f005903261838830808f499454d402d808e00b44c4808b01c601fc0b3845a805b038c045802d02f20c1c14b402d81ea022c06481c100fe198c33081b90012011c36f832f021e03dc0708b1316f61c241c88789224217fc41481f7227202943c887350d6a022449b8a390ffe1454476855100c2088c5f383fd0b0e00b2064c6630cc206e400480470dbe0cbc07a80f7021e2dec58985ff0dea022c35a8999296a2de438380e301ce0e4451c87ff01921e443c48551014a4c2c39a9121018e09ac14540e7865e28b4257943d0b261a3a071c0f5169d03860458a4280331984331810f05320062023c6a701ea022c02380e11675011e04586d320de03d4045810301c61e043c486a70da6011c3b880e68207038c3c087890d4e1b4c07a808b03f607040738b7b01c2478a071c6a50d4e1b4c34980f5011601fc07380e11cf6038c22e82b91f5d03d6018814681cf01fc15840e393ba03ec51540e186620d1c51540dd8aee03c2056c0150159006600a801881b7005415340d3839e04fa065c015219d031600a86348173005445d40b38b0a083a056c1c70219027612f836a811f1bc41a64075802a1bca038c4671981016e156823880ab10ac12d80c4804f002401384350019009e026805d001a009c2b58423002a44ac5f791f50c922e842318129196a15cc1db4027804e00e6132846300fe437a013c42323ea0032004c009002a067c013842323ea149c01c90e50b8a0e64132846300b632d404e838a8073099402181fd1d1a19741154027801a02f403f90cb001a002421180bd002e1b5c368807f0bf60afc3268273004d0026026808f00e200242b586d7225500260068017011e0cbc03880150b9e0fd403a85930aca0024544846501961b5405e83990bca00e413f93e300aa01fc2ff8f7116f607fc0b1943d08a5002600490ca81030044934407580ea0e6400a80170a32023c03880810cae257449780bd280e015405680e701b502061f8808f00e236ac04086d50bea17948e6817328d6232c056c015017a0fd4047832f0b9e02b40eb8f71046502b600a85cf046a45a40f14081811e01c41bb808101d20cca047c08f016602b461240b3801a01c4059885d27da09b436e40b3809a023c038864d0ad617940b980150b36005c05e8b350c1e041403f8574815b0054872408f80e200242fc85fb22562172004c071001249a2040c0170a32005405e895d052901d62fc85e903b501c615d8017001a01c428c80150b9e1a1c04082bd222e1b1401480748103005c00680710a3209a4040913b011e02ae045807e811f15ac00a90e517de02e4324882729e21efa040c0170d0e00542e7832f222e1b1c03ac23903c501c62938844804f15ac0478026802f013c00b82ba80bb0e64006404f809e1b442b585e5041a093a027c015009e02b4071404f9d5212aa00bc04f002e0abc328944f0d19005e02790ff001e03a403880170402061411c805d015a038403a401780e2005c027951b156101d621f816280e302d403a825f00e101d61008075112901c6100804f00e208bc040407181d2080402790ff002a01c411794ab121a13c2040c18522bd01d6100822e80e308d48b48071134a3eec1098e7880e308d417d405586da0ddc15286a70bea17940ef860f02e5013e5da85650cea1a344c5864d00e21992022c42b1282542a01fce051e0e3be41d78efa804f00542b5819c801b00fc00a8045001a42f40138423016a0fe2013c045007e005400688fb0b8203c48df80b5151206144ae94eb00ea164c7cd820b002a2dec5bc8b13004e180c967812125cd009e00a85cf16f62de45898a15289a180c059892725cd003600680ab00aa04dc01f8015008a013c05a802708460a32013c03f002a0114027856b27e2166c2a480b502fe02ac01d800d29d64d1c247818501ba257404085cf009a06bc2ba8217065e12a41eb819111d6098c0138f1e815700fc0228015009e15ac9f8859b0a922452027d0cb009e003400a80f101560134208803f008a53ac34884a104721b1c612842d006d02ae0278691016a005400680ab093211cc0218e1b02e100de0b58a9c801b00fc02280d3006e00540c1800d12ba53ac07a81ad034a06cc53b83a708f903d600a8102806f00fc02280d3002a060c01b895d29d603d4081c2a3053a15ac9bc40f5843a0ea2069c037007e011400a895d29d603c405a804d001a106c15082550bfa153c2b580d307be3cf478f8f87182613fc7f583b30f324de438882a3059e2abc0d681a507523b6c10e8a7681a700fc022801501e20a842fe856b26f2106201bc0b5002a034c078803f008a00dc20d82a10bfa15ac79e8c1326f2106416783df063500de00a80f1001a100401f83f101ea404c71b8ff31fda3f7c0428555006e0ec43cb870f0f460f146b083db1bae3e142d781a904b103d6022837281a700fc508803f002a095457480450b9e2bac0928ae701e20744276800d1cae)) (q (ReplayFast.packedGroup 6 0x111a060cb59060e27c2019c7450292030401940cb970a2e3c4b08042808f164c9ea403583960e4c3c6873d11ba4782017c08b13e20e645ac8b7d0086006c1d18b84803703fc18384b3003500b60168026804b009401a4005800a3c140188401001a000471b8c35179202ac3aa804d0f46011c6438ff2800b0034018800104be3c142ae8dd7005e3c343ad872b0eaa1e8c2008e37190e3fcc02380050099011e1f78f528017002c023409980160262062c00b01b9010e00580428143002c05040b98016051a05bc00b04ad02d60058a9a8167002c57440af801603b2055c00b04a902a600581b6813f002c0fc409d8016078a04dc00b0a0d025e0058c7a812b002c39d409180162b3a043c00b0b5901e600589ce80ef002c04f407580162c7202fc00b1441016600581fc80a30ab405a800100a21a442e7800f2195015e30e800080a31a447838f0b0aa6014478090cb1dea4c7411080070a6a3bec6d780cd22c901467828f0b08de432c10e800704ba36ba020cddd0d7a375a01bc00b030500d600582a88063002c078401f8fe636fc1d6401d8a5247f2007c01d059e38a400e800f058a196c000855d003e00c44818e551f52243c03f822902d201341ce83ef1f4500c600f801d001e0b3c392401f8016007400782cf0cb60aec0748dc9003e085c28390a50399007e9a08be2803b000400e801f1bba00c41128fc2806300c42498fe4806337749a0901b14c208a402683ef1fea05ec80b401fa662002c34386c704722a6c000801f009a04742a1401f80021a1c363801f0926373200fc0010d0e1b1c249800117921d5c38887550aba007c7eb817b1fbd007e3438fe11f6242cc5e88fd519a2102c1e58f61205e01240f382dd1f4100760078729000215746c88e3d0d0e38e4786875b0f3e4cc43f98e2c801f0004138800f167a00d471482b71c4d003e00082cf25c50006018901d001e376c01b80010d0e001a000c00f1bb6403c00f8fe3000204f47f74001a01e007c7f18037025a403c248800f1bb6007c7f1931720323c2437c803719860074000401f9e12003c6ed803700f64c8c10b9007089600761438782801f00dc7848fc1003a3da400782b712063eaa00ec061003e3f04784802f1b5a406401b801d1fde15e41679273203a4cc47f1401d8082403c030801f047238ec6d6803700be1dac9a595310cea46fc148801d0a7229b4415823d24f612f476f404180c2007c11c8fc11e121be40179019006e12bc66b8cd3122a3da47f7805f0ed64d2c75486750039003e71d801f00c236b40079018806b1d9c5e0401f9f8201042c98061006e3c2411282c9003e00d47e882b7059e3fbc12f8fab203a0144817864d0ace54c4174808f0372212a020d341006f3c2474582cd1f81007e80c8fe3003e4074018cfc1059e3c2200fc04b0d0e3f0480781350ac61c72007c57b005649cc7f1400b812203440058895003e003c03c8015a68244ca007c00f01a2007c005801501222254343839522aa02548fc82e900ae16dc8654015812222543428395006218340ea93328017003c00f800b012201dc01b8249222e06941ca8359012200548aa91f928c2016201bc00f01960e541ac8ed901a200c403b8091021607c4851401f81a2002c007803100ee02440f0801f222e0e5405c804101ca068c1ac84bf105e1f2c61b833e803f007c007809117c200c403b807503e200da03ac0d10d8d002e068807517c226ac0438079002a002c235407580ea021e065953080eb01e40658784803f451c007c00f018a003c04d8423012201dc03a801f150e2a6476a8447095e3aa203ac00f0136108c04880ab1ecd003e04880cb0b4a120c00780770c5e01340f880db060a024403b862f009a07c4303860d002a3bd408581f310de305c04e400f80ea02cc05483ef0196003c2cf80751776120c04380770122005408584b102f901d62418075012e01e203ac075012f025c05440758122167c342824d03aa16942ec81c7015e1acc63e809500ea4702057c685002a02ba007c0150c9e227c00780b70d0a02ba05bc00f0167120c0438078815f171c1fe4087890602440438894801f120c048800f112a02bc043c1b505860d72007c64f113e16942cf85d90b9246ac0078086815f024424185a5263a02b6012810b134901de6a28091073201da051c0a3018d02ae00f8b00813b02448134087815a1182033cfb102ae372202cc0c50b0a19d44c493490b4a167432a84570165015603d8dd680a7180c052837f03a24efc0228b9f15961c9c02a87e90fea018c0339121227220a42d9808300a6013e043804f1251014e1be825318ea01643b1404f814a05240a285b0805b002406c8c7926f209fa014c00921dd006600c800905261b7200cc0190112006489d800900f6022c613830104ba372200cc009001a1b82004c663005a0024343804f00321b7c12186a50b0604c475182112682134200cc00900321a040ba80f100121a1c029400980120274014909b28da245204ec009013a299c1ca409d8032198c33081b900120e640784009813a1a0c0558009038613f2055c029013a08e436380ab0cc2198c04580af0dbe152403780f7274e02dc73c40af805208e436380ab005a022c36986a716ce0e1473d409d805208e402980290156022c14486c709624e9c7424053815600b4044817e8053) (q (ReplayFast.packedGroup 6 0x94013836706b20d94068830900f204cc4e8898f138a10ac3a14027872a0072012c01d073229d403d89cd0612372200fc0231565007608b800b14ea272403d80fc802b10ac08b40138c021eca007d23b0f221e1c3a2834f09de1a640a6892108ee1d1a002c015000a4d0498b822f0159001600a93412196001493d95310ad202a4264803d21a619340dc946b02da212a002c023000a00549a0931704a100169a0931700260fd42b480a90092085c13e828321961ce44e981a70de202440dc800f05de4d2421a864b031e355c29f8004802701342b480a900264d04343886110ba007401180cf04fa02ac019839923ea0dda00ec6870b0a0c6424f808301221762009d3172682013428d8024801f15a457f8204800f00740038013003a1b1c11c8023003e4cc45f1858b001a003a00fc0230026007402886c722860b3c8144013804e00743638239016a00b40268ef5006e014400f805d002500de00e86c704723c146d7802726623be48948a950f2e11b43878f0101d621e46a190571df5007e6d78001234631fc77c801f00361e5c019870f018a00c465c8efa804f0074003801d00463c1c3638027266233cc7f0402781623efa00ec0212682000401b8687004600c420080410072009c00785091df636bc7828ef91e16012c1f4801d272900e69a080010d0e00e2020d3410d0e008c419822d04ea04dc10b83a72286075c55c90970d7e0a0c0458164806f00dc0008687268200cc00d8039a9f601048d18225004640a435e8f52806f1a1c09b81d7005e2ae435f402d8b2600b402b4027801a03141ff400b801652a4044400b80aa026402a800b0032022c4cc8089004e28cc270851102960cbc3f5911d13c205da013c00b00aa00340148b52801705bc01c8089012a015401b8999004e370428987ef214e2a1c0228a3f16be002c4f24045804e2d4c01b8a330112025402a80371332009c6e085130fd64474022859713d10116044809500aa00dc4cc80271b82144c0b780390fde429c54389df001701ac17085a7001500e602a8098806f015404c8169004e022404a8a87004605bc02188f511f2034c56880031d3e2d4ca8586990fd21fbc8898781214e2c3401c804d006e185c05d8063008a0334904823b166e53c418b406382de010c3dd8644808b065c0a8814f008a01a43894027950e018c0138a3300aa0264046815b014200c402680af23fe1264410408d811205bc0e8809500aa026428b87ef214e031c0528b0c804f05bc02a809900aa035404480950a2e1fbc85380c7032e2d3c0b480951742009a044cb5500ab015454380638f7605ba02ac089008600cc011816f003623d40698ad10e02015451991ad074647d483e839f00f6018c5a884231b322cdc5a68bdf0d3618041338beb09961cbc1de855b0ba2062c334808c80ab00cc00d805509de2d3a044c07b0112028c0ec89e11b3d02260449341014d022604480a726621a42053c07b1b99028e28e808980f6010c6eb806382de034c019801b169e138c2778b53146633745a682670e5e1ed425e80631f21020e14985c9038e1aca033c2cd1cf501960118a6c80c70f54142819280b3029c3008709039e0de43c887890f1e1cd43dc881b04ce101ca8880630af2174c2e8852f0b321a54400818b0e1e19a4173404f8c821dba023c6030ef6207c41480470c4d0126004826e80730194051403590520124041802b009d00ce00c8033017a01fc01c808900120a6c25e803480730e6401c800904de0c0201cc0bd08c500d636c8ea31ee100ce05e86d70071009e08082e28047008c010c021004d008e000802100361754021402181160994045807f1cf2432c72e82b7059239dc0378e7a803727c400d80c1060e2d6200dc003171e0e640b0804316b21ddc3c48379003607240018b8f00423724097812b004600cc01a8a4b06ee10145b9927916360294129814b19ba2e2a01ac003005e2e3a019c003171e3ebc0178ba0804705840218b590eee1e440018b8f169253c401980ca8043009c0018b8f004253c401180fb0195008e0308067075601ec10b8e79050e2e52010c20100062e3c0108e79037604dc0ec815910e500860018b8f01f203ec52581d91841006e021801b00422d6438480d916fd008600d8dc900422d240018b8f2276426414381dd1495008600d816100062e3c021806701822d64384877716fe00d43c880590f0e2df466e848708ea4f745c5401b803603045ac401b8086006c30181610eee1e2489088290f1a1dfc959870906fe01ac0e4891b1232036c0108e110aa215ec2d9875f004614ba06dc16100861ddc3c887450f1a1cf40018b8f0846030c06d832f271247d452540db88460e240018b8f23ea0aca00dc0c116b22c6c16080430e12006c596811501b2086200dc04327d22e1400d8b7c819700bc52540c180060e645c7400381b627c40b080430856246c48c80dd1636000c09a8052800703040b080dd16360294021860301b627c421581d10a1a032c0708673032a04540958b2d00064efa060c0dd1636030406d89f102c2010c09780fb173e292c76c8aea81c327c4021870702c210ac68a8f8281bb030406d82c127c2451c695846281b727c402181610856074468a93bf008a1fb40cd873d0272036607f8b7c81a301ec6e440cda37e00c2060c04302c210ac5ac80c11a2a) (ReplayFast.packedGroup 6 0x839900150006011801300020114003803a8003008c000800f0006006c004801e80070014000c0430016008c000842b0e0e451c01b800f095e0054a8580030fd64474006801b234e02e41e1801c801b002c1ca832f0086008c2578707001a4e34645802f0052009a000c0230016451c00780170066002400082fd003200440038924801f003c011803f00610016011800b228e00dc07d8031004a00b409a8ebb0009003e005800f000600840058023228e00dc276802a8043008c00b801905fa0092007c4af0046003a00fc023123e00d40184011806600f400c400f808200e4007801f0042014c008400180020a3a022c0010cdd010600080b2807f00046924039800202aa01bc001142100d600088f080670004584402f80022afa013c0011575008600088a8803f0004452401d800226ca00dc001138100660008abc802f00044df401380020492008c001136d003e0008ae6800f001c899400b804a000401190f8800b04dc0134001800a004404d80010ace025c0b9834100150016008803a80030044010800104be004c0028033003e432c003803108fe01ec0074013a196001c3484011803a002400b801b000e00440028033006223f4325811f00260f740388018801f0a04007883d0a5a197a00ecc250576006c0088021050e216c1e3822f0cea081c0c082e9005d006e00b85a9219600248958038802f016c10b8037008600d40108057009a00040198217003a3faca4d93830f2e006c3d1953119a210046438016807b002453140398072009201dc6c5001500e6893802c801f003c8d14037801e00fa001d3e1000500d60078f068067003c77c4031801e3c0a016c00f1cb900ae0078f04804f003c6d74025801e3bd200fc00f1e1500760078e048037003c76d4019801e3bea00bc00f1df9004e780800f8036003c00980170d8e042c15d8585004d005e011801919e6005a00cc019000a4cc40284019801e006200dc0130472085c0028017004633ca00bc00f1f420adc7d8400f802e00ac007800500a1005e0078005002608e2007c0170036003c00b8013011608e4612864d11f9003e00b800f003700ac612400f802e004c11c801b042e01fc011800f05fe007200dc4af0d0e009200bc01f00364a6418c90ff205e001c00b802d02d2035c09d816305a9006e00d801f000e004c04088948037004c0f5801f005a06040098123000e005c117820705d2023c0179117002608bc11c801f0116001c074801b064e4d3c00b85a9235a38840188d8503d900be03983cd04f900b603f801fa196007c015c01300161b1c48680278ace021a00fc01b2195007673e82cd1f61006e037864d002623f411c401384d2004c00d904509a1006e00d80131cfa0b4c7e2401382ae004a00dc023198633ca009c013050e008c6618cf31ef100667cb82b7059a39da009ccc300160804009944f191249f49ac831d061a01bc14380210076424c00c8023073202ac661800b00c21bac4c4822d1d5212bc14f401986ee00040b480191eee1db47144019859a39d43b68df480270a1c66180231ee9003e16480668017002c1cc802314da003c0058019013e008c05a8a9902be006c5038893112e48e43a1801d1509003e0118a6d1db2002e4d280b50016072c00f815f001e009c01591e30f1e206c1cf80b7002500ae0058027066e007c007806520fa2a12013c01f005e003e00c8b23140e269400c800b003e057c54e80b50396478c013802b016e2a5466e800f152d00ae005802b19ba52dc1ea84cd152d00ae3c7881b001602d4009c893112e004c549402780322c8c03d815f003e269400c801b000602d400581cb23c61e2489091390f22281c3c38023004e16cc05a80a50396478c3c88735112e1e24890913903d21d14301807d152a0b7c036803520ea031a013c00b069e027422680f2803f027c1c588171db900664d2801f0116002c18380b5006606ac00c8027292a0cbc3c88745140e00cc006802919162a5a013c0331531007e011801906ce29b200ed23706b2046400140158856542c3f880468007000c5868015003a0d6400f401d872a2c34001c01d0a1a003401383890046045c559802b143e5504001800906c227ec90884e100522c52015c0231566007495c801b005613a4589402b803a272401381170856032200ec02b004e00dc0118b17156641f400e402b943e2c4c58b8027022e073c0158a2323c61e3c40d878b10461e443dc87450f1a1cf401b87090202197436484ef001e1b3434b8695028205dc2e98093032e065401680c3031a2722016c6e908f622fc4618b150e3200b201bc01b005700cc58b401380b2004a00ecb0b00460074026811708522c4466e8b15005647d450f402b8d362f9469a84cc803b045c2118b0b066e1a6c3828023039e1de43c887890f1e1cd43dc87811036007430087af180e3e440099125199a0eec45f88c30ba20214015804b0af200dc12087130626037c18b40378ba61a6c10d804f17c9007621a8b10802b00540118b1b17b22aca00ad147143e2c2c1cc801d162e00543a1401d80ee01d401180b31db2017c00e8742805b3374588401d803a29d421580be804f007405f8a74803b085c00e40258596001c42e401d803a272453a806b022d007600f801d14ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30845 : (runProg 6 (evenMask 217) (s30845,get4 s30845 0) p30845).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 23] [30] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h82 h88 h90 h92 h100 h102 h106 h110 h124 h128
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30845 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R (R Z7551 u24 24) u88 88),(R u1 Z3 1)⟩,⟨Z948,(R Z5053 u76 76),Z948,Z948⟩,⟨Z1977,(R Z6067 u70 70),Z1977,Z1977⟩,⟨(R u63 Z2814 63),(R Z6899 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z194,(R Z4164 u106 106),(R Z7845 u110 110),Z194⟩,⟨(R (R Z1127 u70 70) u82 82),Z5244,(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨Z2151,Z6298,Z2151,Z2151⟩,⟨(R u124 Z3099 124),(R (R Z7088 u24 24) u88 88),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u26 Z478 26),Z4550,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1400,Z5408,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6488 u92 92),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3266 63),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z709,(R (R Z4867 u36 36) u100 100),Z709,Z709⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5775 u36 36) u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2622 113),Z6688,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3589,(R (R Z7405 u24 24) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3832,(R Z7568 u92 92),(R u65 Z30 65)⟩,⟨Z979,Z5099,Z979,Z979⟩,⟨Z2029,(R (R Z6116 u24 24) u88 88),Z2029,Z2029⟩,⟨(R Z2881 u24 24),(R Z6937 u70 70),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z300,Z4266,Z300,Z300⟩,⟨Z1235,Z5289,Z1235,Z1235⟩,⟨Z2224,(R (R Z6363 u24 24) u88 88),Z2224,Z2224⟩,⟨(R u127 Z3151 127),(R Z7107 u92 92),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4632,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,(R Z5601 u106 106),Z1482,Z1482⟩,⟨(R Z2505 u128 128),Z6548,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3357,(R (R Z7235 u82 82) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z742 79),(R Z4924 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5838 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2680,Z6735,Z2680,Z2680⟩,⟨Z3641,(R (R Z7491 u24 24) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R Z7643 u92 92),(R u65 Z65 65)⟩,⟨Z1046,(R (R Z5149 u36 36) u100 100),Z1046,Z1046⟩,⟨(R u102 Z2070 102),Z6159,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u49 Z2927 49),(R (R Z6972 u70 70) u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z354,(R (R Z4330 u36 36) u100 100),Z354,Z354⟩,⟨(R u26 Z1295 26),Z5352,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2295,(R (R Z6384 u24 24) u88 88),Z2295,Z2295⟩,⟨Z3196,Z7152,Z3196,Z3196⟩⟩,⟨⟨Z591,Z4712,Z591,Z591⟩,⟨Z1509,Z5660,Z1509,Z1509⟩,⟨(R u113 Z2533 113),Z6596,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3451,(R Z7277 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z759 15),(R Z4951 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1786 u36 36),Z5910,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2733 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3692,(R (R (R Z7510 u24 24) u88 88) u92 92),Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4082 u36 36) u76 76) u100 100),Z7726,Z141⟩,⟨Z1081,Z5186,Z1081,Z1081⟩,⟨(R Z2134 u106 106),(R Z6207 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u124 Z2992 124),(R Z7043 u82 82),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4474 u36 36) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1356,(R (R (R Z5375 u36 36) u100 100) u106 106),Z1356,Z1356⟩,⟨Z2352,Z6411,Z2352,Z2352⟩,⟨(R (R Z3229 u110 110) u128 128),(R Z7186 u82 82),(R (R Z3229 u110 110) u128 128),(R (R Z3229 u110 110) u128 128)⟩⟩,⟨⟨(R u79 Z658 79),Z4781,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1535,Z5743,Z1535,Z1535⟩,⟨(R u49 Z2550 49),(R Z6638 u110 110),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3501,(R (R Z7310 u24 24) u88 88),Z3501,Z3501⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5005 u76 76) u106 106),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u102 Z1900 102),(R Z6015 u110 110),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 Z2782 102),(R Z6818 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3745,(R (R Z7528 u24 24) u88 88),Z3745,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3810,(R (R Z7556 u24 24) u88 88),(R u1 Z18 1)⟩,⟨Z952,(R Z5066 u106 106),Z952,Z952⟩,⟨Z2003,(R Z6080 u70 70),Z2003,Z2003⟩,⟨(R u127 Z2837 127),(R (R Z6906 u70 70) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4180,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1142,Z5260,Z1142,Z1142⟩,⟨Z2155,Z6322,Z2155,Z2155⟩,⟨(R (R u124 Z3118 124) u128 128),(R (R Z7092 u24 24) u88 88),(R (R u124 Z3118 124) u128 128),(R (R u124 Z3118 124) u128 128)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z4564 u36 36) u100 100) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1408 26),Z5414,(R u26 Z1408 26),(R u26 Z1408 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6504,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3273 63),(R (R (R Z7213 u24 24) u82 82) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4897,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1606,(R (R Z5780 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2633 113),Z6706,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3614,(R (R Z7409 u24 24) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3861,(R Z7577 u92 92),Z35⟩,⟨Z986,Z5130,Z986,Z986⟩,⟨Z2040,Z6130,Z2040,Z2040⟩,⟨(R Z2885 u24 24),(R (R (R (R Z6947 u24 24) u70 70) u88 88) u92 92),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4275 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1280,Z5303,Z1280,Z1280⟩,⟨Z2238,(R (R Z6368 u24 24) u88 88),Z2238,Z2238⟩,⟨(R u127 Z3162 127),(R Z7113 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z573,(R Z4652 u106 106),Z573,Z573⟩,⟨Z1496,(R (R Z5613 u36 36) u100 100),Z1496,Z1496⟩,⟨(R u49 Z2514 49),(R Z6555 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3376,(R (R Z7244 u82 82) u110 110),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4930 u76 76) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5844 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2688 124),Z6746,(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3651,(R (R Z7498 u24 24) u88 88),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3986,(R Z7651 u92 92),(R u1 Z91 1)⟩,⟨Z1053,(R (R Z5154 u36 36) u100 100),Z1053,Z1053⟩,⟨(R Z2081 u100 100),(R (R (R Z6178 u24 24) u82 82) u88 88),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2943 113),(R Z6987 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z379 u24 24),Z4368,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u26 Z1299 26),Z5358,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2304,(R (R Z6390 u24 24) u88 88),Z2304,Z2304⟩,⟨Z3200,(R Z7159 u110 110),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z621 15),(R Z4740 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u26 Z1513 26),(R (R Z5671 u36 36) u100 100),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u113 Z2537 113),Z6607,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3460,(R Z7282 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z763 15),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1808,Z5970,Z1808,Z1808⟩,⟨(R u113 Z2744 113),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3701,(R (R Z7515 u24 24) u88 88),Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z153,(R Z4106 u76 76),(R Z7759 u110 110),Z153⟩,⟨Z1085,Z5196,Z1085,Z1085⟩,⟨Z2139,(R Z6216 u82 82),Z2139,Z2139⟩,⟨(R u63 Z3030 63),(R Z7048 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4496,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,(R (R Z5379 u36 36) u100 100),Z1381,Z1381⟩,⟨Z2360,Z6428,Z2360,Z2360⟩,⟨(R u63 Z3238 63),(R Z7194 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z671,Z4796,Z671,Z671⟩,⟨Z1542,(R (R (R Z5761 u36 36) u100 100) u106 106),Z1542,Z1542⟩,⟨(R u113 Z2570 113),Z6648,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3519,(R (R Z7318 u24 24) u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R (R Z5014 u36 36) u76 76) u100 100) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1907 102),Z6023,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u102 Z2789 102),(R Z6870 u110 110),(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3758,(R (R Z7532 u24 24) u88 88),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R (R Z7560 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z966,(R (R Z5078 u36 36) u100 100),Z966,Z966⟩,⟨Z2010,(R Z6091 u70 70),Z2010,Z2010⟩,⟨(R u127 Z2847 127),(R (R Z6910 u70 70) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z244 u70 70),Z4210,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1168,Z5267,Z1168,Z1168⟩,⟨Z2191,(R (R Z6350 u24 24) u88 88),Z2191,Z2191⟩,⟨(R (R u124 (R Z3123 u92 92) 124) u128 128),Z7097,(R (R u124 (R Z3123 u92 92) 124) u128 128),(R (R u124 (R Z3123 u92 92) 124) u128 128)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4574 u36 36) u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1465,(R (R Z5465 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2476,Z6534,Z2476,Z2476⟩,⟨Z3320,(R Z7220 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z728 15),(R Z4910 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1630 u24 24),(R (R Z5787 u36 36) u100 100),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2645,(R (R (R Z6717 u24 24) u70 70) u88 88),Z2645,Z2645⟩,⟨Z3618,(R Z7440 u110 110),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,Z7630,(R u1 Z39 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z5137,(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6139,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2897,(R (R (R Z6952 u24 24) u70 70) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R u79 Z335 79),Z4294,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1286 u90 90),Z5311,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2243,(R (R Z6373 u24 24) u88 88),Z2243,Z2243⟩,⟨(R u127 Z3166 127),(R Z7117 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z581,Z4678,Z581,Z581⟩,⟨(R u26 Z1501 26),(R Z5634 u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2525 113),Z6564,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3394,(R Z7252 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z750 79),(R Z4939 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5853,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2706 49),(R Z6751 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3666,(R (R (R Z7502 u24 24) u88 88) u92 92),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4024 u106 106),(R Z7676 u92 92),(R u65 Z116 65)⟩,⟨Z1064,Z5168,Z1064,Z1064⟩,⟨Z2104,(R (R Z6186 u82 82) u92 92),Z2104,Z2104⟩,⟨(R u113 Z2953 113),(R (R Z7023 u70 70) u110 110),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4444 u106 106),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1304 26),(R (R Z5363 u36 36) u100 100),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2340,(R (R Z6395 u24 24) u88 88),Z2340,Z2340⟩,⟨Z3208,(R Z7167 u110 110),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z633 15),Z4757,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u26 Z1517 26),(R (R Z5711 u36 36) u100 100),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2542 49),(R Z6616 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3465,(R (R Z7287 u82 82) u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z767 15),(R Z4965 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1815 u100 100),Z5978,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2755,(R (R Z6799 u24 24) u88 88),Z2755,Z2755⟩,⟨Z3725,(R (R Z7520 u24 24) u88 88),Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z173,Z4126,(R Z7792 u110 110),Z173⟩,⟨Z1095,Z5203,Z1095,Z1095⟩,⟨Z2143,(R Z6227 u82 82),Z2143,Z2143⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z7052 u82 82),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4510,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1389 u92 92),(R Z5397 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2369 u38 38),Z6446,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3254 127),(R Z7199 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z690,(R (R Z4849 u36 36) u100 100),Z690,Z690⟩,⟨(R Z1549 u90 90),(R (R Z5765 u36 36) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R Z2593 u82 82),(R Z6660 u110 110),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3527,(R Z7341 u92 92),Z3527,Z3527⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5020 u36 36) u76 76) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1953 102),(R Z6044 u70 70),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 Z2793 102),(R (R Z6884 u70 70) u82 82),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3762,(R (R Z7541 u24 24) u88 88),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3827,(R (R Z7564 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z972,Z5085,Z972,Z972⟩,⟨Z2024,(R Z6102 u82 82),Z2024,Z2024⟩,⟨Z2855,(R (R Z6914 u70 70) u82 82),Z2855,Z2855⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4216 u36 36) u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1177 u88 88),(R (R Z5273 u36 36) u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2217,(R (R (R Z6356 u24 24) u88 88) u92 92),Z2217,Z2217⟩,⟨(R u63 Z3127 63),(R Z7103 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4585 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1478,(R (R Z5470 u36 36) u100 100),Z1478,Z1478⟩,⟨Z2498,Z6539,Z2498,Z2498⟩,⟨Z3326,(R (R Z7227 u82 82) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z734 15),(R Z4917 u76 76),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),Z5823,(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,⟨(R (R Z2671 u36 36) u60 60),(R (R Z6727 u70 70) u110 110),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3633,Z7481,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R (R Z7639 u92 92) u110 110),(R u1 Z43 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z5143,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨(R u102 Z2060 102),Z6147,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R (R Z2910 u88 88) u128 128),(R (R (R Z6956 u24 24) u70 70) u88 88),(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z344 79),Z4310,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1291 26),(R Z5345 u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨(R (R Z2263 u36 36) u60 60),(R (R Z6379 u24 24) u88 88),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨Z3186,(R Z7133 u110 110),Z3186,Z3186⟩⟩,⟨⟨Z587,Z4698,Z587,Z587⟩,⟨(R u26 Z1505 26),Z5655,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2529 113),(R Z6587 u110 110),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3432,(R (R Z7261 u82 82) u110 110),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z754 79),(R Z4944 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5863,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2719 49),(R Z6759 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3686,(R (R (R Z7506 u24 24) u88 88) u92 92),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4060 u76 76),(R (R Z7682 u92 92) u110 110),(R u65 Z127 65)⟩,⟨Z1072,(R Z5175 u106 106),Z1072,Z1072⟩,⟨Z2128,(R Z6196 u82 82),Z2128,Z2128⟩,⟨Z2961,(R (R Z7033 u70 70) u110 110),Z2961,Z2961⟩⟩,⟨⟨Z406,Z4458,Z406,Z406⟩,⟨(R u26 Z1311 26),Z5369,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2345 u110 110),(R Z6402 u92 92),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R (R Z3224 u110 110) u128 128),Z7171,(R (R Z3224 u110 110) u128 128),(R (R Z3224 u110 110) u128 128)⟩⟩,⟨⟨(R u79 Z647 79),Z4768,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1528,(R (R Z5716 u36 36) u100 100),Z1528,Z1528⟩,⟨(R u49 Z2546 49),Z6630,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3491,(R Z7292 u82 82),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z788 79),(R Z4990 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1893 u38 38),Z5999,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2777 u38 38),(R (R Z6803 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3735,(R (R Z7524 u24 24) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4142,(R Z7833 u110 110),(R Z190 u100 100)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R Z5237 u36 36) u100 100),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2147,(R Z6280 u110 110),Z2147,Z2147⟩,⟨(R u127 Z3057 127),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,(R (R Z4515 u36 36) u100 100),Z459,Z459⟩,⟨(R u26 Z1395 26),(R Z5402 u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R Z2374 u38 38),(R Z6472 u92 92),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u127 Z3259 127),(R (R (R Z7205 u24 24) u82 82) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,(R (R Z4862 u36 36) u100 100),Z695,Z695⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),Z6672,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3539,(R (R Z7400 u24 24) u88 88),Z3539,Z3539⟩⟩,⟨⟨Z922,(R Z5043 u76 76),Z922,Z922⟩,⟨(R (R u102 (R Z1972 u70 70) 102) u110 110),(R Z6052 u70 70),(R (R u102 (R Z1972 u70 70) 102) u110 110),(R (R u102 (R Z1972 u70 70) 102) u110 110)⟩,⟨(R u102 Z2798 102),(R Z6892 u70 70),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3767,(R (R Z7547 u24 24) u88 88),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3794,(R (R Z7552 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z949,Z5061,Z949,Z949⟩,⟨Z1978,(R Z6072 u70 70),Z1978,Z1978⟩,⟨(R u63 Z2815 63),(R (R Z6902 u70 70) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4168,Z7848,(R u1 Z200 1)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),Z5246,(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2152,Z6308,Z2152,Z2152⟩,⟨(R u124 Z3100 124),(R (R Z7089 u24 24) u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R Z4560 u36 36) u100 100),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1402,Z5409,Z1402,Z1402⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6492 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3267 63),(R (R (R Z7210 u24 24) u82 82) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z718 u70 70),(R Z4884 u106 106),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5776 u36 36) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),(R Z6691 u110 110),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3591,(R (R Z7406 u24 24) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3847,(R Z7571 u92 92),(R u65 Z31 65)⟩,⟨Z980,Z5101,Z980,Z980⟩,⟨Z2030,Z6118,Z2030,Z2030⟩,⟨(R Z2882 u24 24),(R Z6941 u70 70),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u15 Z305 15),Z4270,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u26 Z1236 26),(R Z5292 u106 106),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2225,(R (R Z6364 u24 24) u88 88),Z2225,Z2225⟩,⟨(R u127 Z3152 127),(R Z7108 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4634,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,Z5607,Z1490,Z1490⟩,⟨(R u49 Z2509 49),Z6551,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3359,(R (R Z7236 u82 82) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z743 79),(R Z4926 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5839 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2682 124),Z6739,(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3642,(R (R Z7493 u24 24) u88 88),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3899 u76 76),(R Z7646 u92 92),(R u65 Z70 65)⟩,⟨Z1048,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1048,Z1048⟩,⟨(R u102 Z2071 102),Z6163,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u49 Z2930 49),(R (R (R Z6978 u70 70) u92 92) u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z366,(R (R Z4331 u36 36) u100 100),Z366,Z366⟩,⟨(R u26 Z1296 26),(R (R Z5353 u36 36) u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2300,(R (R (R Z6386 u24 24) u88 88) u110 110),Z2300,Z2300⟩,⟨Z3197,(R Z7154 u110 110),Z3197,Z3197⟩⟩,⟨⟨Z618,Z4720,Z618,Z618⟩,⟨Z1510,(R (R (R Z5665 u36 36) u100 100) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2534 113),Z6598,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3452,(R Z7278 u82 82),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z760 15),(R Z4953 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1787 u36 36),(R Z5955 u70 70),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2738 113),Z6777,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3694,(R (R (R Z7511 u24 24) u88 88) u92 92),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z146,(R (R (R Z4084 u36 36) u76 76) u100 100),Z7754,Z146⟩,⟨Z1082,Z5187,Z1082,Z1082⟩,⟨Z2135,(R Z6211 u82 82),Z2135,Z2135⟩,⟨(R u124 Z3002 124),(R Z7045 u82 82),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4476 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1361,(R (R Z5376 u36 36) u100 100),Z1361,Z1361⟩,⟨Z2354,Z6412,Z2354,Z2354⟩,⟨(R u63 Z3232 63),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4789 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1536,Z5746,Z1536,Z1536⟩,⟨(R u49 Z2551 49),(R Z6639 u110 110),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3505,(R (R Z7313 u24 24) u88 88),Z3505,Z3505⟩⟩,⟨⟨Z811,(R Z5008 u76 76),Z811,Z811⟩,⟨(R u102 Z1901 102),(R Z6016 u110 110),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2783,(R Z6819 u92 92),Z2783,Z2783⟩,⟨Z3746,(R (R Z7529 u24 24) u88 88),Z3746,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3811,(R (R (R Z7557 u24 24) u88 88) u110 110),(R u65 Z19 65)⟩,⟨Z961,Z5068,Z961,Z961⟩,⟨Z2004,(R Z6083 u70 70),Z2004,Z2004⟩,⟨(R u127 Z2840 127),(R (R Z6907 u70 70) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4186,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1153 u24 24),(R Z5261 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2156,(R Z6336 u110 110),Z2156,Z2156⟩,⟨(R (R u124 (R Z3119 u92 92) 124) u128 128),(R (R Z7093 u24 24) u88 88),(R (R u124 (R Z3119 u92 92) 124) u128 128),(R (R u124 (R Z3119 u92 92) 124) u128 128)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4568 u36 36) u100 100),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1411,(R (R Z5444 u36 36) u100 100),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6512,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3274 63),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z723 u70 70) u110 110),(R Z4904 u76 76),(R (R Z723 u70 70) u110 110),(R (R Z723 u70 70) u110 110)⟩,⟨(R Z1627 u24 24),(R (R Z5782 u36 36) u100 100),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6713 u70 70),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3615,(R (R Z7410 u24 24) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R Z7584 u110 110),(R u1 Z36 1)⟩,⟨Z990,(R Z5131 u106 106),Z990,Z990⟩,⟨Z2050,Z6131,Z2050,Z2050⟩,⟨Z2886,(R (R (R Z6948 u24 24) u70 70) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4276 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1282 u90 90),Z5306,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2240,(R (R Z6370 u24 24) u88 88),Z2240,Z2240⟩,⟨(R u127 Z3163 127),(R (R Z7114 u92 92) u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z574,(R Z4653 u106 106),Z574,Z574⟩,⟨Z1497,(R (R Z5614 u36 36) u100 100),Z1497,Z1497⟩,⟨(R u49 Z2515 49),(R Z6556 u110 110),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3378,(R Z7245 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z747 79),(R Z4931 u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,(R Z5846 u106 106),Z1712,Z1712⟩,⟨(R u124 Z2691 124),Z6747,(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3661,(R (R Z7499 u24 24) u88 88),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4002,(R Z7665 u92 92),(R u1 Z92 1)⟩,⟨Z1057,(R (R Z5156 u36 36) u100 100),Z1057,Z1057⟩,⟨Z2084,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2084,Z2084⟩,⟨(R u113 Z2946 113),(R (R Z6988 u70 70) u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z386,Z4422,Z386,Z386⟩,⟨(R u26 Z1301 26),Z5359,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2318,(R (R Z6391 u24 24) u88 88),Z2318,Z2318⟩,⟨Z3201,Z7162,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1514,(R Z5689 u106 106),Z1514,Z1514⟩,⟨(R u113 Z2538 113),Z6608,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3462,(R (R Z7283 u82 82) u110 110),Z3462,Z3462⟩⟩,⟨⟨(R u15 Z764 15),(R Z4958 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1812 u100 100),(R (R Z5973 u24 24) u88 88),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2745 113),(R (R Z6795 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3703,(R (R Z7517 u24 24) u88 88),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z158,(R Z4120 u76 76),Z7762,Z158⟩,⟨Z1086,Z5197,Z1086,Z1086⟩,⟨Z2140,(R (R Z6219 u82 82) u110 110),Z2140,Z2140⟩,⟨(R u63 Z3031 63),(R (R Z7049 u82 82) u110 110),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4500,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R (R Z5381 u36 36) u100 100),Z1382,Z1382⟩,⟨Z2361,Z6432,Z2361,Z2361⟩,⟨(R u63 Z3239 63),(R Z7195 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z686,(R (R Z4803 u36 36) u100 100),Z686,Z686⟩,⟨Z1546,(R (R Z5762 u36 36) u100 100),Z1546,Z1546⟩,⟨(R u113 Z2572 113),Z6652,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3521,Z7321,Z3521,Z3521⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5015 u36 36) u76 76) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,(R Z6031 u70 70),Z1911,Z1911⟩,⟨Z2790,Z6873,Z2790,Z2790⟩,⟨Z3759,(R (R Z7533 u24 24) u88 88),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u65 Z23 65)⟩,⟨Z967,Z5080,Z967,Z967⟩,⟨Z2015,(R Z6095 u70 70),Z2015,Z2015⟩,⟨(R u127 Z2849 127),(R (R Z6911 u70 70) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z249,(R (R Z4213 u36 36) u100 100),Z249,Z249⟩,⟨Z1171,(R (R Z5269 u36 36) u100 100),Z1171,Z1171⟩,⟨Z2192,(R (R Z6352 u24 24) u88 88),Z2192,Z2192⟩,⟨Z3124,Z7100,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4576 u36 36) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1469,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1469,Z1469⟩,⟨Z2477,Z6535,Z2477,Z2477⟩,⟨Z3321,(R Z7224 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z4911 u36 36) u76 76) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1631 u24 24),(R Z5818 u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2647,(R (R Z6719 u70 70) u92 92),Z2647,Z2647⟩,⟨Z3619,Z7459,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,Z7631,(R u1 Z40 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z5138 u36 36) u100 100),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2054 u38 38),Z6140,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R Z2906 u128 128),(R (R (R Z6953 u24 24) u70 70) u88 88),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u79 Z340 79),Z4296,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,(R (R Z5317 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2246,(R (R Z6374 u24 24) u88 88),Z2246,Z2246⟩,⟨Z3175,Z7123,Z3175,Z3175⟩⟩,⟨⟨Z582,Z4680,Z582,Z582⟩,⟨Z1502,(R Z5637 u106 106),Z1502,Z1502⟩,⟨(R u113 Z2526 113),Z6568,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,(R (R Z7253 u82 82) u110 110),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),(R Z4940 u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1736 u36 36),Z5856,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2707 49),(R (R Z6752 u82 82) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3668,(R (R (R Z7503 u24 24) u88 88) u92 92),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4032,(R Z7677 u92 92),(R u65 Z117 65)⟩,⟨Z1065,(R Z5172 u106 106),Z1065,Z1065⟩,⟨Z2108,(R Z6192 u82 82),Z2108,Z2108⟩,⟨(R u113 Z2955 113),(R Z7026 u70 70),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z4446,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u26 Z1305 26),Z5365,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R Z2342 u110 110),(R (R Z6398 u24 24) u88 88),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3210,(R Z7168 u110 110),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4758 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u26 Z1518 26),(R (R Z5712 u36 36) u100 100),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2543 49),Z6619,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3467,(R (R Z7289 u82 82) u110 110),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z768 15),(R (R (R Z4981 u36 36) u76 76) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1817,Z5986,Z1817,Z1817⟩,⟨Z2764,(R (R Z6800 u24 24) u88 88),Z2764,Z2764⟩,⟨Z3726,(R (R Z7521 u24 24) u88 88),Z3726,Z3726⟩⟩⟩,⟨⟨⟨Z179,Z4128,(R Z7819 u110 110),Z179⟩,⟨Z1096,Z5204,Z1096,Z1096⟩,⟨Z2144,(R Z6228 u82 82),Z2144,Z2144⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z7064 u110 110),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4512,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1390 u92 92),(R Z5398 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2370 u38 38),(R Z6450 u92 92),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3255 127),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z691,Z4855,Z691,Z691⟩,⟨Z1550,(R (R Z5767 u36 36) u100 100),Z1550,Z1550⟩,⟨Z2594,Z6663,Z2594,Z2594⟩,⟨Z3531,Z7353,Z3531,Z3531⟩⟩,⟨⟨(R u26 Z875 26),(R (R Z5037 u76 76) u106 106),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u102 Z1956 102),(R (R (R Z6046 u24 24) u70 70) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2795 102),(R Z6886 u70 70),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3763,(R (R (R Z7542 u24 24) u88 88) u110 110),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3829,(R (R Z7565 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z973,Z5087,Z973,Z973⟩,⟨Z2025,(R Z6103 u82 82),Z2025,Z2025⟩,⟨Z2859,(R (R Z6920 u70 70) u92 92),Z2859,Z2859⟩⟩,⟨⟨(R Z271 u38 38),Z4238,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z5274 u36 36) u100 100),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2218,(R (R Z6358 u24 24) u88 88),Z2218,Z2218⟩,⟨(R u63 Z3128 63),Z7104,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4587 u36 36) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1479,(R (R Z5472 u36 36) u100 100),Z1479,Z1479⟩,⟨(R (R Z2501 u110 110) u128 128),Z6540,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3327,(R (R Z7231 u82 82) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z735 15),(R Z4918 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5824,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2672 u36 36) u60 60),(R Z6729 u70 70),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3635,Z7486,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R Z7640 u92 92),(R u1 Z44 1)⟩,⟨Z1023,Z5144,Z1023,Z1023⟩,⟨Z2064,Z6148,Z2064,Z2064⟩,⟨(R (R Z2911 u88 88) u128 128),(R (R (R Z6957 u24 24) u70 70) u88 88),(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z346 79),Z4312,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1292 26),Z5347,(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R (R Z2266 u36 36) u60 60),(R (R Z6380 u24 24) u88 88),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨Z3189,Z7136,Z3189,Z3189⟩⟩,⟨⟨Z588,Z4700,Z588,Z588⟩,⟨(R u26 Z1506 26),(R Z5656 u106 106),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2530 113),(R Z6588 u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3433,(R Z7263 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4945 u76 76) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,Z5865,Z1765,Z1765⟩,⟨(R u113 Z2727 113),(R (R Z6760 u82 82) u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3689,(R (R (R Z7507 u24 24) u88 88) u92 92),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4070 u76 76),(R (R Z7683 u92 92) u110 110),(R u65 Z128 65)⟩,⟨Z1074,(R Z5177 u106 106),Z1074,Z1074⟩,⟨(R Z2130 u106 106),(R Z6199 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2965,(R Z7034 u70 70),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),Z4466,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1341,Z5370,Z1341,Z1341⟩,⟨Z2347,Z6406,Z2347,Z2347⟩,⟨(R Z3225 u128 128),(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4774 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1529,(R Z5733 u106 106),Z1529,Z1529⟩,⟨(R u49 Z2547 49),Z6631,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3495,Z7296,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z792 79),(R (R (R Z4992 u36 36) u76 76) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1894 u38 38),Z6003,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2778 u38 38),(R (R Z6804 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3739,(R (R Z7525 u24 24) u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4144,Z7836,(R (R Z191 u76 76) u100 100)⟩,⟨(R (R Z1124 u82 82) u88 88),Z5239,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2148,Z6288,Z2148,Z2148⟩,⟨(R u127 Z3061 127),(R (R Z7084 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z4516 u36 36) u100 100),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1396 26),Z5403,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2401,(R Z6474 u92 92),Z2401,Z2401⟩,⟨(R u127 Z3260 127),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z696,(R (R Z4863 u36 36) u100 100),Z696,Z696⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6675 u110 110),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3542,(R (R Z7401 u24 24) u88 88),Z3542,Z3542⟩⟩,⟨⟨Z935,(R Z5047 u76 76),Z935,Z935⟩,⟨(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R Z6054 u70 70) u92 92),(R (R u102 (R Z1974 u70 70) 102) u110 110),(R (R u102 (R Z1974 u70 70) 102) u110 110)⟩,⟨(R u102 Z2799 102),(R Z6895 u70 70),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3769,(R (R (R Z7548 u24 24) u88 88) u110 110),Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R (R (R Z7553 u24 24) u88 88) u110 110),(R u1 Z8 1)⟩,⟨Z950,Z5062,Z950,Z950⟩,⟨Z2001,(R Z6076 u70 70),Z2001,Z2001⟩,⟨(R u63 Z2826 63),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z201 1),Z4172,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1129,(R (R Z5248 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2153,Z6310,Z2153,Z2153⟩,⟨(R u124 Z3105 124),(R (R Z7090 u24 24) u88 88),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z4561 u36 36) u100 100) u106 106),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u26 Z1405 26),Z5411,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6496,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3268 63),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z719 u70 70) u110 110),(R Z4885 u106 106),(R (R Z719 u70 70) u110 110),(R (R Z719 u70 70) u110 110)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5778 u36 36) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),(R Z6695 u110 110),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3595,(R (R (R Z7407 u24 24) u88 88) u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3848,(R Z7573 u92 92),(R u65 Z32 65)⟩,⟨Z984,(R Z5120 u106 106),Z984,Z984⟩,⟨Z2038,(R Z6122 u92 92),Z2038,Z2038⟩,⟨(R Z2883 u24 24),(R (R Z6942 u70 70) u110 110),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4273 u36 36) u100 100),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1274,(R Z5294 u106 106),Z1274,Z1274⟩,⟨Z2236,(R (R Z6366 u24 24) u88 88),Z2236,Z2236⟩,⟨(R u127 Z3153 127),(R Z7111 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4636,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,(R (R (R Z5610 u36 36) u100 100) u106 106),Z1494,Z1494⟩,⟨(R u49 Z2510 49),Z6552,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3372,(R (R Z7237 u82 82) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5842 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u124 Z2684 124),Z6742,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3645,(R (R Z7494 u24 24) u88 88),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3978,(R Z7647 u92 92),(R (R Z87 u70 70) u82 82)⟩,⟨Z1051,(R (R Z5152 u36 36) u100 100),Z1051,Z1051⟩,⟨(R u102 Z2072 102),Z6168,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u49 Z2932 49),(R (R Z6979 u70 70) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4332 u36 36) u100 100),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u26 Z1297 26),Z5355,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2302,(R (R (R Z6387 u24 24) u88 88) u110 110),Z2302,Z2302⟩,⟨Z3198,Z7157,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z619 15),Z4728,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u26 Z1511 26),(R (R Z5668 u36 36) u100 100),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2535 113),Z6602,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3456,(R (R Z7279 u82 82) u110 110),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z761 15),(R Z4954 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1788 u36 36),Z5959,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2739 113),Z6791,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3697,(R (R Z7512 u24 24) u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨Z147,(R Z4098 u76 76),(R Z7755 u110 110),Z147⟩,⟨Z1083,Z5189,Z1083,Z1083⟩,⟨Z2137,(R Z6212 u82 82),Z2137,Z2137⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z7046 u82 82),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u65 Z434 65),Z4484,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1364,(R (R Z5377 u36 36) u100 100),Z1364,Z1364⟩,⟨Z2355,Z6414,Z2355,Z2355⟩,⟨(R u63 Z3234 63),(R Z7191 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4791,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1540,Z5749,Z1540,Z1540⟩,⟨(R u113 Z2568 113),Z6643,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3506,(R (R (R Z7316 u24 24) u88 88) u110 110),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5011 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1905 102),Z6019,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2787 102),(R Z6827 u92 92),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3749,(R (R Z7530 u24 24) u88 88),Z3749,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3813,(R (R Z7558 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z964,Z5069,Z964,Z964⟩,⟨Z2006,(R Z6084 u70 70),Z2006,Z2006⟩,⟨(R u127 Z2841 127),(R (R Z6908 u70 70) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4188,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),Z5264,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2162,Z6343,Z2162,Z2162⟩,⟨(R (R u124 (R Z3120 u92 92) 124) u128 128),(R (R Z7094 u24 24) u88 88),(R (R u124 (R Z3120 u92 92) 124) u128 128),(R (R u124 (R Z3120 u92 92) 124) u128 128)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z4570 u36 36) u100 100),(R (R (R Z511 u76 76) u90 90) u106 106),(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨Z1447,(R (R Z5454 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2454,Z6516,Z2454,Z2454⟩,⟨Z3317,(R (R Z7215 u82 82) u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z726 15),(R Z4905 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1628 u24 24),(R (R Z5783 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2635 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3616,Z7412,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3868,Z7586,(R u1 Z37 1)⟩,⟨Z1006,Z5134,Z1006,Z1006⟩,⟨(R (R Z2051 u36 36) u38 38),Z6132,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨Z2888,(R (R (R Z6949 u24 24) u70 70) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u79 Z331 79),(R Z4288 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1283 u90 90),Z5307,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2241,(R (R Z6371 u24 24) u88 88),Z2241,Z2241⟩,⟨(R u127 Z3164 127),(R Z7115 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z579,(R Z4662 u106 106),Z579,Z579⟩,⟨Z1499,(R (R Z5616 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u49 Z2518 49),Z6559,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3380,(R Z7247 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z748 79),(R Z4933 u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5847 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2696 u100 100),(R Z6749 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3663,(R (R Z7500 u24 24) u88 88),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R Z7672 u92 92),(R u1 Z104 1)⟩,⟨Z1058,(R Z5165 u106 106),Z1058,Z1058⟩,⟨Z2095,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2095,Z2095⟩,⟨(R u113 Z2947 113),(R Z7007 u70 70),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z397,Z4426,Z397,Z397⟩,⟨(R u26 Z1302 26),Z5360,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2319,(R (R Z6392 u24 24) u88 88),Z2319,Z2319⟩,⟨Z3202,(R Z7163 u110 110),Z3202,Z3202⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4744 u76 76) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1515,(R (R Z5709 u36 36) u100 100),Z1515,Z1515⟩,⟨(R u113 Z2540 113),Z6611,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3463,(R Z7285 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z765 15),(R Z4962 u76 76),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1813 u100 100),(R (R Z5974 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2750,(R (R Z6796 u24 24) u88 88),Z2750,Z2750⟩,⟨Z3706,(R (R (R Z7518 u24 24) u88 88) u110 110),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4122,(R Z7765 u110 110),(R Z164 u36 36)⟩,⟨Z1093,(R (R Z5198 u36 36) u100 100),Z1093,Z1093⟩,⟨Z2141,(R (R Z6220 u82 82) u110 110),Z2141,Z2141⟩,⟨(R u63 Z3037 63),(R Z7050 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4502,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1387,Z5393,Z1387,Z1387⟩,⟨Z2364,(R Z6436 u110 110),Z2364,Z2364⟩,⟨(R u63 Z3247 63),(R Z7197 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z688,Z4810,Z688,Z688⟩,⟨(R Z1547 u90 90),(R (R Z5763 u36 36) u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2573 113),Z6656,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3524,(R Z7332 u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5017 u36 36) u76 76) u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1923,(R (R Z6036 u70 70) u82 82),Z1923,Z1923⟩,⟨(R u102 Z2791 102),(R Z6879 u110 110),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3760,(R (R (R Z7535 u24 24) u88 88) u110 110),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3823,(R (R (R Z7562 u24 24) u88 88) u110 110),(R u65 Z24 65)⟩,⟨Z969,(R Z5081 u106 106),Z969,Z969⟩,⟨Z2016,(R Z6096 u70 70),Z2016,Z2016⟩,⟨(R u127 Z2850 127),(R (R Z6912 u70 70) u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z261,(R (R Z4214 u36 36) u100 100),Z261,Z261⟩,⟨Z1174,(R (R (R Z5270 u36 36) u100 100) u106 106),Z1174,Z1174⟩,⟨Z2193,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2193,Z2193⟩,⟨(R u63 Z3125 63),Z7101,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4578 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1470,(R (R Z5468 u36 36) u100 100),Z1470,Z1470⟩,⟨Z2478,Z6536,Z2478,Z2478⟩,⟨Z3324,(R Z7225 u82 82),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4914 u76 76) u106 106),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),(R Z5819 u106 106),(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z6721 u70 70),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3620,Z7466,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R Z7633 u92 92),(R u1 Z41 1)⟩,⟨(R (R Z1020 u82 82) u92 92),Z5140,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨(R u102 Z2058 102),Z6142,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R (R Z2907 u88 88) u128 128),(R (R (R Z6954 u24 24) u70 70) u88 88),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z341 79),Z4298,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1289 26),Z5323,(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2249,(R (R Z6375 u24 24) u88 88),Z2249,Z2249⟩,⟨Z3177,Z7131,Z3177,Z3177⟩⟩,⟨⟨Z585,Z4692,Z585,Z585⟩,⟨Z1503,Z5639,Z1503,Z1503⟩,⟨(R u113 Z2527 113),Z6571,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,(R Z7254 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z752 79),(R Z4941 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1737 u38 38),Z5857,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2712 49),(R Z6753 u82 82),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3680,(R (R (R Z7504 u24 24) u88 88) u92 92),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R (R Z7678 u92 92) u110 110),(R u65 Z118 65)⟩,⟨Z1070,(R Z5173 u106 106),Z1070,Z1070⟩,⟨Z2121,(R Z6194 u82 82),Z2121,Z2121⟩,⟨(R u113 Z2956 113),(R (R Z7027 u70 70) u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4450,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u26 Z1306 26),(R Z5366 u106 106),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨(R Z2343 u110 110),(R (R Z6399 u24 24) u88 88),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3212,(R Z7169 u110 110),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z645 79),(R Z4761 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1519 26),(R (R Z5713 u36 36) u100 100),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2544 49),Z6623,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3488,(R Z7290 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z786 79),(R Z4983 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,Z5990,Z1871,Z1871⟩,⟨Z2768,(R (R Z6801 u24 24) u88 88),Z2768,Z2768⟩,⟨Z3727,(R (R Z7522 u24 24) u88 88),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4138,Z7822,(R Z188 u76 76)⟩,⟨(R Z1100 u24 24),(R (R Z5212 u36 36) u100 100),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2145,(R (R Z6238 u24 24) u88 88),Z2145,Z2145⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R Z7068 u24 24) u88 88),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4513 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1392 u92 92),(R Z5399 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R Z2372 u38 38),(R Z6454 u92 92),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3257 127),(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,(R (R Z4860 u36 36) u100 100),Z692,Z692⟩,⟨(R Z1551 u90 90),(R (R (R Z5768 u36 36) u100 100) u106 106),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u49 Z2595 49),Z6667,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3536,(R (R Z7398 u24 24) u88 88),Z3536,Z3536⟩⟩,⟨⟨Z887,(R (R Z5038 u76 76) u106 106),Z887,Z887⟩,⟨(R u102 Z1962 102),(R (R (R Z6047 u24 24) u70 70) u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2796 102),(R (R (R Z6887 u24 24) u70 70) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3764,(R (R Z7545 u24 24) u88 88),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3830,(R (R Z7566 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z974,Z5091,Z974,Z974⟩,⟨Z2027,(R (R Z6114 u24 24) u88 88),Z2027,Z2027⟩,⟨Z2871,(R (R (R Z6932 u24 24) u70 70) u88 88),Z2871,Z2871⟩⟩,⟨⟨(R Z272 u38 38),Z4250,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1180 u88 88),(R (R Z5276 u36 36) u100 100),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2219,(R (R Z6359 u24 24) u88 88),Z2219,Z2219⟩,⟨(R u63 Z3137 63),Z7105,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4588 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,Z5503,Z1480,Z1480⟩,⟨(R (R Z2503 u110 110) u128 128),Z6543,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3328,(R (R Z7233 u82 82) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z739 15),(R Z4920 u76 76),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5831,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2673 u36 36) u60 60),(R Z6731 u82 82),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3637,(R (R (R Z7489 u24 24) u88 88) u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R Z7641 u92 92),(R u1 Z45 1)⟩,⟨Z1025,Z5145,Z1025,Z1025⟩,⟨Z2065,Z6151,Z2065,Z2065⟩,⟨(R u49 Z2920 49),(R (R (R Z6958 u24 24) u70 70) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z349,Z4324,Z349,Z349⟩,⟨(R u26 Z1293 26),Z5348,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u124 Z2274 124),(R (R Z6382 u24 24) u88 88),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3194,(R Z7141 u110 110),Z3194,Z3194⟩⟩,⟨⟨Z589,Z4706,Z589,Z589⟩,⟨(R u26 Z1507 26),Z5658,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2531 113),Z6591,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3434,(R Z7269 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z757 79),(R Z4946 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1782,(R (R Z5899 u24 24) u88 88),Z1782,Z1782⟩,⟨(R u113 Z2731 113),(R Z6762 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3690,(R (R (R (R Z7508 u24 24) u88 88) u92 92) u110 110),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4074 u76 76),(R (R Z7684 u92 92) u110 110),(R u65 Z129 65)⟩,⟨Z1075,Z5179,Z1075,Z1075⟩,⟨(R Z2131 u106 106),(R Z6203 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u26 Z2984 26),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u1 Z421 1),Z4468,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1343,Z5372,Z1343,Z1343⟩,⟨Z2349,Z6408,Z2349,Z2349⟩,⟨(R (R Z3226 u110 110) u128 128),(R (R Z7176 u82 82) u92 92),(R (R Z3226 u110 110) u128 128),(R (R Z3226 u110 110) u128 128)⟩⟩,⟨⟨(R u79 Z656 79),Z4776,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1530,(R Z5734 u106 106),Z1530,Z1530⟩,⟨(R u49 Z2548 49),Z6632,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3496,(R (R (R Z7308 u24 24) u88 88) u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z793 79),(R (R Z4995 u76 76) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1896 u38 38),Z6011,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2779 u38 38),(R (R Z6805 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3742,(R (R Z7526 u24 24) u88 88),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z4146,(R Z7839 u110 110),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z5240 u106 106),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2149,(R (R Z6294 u24 24) u88 88),Z2149,Z2149⟩,⟨(R u127 Z3062 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z472,Z4534,Z472,Z472⟩,⟨(R u26 Z1397 26),Z5404,(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6476 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z697,(R (R Z4864 u36 36) u100 100),Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6676 u110 110),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3564,(R (R Z7403 u24 24) u88 88),Z3564,Z3564⟩⟩,⟨⟨Z940,(R Z5050 u76 76),Z940,Z940⟩,⟨(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R Z6056 u70 70) u92 92),(R (R u102 (R Z1975 u70 70) 102) u110 110),(R (R u102 (R Z1975 u70 70) 102) u110 110)⟩,⟨Z2801,(R Z6896 u70 70),Z2801,Z2801⟩,⟨Z3773,(R (R Z7549 u24 24) u88 88),Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3800,(R (R Z7555 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z951,(R (R Z5063 u36 36) u100 100),Z951,Z951⟩,⟨Z2002,(R Z6079 u70 70),Z2002,Z2002⟩,⟨(R u127 Z2834 127),(R (R (R Z6905 u70 70) u82 82) u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4176,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1141,(R (R Z5258 u36 36) u100 100),Z1141,Z1141⟩,⟨Z2154,Z6314,Z2154,Z2154⟩,⟨(R u124 Z3111 124),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u124 Z3111 124),(R u124 Z3111 124)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z4563 u36 36) u100 100) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R u26 Z1406 26),Z5412,(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6500,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3272 63),(R (R (R Z7212 u24 24) u82 82) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z4888 u106 106),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5779 u36 36) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z6703,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3613,(R (R Z7408 u24 24) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3854,(R Z7576 u92 92),(R u65 Z34 65)⟩,⟨Z985,(R (R Z5128 u36 36) u100 100),Z985,Z985⟩,⟨Z2039,(R Z6123 u92 92),Z2039,Z2039⟩,⟨(R Z2884 u24 24),(R (R (R Z6946 u24 24) u70 70) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4274 u36 36) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1277,Z5299,Z1277,Z1277⟩,⟨Z2237,(R (R Z6367 u24 24) u88 88),Z2237,Z2237⟩,⟨(R u127 Z3154 127),(R Z7112 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4648,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1495,(R (R Z5611 u36 36) u100 100),Z1495,Z1495⟩,⟨(R u49 Z2511 49),(R Z6554 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3375,(R Z7243 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z745 79),(R Z4929 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5843 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2686,(R Z6744 u110 110),Z2686,Z2686⟩,⟨Z3649,(R (R (R Z7497 u24 24) u88 88) u110 110),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,Z3980,(R (R Z7648 u92 92) u110 110),Z88⟩,⟨Z1052,(R (R Z5153 u36 36) u100 100),Z1052,Z1052⟩,⟨Z2076,(R Z6176 u82 82),Z2076,Z2076⟩,⟨(R u113 Z2940 113),(R (R Z6980 u70 70) u92 92),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4344 u106 106),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u26 Z1298 26),(R Z5356 u106 106),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2303,(R (R (R Z6388 u24 24) u88 88) u110 110),Z2303,Z2303⟩,⟨Z3199,Z7158,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z620 15),(R Z4733 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u26 Z1512 26),(R (R Z5669 u36 36) u100 100),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2536 113),Z6603,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3458,(R Z7280 u82 82),Z3458,Z3458⟩⟩,⟨⟨(R u15 Z762 15),(R Z4955 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1789 u36 36),(R Z5963 u82 82),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2743 113),(R (R Z6793 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3699,(R (R Z7513 u24 24) u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨Z152,(R Z4100 u76 76),Z7758,Z152⟩,⟨Z1084,Z5195,Z1084,Z1084⟩,⟨Z2138,(R Z6215 u82 82),Z2138,Z2138⟩,⟨Z3018,(R Z7047 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),Z4494,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1366,(R (R Z5378 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2358,Z6420,Z2358,Z2358⟩,⟨(R u63 Z3235 63),(R Z7193 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z669,Z4795,Z669,Z669⟩,⟨Z1541,Z5751,Z1541,Z1541⟩,⟨(R u113 Z2569 113),Z6647,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3517,(R (R Z7317 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5013 u36 36) u76 76) u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1906 102),Z6022,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2788,Z6836,Z2788,Z2788⟩,⟨Z3756,(R (R Z7531 u24 24) u88 88),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3814,(R (R Z7559 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z965,Z5072,Z965,Z965⟩,⟨Z2009,(R (R Z6087 u70 70) u110 110),Z2009,Z2009⟩,⟨(R u127 Z2846 127),(R (R Z6909 u70 70) u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4190,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,Z5265,Z1167,Z1167⟩,⟨Z2189,Z6344,Z2189,Z2189⟩,⟨(R (R u124 (R Z3122 u92 92) 124) u128 128),Z7096,(R (R u124 (R Z3122 u92 92) 124) u128 128),(R (R u124 (R Z3122 u92 92) 124) u128 128)⟩⟩,⟨⟨Z512,(R (R Z4572 u36 36) u100 100),Z512,Z512⟩,⟨Z1464,Z5456,Z1464,Z1464⟩,⟨Z2465,(R Z6520 u110 110),Z2465,Z2465⟩,⟨Z3318,(R Z7216 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z727 15),(R Z4906 u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1629,(R (R Z5785 u36 36) u100 100),Z1629,Z1629⟩,⟨(R u113 Z2636 113),(R Z6716 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3617,(R Z7423 u92 92),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3873,Z7587,(R u1 Z38 1)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z5135,(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6135,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2891,(R (R (R Z6951 u24 24) u70 70) u88 88),Z2891,Z2891⟩⟩,⟨⟨(R u79 Z334 79),Z4290,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1285 u90 90),Z5309,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2242,(R (R Z6372 u24 24) u88 88),Z2242,Z2242⟩,⟨(R u127 Z3165 127),(R Z7116 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z580,Z4676,Z580,Z580⟩,⟨Z1500,(R Z5632 u106 106),Z1500,Z1500⟩,⟨(R u49 Z2524 49),Z6563,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,(R Z7251 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z749 79),(R Z4936 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5849 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2700,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2700,Z2700⟩,⟨Z3665,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4012 u36 36) u100 100),(R Z7673 u92 92),(R u65 Z115 65)⟩,⟨Z1063,Z5167,Z1063,Z1063⟩,⟨Z2096,(R Z6182 u82 82),Z2096,Z2096⟩,⟨(R u113 Z2952 113),(R Z7020 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),(R (R Z4432 u36 36) u100 100),(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨(R u26 Z1303 26),Z5362,(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2338,(R (R Z6394 u24 24) u88 88),Z2338,Z2338⟩,⟨Z3203,Z7166,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z631 15),(R Z4747 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1516,(R (R (R Z5710 u36 36) u100 100) u106 106),Z1516,Z1516⟩,⟨Z2541,(R Z6615 u110 110),Z2541,Z2541⟩,⟨Z3464,(R Z7286 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u15 Z766 15),(R Z4963 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1814 u100 100),(R (R Z5975 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2753,(R (R Z6798 u24 24) u88 88),Z2753,Z2753⟩,⟨Z3710,(R (R Z7519 u24 24) u88 88),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4124,Z7767,(R Z165 u36 36)⟩,⟨Z1094,(R Z5201 u106 106),Z1094,Z1094⟩,⟨Z2142,(R Z6223 u82 82),Z2142,Z2142⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7051 u82 82),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4504,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1388 u92 92),Z5394,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2367,Z6438,Z2367,Z2367⟩,⟨(R u127 Z3253 127),(R (R Z7198 u82 82) u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z689,(R (R Z4828 u36 36) u100 100),Z689,Z689⟩,⟨(R Z1548 u90 90),(R (R Z5764 u36 36) u100 100),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2575 113),(R Z6659 u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3525,(R Z7340 u92 92),Z3525,Z3525⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5018 u36 36) u76 76) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1951 102),(R Z6042 u70 70),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2792,(R Z6880 u110 110),Z2792,Z2792⟩,⟨Z3761,(R (R Z7537 u24 24) u88 88),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3826,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u65 Z25 65)⟩,⟨Z970,Z5084,Z970,Z970⟩,⟨Z2022,(R Z6100 u70 70),Z2022,Z2022⟩,⟨(R u127 Z2852 127),(R (R (R Z6913 u70 70) u82 82) u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z4215 u36 36) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1176 u88 88),(R (R Z5272 u36 36) u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2209,(R (R (R Z6355 u24 24) u88 88) u92 92),Z2209,Z2209⟩,⟨(R u63 Z3126 63),Z7102,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4580 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1471,(R (R Z5469 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2479,Z6538,Z2479,Z2479⟩,⟨Z3325,(R Z7226 u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z732 15),(R Z4916 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z5822 u106 106),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R Z2670 u36 36),(R Z6722 u70 70),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3632,Z7472,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R Z7638 u92 92),(R u1 Z42 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5141 u106 106),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨(R u102 Z2059 102),Z6143,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z2909 u88 88) u128 128),(R (R (R (R Z6955 u24 24) u70 70) u88 88) u110 110),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z343 79),Z4302,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1290 26),Z5341,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2255,(R (R Z6376 u24 24) u88 88),Z2255,Z2255⟩,⟨Z3183,Z7132,Z3183,Z3183⟩⟩,⟨⟨Z586,Z4696,Z586,Z586⟩,⟨Z1504,(R (R Z5653 u36 36) u100 100),Z1504,Z1504⟩,⟨(R u113 Z2528 113),Z6574,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3399,(R Z7256 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z753 79),(R (R (R Z4942 u36 36) u76 76) u100 100),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1757 102),Z5859,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2717 49),(R Z6754 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3684,(R (R (R Z7505 u24 24) u88 88) u92 92),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4058 u76 76),(R Z7681 u92 92),(R u65 Z126 65)⟩,⟨Z1071,(R Z5174 u106 106),Z1071,Z1071⟩,⟨Z2125,(R Z6195 u82 82),Z2125,Z2125⟩,⟨(R u113 Z2958 113),(R Z7029 u70 70),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4456,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u26 Z1308 26),Z5368,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R Z2344 u110 110),(R (R Z6400 u24 24) u88 88),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3221,Z7170,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z646 79),Z4764,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1520,(R (R Z5714 u36 36) u100 100),Z1520,Z1520⟩,⟨(R u49 Z2545 49),Z6624,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3489,(R Z7291 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4984 u76 76) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1892 u38 38),Z5995,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2776 u38 38),(R (R (R Z6802 u24 24) u88 88) u110 110),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3729,(R (R Z7523 u24 24) u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4140,(R Z7829 u110 110),(R (R Z189 u76 76) u100 100)⟩,⟨Z1111,Z5221,Z1111,Z1111⟩,⟨Z2146,Z6252,Z2146,Z2146⟩,⟨(R u127 Z3056 127),(R (R Z7082 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,(R (R Z4514 u36 36) u100 100),Z455,Z455⟩,⟨Z1393,(R Z5400 u106 106),Z1393,Z1393⟩,⟨(R Z2373 u38 38),(R Z6464 u92 92),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3258 127),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z694,(R (R (R Z4861 u36 36) u100 100) u106 106),Z694,Z694⟩,⟨(R Z1552 u90 90),(R (R (R Z5769 u36 36) u100 100) u106 106),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2596 49),Z6668,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3538,(R (R (R Z7399 u24 24) u88 88) u92 92),Z3538,Z3538⟩⟩,⟨⟨Z917,(R (R Z5041 u76 76) u106 106),Z917,Z917⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R (R Z6048 u24 24) u70 70) u88 88),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨Z2797,(R (R Z6889 u70 70) u92 92),Z2797,Z2797⟩,⟨Z3765,(R (R Z7546 u24 24) u88 88),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3831,(R Z7567 u92 92),(R u65 Z29 65)⟩,⟨Z978,(R (R Z5092 u36 36) u100 100),Z978,Z978⟩,⟨Z2028,(R (R Z6115 u24 24) u88 88),Z2028,Z2028⟩,⟨Z2880,(R Z6935 u70 70),Z2880,Z2880⟩⟩,⟨⟨(R Z273 u38 38),Z4262,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1181,Z5288,Z1181,Z1181⟩,⟨Z2223,(R (R Z6362 u24 24) u88 88),Z2223,Z2223⟩,⟨(R u63 Z3140 63),Z7106,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4624 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1481,(R (R Z5598 u36 36) u100 100),Z1481,Z1481⟩,⟨(R (R Z2504 u110 110) u128 128),Z6547,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3352,(R (R (R Z7234 u82 82) u92 92) u110 110),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z741 15),(R Z4921 u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5834,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2678 124),(R (R Z6734 u24 24) u88 88),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3639,(R (R Z7490 u24 24) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,(R Z7642 u92 92),(R u65 Z63 65)⟩,⟨Z1038,Z5147,Z1038,Z1038⟩,⟨Z2066,(R Z6155 u110 110),Z2066,Z2066⟩,⟨(R u49 Z2921 49),(R (R Z6971 u70 70) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z353,(R (R Z4329 u36 36) u100 100),Z353,Z353⟩,⟨(R u26 Z1294 26),Z5351,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R Z6383 u24 24) u88 88),(R (R (R Z2290 u76 76) u100 100) u106 106),(R (R (R Z2290 u76 76) u100 100) u106 106)⟩,⟨Z3195,Z7143,Z3195,Z3195⟩⟩,⟨⟨Z590,Z4708,Z590,Z590⟩,⟨Z1508,Z5659,Z1508,Z1508⟩,⟨(R u113 Z2532 113),Z6595,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3437,(R Z7276 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z758,(R Z4948 u76 76),Z758,Z758⟩,⟨Z1783,Z5902,Z1783,Z1783⟩,⟨(R u113 Z2732 113),(R Z6763 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3691,(R (R (R Z7509 u24 24) u88 88) u92 92),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4078 u76 76),(R Z7723 u110 110),(R u65 Z130 65)⟩,⟨Z1076,Z5183,Z1076,Z1076⟩,⟨(R Z2133 u106 106),(R Z6204 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2986 u60 60),(R (R Z7041 u82 82) u92 92),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u1 Z423 1),Z4470,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1355,(R (R Z5374 u36 36) u100 100),Z1355,Z1355⟩,⟨Z2351,Z6410,Z2351,Z2351⟩,⟨(R (R Z3227 u110 110) u128 128),(R Z7177 u82 82),(R (R Z3227 u110 110) u128 128),(R (R Z3227 u110 110) u128 128)⟩⟩,⟨⟨(R u79 Z657 79),Z4780,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1534,(R Z5737 u106 106),Z1534,Z1534⟩,⟨(R u49 Z2549 49),Z6635,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3498,(R (R Z7309 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5002 u36 36) u76 76) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1899 102),(R Z6013 u110 110),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2781,Z6817,Z2781,Z2781⟩,⟨Z3743,(R (R (R Z7527 u24 24) u88 88) u110 110),Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z4152 u36 36) u100 100),Z7840,(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1126 u70 70) u88 88),Z5243,(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2150,(R (R Z6296 u24 24) u88 88),Z2150,Z2150⟩,⟨(R u127 Z3063 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u26 Z475 26),Z4538,(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1399,Z5405,Z1399,Z1399⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6482 u92 92),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R u127 Z3263 127) u128 128),(R (R (R Z7208 u24 24) u82 82) u88 88),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨Z703,(R (R Z4865 u36 36) u100 100),Z703,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5774 u36 36) u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),Z6684,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3575,(R (R Z7404 u24 24) u88 88),Z3575,Z3575⟩⟩,⟨⟨Z941,(R Z5051 u76 76),Z941,Z941⟩,⟨(R (R u102 (R Z1976 u70 70) 102) u110 110),(R Z6062 u70 70),(R (R u102 (R Z1976 u70 70) 102) u110 110),(R (R u102 (R Z1976 u70 70) 102) u110 110)⟩,⟨Z2806,(R (R Z6897 u70 70) u110 110),Z2806,Z2806⟩,⟨Z3774,(R (R Z7550 u24 24) u88 88),Z3774,Z3774⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30845 ok30845)
