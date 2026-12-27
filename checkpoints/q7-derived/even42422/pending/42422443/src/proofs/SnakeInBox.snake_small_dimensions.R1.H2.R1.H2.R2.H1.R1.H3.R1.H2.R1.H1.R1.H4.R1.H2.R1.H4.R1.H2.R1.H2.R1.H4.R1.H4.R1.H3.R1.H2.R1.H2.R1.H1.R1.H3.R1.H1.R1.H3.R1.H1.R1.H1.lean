import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s28224 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473729) (lf 13556940874) (lf 57349)) (node (lf 100617059377319) (lf 837748699420852240) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832722117) (lf 131954281152576) (lf 14832722117) (lf 14832722117)) (node (lf 16846250155) (lf 7453151213295266594824) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3309929) (lf 8117513256112264724548) (lf 1138699)) (node (lf 129754989961386) (lf 113260167282716) (lf 129754989961386) (lf 129754989961386)) (node (lf 48933972369429) (lf 9127583752) (lf 48933972369429) (lf 48933972369429)) (node (lf 1990771) (lf 950284) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 13087604776) (lf 1220629) (lf 1220629)) (node (lf 135801968418983) (lf 8265123222106065813544) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810525) (lf 122609103093796) (lf 1810525) (lf 1810525)) (node (lf 68726792364093) (lf 936839987327189028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 103914654638229) (lf 1135012667535679552) (lf 103914654638229) (lf 103914654638229)) (node (lf 864795044787617948) (lf 123156980039726) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892515) (lf 1044938474623066172) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 7748515307749944885286) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204363) (lf 3244363) (lf 127558113624156) (lf 1204363)) (node (lf 31338833174537) (lf 113259361976336) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 138552290541646) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726061) (lf 7748398197666958622728) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652990688889487364) (lf 3342709) (lf 990910673062690904) (lf 9887652990688889487364)) (node (lf 1071961176664260750) (lf 6420241649148895789096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135043605) (lf 93464864047116) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781667380) (lf 936830091722522644) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1761431) (lf 981879287706239020) (lf 1761431) (lf 1761431)) (node (lf 32439015923739) (lf 1080958476085526572) (lf 32439015923739) (lf 32439015923739)) (node (lf 16980353243) (lf 1004410480452206634) (lf 16980353243) (lf 16980353243)) (node (lf 1153060608667254972) (lf 15838576676) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 1319067) (lf 113260637093966) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705601568) (lf 963875879145439284) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564549) (lf 1004413780866187334) (lf 7852564549) (lf 7852564549)) (node (lf 3277077) (lf 7674692304856976687146) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3277139) (lf 8117540267814424346674) (lf 4630814725)) (node (lf 32438747504683) (lf 6346436651858344083484) (lf 32438747504683) (lf 32438747504683)) (node (lf 62128917192783) (lf 981897974504915022) (lf 62128917192783) (lf 62128917192783)) (node (lf 7449927727) (lf 74774575775752) (lf 7449927727) (lf 7449927727))) (node (node (lf 13892706439) (lf 774708755769425936) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376418857106) (lf 837761893560385576) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8191327264458147414166) (lf 129749620613132) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577650871) (lf 118757188632596) (lf 16577650871) (lf 16577650871))) (node (node (lf 118757994446984) (lf 117658683621428) (lf 118757994446984) (lf 118757994446984)) (node (lf 9224227823600260169882) (lf 113261241024556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 13556768842) (lf 1827023) (lf 1827023)) (node (lf 2056383) (lf 990895278289027108) (lf 2056383) (lf 2056383))) (node (node (lf 2214830097) (lf 1135026963804553306) (lf 2214830097) (lf 2214830097)) (node (lf 1459221259480481796) (lf 138546787287092) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911047) (lf 122609506091088) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 14093533240) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3342685) (lf 118755041148984) (lf 13356032135)) (node (lf 8633913991695749628042) (lf 95667980976156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1080987069898670224) (lf 1135030259721961556) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13577312605488510992464) (lf 107756703219724) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 936836693155233928) (lf 819744752848519196) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325255864341) (lf 864783493069537320) (lf 64325255864341) (lf 64325255864341)) (node (lf 51133398278219) (lf 990873288258060308) (lf 51133398278219) (lf 51133398278219)) (node (lf 8255135803) (lf 846758101591228436) (lf 8255135803) (lf 8255135803))) (node (node (lf 12550627467) (lf 12483584058) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311917) (lf 9298140892434703007788) (lf 68723839311917) (lf 68723839311917)) (node (lf 9445746397715736690848) (lf 15839256684) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 17249050817) (lf 120954064437284) (lf 17249050817) (lf 17249050817))) (node (node (lf 303139) (lf 7600815242275805528080) (lf 303139) (lf 303139)) (node (lf 1035945575395639430) (lf 9298140897932261146678) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241449) (lf 74770548883464) (lf 15638241449) (lf 15638241449)) (node (lf 3277107) (lf 111063828348996) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 155655) (lf 3178821) (lf 127557308317776) (lf 155655)) (node (lf 127005875314855) (lf 79170474770448) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906513093) (lf 1008911876090396736) (lf 15906513093) (lf 15906513093)) (node (lf 68727060930667) (lf 9127100424) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5033517067) (lf 3244397) (lf 990899677946413124) (lf 5033517067)) (node (lf 15839232173) (lf 131951865233436) (lf 15839232173) (lf 15839232173)) (node (lf 64327135158341) (lf 891787499385962504) (lf 64327135158341) (lf 64327135158341)) (node (lf 7718199347) (lf 129749620293644) (lf 7718199347) (lf 7718199347))) (node (node (lf 83418980840616371454885892) (lf 94568939159596) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1107989974220062870) (lf 783720896652492844) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725718605909) (lf 122610042732580) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792886373586534460) (lf 990885382684229668) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 990879889489084564) (lf 14362894422) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 532543) (lf 8265123225404600696878) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 909834883244310596) (lf 1990851) (lf 1990851)) (node (lf 3195149) (lf 97867943788586) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3359055) (lf 15570206824) (lf 1597587)) (node (lf 57728185999397) (lf 131951059927056) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405666967751) (lf 16107044948) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091565) (lf 103363220307976) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1171471) (lf 3219847) (lf 1171471) (lf 1171471)) (node (lf 32439284441139) (lf 7084324435803647606824) (lf 32439284441139) (lf 32439284441139)) (node (lf 65426781003847) (lf 97862910623756) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 81371645378580) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 1080958479508570156) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648939) (lf 819749695819005996) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101304989) (lf 14966734898) (lf 15101304989) (lf 15101304989)) (node (lf 1007735) (lf 882803388063301668) (lf 1007735) (lf 1007735))) (node (node (lf 1826977) (lf 1080977171206242382) (lf 1826977) (lf 1826977)) (node (lf 140750441922720) (lf 688180) (lf 140750441922720) (lf 140750441922720)) (node (lf 15638241477) (lf 1062958370959122502) (lf 15638241477) (lf 15638241477)) (node (lf 3391773) (lf 103366038880306) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1105927) (lf 3424599) (lf 972880879511109688) (lf 1105927)) (node (lf 102816082665643) (lf 7084306414808068325404) (lf 102816082665643) (lf 102816082665643)) (node (lf 1513271053890756686) (lf 8265105228598277226574) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16175194319) (lf 8117477194329896861704) (lf 16175194319) (lf 16175194319))) (node (node (lf 44531361898509) (lf 864780748316999696) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638579221) (lf 963862685005807656) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 765693306889125908) (lf 1777753) (lf 1777753)) (node (lf 17181884648) (lf 9933062164) (lf 17181884648) (lf 17181884648))) (node (node (lf 3959660571) (lf 138549404860468) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 123156845821996) (lf 35738222026781) (lf 35738222026781)) (node (lf 106389051217826615441096736) (lf 13959422032) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1958111) (lf 1062957271447273508) (lf 1958111) (lf 1958111))) (node (node (lf 6509830161) (lf 1135039058432458864) (lf 6509830161) (lf 6509830161)) (node (lf 125357547602052) (lf 1080987063388209204) (lf 125357547602052) (lf 125357547602052)) (node (lf 15503777959) (lf 1062964968028889170) (lf 15503777959) (lf 15503777959)) (node (lf 3424553) (lf 15838576696) (lf 3424553) (lf 3424553)))) (node (node (node (lf 22541129293829) (lf 3440993) (lf 127551134302264) (lf 22541129293829)) (node (lf 59926403964965) (lf 10469408796) (lf 59926403964965) (lf 59926403964965)) (node (lf 102158438020456222141603906) (lf 9298167937122211463254) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 132507192107241) (lf 990885382684229644) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5570207763) (lf 13087506460) (lf 5570207763) (lf 5570207763)) (node (lf 64324987297813) (lf 11274977320) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733439179) (lf 122606686879780) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 882786898610257940) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 963872585778118714) (lf 1286173) (lf 1286173)) (node (lf 68723570810909) (lf 927837185984856110) (lf 68723570810909) (lf 68723570810909)) (node (lf 942183) (lf 1826932) (lf 942183) (lf 942183)) (node (lf 17248952545) (lf 97867675353126) (lf 17248952545) (lf 17248952545))) (node (node (lf 1368227) (lf 774698304234946576) (lf 1368227) (lf 1368227)) (node (lf 12175256455500754599946) (lf 123157785346106) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255283307) (lf 909801896485683208) (lf 8255283307) (lf 8255283307)) (node (lf 3424567) (lf 120959433146436) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 120960372670546) (lf 1138821)) (node (lf 8486322024707362447522) (lf 100065222246416) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120960239354052) (lf 9298140903429819285568) (lf 120960239354052) (lf 120960239354052)) (node (lf 13429734148749317144620) (lf 936823494652755976) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624369291) (lf 3375473) (lf 945870278742392912) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 8855364982673246896156) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672078421) (lf 990866691188293640) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315699) (lf 945863679390810124) (lf 16846315699) (lf 16846315699))) (node (node (lf 85771907383428) (lf 837764099630121004) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953558569) (lf 837764092583641132) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555767837) (lf 129757338239012) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224653533) (lf 13153894436) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 990895282853224596) (lf 15033983072) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1581247) (lf 864793387331960884) (lf 1581247) (lf 1581247)) (node (lf 1876069) (lf 945863680263340100) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 114360618450986) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409359877) (lf 3211601) (lf 990889780730855474) (lf 1409359877)) (node (lf 128104447402121) (lf 981863889644453904) (lf 128104447402121) (lf 128104447402121)) (node (lf 113813078204559) (lf 131955757547606) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906676909) (lf 114358336749576) (lf 15906676909) (lf 15906676909))) (node (node (lf 5301985295) (lf 3506557) (lf 5301985295) (lf 5301985295)) (node (lf 92487031319406406267060242) (lf 7895981175048344272936) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 103367511432038939215151126) (lf 108858027065356) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023667) (lf 747678909788897300) (lf 2023667) (lf 2023667))) (node (node (lf 10805747849) (lf 11677491246) (lf 10805747849) (lf 10805747849)) (node (lf 138001394393259) (lf 9297996777246626889772) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826911) (lf 12617244732) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 103358120001572) (lf 2105595) (lf 2105595))) (node (node (lf 1826971) (lf 131952334995540) (lf 1826971) (lf 1826971)) (node (lf 680003) (lf 16107044916) (lf 680003) (lf 680003)) (node (lf 7047274567) (lf 945866978798223434) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 120958225186866) (lf 3359007) (lf 3359007)))) (node (node (node (lf 9597689991) (lf 3277145) (lf 972885277557686328) (lf 9597689991)) (node (lf 129205167038635) (lf 8043537106642709839900) (lf 129205167038635) (lf 129205167038635)) (node (lf 16174948559) (lf 9298239990318203011150) (lf 16174948559) (lf 16174948559)) (node (lf 16040911055) (lf 81366276538380) (lf 16040911055) (lf 16040911055))) (node (node (lf 10035389081661512728584) (lf 89619862028304) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 29140480991253) (lf 1134999473396023336) (lf 29140480991253) (lf 29140480991253)) (node (lf 189121973370964) (lf 81370236256276) (lf 189121973370964) (lf 189121973370964)) (node (lf 17181769944) (lf 882786895388934164) (lf 17181769944) (lf 17181769944))) (node (node (lf 6107127819) (lf 864791194952532022) (lf 6107127819) (lf 6107127819)) (node (lf 68723570860085) (lf 8855364991469339918380) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890961617) (lf 14497079384) (lf 123709890961617) (lf 123709890961617)) (node (lf 8658067553) (lf 1044949469739221028) (lf 8658067553) (lf 8658067553))) (node (node (lf 12953329821) (lf 85771570872336) (lf 12953329821) (lf 12953329821)) (node (lf 12027736546106338197510) (lf 12214501430) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621357445551800420) (lf 1044956066809110620) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3391789) (lf 114361826410556) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1188972292932182022) (lf 3539297) (lf 7969876248729490063420) (lf 1188972292932182022)) (node (lf 33538124849165) (lf 7084387479601361141788) (lf 33538124849165) (lf 33538124849165)) (node (lf 1089990970954113218) (lf 127556167467103) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 132507057856721) (lf 13153894412) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013707411) (lf 963859940924637212) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 131952670539816) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510733373595) (lf 1826852) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 7969939277134040809492) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384569869) (lf 1135009371618508858) (lf 51131384569869) (lf 51131384569869)) (node (lf 139101174472891) (lf 7084387489496965791790) (lf 139101174472891) (lf 139101174472891)) (node (lf 1892581) (lf 122607492825138) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 114360350015526) (lf 3187075) (lf 3187075))) (node (node (lf 88253503491431971867082756) (lf 8264916043329066860560) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698537163) (lf 8265123232001670463546) (lf 14698537163) (lf 14698537163)) (node (lf 7181262891) (lf 1044909887320064008) (lf 7181262891) (lf 7181262891)) (node (lf 3326265) (lf 114362497499206) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1138823) (lf 3227975) (lf 120960775323736) (lf 1138823)) (node (lf 1384489) (lf 864770298930003984) (lf 1384489) (lf 1384489)) (node (lf 129757137731780) (lf 117661569302606) (lf 129757137731780) (lf 129757137731780)) (node (lf 139104396091627) (lf 7674593206973476683784) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 24740152582155) (lf 3539313) (lf 8707836095766389784658) (lf 24740152582155)) (node (lf 131403384971407) (lf 8265123215508996046876) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327403610133) (lf 122605478772748) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329300565) (lf 120954064437260) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 5838921751) (lf 927836092177694764) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 94563637559340) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406669852) (lf 1062972118746890278) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153060609606910140) (lf 14093533220) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 221199) (lf 16107724912) (lf 221199) (lf 221199)) (node (lf 1581121) (lf 1080966172666970164) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 1062957271447494724) (lf 7047258149) (lf 7047258149)) (node (lf 3490065) (lf 11409457194) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 846774594265645106) (lf 2483134469)) (node (lf 127554691580040) (lf 8265123208911926280208) (lf 127554691580040) (lf 127554691580040)) (node (lf 8781650092566125297806) (lf 138553095848026) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211051) (lf 127552476479496) (lf 7584211051) (lf 7584211051))) (node (node (lf 13892722831) (lf 3408255) (lf 13892722831) (lf 13892722831)) (node (lf 133603213598867) (lf 9297933724652820332584) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441649815) (lf 115455096930316) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577880279) (lf 103364025614356) (lf 16577880279) (lf 16577880279))) (node (node (lf 87970997764232) (lf 1335348) (lf 87970997764232) (lf 87970997764232)) (node (lf 7010609527555859234970) (lf 8043645201829859950636) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 13289119814) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 129749620293668) (lf 2105535) (lf 2105535))) (node (node (lf 1564815) (lf 1080981569252753494) (lf 1564815) (lf 1564815)) (node (lf 1728707) (lf 1080977167783411764) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 1062960569982378058) (lf 16040927463) (lf 16040927463)) (node (lf 3227941) (lf 13153894456) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3178845) (lf 990906273405468728) (lf 11208351879)) (node (lf 6862972516324592599178) (lf 94568469331996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16175079633) (lf 1008926169741606996) (lf 16175079633) (lf 16175079633)) (node (lf 1974385) (lf 945837291111350284) (lf 1974385) (lf 1974385))) (node (node (lf 87970662170760) (lf 1080953530431176720) (lf 87970662170760) (lf 87970662170760)) (node (lf 33538930286613) (lf 7084387486198430908456) (lf 33538930286613) (lf 33538930286613)) (node (lf 15101272279) (lf 909808494965243924) (lf 15101272279) (lf 15101272279)) (node (lf 8389615707) (lf 1062930883168108564) (lf 8389615707) (lf 8389615707))) (node (node (lf 12550643867) (lf 1008906383028650038) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977645) (lf 1135001672419541036) (lf 35738221977645) (lf 35738221977645)) (node (lf 9445746397716005191888) (lf 14967079004) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 8657838145) (lf 115456506216484) (lf 8657838145) (lf 8657838145))) (node (node (lf 1843361) (lf 9297861653864642740240) (lf 1843361) (lf 1843361)) (node (lf 127007486173319) (lf 927841584434233398) (lf 127007486173319) (lf 127007486173319)) (node (lf 1621357445551783976) (lf 666607512983797768) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3506479) (lf 127555966140476) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9731907717) (lf 3342691) (lf 972880881390387260) (lf 9731907717)) (node (lf 11068532865973856059428) (lf 864776895999770652) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8929206034056095482002) (lf 105012487553032) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1085498367919587536) (lf 14496235532) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12013756563) (lf 774711505823563816) (lf 12013756563) (lf 12013756563)) (node (lf 65424633258023) (lf 1008898681950863400) (lf 65424633258023) (lf 65424633258023)) (node (lf 8191345281055680184474) (lf 122608700391460) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 70926889558109) (lf 972858891157831700) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85837127663780156267462668) (lf 13087801408) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115557073053) (lf 113261375242286) (lf 106115557073053) (lf 106115557073053)) (node (lf 1876131) (lf 122610042732600) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 11141021734) (lf 3285391) (lf 3285391))) (node (node (lf 88255274414894044026257412) (lf 95667175669776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8634058124478159274122) (lf 12885590080) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726059) (lf 81372987424776) (lf 15906726059) (lf 15906726059)) (node (lf 3350935) (lf 129755660517446) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 90117) (lf 3506497) (lf 115462680232016) (lf 90117)) (node (lf 96218610196615) (lf 864770297587728400) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906463941) (lf 138551351017536) (lf 15906463941) (lf 15906463941)) (node (lf 15772246187) (lf 7674512142180183867400) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885787659) (lf 3342697) (lf 945863681672626244) (lf 2885787659)) (node (lf 15839109290) (lf 10469670940) (lf 15839109290) (lf 15839109290)) (node (lf 51132995625029) (lf 14966390792) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679251) (lf 103358120001548) (lf 7852679251) (lf 7852679251))) (node (node (lf 46732801187861) (lf 981877088682983464) (lf 46732801187861) (lf 46732801187861)) (node (lf 855784546461073558) (lf 9298140890235679752232) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332555817045) (lf 115455096930340) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672658288700) (lf 11408850980) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 121506840682645) (lf 13826023502) (lf 121506840682645) (lf 121506840682645)) (node (lf 1135012671898730668) (lf 131953073193006) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1990891) (lf 1062952873400983612) (lf 1990891) (lf 1990891)) (node (lf 3293449) (lf 882796794214907942) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335435) (lf 3260747) (lf 129757136912476) (lf 1335435)) (node (lf 57728185999399) (lf 9664364560) (lf 57728185999399) (lf 57728185999399)) (node (lf 114912858300615) (lf 14362001492) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091621) (lf 8117333079141820743688) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 9887652997286160605194) (lf 3252619) (lf 1062968267100749912) (lf 9887652997286160605194)) (node (lf 1071961176664227982) (lf 774711498374479912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974726246480931749908) (lf 1564684) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13724904574675183108148) (lf 945837291111481364) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12282159251) (lf 981891932693938220) (lf 12282159251) (lf 12282159251)) (node (lf 67623924949035) (lf 1135001672419278892) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853149) (lf 990885382885965866) (lf 14832853149) (lf 14832853149)) (node (lf 1056891) (lf 950308) (lf 1056891) (lf 1056891))) (node (node (lf 1319063) (lf 963883580894396494) (lf 1319063) (lf 1319063)) (node (lf 11806492703664705568800) (lf 981890277923356724) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7852564517) (lf 1004417079401119814) (lf 7852564517) (lf 7852564517)) (node (lf 3293461) (lf 972870985785737258) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000343173) (lf 3342675) (lf 972875383832248370) (lf 10000343173)) (node (lf 58827831894059) (lf 756690502795198492) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750412305) (lf 1008919572671791182) (lf 53331750412305) (lf 53331750412305)) (node (lf 7449731119) (lf 8117414143935113560072) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892968591) (lf 89619861766160) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 864783491727261736) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061571222) (lf 14966226956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577798361) (lf 120956211920916) (lf 16577798361) (lf 16577798361))) (node (node (lf 118757994430600) (lf 123156241842228) (lf 118757994430600) (lf 118757994430600)) (node (lf 1548349) (lf 11543412780) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 14966931530) (lf 1843297) (lf 1843297)) (node (lf 2023663) (lf 103361878130724) (lf 2023663) (lf 2023663))) (node (node (lf 4362346525) (lf 1080987066810892384) (lf 4362346525) (lf 4362346525)) (node (lf 11953940565910645915652) (lf 1008923970718318644) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911015) (lf 972892974609006674) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 14496235576) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 1044956066809086008) (lf 7305658333200028598407)) (node (lf 1417261) (lf 9297942725255005323292) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 1135039055815114836) (lf 1728595) (lf 1728595)) (node (lf 13577380161132323242064) (lf 114354578292748) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 114359947894920) (lf 837759151358033948) (lf 114359947894920) (lf 114359947894920)) (node (lf 33538661720085) (lf 8265006128515753967656) (lf 33538661720085) (lf 33538661720085)) (node (lf 104575551798932480008470554) (lf 1044916484390510612) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599027) (lf 7748515297854340235284) (lf 16980599027) (lf 16980599027))) (node (node (lf 14698111115) (lf 13087752250) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311901) (lf 8855446056262632734764) (lf 68723839311901) (lf 68723839311901)) (node (lf 876645) (lf 15838576735) (lf 876645) (lf 876645)) (node (lf 2105585) (lf 129750157590564) (lf 2105585) (lf 2105585))) (node (node (lf 319523) (lf 756683907872915472) (lf 319523) (lf 319523)) (node (lf 8486466157489704943750) (lf 105565599039546) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175145129) (lf 846751500762972168) (lf 16175145129) (lf 16175145129)) (node (lf 3309875) (lf 114362363281476) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 129756331606096) (lf 155659)) (node (lf 100617059360903) (lf 1008885487811067920) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611409) (lf 1135012667535818816) (lf 15906611409) (lf 15906611409)) (node (lf 68727060930661) (lf 801715503818375176) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11476787339) (lf 3260781) (lf 1062957271984472132) (lf 11476787339)) (node (lf 1433647) (lf 138548935098396) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 909801897895477256) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880275) (lf 936852081955274764) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182981059645553156100) (lf 94562496708652) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9076653868811560468630) (lf 95669054717996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294557) (lf 120952655151140) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067180253) (lf 11945787428) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8117414157133615939732) (lf 14631067738) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 516155) (lf 9298140893534214635566) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 1004413780731969604) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 11408965674) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 15838642284) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 138548129792016) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912858267791) (lf 16912449620) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177901) (lf 107761266884616) (lf 16175177901) (lf 16175177901))) (node (node (lf 1140973575) (lf 3375485) (lf 1140973575) (lf 1140973575)) (node (lf 63225878437907) (lf 94569274638376) (lf 63225878437907) (lf 63225878437907)) (node (lf 65426780905495) (lf 103360468844556) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896951) (lf 91269397528596) (lf 7986896951) (lf 7986896951))) (node (node (lf 10134659209) (lf 1135001675037114412) (lf 10134659209) (lf 10134659209)) (node (lf 103916399648923) (lf 7084387488397454164012) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103322218653) (lf 1564728) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007727) (lf 972875381952888868) (lf 1007727) (lf 1007727))) (node (node (lf 1269911) (lf 1135020366734786638) (lf 1269911) (lf 1269911)) (node (lf 565315) (lf 14362001460) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1062972120894373958) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 107764085456946) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3178841) (lf 990895278289027128) (lf 2617319431)) (node (lf 96218878664843) (lf 92369446043676) (lf 96218878664843) (lf 96218878664843)) (node (lf 1513262256791076880) (lf 8265123242996786741326) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16175194287) (lf 8117504215927661133832) (lf 16175194287) (lf 16175194287))) (node (node (lf 44531361882121) (lf 10939924496) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864371) (lf 981877083783725096) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348821) (lf 12819005460) (lf 53332287348821) (lf 53332287348821)) (node (lf 17181884632) (lf 7231925398996240449556) (lf 17181884632) (lf 17181884632))) (node (node (lf 6107144219) (lf 138546787147828) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 131952938975276) (lf 68723839311931) (lf 68723839311931)) (node (lf 106390194929471084095537184) (lf 14966980688) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1958079) (lf 107759924707364) (lf 1958079) (lf 1958079))) (node (node (lf 6510092321) (lf 6420169578360718196752) (lf 6510092321) (lf 6510092321)) (node (lf 1630279) (lf 1135030259721961524) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 122609640308818) (lf 1908841) (lf 1908841)) (node (lf 3162411) (lf 950328) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740061023700435124228) (lf 3473761) (lf 129750157590584) (lf 9740061023700435124228)) (node (lf 33538124898317) (lf 85767544537116) (lf 33538124898317) (lf 33538124898317)) (node (lf 102158438002440724053245970) (lf 8855446081551400173658) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 132507192107217) (lf 11945787404) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5570453523) (lf 927831143905607708) (lf 5570453523) (lf 5570453523)) (node (lf 93091568025196665124454420) (lf 117659019165736) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 138003542139091) (lf 122606955348004) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 7748569341049868779540) (lf 16846315739) (lf 16846315739))) (node (node (lf 33537050976269) (lf 981886984287633466) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570745373) (lf 95663149187118) (lf 68723570745373) (lf 68723570745373)) (node (lf 942187) (lf 882803389875388466) (lf 942187) (lf 942187)) (node (lf 17248952513) (lf 11140530214) (lf 17248952513) (lf 17248952513))) (node (node (lf 1400995) (lf 7084324422609508073488) (lf 1400995) (lf 1400995)) (node (lf 12175328513094792527882) (lf 131953878499386) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742795) (lf 936823494652559368) (lf 7315742795) (lf 7315742795)) (node (lf 3178809) (lf 127556503011396) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 127557442535506) (lf 1204357)) (node (lf 8486285992611741450374) (lf 819734302656217104) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129756332376260) (lf 9298167925027583557696) (lf 129756332376260) (lf 129756332376260)) (node (lf 13429788193594314407980) (lf 990866690986508296) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13624500363) (lf 3457393) (lf 8560280156475442823248) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 981870486714220572) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076821) (lf 1044909887320743944) (lf 51133264076821) (lf 51133264076821)) (node (lf 16309182643) (lf 107759924707340) (lf 16309182643) (lf 16309182643))) (node (node (lf 1237015) (lf 864785697394393132) (lf 1237015) (lf 1237015)) (node (lf 35737953542185) (lf 864785690750517292) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725987057693) (lf 14966226980) (lf 68725987057693) (lf 68725987057693)) (node (lf 141304224653501) (lf 13288128548) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 270363) (lf 16107044899) (lf 270363) (lf 270363)) (node (lf 1564859) (lf 12482723892) (lf 1564859) (lf 1564859)) (node (lf 7315726437) (lf 1004418178778546244) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 120957688315946) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483101701) (lf 3244369) (lf 1062947375842525234) (lf 2483101701)) (node (lf 11342758024) (lf 1008885487811330064) (lf 11342758024) (lf 11342758024)) (node (lf 131405532717199) (lf 138552827412566) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980484269) (lf 115457848393736) (lf 16980484269) (lf 16980484269))) (node (node (lf 9731956875) (lf 3539325) (lf 9731956875) (lf 9731956875)) (node (lf 102816619585683) (lf 8043555127638289121320) (lf 102816619585683) (lf 102816619585683)) (node (lf 119311441748167) (lf 122608834625548) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023655) (lf 93468420816916) (lf 2023655) (lf 2023655))) (node (node (lf 14563942549) (lf 13087653934) (lf 14563942549) (lf 14563942549)) (node (lf 138001394393243) (lf 105564659515436) (lf 138001394393243) (lf 138001394393243)) (node (lf 794719) (lf 13154902084) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 114354578456612) (lf 2105591) (lf 2105591))) (node (node (lf 1237135) (lf 138549404860500) (lf 1237135) (lf 1237135)) (node (lf 1614019) (lf 16912449588) (lf 1614019) (lf 1614019)) (node (lf 7047274535) (lf 972888576562495562) (lf 7047274535) (lf 7047274535)) (node (lf 3490079) (lf 129754318340146) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10134560903) (lf 3359067) (lf 107759924707384) (lf 10134560903)) (node (lf 102816082649227) (lf 8264898035527627112476) (lf 102816082649227) (lf 102816082649227)) (node (lf 14027448465) (lf 981902372551442516) (lf 14027448465) (lf 14027448465)) (node (lf 16040911023) (lf 9932275724) (lf 16040911023) (lf 16040911023))) (node (node (lf 10035389081661512712200) (lf 963859940119330832) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 64324987412517) (lf 100066832859176) (lf 64324987412517) (lf 64324987412517)) (node (lf 189122443157590) (lf 122605479067668) (lf 189122443157590) (lf 189122443157590)) (node (lf 2056315) (lf 936830091722686484) (lf 2056315) (lf 2056315))) (node (node (lf 6107389979) (lf 12215148598) (lf 6107389979) (lf 6107389979)) (node (lf 33539064438813) (lf 963864884029325356) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345474265) (lf 14496292952) (lf 141302345474265) (lf 141302345474265)) (node (lf 8658067521) (lf 114356994572324) (lf 8658067521) (lf 8658067521))) (node (node (lf 15100813469) (lf 7600761199080276983824) (lf 15100813469) (lf 15100813469)) (node (lf 12027736550504384708614) (lf 123157516910646) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282160193960349040680) (lf 1062970465587028060) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3359023) (lf 115461338054716) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1188972292932182020) (lf 3162467) (lf 882808888842813500) (lf 1188972292932182020)) (node (lf 59927477723173) (lf 102265050841116) (lf 59927477723173) (lf 59927477723173)) (node (lf 981902380672499858) (lf 129755190755423) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 141303419347153) (lf 13288128524) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14161191059) (lf 981874339434151964) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 138549740404776) (lf 65424767508519) (lf 65424767508519)) (node (lf 138003407855819) (lf 122607492284452) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 8117513229723985657876) (lf 16846119099) (lf 16846119099))) (node (node (lf 85837127537679366701088780) (lf 12885426211) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916399599773) (lf 102266258800686) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925349) (lf 122608700391480) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 118758396592166) (lf 3219847) (lf 3219847))) (node (node (lf 88255274414894044227608610) (lf 8855211853688846254096) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15772278987) (lf 9298140900131284402234) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 74774575415304) (lf 16040960235) (lf 16040960235)) (node (lf 3359035) (lf 115462009143366) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 127557845188696) (lf 1204359)) (node (lf 31338833174565) (lf 8265006115321614434320) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695823) (lf 119860592590926) (lf 1695823) (lf 1695823)) (node (lf 16175177963) (lf 93467615510536) (lf 16175177963) (lf 16175177963))) (node (node (lf 15944059559941) (lf 3178869) (lf 972892976018292818) (lf 15944059559941)) (node (lf 131403384938639) (lf 9298140883638609985564) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327672045637) (lf 6375637004) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329169461) (lf 9932406804) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237139) (lf 94568939421740) (lf 1237139) (lf 1237139)) (node (lf 33539064487979) (lf 963864884029063212) (lf 33539064487979) (lf 33539064487979)) (node (lf 12839492374438441861148) (lf 122606687518758) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1153060609606779068) (lf 14496235556) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 778267) (lf 16912449571) (lf 778267) (lf 778267)) (node (lf 11806208975238779568160) (lf 1135009369000722484) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852630117) (lf 1062972120760156228) (lf 7852630117) (lf 7852630117)) (node (lf 3522833) (lf 6936777505910978658346) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630618117) (lf 3162451) (lf 882803391284674610) (lf 4630618117)) (node (lf 127554691580040) (lf 9298140877041540218896) (lf 127554691580040) (lf 127554691580040)) (node (lf 8781650092566125265038) (lf 131956428636256) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211047) (lf 129751499767816) (lf 7584211047) (lf 7584211047))) (node (node (lf 11745222795) (lf 3506559) (lf 11745222795) (lf 11745222795)) (node (lf 837769598262853778) (lf 783718697629237288) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804116164807) (lf 118753631862796) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880247) (lf 107762072190996) (lf 16577880247) (lf 16577880247))) (node (node (lf 972865490509791368) (lf 1597492) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9224227824150620029098) (lf 8265006130714777223212) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 13288333382) (lf 1843423) (lf 1843423)) (node (lf 2056439) (lf 7785087012) (lf 2056439) (lf 2056439))) (node (node (lf 1826959) (lf 1135024764781297750) (lf 1826959) (lf 1826959)) (node (lf 1613893) (lf 119852807913524) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 122609103437898) (lf 16577798375) (lf 16577798375)) (node (lf 3260709) (lf 13288128568) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13355835527) (lf 3244381) (lf 114356994572344) (lf 13355835527)) (node (lf 8633913991695816810658) (lf 774704903452196892) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 15101206673) (lf 1080983764853276756) (lf 15101206673) (lf 15101206673)) (node (lf 62129722695761) (lf 81371645247500) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 936836693155233928) (lf 1134996725959720976) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325524332597) (lf 102265856147496) (lf 64325524332597) (lf 64325524332597)) (node (lf 1777879) (lf 936830092729516052) (lf 1777879) (lf 1777879)) (node (lf 8389615675) (lf 81371645542420) (lf 8389615675) (lf 8389615675))) (node (node (lf 14698127515) (lf 1080963977066709046) (lf 14698127515) (lf 14698127515)) (node (lf 35738221977629) (lf 8043744281021662281772) (lf 35738221977629) (lf 35738221977629)) (node (lf 8302034753247350751392) (lf 15570821224) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 2105597) (lf 990910671452045348) (lf 2105597) (lf 2105597))) (node (node (lf 12953329809) (lf 6346436645261274316816) (lf 12953329809) (lf 12953329809)) (node (lf 1035945575865442498) (lf 1008906378532257846) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16175145191) (lf 74769206706184) (lf 16175145191) (lf 16175145191)) (node (lf 3522863) (lf 129754989428796) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11342520453) (lf 3178857) (lf 8707854098070271393852) (lf 11342520453)) (node (lf 11068532865973856059404) (lf 8043645193033766928412) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 51133264076883) (lf 74773166325768) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153054011731837136) (lf 14764703756) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14161240211) (lf 92369915904040) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 1080956277062533160) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029675162) (lf 108858027065380) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329366109) (lf 990873289667346452) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 85837127663781805736230924) (lf 1008911880586788928) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 139101174472877) (lf 11677630510) (lf 139101174472877) (lf 139101174472877)) (node (lf 1925351) (lf 127550328922168) (lf 1925351) (lf 1925351)) (node (lf 3293443) (lf 846767993437749286) (lf 3293443) (lf 3293443))) (node (node (lf 1368103) (lf 8043564121643404345360) (lf 1368103) (lf 1368103)) (node (lf 14027415749) (lf 117660629778496) (lf 14027415749) (lf 14027415749)) (node (lf 16040943819) (lf 666607515399782408) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 114362765934666) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 118761215164496) (lf 155653)) (node (lf 127005338443943) (lf 9664102416) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611403) (lf 9298086860234290741312) (lf 15906611403) (lf 15906611403)) (node (lf 9224444023324234301610) (lf 7748299118475156291592) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033271307) (lf 3178861) (lf 8117540277710028996676) (lf 5033271307)) (node (lf 129754989961386) (lf 119857237147676) (lf 129754989961386) (lf 129754989961386)) (node (lf 64327672045651) (lf 122604673761288) (lf 64327672045651) (lf 64327672045651)) (node (lf 7852679219) (lf 120952453529612) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981059645553156114) (lf 1008898686447255592) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1107989974220161190) (lf 8855446054063609479208) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725987057755) (lf 122609640030244) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672121417788) (lf 936842186350477348) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 121508719730837) (lf 1335380) (lf 121508719730837) (lf 121508719730837)) (node (lf 1135012671898730652) (lf 138550143057966) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925315) (lf 891820484734795844) (lf 1925315) (lf 1925315)) (node (lf 3326217) (lf 8560226090190170095654) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597579) (lf 3293515) (lf 14764900444) (lf 1597579)) (node (lf 57727112241161) (lf 119856431841296) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405666967755) (lf 14630469716) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175177957) (lf 97865662087176) (lf 16175177957) (lf 16175177957))) (node (node (lf 9887652997285959254020) (lf 3449251) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8781505959233624260750) (lf 6715389554328785485864) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 778252) (lf 1761367) (lf 1761367)) (node (lf 112434676543674628493180980) (lf 972858889278357524) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429642899) (lf 1008900885470511148) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 7084369473998944649260) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053766813) (lf 1044928579018416170) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056879) (lf 97860293378084) (lf 1056879) (lf 1056879))) (node (node (lf 1319055) (lf 981897979403911246) (lf 1319055) (lf 1319055)) (node (lf 106115624304800) (lf 1008911876090232884) (lf 106115624304800) (lf 106115624304800)) (node (lf 6778560549) (lf 990900776048754758) (lf 6778560549) (lf 6778560549)) (node (lf 3326229) (lf 8707854088174666743850) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221568645) (lf 3424597) (lf 882808885621522488) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 6715371533333206204444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434513) (lf 1080977167783460942) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194347) (lf 846751504521461768) (lf 16175194347) (lf 16175194347))) (node (node (lf 7600842263877932630150) (lf 819744752043212816) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286643) (lf 11274715176) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061472918) (lf 81370236092436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248887001) (lf 127553281785876) (lf 17248887001) (lf 17248887001))) (node (node (lf 1269787) (lf 123158389325876) (lf 1269787) (lf 1269787)) (node (lf 35738222026805) (lf 117659287601196) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555800657) (lf 13959299135) (lf 53332555800657) (lf 53332555800657)) (node (lf 2023647) (lf 945863679390810148) (lf 2023647) (lf 2023647))) (node (node (lf 6509830173) (lf 1135030262339436640) (lf 6509830173) (lf 6509830173)) (node (lf 11953940565910645915652) (lf 1008926169741606964) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781959) (lf 990907373118521426) (lf 16577781959) (lf 16577781959)) (node (lf 3227943) (lf 14764703800) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1122313) (lf 3375457) (lf 1062970465587003448) (lf 1122313)) (node (lf 33538124898341) (lf 837755296490618908) (lf 33538124898341) (lf 33538124898341)) (node (lf 50033618231379) (lf 8265123247394833252438) (lf 50033618231379) (lf 50033618231379)) (node (lf 13577380161132323209296) (lf 120952453365772) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1204243) (lf 864780749122306076) (lf 1204243) (lf 1204243)) (node (lf 64325524299813) (lf 9298023796645367906344) (lf 64325524299813) (lf 64325524299813)) (node (lf 104576584825608357357961242) (lf 1062930883168428052) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 7969876226739257507860) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698373275) (lf 927843788759089210) (lf 14698373275) (lf 14698373275)) (node (lf 33538661785629) (lf 9298167914032467279916) (lf 33538661785629) (lf 33538661785629)) (node (lf 942181) (lf 1564788) (lf 942181) (lf 942181)) (node (lf 2105569) (lf 93469628776486) (lf 2105569) (lf 2105569))) (node (node (lf 352291) (lf 8264898028930557345808) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 864793388674187322) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461608) (lf 882780298318807048) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3326259) (lf 115461874925636) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 13959594064) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1080943082922737680) (lf 127005875364007) (lf 127005875364007)) (node (lf 15906611397) (lf 9298122889031309770816) (lf 15906611397) (lf 15906611397)) (node (lf 68727060930605) (lf 74770549080072) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 3342701) (lf 972888577971781706) (lf 13624270987)) (node (lf 25841409253391) (lf 8043708243428550230044) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158293) (lf 945830694914506760) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880243) (lf 990895278289027084) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312403) (lf 107213926858796) (lf 10537312403) (lf 10537312403)) (node (lf 35737953558581) (lf 783720898799976492) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725718605853) (lf 127550328922148) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180221) (lf 458788) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 990895282853224602) (lf 14631329882) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 516151) (lf 12214255668) (lf 516151) (lf 516151)) (node (lf 1597603) (lf 936856481008582724) (lf 1597603) (lf 1597603)) (node (lf 3260685) (lf 103365502009386) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1089541) (lf 3490127) (lf 846774590507515954) (lf 1089541)) (node (lf 57728185999369) (lf 927820693713305616) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967695) (lf 119861129461846) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484325) (lf 108860778528776) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154255887) (lf 3391869) (lf 3154255887) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 7600833269868454576168) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 103367511432038939215151174) (lf 107758515421196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986798647) (lf 7231871355800711905300) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563860629) (lf 11677319203) (lf 14563860629) (lf 14563860629)) (node (lf 138001394393267) (lf 102266124582956) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353181) (lf 778296) (lf 16980353181) (lf 16980353181)) (node (lf 909407) (lf 990889780730806308) (lf 909407) (lf 909407))) (node (node (lf 1269903) (lf 117658683621460) (lf 1269903) (lf 1269903)) (node (lf 581699) (lf 14630469684) (lf 581699) (lf 581699)) (node (lf 129757943210180) (lf 122608835002438) (lf 129757943210180) (lf 129757943210180)) (node (lf 3490077) (lf 114361155321906) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3211609) (lf 103361878130744) (lf 4764803079)) (node (lf 129204361732267) (lf 756690504942682140) (lf 129204361732267) (lf 129204361732267)) (node (lf 1513271052884099088) (lf 9298140911126400680014) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16040943823) (lf 8560226073697495678984) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035172900632860393480) (lf 13087408144) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 33538661834789) (lf 1008898681950601256) (lf 33538661834789) (lf 33538661834789)) (node (lf 1549291054346977364) (lf 9932890132) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16510681304) (lf 7969795161945964691476) (lf 16510681304) (lf 16510681304))) (node (node (lf 3959644179) (lf 138551552344116) (lf 3959644179) (lf 3959644179)) (node (lf 33539064504365) (lf 138550008840236) (lf 33539064504365) (lf 33539064504365)) (node (lf 106390194929471084095471648) (lf 14093639762) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 9445859000902036996286) (lf 972888576092618788) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319069) (lf 702640710196887568) (lf 1319069) (lf 1319069)) (node (lf 12027736550504854511682) (lf 105565330604086) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129454243881) (lf 990910671653404760) (lf 62129454243881) (lf 62129454243881)) (node (lf 3244331) (lf 107764756545596) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740061023700435124228) (lf 3490145) (lf 7305793462074738245692) (lf 9740061023700435124228)) (node (lf 59927477723179) (lf 1008892084880834588) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438020455122562727954) (lf 9298167939321234718810) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 132507192074449) (lf 458764) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10134659219) (lf 89620667334684) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 119858042454056) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 1564708) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 8117504222524730900500) (lf 16846315707) (lf 16846315707))) (node (node (lf 51129237020685) (lf 1008908582051905594) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115557187757) (lf 1135002771930906670) (lf 106115557187757) (lf 106115557187757)) (node (lf 942115) (lf 1044932977064927282) (lf 942115) (lf 942115)) (node (lf 17248821441) (lf 103365233573926) (lf 17248821441) (lf 17248821441))) (node (node (lf 1466531) (lf 94567664025616) (lf 1466531) (lf 1466531)) (node (lf 12175328519691862294538) (lf 138550948364346) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742763) (lf 945830694041518088) (lf 7315742763) (lf 7315742763)) (node (lf 3211577) (lf 129755526299716) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335429) (lf 3162439) (lf 129756465823826) (lf 1335429)) (node (lf 8486322021408760414342) (lf 7084387473004291375120) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129757137731786) (lf 9298239982621621616704) (lf 129757137731786) (lf 129757137731786)) (node (lf 13429788191944845590572) (lf 74774575611912) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 909820593553129611) (lf 3482023) (lf 990906275016179792) (lf 909820593553129611)) (node (lf 96218744414351) (lf 1008892084881096732) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327403610181) (lf 1062924286098661384) (lf 64327403610181) (lf 64327403610181)) (node (lf 1126035163082014898) (lf 115456506216460) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 3691175955) (lf 11544059948) (lf 3691175955) (lf 3691175955)) (node (lf 1405154423445291048) (lf 11543150636) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 68725718556701) (lf 12819152934) (lf 68725718556701) (lf 68725718556701)) (node (lf 139104127525053) (lf 13556596772) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 778273) (lf 16107462768) (lf 778273) (lf 778273)) (node (lf 1564855) (lf 102260219002932) (lf 1564855) (lf 1564855)) (node (lf 7852597349) (lf 972885278027612228) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 127554758180906) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630585349) (lf 3260753) (lf 97864319959090) (lf 4630585349)) (node (lf 15570641062) (lf 1080943082922999824) (lf 15570641062) (lf 15570641062)) (node (lf 8781650092566125297862) (lf 123159932829786) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007368016167084) (lf 118756383326216) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9731956871) (lf 3359103) (lf 9731956871) (lf 9731956871)) (node (lf 133603213631667) (lf 8264916056523206393896) (lf 133603213631667) (lf 133603213631667)) (node (lf 135804250415315) (lf 111057050353676) (lf 135804250415315) (lf 135804250415315)) (node (lf 2023639) (lf 97866467393556) (lf 2023639) (lf 2023639))) (node (node (lf 14563844233) (lf 102265520603188) (lf 14563844233) (lf 14563844233)) (node (lf 102816351084699) (lf 7600923344060025405484) (lf 102816351084699) (lf 102816351084699)) (node (lf 778331) (lf 13154115652) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 120952453529636) (lf 2105583) (lf 2105583))) (node (node (lf 1564823) (lf 138551552344148) (lf 1564823) (lf 1564823)) (node (lf 1630403) (lf 113255335444532) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 990902975072010314) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 11946328114) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3391835) (lf 972888576092618808) (lf 11208302727)) (node (lf 129205167055019) (lf 774704901304713244) (lf 129205167055019) (lf 129205167055019)) (node (lf 132506252353743) (lf 1008923970718318676) (lf 132506252353743) (lf 132506252353743)) (node (lf 16040714415) (lf 81367618715660) (lf 16040714415) (lf 16040714415))) (node (node (lf 114908697059465) (lf 981874338628845584) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412501) (lf 819747496795750440) (lf 64324987412501) (lf 64324987412501)) (node (lf 189122443157588) (lf 882786897200971796) (lf 189122443157588) (lf 189122443157588)) (node (lf 8389615731) (lf 945837291111645204) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537361555) (lf 13087719478) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860077) (lf 981879282807242796) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890961569) (lf 14765514844) (lf 123709890961569) (lf 123709890961569)) (node (lf 8657969249) (lf 972892974139195428) (lf 8657969249) (lf 8657969249))) (node (node (lf 1319057) (lf 8264843985735028801552) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 131953610063926) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282160193960349040680) (lf 1062977062656868447) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408175) (lf 118759872987196) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9731907719) (lf 3228003) (lf 936852084371357756) (lf 9731907719)) (node (lf 59926403915789) (lf 9297996768450533867548) (lf 59926403915789) (lf 59926403915789)) (node (lf 1089988771729391762) (lf 74773166129160) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9445818464107210014928) (lf 13556596748) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 8265069178910537269288) (lf 65424767508503) (lf 65424767508503)) (node (lf 120410684874907) (lf 14965735460) (lf 120410684874907) (lf 120410684874907)) (node (lf 9298289549712696230074) (lf 945837293393559572) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85837127663781805736280084) (lf 12886237248) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 139100906021037) (lf 105564793733166) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990885) (lf 122609640030264) (lf 1990885) (lf 1990885)) (node (lf 3227907) (lf 127554489745446) (lf 3227907) (lf 3227907))) (node (node (lf 88255274378863047984037892) (lf 783705503489703952) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893197963) (lf 9298167921729048674362) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 666607514057605128) (lf 16846266603) (lf 16846266603)) (node (lf 3391803) (lf 118760544075846) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3162443) (lf 129756868477016) (lf 1335431)) (node (lf 22542605918217) (lf 8855301925681393827856) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535523139655) (lf 123159127523406) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980484331) (lf 6567806576947399835656) (lf 16980484331) (lf 16980484331))) (node (node (lf 24740957921293) (lf 3277173) (lf 990907374527807570) (lf 24740957921293)) (node (lf 855780147877691534) (lf 8855446047466539712540) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 51132995510293) (lf 14965571596) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724936101522781798484) (lf 846758097832935444) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1237127) (lf 107213927120940) (lf 1237127) (lf 1237127)) (node (lf 33539064422427) (lf 981879282806980652) (lf 33539064422427) (lf 33539064422427)) (node (lf 12839492372788973043740) (lf 12819185706) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9445872513899808129212) (lf 14764703780) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 778255) (lf 16912449603) (lf 778255) (lf 778255)) (node (lf 11806492703664705601592) (lf 12885426228) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315693637) (lf 122608700784708) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 846770192461004842) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483200005) (lf 3195219) (lf 7969903264829696196658) (lf 2483200005)) (node (lf 15570641032) (lf 9298167898639304491024) (lf 15570641032) (lf 15570641032)) (node (lf 8781650092016033906830) (lf 138553498501216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211023) (lf 9127755784) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706443) (lf 3539327) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376620322978) (lf 95668786282536) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 118211661586583) (lf 120952655151116) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577781975) (lf 114359142055956) (lf 16577781975) (lf 16577781975))) (node (node (lf 118757994446996) (lf 113260637044788) (lf 118757994446996) (lf 118757994446996)) (node (lf 9224227824150620029082) (lf 8855301941074556616748) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 14966898758) (lf 1827035) (lf 1827035)) (node (lf 2056431) (lf 936852081955274788) (lf 2056431) (lf 2056431))) (node (node (lf 8191210140627507527822) (lf 1135024766928781398) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1459221260487139394) (lf 123151745450036) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 15638257863) (lf 1004418179583852624) (lf 15638257863) (lf 15638257863)) (node (lf 3309861) (lf 13556596792) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11208417415) (lf 3277149) (lf 972892974139195448) (lf 11208417415)) (node (lf 8633859947400709554314) (lf 8264916049926136627228) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16174948497) (lf 1135026961187029076) (lf 16174948497) (lf 16174948497)) (node (lf 111225898279995991999184976) (lf 294924) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 114358941237384) (lf 774708756574732316) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339638464533) (lf 8264979106917989695528) (lf 31339638464533) (lf 31339638464533)) (node (lf 1843417) (lf 1004417076045676564) (lf 1843417) (lf 1843417)) (node (lf 8255332443) (lf 7231970434992514236436) (lf 8255332443) (lf 8255332443))) (node (node (lf 12550627475) (lf 1135007172595253302) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311925) (lf 8265105209906579554348) (lf 68723839311925) (lf 68723839311925)) (node (lf 9445746397716005191840) (lf 15570108511) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17249050865) (lf 118755041148964) (lf 17249050865) (lf 17249050865))) (node (node (lf 15100813457) (lf 756683905725431824) (lf 15100813457) (lf 15100813457)) (node (lf 963883583311200390) (lf 1135007169977679926) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257833) (lf 9126903816) (lf 15638257833) (lf 15638257833)) (node (lf 3162419) (lf 12617416764) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11342585993) (lf 3211625) (lf 990895279899902012) (lf 11342585993)) (node (lf 130304812884139) (lf 8265006121918684200988) (lf 130304812884139) (lf 130304812884139)) (node (lf 48933972369477) (lf 122604673597448) (lf 48933972369477) (lf 48933972369477)) (node (lf 1153054011731804368) (lf 15570108428) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 14161436819) (lf 864783498371137576) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 1134999473396285480) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029609626) (lf 122608834625572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727329366077) (lf 11140382756) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 103914386186389) (lf 1135012667535654947) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472861) (lf 117659421818926) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990887) (lf 14966227000) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 1044926379994841126) (lf 3318163) (lf 3318163))) (node (node (lf 30239724216359) (lf 8264925050528321617936) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832771275) (lf 119859653066816) (lf 14832771275) (lf 14832771275)) (node (lf 16040943787) (lf 6936642379230459625480) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 120959835799626) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 120960238452816) (lf 90119)) (node (lf 100616656707719) (lf 927820693310439440) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832771269) (lf 981890277923520576) (lf 14832771269) (lf 14832771269)) (node (lf 1941613) (lf 8117233999950018412552) (lf 1941613) (lf 1941613))) (node (node (lf 2885902347) (lf 3195245) (lf 972885279436898372) (lf 2885902347)) (node (lf 129754989961386) (lf 123155772080156) (lf 129754989961386) (lf 129754989961386)) (node (lf 51132995624981) (lf 882780300131205128) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986896947) (lf 127550328602636) (lf 7986896947) (lf 7986896947))) (node (node (lf 10182981059645083369476) (lf 1134999476013858856) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1107989974220161174) (lf 9298167911833444024360) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332555816989) (lf 118753631862820) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852565098911132447113276) (lf 972870983906312228) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 846764701413228692) (lf 1597524) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1135012671898615964) (lf 1135002771931168814) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 1925283) (lf 1004411581708681284) (lf 1925283) (lf 1925283)) (node (lf 3178765) (lf 945847188998209574) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3342667) (lf 129757942218856) (lf 1335443)) (node (lf 31338833158153) (lf 123154966773776) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912858300559) (lf 15033172052) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517101) (lf 9127264264) (lf 16980517101) (lf 16980517101))) (node (node (lf 9887652997286160605188) (lf 3187075) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1466419) (lf 6862963506918730334248) (lf 1466419) (lf 1466419)) (node (lf 48934106587207) (lf 1826828) (lf 48934106587207) (lf 48934106587207)) (node (lf 13724936101521842143284) (lf 990873288056274964) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 12282159239) (lf 1008913530458210348) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 100067101294636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980386013) (lf 1062942977796333610) (lf 16980386013) (lf 16980386013)) (node (lf 1056863) (lf 846774590507466788) (lf 1056863) (lf 1056863))) (node (node (lf 1564833) (lf 1008919577168183374) (lf 1564833) (lf 1564833)) (node (lf 1153027620231151776) (lf 13825065012) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15906709733) (lf 1044943972181205062) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 11945836594) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 945859281344233528) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 6862945485923151052828) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 62128917192721) (lf 1135020364117213262) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194343) (lf 7748542312855034740744) (lf 16175194343) (lf 16175194343))) (node (node (lf 1187857) (lf 837759150552727568) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 92364614303784) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 122605478903828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753999036632) (lf 129752305074196) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 1946378259) (lf 138546787024931) (lf 1946378259) (lf 1946378259)) (node (lf 35738222026797) (lf 119858310889516) (lf 35738222026797) (lf 35738222026797)) (node (lf 106390194929471084095537232) (lf 13960208464) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 2023615) (lf 972885277557686308) (lf 2023615) (lf 2023615))) (node (node (lf 4362346513) (lf 1135030264486920288) (lf 4362346513) (lf 4362346513)) (node (lf 15369543813) (lf 1135026961187029044) (lf 15369543813) (lf 15369543813)) (node (lf 16577781927) (lf 1044950569250971730) (lf 16577781927) (lf 16577781927)) (node (lf 3326247) (lf 15570108472) (lf 3326247) (lf 3326247)))) (node (node (node (lf 22541129293831) (lf 3408225) (lf 120954064437304) (lf 22541129293831)) (node (lf 24741897609229) (lf 864776894657495068) (lf 24741897609229) (lf 24741897609229)) (node (lf 63227757748243) (lf 9298140915524447191126) (lf 63227757748243) (lf 63227757748243)) (node (lf 13577380161132188991568) (lf 11408850956) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3422724115) (lf 10940022812) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299797) (lf 113260972589096) (lf 64325524299797) (lf 64325524299797)) (node (lf 104576584825608357357895706) (lf 122605479559188) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 8117450179329202356244) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 102265520816186) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 68723570810925) (lf 864786790262145070) (lf 68723570810925) (lf 68723570810925)) (node (lf 876647) (lf 950367) (lf 876647) (lf 876647)) (node (lf 2105537) (lf 6936741474914936373286) (lf 2105537) (lf 2105537))) (node (node (lf 417827) (lf 8855193839290336739344) (lf 417827) (lf 417827)) (node (lf 12175328519692063694914) (lf 8265006138411358617658) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1925227) (lf 891787497707765768) (lf 1925227) (lf 1925227)) (node (lf 3424565) (lf 118760409858116) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 118761349382226) (lf 1106053)) (node (lf 6715398561535624495238) (lf 1134986279256490000) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1062970472298791108) (lf 8265123235300205346880) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 13429788193594314408036) (lf 882780298319003656) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476885643) (lf 3285391) (lf 8117513262709334491216) (lf 11476885643)) (node (lf 61026049810471) (lf 8265069172313467502620) (lf 61026049810471) (lf 61026049810471)) (node (lf 51133264076869) (lf 972852292678778888) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846315731) (lf 103361878130700) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537312389) (lf 819749701120606252) (lf 10537312389) (lf 10537312389)) (node (lf 31339772813353) (lf 819749693805723692) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057749) (lf 129749620613156) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067049149) (lf 12616957988) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 990895282651873428) (lf 15033720928) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 516143) (lf 100061195714612) (lf 516143) (lf 516143)) (node (lf 8929278100447367282850) (lf 1004417079266902084) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3293453) (lf 107763548586026) (lf 3293453) (lf 3293453)))) (node (node (node (lf 872488965) (lf 3178833) (lf 972875381952938034) (lf 872488965)) (node (lf 10920940896786378440712) (lf 9298086833846011674640) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 131405532717255) (lf 123159664394326) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127590573) (lf 111059801817096) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5301739535) (lf 3416479) (lf 5301739535) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 774711500521963560) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103366625961301253300994070) (lf 122608700391436) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986667575) (lf 7748380189865518874644) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563860617) (lf 11678277678) (lf 14563860617) (lf 14563860617)) (node (lf 103916399583387) (lf 837764094328520748) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135030266232520860) (lf 1826872) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 115457138689183988937637950) (lf 97864319909924) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564827) (lf 117660831105108) (lf 1564827) (lf 1564827)) (node (lf 614467) (lf 15033172020) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 936859779543466058) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 118759201898546) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4765048839) (lf 3227993) (lf 945863679390810168) (lf 4765048839)) (node (lf 102815948431499) (lf 7895963154052764991516) (lf 102815948431499) (lf 102815948431499)) (node (lf 15101206735) (lf 9298167932724164952142) (lf 15101206735) (lf 15101206735)) (node (lf 16040943791) (lf 8117513223126915891208) (lf 16040943791) (lf 16040943791))) (node (node (lf 10035389081661512728588) (lf 927831143100301328) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 64325524299827) (lf 1080956277062271016) (lf 64325524299827) (lf 64325524299827)) (node (lf 1549291054346977364) (lf 14966489108) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 140753999036632) (lf 846758097833099284) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 6107127827) (lf 837769597188259894) (lf 6107127827) (lf 6107127827)) (node (lf 33539064504349) (lf 8265069181109560524844) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471083827036192) (lf 14966997074) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 8658067569) (lf 990906273405468708) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805813393) (lf 7084252365015470014480) (lf 10805813393) (lf 10805813393)) (node (lf 12027664488512300269574) (lf 864791189650931766) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 62129454227497) (lf 1062968266563772504) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309867) (lf 108864268189756) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188972292462395396) (lf 3514795) (lf 7748515319844572790844) (lf 1188972292462395396)) (node (lf 59926403964941) (lf 1134992876326256668) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605361377491) (lf 9298240000213807661152) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303419347177) (lf 12616957964) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10403094675) (lf 107212853379100) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796967) (lf 123156577386536) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139083) (lf 778276) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 936830094138802196) (lf 16846250203) (lf 16846250203))) (node (node (lf 51131384569877) (lf 1080966176089964602) (lf 51131384569877) (lf 51131384569877)) (node (lf 106115557187741) (lf 100067235512366) (lf 106115557187741) (lf 106115557187741)) (node (lf 106994141370981130044981282) (lf 1062947375842844722) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 107763280150566) (lf 3162371) (lf 3162371))) (node (node (lf 29140078370853) (lf 7600833256674315042832) (lf 29140078370853) (lf 29140078370853)) (node (lf 99740291233317385788735498) (lf 1135009369000935482) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8255266891) (lf 990866690986311688) (lf 8255266891) (lf 8255266891)) (node (lf 3277113) (lf 13154287684) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597573) (lf 3211591) (lf 14093811794) (lf 1597573)) (node (lf 8486322024707295297670) (lf 105562780467216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129757137682628) (lf 13825114190) (lf 129757137682628) (lf 129757137682628)) (node (lf 13429788193594314358828) (lf 91268592222216) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 15944059559947) (lf 3506545) (lf 8117540285406610391122) (lf 15944059559947)) (node (lf 131403384971431) (lf 1134992876326518812) (lf 131403384971431) (lf 131403384971431)) (node (lf 48933972254741) (lf 81370235961356) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329415253) (lf 1062970465587003404) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3691175943) (lf 13087637548) (lf 3691175943) (lf 3691175943)) (node (lf 1405158271937314856) (lf 927836086473228332) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 12839492374438441861204) (lf 1004410480183771174) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1153060609606910172) (lf 13959299108) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 221207) (lf 16107044931) (lf 221207) (lf 221207)) (node (lf 1564847) (lf 1008908577555300404) (lf 1564847) (lf 1564847)) (node (lf 7047258181) (lf 990899676537126980) (lf 7047258181) (lf 7047258181)) (node (lf 3457297) (lf 129753781469226) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1409392645) (lf 3293521) (lf 7674692309255023198258) (lf 1409392645)) (node (lf 127554691580040) (lf 1134986279256752144) (lf 127554691580040) (lf 127554691580040)) (node (lf 8191291231262545068174) (lf 131956025983066) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 120955406614536) (lf 1957999) (lf 1957999))) (node (node (lf 11745239183) (lf 3383707) (lf 11745239183) (lf 11745239183)) (node (lf 133602945163411) (lf 8855211866882985787432) (lf 133602945163411) (lf 133602945163411)) (node (lf 135804250415303) (lf 114355585286156) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023607) (lf 9932570644) (lf 2023607) (lf 2023607))) (node (node (lf 14563942537) (lf 105564055535668) (lf 14563942537) (lf 14563942537)) (node (lf 138001260109979) (lf 864785692092792876) (lf 138001260109979) (lf 138001260109979)) (node (lf 778327) (lf 14966882372) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 127550328602660) (lf 2105567) (lf 2105567))) (node (node (lf 1826967) (lf 981902377450422358) (lf 1826967) (lf 1826967)) (node (lf 1663171) (lf 1008919572671742004) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 1044946171204460618) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 12616958008) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 1062960569982206008) (lf 13355786375)) (node (lf 129205167022219) (lf 7084324429206577840156) (lf 129205167022219) (lf 129205167022219)) (node (lf 132505178595473) (lf 1135024762163740756) (lf 132505178595473) (lf 132505178595473)) (node (lf 8855513644349823500462) (lf 882786895388639244) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114909770817673) (lf 1008895936393117712) (lf 114909770817673) (lf 114909770817673)) (node (lf 33538930286629) (lf 8264961092519480180776) (lf 33538930286629) (lf 33538930286629)) (node (lf 15101272279) (lf 1004410478975811604) (lf 15101272279) (lf 15101272279)) (node (lf 8389615723) (lf 990873288056438804) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537361547) (lf 927841589735833654) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 1008900880974118956) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709622460577) (lf 14764728412) (lf 123709622460577) (lf 123709622460577)) (node (lf 8657969217) (lf 990907372917112868) (lf 8657969217) (lf 8657969217))) (node (node (lf 1581217) (lf 8855139796094808195088) (lf 1581217) (lf 1581217)) (node (lf 118211393151111) (lf 138550679928886) (lf 118211393151111) (lf 118211393151111)) (node (lf 1621353597059760168) (lf 129757338304620) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3440943) (lf 120958896275516) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11342520455) (lf 3309923) (lf 945859283626115132) (lf 11342520455)) (node (lf 59927477723149) (lf 105563585773596) (lf 59927477723149) (lf 59927477723149)) (node (lf 1089990970752647314) (lf 666607518017028104) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1153054011731837160) (lf 13959299084) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161207443) (lf 1134996726765027356) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 8855364989270316662824) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675210) (lf 107758515421220) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 8117540251321749930004) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280076) (lf 12885450816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 9298023799943902789678) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876163) (lf 118760074313784) (lf 1876163) (lf 1876163)) (node (lf 3260675) (lf 129753513033766) (lf 3260675) (lf 3260675))) (node (node (lf 88255274414891845003001860) (lf 7084333429808762830864) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 129207314800843) (lf 113262583201856) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726091) (lf 6272559592575707807752) (lf 15906726091) (lf 15906726091)) (node (lf 3522875) (lf 120959567364166) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597575) (lf 3195211) (lf 14496464984) (lf 1597575)) (node (lf 57727112241189) (lf 9298023783451228373008) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929465358) (lf 131955220676686) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 7453250292487068925960) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887580933094851559428) (lf 3309941) (lf 1062964968565866578) (lf 9887580933094851559428)) (node (lf 1071961176664260774) (lf 9298167905236374257692) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327672045589) (lf 122606686879756) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781798452) (lf 882786895388770324) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1499287) (lf 963864889196724268) (lf 1499287) (lf 1499287)) (node (lf 67624059232299) (lf 1008900880973856812) (lf 67624059232299) (lf 67624059232299)) (node (lf 15101305051) (lf 14966669354) (lf 15101305051) (lf 15101305051)) (node (lf 1139548160517701820) (lf 15570108452) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 86441664369572614215221262) (lf 16913031292) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 96718788228421268288241696) (lf 105558753935412) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315693605) (lf 909835982755938374) (lf 7315693605) (lf 7315693605)) (node (lf 3227925) (lf 972870983906426922) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630683653) (lf 3227987) (lf 7969939293626715226162) (lf 4630683653)) (node (lf 1400875) (lf 9298239956233342550032) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 138554572243056) (lf 1712209) (lf 1712209)) (node (lf 7584210991) (lf 7674647250169005228040) (lf 7584210991) (lf 7584210991))) (node (node (lf 11745222791) (lf 734172510832263184) (lf 11745222791) (lf 11745222791)) (node (lf 1089971177395601554) (lf 819747494782468136) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002144061571270) (lf 127550328922124) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781943) (lf 115458653700116) (lf 16577781943) (lf 16577781943))) (node (node (lf 118757323341960) (lf 13086916660) (lf 118757323341960) (lf 118757323341960)) (node (lf 9224227824150619963546) (lf 9298023798844391161900) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 13557555274) (lf 1827031) (lf 1827031)) (node (lf 2056415) (lf 972880879511109668) (lf 2056415) (lf 2056415))) (node (node (lf 1318945) (lf 1080983768276009050) (lf 1318945) (lf 1318945)) (node (lf 1459212463387459588) (lf 131948912214068) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15638257831) (lf 990906273606893648) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 13959299128) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13355901063) (lf 3293533) (lf 115456506216504) (lf 13355901063)) (node (lf 8633913990596238000266) (lf 783712100559470620) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132506252353681) (lf 1080987063388209236) (lf 132506252353681) (lf 132506252353681)) (node (lf 13577380161132323242088) (lf 103358119837708) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 114359947894926) (lf 89620667072540) (lf 114359947894926) (lf 114359947894926)) (node (lf 64325255864357) (lf 105564391079976) (lf 64325255864357) (lf 64325255864357)) (node (lf 1794139) (lf 1004418175557320724) (lf 1794139) (lf 1794139)) (node (lf 8255332411) (lf 7748479269057321205780) (lf 8255332411) (lf 8255332411))) (node (node (lf 14698111123) (lf 864793393975787578) (lf 14698111123) (lf 14698111123)) (node (lf 35738221912093) (lf 8265123224305089069100) (lf 35738221912093) (lf 35738221912093)) (node (lf 9445746397716005126304) (lf 15571083368) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 17249050849) (lf 1062970465587003428) (lf 17249050849) (lf 17249050849))) (node (node (lf 15101075617) (lf 92368640737296) (lf 15101075617) (lf 15101075617)) (node (lf 1035941177349128326) (lf 8265123229802647207990) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175145189) (lf 801715503818178568) (lf 16175145189) (lf 16175145189)) (node (lf 3195187) (lf 108864805060676) (lf 3195187) (lf 3195187)))) (node (node (node (lf 756683911430455428) (lf 3260777) (lf 7969939303522319876164) (lf 756683911430455428)) (node (lf 12617883818) (lf 9298023790048298139676) (lf 12617883818) (lf 12617883818)) (node (lf 64327403610195) (lf 12818907144) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153054011597586640) (lf 15838576652) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 7748434236364146507923) (lf 11275624488) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 100617327796375) (lf 8265105207707556298792) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956382669815962) (lf 111057050353700) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727329235005) (lf 91263223513124) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572230805) (lf 1135012670153392192) (lf 121506572230805) (lf 121506572230805)) (node (lf 139100905906333) (lf 119858445107246) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892547) (lf 1004421476776607804) (lf 1892547) (lf 1892547)) (node (lf 3350935) (lf 7674692302657953431590) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 9297942718657935556624) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906513099) (lf 123158187999296) (lf 15906513099) (lf 15906513099)) (node (lf 16846250187) (lf 7305577260705321746440) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 127556905664586) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p28224 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c10951bf872a1adc08f8306a37b14cc3ac854a9f033b0c7eb816b1cf53abe757847f093212547714ef1869246e2757ceaf091a12247724eaf9de2128483f4475877211d2756cead1d5e12847c04ead891a122475651bb86be46e628891a2a36f0e5c05b8616a36b05240ba51b3891a42028d8c163016606f28d7c1c510e205d43d7c8070f5d468e0e591a2a35b054c370846509c946ae0ea8138a3531ba419d4173a26205ca2a7c5330a9d0f2602283c88c8f191c322858e9bfb0e5408f83029bc7378c6fe816f02e237626fece0702d637ba6f1cdfd1bc605b472151a79dd2421c2409082a0e73bec844848b21393e1e399873b0e2d3e0e1d5803f020e42e41e144758d2611d2758ceb11f0e122c7c14ee19dc241dc2459072a34b3fbc764848b202d11d607e8474a34714cc3ac854b22520e82271c14b08ca138a8d0c3b70c06163a8cfc57f003e085219ec393067946760d081ab0271466e8c69199839a06ac0c5519781e611da8cad18f23253d167a2848308f63d1a7a2cf55091e3d128c9c0550429464629e853f08e1463e2e385c30e990ab60f382aca31b073409c518b84ee39728c4c3b901e611d28c3c6e90679447e3ae911ea30b0ee423a51838b6201342eb806f230322043c1c8630f0545fe0ea8140a1a7047c1844879876a16f41ef47d383d216fc108477fa1a61f4a343c0ad052516d62da868705f215bc0ff877f10f10cfe1c9833ea2fb0e4c374833ea2f705640c651798c06024c12f5177839e037a151c397054545d61c881d1074945ce2cb85d6a2e3194c327858e877f0eac1df516f83ca020c12343a98eda0ea2212c3f9084a10628b6ce27019639b28b5c73b0e621b3a8b4c74f0e05459e09084c2a2cb00ec1e25163834206ac09d516183ca022412343c58b3a0f12408c8631021457e0d081ab02814576074803d05d21234874915ba1c6041a8acc8630f4542e640987a58ff21e9243ac57b0afa1bd23e6c5c921711f1608181748f2f1d8438e46ab888e07243aa85330c7e0e3c056831910ca21ac45b88950f621f4c45a87971126455c14980cf01a2198c332823f0b66012c041802f0bda164c12387cf0f9a218c451877b10ea1f14006856f03fe0454355819f0e5e0514369833ea2af18fc1c780ad0521455605b80dea2a70df48a8c761074d453e2998755088e15328a6c1db074d452e1d5859d078143460419106a117166c8684f4981c61e723eed1370eb61d32071c8a70fb9037607181a501b9050e0a185a30b3e422a0a1cf490b363d2a09fc13f0346050a8a4c0fd08f10bee1c682fa8f031e044055125871244928a3c0350781451601590c1056e0c1a8a1c7fb228322dc3e9513f90ce44f645787a8a277075c89cc121028144de37286e30b1d084e0f48212a17307a485c513587221d9c1d4513387220ea2898c199019d44be37385250e3944b631f8664887315040618438a25714cc0e591250a9a44a6401886d90de21b2893c38d062244960e583a2a2471b840a98324a2430e4c378911f8c8a1d3288ec53d07261bcc3a641918d2603f415f418f831e06840c851038ade440c30a511b85aa12840738108a23316640fb51178b6e013c1e951158f6e1e064548780a227192c33d511185ca09cc0fc510f809a01ba368c6e90e991b3636887330d99443644487b8a21708ac0fa51098df61852883c02f01960282882c7711011440e44288a710e544060f0803904ea07e287fc5eb0c2143f60e6813ca1f70cbc0de50f98782185487bc80d1113228c44447798ef2227435250f58d8204a4183481d903a229c40450f3903a229c3da50f1826204ac0de50ef8b4200fc25083c4a1db19bc334874ca1d712340748108a1d3168c17481f8a1cf1b0409484c2a1cb0424871c7bb0f43223c3d050e188a219fe324867a8c2f192c15145618a761582309c6c30d8a1d322b1c6170ac6184a33cc6790e6a19fa86fc5eb0c2943762b385d4a1b703bc07681bca1b31f74453889a8873195421c50d7872e0a82390c5410caa10f238fc71f0e621c823e3c54108711dfe3bf87c69037218c40d50d58e5e199445a90d3916e224240ac8a710391dc63b8881490f72054453887a8f97229c3e54817902e207a868c6fd0c29433e09081bc8fe31dfc3f848418ef2210243ec5d70ee71dcc43e47e18ef21f8240bc773102d433630a8825903a229c44247c391521f0a14ec39705391df63be88248f83229c3e047eb8f82229c3f550cb87660f22864c5b30bad431e079811081a7034c862c86b218722543cb50c1824e048c01550bf823a046c01543a787220e9a85ec6e702b613ea85dc0ad01a142e60308214a16f14f422883f1087142d61b781d1074d0e861c483a0a16703c415f50b1813a0332857ce6704ea3e5a856ce5d1e4209bc781429583d20a5412c503984ea3a0281ac34d17c93d0e0d181ab03193cee0e6811f02813cbe0d281ad03193c9683382e51e6907d60f081f4859f07a42be82b5042d0b3616682cf1e4a3d0c1639038859b0b3416d82c505ae3cba793d0af05b60b5c7914f2585960b7c79342cfa15a0b3616682cf05ca3c92166cf3b059a40d2857cf0d05ca3f2a856cf31205a0b4c82650ab8e721cdc854c05900ba06f2728d0a9215600bc0198e50a15742a46fa80391bb142a60188037007a376a853c26d04e63c0a852c1cb073d) (ReplayFast.packedGroup 6 0x490e12490d69167214c3d347af8f5e22ca3d5c1770f56033a920c1d501bd48fe02a8212a47b44141e85131a26205da91dc193064d48e62df8212a46f07642af52358a4e157a8eac1d323a948ce0ad84fca463052c286922f8db2139a916c3f109f948ae2cf8275220248a68868614a437071490d522787ea0252912c0b901bd1c961f8866782ca1bcc27e46618cce1c943305223838648863ab83a0a43f1e64401521d8eb20e8290dd14f227e05da90cc0b723fd485e3ac83a1242b44a42a65213815e107a85bc0b9216d48464498664a3a34744353520f8c661062906c8051131116e0ee845b0abd482e900854ea413014c03f520782961b64902c46509c9480e2a6920190da225a8ffc64b21ad47f632a90d6a3f7190c14951f99d5e46928fbc79b0cc91eae86187aaa3eb210440751f38db213928f8c1b3028147be38291ed913a219a8f5d14f23d3431406851e7844a3c7a1d4c39107514756294855ea3970744899405380a2014c0de51b183ae44ca069c44701a6453a439c19f10e546b606786630f371e6c44c51a78c9210ea8cac5a123a9462e3248674a2bb02bc06851479e22168479151458ea2144c2a5512b89123aea893c8930cc5447e325829e8fef1fdc438511b81fa1a4c16051198d5e0bf2884c00f0036044287cc7030b361c12355c3930d550a6e1cb829a884b0edc21250e9872a4512869c3ab21f10a860f482a0a1a30e5486945b583c616d285dc1e9232942c60f491caa14b3abc8d344e38a6a138a45ec59b221122ee1c4912a9173070485848b78a7a46c245ac535235922be372911e915b09cc8c54687871e1a1a454c1e122b90f161d583c4914f0eac8a348a584de4342451c03d21d122560f0911890df1d648934863807e446a0f8c1e103e10e8e1c483a285230e3c148424783ca091a122c1e504890fbe1d783ee90af071c85d454d8a6615321e6c3ad07990f4e1d683d285fb0e3417e41ff83c607fa149c38f05250fae1d783ea83ef07840fb41f383c207ca0fcc1e103f10ac60f382b0855f079c1574807871242921cfc389073d0e761c4839c87370e241cd43c187560f021dec3ab077911ae1d8846a879f0eb41e743d1875a0f42234c3b108d1139e29a84e6883f14e420f4805900e20123fbc8070fed1f6e40387da8f37201c3cd419f90de067a3d6c86f0f5920b6437882c8ff321bc42b479990de1e623dfc7f90f7d1e463fc87908f0b1fe43c247e58ff21f92006c8630019217e431885e906f218c41b478f90c61e3a449c895112520ae44a882a908b229442247e7914a1f9a424c8a51091227645788ac90ab22bc42a47f5915e1fd23e8c8af0fa11ece45b87b28ef722dc3bd4853916e214a414c8b710511fce45b87f2911f223c44e485d911e2172428c88f10a11fbe44787ee90b7228c42d4833914620ca410c8a310411e2e451878a909b22a44264831915220c23f6c8a90fd915be453856e8edf229c3b7483b914e20ea397c8bd0e5d21de45c872e90e722ec39747b3916a1cba2b7c8730add1ec643b856e833f1ecc0cf477b8f62067a006c77b00191dde3bb800c8eeb1dd4006476f8ede00323d4c1c50a66153443388af0f5205240ba88ad0db61c0c43288b70fe60b54192511183c2166c888432587160c92193c38b064d139629a84e4895b14dc25644b18a6e12c2257c537095d108629c842087d30ebc1f443ed875e0fb21f3c3af07cd11b61d8846c8a9714cc2a545478a66151a2a4c5330a9146f60e591bca3530e4c8d443c987660f221d4c1df0751464e0f49192a2cf14fc8b351a183d646828c3c393230d465e1dc9196a29f07248a751258eb244928b0c5f122c145263499148a1df0eac87751018b3e4402891c38b2245445e1d691168c2f0e5c30b51c78b52432a85ec52521790a7e1cb829e854b0e5c152443d8a8210f212cc1eb04b109760f5825c84b707ac12d44f78a7a13da1fcc3b707f142ce0f690b2886f150421b44358a8210d221dc54108750c161ca830486130e54184430b872a0c2a238c3b908e10d061c9834086770e4c19d433987260ce210ac1e9042908460f48210842f07a410b425f83d6097a14ac08b05290aee0f682ba857f07b415f4479877211e2239c3b908e5083e0f4820e87c30ed41f044c78a7e131a262c53f0989130e29f84c286070e541814307872a0c1a85ac39321690b0e0f682c2857b07b415e42c183da0b02130c1eb04c10f8e1da83e287bf0ed41ef43db876a0f6a1eec3b507b911de1dc8476897f14fc25f44c18a7e13021d2c3910749157629d855ca16f192485b44ff8a7a13fa27dc53d09f513e629e84f889fb14f427e455b8a76156a2acc53b0ab1157e29d855ea33f0ed48e35191877246428bcc1eb22f116362c6919ea2a707448a950e78a7e439a0c8c1ed032143d61ca90f4a3cb192c33e51e381ce0ab47a4810881c3038402c82128543083c10a85c30541478679186fb1e39477e0be81bca3bb42e41e151db81d23e0a3d1c8630f46041a3e4c8a50f911fa645287e8a1b3436415651d98c9619da8ebc159030d475635191d387864746408889e9d63039c7c14ead9d5a3ac21d3c1d1074d473e0eb83a6a39b456444f51cb80b2470c10951c98b8e16fc364429b8e9a0a6c0de51c780c217241f151c583da1ba437182c2a38702fc05d802a87870eac1e151c18afe)) (q (ReplayFast.packedGroup 6 0x4d4a68ac1b5034e050263cc3951a2a0e5c2df8217001e471c6998d15072a0e5c3e9823118fe33b42d283951a2a0e5c3e9823118f216fc10b804904324dfa9c7d38f03ed31e6020803518f14e5616f81f6a7270a2413f85f904c14e460fa938f8f7a4e3640883c08f63206c3d845d38ee6174a9c5c80f0d0a223c3514eb189423ac29c2c041270a07da9c4c03d044e4c6a9bfd37f07814e1e94085d2a70b1edc3b99172a7070e4c1cb93818c06024c130537f90261e14037489580660b4c44a537d8be20faa9b4c59505aa4da2941c5992506225288ad11500dd4da63429368a6f717240308216a6f3167c0fc910d21bd4dde3da87bd0f7220543c7888907d602842228610a6eb02149b353738b620f329b8c4b326df015c1f0536d811217c41f6536b810a02929b4c4990d454d9e3de878f01491a7e3dd888f0d3d4d9602391c6a6c71f6c397536187260e5c937535f8d0a039c9aec107239a1a8a9adc45d01bd4d660da81a702714d5e1a48b9aa6ab22340525353810602929a8c78b0f7129965338a65069629ba1e9c5b1009a0f4a9a3c0e9268d4d1601e9344a2e716c48b9534f896646229a6c4b3269716f41f053498d1203ac2355347807a168c9a2d15b03ed4d0e0fc86a30fc7223c3dd47a3855a1e8c3f15341808e432a99fc6850d454cf65638311173d4cee2d483c8a6731ce43a386c8a66f0e541cb933580aa083a999c63f0cc5469e22b91a6a6630e2c36d87b2a65f06940d68186a65b4cb45ce834b17254cb61a8835d17c549160e3924494434cb45108c1d088a289a510c44708822882996ca29183e110c61d532b80820ef492d81f4a65307ac0f4829ea51b1d8c2f186769e671a4494647058db61c12769ced320b60ba479952bf8056470c95f445f8ed2077422f855ea64f077422f87690ac14c960d584fea64702342095321839e063298fc1d707494c7601982270b460b7c98dc06f263344540fb531782ca1bcc27d53158eca1b2a989c0b3016a00aa988c15702aa4a4e03c9292a46b1d7c91a521fa43e0e8a3b6c1490db60c920efc1df0ed94c3e0e9855ca1571cd485582a2a53307242219298a61b1abc08c82fca617076c89a53098a262bf2983c2271e3d4c162d283c2a607389c7e3822b1e194c062208a88a5ff39b413a8f0c9cf33c6c80e82751cf14bf609484c6a0733c8c81c902aa5f703ec07b81bca5f306348bd815704bd4bde1c9815903794bd60ac833ea5e71954061843aa5e3099c676522782ae02f491352ef9e1e39bc1338f8ca5db47b416652eba5d60e8290ec241068e1b840a9921d064e4bae3fa87fca5534aa41e052e98bf20972973d143052145f61bb917ca5cb072c90e527f86fe49fa8c3c159230d4b8e0a5850b0f8947be37091ee91231ecc448513183821e643d69130a5c349d496fd0c5019d46b63aa81c923594b7605f820b05454b6e02581fea59f195496752d9853a06cc18552d78c02097a8b4c50f22d120ae415886aa5ab0dcc8bd52d38552448a8f6c0f1057545a68b491ed229d4b468e182a2a59f030c15151ef8482455c8f78326a59b10e48bc91fca58f0fc496352cb8d36040c77d52c982be06f23b6c76d0abd4b1e3988735258b13f4961c1ad0f8d4b063998735256d47be3fa87d4a24f18342238751229e47bc435872b224d1ea628987a8a57f092c86b52bd8296139295dc1ad09f94ad6100829f053a1d0c95a477d8842107c2d8877d07d94ae61fe84fea56f080415192b583660c22959c5c900c20f82958c14d06494abe12491fd818647f2956c0a10f22204a955c2470096003600687cea553175c953c77310154a3e1c9928ea54b010c029802aa54747b42a5522d8dce48b290bc11f027939360e592169c3302cc06f4e119c9a384410f8e18a54307340c6529f90aa219a94ed21f22494a6e1d081770f5a200a94cc0af019d4a5e92d83c2a35b18f405791aca29b3f4473b82711e2d1f863b5914c8eef1f843bb5271829249c294ac15502ae00aa938c35724e14a4e03a802aa2a3076c8a848919122198a8bec15922f94a1631f80ad10ca21ac8a090c31126455c94280ce911b1e44446529184823e32947c6ed067a4a36346874ca517432c20b52898c860a42943c1d122f54a161378662a507175c940c7730f6d49fe3198288a4fb200c436854e8efb1df43d8527b8de20cfa93cc3630ea60e82320c3570c8149de05680cea4eb144c3a8854ca39f1d848e7512d90d6224c8618865228202b431f912d0d0e0894068525186c64942939c23f22ad49c636d8326a4df17e412d50cf8a7e433a8eac76923a949b63a9926b874249a63829267913a1ff2932c10f021a00aa931c4d922711e2605285d70ee61e22905d20b0cc547be3aa91ef229d49861f2841e88b71d7c293845a8c9f0a74151864f04bd497e2d2925d80820ef40fb925b8f7e204a92cd0c50a9d495e0d98138a4ab07642ae5253a1820c22928c1c30a264922927c76b2361486e37984fea1f30714223809d229e486c43581992186033a442c07d01b91ab631586788c831b6c0a4838b0a261d440e2853310ca219c3f9913d113a0c9c192817502ee1c1438190f9010617b434280e70c2222143e580e30ade091415686ad0c821eca926c07d2497075406c5249888e485a923c11f060d484e31e9212a48b0e8490f80ce85731bb40ae82b90681) (ReplayFast.packedGroup 6 0x1d5432e854ea8ff03e40de541d8af215dca0e547d82520c22a37c4d70d9d4e4602081f6a6a301049c850f381f251ba5e4c8550ff91a5e34b856e977300e40518193a6a207d20bdd0f307d905e60bc819302f5283617484a1252d1ea63a887a893cf2ee45068443179127864f389e113cb11044f2547b80ba0852a3cc5210e2d51de0b28340a8eb018410954738e6a46c2327c1ad0c9e0a72a38c05f09720f82a37c32b05814b2e5e48a9d18be4b2c63750d3806a434a5a8c1cb16a151b63ff87e92619193e197808f0c9d49f6197825ea37b06cc06c5133a37a44a44034b518eb249f440341db83b644ca59fc04d00d9029e10090d08147029c00180a280db00d4036487980ae21e23c0c44316a101b60368781114d2cc605b829c8cbb21ac449865c96572cac1ae834516612cae5958351167d4e7e9cf8108a8d706840d680d8a8d303d415f5467839e061aa32c05707bd0abe34280e7055d17562ea83c0a8c7042400580a4a8c3073c06c545f80320972a2ec29704b505560aa80fea6bf0b849af52bfa6524afa212c5fb084943a62c490e8a1a71674869545b8b2a1a8aa0cc50328314e662c99398a8b300ec1e053ad85a64eb29dcc02f27714cae2d2932aa70b165c9c2538985ba4e228d6c44523594b2e28a92ca8f530d443d450bba66e42eaa17c5b9285d509e07c9426a5bf072496f52978b4a4a5a9cec0392739311601e8c44a1b30b5486c46d187261b429dfc1e1277d515e01d83c2a8ab167486f50ab817e42aa93bc1c724ed49260e49248a40f142c90344e38a16138aa05c5a5281509161378244a8a71dac8994207824e081a6d5c0331b554b6e11292da9bcb01046f2476d86ae1db293cc1c324f149d60e29274a45b1484916526383b2498a8b2c3ab22c9228e0f088a2900f1d64403455f889e157a8d3c0b9234d42f629e90bca8a306840d680dea89f07b40f5944d87060e1c0ac8340a897165c4534245810617b412254498b420f0aa23c64f04b151160c28110a887436c088544187ea02f421b543f8b7216ec3a6543d84924f0260dcc35144a110c60d543b83a6156aa1cc2dd05c23852a1bc7430e7a1a54323543580be0f72a19c1ab03460622a18c5fb07f150be2f985a70b1d50b62e083dea857016c0de4207840e0c22983c22d260d50a607390e498ff31e410e8c7ea84f06c40d794259e660b02a11c541017206f2963c85b107d1936326858e8abf147c1f892c70abe06840d284fd0e7a1f1a96fc0ad088e4b7c8a748bb8eb222eaa10c0af088a18f42105259a76a17ac20d92590c214a5e0209296a5931cd439e8716916f075445b92930a7a4b22a0fc7672361507685f8138a837126424b8d9ca833132c45a929f0a91505e438880522494d262539348a1cb00f487281f6988b0b740fb4a35988a317c2218a34a6ef086499ed33d171d4da6270937727354366073868521b24da240dd3b710361ef2a0ac3770e35345e29f85411a2d504e0788110a8230f7400790ca9a7b123435145af8b6216bc69e47e38fc607da69ecd3d281f14fc2a083da912b08ac44a4c9f8a7e150464f540d9882143c626531b80964c6a9c7c041271d502e02083c0a22f1dc488b40d38392034aa04c2bf0681501e9f18d4e98b314342898c589a3f4f9c68f53c58a7614f49e253f1883a4fc28cfc16922171bdc2974dab8b32442a68cc53f0a8201340258dab233e3462a02c5f904bd500e0e58759074644a48de52598cb211828c8c53f0a7a46426c3c443015e072492c80d09a2f345c8cf8d86a8034f246c953ff8a7e150468d919f1b594ff639b87450d914fee02393f98b56432a9fbc5f90c694fd629d8c268f171e2c04f53a989c24ea29f9c0f105814ec62d293b0a7e3013c2db83d0a32311cc8c880130aea432a9f7d319221d4fb63bc880ea7d7110462d53e98afa0afa23cc58308f14e8e9d1881298bb14ec29e8a9718ba141c63053e78a7a15049f2c0930c060fe29f1c53f0a7a45229f0c32907014f7e8e686a4a51302c494453dd8c4e11829edc1c527b34f342a653d78c4e19da9eac4cf109b213440553d388ba19f2973c0b10c864b9a9e8c7570c7a071c222921107454f3e3aa8447229e4f369008664a7971e2c3ba5211a42220029c6d38d11014f2629f853d278f03cc2395149877245229e2c715030a14ba659c2e903ed327e659919f193d4f0e02b83dca61f1d7c295930e9527141454953c18de6059419f526b8ea61b6493551d588b24752980d30115014a9e3b186ce8da31d743684f4981ce1a1416a81071e920aba2ead2a70ba9175e11185d6a77f09d445153778ad611b23d0c0850bd64dda3c6c7a10f194ef61949178a77709742bd8212889b106c22653b98196029a050c08501414ed604293b4a76f16c402683d0a76b17ac1f553978b624e5a8b7c5ed04de45ba96dc5b325b54ece2d885d6a5fb1b0497e53b1808207e2866c0850bd643341f54de5807200cc6f253af89d2465a982c04126094eb62d1868503ee0ab407187b4a75749e43bd87faa537070c94d53a981d61a242365297a52e07e29d3c5ed0c294e961a58b12a7471e9408347a381ce00fc3d153a18b7a4dc29cfc76f0f39456e24680e922b54e7613a81f4a737021427083eca21b44343085397809a4e5a9ccc65b0ba931e663c9338a72f10741e84817902e0faa3e7c7cf0f1e))) (q (q (ReplayFast.packedGroup 6 0x13743b2855caabb55747f4902509423b0aabdc5710af618d2abcc07f00a2015c21d50af9f8e42bc786557787b64e961f0805b0f8d2cae5958b11274a2c8aabac05700fd404e8098feb09163b12a85c5f50c690bee3ff87fb0fd21fcca8582fa86f70dec8e755738e7a1cc433b55718e7a1cc433d556f8bbe176c89b52e7a5ce4b92ab6c1d909ba1d942b0410b8bc604163b1867c800b042c0028104aad716f42f253db8eaa4f6aab4c16d02e23ae2572ca4915ca0d5c56c55678eaa1d4460a4a7b8a22140c53d4b0796022c1c2868a52aa871444aa15565987a2ffc1b18a869f2b39f41338f94aaab1674a2c521d83964872a8ec6072a3951762fe945ca73b167c9ce45258dce1492a3ec6c128f951d62e49474a30f0ddc8c34f759eea086c78f55298cd254a2857c21f1ed542b68569555215e099c73f55638b7216a42f25561aa5e125424b8ec88f931f243ff542d80ae50b2aafcf17252e3f8a852d0a51d5e125c23e8ef49813302453c8507180d54d602a953c90b7145c42d880caa63099c7d05117a22e20229c7c5a5271d3a462468e90a3a34554a9e409f813e54d4754409f89121284751400b82da0424005809ea34b168401f84a123a144aea98912b2349556eaad8fd8aabb5574764849b1d75557624f849d1fdd556e787821f1ed9556605b80d88b87170c10852038eaa480c3314eff9dfe389aa53d4a71695555e56f88bb15dd55568568269215d554e8138e3b04563c82aa8d1bd22fd553e5738aef08822bc2aa6cadf15560d7c525520da41a4882aa5c1cb038a2922aa4c49b078548369069516a6fb02249be5547966e296c1a48b2eaa8b397474d816d1e39550e2818a50a3a347441e051db9eae3a9c2468f609db707ac1404ed58b42476a768ced11db6122476a4e17844e385a7c1c0e909163e0a92dd3b124b6502aaa0c48923293df62d1902a9dff3df477f82251e6d3df6115821d1ef954fe7788aa6aa7b170c109553b8b66087c9415539806a46528a3d1470b4616947f75537aa6e1284245905eaa6f414c246904eaa6b122c7ac5319843a4c62760d01f09423b02a97cfef1fce126475d51e7a3ce38e4a978e08a3cf54d48f38efcaa6b08ac10e8f74aa6738e41148e08aa63469424684a11fc954be115821f1c2d54b634186a4aa5730a460b8441184d54a62dc95258b4e17929ecc75527b13846a928e10aa4f2ba4577851114955496a92822504563c02a92cf51043a3e1298cc04b214700cc98c509fa17e050284cd09908fa125484f5099a146122484c5523807e12848ca552184ea48a207ec69301f94d1e2469346aa3f167c0fb551d8b3a050a911cf1704ea39da7cbcf972445429e5968a7716660d4c5f14f97a14e3e5c1328f20a4473e347ed82691e1d48463ab921124452cb6a8e835f06922cb2a8eca59068e29caa8dd2fb08e53bce77984891dcd2fde5ff8bf718010e8e3ab83a2aa333f9c9a88f1aaa2f1d5c331512ba2563afaa44d4892a2b48043304bf788822fda905c7552415544e0e595118eb2153c89492e4aa1f1d5c32f950da41a488206dc1a30366036aa79c6d9029614342725271a9e60b0a3fbd2750fee49c204ac1ab0366025485f54ef8e961d242fe826129de022c0de550b832e0c92a84c44317ed541e31594deaa0b07ac13f5503943e0da45015501809e07faa7fc34f06a229fa5b8c50514f52d9e5bb8b6706a22dc2a7ec1cb0a9d1e5e1bd87968c5f18bc2c747978c661e5a07ec0fd08ed4d462d2935093b327641ae8363139927664ec835b141d53ee0ec8560a9f3117420954f785660e12a7ac34f17c54a8e28992a2a9e71d2c3a480f528fd53c61278094a9df023ca7443e38b820f8aa76c0b9086d53ae5d98baf0a0a2eb2a74c5fd04c1539e2838511184907760ee8560a9cb17041ed51bd834646f2a6ec57129b9538e53f8507182143a610390e894eb0d141ad835d14e95386141828906e60982a6fc1eb050553762b9865680db16740364a6386b60d7453154d38e961cf43a4873529a5531e4bc88e906b624eaa42c74b0e920a5c14c9484a1f71d2c3a494c7293643eaa6dc00f00220312a6cc0f906560aeaa6bc5fd04b9535604781bca9a7463c10b54d1835a0d02a67c52b08bd53360d194b8a997044c18554c98296067aa63c5fd04b54b660f581e903da4b62993c4dd264d531648b89150b1d530e2dc85e4a98307a411954bf8392110c2a752338a1e48caa5ec57d0b06195a263d42d098d52ee29686272591049e1838305024e084aa5cc1b301bd52de22e80dca96b0d6c59947af8a2a1ebaa59c149069e1f12a58c5f30c6952be0f481ed060921de29b92070db2215443b464d8ca21932a56c5270e35521e1869486a9570ee41da84bea95307b41dc86930b1d529e5a484411681249e49289270b1d3cae16a8f2aa94b1b840a984e4a94707ac0f48b30a9431174070549f82b60622a4ec1c5139d526e045825ca9331b640a587af8e061ebc0ba52a3a5461c12919c35d2265038691f80e08a4b149491953cba7960292a4bc32904b55256094830aa92714442a444b1823212c28d7d1af0a9927be223844113dd156628f8558a92306ac185548f89fa13dc0af9184a91b0d645a852158eb24854403548b8eaa153aa44c7550a8d521e1ad8b50a90b193c0de5319a63201aaa41c5b12505520619a81bc8cbb) (ReplayFast.packedGroup 6 0x13321e7c5390a66196c13a8449106220dc44388810c22159c2e840a38006359c2d48d0d197e00e42d58dd504ea164429c85350a6e14cc1e38c7102d231cc6e886fb0a36216443087710f221efc05293b901464e740038c93018e08641e795751b4d31ce29a85330a4614a461a4c71997e00e46ea8275087e31c42008db70f42440416f8d7a98e332fc6ea85390a6a374420a92c71b8e31c454083f1150931c60b690c719c5306611493948337433434d91008007000c69a40998a7214cc32d92c70892364441788350ee221749b9814d1b0a127c2488cd5269e3652001cd670132066c0014841881e0fc460c46678a7214cc32d8448800715d42c885390a6a133c638880910261dc440a87bf26e621041f280cd07d20f9c0018081011215ac8fa8cef18e6199c69d4c7384c6228c12346678b2247d42678d4d1aa615d42b9934f096630b4333825f1a46332424d82e9232930b629a8537185931c6a0583bd0936342a420cd3b0b22133c6a08d5318e231ccadb88411a0531ce02091f51a9931c629a8537096630641f88c2c983314e429b8c18833702646b385750b22066c638803b099e47d41e088090ee220549b980cd1a0633ec67f8d0709d212cc238484188d2210440783bc98e3066c64d47958a3e3152267c5370a6612549ea83bc833702642e585ad194a164402083c11012205406684051a81033629c85352b9902666b38575013235742d3819b1012204c06688150f7e133c64a8c7b2b9e0104ae88c8b191a13a48cb8c75277e31da267c80b106214e42998d63089611240658c9b10122054ae78591006a47d42ba879500ce4e3c1748cb9099e325a3cac8130f7e1e5417488a30c1a46923cac809102a573c2c8803523ea15d498e8cd11972133e9d78cb4848f32e464b8cb1269e32ea0cec4a105d200120cdc591114e325463d804122950336407885d019a3254648849b0299033640487710aea164429c8537006a47d40668495093612846e68dc519c24d3cad98da4819b203c42e8d63029a355a04ccd670b220264404940b077a43bc24a8cc5026a341a04cc83b01321224234409981322054ae785750b22033409a819b077a0674407419b892a126c0cd419d90ba214429b8533099e05340cdcdcd1b864ebc6d940cd819a33ba0a6c5350a66574a066c099048e0534020940b10261efc888880f10ba1e940328535033606540ce853318e203343ca913d18e618346878ccd0942145c0bb80049a1f0ba46664c73a816204c3df88a3199931c69df8ccc813301942c8872d0a7214d40ca819d0e4e343c02091f5048e502c0a68809102620543d287bf0ee231c42d38dc91a4a31cc67288a304c6197c44b8799019a22e404c826704e2218c1f48d271b0635bc9de8db898e731cc2bc85770a7214d4298804301e600ac04083e91ada36e2692c5390a6e012402b83cf1b5131c6687940b10121dc440987bf0f4a205403285390a6e34946718c710092015c1e78da698e3164402091f51b8e03cc0218c712816202440a85790aee14e429a8531005602041f48db71adb024404690f09a4b1cb429c8535032a067439388a304c6197c44b8799019a22e4133809904e2218c69283e91b0235b419491791b6d47d624491f49a1f343c68651f5878647d4234c5350a6e1a0c2344d0f8b4e343aad7c5390a66112cad783bcabaf136c9b752c78a6a14dc34184852bae4b1c23455d78a6a14cc37d84850a2d575600d9184aba314d429b84890d0657441e255d38df6145aae8d1f508d1573e29c85350bd60f9a9b9c5390a6e4dca622c2291889573604283e8ab9705b428c55c981e600aaad9c04d079d091e29c8533281656bc225414d8a7214ccad940878f96021c123814d0edd571e34482acab8b17ac1f653db8c7a144422093daab87136c03955c18eaa15325dbc447088a2eda90ac1cb242956fe1ca86b70e99042e325810aa5af018496b455b83b2156a854c5df0bb6163a765d0a9042d3a7e74f82e905a63b2a96bc5c907bd1af635e84c49e530cc496b4e9f9d3e0b5479455b58c96185cada829eab7b3ccc15e53438b464d0aaddc0190176085430b55b98d1e1a2c3a655b7893612247ab55b58176097aad9d40b2b5e1122ad8c5bf042956be419880cab5b116433e55ab83820dac04e8176ab531ba41a055a7838e47ee1b083a0a2271d8c8894d79816247ea6bbcd791aee06f2317c6b30d62163a30fc61f0c5d569631e84450cc5487e0e3921ea0bb4174830848920a1568e35b9314a43f487c06855a18d6e029aacec7552b39567e3ad8716ab3b0724223854ea44b073c22b9224ab3712f402f83e080e71ad4262407180e6000403850afa03e40942478fee9eeb42bc7ba822904463bf2accc5f707f1565e2e2874cab2b432c20c5583a65a560a8b1d1630311564e31e863f16f1564620a93f90821563e7e28fc90df63f2aac6c6e70e2d539695982a30caa5392ac5c10f021a0e5c8e181bd02ae4992ac4c44f25e5561e994802b2386015415142a583d20a925f2c35106ba2f92ac2c1c70741560e601834517d94d8e29c838f0c864d8c1495581823e04e2abfc44f087155862b8952fa74a10d281ad0352a5e2c641a28b2eaa5f0d641a38b94a06b2cdc81a8b9e9d835584760952e922f245c5ce83611765245e1ac83671805245648a89170055074e29481d32afb)) (q (ReplayFast.packedGroup 6 0x32c601f93a29937200c41684450c7a02bc9308801112656943038414992f0aa48164c95816e324e0e7935a991f3ccc1614c8d888a4832644c68301d24d72643d0db022204b48ef4c818086572263dc7530296143494d4c778a9a4a7c2734c7588a219f2639c2d51e451dae3b581da98e3170c3e9867c98ab111ca8a914e98a7096404594d4985f086c10e8e26985b385c7b54c238c7e1d54ace8447279927163aa959d088e4a124c7c4eb08e11bbe2cf86ee916754dc76848958af6160c1608126911703acae348878e8654d418448818bc619e2430c5dd0bc2163a42ac4112b321062423c1850511210674f903b05a23ba2377c03904ea1bba152c1eb054920f6294943a9073178c9534123872a048ca3f88358d6e0c1a419d295030d1f8e2cf910d27391e86021944302fe43c23cac61f0e311cb618881fd1ed51c9eab48e5302de39ba35ed2ad114d183e2d187e32a5911b6074848d0d0611b2302c599045636ac94093b28ab3142445a45318a164af2260c50b25c622cc45a44bf90aa211a25dc6470cf911be2de83da82c71484625409982c60262217c1cd02750fde0e68188848f499c1d04195899e163c1fb84fc82bf0594379833c814716f49b7400380061d9421f824700061564051409982be00aa001c5390a66307405182470132000c3968531032a1c9c299843f085e0ee425f846f131e193426084bb07aa133c2c783f708721f1c5c081ad037202e427e874d144e1d8c61d8c73245a1d9c5ff95652a1e561430387fb0c0a450493944c18c9a10d421d83f703661af42c744bf8a6e14cc617442f81460fc429b8533085e028c6b3883318aa1a6c5e1442f8146091c21f84bf09821d0c39e842f264a130a260c43f014613040d9851a898310fc12384bf0146130c39d84c10a370fc43e344c1835a10c427f44bf898212fc0d987430875134e934839e83bb1d940ee40a38146091c21f94fb0eca028a123c5350a66112c123853709b63192123c60f0896091c00185370a66146c3ca83b9106a1e8463489c509a51e863078247087e20e429087a09073112c3ca85370a6612cc61748358a6e14cc21f87c7086a06b4259922d18d11e5630782470896146c21f87950a66148461e4833887e1e5429b85330a4231a228dc51b0896359c29b85330d36136c5e1482f8a6e14cc5e147a1886a10dc39e92ba8f2b13dc27c873d25851bbe3d091008ccf059490d460f889614cc29c853709b631222e8c52109ed146e2258533184d134e237864c899f1bac377858e889319243e342478892091c1f885370a6614e4624844b887e55b2224c4d70a7214cc12383f118390f3e05c843a848f136c616414d8ed248da051c5350a6630d204cc0991ace112c2678d34813302642258d6700060f24200814d0cb6165405183cf19fd05362ca8c750ba2326a04cc099029a112c6b3859500060f2428d8c90829b112c32d8d670b2a000c29c8533048e1744224883510ba053424f90cb008e3312123c0031ace091c24f83c9110d091e6b385950896196c37d92c70cce0f2c26984c90006053442e885f1116227c2b1860f0ad61a941e48c7b05d209d412340999ace112c2678d971ace112c26792c71b22199c269865b0a7214cc04c84490afa1a4c41c93711ad61efc643889519ed199e6b3844b099e196c29c85330f2a199c6c247958896196c6b38595000614e429983c9089220bc3b893731912174467d4667a6e6206441984488a37174468544d38896196c6a985390a66112441a88510a6e14cc26944cf8b2a199c267882f10621dc4405937321de0ef48a588a709122182225cd670b2a112c28d8d99099e373c3ca849b094212246e98ce51b9220f42598da926e61dc440483c10076330241ec0f30a6e14cc239851f185d1e562ca8d99099e373c29b8533087e0ef4404877110764dcc2348da91b9212cc61687951081146e225851b107a34d2430c03b048d20f66b388611a81146e28d844b1ace165441e8c23077a20243b893731a76359c65285952b5e032c6408595077a202441d846911023532611c44b1a69220629a853709664f0c1f88c52907b101469a85950936128465e8ce100760f044058831026a20f240fc49b1b99146e6a9844b1ace16542678d348897000c2258d63081a100c28d8cbb1b66033440f883111020f24647451b8006359c28d8c71105e205463b80cd197a127c6114c779b6a127c9a08cd898e3000c28d83c91ace20f424f8c231102221a611d341192d20f665e88811921146e0018d670792146c234883d107e20c44108ca511020334645451b994a0f2429b8c23019a36c46458881105e1dc41e9851b1b3d308e1e48823103e2174418888119220f2429a85330a3205b4443d34118ed220629c85331101213e0b688231097217428c451b8966308a225cd63081a100c0018d670a7214cc28d8491197a36d4066881f1062112c06583c91921146e00185390a66146c425884f102a20cc2258ca5019a032c1e48c8a9103032c22548618b2a21666528837807603342ecc81d0781091e65c8247196231d42be85d887df14e429a80890be20fba2ecd37119751746115865b0a7214cc224883711021762051c5390a66573c2248831103d000e00180a30b5216ac42c843f0cf2196c2e848598b56358a2e8c5390a6a14cc60f8c3b0abe30da28dc5370a66) (ReplayFast.packedGroup 6 0x30bc4c881d92ada55f4752879310a6074c28f8527130e23a44c69207133d3a9621f82b1255a019406880af1d4930be46681c7056229943ac854f185e21ac4c190c3212e215c4994f3f920247d4189893a985f02bc22191e9297d30b66178c2c8fdb1fb43db4f078e7a1c6a1c4c38902964eaa76fc6b706113b763a8854a9d5f00d49bf4ea5889e260a6bdc98908ca499a6b5c73b0e35156625884bf0ab112c623284b090f721ec9d94663888e198a646c1cd030d29d6a0b94fc94cb23342218447130649cc4cc49c786de24324e2c1c9138926f67c58f0d04ce39b24dac1c923d126be3a895a7225252fa4a6c07d235525161ab91b4907f053c8f942b18992477c41f84c905624aec4c8483f907e262249fc63d19190ede1da83b7087e1104a768982924f3c349a88fb8924735ac24a847d20bd23d60e6818711df06ac09e484d92760c344aa44d589aa21341df4843892a3f9241fc4cb130d12063ab8664856320fc4c484810562249c1dc88ef127e210c4918987092a11f483b48ef91ea132c29688ee91eb14b447a493f938e132c4da4843a63e25e41ae89450996210a493c52911d1210e98f897906ba24fa240c83f0562249c53289af02d212044de8842890300a41d98017090225340888edc937b0d8c29389bc94cb249c1588a65263e25e41b18527133d299615881691246261c4a6c029002e0ee44a6492782d220fc1588029002e0ee44c489271246261c4a6c48108fa044476f4927924e4c7c4bc835b127d249e265931f12f20d6c4a2448187660ee4240849720dd248e1d983b5077241bc253906c90874c7c4bc483f8992477a158c2b1130d1f960e1814b02e91f7e36c87530e0515de113925e858b027494d42b180520ecc00b83b9288a4292075cfc305ca098c0128585076e0ee42bb82c505920b1c79f8ea51e9a3d546bd80eb0d124c947ad92c72752210c41f87e510424db4783825f23ea0c6418682b08aef15dc3ef8f1b04363dca3efc57704320a9c00f857f237e08522c6c5a5272115de2bb92ad076a0ee478d900f1fea16949c2939120361ed4071888b05da0bbc7b982310b191f0e177888b0fbe1f0c2db491d883a516440e93b4921b056419c457787663f9a292ca6514e90b9617283431e36162401485770b0a15fc1db903d129a4c3c1bb837f06fa149429682c1121a249c49189791e8a0b1c8998503123925360e98f9f129a24fc4a28eaf0a1e4c94829503d802e00a408892bc9f47507c1c24f9f8b1200a41d983b71f3e0b7c1639043211a421c160940b06320ca440492c31f453e7e2c4802907660edc81e90510582502c18c832910121f2c7cf503da05e0b4c8304f9fa0aa45847cf42e59e360ecc17290712816204c3df9079076641c49d882df20913d161db83b9208240fc270903c8d571aac223912c85cb3c6c49d82d705ca41826bdc0290766005c1dc8f451af604440c28f5aa64b00a400b9444a58f0edc1dc8f4d09c23d52961c7cb22c14af6757898690731adc41c52bb8eca4952956cf1b1c6a0ecc1da92ad04323f9c01a8ff5077216947e192bb25fa26241dc900f0b1200a449d82c71f5e0b0418c926708ca261a95dc95523ea0c349f752ad92023c6c1138fc29df31cec39886ca8b6f16dca804eaf87660ee475790871df2122c84d529f8d924a1639d8718a14b1324852527388a20ed41db903aa4d3144c0e287510996481c94f854aa4cf0edc1dc89630cce2632930c7612361486e0e89134a3eb507c4bc4f2d8c9618ac94647a99ec23cb41658f348c8349d43d486409f133e2473582671e15477e35a94aaa3bb1164ab647af82061a6c3d7517583b2149cabe516f83b255f2888c6b509ae52aa382c3570e0917461db83b90dce174284bc655076a0edc061843ca0a70ecc1dc904fa12e421424490a0a077192421a472181861c827a5c6b7060e068c89a43058d6e0c148e481269e8f1a3c2384ee7839a4bda532c36314c929d65328a7526ad3b460e6949e9d9b114496b4e9f9e96414c16e8ee89c2f348c88d91be960f550c5834dd58e221c2c3a64dd3870a0a226e8d381082d373e1b991d69b9b43c40c44dc982c253c26e3c44115cd370e2e286b526dd36e6324942c90833a7c4204da98be617d43a64da79df23a941698ecc9b3318c4310858e9b0714bc42a4d81a2e2163c2fc90d685ff0bfca4049f38e621a523c0c9f30f022d8a57bcaf708862c126bdcf471eaa122c7524125824a130a6b7c7430e6a1b3a6b6c37922e935ae827847f20a5357677484911dcd096612e82590c020cf263bc14b0db231da261c6b5098535062fc8d409aa700fc1e04d4d8e661d0c33e4d41a80a096c04582a287c719241f14d3ba01a401424a8fe29a4f02dc1514d258172192422b87c69a47048435a84db0985343e08f947a9a1b477400248ad915a3c841388e7e8d831b04a4a4cff9f6a0b44764484190823d2a3e7c7cf22dd175e2d985d699cb012c6724467809a0ec43b8876f08ce0f4a672c22100dd338e145824499ab108c96b4cd18bbe18ba664c2150fa6016486b4cc18ee24eda412c41b276d107e05781c3071214e41d193d11006532420f46158d6e434220fc8011126200c41687990eae071cad2863d015e164c20f80cf0bd6027404b8615104a571265dc511117529c60a4835702ed29965328a7529fe29c265cc49b28ad)))) (q (q (q (ReplayFast.packedGroup 6 0x9ce13982a512220d9447142a5869a0d3c46e4273921224d41a988de84db0484ae140a98eaa18f48fb9298804f24bc1c58027015222c423040a9925e234c05494a309b20a9422188b111b102a6469892f04da07b40f481eb29464ca488f829d0e8618dc39a873d11b202a40d692d9068246c4463875503d623240e5827311820d1c7c88f1704d24832139c8c90396231c462853304e60c6c2ac88db11860c3490a850f11a115661bf88c3117e0c3490a851111a10c6e1c681ed03d207ac81b8fa111963dfa139c3432a0909b6497826d12ea51cc994426d91a6031c299892f071607a40f5875904da235418d855925ca09cc994829d0e8618dc05492d9119e255a18dc26d03da07ac7d6831b1f212356458899484db24bc469826d03da07a40f59329223e0a7439e94d112dd0a961c581e903d6447c4d4426d8eb20e2c0f6826d1c9a4b94139896500522694283850511d6461c4d542738a02326a136c38b06860a944b2826d2a0a2442136c1eb11aa46b413682731e0923560f5826b04e23c12469c027125e0e2c4d388b1138618f429c81ed03d207aca519329053a235c26c87430e6a1cf405481ad25b20d044ac896d119e46c44bd48cf871a07b40f481eb0eae071c7d68f911ee2232e19082f986460bdc17c8872916307a40f5911e915756a41c048778d520c2a382c7532b4d1576057921e89b3009c497838b0aba136446b455d804e24bc1c58447088a269a2acd2491c9a136622088ce898f144c72644c1898223741a4891089830d1c1af88e28963244c4bf835512bd0a960f681eb06720cec0d6873d054912ae0e3893e8717030c32a82a4804f074c497932903d607a414e81a5035a1cf439a92cf0b16009c011858707160fe428f84fb0aba13648c2438b925e528c465892f26521cd40f581e9053a0694255873d035a157426484fd0e864b640f683410716239c4a986af131626144b084b10a1612fe25f88b4871724bc99481e9259e07ac88f829d015206943a192d90af2005439a84ab0e7a06b4865801d036615742c5802709fa11dc26384c903da0d0431b89a3135a23c44db850b0716105c319891f013a39ea255c92f29464ca40f492cf03d6447c14e80a9034a1d0c96c81ed035a1cf41a081b30e6a18dc2c58027003a140449984c90aa248d428f8477098e12ac1c588db118a231c46a88d10ab2234a255c9ab12ae26844d189650ab226921c5c93b0716238447188f311da156447b438b871625ac4a7896712de25c41c686af0e9e21da1c5c5790b0e07ac48d86070c6a09fc1a1838b12b626fc4e4855913610e2e0e0838b136627042608948871705241c581c10a721b6c3a78705116222ac416819f0f6612aca10491b83d642b4a6f89211256243c48d85598d5e156249dc9ad137625a447889b9136e1b641ab874f029207043d78940898f1d0c26349338ac2162c2bc85870b0207ac20590ad29be531248ace7704ce3c5a480c63d0882545a442c45d110923a6282926c919b54c474548a983d64bba014c16500511c2600b81d501ba386494947078e121c8c38348398b7e08c48c947d789664aca393c03f0b424d7a321d1050781174661e8a870a1a30d22c4c5a50b2e3c7a2c2d003201a3af44548f168aff011403f447b802e1bb437890a887730b4c9a143b7892a11fc84042e58922123c23d90828563142c28a851118d9076e3938f808217192408240eb8ec631d2036c1c50386070450d402983da07ac3798340804b005c0d980bd01820504640813c803f007c1ae835b152d007e5e0836314d5005e00b85850049005e8fa8017003e0ee2012c2b100da3f0a00fc3b714c9005e07581db05ca007c2bf89990bc6005c10b84dd249e26444bc823b00ca01f4617401783b6266449d806d056200a400f8025002e47d4085843f0b122454a468459132116264cc8f2d03b50ed63b191d881d70b942c48029057e0ac4075806d205d076e4cc81db1202007c172857f042a174403683b512aa23348d391b7130624cc058864303fa0a4c3eb91410fd21fec986886f131244444c845d192f21dac46641db83b647d41588017003e031c03f92ad185e161626e899083b7076c1588065255a13744c88a6523ea0ee603682b10669076e17289990ec6076c4bc801f0afe08548db890112aa1cb449943358eb229d2172c06d0562007c0128585002e46fc30a811f13320ee495682e5107201fc13191c103aa486405b825f066a35da1dcc6b7237e18548fa83b507724bf403682b10b1200a426e85d12382192c4c88987058224ec18c92331af6267c6ba86d08ba3178c2e88883826a08f22e8c11f23ea25342e8484d8462179238ec6af09610ece21e846080e31444a59406d9e7e1c749858979043201f4036884d133101b615892ad09ba26440e589870772348c06383b3076a0edca45951110d6224c4748e331fe63f94038806d0f0a181c44191730cc101b61da83b91fe601341d98fe500da4052474c98905620ee42328d7b131a3bc41a588e9217a267a426c7630bc621343c9c6b70d911c768fa85d1919a1e4c26e8991039229944c383b91a4626241588029003e009400b83992a220d0c75289151e8a267c3ad85d10c662634a0c89630dd21c7429694c69e8b0d7449d4ea5856223340e48a652a220d6449d4793a3ea0ac495680650772348c4c488cd038e) (ReplayFast.packedGroup 6 0x1e243324939927a24e24a8c09d25c1253e0f491e711fd253637394788f0f1e1c9a949498d6a1b2a4a1cfad201a0b4c78b493d83da46fc49e894312a60bbc7da82df1e1524f60f681e91279250e0f689419f963c341698fa6819f0724067493f8eaa199248ac0ad122924f67b48efd05a63de23c4c60b0c1a18fc0e480ad10061fec3cc914101a2033c8ab8293005e089404185b30f1124ee7648eb505a63a6a49bd13d2b5524d6291815b124124ce5d58baf09962ea2497c5a70c69017e02f942a9257027492249298126180c12e49258e621cf423d86749243073c0c4491f839a46740c3491d85820b3248dc0c100552466a3a843925ad245622381c923d5041e22289e48003000400481068f63010411391150b190f463d883d080c716042df85bd00c600aa489c67712231d0c39a86c8909b132ca89471d8b7e21322e0c5c12b2d12fe25f871c802f005c6c0490f802e366230fc0170c3d242600b92d091ef005c66848f3802e3202430c01710c11e5600b8794832b005c0ca44cf802e133a04cc017013120ce00b88328977005c25d48f1802e561a476c017252923ae00b956e8c5f005c31748e7802e562a472c01724a5238e00b90a891c3005c84f4095802e0252326c0170c9922de00b88b691bf005ca1b48dd802e50ba46dc0172525236600b931091af005c95f48d5802e4c4a469c01724c9234600b9170919f005c95248cb802e42c2323c0170c8d1f7600b87dc9193005c89b48c7802e4302462c017217d00ae00b802a8b1f005c2c745638df6158a461cc731e150ee601e86850771230634d850f0e0509e613c8412917f07a47ba401d8ed607b48df801d03d624e44de8313061e2542458c73d0cf922a60f681e906050c860e2832080e3071403843b789220eda240c63f090121de2ce891c8a4b0e64292482186c631ea3fac5991831162ea4282f6854b162c15247d5a89e008a3d9c75929f91dfe347898e8ef731fc67646c18b4232e2331c59918890e8e0e383a28b6b1374ad145878eb2559a001c00319b515e60018d488ab3000c6c644b1800636fa1cec003196d0e2e0018dae869b005c14580272385002e01b800a864707148d743218ea24a8a17cc50d29310bde2fe90fa854b1aec87442798832148c1fc4273985a3bf478682211c11044e48a8f90803b0074a8384b0803b073c00e80230686009c0f681e904e61b04a83892b121e07f415292e504f2044a152c02703da07a4360890f03fa31e440187fb0ff245046bc8919017234941f290b7219e24840a28505245d09ce1a682732a0e009c0f681e9121e07f413cc77f1ed109ce1a680230686009c08992e50ffe1fa4a83891f121e07f408c83112231044e0f681eb2a0e24444e38912803b008c1bf858b0af2161c2c094c5004e07b48c3801d0482258200ec219003a07a40f5801502263c0c7b2821d00fe386a089c1ed230e008c1bf837d0686009ca679225022609e4139891325ce2462139c02306fa07b48c394cf244a044c13c81ef04e509e610c80230686009c4b6897b134e0c4c94487d522821fd43fd82a507361c8c91d4273a44a1d74011837d12ea07b48c380230686009c97287fb0ffa45043e8928904f22594303921d0a5a56344d2411380460d0c0138943126e4b9c49e402385ee09cc29681130eba189c89785790046161c00a82f907f21144aca42f982260bdc31388b0822720842da827302260be4a828321064622a4489890f0716249497287fb0fe64c840ad892125a624221c5c39d02250c8e139852d05ed0c860f681e904e60bdc2968f4306050be6331811384e60bdc8a9811282a7054c8f7411383d60e2c2da855911522084013838f03da07a40f588c11252244c056863f038e1d5c9108f8d1eda34c43fd832106461dec17c87b3022621dc48748a9904216d401381eb252116d6a8288a90b6922c613982f70a5a15e400a928a91532084013824103d622a41388e66915307ac781482183da07ac17b91a912c11dd605c87c689634754492445b9cce099472e439d88b60bda139c27322ea0bda1c5c2810c660bda147d2e522860a4a146c8890ee909ce13982f70c663b6c139c38b03da07ac17b91a9004e07a4258891111ba24940a481c504e615647b68323051e0a343bf890f073a473c489477f85522422139c1ed03d60bdc8d48272873b14cc013838f03da07a43ac92e510061fec0cf839d0f6512c60f681eb05ee46a413988a887170bdc8e7838b03da07ac17b91a92a0a12c44894663a2a20bda1c5c26303da07ac17b91a904e60e2a260c63f0eaa455c3bf8662896313047c6438b83d63e3217bc2f71152208217bc2f71042098c98f81ed03d60d841b584b1121a239217bc821263e07b40f5897f05ee0d1c1af8971121a23da17bc821004e4c7c4bf81ed03d622c4120897100520ce41c58159138205144ae88f70a6a070c4a4830d05ee200c1cd48b183da07a40f58f671f363e741778dfd12b90c961a288b085ef009c1c781ed03d207ac186902d1ef63e7417b828d033d090e1928243064d22c61868c96904354142dac58b0af2161c2c094c48ab307b47d444d990424df21cec6a929950a960f681e9073a4b941528904871707b40f481eb06760ce439d9490869b07b40f48dfc863715e42c085e48487090c2da42a5862237f44ac4027925e07a40f58b31004d)) (q (ReplayFast.packedGroup 6 0x3404254880927ce257c3e58ce319d502c61548d1103ce1ecc1548541035206dc65393fd10f221ec027803b0162356420283ab19fa34244b68d01077e129c042841d10121dc440a83cd0ace0faa154c1b7199e0dfc653887b00760eec154437f90f61694653803b06fe0f0440987bf2762440413887b3016235649e4887b0776259484c93c51afd0eae0db887b12da11f468441e7999e06de6b481b7280e34a44ab887a836f21ec2d08968809f21ec1dd81a906fe02c46ac87370e8a1b2c09a804f08c606dc7c1848b0b3a16844b5840b1bad06de43d837f19ce12244b7404f83521d1439b86cb026a1b242a0853f036e14f429d93e308e611c418380e500421a042c1883907f2333c2a0853f03524f0c43d83ab06fe00fca918dad1afa35c468d8dbb03ce0bbc0278cc3055a02143bb453b90f60dfc0588d590a7614f46e58cdf0b42469401f84a10dee256c686496f8d06326401d919492bf0154118923890f734dc0d487370e8a4cec36447b3826a06a22d7c44715e90ac62be85750bc908765e981fd170106a664185af0352089c1bf938f006602c46ac853b0a7a08746ce85a303ee1ef43c782b11b1e102c1fe8caf1b36362c13a87b3010a467c05242b1835216bc113837f271e08746ce85a30562032c65742b186fe428c98c804d1a2d08760d4837f0162356420684070802257c4b781a90b5e089c019837f0b4607dc3de8783263a08748878d19193e368c3778da0835306dc0d4887b18fa0dfc663896d12e2357c9b28d1319f20ac4244953892e3172c9fe47b386fe44043dc88890b3e1ecc9158d210bd64f9c6c5496f9b8236ec66186ef1bad25b668293c9198d2596a0d89651b3a339c23e93c91b952596a0d849508fe500466b42a98a7e14f46b489650d0a1a0c15445af836e06a443d8cf50b5e321210ec033043a4c6a2d7ccd3279235d4019837f0b5e4d946be8d730d0655022d7c03306fe357c2d7822b2505255e2d0895692d70dfc66e8dc11b7a3b546c7496986fe3e0a4b3c61b0cf525961bf8d37232a35a24afc53f0a82503c2b8941092bb09d49a8495b82d214ba4abc2d51d6121ee0808138900f205441d93688f6709a49d3474985120a0c12883848e7f169416e925c8dc316fc2f2447988f20fe235ec03f1a1912a66748d1119fa33e464e8d051a1245942539116873f00e49a1437981961af217dcb1d163e141459142b18d061a1468293e319e50aa64ad8d28837732c487741b190f6310a058c7370e7e140405881b10e2d02c605881bb055231720ddc53b0a7a0ac40dd85030a122a7a0ddc53d0a760ac454d850f153106c6058853b0a7a06c40dd82fb06f20ac4288862718d50de629e8a8485f7140c284850b153e189c54e41bb836214ec29e81bb0a16144461a41bb836206ec058853b05f6110454342fb8a7614f42a08a8f0a062a320ddc39f05f64f241bc849f03750de66738dc1093a0de21cfc485090637041bcc4091b390bee6e58dbd093610246c942a9816214ec29e82a915262a52154c53b0a7a31620d8d3f50a7a539c54180b18a0206c40d480b1031106ee67384850936337c8c88cd681634ff415480b104c60de4254874905f606ec31a8671073d06ee254874903761cdc0d487450c360e7c3d986e101b11ece29d854108c10e7e0dd81a901be0e7c6a547498a0242b49f39341082d0bee4b2837d01620de49e483430a7a150430386270e92310460382fb12ae316a3a4cd4f19e2329c27082671a3e350a370c1350d9512a628085a70b52105c9f390ac86f314ec1bc8bbd06ff33c469782df1ad10de69fe82a986f212141544379a7924d946e5849b1b250aa624193651b3902c60588501035206c40c440b18dc225949e480b106fe257c6a740b1a7920aa405885090dc225746a740b18dc20aa44b28501036e14ec29f81a903621d1429e8541189631945af92d506f20dfc0c48bf1178a303c63693c90db61d4c34d8749061a0c4c5ef8b010612029c0fd8b891b964ffc05884a926c51d2629e853b178a31b434d8d7c8dc30aa44b2853d0a1e140c3a487b30dc2201c5b083791821201e1bf837d16711ece29f853d18ce0dfc5ad4749978e0dfc58e46e18552140c4b286e106fe14f45a346e18552132c281850f12ca0d0c29e86e116a21ecc1898865160645043a4830d17c11d262a0853d189a1d240db874506124adc0fd8d7917151b860dd843f22ee0e7a154c53d184a25941a1850103761cdc29d81a90e8a259c4b4896b16b24b541bc8bef1782302c154831315fa1b2c92684c9073e544a154cc0b0a7e315c5e087590dc2072c1548bdd100e1fec3f99123054e46fa4b5c96506fe0d0c1be8b370a7e2d4c58c853b12ce25a43ac8377165e1b840e582a9165206dc3a28307054e4bac891496996ae0dfc63049678a0a4fd24b2c501035206c40c6496396b214145aa49618a1e140c5b0495f8a7614fc29e8b5d16be11945ab495d8a7614fc29e8c6918da1194630439f8a820e7c2818505188e110c51b439f8a7a15041cf844328190e7e518850f14750bee29e854127d63102154c6af061a0aa417d839e92b745246a74959803201fa4abc63d03964832381c69b0a2a1c0a4aac61b0c4a163a4a9c61d0c5a18ba43dc443088a317a1e9c3d3045a21ea49ec2e1191111ae074848b08d51e2640088930e9e18fc22392512666) (ReplayFast.packedGroup 6 0x1cdc09342f788ba098ca6690ad1a921d8c889867b03aa0bda6b4cadf2a262bba6b0cbaf23462e726afcac515be0c345694aeb95d62ba42658aee9ab3328c6b0827519d9353e2808e4c86ab023c12f825d02ba192c478425bab76096a1a3c34718060d545f1434786c20d1c5f6426584ca3e4222dd2ef08b609c41358f029a87098c9b08d429a973edc73682711e1935264568f0f1cde09d47ed4d439a3a4bc46514d378b2e164c7f64d31807e3a6a5efc59f1ef92a165ef8a8505be3bba697d16f081655b2694c5f70f8d349639b88e29a4331ac9234d1f82920c8a68dc08f24f9346628f93e49a2f31ac1854d13a33a560467f41bb894206ea688c1a5036604f20e8c1d128a5343667f82329a13023c12f4ce98b4e33a2682c5a10b4a54747b14d0189263bea67fc5bf0fb933f62fc93f70c5e1c4c3654cf9852e08ca67ad59f070d33ce3a187350d9533c637686f110c132061c981e707570eac6404ceb8dda0d02363c62f0d8d2dc62898b7099d325a431a4ce7a3921b2435b8216999f18046674ce381ea271a66fc6f328ed33763ae867699b7327c3d94cd78c5a18746354cd3a33a0d02668d0f52565333e198825a998f21dc8c24cc387ea1f1a489c763122532e60d381b901b122c639888b0996f10ec51047938ece1e4a659c04f07c132c602e820e87bf4fa41ef4caf89521f72653d48f08e1327e39d832d060d32761cb829f21ae01646474c9b80b2085260cc0191831326602783dc992f15f48c2428b8eb61eca013c64b0516009c1cb87630c5e079a647c4a90429321e24e8986990b261c2509072990717d4640c6ed0b1d30660078c189363369c4d88f2b1eb9303e2848c0e98ff140c2878c1094671da4ad642b985720d043798470945b28b42208a3298fb1d6c4a64c7b89d24f92245c48b09423a5263ac541230931ce72b8e5b09123962636c4a1093e4212249c4970932124c8444c6b8d7e1aec2c74c67813213f2632c5ff03cd25ae0e6896a98bf350414f4c5d8bf2163a62dc715070d3166047940498af0a2c01383970e26187431688770b1d314e386871303cd1bd634886f4989b022c0624c4ba7be0422623c62f0d91311609681330379310e488928c98830f3431a4c2f83f631e439b830112d2163a616c75b0e31306600d88f097e306b40d2818a97c31cec39886c896bb2f845ae8a7697c30d841af8a8a952f2f841b0835f152d2f86605836b14f12f7e5428ea097a707348674b8b8cde169c2fc85bf0b1e1cdc8df883896c30e5c14b85bf079b18bc1e64b5d86d6300a2eac5970ba92d6e22883da94eb52f446e4849826e04bc0de470191da06f2257c0f1005512b637d87011fb9065e43488651092214c25684af0e52065c27248c394ea230a5a9c63d24212d1e16e82e11e452d0626789c29673231487e4b038566095c0154a6594ca27b257ecf151e3a3c643ce8e5c953f488c8054a9b834e06e406f4a958e661d0c33d4a93823603fa546c03722b21e3ca314a8585ba0b847a941f1a6ce07c2197c283065e0a22532ca65168129d61748cfe94cb110c5a44a3b8b4600f46594a31a5fe3f220c9c039032602824b8c5f912e1028601c80a094371d1c39c86ca93cb09d42f587e282f717ac0bd49c9812202343a649678c8a259a30bc6172ac60a8a4e3c737057d270e2ff83f89383277c2218ae6845f0c440fe822e937f542450b49bb945630842218c3c8f1b02140b68037014a1e3400249b9899e13f2403c39308f6079a3cec0e902da00dc403879d021126ce1448283070a0cc44d949b782c200aa4d9c1e70e2e0e4c1c249b19b4e0ba4168904285c70b8c7878f0d05b23a6a171c9b11f6e0b8c75b49b185ae0b1c7d449ad9e1239941378f5e93572ec45d38441175d26a628985051509269e0b0815d0055269632494c288af115c33f49a3839a01d446c81bd0166234c0c449a1834a495a4cfc395023e06f24ccc7630bc647620e7c1cf0c25265672280cb20e91f260ea80b7037908be11787c922490f3e57889df15de0f3c6e34991a34217e4209498f8b4e55aa02ec05d00b206f21bcc03506f1263601b816d21d5262e2ca90c890c7128443190b9289108761cb8395043a31e24c4c6b509b61b2a4c3c98713123bd424d8ee29313120c2428ee8930f3bcc77d49858dd20dc438d49838c9211443e38439293525fe4568fb685ff035c06a811f237e06f445b812305fe2364047816692f7023c0de497983a205641b7818692eb40a41158e3c92e309f4a4b496f8b4600f49af405f88ba18ac20c404f809e017a2e0c04f0b8125b602795bc92d7013c6e64969809e36a24b2c04f1dcd256e0278dd485ff013c17f4957809e321a473c04f18a5233e0278c8e8f43013c3d04123809e048a457c04f2a3521ee027942490f3013c4734877809e56e23eec04f1d951f2e02792088f67013cadf4777809e510a3a6c04f21e11d16027943e8da3013c3684737809e3cca309c04f25ed150602792fa8a7f013c467453d809e4a3a029c04f00a50a6e027829a8a77013c45744a9809e463a253c04f21750f3602787dc877f013c87643ab809e44821bfc04f0c250aa602790da83cf013c3a641bd809e06f20dbd3072a6506a60e69433027902c631786ca809f15040d4887b0776013c0db8ca700764ff443c82a90162181c6638cfd27921ecc43b83ab2296))) (q (q (ReplayFast.packedGroup 6 0x36a2274c4e908e52ede6d1803f0076394a5a3c77f01fd282e5a38e9b140f0b7c76449e793ce2edc503844114153a2e1c38d489ccf087c7bc4e5b84920e1272cc47323f1395e21b843525e606940d994ee9c8b352c1604dbb9d7a0ba48064395872a1adc4b4493ba28e36ec1abc3571275386e395926c9c331d6c623484d909a2cca6ebc75b0e3537568c291f89b9b2bdc11490129b9747f48bc87209b3b01046ce49918af615cc4c84dc78d7e48fa6e0cf691ede3aac3938f789b7f15ec2b985e49b7b14442878a8a879f10fc1e74dbb87724a5c1e18f2327163c2a6dccebd093e40326d7c7430e7a1a543264dad9fba3ae42508fcc9b5324a48564c7b882631ec20c4d3f8906426a463c8c715d134e62d583c89a3b4c045434af7813e3c4254ed02104523c72548d0af15223f9c24d9018952312542488fe88113347469c80891a7d27866a18c5308b5275e2ba86348b5f2a444eb84431539041e4f08af713c2041c2d74da78c9a10ea6d1ce71006e3aea6d0ce7d1e3e09c47ec4d9d80763972279c4f309d610426c0d2dd11ad35e6787938f1f99218e4318f0a99c73efc7b58fbb1f1602247de42a1a66e015499a80b70541068e0d18186900f1d8c4034c438bc6310a581c1eb160524ae1af892a927b123449e470386d21c0a054c441015123063a888c0804b0694012438983860e2200bc939002d20ce011883290f3073443c4c6d893231b2644c1b519c529d63348a7490c700fc431472789421c9a484d329121108be1178d2a857b1a4415e4985838a45123e4c3970f911d863b0898492ab24e44aa47cf888a484a254c1fb0951107e222841e871314d41c447af86d21eba2b6c48d1911119e2b68466810f079404342c586be0b12137c26f0f9d1f8e13a87e29ae307348b14d5d9f723c345068fca9a033a6c75982671ca52f467888fed04ea39c254ace9b1d8e09d47294a4d891e2932249ca950926357254ad085210e127c7724a4d892a34024c8c58313210ee67f78fab1e220ee475d4959950a3b4a278c4f10825231e5bd8bf90e5a2f42442c01112b1017e292805e88bb0c1ca5788c68617008c4698c8c80bf4cb4601401d88ba0074356845d149a35c4a66805f152a22141ca830b0b7e51441aa4d7188ba35c26bbc2831a9609826b8c1ed00be1d8c526867b0cf2177c32382b70e11321e2438c872105352e1418329051134963b181ed0cd234926a0c6690cde16fc6b84c9598160da453c48e5a31213fa46fd4af11c9115e50d83cc81f303e40de405fa96e007402f8a4d051108be63c821b19d9017e117933b003a2934141822f107246dca7c93810652180c049805f29be1d8c2ef8d8d08ae50c427488de9927008c46a4c8594962bcc1b18ade971700840b0940896bf1d8c36444d383861d4c2694b29843a2bba586d4e90032534a572c75d1ade19da53dc08f04c1299e8398c852366261a526c62b003908be22e822e935329a45ce83631765230e2928ae4845f1ab400ec01d045e230c2f18aaa9187230c03e823c922f0d7455c40d781ae03540de48c3803a08bc55543578202230a190c35706410d5668781d500ba1f24109422f845e0d5405b924a86ab245c2ed835504320754a504917845e06da482c64b0b850d56139822f843208bc6c9933700f201d43b189050bb6257cad88d0f24321f243d9860106a90af619682bc845f46dc0328219003a4c9c30a941f1eea172c117490796522cdc3968b0c920b1d8c9e9490380ba084a474cf0f252e3f3246dc32d10f5073e1c381cf070522ae0fe8b0e909b2d341b18a588a831284246906e88ef150423b415d82ba236a418c8ab070d1f861c988e8845f2ccc5558b0b169208bc593467596662d245a2884d1685175698b847519bd14260fd8211095331e4254445f8cea462ca18444d8a122d7a17bc76323c90076a5b8d7905ee00743f0891685ef0bdc31382f7003a116c2fc8d430046098c312844d0cde19a45c58d8d1a811136131801d08b60bdc2fc890308ba514432c8fd9116211347e785d51f9a100c206845f1fae13f42e845d58b623c3c73780390baa08a46a5444d803a098c22d82f70bf2240c22e88850cb2031c6dc8a331fb23f44787844d1f9a100c20689191fae556c47e444da81635dc4058f6d1062113496b4903992a526c64945d18ba226a45458507187123f65798aef0a26292a474c9a710911f56011818d031e010c476479d94f630223b5c4870f391b4e9848a4c86a70d4c533413b95e60d8456f40db81b604ea19dc33f02ba271c19d401d8ed60072014c5131505007617b8627264e36041a182f70c0e2214131838707061f5400e80290da6241448388fd1206072c4744d8185ee189430d87631b02311a6a6c7631a9a1b3a6cdc2bf289906de0db93029b33461427f4d938c9654d26c7ce811e46099c7cc4d8185ee19c46c080dc9b1b18bc4034d8b9e2e3dc410d8fbe9b031dac17b8d790ce22a6ca6694510bb619a433785a704c6490403a80b3070e362c4698d809b17221400e88fe9b03186c317895511b6079c348868f01fd35fe7888d7d9fde0b4c7d54d7b9ce23c441338f8e9af3189c17b4d77808216cc10f85d489e30fe427884188133024404c83f8927b00c449e4d7585be497a40bcae306be294a044c5f10112107440b93f09ae7231401582a9027935c61ca858f18d6) (ReplayFast.packedGroup 6 0x500a4bdc08b12f52b5629e8ee6956f03c443d46b58d6a51ba48bc59512790d1e1a38b2a909b2d7442646b38d663bc2368c9110da104ee09d8aa3122e2aa2556c7631272201c43d4aa19fba3f6c37d8fd684433db41108e2893b7072476e49d99cda3e2c1358fb693832764a8189ce93530da44d449bfa2da0cd2491c9bf17fd239687b83c091331ba41c0486f9552544c55a483d924641722ddc59f221a07e22adce4105d237ea27fc0191aed0846325890882cf4e9423741418036059a039c073042206dc555407380e608448af835503b205044cf811d2b6209cc555438d8a6a1b643a7863d071a4352108c6cd09fe01cc2ad86710421156e2d385e50b764c52108c07309fe0ea441e855b127221bc10888e490df316c22d44ff8d9a01ccab6916f080e0d548af807303b2267c0a0811d2b6234549318cfd027e45bc1d482731a9228c48568e79030a3cb48ee8cf305620a8c8c48da3199e13fc5934317862e1fb40fb44ab93be2b7c57384ab15e1205e254890286134b5c184477b81ea0afa353c0470eed01ce03986cc820f2b54570830d158d02a64e08aee812b55346b4407386aa492c3bd88990152507c68a8073027e457c49c88e5020e07340878141012a0fd447041079272239430385cb020e1a9c22d4107956a2adc4ed8a4110de3154283922d156502a644c877b027e0d54039941f249624e408388e5015207340878141012a0ffc0898aaa815324e447281070c0e172c40b80a908c2044a054cab713b62ab455480a9148231540b884aa91cb169c2fc93f70c5e1d6c36548998ef6172c1aa807322be2394a0f8af523fa492c8568ab5156e276c5548aa1088e072431f8481279e225c44c85010f32201493b9221068605c49508a4081532adc4ed80a91559239609f8d1506aa457c0f58b4511ca073408788e101262bd46798cfd08792bd6aa8877b168a01cc0838461153e401455a8ab109962aba472c3552aa2507c3bd8b4500e62c142b885730b5233cc77c8af5190e10ec21e83fd2b3e2392643c3e129ca517a57ac10708c22bd2582d5510ef601cc5828c8712521b849674c8780e61decaa88355160a33cc2f285bd08792c160838461153e2aaa57aca9f15c73c5c9a88fe2902f2ad45828a5315c6205c5a98af4968b1dec68a835500e6457c090913b0d6a2f4c8bf86cb0eb62396745886f956a2aa455b89db1482494455c477b80e6115c3bd8aab12720844a0f8d5f13791dee039877b10dd115e3b1845690df42b4555477b827e24e42ef80730ef6073408788e12196024c5558417030a35223bdc13f00e61dec437915f08a211bc55589390bbe38d42c186010c062394a0f8e7914623cb49a08b27a072451c5e891971b3a12541e18809102620ec3df8eab05be1632437c5df222624a4772477b8ec626221aac1a523e101ce0db827303d216fc6878141034a01cc2d395290bca1d8c10891ff19920e546a042118bf238d2039c2730b7e08442f28ef90b5233cca0f8d0f028207341aa8c8700e60a2c1c3407384e616fca0f81fb00e621ba1aacd4918a22c52108c2730b7e343c0a081a50ec60d548ff821108af1adc3654355a2be1dec13985bf06aa2c9c7938b45164e09cc2df8d0f028207342ef876303d2507c77c87b308ae1f4a793c2730b7e343c0a081cd0bbe07a4a0f8f2d237e1f4c3258456964f04fc13985bf22be1dec1aa8d49164e2d16336864914ca3bca593c76303d23be436587b311ee1f4c12a92ed162921be5998b49164e2d14188946d10dd38d63b188f70d9533f62de8cb2990f38d45188f2d2072321c7938f0b059633f2796cd491d4a0e02793c22704ea38ea643cddd044e397222bc381070e095422b4c519e4e31446438fdc9c6b38d47e14f2b956a2adc5568a4127b62aba784c6b123413bee21d8ef5818248e2779cf171c62089c7df4309a8fa0f6ca1a85c506113bc635a83e09dd3032c4ef4ee7a4f6163a664c5bf19913b969a0841282cf00640b3805c9dc73fbc75d8f491f553b6e2d486e09c4b049c3e94cfda0722f4424a8d9d232a1a1478582271c4932560f58cfc8d4f33cc64a46a181ea0b0a2b2c6a70aca1a8276cd06b1e720ba41698ed9216640ca758c6b31d6138d671a82271e353b5602e9238912b48e400d889480e71f34a3d80729da705f402e4ecb803a2812759c63f24153ac635889549a630b2c7854c959b7e169c31a85e50b76314a643c2df1e1d31be07a82c098a33c9c7db4be78c9a10d25cbcb9706962f2a5acc01f192a2e7a1b4cb5918060da453b4a4d9816144c53c49c3949a124a277c419082613bc4e149d78b06275a5acc35d06b62a2a54bcc0317fe14145fe435197ce0d446094a8da65a560c5d94a3f8a06143c61c4a3d82da2a323a8c7511b0d087e10f81f2945f28fc5178a3d088a313a517c441088e28ba269cb9f172a2f045de8a6b0a4a1b6c28984d2873f1a141cf4a5b952e2d6459b836314b5117e22f8412834706ac0d143b9877224ec1ab92971a61299e16094bd10f528fe51f8c6f0886314207cc02b01eb03d407c498794ce261c24f8c869cb70a0c72d828896630a845984a0b94163c3475b82e91f953aae7898f1926923c2a752d0ad06523522750c75b0d913a562cb917300764e326d4c2df252d3196319828305120dd49c042d19e1a3adc1688fa68bf717ec6324da384c6)) (q (ReplayFast.packedGroup 6 0x53d453b435986b252d452c435986b20d9453b444188822bba3bdc77b297a271a7a6cf7511fd3cf618183070b8e038227ac1ed29ee235211bc23703d23a2a23cc5a127d903ee65c946b160d024607d809109ea11e247dc1e91eea282c47d4f0592b22b12576caed15dd3b3e959823885432f7c79085931e3d058603e933523260a843e4857b1a1105760b0815c9d070e4c204832f01ad2bb65768507149503fe0d980ff12352ae65618e4d159914165598ab50a0a2ae25b8cb7129c5125e7f18497200916262c48f110b323faa72acf951e3d0f8e3b183e290c70d5c4314e15973e22ec5de49c79e9a271a6c6d01f1f5e0b4c78d486390c63c4475d94291f55218e92f88631e45120e24d8483202d0a7e8ff8c9b053d0f8e1f1867c90c7497c4318e9a811331e40448d46892f125c75e4d3b9cee3fec75e8f69200d312669d955e96bf14cc29b853918910a7614e8a7495eb2d7c57a4d59a0123c5c1148fbe9a87192ca9e4a0394062e92690cf5f200d2d7e4f78d208b5f4044244902485cf18bc5af422384463d4216dc40b07fe13e216bc5af036101be1738f7305b60b5c7b040098f0600240374a2d8bbe28b24f8c95f13e1275628289d49a274bb416c498b8446262a4e1c4c91385087e2cc821e91b71cc446d42b988ea0ae262ec36f250d1ad63b286b4985f1d4c8fd4b619a86356214cc5fd053112be0f684ae8e5307ac62e42438e52090a355c7550d5528d6a9483cc945f07a45b042ff85fe18523d5c1c10f550f461d683d0945b1d8c6c649f1a6b2344a4f7c1ed185d27561b091a28f2b008c3ca48db8e7a236a15cc0fb057118ee5358b9f06be2d4231cc6390c7615ba0d8ca35036228b2138c2711e21274e16c90b305991e063c089ef13e211145a745af8b5e145451745af8b5e275422389d282e323340b8816f1ca9274e2d789d313a906c622381b083e300e40f842719f9a09c47384e139c26385424d8e0e94ab2c8c52a8513163d398e2fb892e919b3b3c825816d1d050de67dc8e6d1f16389c7e583791f7d09ae7918fdd04e23a02132c26b04ca23321a9cb2d17220d4c58942998532526a135ce631e0a09ac79e41278afa1aec09348d191a2435a7b9cf4105be41f2660ccc11011280e0e48a029e4b0724a4e42e79e4a412a16cc2e71ee63b2416c8fdc9ee70b6c1708eb885cf3edc7e582e71d6d390e74680cb1c853a3e0dc874b0f8d26564ca8e8e9ddf1f1c21b865107c135066a08bb09dd73bbc24f84851dd53dae14b92389c831f343908e409b7336e48034f07887251d47834f698ed6400a7b3c91b0c9a1f1a7b2d0f303113d8e777908f091a3bb27afce37019639ea7aed0111d8612348124eef9dde424424390948c0b18148104f4384063d0a35cc6b922cd181671b8f1d0c0a3fda7add00d200e12148014053830205f40294f55923610ea7a9cf1d26563fa27a6c3930575330e015891b1985210e23f884283e71a7c0f94e598f42061a64cc01300863962583d42319311b4e58386d29e8b00cc0354e579d364a5c75d40bfa9ca02fc06183dc97e74e0472b4a6f94de2fca14ec34d05393d0e14b88d69e7f1a147354f33831a45ec53d4f279fca3fbc2428fe8972f2e5c6154b9397262e741a48a68948f4acc873937a868b0d145234f07886e10d4060953c9dff12cc23a4b51973e2d445de4ef19e464d447f74ee79d223a4a76eca83144630ac6138c2924a22fe2755c1fb041e31e47554ed39e2e40241158e309d573b4c8844e9d869a435a749cf1d26a23fa2748cf1d204208ac71b4e8b91aa492a72fcc01187e0d8c5444e41a8ea083c2e18059087938d64ef8af1088e2bba1bcc5a106f134fe69f81e6923702f448d4a73868a29ca6fdc7351e0d35ae3998d6a93a711044e94d41940a111c5d744ab95be2bcc562835d0955060e0c1817f037934fe25486569827168c34f81f88e37232438d4bf5a3da42cc34892f4866f06f419b8c6e86f3020c1bc43b790ee4622172c2e5076d2fbe5d9851514d12f965f28c0b068a2fba5f9cbbd14d6144c3198bc085cb0b945f9849b1a812fce1728d3f210d11f61a28bf286a311f41a8835d068a2fd2369c6d315f12e5e2828c2488fb2e5c5d243b7a09e0edc844847d213929be60985110a1e18cc5374c1394da14543198bca981f303c60943b387fe0eca528ca5101f92a3e230885494a34f0488d4a4f839244b2522ca45149e294425f8a46803f2e7c5358bc11776070c00f926a93ab16bc4ea8445151d3506242907e9a573d0474e816d1cbd082e105811f10f24632472c8d32319184647286109a2b15c42bd857d27e63482667cac114860d245614c7395822b0c5688acd0696544a635d24f070525a65d795131739231e4b4823b249e231c30a91e71abd2d7605f88d292d309cc2f1924f118e18546af48c796ba18ac463823b118e31ac26e924f16ba3bfc4b44c6b847201ca4b4c07315de2b7c2648ae92806143c3138af2918f2d743158b5d249e19a42ef85db0bc61d8c30a893900e634ac26d86c306fe25a464084cf2b6a3d1c7e58fb91f8212244634c5b830a3e1a5aec2731655122e639848b1d223a4a5a2c01928092a065438443150125460e48950935f2b7c5798aef13be2aac4d78ae696573f247dc8f0d12ba39b2593c08b18892c16464871895eb31ac86846678726331c3334ae18a22) (q (ReplayFast.packedGroup 6 0xd921cbc12300e20754a5c813c86070c0c6e3924686cb4cd40ee941f1eea035a0aec59f2a424e7206bcaf115ce110406b412380e2286c07d812301aa057217fc907155d05760388cf300fa0074158831b02ba4c2c99d807903aa1ddc90b88391a4e0bfa0aec12102ba130a17fcc750eee47e4505814596d62e7c563872d171d048e03886cc81af357c06b40fb80e25542070cd4918b2116a06cc5c107c1035ea939556816f2bac6b4409997260d941ad8a72812b072c759407180e207548aa8a9b012a01c405b81d5003a0374a66945101be04d4a1180b301b21374070809901f6048c06b8f752a562d8c1bf84f32255035ea0f81d501be02cc06e8079299a07a499a80d70e11048e6ac8ed51b15038699d81d507923dd42b880e081b3025403881d501be02cca6694512846037405b84c9003a031c26d84dd283e2c1c06c83cf1a3a2fdca6e83c9013203ec579836308ed036603880dd016e036207dc521241d036609a8f0481af3cf415984f5272502666c1863318ca104a038c0d9026a04bca0f84dd09b610fc05b80950992007403883970e720e4c06b9339056208bc4548633129a2ba4238912a80e3036426d845301aa04d4097807900ea507c26e843f016e025426481d5003a06f403880fb12721f8445b88af02464cec1588dbf0d8a21d404c84170a5e051417f8282828b007415881d52b62349c39e85b924e21e541a1912b061e0b445a8412383aa136c06c80d5025e025407d8939116e22bc03c8075016e1f840388135283e13740a284d3024624446c044d39272114ca0f8b31049a4f942d686070c66102c4c38a0b061e134a2d6c5ad082d03ee05b801d01f60c6c07d80b7003a36fc15880d9025e03540ea81bd00f201d404a87e1116e29ec14188758c6654a4487887506fd03ee03888bf01b2035403c8075016e07543f080fb01b202dc4d9807183aa136c06c80d5016e007403882b118ea4cec09a87c5a2562ba2038c0b711fe036406a80710f8a244486b47c580e2036406a812f116e01e403a80b70fc2114ca0f84dd012a09349f281450f8a102c2d6c52f0b5a38623e2c4170c6609f446186d31fad0516204840717c2567c6e9407183aa136c06c80d5025e22dc457807900ea02dc3f081bd028a04d4a0f84dd012a01c407dd1bf0c2a48fc2be8c6e80e310fc2648ae914a6552c06b80fb0a0229142a48867158a44f43e2807106b62b6207dc98715d1035e229840701ad036626e84db016e025413181d5237a5564a3580d9197203ec05989e1237e185423a8ed5120606dc2bd8d770c66102c16d86d30c0927860ea80b719722784a0f84dd04e610fc2648ac514962b4c577948715bd2786aac946b196126ce99a8f7481af00742048e8307920a0c2b994dd14f6035c3a387390e821c5c4d948a9918635a2187d33d06260c3c5e744779a3a2fdc57491b915dd0e563748c2c85f70214ae240b780fa0254a60924d036602d40ea8139017202dc0dc81ad003a08f41198b350d8a17748df80f114ce0b3c4878d4a812b22a426e8095072a04d403e81d5003a11dc0d681b9016e02e417d85cb1daa3cac50589ab1b150bee00e839500fa11dc05b941f025e136c0ea80b91152137404a807900ea0bec46a89e1041e3cf415994a71ed127867ba8aaa91f33ab410d8af691530e5423b941f025e07540dc80b9016e137404a807d00f201d4264801d115223e43618dbf293642b422d952918a624ba47ccf7514ad22a605b80b323a248fc10793bb0b8e3cf4856845b13c213d238eca0b14b918ee0f48f4c88ef025492042fb83d23dd447c415d83aa22dc23b4095872a04d4097807d0992007404a933b05624c2c26d84dd02ba10fc17d8393199634cc6b284a11ee50bee50580d503aa31d40b0d12b1631057603e930b003a0ac499d80d5087e07545b08a0b18ea44ac0ae88a90c2a0bfc38e85a72159057656393770c7502561ca80d5087e04bc03e807900ea075426d84dd283e02540ae81e9266e1f8445b8161115e2904a0f84dd087e04d42648f7305f6373445942fb8d6e137409a84071d423d7450582fa94832aa45578ab515622a9c55981cb2831057606a84c91eea23e45548aaf14822ad43f0953e812b0e54a0f812f16c2035c04a81e902ba058417f838108b502561ca84dd087e01f4264941f1eea025259acd0d0479295eaa78094872b075400e80d928d646f405a80b701721374a0f839514ae172c1588dbf247204e4a4d82730c2a3cac859883108b5295ea0f839509ba037421f84c9036e02521cac1d509ba507c06c80b9016e02d406e843f237a51ac65c84c9003a04e4a60823d0b964d9436186c50bba08cc10b91bf01e2299c16788610de217ec1ca837f082e3cb414c850114ae49ea580c40b081255720a1cd0502852bfe823904d0912411256ec1e900c200aa56bcac323462b3252eca69162a2e745d791bb1751295e1a18a5d1ebe468c59e8b3527b6295a529caff14a62b5c5808add0a1612fa5b1d4dd29852d4e6009513187526de61e951318050aa609681eb055231144db88e6969f07ec63c9581233a1f7244cc71711321c7a52eca5d16762d8c5a98b4e9ee7551c7af4b2586260c3c5924f69a14e19d27a8c6f31ea1232601188c91bad3d7e5ab9513166d0c8e28883229ea34ae498b4a55909a2c7c52a91a316251dee07a877a86cb) (ReplayFast.packedGroup 6 0x43c0ac8393188a04341a68939123602340e692f5121a1cc45fa86152392240c6788be0830f04b40e693e5055225ec97485731dc9058626d80b5021e05641c98c45021a0d3449c891b011a07348bd408d86e60614ac8808d125217541fc8855018b15cc9a040b582b20e4c49c83b5118605640e681dd1342061c1b78373018a4cec203840917c202d2062c3b508a207340ac818706de03141b98377068624e40ee8161134201ec48d843f09b60624291883d061711c415c85832935077606283b508a210fc26d8159039a23b2062c3b509ba031426d81dc82c30ed40b092cf076a114421f84db02b20e4c0e6830b188a23b6309811b12f232346e7943306860ddc291840708e620f689581ed89ba13240388f5f0e0a07b2185c3b5127202f406088d313420ed40608071127202f446981610c2a136c0ac81cd0afe06bc4bc8dcf0312102c2918473061628c48958106861744ac17f4161876a137406284db02b20e4c0e680711272017472091bf133e047c15982b508ea246c05e810f0616239441e8dcf065215fc2058a0b215a05821dac4dd02b20e4c03884610ec60ed409a810d021e311447688f7118e472446548f788124d9448948ed88c20fde2f1823c876b137403884610ec605641c981cd07ee102c20383b50c2621244cf811d118e472410a8999169d0ed64d084dd00e211841da8145188622121dac9390c960ed446cc6c3100d0fde0ac83f6818b05641c981cd00e224e41fd83fd031204d4086810f188a0d3448d808d018a118402c88c691ab1d8c403867708160412461c10d021e1dda382c50109ba13240388a23184e276c43888050e0a507c5fc466f8a020d9e26e807106ce288c8938c2686cf0d0c1b08367263e2e7a0f6cb8718c2318c4e28a3681f307b49c1809301f115863418d3c814b44043de878f0f6a205401c85eb010a0fb491580a509be467a2a2c1a503661c22044c0890c363be410ec93911ee0efa0dcd5b1168a3322044c62b0ce2178c6a3866f034e15846a88669003a176c04481b91d1e2ca42a284051aa906e6a3288be8113351c9b081b9087602a410e80890a8a3552044c405011122fe315807283770b840dd46eb80720b7c114869f0ad648aa237c5a300660b7c11381f6885303cc9a784b308e61bac237842906fd22de02a807e91571adc75045d3a73a1f8c3db85670ba522a61e485712bad2236011875b0bba17845824155821a0552187c7332509041e187810690eb2e945c88a03174650645d0486f9272218e4759572907b3d940c747e1aaba218a3eac7170e8e1b9437188608f93346c0c44795977e054c5ca45afa32e1b8c38b44839e4e120c2d74777923631123a3cbe10e2d0abe01c9375055d1ce601c80331bb91a7e2d182df0d3e07da0bbd353111a4e9a064c199019205da396c45b03b62962384c04302791bfe7428e9905be399237ed18505c918ee0e984608983169c3664241848213022e0c12b10f116e611e80728b5b052c902452b8d6e4ada27ac68501ce312a279c44f2ad9134e58488ab154512b64ad841088ef5434240444184fa4fda1e6c75b12a61b2a0f9c5a303e50e5e17793ac87233ee47868fc51f96126c99543659fde4cac791431ba6963b3a181c019002201fe038807e857b169c1e642af807207d20f5c1eb118a0aba015c10f021a07ac01588ed164d0aa6096810f021a07340f582af0032022c43c82a8855f097c12e834d12c9077605f872083ab0b5415741cf969627b42238b48835f004c00d807e828b014406240ff835a03fa091ce5d1bba08ac73e40fb8ebe149c316871a81bf14b438f40d78e6627ca06ac60104b9031e7758f62816b062467a40b38dfe12b4815407da0461bf481240798b36164c81440758b6607fa038c07500e201e409a8a1a80e301d40d7807128ce01d40da81d5027a01c403a81af124201e403e84c9068606d40dc83910166073c54d822f16c214ac21f886e8167098c03c807d00e224d403a81af12421ce43a38169003a031c54d822f080e102c651814309b61b245dc8ae9056211c457b4079997201d607d81d5003a035c06a831b016a01d403c80df00e207540d980b30173234c09e407980e2007406b80fb063602d446c807903aa04bc09a884909b61b0c4d187c928464cbc4f880b311aa237c5b180b906fd035606b80fb00e2075400e831b056202d499d80d511b2507c3a68849219e267c63a883919e647e45058d27028902d600e80fb01ae0c6c0389461237a02cc05a88e481af01f40389461016602d406b94c111a5035e038807d01ad03ee07d807d00f201c40ee812b021a048c31d89a2846f529c33a41dd81f601c40ee945112420754a66807500f220cca0f81d5027a13241a18071141614042948d6083bb03ec03a807103aa03540ee874d0f4205f43ea41dd81f601c406a807d11f6236442486cc81f7077403880fb021a043c4a78e8a83bb01c407d810d021e08da091c1851926060a07dc0d700e1036e39a873d0e31035e4d0946081730af45a3407180e2286c05c812303aa455205cc303024601c40ea80b926764d9406d40b9a83e0c0c07d895f003a01f430a80710246077418d807900ea07543848021023635cc09e80b901e6035c6c5952b13562fdc189883c860707540919155072e03ec03e801d00f2048c03881d502561ddca0980b90606)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35d47df4209859e163c10482be82e305c44668e8502d63b5a219c5f30cad103e71c80cb20110f8e7db8fd904523c3a1ecc343031e296a0f6c0d10f3624fa0bdcbff088e3002046c651086a0f642de85c90eea023411a857e811b103c04686510f8e06b421a83d50b8a16f42e487751d1e16042be857b0ae205ec1f1863308221b34623855317c2104429781ed1b310f8e256863482f7194421a83d507b216f41f1408d8ca210d41ea83d90b7a17243ba817b011a0f8c20882351eea14a471a408d8ca210d41ec817b0f8e02f42e481690b02234c046440f8ae20f24209417b8ae20f220aec085273a05ec2f58275055e14340ae43f98bae460467243b5845a460a1b7c04500fd0d9e1bf80728683166432d90dd0fc50ce660c807e86630ff4390430b858e3ed217bc18f0e590b9e7f4925f1e390ae6a758fd6855706b40d281888553063c52c427983660c1c64d42579b5e10f2059c5e30d8a177438d818680fb2a84059807c84ab3db4714804b1c523f6c7e6859d1d5d09463b186ca849f23cc8b380a2846f3d5442a41dd92c211345b2419d8dbe0aac95840f98e961cd43a1866919d103563b491e480b3073402c80f9027a016407c813f00b203e409081cd242e05640388ef919e623d41a1836f01aa0d0464487630eca282c0c8cd4103b9035602c80f911ea0dbc67981cd242e064441c819d023604840d98939065208dc008802d008a01ec12787630112176c2ef80d50cce326449d81071461093e6df82a304b908de02c80f911ea0ca40ce837719e6064418c81691272231412b8a2d267624bc1ab91471d822edc49d8ee30d7a2a520eec93312d106760e68dce832301643664161810a4d5207cc10f021a01640ac8393039a24e4085801902c2170407c861512be1b3207cc39302b205843a680f9039a0164086810f02163cbc1b98c5d139206448be86cd26763be41c98939171651342be85830aea1a346798aad1882105a0b0c19122fa07341c9815900b20434087810b01f245bc03889391e7605841b980730d9a178c67881dd23fa2e2c230936513ae10620c8c1cd0726056402c810d021e042c07c808b04a6093c4cf896b03b9042e49c853f11c103e6087810d00b205641c981cd1272061408581611df20cf40c882bf0d721b346798237033a246c3098cfd023a03e421e4237830a043c08681590726073449c834d04a63964470419d830a058408781590726073449c819d0c263964462824f03bb2cd4039419d80e20d54045814482c305645fa83388217043c086805902b20e4c0e680711272185479d899f00ba0d3448d8c4d12be45ac97a40d58ec63c2464040b5886a0a6421b408d9d7a40347f18f171b1628ec871819c80b3136c26e8159072607340388939016a01640468613023a32346e794330a4622bc06a86c319fa042c0b081dd11aa10ec51081130b090776038893909b602d404681cd0c2604740ac8059191a373c1c994330a4622bc06a810b02c227c426e897906ee267c424873d289a0774777840122562d0c3828c2a83bb1cf436289390ef629d40ee88c682c31b0c362839312520cc41948eef06fe1d1434a85fd11c6195a085c4db016a01641c98159011a24e40e686131b9e32341bb80d519fa1b0ca198523115e4bcc085825504a60cc4194837f0d2a0a5c46e88610c2e09e2085c4dd00e247fc0c38a21153e161206ac15900b201c40e6808d191a0ddc6e789790726212405a84db09ba035426480bf25e6042c17b8a20821740247df8e31045a08f44d740d582b2016403881cd011a184c64683772866373c4bc811b023a0e4c4cf8849016a136c26e80d5166a32c206ac0d5118e103433c40d584760d0c264810b12523bbc51080d4821708ec1a184c9072624440858cb30afa2f846cd410b996e03567088d68811b01644d080d50216058405e80c300b2023405a84db039a24441288237086a22a4209423780b2023408581610186073426d82370e621d6c0ac8929068211d40c48401225630ac5a1866f185109460ac839325d245f4abd8cb3086a10140c4423780b202340388161018602d406a8911018205643648be119ce1ac435b8dc3086a24a41a082bf03db08d40d740d58216058405e80c300b2023405a84db09ba05641c981cd00e224e43628cfd13e2268485a86152676282c06a873d08660a641a0917d25ea11d40c38d41068644ac0f6840e81ab4cec36186c507260dfc88e84350bfe1ba406a8cf11e8e24bc89590ad05fd042e0b080b51272192446c810a82c301640ac81cd02c206220c3c6c50d8633a20b0c16106de0d0c2968059011a02d426d84dd02b207340388187081a09445108a9f046d094626e839300e224e449281dd8ec6132444091130cf226bc40b933b04e5061e05a8059011a0584296852309b6061c7a3847108e60ae42c18575061631ec0138440830f05841b783430a5a148c2808059011a02d41c98939030e077430d86251d6223543258a7505cd07763b19323082613bc22f943106fd061e26d84dd099201c4510823716a626dc895836682c301640ac8c8c811b0dcc9974059816a136c26e8159072607340388939026a04b4086810f188a0d3448d808d02c2148c0ee93e5005625ec0c3805904c6094430a82a9081a18ac5108ef315c50aa613c8ee526ca15d44e991e704722b120eec4db016a) (ReplayFast.packedGroup 6 0x12760d3887688ff069c3ee4433834e1f2a1f1c1a7219d0efe0d3874c86a7069c3a2433f834e1cda195c1a70a7d0ade0d383be83cf069c0f341bd834e06f214ac4472a25082e5118b43013a2a0a0fec20b0cf2444c2f181fd0cf2178c7798ade83fb257c30a8bcd16ea2b7c0fe8f70841700743b1867f2ada248a0c8c513038a49d489f8a7082d71274256415596d61e545044079834e25ec13040178d6e005c75081a71272005c0aa86150d6e16fc03c85e311d614ec2c28c2c80f318542df80711272005c35b875b02aa4c7c08f91bf032205ac03c90350d9631441a98295231a082c2d389ef08661ddc4644295834e446c3ad888d01b63b6c55b912a83231d6c8df8939056a1ba43d988dd01b501e60aa931f00e2385c2da8c510321005e0aa931f002e0d1c70b861500f2075c7db8fdd1c524acc7e7804d263a3c3a03cc071237e185400b80790d8a05ac0aa931f068e0bb414a82191f6e3f747878c511c520c543f6846e852b01c48df8615002e01e4362816b1c2e4acc0aa931f068e0a5476d8fb71e1e3f3c6288e291f9a01343d84295834e01c48df8615002e1b140b58155263e0d1c2da86b71272177c14a93f311c6191c4d0859d06fe180486b4295834e160c39b8d2528ba192433686a51fa105ae0d38231035e0b0443d8d93056101e60aa931f002e0d1c8df911b18a23edc7ea8fdd1e1e3f4c2d1847f0d061a8c44f88a110221efc2378e2926763f340209448802f055498f8059109a005c03c81d7267605ac6288fd51fba3f3424a8d4911d105ae0eb933b00b205548df84db026a11d416c8eb91d4a29640b58b1883af18540aa91bf05da1b3426d813508ea4acc16c83e30f3d01e600b8155263e01644268615237e075c36684db1fb63edc7ec8fdd1c5211d49598079045a3f4c7e7893d23063ae4016941283af055498f8059237e0ad42da893903ae218403984c918a229720ebc1a7002e055498f8059109a16d48df86b705da1bc414a837f06ce457c10c820703ae31447ed8fb71e1e00b418a87ed2a3d0a5667985fd18a213247cb8a5483af2c0c93d4017a37e0ad449c872d03ae2f840aa931f00b2213400b87b30ec618d47db85ab1e1e31447e6829507c61b3492f81351b590a567ec8e29045a35e200bd1bf056a055430a82ed0af615cc2fa85f9067e06b400b8fd91f6e0a548af8e2909b629441168c5125661e7a14ac9390e0a48fa0ebc1a7237e0ad40aa8615127216fc2d380f90b1e1ca4641837f24f6457c0d6801712bd0556a0f87e3034e507c0eb8155023e18548df86b712721d6c62987930cd21cb4a9482b7056a568410382310702299c91388e483af507c08f91bf0d6e075c02c82b50656327c1c391750eb60a5436584c902661c7214ac1a705161adc3ad811f0c2a46fc0de805d053654f44558071127227c42f094130c9a536a0ebc1a7023e46fc038893907060e043ad852d039a567c39e86e317c21b943d2887b10c206bcac04155823e18548df8329052a51740eb93e1070607340aa828a83af46fc3b381d7284e267a3c9c8ab0f261f8e1c3805907051e960d38cdb156d1e7e7db8fdd1fb23f3c7e983150b2a1fbc3f8887f114219bc2b08e29026a3ae23bbc1a7021a043c0bf877686cf069c1b343ab8e760eaa380c1a7026214fa154c1a7039a1c020edcd4903b60aa23cdc1a70e8a12a411d478d96322c7c288850314b242f458e478b80e2288a107c99f041d1dee22584428eeb3c8c73390288e974e04142427784ee422a05ad2f3125202d2352c2811f2e2992329c64925e63bea1a0c34125024e72256c49b1d910d661ac8b15173a0d7c53442c3834e12b2106c077027105de324816720750426856900b1cee3c5c7c880390b3e05da002ce771d7a401c0b682e90b46001440994571fc61a9480585ab08063fec69d83af010a042407280e71f5a1a4c3c68263229a044c394832912e20b0c329820d18bd042601e81e121ca04249cf879f00ce1e2a352c6fb0d4900160b682e900091a9675e82e90b46440491587bb0ad617ac44786a51ff610046dc474180e22882396c8dd12211c1603b807b134d1b7e80485b11fe11af62cf8599204d1ae633187bb111e0b7424f86fb0ac91aae9a08575269d08be2d182e9001106d6074848d2689069e3558d5b0d7208bc0da81a7267604e235cd365045d1aae2e593388d2b01c4230422f845e2d8467693511a651a362cb92a88cfb16fc71241e983d2191c325812712090b2e165933e8cdf08b49d940058f4a001223cc03f094211e22a0c68523c5122e20c841708a24f920b5c48b02d615047704667892631b44e1849d214111e623c9448852718fc1494657887e01c4ab68d408c2f3c1c5104611808a22da2ffc3c90ae24dc22d6c01b002601fa004c03d14764d1400487bc82bb167c0ae43378a1616b20aac741066d046e08d81548be70a5c58645d78e82236a107c2150afa07a42b888d1041d17560e580711e49171672c818c8b830724355459d912a1f4a2c2c5a7146916062ce86108727008c56a433b87260cea2bfc27d1929154e63f8c0e866f1a4419b45298b0234520b3c5bd02cd13be2f1867c896f0c345084443975e2e9c4d584431d9512b64bd825c88e7204c7a487bf1e163ecc9df8e6a88bf476c22f8ea9090e3d6222fc485093e3a8a226c4b7017d0b3e8068f171fc6)) (q (ReplayFast.packedGroup 6 0x1c493f81a306ee0adc49c8429042a09062968716842b1a94303870d0f260d5c10a8f7518be2b344ee8acf1582090455d42158a12171c10a8b45193910a633b87930c32188c31743ef90c61eca15bc2b7085249fc0e983ef16ad10a60d183770852446c1ab44298a5a121a1f7d15324fe2cdc93f82b703460d0c97287fb0fe60d5c1bb8b2f06860a9c88d9123217a2d5215bd27f0346454c589807113d2074c58f837712720fbc00b82b687df1d6c93f81a30686454c589807113d214b40e98b1f25ca200c43681cb12721c5c3738863163a2c8422395c10a062c6215bc75b06864b9440088930eb22a8c303870d056e2c842239333120219845848b170b963dd46e580610e390ade3ad86190c46009c3178509056e3dd21dbcb1315460c4400b8b0e8347068c93f82d91629068e93f80df039a068c22d91d70bf2215412f439d8c4e2882169d0671e6a0b4c818438ba0b2419432d906282d7270c249866702d63bda093c64b024e170c46342c5925606641624029805230f45438515184d00a66de802918550d861b0892283ab2444082419b899204fa0b1d15f09f90336378810f123502466e186ce809f086c6ba4003994a15e400185390a66309c2278c16800702446b385390716000c02781d51b2e0fec68580cd1b69013e00180911ace013c203816307fa36220b1c53919ee03369da88270f7e166c13a819a809f166c24a83fd106e36ca001c39d1a6a000c0278d670122166c01d95d10942058c0668ccc82c715440b183b70a5a14e429a853307fa114c2908db114722a6404e90cc876f15442998c3c819b000c027855102c603342a885370a660fba066c0cd085a0eda1f7c4db0eb631a21dbc73709da136c9e341638a7214d42998163189d013e1c58d5680070e741c58d670122166c00183b71b2e234401d95d11b8a365c20b804f1b4a04d464886430f950ede6b384db0aa21a6c417439d871602446b383b70d36101c29c8d0b22021ed440a93b507390ede0488d670b360e2c29c840707f6342c1db8db48717359c048859b0a721bec24d8485093e0fbc1c58d9107f6340c1db8db087df124424d86fb0b3614e46ca83fb1a0e0edc6d9438b8122359c37d85010b3614e41c5842908d233141fd83ee88d314e41fd93410aea4d3c67d83b71b3d10a60018d85009e105a1c5c6fb0b3634d41fd8539071633141f7ccd9076f09d4866438ba6ca33bc29c8275219a36dc09a8c8b10360e2a048c0031ac5013e259842307ba2d7c0488557009d0e761fd8db4871709d46d540cd893a0edc8cb84b509d6079a001c0031a6a03346b385a110b105be9a7816f0d1610a475041d5892a207a066c0cd0006236c46a8d67196a0e2c6c48cd903aa102c6da41d58d82126c404877103aa367c3e58c8b026a13320eac85b09361b04404883b08d236c437b803b071605bc0ea8db282df4d3c259857d16b6275a066c00311b623546b385350a660e740b780cd1b1212842ac41d58a6e14cc46c40cd9ace235446d800302de145c2ca839d0962208c28b859502de12c4066839c82df0e7429c85350a6632b465a84a1081643bc65e8809101e038c40a885d07de0fa41f38519194202042f3816f04be32ac18c832903aa32a228bc39d109620746568cb5197e169c338840b21de32f4404880f102a21741f7851719421bdc9fb481d909614d4299881d1b12156620590ef1b6a1564407484b8942208e24f840b1b2d207606685a11039033629a8533081603344278d968ab305b4425439d873a0e2c2ac85a10963128440e400391b6359c20485ab073a0e2c001840d0961000e29a8533019a208c42e93410006127cae548db87fe15e242dc5350a661b0424d885a903b033440e945690fb1684a249195101615a443e44cd8a6e14cc2d0803b07862024407881510a203342668db291b34f54a2448d59ace098c2bc8cef081610246ab8d351a5a126c6d445178a6a14cc28b48d18936128467047cb8a7214dcad946138c261f2a467cbe5173e2e541a58bc0919b4e1c3fa48c992720d3412588a891870d1c7db48b79272003c00c811d03062ce2457c939021e04ac15440b9839a24e40d98051017a02e2455c93900f601dc15448a9918a06f2358c2b10d620942384c121039a0aa4384913891432f24a7948958a5a4b22440c59f245207d2243cf5d090e3afc2428ec890ff28145d38b9d27a22ec243dc8551e51121e7ae8487093e405a350ce31201a3af478b90030b4624f2111c223043608a47c2422384463c020d3c1a70d41042e0d3810a830f069c0c340b3834e02ca43bc1a7139110a60d3842880a7069c0294855834e25ea10ec1a704390af60d382bc81b3069c06c402b834e00aa353c1a70d4d21260d38b34907b069c48145c5834e17121dbc1a7076d205e0d38d3e8307069c0c147f1834e2ab23f7c1a7156d1fb60d388168fbb069c66347cb834e31ba3d2c1a719f905060d3814081eb069c07a47a1834e31d23cfc1a714cd17ee0d385fa8f2b069c6924793834e314a2c2c1a70b091dde0d38d728e9b069c6594745834e33fa39bc1a718891cb60d388488e53069c657471d834e323a382c1a719611bc60d38bd280bb069c02e404f834e013a352c1a712d9191e0d3895a8bfb069c4ab437f834e0dfa2cec1a711cd15ee0d388ce8a7f069c3d0453b834e22ba256c1a710f5) (ReplayFast.packedGroup 6 0x18447ba43ab80e227b21a0c22b06810d9e9cb841d09b2206212dc7630bbe176c1b3829f0756180412d41b9802e06e2254c5d11e3900d601d80350082376a24ec49d05fe156a24ece0d287237d2249c8eb06fd0ebe0d088ee843f1d7c92a41e38bd60ebc2ca85b303c615bc88187b50d36087a0fac5eb075e07d444086970f6911e60388e3486630cc4230413d80e224e4090913922ce04f402b888511e511de17f8ea705c23d82236c7a123f111a623b8b3a88bb10f43908ef484b7096c12f442980a210f21dbc3851a960e1a1bbc7bb0ad61de21a7c93907060eaca264345807a28ec3de91590f6a20ec174860f08da1434875433f867e3912187cd4b0af50bfe16e8a0685db442410b42b78ed213ba14ecfab1fca3dbc3e18fde84a71684aa44213999e084c524834f15b1084e1ad8344840b0fcc5f34203950227420ebce2b265638220d8c4a90425067e862959c833b04ac09680728007000c439418b800622420aac003266104a6001819e8213000c39740df97e24664455919a814f073442a81ea810349fc296808081173ee47e584791d6d02060848627010201c40458a0b0212029c93780df0432074c0b481290806350420481d682530204038808b22a6282c053955d0252446c85e8b19177640d40aa41298102451c06f821902d21f82084c9390552037a053c377031d020609480810e3e0ddc038808b014e074c37b816908c210548bc8da3021104a6040871f030205f406f92c91f0e022c0ce818b109208cc11e85bf036202f4913885507ea10f409483e08363037c04580810e3e3e1c0ce893911a5062e49c88d3017a0efa04ac4af08b902060c580950102022c06f8939056e49bc49c8743244e234c0cec18102fa014c1038848831737ec045809524de020406f89390316080c0ce8203244e06c2101cf2f087506c649c8235047a4dec9598061026a23cc873418b9bf6022c04a926f0102037c49c8f2f244e0ffc21e819d021a043c56e8234812b022c8be83770bf20734799408180e2022c05380df0432074c0b4809522fa0ddc9748c51010211845108f17229a07c473b4095811649bc0389153014e037c10c893903a605a41028095040608cc11a813526762a440d8818a812b181c62889e703164034803826509222c845848b1f012a2c4a102c071014e18ea101c61d0e2605f40c0870d102e335c394418b859e100c0eb40a781be1d742f194bb27ad022e93f80a70a5a037c49c808b0551029e0e6852d127205648be837704a60bb40c590ab11a5022e06f808b0406317c10280a6840714b46fd820302fa0434087834d0539080e29680df017707340c49433035a22ac8ce40a7814e073429680df1272317c86b8203035a06cc05d887911ca062c03d87131d3a1a9462b8a928117073429680df127217e404592f91a3606241df870d0e2608f43cd8cf90579029e0e6852d01be24e408f92b5014e4b0435d86bf10aa3e1c176861f28090bb63749414856f254c3c942a98eb61f52084c78102110a6e62d830e842b043c15441d78226403478b8e771ff6168c157419d8c3a16f415e40dfa4fe067406f81d7042a01c449c81d30a5a189c30e862d1e5e0ddc389870d021a043c48d93dd036606940d68939069a246c3cf87ed0f023dc468b894309a509061db8017164a2aa41868aa483af085493f819d22a6074c0eb917d04820edc0e6810f0eb6005c4c48b2518a217f48f68107156a2ac42658d8c8483454c038927f1f9608540ce81d3039a0434087824100e63f0c457853f0032014c02a8dfb1ad63f1446f88f109220bfa120c4c9026a17f414d41d7a4fe0674120815903ad0a6e6288b1313d226fc58f424181be17e493f819d1a12075a045c08b2809085614d824104290a6e06f927f033a0adc14d893908b617e40458b5d29350ade0ac80e08537067493f81d7877e075a120c241033a05f414d829d8e6a1d0c39b86ca853706740be81810e7a1cd43a180df24fe24e40d98299053604340878ea112360a7214dc29b0fd909062968dfa842b037c3c981a39272254a06fc0df0eb6068a0b0c16121bd068e0d1819d030a4b247c3837724fe01c449c915303a61fbc38b86e7042a0edc923886313122c9471a8a40842b49fc0ce8377030a068c96487ef0e2e1b9c0e985af1f8a25043c641d78e6e01ca0d1c19d030a3e1c1bb927f215a45e47509365082d06763ad819d0a5a49fc15b81a30e2e50cc85681cd10f506760ce81a30e261c341a99525033a068c3868619043906763ad819d042a068c1bb927f039a047c43d8855280a09020cec469042a0adc0d1834324fe39540eb81a3056e42b438a8d011b1e0bb47288a0b03460ddc1a1915303a61bdc0b48ac3159a2b0497287fb0fe610a40ce90d90a82127c56b4469842a068c1a1927f03ae06da0cecfb51d6a3c2c7d885a3093e28ec87287bb033a1de2214c37715820d0c153911b224642f45654215a4fe10a40d18715042a1cf415b83770dee05a42348493094e1c74a2e8e510036363c72a8d010576165424f835709ea3e22249c2b703460ddc93f915303a63dd40e6818902b65364327849c88d350cc78e8e7b04ce3e4c0e6858a8853225410ac2b703460ddc93f80711272074c214821508d21c3c3728492893b0d5c5618acd15822b2c90e8aba89270adc0d1927f215a07343e4446983a6))) (q (q (ReplayFast.packedGroup 6 0x1b3449c8cf30f8e10ec43b80571b86093a046c07112720b4c01c802d035a069405e80c1123610cc25788f3024a023417786cd0bba17841f980b101ae163a177ccf3086902360608431011a0f82169c13500710b3e6bb81ce807300e474d80371cb900f644c8386807300f401c8e528597071c1cd88030f32457442b8b68859314cc16942ad98562fe454188211849091e0e381e283ff55743bf912a83c71d4c12387de837741ec7a082751d19062e03881ce827b167c2e941138812009a072c0570851038e038877700eb11841fa843c80b7048409e84c4807f2b1456f8ad3064a2b6a013d00d007e00c475e8027200a126416780311d7a3efc78b8027200a126401f8fe305d215dc71880e31b1620e498288130f7e228c1318016807f00fc0138041a6761b3201fc031004e04fa018c031004e1b32018cf17004e4014018900700b6402c7df81bb201a124437d8565113e204401f80410789016e9b285a7004e022402d90050062401c7f1848f1f7e0ec478b405b84321b846c54031804e00c42d3840d0112009c8068fbf1e2e0b7c624914d0afe044a018c031007f4d947f14031a01a3c5c7df82df004e401424a8a9f252d009e000802726ca3f8c00d821903fd009e1568000800b12cc9e384ed269a016c39b4001807e38c403a8ebd00363efc000847509663fc40268f17150a00143d88fe2800b00fc00d8f1700ea001475e8fbf000211d42598ff11c6210345ef84ea800b403480380271d7a127c78b803f000a38c2013c2ad201a4d947f1900709360b2200dc0750316078c136807508ea009c072801b01ee03cc01f8e311d7a00c47d6818b106a40347df95b11e2e3bcc1cb8f70804f01d423a8fad031600fc8c285830aea1a3c158837f0d8a009c09381e9060a3efc9b28f71150a0bbc5c641e38b7a12cc9a683db003646142ba868f134a0dfa0c5c18b00ea40241568ebd059612cc23a8fad1e2e40346dc84a10d0a3f8c3eb840d08023dc48058a9f03c63fea165c2ad007e38c48048ff1009a3af478b859927123efa156d00900ea00fc7188f171da600cc7df82ad1fc61aac7f8900d03eb0b7ca41418b8316402478b8fbf201a166403a803f1c6211bc3dd87b7111e1dcc165866f03ea3eb20c5c18b1d7a4d9416443b19aea40320faceff1fe1062e01f81f51de62b1a03ad003007e38c48068f17006601d475e8dbb22b63c5c806803f1c6211bc7df4075a006125c03a8f712012403478b85a30d0600fc7188fbf055a08f416f846f1fc61eec3db888f0ee6516c3378f5b1fe2100448c4075807e3b4c804900d1e2e168c718803303c21a0c1d88d450b66012c7df846f119a1ed434f86390e9e1f042b780750dae1824179818a892f400c80693651fc61224164c03f1de60b3a0fac10112b100fe01f933b007e403478b85a3026a3af401e81e11f7e0b848048d590cc61eec447856120060f242ff85ab0dbe402c35c9007080239dc54f8ffb014a07d428f896f01fa3eb201fc135007e3af2156cd5903ff3efc78b938f03770b7c80640e39ab23efc75e8a8501c503a62de9470807f3efc01f9003201a3f8c07481ba807f3f8c80684a10b423efc038803f03fe08649af81af1f5a1a4c26641ff9e2e3f8c80684a10e7e3efa071cf171fc616343de881121de4032000c0011ee23c5c718810101c6403435085a30fae13ac7f840e39e2e3eb416480e704324014071934509324032071cf170b464032000c1fb04663eb40fd8219046a3c5c99d82ef0592039c0808fe30b1a1ed43de87c101c645642db888b055a3fc48018569274207fc24b8000879b55748cb848286f30ecc21d4353844e38a215ec11f28d10a660148a23184e2fe49248c28825b3dd430b8ed281171c54205840d0a4e189c316861d0c6601c404580230e221c2c37b83790a6e0d4c15e858f0b0a136c3408219079a04b40e7845b0532321c05a43cd9cee40347f1803b0d3e3c5a1bcc7150c5a1874011871101610b0e3aa854b2402197a045c7110116187438a80230c5a311a07dc5d500da29f2045c40b0dee1c54388870b06a6169c20680fb004618742c7868105b2022a096c6270e8103ee388870b06a61c54011895301f6189c323812d0caa1d047df412d8e2a008c1e6861d0c66103409a8133025a0b0c4ec83788a6f1c5401189531d4114d60448669092514ce18587a88a5b015428b86e08a4355b4510451784b648e223dc17d030206f20edd3650812101c49c866d06fe23ac23d851718d6076a28bc9390cda0dfc204847b11d64cec9b284070512507c1c28509a8664632277c28903b513ae026938889b31924abc44ad9dda41648478e4b2126245c84a447383ce0cb4256430b85be0c2a0eec1dd12c62d5a22bd12b19c62ba41888bd917b6284c3a88bdc86734bcc5f94319a56608ca151c9a508690a7e18c8bb71d4a2f4454a903908e60f0a12dc45709b2177c2ed85e30c9624e414f8ef9004e093412d88390672151415144d98ec64764269c61b12721d8c31286c683db07240f644cd89b6461210dc8f91b82086c788821b099a3b247ac8fb50d120bbc16487a2899b086c74d821b0e4e3c2a263c363098d12d62cf8275055d05862048a3107f610247e58eb702c23a2482b8037080e41940b6936b0f1e1ef44518f3882c3101c7e5859b1d6e39b47e28fbd006e05b437d81608963) (ReplayFast.packedGroup 6 0x60e26e80dd9a5e035c02181770112263c2d386e104e62bc4a9485cb15de03bc06e810f149503be22383ce81bb181c330889710da49d43198af281af043c00a81770b4e010c1fb82330b7e035c697890f0c660864131804722be507c06e840b07fe2a444dc80ed8ba23d4a06ec071008e00c46a089a92a323bc409882990d26210a06bcd2f00e2037402183f708c2060c0bb80430b4e03741ff8015046616fc48786210c66004c008800f0e42085c07780ed01ae09fa0c1c177001e076206ec17700860fdc10c8263008e003c01880dd1a5e35040c181d989b64d2a0c1d147124e3bc416f8e5d1e22382478980cb167d05de023804304c606dc11e86070c5618cc0bb840b1dce01c4021823d036e060c08788fc83070ea422784aa82ef010c01880dd2ada38d20a2c1b7124d04c64a0830b1a623c8a095c5831aed03b610080150026003c10480ed19d503be100827d0bf24e4c6788209067a03b60d5883481af043c7d1409f8e76327c3f78306811b1d9c98f8f4b0f660cb43f7405b927206bc442870080a739341d08bcb14da22845e2405180a21d94000933b0d8a014c046816b0eb601c439a846100b61d9c76e408d80e2014439a86c500021d94230805300b6344499d843f0a02102c1fe843d014616f476086c51a221d9c3ad87650e6a023404f8839247e490c00b409f8c2a060a046cb5900020ac403881af0582385c1c281071416027a02dc3af1a2206a437883fd014610f2029c00100e201443b284610d8a1d9c3ad8733056222140d7933b1272010c098812b0656023403f891b00b60ffc1fe805522121bf430a815900a6184c08388cf13a6027e06b8e6e80a301c449c809f03b2014444281af1df233cc36589490f661aa407681ad06563442076c071035e000415882bf03b245bc2a1933b087e172c29f846d0072113c293851f01da2ed45df8b8f17760e345e040ed93621354420409f81da027c000807108c201446df81af087e24e468880b11df233cc36585a70f66271c6e1843d07ca0ff41f881a92b3e17441648a09177a2efc5dd8a6b178207043aa8c7681db027c000807108c2014415881af267610fc021808d00fe044477c8cf30d960ffc1f8805305361ecc98f89d329d605da04fc0710002014415881af2676027c046894907fa1bf204fc9891ba9014600082b100e206bc99d84c9026a137409784cd08c2027c32a8887057e44ac4af933b00e2172c5bd805105a2086c4f18af918462bea04fc071035e000415884cd026a4cec26e837f013e1bcc37480590a5e261c2e884db0146118426485cb01da109c061845d00a218544e382c881db01c409a872d07660ccc277409f86fe01c426d800109ba11840d782b1026a132416091bf10724b3c038933b0b96282c0ff805196f628245de8c23177d000603889390ec6178c99d81af00a203b426484dd09b61b0ca0f80ef000219b4249837f0fba05144c385db0ec624e42ef8c810bc64cec3f888cf237e041c04f8b50828b176c2ef8939099e178ca0f933b0a02051400b81ff0307282c0bbc1071c29051628087630cda1f742ed89390bbe320433885e30fe2507c99d91bf05120d0c04f814511662d4204fc84105a20bfc04f8106828b20e499d821b020e2b2c55f8ac1097e2b22000c0ef01da014400040ef8bc6507c2ed807101da136c9b786c300a222142ef8763127210fc07786530c9219fc9678177087632042fb8795035a0984315840503060bda077c43f0bc6507c2ed807101da136c9b784dd09920144442933b0bbe1d8c49c80651246259c47180ef043a54a457a862b0a6a1bb45a0868f107256d4937845681df1d8c4b3911309e2051439640ed80e2178c07780171072014407683af1a2222140d7933b283e33cc04485df0bb61d8c4e38183288e050c760829f0771060e1a78081106103be67980890bbe178c296861500e2098c02881af26761d8c18786b1129237541dc40ed81120a2407680710bc601441d78d11110a06bc00b88390ec6096ca2394d704b214f415f40ed80e2178c02888f5075e02240d785df0bb61d8c7cb8287002e03b48708a65004e19b41c9857b05c62c52076c0171072447c2f1931f0bbe176c3b1807100ca55b422a843f0cda0e4c2bd82e3048227a45898b2d0595035e8268f31205a25fc1cf40518bc6035c98f804300fe014402a8615026a02242ef876312723be40588cf30e32180c7cb82870676090446140d780e2178c0d7804300fe014c08840518bc6010c03f8051026a022499d8417026214fa046c04300fe04d40468cf301c90236038804300fe014409a8461082222dc884401f803e1ce400f8e09005e3972016c0351bca383c0178e60803f02342278039003e03bc16980d7011a0efc21580c3007204c407680f1106a03cc077802d0d9a1d148e381af043236746bf829d1f71007e49c8039005a246c00f83bf02fa044200fcc51005a24e448d82d3003e023421f803902564c7c77c8c2d051235245918b13163e01f42808183109a3932092c3f30879007e04684090c0e00e449c812501de03cc078813502360efc216840b089e0b6c77c801f03cf1d6c4a981e6803f507c2e882e50592007a092c02d01ae24e448d808d007211442278125076604d46794125807200b402b812481af114c046c03905a6023406b4125877e22bc077811081af)) (q (ReplayFast.packedGroup 6 0x110c0134157803210ba0a0c43f1c6a1364054402380461c6a088c3db07ba15f4aea410f81e20064088410d81361602085c22d044a0bf2070c141036103160818eb6816f49e45e49230814f1a1c955829080fb09041d140798032247a031c1d317fd017602c8081070500fe2318d22806302a422181ef14c900ae0e38a268033029c6b681cd021e0434018805900320174053802b0c5600fa02ec1ad069a232c29487048057043408781d300e201f4015803f814e0064018810d021e0734141828902fa17f40ab810a8057043c9fc801900c6029c01f810d03a60734038802b00ba2324125829702b608da02ec019014e09fc01881cd02fa0174107402b814e006401f8031039a00ac13f817d133e3aaa015c27d00f10066053802b0c56029c00c8282805701c40e68031021e00ac0be8433068604340e9807d04e61bc471a80b68057006413f80a6803300fc053810d021e074c0e6807100322324125817d02b60a2410892cf27f22a3a00cc03f01c2029c13e8159021e471c0538019018a538200cc01900561b320acc0591ba103860e680a7007e0a2403cc5f91e6500fe02c80a70062043408781cd00e205fc0c280e1086605640c685f9119201e408f827323da00fa0c6c0a7030a09fa0acc1cd0062043c0bf80a7030a043449c805d11a609fc0abc8c910aa047c38240e1908e029e02c80a681af26b406b826904ea39a2053c0a70102507c1c140a7806206740e6810d021e029c0de834d0b3a0204070931f068e3edc8568240814f05f498f815b02fa05fc040803103a60d1c053824103ba412a053c15b02fa05fc04080e100620674086810f03a63e5c0538583123a53ac0dd40e182ae0384018810d021e06740e6817d037a01c449c891b03a600540ab80e101020164635415780620674086810f0bf2029a070c1cd074a116c018824101023edc02c8346806300c407086cc81c7300c5158c3d052a30fa070c03111050336211841680c74acc090810d021e24e403092d712360852018c06300e224e4086810f1236074c2f18a210062009a031c03100c6178c086810f039a1cdc08583e30f4a074c0389441002901f649c891b002900c60188063021e471c2f1810d03a60734038893908c2246c0de88c5244e024c03e818504fa105a03ec063039a01c449c810d021e074c2f184611236267c0de88c5244e024c0188dc9019a1e9439b811d01c617cc6b683bf0102471c10c818d08162a3412a403180c6178c086810f03a60734038893900fa06140188461019a246c3d285c5133e0cc44244031810201f42f181d300e203840e7803081c30614086810f238e074c038893901c2169c4eb840527ee3d9c510826481c304340878f970826264404981ea80fb0204031810f238e178c08681d3039a01c449c818d00fa106420b846112360fd4454407d8bc6169c4eb950b27ee005ca0f8d9a80c702040d681ab1156055c08781cd1272018c03e88e080c7056c0ac817d02fe074c7eb806301c20772031c17d02b6043c8e3817f02b2055c0868063082e0a14212874b1e862422031c1d3035a06ac455817d02b6043c0bf8939021a0ae40ab806302b2243c1528d1280fb043c0ad815902fa05fc2f191c703a613242e58071263e233c1a8858704b23504a75854710ca214c13d807d09b621d203ec34b1732280462a860700f909ee5e38b9b294a118c2414259a63e0d44467806f0a06154c287847c846f24e41d98236849f137c17d424d89420a7a10bc485068902e605c8354841b047410640f781ee085a10ec66d2ac505ce04e81c102e502ce2d380b282cb05947a840c9838203220d7c75b0e8d038613180e08037088c10e8071035e04d426d891117c234e400d87630fba129c126401b84462f84488893903ce006c0388d39044608740d781352af6275c8c984cd049b3dd43e24223826a282ca94933b09b60dfc0ff8ba8843b006c00b421b938e0c042394107aa52061c3618792803704dc89a81350036102c2048a0b2aba2ea200dcd390c5604d4505801b158a263c10d84db0cae4acc111401b843601c40d78135043a006ca9282b10b7e133430a88f9020d006e10e821b00e204dc09a801b0c66093426e8014849b3dd49798f072a6a10ec20283f1035a062422585d115390876038801b09ba38d210dcd39026a3adc1318d5c842f12f464b959a8413386c906420192a249d40cc893710cd07663148cdc83070d7c04e827a82ef39d473e83671ce504ae50284b7142d03be0e181c71399035e74b82671f4900562308a21004d0046a0f80d7050600441268043002a08cc087823d1cb6178451740118022010c00a823d046616fc00791bf042d004602180150466035c00980111a960aec722820102550056a0f8043002a06dc00782732b62035c1418f6b2472004c0878e5b237e0cfc722875d056103766688dfc802b004c02380d701ba24441448015165603bc046810f237e39141db85830aea3862077d41f1abd037606b82830086011c009800f01ba3dac46380ee81bb035c02180470026003c06e817701df0ac472280ee82ef145c46340ef82622b1206ec0130d8a1b0c1048ac481af010c02380130c0e05dc2e580d72a52037426486c50d86060c0ec88c704e6263c319820915a22b3456780ef2912143c563420998a211cc09841d982ee035c2d3862b0dc1) (ReplayFast.packedGroup 6 0x3067ba823b118e38d205ec03902660302029c9d1142e28ac05b8a24807300e48df81b122de01c405e846108120fec02980190182136c9a09365026a15c42ba8be1035e523c2e88e910592031c0d680c308fe08e406b40c780321a9a060c047238e1b32029c27b017a06c48b7807107f6118401c80c700a6136c06092b3017a06c48b7803907f6102409c919d023a50cc07480f70636479c27c8357035e035e5658a43159a2b24563926915a1030605e81b122de01c41fd84610072031c21e873d09b624e4060805304ae467427e853a818f136c0d88939134201141e4933b01fe15d413440bd807206c48b78071017a011c1ab81aa817b471c01c81b122de02f41648071035502f601c81b122de432c9fc85710aea06bc48886cd09b602f4063952f07e211c408d85d0818f01c413e40bd89b6432c2b881b122de01c413e89391236330c7aa851b023a4dbc14285d0807307bc13d84db08ea00e40d8916f00e224e40638d39008a0f2499d81af0ae215cc2ba891117c24dbc07280ef0e5a10cc27d82190ba203643a080c3017a3d5406b82b31a821bfc23b8ed91e6a418c1c5813c81af01c40d8916f08ea086499d81af0ba203643a0833901ae0b3a077d33b122201c40d6843b04f9039613d80c7079215d409780e5035a184a072c1b10311031e0d8919d031206c413d84db08ea26848ce9581034e04e408e80f5007245bc03880c701ca03bc2d486c52986271a077c4ad1d2238d2072c9a12b0204e408e81b104f6136c23a919d034e031c01c807104320c6c06c824525e6212206cc95901dd031e07a827b09b611d42648039036245bc03885d10eb603948e284031bae036421b8343048a507c0638c092a26309a0d3c4fb262e1a440d340ef9dda42547a79347211d00e601c827a81cb1c7c2eb959e807300e403881b122de118402983fb09b604e48ce958101ca1e9421e872110920872072c07122de118408e8911087a0f842be82bc818301c40d8916f08c2014c8ce84db0ae216a41e3874d122201d4a0e405387f6136c1e4933b122215c421e80e507c100e603881b122de344423080c1035a0fec26d847509f20aac01c8409036610fc49c8139079205841b78591055208642e8847701de0c5c0298399135103be7b08f570ada3a9a029c5d11c9a4b2c613875708be0bfc0778053178611945e241ef808e043a0d8c1b10d9a06c42d4934104f506c603884db09ba0a8c8e3933b26ca1b14203800f1342100477781ef0e7a077432585e3036209cc0548f0483df136c151840726764d944d091c7001e1004777840d054a1374038824503dd0a96ab8837e8547101c26d82ad0546244415242a392220a8a156c407055a01c40ea8244855b101c01342a588021f1ca9789a10ae24d02151c3c9080e1004ab0427d848a009a13dc041027d09a65f08ca684cf01c492c40a584ea0292122c43f0a41085e1ba839483e3543433040e78bd616c41d685930ade01341d688150ede119c41f95c4801b039c041800d048906ee00884ae836b1f3c415914e82db40a41708ec48177006405d40a18b560f242068403081209ec9fd849d1ca238240da8e3d0b4607dc3de81bb0142387c13381f0814339442d181f70f7a1e3c3da8815042e02841338e2302da127c3b594291c423bfc70e42179c0e37dc9be85f108364e6c0888e0481430abc0508d2102da37e20f8ce491c02127c51e41bba7f6382413d8e3d0b46103420181bb04c609f46f182af1c5d06ee9fd849d1c1209ec0da8e3d081a100c0dd8111042e38dc1348df8837717e40388403081216ac4c1863522ea06aa0dace3d27f610340da8df9093e38da0dad3fb1ca2127470485a303ee1ed440a827b081a100c20481f1042e02140da8e071c0a380c6ff84e1037506d62d18269036a393a134c76b1c65085e7248e01042e391a0f8d3fb1c1209ec2068403081213247178e2d010a394424e85a303ee1eec44787b5102a07c4725841d07d615ac35141f19bf20214728849d0b4607dc3de885f0f1e45643da881502da002c0f8942904d203f426f83e90a3a146437c8d8684d3098c24e8e3f04d2107405a8bb484f716ac9a093f91be6376c2d18de105be39440fb87bb111e1ed440a840d1bde09ec6ec849f080637a42048deb001e0a8c6f8934d1bce107416f85a312de1a8c6ef856b01fa137c1f342a38b460b7c0fb87bb111e516c2b49282853f092466f42918eb60a4214eca0b216604c2149c02702623502094c1290fb20a4a0f6c63f015a111c0f6429b8dc209ca0f7c95903dd0a6635b87d2852b16fc2f18d0e84b719c433689390eba178c43183ef0926096c02887170fa6101c4634015a55e0052148ccf30d963be40f38f86850f061432042858032463213fc7230e56199213dcdd91bda37cc10b8dda84d3377c70e82671c1509963b4840d246d0446259811084b33f647148fcd1f9e3304a2542558b661a32105c20b0559084e1098ad684971b94371886117c1083600c81cd041a247c03d8832846f1d6c446929e845b1d6c4c44215888a4572108c0191ae1083e491802ba4d627540154201931e0a8a0f7c9e7004d07ae32683b31b4d07760388014837b01c46a041bb883a0fa20d5cd41004d06a600c813e8147028c18c419d803206a20c6c36d263d0616289820082ff0164546417d8ae6160c2fb8be682b3)))) (q (q (q (ReplayFast.packedGroup 6 0x3ee042936b02d217ac404880d102a22241f6945509be442a07ac0b7011103a614c867c81bb196c04440c983aa2bc2011c071004503162b39398803b009c22c801d002d027e03889df14962bbc0c28aaa803b0074013865900e2031ca0f897312ee285c5ff8a7701f61adc8df809f04a2219426d885317f22fec23a80c518060a1c9038be302ca2ff2062c25b1222076204fc01d0d6e0944264949317f1007606386b7003a009c1cc80b723ba2bbc5d7825106264774543809f018a309a04fc4db248e11d48ee8c270ec6047c36487630cda096c0ed837f2aca027c57f401d803a0e64013808104b61adc95386d109920264a89401d803a031e08f80e1050900761cc8543016e03ac038801d098e02e41898a688173150c45d80b901ea22ea00ec01d145502e6280805700510076004801d0ec602e4013956d21c226ea05cc43f016e2bcc2288459187a02e406383131765031e6198335099630aa05ccc2104da048426d8c2b25ae18545eb831101d222ec03281571b79018e0e4806301b902de0048c42811302240e9916f185202e461f84f30a3e02da05cd175011330a461d80b9283e30040448c3f0eb602045448ae1099626246184089817230eca0f8c01224a1ff444e88030f5a21b43ff884500e202245108a2918521d6449c850f13b613242658c3104da348c1eb8463018e2a2407f8bb102061a6c38181790e0e128c2f4809d021902e661d8c2900e2032402c801901022fac61f850f283e3004044834b1442468c26484cb01720ebc3788c308193507c61d8c29151214440388a29039224e46008759011210fc51080ff23460e8426484cb100630c43d68d23024203240128bb1061a0c4c9718bd515e230dc76f95a10a3607ec5c18637051d03fe07f8c00820b0ffc0b140ff97620d6c54440b7986e2a2428686d90296307c37b8993132e01c412285b514522f540e080af01fe1eac04b809d0136507c60080b703c60e249368699022e045414690fe81ff0d0c98f8e5e81ef0024ac4837881eb28fc5cb40ef93a2111c54440238012008a075caef15be23f46428e4c81d3072494e915c81c30004004891281b3098c8568bd1152a40e4126825e81af12941e940d5801219ea05fc52300ad02261cc8c3b17620224544805901022a3461f8e4d0a1e30a2044cc3b06b639342888c288057070c1a483a080271544013400f80e22812001c0ad0212000c3ed82f10d0d0026004808909a5002631580bf01b21324015801b001e0354a0f8013087e0024313884d029a035c20d838704b1035e009801d040629944dd80a9124649e4401886d130a289c04e812281ab004c21f8009080a40ec00780d90056006c46380bf0c4a24e445880e901ae1da406a851f146612ec63880e1056a049a06bc013003a035a074c0bf002610fc0048405207600ac00d801d0aaa035a007c4c901d2074400740e98056006c00c850880af0064768402b899203a402b400fa3aa189c009843f001200743038501080a148c81d8c1b14ca26ec491800f005503a60e891d5002610fc0048627003a181c05d8501080a148c106903b18360d0c532820f1375015e05f8013087e015c48882b681bb07040e38a7680af02fc009843f0012189c264801d0c0e015c28084052076080c53289bb06d6493c491806d185e468c40187fd183a289c3cc87d1015e027445c81770305015e927801d0026037432482030c4e26ec532836b00ad0376009843f017e041206cc013087e0024201903b014202fc00e823d04ca035e0db80a8817f186c2f1866906fe088c05f879501ad02fe39d85e30cd224e446388070371004e013840b0026189c0ce80130ce64954a0f862b017d004e009801b0c56009c20580bb0ce6189c22c91b1017f213402bc029070e3f5a009c113004e004c338823c8027009c33881b70ce619ac4638ac518a2282c09880f10435003e06c89ba801300242f180dc8013015c00d80bf0c4e4b5c18488c727f24fec007801307be002206ec0bf25ae08d205fc0570c9202fc00d85e301d5028600d821900ca028205fc3f70c9202fc31380570b4e0dfc2fa879501ba1f344639341001102fe05f9475118e16ac9a0840308a2268422440bf80ae113405f92cf09720f543e6830708a21ab496682b512a903661b08a6480af015c0448d4c818f02e4384405780ae3b340634057811222fc02b86b3254d031e0448234804710fc06c9175073a1034201861d0c66073c0749365127216ac10088610d0217743ad8023043210e437b80c7003e1a4ca4b8a0b1b1e26f468084870d3e2bf2074c0d922ea100c2d583c901cb10fc11e812d1c690366201843f0b564fec86583c90012003c2258a2101b2188407286512952348c4d08eee81cb10fc51089a10f8d036622581cf080616ac131840d01b252c421f8a210f8e4fec15540d984c624e421f80d701b2288420689d70b56542ca58840317ce1f1c9628167036603f40c384c281b3098c20685ab2a1652c4201843f01b2174496282d681b34fe420680451d2208f471a40d7a7f6031e00491750c4e01c42048292801310240048265001204c40ac84030b5611241e489a0801310342048071052634e406380710262009c0ef818f14d228144d481711a56378c4ca8e431d720d4c2d18bef0011031e03885ab08820a4c0ef81d3246e0f241c2873119a5) (ReplayFast.packedGroup 6 0xd0c3ad8d6114d22ebc28085070e2e1b9c5d6402b80561d6c11b821d295a006a015c0f909ba03e426480810eb6006c616871f01b61ba406785010362136c98f802b221204d43f791bf17c20b34ad88273042500ae98f807903fe30a461387550a9621c440282d900562e7a07cc0531df230b2077c5c10a9900ae535802b1729037e00c80de81db00240fe40e580122b92031c1c700c5033e004886e8183006464640b580124382059c2d509e9028611481f4813f002424540958b3e44041bb922a811f0464085408b871e0bcc17a812880f7111c0cf80ce80e34b8c53b406f89ba006a029cd2f0035009622389b52b39007e72e8f1f1e223a54789401b803e0024037957b0036061c2d380f91cc607740298071087e01ec012957680e3007c0378077001255ec00d8187004e102c548892f0bf207748fe941f0b4e17942e580bb0012181c6148c2716f6296c2ea863f03e229349ec405380de007c004801b125e077403b8187283e275cabd85a7040a07ac2058a910116344400c820a803702545058095011e006c00481dd00a6009c215801f00de55ec3669471047a06dc628847b00e10256047801b0012077402980270856007c03783ff081655ec366947117c201dc04a816f090613dc0db82e7047a06dc01680710a0a11ec6d0827110fa09aa04ac01f00de014c013840b0d9a132403b955d283e0f64613951317f1023e00f806f00121b3400d957b2bad014e3668009011e014c0de408f8d9a01dc004801b01821f5c0478483080a0392047c0890f16111c613407b801218d4a588d2880e3027c579401b803e01bc00489d72af601ec038843f0d2a102c04780a1048a025439a84c12396132400d81b7027635a2050c0190555023e038807b081602ea038c07b003e01bc00489d72af6077403b802700e202d40be818b0c6a1644366808f07e210146c78d7b1caa26f41e68d9d0786204c40589110f7e1dcc12287f5131606b40d282ab1dfa220c41e408f80120774488843480f701dc004807b03ba007c037808f016a05f431a85911b1e35ec72a89bd1b3a0f0440989110f7e10d43fa83f1080a12a2047c00903ba01c420d801f00de102c1ff80a1204239ec7fe8ff71fd202142cb803b078220243b88815276e4df41f58e371f26179c9fb825d29361304047872c814301bc014408b801207ac0d6819480f7007c52c801f0012062c5a5806f0c0e2d341d58b4903ba07242898071240618fc58540778046044a037c06f0c5a18740ef406f80de007c004821d03ce077432a808b047202cc1a186370992172c0408607011201dc89a8761037e0684916807b0cba0b0c07784470a0e048203dc11d170230d45f48153169101de03b950f00f301b42ea8a8680ef2ccc5ba812d138a2ffa03ac17b025901be040801f001218b404581a31d4208e4083952904461b841bf931f0dd21b9c8538fb71fae08845764053826a282a00fd41f0012007c029801b0c6201d423c80270816077431984c900de0d0c6b4406f899201bc6288c7280df1c9403c86d3190a01bc55c407580120a6c0db401f8012077410c805304c6007c11a823d1222028409a8075141606ac0de85c9004e091420582ab2aba29bc7a9401f8012077400f807700f6282c0de8b01004d01ee004801126ca043c125840b090602ec86340778c42069c340821904c601dc0089365228e0d9403d810f026101ee9a186a323a63c4203bc0750d0200241318a0b037a009c20584090722451c1b281d71cae0ee449e93430d263c6203ac6810012014c13180a1026a2edc50581bd004e102c1ff955d06ca395c1dc93430d262bf202dc011021d014e131863300a61b3402d933b043201ec03b8cf31df201d420583ff152202ec0ec80ec80eb00240ee8027039e092c0de80f1141500960128d2280a71b3409f801900120d5431981dd283e33cc03a87c70a3617441f284051a42014a03acef90b9604fc00c8009017a18cc303840b020a2a446138c290ba23f1462a85a70012016c2ee8cf302561adc29582070c2a491c4af813f06aa00440dd80f1024a01d40e881dc824b0494523412ba83e04aa02dc5a70012263c15881dd03d606b4688805b06a9049631094a880e31954061807081ef507c3f1409582b2061409240218022235c010809480e301c407b40ef80e203ba029c07100a5030603880c081cb01c4072424b80e20a4a122c07106f105f649c817c802b01c400a41eb80e224e40f5420b80e2082a11cc9390521087649c824a806301c401840e380e2038a0a0c0710281079e49c81e680b701c402d42059272081203ac07100e904ae038812a816324e4058421b9272124a107c07110fd080e49c8700840301c477440b3927202ca0efc9391c31076649c8c6683a324e47aa41cf9272330a054c071015106e603889c0836724e462341af9272201a036c07100d9009649c8024835724e448741a7927221820cac9390329062649c84ce830b24e4326418380e228220bbc071140105c60388a0e82cf01c44f4416580e227aa0b1c0711429056649c858e82af01c44fd414d80e2272a09ec07113e904e603889fe826701c44fb412f80e227f2096c071142d049e0388a2a824301c4512411f80e227e208ec071144d046e0388a18822f01c450e411580e22732086c071139d04260388a1e81ff3ee478882271c55)) (q (ReplayFast.packedGroup 6 0x522c433913d18564c7c1a190f9169a06345f694b3176502960e69135013a136c6198c2b024e022422381c900b22fb4a0c8c3902b613242a180a50686030204ec1270112111c059809d283e300c0bf8e4c813b049c0588065011202cc0698a8b013a507c03a40b38a8600a4280819c816302c42808543042200a2058c1270392022422395c110d6430c433913d0eaa06a409f8a8b020205cc5a68075031a4c7c5f683431a3d01d65a680890eaa049c22381c90a8626744cd8c031c9a0d0c02f801501de2e12000c00100e9022600080888153000405e4039800200e200ac0010029029e0008af0814b000407140a180022d2a04fc001041d0256000818a80ef000432b4073800211e2035c001056101860008586809300043a040378002045a011c0011829002e366800100e600dc36680231f8e002c03b8008801739f48148049004e181c71c846f0f7a1e3c8ac82df081e1bbc003800b1ffe100481040498c0e101c73e800720420254762402380ee00240008037036e08f45788023004e1b3402484070c0e001c0308e6d1cf61ae47294061800200dc2cc81b70d9a08f45788023004e1ce43038007141607dc3dc88890f6a2054024840704ea01ac7e2860500c20fec0888ffd089e099a035c2750df622f42b581f2809300dc0db84071d02409403b83fb00920022011c023008f196c0044037800200dc01380471e3d00de3668f1f1e4616542038e5d1e3a01ac78c840900121bec1fd8f15013e282c74d9545006e127c05985651e16226c07e8815049d027e78693410d5604d42ba8f131c12035c8c4406b80023c7c2038f1d1cba3c8c2ca80bd1e46282c74d8561239a2632030d0251c6e3b0c48b9010809f38f437d8e36801740a4762816d093e002a024c15d2001011e01180dd001100ce0008694802700040ee40058026002401393650286001c72e8e091e463c4406588a71012204c20c84130ee21e44452878b1e06122478c80f3000a13a463d8f13094a106cad94031914e384c1de40218ace48f2009d56d0035001e0108013000e00c40f78130806300c40108013000e0b7c0a2403180020084009800705be04c4078803104320ac414e8e45002d00c69b28926804300247408e3d00423fbc4ae82271f95008671e9365205225d41a0802707f6101c800815d2049004e81c80010026002413a81230e7239b444182df15e2007430680470d3e043c79f401380124d9481c801d05be4bfa003c0130042009c004859b0e7207e43db87730f72222400e93650802001c32d85630b763a440624007803a008401380090b361ce40fc87bd0f1e1e0c9b28e391cfa103c8838007036e01aa009c021004e00749b28009082a029c32d8e7d00263ffa010c0090e7200749b2810107f6101c01086fb26f239d47ff86eb1f7900862cd873903f21ee444487b5102a078471b8e9120423ff473d84b5032627942f582fb276a021413b81c12456052c0ba87a71052214c0739420803b002400e80211fd21bec71580331ce22f44915856b1825008600e80091ce2004c7f083fd001200747158e7122021ef43c7878317a2009c0659107000e03fc7a2401d8012007413a925a802702943778012803b00246ee938f24b6089c97f4009801238ec00e81350002007480e8021017a3fb2010d02b1f9200847bb8495009e3c82010c4951e4200740048e3b1f9201540218d75043201fa004c031204e007479080331f9200847bb953b00120b1c0f78fb2804300c47e48f210066409c0108ff9014240aa010c049203a0194018823d1cfe554c00e80610f9a51d496b86b723fa0a5c010808d155622b410092b309ae35a2024c065006208f47e48f210d7a00cc813801d09920fe41da85b91eee3fe403087cd28ea35bc35b8020801300c403295530012409a018cfc900623fb47908227271e0b7c8154031a6ca0076018901d1d8e007471d8fc91e420b741138049047a2b12024c01d1c76089c763902b263a08bc2468049009a40549a68ff88063066c00ec01d000200c480e8073826e00e2018d33b09921b3200ec001003a204c3df8ec71fda3c842d280312056283451d8219060636fc06c40319e423b1c81386631f9100767f68ec721de40aa004c04b1a6e3abc7f64001a83e038400081d5087e02dc8ee8009003a2b7c5778d5f066a132407280b8801306dc000c0b7016a177c000807323ba19b401380a901da110c18980b723ba19b401380a90c8a192c0048f0d04e600c40f484ff019101ce04f8001016e01cc082825b013e00042ef8763001202c40d48748813f00043b1809f018e231a04fc763013e031e0ed80d4813f02dc2ed86c3043606bc2ef837f0312031c37a827901d200048ee91ff013e14bc14a8284818f176c2ef837f03121b0c10d8763016e00242fd8601082e33248ee80c70a5d02d63b180b4815702ac06841058ec60352064c0b71a8501067dc8e270192041408380408217086499d84b0820f041c013810b2676044c79b84011d0e418c04a81351d6d025637d82e90129044e99d8d390cb619e4044410ba67641a482d865b008a4cec07a80890c2247743ba8140820f06c469c8414820b389c0b081350083010471340f985d23ada064ce271a723f2204ac49f0129029e11e81b70191021e0438787015a05240a380a681b70dcc0af40cf8992507c040801b0056) (ReplayFast.packedGroup 6 0x7245998bfd14ee2dd400a805f17c61b6c4a2849922d1005622381c900c250f414f8343054e000c03e869b02061c0c0cc82eb04fe08ac068400f888e453c93a850f14f1000602d800f007a00ac040801502ca04341ba800302c6052400080370eaa00ac1a1808b0235005600780150102016c00784df00f21e745fc800300560d0c044914f10ce44f4038400d801e0004007800d0056020403c805b004629dc28385490686219c89e800325c62fe2011c00d001e005600d8c7d17f90036096802500b60184007801500f200345b8854b10ca20a456f803d0066008c4c0897d14fe020c6088c0b00ae3034691826d01fa0f2c8df94210f9a4b3c602405790d6430c055889310ca214c19b84e3010e09fc36e85ef0b9e173402b83d0806700345fe801514ee1b6402d8061001e005403c800d16e2152c433889d00ed00960078000802b003c0008169001a016c0308adf007a04b4044897312ee018c5998029152e2ff4ace86d910ca21ac89687f321862dd40558027006619540618025002a01d4921823f17c62a341934025825a0224ace886510a6018c03d819923e6118c02c8d2317c62fe4a0c8bfa802b06640a8814f004a01a49e5400d80b6003c56f803d00da04b459980bf0392018400080890a9e44b45ba8867227a21943f9802912ee25cc033806914ee003400a8be2801b144c19089450fee1db4006819081070184011810916ee56742238a4e80db01b405f8a7680db04b40078001001e01b402d80610a9e21ac86180d103322fe403ec16900c2000c4d4808a80ef2fe4381800280b7003c5ff405788ca140c8a7886b218602ac449886510a61d548ae9299036a5694034808501660cdc272814f2795003e0448bf922de45d404e874f03a629dc09680630a3e2ff436c814b001d012e0668032805f282c001400f8f5e000e001800f07522e72007c00322ea2ecc007808900ee00bc0e3839903a645bc53489a90a0249e410488030c161e64416913109e6026c5d3863d015e08542109183242100be0178311000616d45c6402f805e012c044877b001e000c3ab83a30ffe2e9c3f4855d00ca089493185b517564c345c6404b89e6000a017c00309e60e6404f4003805e060c02b941f173a2ebc0e4804b005e02243aa807716f601f45e092510f1229acac283a30686233c001850129d6063c02d80da80fb507c5ce804b005e02245d7802b24fe0d0c53580832491015e02b804b00fa35b4280804b005e2ebc53585070a262eec5e086e70f2d015e5ce807d0a02012c017808314d649fc02b4083805e02245d7801b24a2141c5e08c7d1775015e02b94ea80fb2ebc044941f173a49241a1802b0686012c017801b05020924467404b805e00f458c402f811200f45d78083005e059c8a78871100a012ca0f807d1739012e01e802f02ce02b452c808301122ebc02583432492486c5ce404b80964c7c5ce404b975e00f401780ad14b201dc1cc80b0805f012ca0f8b9d010601dc5d7927f014a05c40178e4c814b020c5d78089283e2e74924834300360a22025c0ad283e2e745d780830112045492483430096297c00d80a48097012c041c03d162a2ebc28780ad005249fc534404b811202b403b8baf00962e740e588bb1c9a000c08a8343173a00ac0b8802f869601640bb4003ab8221948a0863f24064f643aa92df122a44b48ab8687005e09bc18e831f00060c543f592da809702b401e804b02ce35b408a404b811218fc5d7875500ee07248a792df122a44b443293cf240601948a085cb0b261a1c0fd804b1ada08ec521404b811218fc8a086870096455c2f681e50fe600bc01e80b50ece2ebc3aa8a5912162c8c1378083074e05541a18242816b00ac1bd837d14b102b65d78511015a507c5d781c5011201dcae08169007a2e7472684c7068600ac0dc894b128e170429240ad975e071404480770a2257044388805015a02dca0f8b9d016a49e40b840b5973a2ebc044851102d2006c924834306b2029605a80a4816f2ebc0e2808900ee1444ae0886510a600f400d802b0eb6033c4a68949016e0dec1b88b1d163622d458840b780560d0c5d781c5011201dc28895c110e220149728b9c815b2ebc0e2808900ee1444ae08871100a00f458480ad06f600ac5ce834325c902b65b68089175e04f492880ac8157019c05540b584920a02059c5e90db21b7488140b1805601641a38d4f01bd021e232819681071a1c0258083005e021a056d41f1739022e0818322800718fc056838f0116000a052c02b263e017a01ec053007a098c052808100561374a0f80cf07023a9409840a5a83e352413187e2807b098c05880f70162098c05980a517a202cc040941f0eb606c401e40a5816202cc00490390b3642b473c80810dee098c24a8d9d0786203c447869d0d0a029493093e08167006c38a821e8163014c6a440a59e1609d4735409d805230f404e8c03014a16d45eb830d176502960148c3d08960274601812701120e8c400889310061fe40148c3d03a62a2c05293d1090209fc6108b850abe55fc61c83e51856052c28584e6814b172c04e8c03005230f40e98a8b024e02242da86b509e62f5c6198c210232107a04ec029075230f203ad1fd002500a60448755024e111c2a180a5151600a404e8c03058a01d204ec543013a02940148a8b024e072404484470992))) (q (q (ReplayFast.packedGroup 5 0x14c00a82832ada025200acf75043201444c88d8b0832104c0498015259e34640244015843209741308d77065e000c18982d10b5a080a003c007283e2dd2003c0070a86006c0128399007a047c585801514c249440148217013249242838c7d16fd0056003803d161649fc02c8022800f00841cc8015000e00b4015801d157a016405f80bb16f62e2400183510a021a6c123402183a600565308b7b1702009400381c70056000c53192211002224c3fe889d100620b43d6802d0eae040c34d87030a2a005438386d70daa05e40ba860b012e0664225872b04fe24b44988b7f0efa0082003c003025e00b41cc802b000e1d94012875703a6137492a8b7b029a147c081869b03860be40ab402d813a00ae8ba8b808047027408f8023004b007407a8abc80472dcc5bd850f00460d2c924402396f6143c8a78867113a2dcc36d941f00062d9c46040218abe2de200ec219283e047c044801d00022af45c09175170a008403281d314c249e41b187ff0fd255b427992630b6a10fcac98b7d16de4844357808e804300745c09175170a00040e380890042298493c88030f3208542798b78804300740e98b80803b02240008abd16f6008400e8cbb088e047a010c00116f629840408021224a200c08f8b8510da143c8a7402180022af400ec3130005005693c88030ff21eb41b185150db2078c3f2848d0a61003e9b2802e800f04e41ae8132800b04d401e8007000a002c00a81b7072208f45558ef105be007400d86210c621d940d94007800e00140db823d014e003c0138015001601bc704800923c20a847888031013a20248ba87710096004c4128f12800f04d40034015826a0054003c00500a6001a00ac0150aa2009c0298047011100664098791007603ea003c0071e3d005600d8005026a004c20d8015047a009c0db8072802b04d400483fd080e0062002d365002a04d401180050036004c1fe8009083600660039147005a3c547888e5d0bb24ed200ac05326ca002400c803d0026106c09a8015001a001c0168f131c123c747888f23009a094c01090d2802b4d9400a80088047154409a8004803304d4004936522ea027400ad58f009e4784113803d1de21bec749400f80a6011a006c01b00961062000cbf900b604b40068001001e022428184cb229e21944298015013a29dc5fd803f29e5005602d812d001a003c0448503229e219442984cb00b20054a528be2802b118c6918bfa801f02240078015017e301a00ac00f17fa073401c8019001a1324291816a801f016c000802900b604b422381c9000201840068adf007a003c434886710d644b43f3913d113a430c4498bf90a1e) (ReplayFast.packedGroup 4 0x451c0178005006e00ac24a83bd101e21444098785043204c400d84d1006200d4252910f0146008a004c00b011200ec0298047004e002400e8219046a08f4008801f19aa008401c82630052003400c9554803b002c01d80050066086401c8589176e1a346a982550ad216c44048025004620ec95987d7094a11ac00e401f8eca0242008c011003d001e96780068077004478f403980223c4201bc0111e3500ce0088e9a80630044704402d80223c32015c0111e4500a60088e5c804b004477e402380223c4a010c0111e2900760088f18802b3c3c008c011002a00740db800f004a04c4011401d807a00749a8802100050076054800300220072011c03d24b500866be80118022003c0054011804200a4011801123da0ca4002801506aa33cc86b402980460044a6c90b3000a00540158849030200a2015c06b0d9900a60118011216615f400a82ed0465005e03980ea8023008c0878011002d008e011803d004a282c92d4023807a4d440118002804b005407f402385fe03e474f402198a2000a00ac015005e00841dd800300ca0c2c0204021808a043a00ac0030262005400dc043021d005600d803d002a4d4200ec2d1058e0b7475a401b8006019402082dd1d75005610c801500aa01fc021802e802b0864a0f8001007a042c7ba80511b16)) (q (ReplayFast.packedGroup 2 0x1b34002c003000a282a000c00108d1007e0008386803b000402e401b80020d6200cc0010fc5005e00080a08023000404a400f80022962006c0010ce9002e000824080130594000c02f000a000c00486cd19e63be40168c51026201ac85993f30d6e0a2c0468373262a000418980168013000c004800f0072) (q (ReplayFast.packedGroup 1 0x6a401e801b002a004400c822d0019000600980210462001c2e5803d00220194000801d0419000601e80170c7e01e4007801b000248440f680088043) (ReplayFast.packedGroup 0 0x507c000803d001600b2000c00122ea074c001801f06d20052000c0050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28224 : (runProg 6 (evenMask 217) (s28224,get4 s28224 0) p28224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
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
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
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
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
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
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h70 h76 h82 h88 h90 h92 h100 h102 h106 h122 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28224 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3617,(R (R (R Z7545 u24 24) u88 88) u122 122),(R u1 Z3 1)⟩,⟨Z948,(R Z4814 u90 90),Z948,Z948⟩,⟨(R u102 Z1955 102),(R (R Z5714 u36 36) u100 100),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2744 113),Z6740,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z194,Z3799,Z7755,Z194⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z5149 u36 36) u100 100),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2140,(R (R Z5975 u24 24) u88 88),Z2140,Z2140⟩,⟨Z2912,(R (R (R (R Z6958 u24 24) u70 70) u88 88) u122 122),Z2912,Z2912⟩⟩,⟨⟨Z459,(R (R Z4216 u36 36) u100 100),Z459,Z459⟩,⟨Z1382,Z5303,Z1382,Z1382⟩,⟨Z2348,(R Z6204 u82 82),Z2348,Z2348⟩,⟨Z3197,(R Z7181 u82 82),Z3197,Z3197⟩⟩,⟨⟨Z709,Z4551,Z709,Z709⟩,⟨(R Z1547 u90 90),(R (R Z5469 u36 36) u100 100),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2533 113),Z6523,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,Z7356,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3665,(R (R Z7561 u24 24) u88 88),(R u65 Z28 65)⟩,⟨Z978,(R (R Z4860 u36 36) u100 100),Z978,Z978⟩,⟨Z2002,(R (R Z5767 u36 36) u100 100),Z2002,Z2002⟩,⟨(R u102 Z2789 102),Z6787,(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R Z270 u38 38),Z3849,(R Z7845 u122 122),(R Z270 u38 38)⟩,⟨(R Z1179 u88 88),Z5193,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2156,(R Z6043 u70 70),Z2156,Z2156⟩,⟨(R Z2988 u60 60),(R Z7046 u82 82),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4294,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1464,(R Z5337 u90 90),Z1464,Z1464⟩,⟨(R u102 Z2382 102),Z6312,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R Z3229 u122 122),(R (R (R Z7213 u24 24) u82 82) u88 88),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4622 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1630 u24 24),(R Z5536 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2549 49),Z6572,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3417,Z7437,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3703,Z7623,(R u1 Z45 1)⟩,⟨Z1025,Z5057,Z1025,Z1025⟩,⟨Z2038,(R Z5818 u106 106),Z2038,Z2038⟩,⟨(R u63 Z2824 63),(R (R Z6828 u92 92) u122 122),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3986,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1286 u90 90),(R Z5223 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2237,(R Z6095 u70 70),Z2237,Z2237⟩,⟨(R u127 Z3063 127),(R (R Z7090 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z4398 u90 90),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1499,(R (R Z5374 u36 36) u100 100),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6371 u24 24) u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3256 127),(R Z7244 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4706,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5571 u90 90) u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u113 Z2632 113),(R Z6652 u122 122),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3498,(R (R (R Z7506 u24 24) u88 88) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3749,(R (R Z7681 u92 92) u122 122),(R u65 Z130 65)⟩,⟨Z1075,(R (R Z5092 u36 36) u100 100),Z1075,Z1075⟩,⟨(R Z2081 u100 100),(R Z5849 u106 106),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2882 u24 24),(R (R Z6907 u70 70) u82 82),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z404 u88 88),Z4138,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1304,(R Z5261 u106 106),Z1304,Z1304⟩,⟨Z2300,Z6155,Z2300,Z2300⟩,⟨(R u63 Z3140 63),(R Z7127 u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4474 u36 36) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1515,Z5411,Z1515,Z1515⟩,⟨Z2505,(R (R Z6394 u24 24) u88 88),Z2505,Z2505⟩,⟨(R u127 Z3294 127),(R (R Z7289 u82 82) u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4776,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1815 u100 100),Z5646,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u124 Z2688 124),(R (R Z6719 u70 70) u92 92),(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3559,(R (R Z7523 u24 24) u88 88),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3632,(R (R Z7549 u24 24) u88 88),(R u1 Z9 1)⟩,⟨Z952,(R (R Z4819 u90 90) u106 106),Z952,Z952⟩,⟨(R u102 Z1962 102),(R Z5734 u106 106),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2755,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z213 1),Z3813,(R Z7765 u122 122),(R u1 Z213 1)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R Z5154 u36 36) u100 100),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨Z2144,Z5995,Z2144,Z2144⟩,⟨(R u49 Z2932 49),(R (R Z6980 u70 70) u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z484,(R Z4258 u90 90),Z484,Z484⟩,⟨(R Z1392 u92 92),(R Z5313 u90 90),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2354,(R Z6216 u82 82),Z2354,Z2354⟩,⟨Z3203,(R Z7198 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4568 u36 36) u100 100),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5499,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z6539,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3373,(R (R Z7398 u24 24) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,(R (R (R Z7565 u24 24) u88 88) u122 122),(R u65 Z32 65)⟩,⟨Z985,(R (R Z4865 u36 36) u100 100),Z985,Z985⟩,⟨Z2009,(R (R (R Z5771 u36 36) u100 100) u106 106),Z2009,Z2009⟩,⟨Z2794,(R (R Z6795 u24 24) u88 88),Z2794,Z2794⟩⟩,⟨⟨Z300,Z3868,Z300,Z300⟩,⟨Z1236,Z5197,Z1236,Z1236⟩,⟨Z2203,(R Z6051 u70 70),Z2203,Z2203⟩,⟨Z3018,(R (R Z7052 u82 82) u122 122),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z557 79),Z4302,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1478,(R Z5345 u106 106),Z1478,Z1478⟩,⟨(R u102 Z2389 102),(R (R Z6352 u24 24) u88 88),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3237 63),(R Z7217 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4638,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1657 u88 88) u92 92),(R (R (R (R Z5544 u36 36) u90 90) u100 100) u106 106),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,⟨(R u113 Z2570 113),Z6595,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3452,(R (R Z7490 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z88,Z3719,(R Z7638 u92 92),Z88⟩,⟨Z1051,Z5062,Z1051,Z1051⟩,⟨(R (R Z2051 u36 36) u38 38),Z5824,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u127 Z2840 127),Z6859,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z357,Z4006,Z357,Z357⟩,⟨Z1291,(R Z5229 u90 90),Z1291,Z1291⟩,⟨Z2242,Z6111,Z2242,Z2242⟩,⟨(R u124 (R (R Z3119 u92 92) u122 122) 124),(R (R (R Z7094 u24 24) u88 88) u122 122),(R u124 (R (R Z3119 u92 92) u122 122) 124),(R u124 (R (R Z3119 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4418 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,(R (R Z5378 u36 36) u100 100),Z1503,Z1503⟩,⟨Z2476,(R (R Z6375 u24 24) u88 88),Z2476,Z2476⟩,⟨(R u127 Z3260 127),(R Z7255 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4726,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5581 u90 90),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2636 113),Z6667,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3510,(R (R (R Z7510 u24 24) u88 88) u92 92),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z153,Z3760,(R (R Z7686 u92 92) u122 122),Z153⟩,⟨Z1083,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1083,Z1083⟩,⟨Z2104,Z5859,Z2104,Z2104⟩,⟨Z2886,(R Z6942 u70 70),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4152 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1308,(R (R (R Z5270 u36 36) u100 100) u106 106),Z1308,Z1308⟩,⟨Z2326,(R Z6172 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3154 127),(R Z7136 u122 122),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z671,Z4490,Z671,Z671⟩,⟨Z1519,(R Z5423 u90 90),Z1519,Z1519⟩,⟨(R u49 Z2515 49),(R (R (R Z6400 u24 24) u88 88) u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3298 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4785 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1893 u38 38),(R (R Z5668 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2705 49),(R Z6723 u70 70),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3575,(R (R Z7527 u24 24) u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,(R (R Z7553 u24 24) u88 88),(R u65 Z20 65)⟩,⟨Z965,(R (R Z4828 u36 36) u100 100),Z965,Z965⟩,⟨(R u102 (R Z1972 u70 70) 102),Z5746,(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R Z2776 u38 38),(R Z6757 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z238 65),Z3826,(R Z7822 u122 122),(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),Z5169,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2148,Z6015,Z2148,Z2148⟩,⟨(R u113 Z2956 113),(R Z6995 u70 70),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4266,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1399,(R Z5328 u90 90),Z1399,Z1399⟩,⟨Z2361,(R Z6228 u82 82),Z2361,Z2361⟩,⟨Z3217,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3217,Z3217⟩⟩,⟨⟨(R Z723 u70 70),(R (R Z4576 u36 36) u100 100),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5521 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2541,Z6547,Z2541,Z2541⟩,⟨Z3380,(R (R Z7404 u24 24) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3690,(R Z7574 u92 92),(R u1 Z37 1)⟩,⟨Z1006,(R Z4884 u106 106),Z1006,Z1006⟩,⟨Z2016,(R (R Z5776 u36 36) u100 100),Z2016,Z2016⟩,⟨(R u102 Z2798 102),(R (R Z6799 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3878,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1261,Z5202,Z1261,Z1261⟩,⟨Z2212,(R Z6067 u70 70),Z2212,Z2212⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z7067 u122 122),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z4331 u36 36) u100 100),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1482,Z5362,Z1482,Z1482⟩,⟨Z2401,(R (R Z6359 u24 24) u88 88),Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R (R Z7227 u82 82) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4662 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2597 49),Z6607,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3460,(R (R Z7497 u24 24) u88 88),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3729,(R Z7647 u92 92),(R u65 Z115 65)⟩,⟨Z1058,Z5068,Z1058,Z1058⟩,⟨(R u102 Z2059 102),Z5836,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u127 Z2849 127),(R (R Z6884 u70 70) u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4022 u106 106),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1296,(R Z5234 u90 90),Z1296,Z1296⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),(R Z6123 u92 92),(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,⟨(R u124 (R (R Z3123 u92 92) u122 122) 124),(R Z7108 u92 92),(R u124 (R (R Z3123 u92 92) u122 122) 124),(R u124 (R (R Z3123 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u15 Z633 15),Z4426,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1507,Z5394,Z1507,Z1507⟩,⟨Z2491,(R (R Z6382 u24 24) u88 88),Z2491,Z2491⟩,⟨(R u63 Z3267 63),(R Z7275 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4758 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1788 u36 36),(R (R (R Z5610 u36 36) u100 100) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2668 u36 36) u60 60),Z6691,(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3528,(R (R Z7515 u24 24) u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3764,Z7692,(R (R Z166 u12 12) u36 36)⟩,⟨Z1093,Z5127,Z1093,Z1093⟩,⟨(R Z2130 u106 106),Z5943,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2897,(R (R (R Z6949 u24 24) u70 70) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R u65 Z440 65),Z4166,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,(R (R Z5274 u36 36) u100 100),Z1349,Z1349⟩,⟨Z2330,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2330,Z2330⟩,⟨(R u127 Z3165 127),Z7158,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z691,Z4510,Z691,Z691⟩,⟨Z1530,Z5443,Z1530,Z1530⟩,⟨(R u113 Z2525 113),(R Z6448 u122 122),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,(R (R Z7313 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨Z885,Z4795,Z885,Z885⟩,⟨(R u102 Z1899 102),Z5698,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2719 49),(R Z6728 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3587,(R (R Z7532 u24 24) u88 88),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3645,(R (R Z7557 u24 24) u88 88),(R u65 Z24 65)⟩,⟨Z970,(R Z4852 u106 106),Z970,Z970⟩,⟨(R u102 (R Z1976 u70 70) 102),(R (R Z5762 u36 36) u100 100),(R u102 (R Z1976 u70 70) 102),(R u102 (R Z1976 u70 70) 102)⟩,⟨Z2781,Z6772,Z2781,Z2781⟩⟩,⟨⟨Z250,Z3832,Z7835,Z250⟩,⟨Z1171,Z5183,Z1171,Z1171⟩,⟨Z2152,(R Z6032 u70 70),Z2152,Z2152⟩,⟨Z2982,(R (R Z7033 u70 70) u122 122),Z2982,Z2982⟩⟩,⟨⟨(R u15 Z531 15),Z4282,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1447,(R (R Z5333 u90 90) u106 106),Z1447,Z1447⟩,⟨(R Z2370 u38 38),Z6288,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3225 u122 122),(R (R (R Z7209 u24 24) u82 82) u88 88),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4580 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1606,(R Z5529 u90 90),Z1606,Z1606⟩,⟨(R u49 Z2545 49),Z6563,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3397,(R (R (R Z7410 u24 24) u88 88) u122 122),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R Z7587 u122 122),(R u1 Z41 1)⟩,⟨(R (R Z1020 u82 82) u92 92),Z4894,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2027,(R (R Z5782 u36 36) u100 100),Z2027,Z2027⟩,⟨(R u63 Z2808 63),(R (R Z6803 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3882,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1280,Z5207,Z1280,Z1280⟩,⟨Z2224,(R Z6079 u70 70),Z2224,Z2224⟩,⟨(R u127 Z3056 127),(R (R Z7084 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),(R (R (R Z4382 u36 36) u90 90) u100 100),(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨Z1494,Z5368,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6366 u24 24) u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z7236 u82 82) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4682,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5563 u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),Z6623,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3491,(R (R (R Z7502 u24 24) u88 88) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3742,(R Z7669 u92 92),(R u65 Z126 65)⟩,⟨Z1070,(R (R Z5078 u36 36) u100 100),Z1070,Z1070⟩,⟨(R u102 Z2070 102),(R Z5843 u106 106),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z2859,(R Z6895 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4038,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1300,Z5247,Z1300,Z1300⟩,⟨(R u76 Z2275 76),Z6139,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3127 63),(R Z7116 u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4454,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1511,(R Z5402 u106 106),Z1511,Z1511⟩,⟨Z2501,(R (R Z6388 u24 24) u88 88),Z2501,Z2501⟩,⟨(R u63 Z3274 63),(R (R Z7282 u82 82) u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4767,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1810,(R Z5625 u106 106),Z1810,Z1810⟩,⟨(R (R Z2673 u36 36) u60 60),(R Z6713 u70 70),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3542,(R (R Z7519 u24 24) u88 88),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3774,(R Z7726 u122 122),(R u76 Z178 76)⟩,⟨(R Z1098 u24 24),(R Z5141 u106 106),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2135,(R Z5962 u82 82),Z2135,Z2135⟩,⟨(R Z2908 u88 88),(R (R (R Z6954 u24 24) u70 70) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u65 Z449 65),Z4190,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1356,(R Z5294 u106 106),Z1356,Z1356⟩,⟨Z2343,(R Z6196 u82 82),Z2343,Z2343⟩,⟨Z3189,(R Z7166 u122 122),Z3189,Z3189⟩⟩,⟨⟨Z696,(R (R Z4516 u36 36) u100 100),Z696,Z696⟩,⟨Z1540,(R (R Z5465 u36 36) u100 100),Z1540,Z1540⟩,⟨(R u113 Z2529 113),(R Z6476 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3324,(R (R (R Z7319 u24 24) u88 88) u122 122),Z3324,Z3324⟩⟩,⟨⟨Z889,(R (R Z4803 u36 36) u100 100),Z889,Z889⟩,⟨Z1923,(R (R (R Z5710 u36 36) u100 100) u106 106),Z1923,Z1923⟩,⟨(R u113 Z2733 113),(R (R Z6734 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3613,(R (R Z7537 u24 24) u88 88),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R (R Z7546 u24 24) u88 88),(R u1 Z4 1)⟩,⟨Z949,(R Z4815 u90 90),Z949,Z949⟩,⟨(R u102 Z1956 102),(R (R Z5716 u36 36) u100 100),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2745 113),Z6741,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3800,(R Z7758 u122 122),(R u1 Z200 1)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z5150 u36 36) u100 100) u106 106),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2141,(R (R Z5976 u24 24) u88 88),Z2141,Z2141⟩,⟨(R u49 Z2920 49),(R (R Z6971 u70 70) u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z478,Z4234,Z478,Z478⟩,⟨(R Z1388 u92 92),Z5306,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2349,(R Z6211 u82 82),Z2349,Z2349⟩,⟨Z3200,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3200,Z3200⟩⟩,⟨⟨Z710,(R (R Z4560 u36 36) u100 100),Z710,Z710⟩,⟨(R Z1548 u90 90),(R (R Z5470 u36 36) u100 100),(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2534 113),Z6527,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3357,(R Z7361 u122 122),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3666,(R (R Z7562 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z979,(R (R (R Z4861 u36 36) u100 100) u106 106),Z979,Z979⟩,⟨Z2004,(R (R (R Z5768 u36 36) u100 100) u106 106),Z2004,Z2004⟩,⟨Z2790,Z6789,Z2790,Z2790⟩⟩,⟨⟨(R Z271 u38 38),Z3854,(R Z7848 u122 122),(R Z271 u38 38)⟩,⟨(R Z1180 u88 88),(R Z5194 u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2161,(R (R (R Z6046 u24 24) u70 70) u88 88),Z2161,Z2161⟩,⟨(R Z2989 u60 60),(R Z7047 u82 82),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨(R u79 Z550 79),Z4296,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1465,(R Z5339 u90 90),Z1465,Z1465⟩,⟨(R u102 Z2383 102),Z6335,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3232 63),(R (R (R (R Z7214 u24 24) u82 82) u88 88) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4626,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1631 u24 24),(R Z5537 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2550 49),Z6576,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3418,(R Z7482 u122 122),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3706,(R Z7626 u122 122),(R u65 Z63 65)⟩,⟨Z1038,(R Z5059 u90 90),Z1038,Z1038⟩,⟨Z2039,(R Z5819 u106 106),Z2039,Z2039⟩,⟨(R u63 Z2826 63),Z6835,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z346 79),(R Z3994 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1287,(R Z5224 u90 90),Z1287,Z1287⟩,⟨Z2238,(R (R Z6100 u70 70) u122 122),Z2238,Z2238⟩,⟨(R u124 Z3105 124),(R (R Z7091 u24 24) u88 88),(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),(R Z4406 u90 90),(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1500,(R (R (R Z5375 u36 36) u100 100) u106 106),Z1500,Z1500⟩,⟨Z2454,(R (R Z6372 u24 24) u88 88),Z2454,Z2454⟩,⟨(R u127 Z3257 127),(R (R Z7247 u82 82) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4710,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1736 u36 36),(R Z5573 u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2633 113),Z6655,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3500,(R (R (R Z7507 u24 24) u88 88) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z139,Z3756,(R Z7682 u92 92),Z139⟩,⟨Z1076,Z5101,Z1076,Z1076⟩,⟨Z2083,(R Z5851 u106 106),Z2083,Z2083⟩,⟨(R Z2883 u24 24),(R (R Z6910 u70 70) u82 82),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z4142,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨Z1305,Z5264,Z1305,Z1305⟩,⟨Z2317,Z6159,Z2317,Z2317⟩,⟨(R u127 Z3151 127),Z7131,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4476 u36 36) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1516,Z5412,Z1516,Z1516⟩,⟨(R u49 Z2510 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7292 u82 82) u122 122),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4777 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1817,(R (R Z5653 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u124 Z2691 124),(R Z6720 u70 70),(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3560,(R (R Z7524 u24 24) u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R (R Z7550 u24 24) u88 88),(R u1 Z12 1)⟩,⟨Z960,(R Z4822 u90 90),Z960,Z960⟩,⟨(R u102 Z1964 102),(R Z5737 u106 106),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2764,(R Z6751 u82 82),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z232 65),Z3814,(R Z7768 u122 122),(R u65 Z232 65)⟩,⟨Z1129,(R (R Z5156 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2145,Z5999,Z2145,Z2145⟩,⟨(R u113 Z2952 113),(R Z6985 u70 70),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z485 u12 12),(R Z4259 u90 90),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1393,(R (R Z5317 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2355,(R Z6219 u82 82),Z2355,Z2355⟩,⟨Z3211,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z720,(R (R Z4570 u36 36) u100 100),Z720,Z720⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5502,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),Z6540,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3375,(R (R (R Z7399 u24 24) u88 88) u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,(R (R (R Z7566 u24 24) u88 88) u122 122),(R u65 Z34 65)⟩,⟨Z986,(R (R Z4867 u36 36) u100 100),Z986,Z986⟩,⟨Z2010,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2010,Z2010⟩,⟨(R u102 Z2795 102),(R (R Z6796 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3873,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1254,(R (R Z5198 u36 36) u100 100),Z1254,Z1254⟩,⟨Z2209,(R Z6059 u70 70),Z2209,Z2209⟩,⟨(R u63 Z3031 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4310,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1479,Z5352,Z1479,Z1479⟩,⟨Z2390,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2390,Z2390⟩,⟨(R u63 Z3238 63),(R Z7222 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4646,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5545 u36 36) u90 90) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),Z6596,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3455,(R (R Z7491 u24 24) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3725,(R Z7639 u92 92),(R u1 Z91 1)⟩,⟨Z1052,(R (R Z5063 u36 36) u100 100),Z1052,Z1052⟩,⟨(R (R Z2052 u36 36) u38 38),Z5828,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u127 Z2841 127),Z6865,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z366,(R (R Z4010 u36 36) u100 100),Z366,Z366⟩,⟨Z1292,(R Z5230 u90 90),Z1292,Z1292⟩,⟨Z2243,(R (R Z6114 u24 24) u88 88),Z2243,Z2243⟩,⟨(R u124 (R (R Z3120 u92 92) u122 122) 124),Z7097,(R u124 (R (R Z3120 u92 92) u122 122) 124),(R u124 (R (R Z3120 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4419 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,(R (R Z5379 u36 36) u100 100),Z1504,Z1504⟩,⟨Z2477,(R (R Z6376 u24 24) u88 88),Z2477,Z2477⟩,⟨(R u127 Z3261 127),(R (R Z7256 u82 82) u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4753,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1765,(R Z5583 u90 90),Z1765,Z1765⟩,⟨Z2647,(R Z6672 u122 122),Z2647,Z2647⟩,⟨Z3517,(R (R (R (R Z7511 u24 24) u88 88) u92 92) u122 122),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3761,(R (R Z7687 u92 92) u122 122),(R Z162 u12 12)⟩,⟨Z1084,(R (R Z5108 u90 90) u106 106),Z1084,Z1084⟩,⟨Z2107,Z5863,Z2107,Z2107⟩,⟨Z2888,(R (R (R Z6946 u24 24) u70 70) u88 88),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z426 1),Z4158,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1313,(R (R Z5271 u36 36) u100 100),Z1313,Z1313⟩,⟨Z2327,(R Z6176 u82 82),Z2327,Z2327⟩,⟨(R u127 Z3162 127),Z7152,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z688,Z4494,Z688,Z688⟩,⟨Z1520,(R (R Z5424 u90 90) u106 106),Z1520,Z1520⟩,⟨(R u49 Z2518 49),Z6411,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3299 127),(R (R (R Z7308 u24 24) u88 88) u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4788,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1894 u38 38),(R (R Z5669 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2706 49),(R Z6724 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3581,(R (R Z7528 u24 24) u88 88),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R (R Z7554 u24 24) u88 88),(R u65 Z21 65)⟩,⟨Z966,(R Z4831 u106 106),Z966,Z966⟩,⟨(R u102 (R Z1973 u70 70) 102),Z5749,(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R Z2777 u38 38),(R Z6760 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z239 65),Z3829,Z7827,(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),(R Z5173 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2149,Z6019,Z2149,Z2149⟩,⟨(R u113 Z2958 113),(R (R Z7000 u70 70) u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z512,Z4270,Z512,Z512⟩,⟨Z1405,(R Z5329 u90 90),Z1405,Z1405⟩,⟨Z2364,(R (R Z6232 u82 82) u122 122),Z2364,Z2364⟩,⟨Z3218,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4577 u36 36) u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5522 u36 36) u90 90) u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2542 49),Z6548,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3392,(R (R Z7407 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3691,(R Z7576 u92 92),(R u1 Z38 1)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z4885 u106 106),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2019,(R (R Z5778 u36 36) u100 100),Z2019,Z2019⟩,⟨(R u102 Z2799 102),(R (R Z6800 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3879,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1273,Z5203,Z1273,Z1273⟩,⟨Z2217,(R Z6068 u70 70),Z2217,Z2217⟩,⟨(R u127 (R u124 Z3049 124) 127),(R (R Z7068 u24 24) u88 88),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨(R u76 Z604 76),(R (R Z4332 u36 36) u100 100),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1483,(R (R Z5363 u36 36) u100 100),Z1483,Z1483⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6362 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z7231 u82 82) u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4670 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2598 49),Z6611,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3465,(R (R Z7499 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3733,(R (R Z7651 u92 92) u122 122),(R u65 Z116 65)⟩,⟨Z1063,Z5069,Z1063,Z1063⟩,⟨(R u102 Z2060 102),(R Z5838 u106 106),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u127 Z2850 127),(R (R (R Z6887 u24 24) u70 70) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4026,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1297,(R (R Z5237 u36 36) u100 100),Z1297,Z1297⟩,⟨(R (R (R Z2267 u12 12) u36 36) u60 60),(R Z6124 u92 92),(R (R (R Z2267 u12 12) u36 36) u60 60),(R (R (R Z2267 u12 12) u36 36) u60 60)⟩,⟨Z3124,(R Z7111 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4430 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1508,(R Z5397 u106 106),Z1508,Z1508⟩,⟨Z2492,(R (R Z6383 u24 24) u88 88),Z2492,Z2492⟩,⟨(R u63 Z3268 63),(R (R Z7277 u82 82) u122 122),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z788 79),Z4760,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1789 u36 36),(R (R Z5613 u36 36) u100 100),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2669 u60 60),Z6695,(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3536,(R (R Z7516 u24 24) u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3765,(R Z7696 u122 122),(R (R Z167 u12 12) u36 36)⟩,⟨Z1094,(R (R Z5128 u36 36) u100 100),Z1094,Z1094⟩,⟨(R Z2131 u106 106),Z5947,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2899,(R (R (R Z6950 u24 24) u70 70) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z441 65),Z4170,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,(R (R Z5276 u36 36) u100 100),Z1350,Z1350⟩,⟨Z2338,(R Z6184 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3166 127),Z7159,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z693,(R (R Z4513 u36 36) u100 100),Z693,Z693⟩,⟨Z1534,(R (R Z5444 u36 36) u100 100),Z1534,Z1534⟩,⟨(R u113 Z2526 113),(R Z6456 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R (R Z7315 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z886,Z4796,Z886,Z886⟩,⟨(R u102 Z1900 102),Z5701,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2727 113),(R (R Z6730 u70 70) u122 122),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3589,(R (R Z7533 u24 24) u88 88),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,(R (R Z7558 u24 24) u88 88),(R u65 Z25 65)⟩,⟨Z972,Z4855,Z972,Z972⟩,⟨Z1977,(R (R Z5763 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u102 Z2782 102),(R (R Z6779 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨Z258,Z3842,(R Z7836 u122 122),Z258⟩,⟨Z1174,Z5186,Z1174,Z1174⟩,⟨Z2153,(R (R Z6035 u70 70) u82 82),Z2153,Z2153⟩,⟨Z2984,(R (R (R Z7039 u24 24) u82 82) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4286 u106 106),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1452,(R Z5334 u90 90),Z1452,Z1452⟩,⟨(R Z2372 u38 38),(R Z6292 u122 122),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R Z3226 u122 122),(R (R (R Z7210 u24 24) u82 82) u88 88),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4585 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1627 u24 24),(R Z5531 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2546 49),Z6564,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3399,Z7412,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3697,(R Z7596 u122 122),(R u1 Z42 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4897,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2028,(R (R Z5783 u36 36) u100 100),Z2028,Z2028⟩,⟨(R u63 Z2811 63),(R (R Z6804 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3885,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1282 u90 90),(R Z5208 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2229,(R Z6083 u70 70),Z2229,Z2229⟩,⟨(R u127 Z3057 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z613 76),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1495,Z5369,Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6367 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3253 127),(R (R (R Z7237 u82 82) u92 92) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4690,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1712,(R (R Z5567 u90 90) u106 106),Z1712,Z1712⟩,⟨(R u113 Z2622 113),(R Z6628 u122 122),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3493,(R (R (R Z7503 u24 24) u88 88) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3745,(R (R Z7672 u92 92) u122 122),(R u65 Z127 65)⟩,⟨Z1071,(R Z5081 u106 106),Z1071,Z1071⟩,⟨(R u102 Z2071 102),(R Z5844 u106 106),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z2871,(R (R Z6900 u70 70) u122 122),Z2871,Z2871⟩⟩,⟨⟨(R Z401 u70 70),Z4046,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨Z1301,(R (R Z5248 u36 36) u100 100),Z1301,Z1301⟩,⟨(R u124 (R u76 Z2278 76) 124),Z6143,(R u124 (R u76 Z2278 76) 124),(R u124 (R u76 Z2278 76) 124)⟩,⟨(R u63 Z3128 63),(R (R Z7117 u92 92) u122 122),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4458,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1512,Z5403,Z1512,Z1512⟩,⟨Z2502,(R (R Z6390 u24 24) u88 88),Z2502,Z2502⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7283 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4768,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1812 u100 100),(R Z5634 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u124 Z2678 124),(R (R Z6714 u70 70) u82 82),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3543,(R (R Z7520 u24 24) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3793,Z7728,(R u76 Z181 76)⟩,⟨(R Z1100 u24 24),Z5143,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2137,(R Z5963 u82 82),Z2137,Z2137⟩,⟨(R Z2909 u88 88),(R (R (R Z6955 u24 24) u70 70) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4198 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1364,(R Z5295 u106 106),Z1364,Z1364⟩,⟨Z2344,(R Z6199 u82 82),Z2344,Z2344⟩,⟨Z3194,(R Z7169 u122 122),Z3194,Z3194⟩⟩,⟨⟨Z697,Z4538,Z697,Z697⟩,⟨Z1541,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1541,Z1541⟩,⟨(R u113 Z2530 113),(R Z6483 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3325,(R Z7332 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z917,Z4808,Z917,Z917⟩,⟨(R u102 Z1951 102),(R (R Z5711 u36 36) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2738 113),(R Z6736 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,(R (R Z7539 u24 24) u88 88),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R (R Z7547 u24 24) u88 88),(R u1 Z5 1)⟩,⟨Z950,(R (R (R Z4816 u36 36) u90 90) u100 100),Z950,Z950⟩,⟨(R u102 Z1958 102),Z5731,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2750,Z6742,Z2750,Z2750⟩⟩,⟨⟨(R u1 Z201 1),Z3810,Z7759,(R u1 Z201 1)⟩,⟨(R (R Z1126 u70 70) u88 88),(R (R Z5152 u36 36) u100 100),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨Z2142,(R Z5984 u92 92),Z2142,Z2142⟩,⟨(R u49 Z2921 49),(R (R Z6978 u70 70) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z482 u12 12),Z4238,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R Z1389 u92 92),Z5307,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2351,(R Z6212 u82 82),Z2351,Z2351⟩,⟨Z3201,(R Z7195 u82 82),Z3201,Z3201⟩⟩,⟨⟨Z716,(R (R (R Z4562 u36 36) u100 100) u106 106),Z716,Z716⟩,⟨(R Z1549 u90 90),(R (R Z5472 u36 36) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2535 113),Z6535,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3359,Z7380,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3668,(R (R (R Z7563 u24 24) u88 88) u122 122),(R u65 Z30 65)⟩,⟨Z980,(R (R Z4863 u36 36) u100 100),Z980,Z980⟩,⟨Z2006,(R (R (R Z5769 u36 36) u100 100) u106 106),Z2006,Z2006⟩,⟨(R u102 Z2791 102),(R (R Z6793 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R Z272 u38 38),Z3861,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1181,Z5195,Z1181,Z1181⟩,⟨Z2189,(R (R (R Z6047 u24 24) u70 70) u88 88),Z2189,Z2189⟩,⟨Z2990,(R Z7048 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z551 79),Z4298,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,Z5341,Z1470,Z1470⟩,⟨Z2384,Z6339,Z2384,Z2384⟩,⟨(R u63 Z3234 63),(R (R Z7215 u82 82) u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4630,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1653 u88 88) u92 92),(R Z5538 u90 90),(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,⟨(R u49 Z2551 49),Z6587,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3420,Z7484,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3710,(R Z7633 u92 92),(R u65 Z65 65)⟩,⟨Z1046,Z5060,Z1046,Z1046⟩,⟨Z2040,(R Z5820 u106 106),Z2040,Z2040⟩,⟨(R u127 Z2834 127),(R Z6838 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z349,Z3998,Z349,Z349⟩,⟨Z1289,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1289,Z1289⟩,⟨Z2240,(R Z6103 u82 82),Z2240,Z2240⟩,⟨(R u124 Z3114 124),(R (R Z7092 u24 24) u88 88),(R u124 Z3114 124),(R u124 Z3114 124)⟩⟩,⟨⟨Z618,(R Z4408 u90 90),Z618,Z618⟩,⟨Z1501,(R (R Z5376 u36 36) u100 100),Z1501,Z1501⟩,⟨Z2465,(R (R Z6373 u24 24) u88 88),Z2465,Z2465⟩,⟨(R u127 Z3258 127),(R Z7251 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4718,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1737 u38 38),(R Z5577 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2634 113),Z6659,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3501,(R (R (R Z7508 u24 24) u88 88) u92 92),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z141,Z3758,(R Z7683 u92 92),Z141⟩,⟨Z1081,(R Z5103 u90 90),Z1081,Z1081⟩,⟨Z2084,Z5853,Z2084,Z2084⟩,⟨(R Z2884 u24 24),(R (R Z6913 u70 70) u82 82),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z406,Z4146,Z406,Z406⟩,⟨Z1306,Z5267,Z1306,Z1306⟩,⟨Z2318,Z6163,Z2318,Z2318⟩,⟨(R u127 Z3152 127),Z7132,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4482,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1517,Z5414,Z1517,Z1517⟩,⟨(R u49 Z2511 49),(R (R (R Z6398 u24 24) u88 88) u122 122),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R (R Z7293 u24 24) u88 88),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4780,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1871,(R Z5656 u106 106),Z1871,Z1871⟩,⟨(R Z2696 u100 100),(R Z6721 u70 70),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3561,(R (R Z7525 u24 24) u88 88),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R (R (R Z7551 u24 24) u88 88) u122 122),(R u1 Z18 1)⟩,⟨Z961,(R Z4823 u90 90),Z961,Z961⟩,⟨(R u102 Z1967 102),Z5742,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2768,(R (R Z6752 u82 82) u92 92),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z233 65),Z3817,(R Z7811 u122 122),(R u65 Z233 65)⟩,⟨Z1141,Z5167,Z1141,Z1141⟩,⟨Z2146,Z6007,Z2146,Z2146⟩,⟨(R u113 Z2953 113),(R Z6988 u70 70),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4260 u90 90),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1395,(R Z5320 u106 106),Z1395,Z1395⟩,⟨Z2358,(R Z6223 u82 82),Z2358,Z2358⟩,⟨Z3212,(R (R (R (R Z7203 u24 24) u82 82) u88 88) u92 92),Z3212,Z3212⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4572 u36 36) u100 100),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5511 u36 36) u90 90) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2539 113),Z6543,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3376,(R (R Z7400 u24 24) u88 88),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z35,Z3686,(R Z7567 u92 92),Z35⟩,⟨Z990,(R Z4876 u106 106),Z990,Z990⟩,⟨Z2013,(R (R Z5774 u36 36) u100 100),Z2013,Z2013⟩,⟨(R u102 Z2796 102),(R (R Z6797 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3874,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1259,Z5200,Z1259,Z1259⟩,⟨Z2210,(R Z6063 u70 70),Z2210,Z2210⟩,⟨(R u63 Z3036 63),Z7058,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z4329 u36 36) u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1480,(R (R Z5353 u36 36) u100 100),Z1480,Z1480⟩,⟨(R u102 Z2394 102),(R (R (R Z6355 u24 24) u88 88) u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3244 63),(R Z7223 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4650 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5546 u36 36) u90 90) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2593 u82 82) u122 122),(R Z6600 u122 122),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3456,(R (R Z7494 u24 24) u88 88),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3726,(R (R Z7642 u92 92) u122 122),(R u1 Z92 1)⟩,⟨Z1053,(R Z5066 u106 106),Z1053,Z1053⟩,⟨(R (R Z2053 u36 36) u38 38),Z5831,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u127 Z2846 127),Z6866,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4012 u36 36) u100 100),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1293,(R Z5231 u90 90),Z1293,Z1293⟩,⟨(R (R Z2263 u36 36) u60 60),(R (R Z6115 u24 24) u88 88),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7102,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4420 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1505,(R (R Z5381 u36 36) u100 100),Z1505,Z1505⟩,⟨Z2478,(R (R Z6379 u24 24) u88 88),Z2478,Z2478⟩,⟨(R u127 Z3263 127),(R Z7267 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4754 u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1786 u36 36),(R (R Z5598 u36 36) u100 100),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2654,Z6675,Z2654,Z2654⟩,⟨Z3521,(R (R Z7512 u24 24) u88 88),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3762,Z7688,(R Z164 u36 36)⟩,⟨Z1085,(R Z5111 u90 90),Z1085,Z1085⟩,⟨Z2108,Z5865,Z2108,Z2108⟩,⟨Z2891,(R (R (R (R Z6947 u24 24) u70 70) u88 88) u92 92),Z2891,Z2891⟩⟩,⟨⟨(R u65 Z434 65),(R Z4162 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R (R Z5272 u36 36) u100 100),Z1341,Z1341⟩,⟨Z2328,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2328,Z2328⟩,⟨(R u127 Z3163 127),Z7154,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z689,Z4498,Z689,Z689⟩,⟨Z1528,(R Z5430 u90 90),Z1528,Z1528⟩,⟨(R u49 Z2522 49),Z6439,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u127 Z3300 127),(R (R Z7309 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4789 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1896 u38 38),(R (R Z5671 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2707 49),(R Z6725 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3582,(R (R Z7529 u24 24) u88 88),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3642,(R (R Z7555 u24 24) u88 88),(R u65 Z22 65)⟩,⟨Z967,Z4838,Z967,Z967⟩,⟨(R u102 (R Z1974 u70 70) 102),Z5751,(R u102 (R Z1974 u70 70) 102),(R u102 (R Z1974 u70 70) 102)⟩,⟨(R Z2778 u38 38),(R (R Z6763 u82 82) u122 122),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z244 u70 70),Z3830,(R Z7829 u122 122),(R Z244 u70 70)⟩,⟨Z1167,(R Z5174 u106 106),Z1167,Z1167⟩,⟨Z2150,Z6023,Z2150,Z2150⟩,⟨(R Z2961 u122 122),(R (R Z7026 u70 70) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4274 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1418 u12 12) u60 60),(R (R (R Z5330 u36 36) u90 90) u100 100),(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨Z2367,(R (R Z6238 u24 24) u88 88),Z2367,Z2367⟩,⟨Z3223,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4578 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5525 u90 90) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2543 49),Z6551,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3393,(R (R Z7408 u24 24) u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3692,(R (R Z7577 u92 92) u122 122),(R u1 Z39 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4886 u106 106),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2024,(R (R Z5779 u36 36) u100 100),Z2024,Z2024⟩,⟨Z2801,(R (R Z6801 u24 24) u88 88),Z2801,Z2801⟩⟩,⟨⟨(R u79 Z331 79),Z3880,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1274,Z5204,Z1274,Z1274⟩,⟨Z2218,(R Z6071 u70 70),Z2218,Z2218⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z7082 u24 24) u88 88),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4374 u90 90),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1490,Z5365,Z1490,Z1490⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6363 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z7234 u82 82) u92 92),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4672 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5559 u90 90) u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2609 49),Z6615,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3488,(R (R (R Z7500 u24 24) u88 88) u122 122),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3735,(R Z7662 u92 92),(R u65 Z117 65)⟩,⟨Z1064,(R Z5074 u90 90),Z1064,Z1064⟩,⟨Z2064,(R Z5839 u106 106),Z2064,Z2064⟩,⟨(R u127 Z2852 127),(R (R Z6889 u70 70) u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z386,Z4030,Z386,Z386⟩,⟨Z1298,(R Z5240 u106 106),Z1298,Z1298⟩,⟨(R (R (R Z2268 u12 12) u36 36) u60 60),Z6131,(R (R (R Z2268 u12 12) u36 36) u60 60),(R (R (R Z2268 u12 12) u36 36) u60 60)⟩,⟨(R u63 Z3125 63),(R Z7112 u92 92),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4432 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1509,(R Z5398 u106 106),Z1509,Z1509⟩,⟨Z2493,(R (R Z6386 u24 24) u88 88),Z2493,Z2493⟩,⟨(R u63 Z3272 63),(R Z7278 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4764,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1808,(R (R Z5614 u36 36) u100 100),Z1808,Z1808⟩,⟨(R Z2670 u36 36),Z6703,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3538,(R (R Z7517 u24 24) u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3769,(R Z7717 u122 122),(R u76 Z172 76)⟩,⟨Z1095,Z5137,Z1095,Z1095⟩,⟨(R Z2133 u106 106),(R Z5955 u70 70),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2906,(R (R (R Z6951 u24 24) u70 70) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R u65 Z446 65),Z4176,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1351,Z5288,Z1351,Z1351⟩,⟨Z2339,(R (R Z6188 u82 82) u92 92),Z2339,Z2339⟩,⟨Z3175,(R Z7162 u122 122),Z3175,Z3175⟩⟩,⟨⟨Z694,(R (R Z4514 u36 36) u100 100),Z694,Z694⟩,⟨Z1535,(R (R Z5454 u36 36) u100 100),Z1535,Z1535⟩,⟨(R u113 Z2527 113),(R Z6472 u92 92),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3321,(R (R Z7317 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨Z887,(R Z4799 u90 90),Z887,Z887⟩,⟨(R u102 Z1901 102),Z5704,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2731 113),(R Z6731 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3591,(R (R Z7534 u24 24) u88 88),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3661,(R (R Z7559 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z973,Z4856,Z973,Z973⟩,⟨Z1978,(R (R Z5764 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u102 Z2787 102),Z6780,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z261,Z3847,(R Z7839 u122 122),Z261⟩,⟨(R Z1176 u88 88),Z5187,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2154,(R (R Z6036 u70 70) u82 82),Z2154,Z2154⟩,⟨(R Z2986 u60 60),(R Z7042 u82 82),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4288 u106 106),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1455,(R Z5335 u90 90),Z1455,Z1455⟩,⟨(R Z2373 u38 38),(R (R Z6294 u24 24) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3227,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3227,Z3227⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4587 u36 36) u100 100),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1628 u24 24),(R (R (R Z5532 u36 36) u90 90) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2547 49),(R Z6568 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,(R Z7423 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3699,Z7607,(R u1 Z43 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4900,(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2029,(R (R Z5785 u36 36) u100 100),Z2029,Z2029⟩,⟨(R u63 Z2814 63),(R (R (R Z6805 u24 24) u88 88) u122 122),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3886,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1283 u90 90),(R (R Z5212 u36 36) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2230,(R Z6087 u70 70),Z2230,Z2230⟩,⟨(R u127 Z3061 127),(R (R Z7088 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4390 u90 90),(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1496,Z5370,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6368 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3254 127),(R Z7241 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4692,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5568 u90 90) u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2623 113),Z6632,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3495,(R (R (R Z7504 u24 24) u88 88) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3746,(R Z7673 u92 92),(R u65 Z128 65)⟩,⟨Z1072,Z5084,Z1072,Z1072⟩,⟨(R u102 Z2072 102),(R Z5846 u106 106),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2880,(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),Z2880,Z2880⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4126,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1302,Z5254,Z1302,Z1302⟩,⟨(R u124 (R u76 Z2287 76) 124),Z6144,(R u124 (R u76 Z2287 76) 124),(R u124 (R u76 Z2287 76) 124)⟩,⟨(R u63 Z3136 63),Z7118,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4466,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1513,Z5404,Z1513,Z1513⟩,⟨Z2503,(R (R Z6391 u24 24) u88 88),Z2503,Z2503⟩,⟨(R u127 Z3292 127),(R (R Z7286 u82 82) u122 122),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4770 u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1813 u100 100),(R Z5637 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u124 Z2682 124),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3553,(R (R (R Z7521 u24 24) u88 88) u122 122),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3794,(R Z7729 u122 122),(R u76 Z184 76)⟩,⟨Z1111,Z5144,Z1111,Z1111⟩,⟨Z2138,(R Z5964 u82 82),Z2138,Z2138⟩,⟨(R Z2910 u88 88),(R (R (R Z6956 u24 24) u70 70) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u65 Z452 65),Z4210,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1366,(R Z5297 u106 106),Z1366,Z1366⟩,⟨Z2345,(R Z6200 u82 82),Z2345,Z2345⟩,⟨Z3195,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3195,Z3195⟩⟩,⟨⟨Z703,Z4549,Z703,Z703⟩,⟨Z1542,(R (R Z5467 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u113 Z2531 113),(R (R Z6492 u92 92) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3326,(R Z7340 u92 92),Z3326,Z3326⟩⟩,⟨⟨Z922,Z4809,Z922,Z922⟩,⟨(R u102 Z1952 102),(R (R Z5712 u36 36) u100 100),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2739 113),Z6737,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,(R (R Z7542 u24 24) u88 88),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R (R Z7548 u24 24) u88 88),(R u1 Z8 1)⟩,⟨Z951,(R Z4818 u90 90),Z951,Z951⟩,⟨(R u102 Z1961 102),(R Z5733 u106 106),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2753,Z6744,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z211 1),Z3811,(R Z7762 u122 122),(R u1 Z211 1)⟩,⟨(R (R Z1127 u70 70) u82 82),(R (R Z5153 u36 36) u100 100),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨Z2143,Z5991,Z2143,Z2143⟩,⟨(R u49 Z2927 49),(R (R Z6979 u70 70) u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z483 u12 12),Z4250,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1390 u92 92),Z5309,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2352,(R Z6215 u82 82),Z2352,Z2352⟩,⟨Z3202,(R Z7197 u82 82),Z3202,Z3202⟩⟩,⟨⟨(R Z718 u70 70),(R (R (R Z4564 u36 36) u100 100) u106 106),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R Z1552 u90 90),(R Z5493 u106 106),(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u113 Z2536 113),Z6536,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3372,(R Z7387 u122 122),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3670,(R (R Z7564 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z984,(R (R Z4864 u36 36) u100 100),Z984,Z984⟩,⟨Z2007,(R (R (R Z5770 u36 36) u100 100) u106 106),Z2007,Z2007⟩,⟨(R u102 Z2793 102),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R Z273 u38 38),Z3866,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1235,Z5196,Z1235,Z1235⟩,⟨Z2191,(R (R (R Z6048 u24 24) u70 70) u88 88),Z2191,Z2191⟩,⟨(R Z2991 u60 60),(R Z7049 u82 82),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u79 Z555 79),Z4300,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,(R (R Z5342 u36 36) u100 100),Z1471,Z1471⟩,⟨(R u102 Z2388 102),Z6343,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3235 63),(R Z7216 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4634,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1656 u88 88),(R (R (R Z5543 u36 36) u90 90) u100 100),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2568 113),Z6591,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3451,(R (R (R Z7489 u24 24) u88 88) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R Z7637 u92 92),(R u65 Z70 65)⟩,⟨Z1048,Z5061,Z1048,Z1048⟩,⟨Z2050,(R Z5822 u106 106),Z2050,Z2050⟩,⟨(R u127 Z2837 127),Z6857,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z353,Z4002,Z353,Z353⟩,⟨Z1290,(R (R Z5228 u90 90) u106 106),Z1290,Z1290⟩,⟨Z2241,(R Z6104 u82 82),Z2241,Z2241⟩,⟨(R u124 (R Z3118 u122 122) 124),(R (R Z7093 u24 24) u88 88),(R u124 (R Z3118 u122 122) 124),(R u124 (R Z3118 u122 122) 124)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4417 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1502,(R (R Z5377 u36 36) u100 100),Z1502,Z1502⟩,⟨Z2475,(R (R Z6374 u24 24) u88 88),Z2475,Z2475⟩,⟨(R u127 Z3259 127),(R Z7252 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4720,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1757 102),(R Z5580 u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2635 113),Z6663,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3506,(R (R (R Z7509 u24 24) u88 88) u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z147,Z3759,(R (R Z7684 u92 92) u122 122),Z147⟩,⟨Z1082,(R Z5104 u90 90),Z1082,Z1082⟩,⟨Z2099,Z5856,Z2099,Z2099⟩,⟨(R Z2885 u24 24),(R (R (R Z6932 u24 24) u70 70) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4150 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,(R (R Z5269 u36 36) u100 100),Z1307,Z1307⟩,⟨Z2319,(R Z6168 u122 122),Z2319,Z2319⟩,⟨(R u127 Z3153 127),Z7133,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z669,(R Z4486 u106 106),Z669,Z669⟩,⟨Z1518,(R Z5420 u90 90),Z1518,Z1518⟩,⟨(R u49 Z2514 49),(R (R (R Z6399 u24 24) u88 88) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 (R u124 Z3297 124) 127),Z7296,(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4781,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1892 u38 38),Z5659,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2700,(R Z6722 u70 70),Z2700,Z2700⟩,⟨Z3566,(R (R Z7526 u24 24) u88 88),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R (R Z7552 u24 24) u88 88),(R u65 Z19 65)⟩,⟨Z964,(R Z4825 u90 90),Z964,Z964⟩,⟨(R u102 Z1971 102),Z5743,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R Z2774 u38 38),(R Z6754 u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3823,Z7819,(R u65 Z237 65)⟩,⟨Z1142,Z5168,Z1142,Z1142⟩,⟨Z2147,Z6011,Z2147,Z2147⟩,⟨(R u113 Z2955 113),(R (R Z6991 u70 70) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4262,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1396,(R Z5327 u90 90),Z1396,Z1396⟩,⟨Z2360,(R Z6227 u82 82),Z2360,Z2360⟩,⟨Z3213,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3213,Z3213⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4574 u36 36) u100 100),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5514 u90 90) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2540 113),Z6544,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3378,(R (R Z7401 u24 24) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3689,(R Z7573 u92 92),(R u1 Z36 1)⟩,⟨(R Z995 u24 24),Z4882,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2015,(R (R Z5775 u36 36) u100 100),Z2015,Z2015⟩,⟨Z2797,(R (R Z6798 u24 24) u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u15 Z309 15),Z3875,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1260,(R Z5201 u106 106),Z1260,Z1260⟩,⟨Z2211,(R Z6064 u70 70),Z2211,Z2211⟩,⟨(R u63 Z3037 63),Z7062,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z4330 u36 36) u100 100),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1481,(R Z5356 u106 106),Z1481,Z1481⟩,⟨(R Z2397 u106 106),(R (R (R Z6356 u24 24) u88 88) u92 92),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3247 63),(R (R Z7226 u82 82) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4652 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2594,Z6603,Z2594,Z2594⟩,⟨Z3458,(R (R Z7496 u24 24) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3727,(R Z7646 u92 92),(R u1 Z104 1)⟩,⟨Z1057,Z5067,Z1057,Z1057⟩,⟨(R u102 Z2058 102),Z5834,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u127 Z2847 127),Z6870,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z377 u24 24),Z4018,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1295,(R Z5232 u90 90),Z1295,Z1295⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z6116 u24 24) u88 88),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u124 (R Z3122 u92 92) 124),(R Z7107 u92 92),(R u124 (R Z3122 u92 92) 124),(R u124 (R Z3122 u92 92) 124)⟩⟩,⟨⟨(R u15 Z631 15),Z4422,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1506,Z5393,Z1506,Z1506⟩,⟨Z2479,(R (R Z6380 u24 24) u88 88),Z2479,Z2479⟩,⟨(R u63 Z3266 63),(R Z7274 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z786 79),Z4757,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1787 u36 36),(R Z5601 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2660,Z6683,Z2660,Z2660⟩,⟨Z3524,(R (R Z7513 u24 24) u88 88),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3763,Z7691,(R (R Z165 u12 12) u36 36)⟩,⟨Z1086,(R Z5114 u90 90),Z1086,Z1086⟩,⟨Z2121,Z5870,Z2121,Z2121⟩,⟨Z2896,(R (R (R Z6948 u24 24) u70 70) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z437 65),(R Z4164 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1343,(R (R Z5273 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2329,(R (R (R Z6179 u24 24) u82 82) u88 88),Z2329,Z2329⟩,⟨(R u127 Z3164 127),(R Z7157 u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z690,Z4502,Z690,Z690⟩,⟨Z1529,(R (R Z5433 u36 36) u100 100),Z1529,Z1529⟩,⟨(R u49 Z2524 49),Z6443,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R (R Z7310 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z875,Z4791,Z875,Z875⟩,⟨Z1897,(R Z5692 u106 106),Z1897,Z1897⟩,⟨(R u49 Z2717 49),(R Z6727 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3585,(R (R (R Z7530 u24 24) u88 88) u122 122),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3644,(R (R (R Z7556 u24 24) u88 88) u122 122),(R u65 Z23 65)⟩,⟨Z969,(R (R Z4849 u36 36) u100 100),Z969,Z969⟩,⟨(R u102 (R Z1975 u70 70) 102),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R Z2779 u38 38),(R (R Z6765 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z249,Z3831,Z7833,Z249⟩,⟨Z1168,(R Z5177 u106 106),Z1168,Z1168⟩,⟨Z2151,(R Z6031 u70 70),Z2151,Z2151⟩,⟨Z2971,(R Z7032 u70 70),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4276 u36 36) u100 100),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R (R Z1420 u12 12) u60 60),(R Z5332 u90 90),(R (R Z1420 u12 12) u60 60),(R (R Z1420 u12 12) u60 60)⟩,⟨(R Z2369 u38 38),Z6256,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R Z3224 u122 122),(R (R (R Z7208 u24 24) u82 82) u88 88),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4579 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5528 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2544 49),Z6555,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3395,(R (R Z7409 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3694,Z7581,(R u1 Z40 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z4888 u106 106),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2025,(R (R Z5780 u36 36) u100 100),Z2025,Z2025⟩,⟨Z2806,(R (R Z6802 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z334 79),Z3881,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1277,Z5205,Z1277,Z1277⟩,⟨Z2223,(R Z6075 u70 70),Z2223,Z2223⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R (R Z7083 u24 24) u88 88) u92 92),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u76 Z609 76),(R Z4378 u90 90),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1492,(R Z5366 u106 106),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6364 u24 24) u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z7235 u82 82) u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4674,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5562 u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),Z6619,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3489,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,(R Z7665 u92 92),(R u65 Z118 65)⟩,⟨Z1069,Z5077,Z1069,Z1069⟩,⟨Z2066,(R Z5842 u106 106),Z2066,Z2066⟩,⟨Z2855,(R Z6891 u70 70),Z2855,Z2855⟩⟩,⟨⟨Z397,Z4034,Z397,Z397⟩,⟨Z1299,Z5243,Z1299,Z1299⟩,⟨(R u124 Z2274 124),Z6132,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u63 Z3126 63),(R Z7114 u92 92),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4438,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,(R Z5399 u106 106),Z1510,Z1510⟩,⟨Z2498,(R (R Z6387 u24 24) u88 88),Z2498,Z2498⟩,⟨(R u63 Z3273 63),(R Z7279 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4765,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1809,(R (R Z5616 u36 36) u100 100),Z1809,Z1809⟩,⟨(R (R Z2671 u36 36) u60 60),(R Z6712 u122 122),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3539,(R (R Z7518 u24 24) u88 88),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3773,(R Z7722 u122 122),(R u76 Z175 76)⟩,⟨Z1096,(R (R Z5138 u36 36) u100 100),Z1096,Z1096⟩,⟨(R Z2134 u106 106),Z5959,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z2907 u88 88),(R (R (R Z6952 u24 24) u70 70) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z447 65),Z4186,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1355,Z5289,Z1355,Z1355⟩,⟨Z2342,(R Z6195 u82 82),Z2342,Z2342⟩,⟨Z3177,Z7163,Z3177,Z3177⟩⟩,⟨⟨Z695,(R (R Z4515 u36 36) u100 100),Z695,Z695⟩,⟨Z1536,Z5463,Z1536,Z1536⟩,⟨(R u113 Z2528 113),(R Z6474 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3323,(R (R Z7318 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨Z888,Z4802,Z888,Z888⟩,⟨Z1911,(R (R Z5709 u36 36) u100 100),Z1911,Z1911⟩,⟨(R u113 Z2732 113),Z6733,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3596,(R (R Z7535 u24 24) u88 88),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3663,(R (R (R Z7560 u24 24) u88 88) u122 122),(R u65 Z27 65)⟩,⟨Z974,Z4858,Z974,Z974⟩,⟨Z2001,(R (R Z5765 u36 36) u100 100),Z2001,Z2001⟩,⟨Z2788,Z6785,Z2788,Z2788⟩⟩,⟨⟨(R Z269 u38 38),Z3848,(R Z7842 u122 122),(R Z269 u38 38)⟩,⟨(R Z1177 u88 88),Z5189,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2155,(R Z6040 u70 70),Z2155,Z2155⟩,⟨(R Z2987 u60 60),(R Z7043 u82 82),(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4290,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1456,(R Z5336 u90 90),Z1456,Z1456⟩,⟨(R u102 Z2376 102),(R (R Z6296 u24 24) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R Z3228 u122 122),(R (R (R Z7212 u24 24) u82 82) u88 88),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4588 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1629,(R (R Z5535 u90 90) u106 106),Z1629,Z1629⟩,⟨(R u49 Z2548 49),Z6571,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3415,(R Z7429 u92 92),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3701,Z7618,(R u1 Z44 1)⟩,⟨Z1023,Z4902,Z1023,Z1023⟩,⟨Z2030,(R (R Z5787 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u63 Z2815 63),Z6811,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3978,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1285 u90 90),(R Z5222 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2236,(R Z6091 u70 70),Z2236,Z2236⟩,⟨(R u127 Z3062 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),(R (R Z4396 u90 90) u106 106),(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨Z1497,Z5372,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6370 u24 24) u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3255 127),(R Z7243 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z758,Z4698,Z758,Z758⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5569 u90 90) u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2624 113),Z6639,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3496,(R (R (R Z7505 u24 24) u88 88) u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3747,(R (R Z7677 u92 92) u122 122),(R u65 Z129 65)⟩,⟨Z1074,(R Z5088 u90 90),Z1074,Z1074⟩,⟨Z2076,(R Z5847 u106 106),Z2076,Z2076⟩,⟨(R Z2881 u24 24),(R (R Z6906 u70 70) u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),(R Z4134 u90 90),(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨Z1303,(R (R Z5258 u36 36) u100 100),Z1303,Z1303⟩,⟨Z2295,Z6148,Z2295,Z2295⟩,⟨(R u63 Z3137 63),Z7122,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4470,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1514,Z5408,Z1514,Z1514⟩,⟨Z2504,(R (R Z6392 u24 24) u88 88),Z2504,Z2504⟩,⟨(R u127 Z3293 127),(R Z7288 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4774 u36 36) u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1814 u100 100),Z5643,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u124 Z2684 124),(R Z6718 u70 70),(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3555,(R (R Z7522 u24 24) u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3797,Z7754,(R Z190 u100 100)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z5147,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2139,(R (R Z5974 u24 24) u88 88),Z2139,Z2139⟩,⟨(R Z2911 u88 88),(R (R (R Z6957 u24 24) u70 70) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨Z455,(R (R Z4214 u36 36) u100 100),Z455,Z455⟩,⟨Z1381,Z5299,Z1381,Z1381⟩,⟨Z2347,(R Z6203 u82 82),Z2347,Z2347⟩,⟨Z3196,(R (R Z7176 u82 82) u92 92),Z3196,Z3196⟩⟩,⟨⟨Z704,Z4550,Z704,Z704⟩,⟨Z1546,(R (R Z5468 u36 36) u100 100),Z1546,Z1546⟩,⟨(R u113 Z2532 113),Z6516,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3328,Z7346,Z3328,Z3328⟩⟩,⟨⟨Z941,Z4812,Z941,Z941⟩,⟨(R u102 Z1953 102),(R (R Z5713 u36 36) u100 100),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u113 Z2743 113),Z6739,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,(R (R Z7543 u24 24) u88 88),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28224 ok28224)
