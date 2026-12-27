import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s14739 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13556768842) (lf 57349) (lf 57349)) (node (lf 1482805) (lf 8707854110164899299410) (lf 1482805) (lf 1482805)) (lf 53332555702301) (lf 3391869)) (node (node (lf 109960827576452) (lf 8117540246923703418892) (lf 109960827576452) (lf 109960827576452)) (lf 614467) (lf 15906726059) (lf 918841538850160698)) (node (node (lf 83417800140907063963435012) (lf 1098997064119549988) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 8634004080183119200394) (lf 68727329235005) (lf 786456)) (node (node (lf 778263) (lf 13288128572) (lf 778263) (lf 778263)) (lf 64327672045637) (lf 3342661) (lf 13422788680))) (node (node (node (lf 1597579) (lf 8707493781512778776584) (lf 1597579) (lf 1597579)) (lf 64325524299813) (lf 778319) (lf 109964249595928)) (node (node (lf 5167620109) (lf 7969876226739257507860) (lf 5167620109) (lf 5167620109)) (lf 125907840311429) (lf 7449731119) (lf 113262784905294)) (node (node (lf 5838921751) (lf 9003001991155533185062) (lf 5838921751) (lf 5838921751)) (lf 130306960629963) (lf 3293443) (lf 102265050841116)) (node (node (lf 417827) (lf 108864805060676) (lf 417827) (lf 417827)) (lf 118211594469526) (lf 3342675) (lf 917600))) (node (node (node (lf 13221568645) (lf 118756383326216) (lf 13221568645) (lf 13221568645)) (lf 12282380438) (lf 1990887) (lf 12080930868)) (node (node (lf 5301985295) (lf 11408850980) (lf 5301985295) (lf 5301985295)) (lf 8486430125394151096454) (lf 66528306159701) (lf 13087244384)) (node (node (lf 6107127827) (lf 97860561862706) (lf 6107127827) (lf 6107127827)) (lf 13893189830) (lf 3490077) (lf 100067235512366)) (node (node (lf 1053944579064422562) (lf 1062957271447568452) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 66526963769369) (lf 3440993) (lf 98964368785460))) (node (node (node (lf 7305658333200028598407) (lf 97865930522636) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12550750362) (lf 7852564549) (lf 107214061338670)) (node (node (lf 9731940489) (lf 13153894436) (lf 9731940489) (lf 9731940489)) (lf 119310502125705) (lf 8121147479) (lf 810727106085814288)) (node (node (lf 85837127663781805736280084) (lf 13153894456) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1089990970752647314) (lf 3326259) (lf 109963377180726)) (node (node (lf 11142328850567594852366) (lf 1062960569982451786) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 120960977551514) (lf 3441009) (lf 74773770788872)))) (node (node (node (node (lf 155659) (lf 852063) (lf 155659) (lf 155659)) (node (lf 64325255864371) (lf 9003074078436385194076) (lf 64325255864371) (lf 64325255864371)) (lf 68725718556701) (lf 3359103)) (node (node (lf 9597722763) (lf 1098955282677825548) (lf 9597722763) (lf 9597722763)) (lf 1663171) (lf 68727060930637) (lf 107214866874426)) (node (node (lf 99516339626131) (lf 1099008059235991588) (lf 99516339626131) (lf 99516339626131)) (lf 59928551710789) (lf 14020088513050675216444) (lf 900818886352863256)) (node (node (lf 1269911) (lf 852028) (lf 1269911) (lf 1269911)) (lf 102762974726248130400632900) (lf 3293511) (lf 13691191372))) (node (node (node (lf 872488965) (lf 9127100424) (lf 872488965) (lf 872488965)) (lf 93091568025198314593337364) (lf 1585320401457348640) (lf 13087014936)) (node (node (lf 112709673787525) (lf 115458653700116) (lf 112709673787525) (lf 112709673787525)) (lf 1026930679425286276) (lf 202317723713644) (lf 13087146068)) (node (node (lf 14429642887) (lf 11408998442) (lf 14429642887) (lf 14429642887)) (lf 121509793800333) (lf 3293449) (lf 119857237147676)) (node (node (lf 10773348927598900822020) (lf 118760409858116) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 48934106603545) (lf 3178841) (lf 1015920))) (node (node (node (lf 2617319431) (lf 134149546344456) (lf 2617319431) (lf 2617319431)) (lf 66524279136309) (lf 1925283) (lf 13423370312)) (node (node (lf 13892722831) (lf 97860561813540) (lf 13892722831) (lf 13892722831)) (lf 48933166964805) (lf 66528305913909) (lf 810727101253746704)) (node (node (lf 12550643867) (lf 1098976173398392882) (lf 12550643867) (lf 12550643867)) (lf 113813011087502) (lf 3178789) (lf 11677728814)) (node (node (lf 4093992997) (lf 120959567364166) (lf 4093992997) (lf 4093992997)) (lf 1777878) (lf 3539297) (lf 109959216627784))) (node (node (node (lf 9739988966106397196292) (lf 107761535320076) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8389107771) (lf 15906676933) (lf 107214061666350)) (node (node (lf 5570453523) (lf 972886377069330468) (lf 5570453523) (lf 5570453523)) (lf 118760746303624) (lf 66528306077785) (lf 79172890951696)) (node (node (lf 121506572230797) (lf 1098987168514752568) (lf 121506572230797) (lf 121506572230797)) (lf 64327403610195) (lf 3522871) (lf 12214829110)) (node (node (lf 96218677297294) (lf 129756465823826) (lf 96218677297294) (lf 96218677297294)) (lf 53332555817037) (lf 3539313) (lf 108858027065380)))) (node (node (node (node (lf 1204357) (lf 630578717038575624) (lf 1204357) (lf 1204357)) (lf 64324987412517) (lf 121510733389981) (lf 3539327)) (node (node (lf 11476787339) (lf 93468420816916) (lf 11476787339) (lf 11476787339)) (lf 55531042086981) (lf 130307833233612) (lf 109964249989192)) (node (node (lf 98966046916740) (lf 108862791794726) (lf 98966046916740) (lf 98966046916740)) (lf 59929625468997) (lf 1007727) (lf 109959216431128)) (node (node (lf 2214830105) (lf 118754235842620) (lf 2214830105) (lf 2214830105)) (lf 103367511432038939215151126) (lf 3244363) (lf 13825441870))) (node (node (node (lf 1409392645) (lf 97865662087176) (lf 1409392645) (lf 1409392645)) (lf 16376045716) (lf 942187) (lf 10940022812)) (node (node (lf 7526974222789667537028) (lf 134150351650836) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 98531217821735768226848834) (lf 8255348851) (lf 117660831187030)) (node (node (lf 48932092846101) (lf 107763548586026) (lf 48932092846101) (lf 48932092846101)) (lf 990904631520952460) (lf 3457297) (lf 10469998620)) (node (node (lf 819750800901554310) (lf 134153572876356) (lf 819750800901554310) (lf 819750800901554310)) (lf 53332287332425) (lf 3391835) (lf 8043699249423435006004))) (node (node (node (lf 10134560903) (lf 9003074032256896827400) (lf 10134560903) (lf 10134560903)) (lf 1531963) (lf 1876069) (lf 786467)) (node (node (lf 13892706439) (lf 4026990628) (lf 13892706439) (lf 13892706439)) (lf 48933166964745) (lf 112434676543674628493180980) (lf 112159850332176)) (node (node (lf 12550627467) (lf 129754318340146) (lf 12550627467) (lf 12550627467)) (lf 102157552558725185994768402) (lf 3326245) (lf 102266661453876)) (node (node (lf 7315365931) (lf 9003002008747719229510) (lf 7315365931) (lf 7315365931)) (lf 51133398278219) (lf 3342691) (lf 981897974907617358))) (node (node (node (lf 9740205143287027277828) (lf 111060070252556) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 68723570810909) (lf 6912794663) (lf 107214464319540)) (node (node (lf 14161191059) (lf 14093533220) (lf 14161191059) (lf 14161191059)) (lf 50033081278475) (lf 13872496543863466164312) (lf 12080021528)) (node (node (lf 120956816408716) (lf 852024) (lf 120956816408716) (lf 120956816408716)) (lf 51132995624981) (lf 3506491) (lf 12483264570)) (node (node (lf 32439284441139) (lf 134154915053656) (lf 32439284441139) (lf 32439284441139)) (lf 68725718605909) (lf 3342709) (lf 11409285162)))) (node (node (node (node (lf 1204359) (lf 7453115184498247565320) (lf 1204359) (lf 1204359)) (lf 31339638464533) (lf 14832730268) (lf 981891930814890000)) (node (node (lf 1155085) (lf 9932603412) (lf 1155085) (lf 1155085)) (lf 97926681115943859833552900) (lf 130307833233612) (lf 113262784577614)) (node (node (lf 3691192343) (lf 134151559610406) (lf 3691192343) (lf 3691192343)) (lf 12249124504285601103884) (lf 3162371) (lf 117655797940248)) (node (node (lf 6509830169) (lf 1098999263142838332) (lf 6509830169) (lf 6509830169)) (lf 119311441649815) (lf 3195219) (lf 983124))) (node (node (node (lf 4630683653) (lf 7305793433487435923464) (lf 4630683653) (lf 4630683653)) (lf 93696104730989123407855638) (lf 1990885) (lf 107212853477404)) (node (node (lf 918820095555379332) (lf 972858890352525332) (lf 918820095555379332) (lf 918820095555379332)) (lf 118211393167559) (lf 16443662547) (lf 119859854573658)) (node (node (lf 84628054252200188107210772) (lf 972870984980430890) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1695823) (lf 3326229) (lf 918820092333621276)) (node (node (lf 8486322024707295297670) (lf 972885278631592004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 48933972287513) (lf 3293533) (lf 98962489638964))) (node (node (node (lf 13355835527) (lf 9395535884) (lf 13355835527) (lf 13355835527)) (lf 94905178124558541550600218) (lf 7047258149) (lf 1597560)) (node (node (lf 1224996691971784716) (lf 491556) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 57729259970569) (lf 16443654324) (lf 9664692240)) (node (node (lf 33537050976269) (lf 118753161871416) (lf 33537050976269) (lf 33537050976269)) (lf 133605361377491) (lf 3391789) (lf 12080382004)) (node (node (lf 7315169293) (lf 129755928952906) (lf 7315169293) (lf 7315169293)) (lf 121510733439179) (lf 3309929) (lf 8053850196))) (node (node (node (lf 900799099506311300) (lf 120955675049996) (lf 900799099506311300) (lf 900799099506311300)) (lf 516143) (lf 13282196222757368004680) (lf 981891933365026870)) (node (node (lf 14161240211) (lf 15838576676) (lf 14161240211) (lf 14161240211)) (lf 120410416455883) (lf 8389615675) (lf 13690830872)) (node (node (lf 270351) (lf 1098999263142838328) (lf 270351) (lf 270351)) (lf 51133264076821) (lf 3178821) (lf 117661166649416)) (node (node (lf 100617462112403) (lf 15838576744) (lf 100617462112403) (lf 100617462112403)) (lf 53332555767885) (lf 3449251) (lf 778300))))) (node (node (node (node (node (lf 155653) (lf 14093639762) (lf 155653) (lf 155653)) (node (lf 33538930286643) (lf 9003002015344788996178) (lf 33538930286643) (lf 33538930286643)) (lf 68725987057693) (lf 3416479)) (node (node (lf 1138699) (lf 972854492306014220) (lf 1138699) (lf 1138699)) (lf 680003) (lf 15772246187) (lf 927848738104918074)) (node (node (lf 83418980732527781374738436) (lf 1062970465587003428) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8634058123378647646346) (lf 68726792364093) (lf 917528)) (node (node (lf 516111) (lf 14093533244) (lf 516111) (lf 516111)) (lf 51132995510293) (lf 3162439) (lf 13690896460))) (node (node (node (lf 1597587) (lf 81372987424776) (lf 1597587) (lf 1597587)) (lf 64325524299797) (lf 1585320401457348696) (lf 112161125400600)) (node (node (lf 86321394720907) (lf 8117450179329202356244) (lf 86321394720907) (lf 86321394720907)) (lf 1026932878649893058) (lf 62129856946281) (lf 117660831105108)) (node (node (lf 12282159251) (lf 882798990016839722) (lf 12282159251) (lf 12282159251)) (lf 121509793849485) (lf 3326211) (lf 109961632350236)) (node (node (lf 1368227) (lf 111063828348996) (lf 1368227) (lf 1368227)) (lf 1777753) (lf 3424597) (lf 983136))) (node (node (node (lf 10000375941) (lf 120955406614536) (lf 10000375941) (lf 10000375941)) (lf 12282282134) (lf 1892547) (lf 13087703092)) (node (node (lf 9731956875) (lf 972870983906312228) (lf 9731956875) (lf 9731956875)) (lf 8486466154191170060422) (lf 68727597867093) (lf 13087244400)) (node (node (lf 6107389979) (lf 11945836594) (lf 6107389979) (lf 6107389979)) (lf 113813011087502) (lf 3522845) (lf 102266258800686)) (node (node (lf 1053937981793255562) (lf 9003074065242245660740) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 66526426767385) (lf 3473761) (lf 918844280784126024))) (node (node (node (lf 1122313) (lf 9395699724) (lf 1122313) (lf 1122313)) (lf 4094124085) (lf 7852564517) (lf 963877534318641198)) (node (node (lf 79724123619464) (lf 107759119400996) (lf 79724123619464) (lf 79724123619464)) (lf 119310502109321) (lf 8121147447) (lf 819734302656217104)) (node (node (lf 85837127663781805736280076) (lf 972885277557686328) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 8929206034056095482002) (lf 3375413) (lf 12214599734)) (node (node (lf 11745452199) (lf 9003074068540780544074) (lf 11745452199) (lf 11745452199)) (lf 120410617757850) (lf 3457393) (lf 9396019212)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15838576703) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538661834789) (lf 1099008059235991656) (lf 33538661834789) (lf 33538661834789)) (lf 68725718491165) (lf 3383707)) (node (node (lf 10403029131) (lf 9003074034455920082956) (lf 10403029131) (lf 10403029131)) (lf 1728707) (lf 8389533805) (lf 102265521143866)) (node (node (lf 99516339626117) (lf 11140530214) (lf 99516339626117) (lf 99516339626117)) (lf 42336231399437) (lf 14020088513050138345532) (lf 98962489376792)) (node (node (lf 1269903) (lf 15838576700) (lf 1269903) (lf 1269903)) (lf 102762974726248130400632852) (lf 3342663) (lf 13691224140))) (node (node (node (lf 1409359877) (lf 74773770305544) (lf 1409359877) (lf 1409359877)) (lf 134702322573461) (lf 1585320401457315872) (lf 13087146008)) (node (node (lf 112710479126669) (lf 120956211920916) (lf 112710479126669) (lf 112710479126669)) (lf 1026932878448541828) (lf 202317723713640) (lf 13087211604)) (node (node (lf 14429905047) (lf 972870983906459690) (lf 14429905047) (lf 14429905047)) (lf 130305886822541) (lf 3326217) (lf 10469769244)) (node (node (lf 10847144907794593103878) (lf 120959433146436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 66526963769431) (lf 3211609) (lf 1015928))) (node (node (node (lf 4764803079) (lf 972852293282758664) (lf 4764803079) (lf 4764803079)) (lf 66524279136281) (lf 1990851) (lf 13825761358)) (node (node (lf 11745222795) (lf 11945787428) (lf 11745222795) (lf 11745222795)) (lf 57729259987013) (lf 68727329169461) (lf 85771570872336)) (node (node (lf 14698127515) (lf 107764085456946) (lf 14698127515) (lf 14698127515)) (lf 1728595) (lf 3195173) (lf 11677859886)) (node (node (lf 2885984269) (lf 13288407110) (lf 2885984269) (lf 2885984269)) (lf 14564376776) (lf 3162467) (lf 981896874993287244))) (node (node (node (lf 9740205138888510980100) (lf 9002893890470824935436) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 68723570860061) (lf 16443547845) (lf 837768497676632116)) (node (node (lf 10134659219) (lf 108858631045156) (lf 10134659219) (lf 10134659219)) (lf 118760746287240) (lf 66528306077753) (lf 79173159387152)) (node (node (lf 121506572181645) (lf 13556596792) (lf 121506572181645) (lf 121506572181645)) (lf 48933972369429) (lf 3211577) (lf 12483035194)) (node (node (lf 1433745) (lf 134154512400466) (lf 1433745) (lf 1433745)) (lf 68725987057755) (lf 3178869) (lf 778276)))) (node (node (node (node (lf 1335429) (lf 6272523563778688778248) (lf 1335429) (lf 1335429)) (lf 64324987412501) (lf 14832845004) (lf 9663963152)) (node (node (lf 11476885643) (lf 97866467393556) (lf 11476885643) (lf 11476885643)) (lf 46734412128261) (lf 15906717924) (lf 112163272949836)) (node (node (lf 810733704834072708) (lf 118758396592166) (lf 810733704834072708) (lf 810733704834072708)) (lf 51132458639373) (lf 974959) (lf 6443139096)) (node (node (lf 2214830097) (lf 1062968266563715132) (lf 2214830097) (lf 2214830097)) (lf 103367511432038939215052822) (lf 3391821) (lf 14630469716))) (node (node (node (lf 2483134469) (lf 9127264264) (lf 2483134469) (lf 2483134469)) (lf 1499191) (lf 106994141370981130044981282) (lf 878297595318222876)) (node (node (lf 918813498284261508) (lf 7969939277134040809492) (lf 918813498284261508) (lf 918813498284261508)) (lf 98530627489893313900199942) (lf 7852679251) (lf 117660831318102)) (node (node (lf 31338296188937) (lf 111062083518506) (lf 31338296188937) (lf 31338296188937)) (lf 1062962225558880396) (lf 3522833) (lf 810733700471226396)) (node (node (lf 1035927981531652258) (lf 7969939303522319876164) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 66526963769429) (lf 3490139) (lf 918833286473154612))) (node (node (node (lf 11208302727) (lf 81373255860236) (lf 11208302727) (lf 11208302727)) (lf 33539064487979) (lf 7315726437) (lf 1335392)) (node (node (lf 13892968591) (lf 458788) (lf 13892968591) (lf 13892968591)) (lf 57729259986953) (lf 112434676557187076642734132) (lf 9664364560)) (node (node (lf 14698111115) (lf 134152364916786) (lf 14698111115) (lf 14698111115)) (lf 102158438002440724053245970) (lf 3162407) (lf 109963242962996)) (node (node (lf 7315218445) (lf 1062958370959196230) (lf 7315218445) (lf 7315218445)) (lf 67626072694859) (lf 3178857) (lf 113257214640206))) (node (node (node (lf 110510650499207) (lf 9002920912068589207564) (lf 110510650499207) (lf 110510650499207)) (lf 8389107741) (lf 15503777959) (lf 878304194132918326)) (node (node (lf 12013723795) (lf 14496235556) (lf 12013723795) (lf 12013723795)) (lf 99740291233317385855918146) (lf 13872496543863466164280) (lf 12214255640)) (node (node (lf 120956816359564) (lf 15838576696) (lf 120956816359564) (lf 120956816359564)) (lf 64327135158341) (lf 3522875) (lf 112163608428616)) (node (node (lf 92487031301390908245950482) (lf 14764802140) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 51133398294557) (lf 3252619) (lf 11946156082)))) (node (node (node (node (lf 1597575) (lf 76974940848136) (lf 1597575) (lf 1597575)) (lf 64325255864357) (lf 794719) (lf 107212048400400)) (node (node (lf 42333143932939) (lf 1098959680723976212) (lf 42333143932939) (lf 42333143932939)) (lf 125907840344261) (lf 15906668748) (lf 981897981551394894)) (node (node (lf 5838675991) (lf 9002956955159259398182) (lf 5838675991) (lf 5838675991)) (lf 121509793849541) (lf 3187075) (lf 8053850136)) (node (node (lf 6509830161) (lf 129749620686908) (lf 6509830161) (lf 6509830161)) (lf 118211661586583) (lf 3227987) (lf 1015892))) (node (node (node (lf 4630814725) (lf 107761266884616) (lf 4630814725) (lf 4630814725)) (lf 93696104730988573316399126) (lf 1876163) (lf 107212853706780)) (node (node (lf 1140973579) (lf 9002983966861419020308) (lf 1140973579) (lf 1140973579)) (lf 113812943986823) (lf 16443662515) (lf 119859854671962)) (node (node (lf 1946378251) (lf 8707836073776157229098) (lf 1946378251) (lf 1946378251)) (lf 61028197556295) (lf 3424537) (lf 981870486714220572)) (node (node (lf 1400875) (lf 9002983993249698086980) (lf 1400875) (lf 1400875)) (lf 66526426865689) (lf 3318163) (lf 98964368687156))) (node (node (node (lf 11208417415) (lf 1062926485121433612) (lf 11208417415) (lf 11208417415)) (lf 102816283967642) (lf 7852630117) (lf 1335420)) (node (node (lf 1224996691971768328) (lf 118753161871396) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 57730333745161) (lf 16443539636) (lf 6715425569931664982032)) (node (node (lf 51129237020685) (lf 6979813432) (lf 51129237020685) (lf 51129237020685)) (lf 1089990970954113218) (lf 3359023) (lf 12080513076)) (node (node (lf 7315365901) (lf 134153975529546) (lf 7315365901) (lf 7315365901)) (lf 120960977617098) (lf 3342697) (lf 981902372954128470))) (node (node (node (lf 900799099506311300) (lf 9396092940) (lf 900799099506311300) (lf 900799099506311300)) (lf 1597507) (lf 7315742795) (lf 107214598307894)) (node (node (lf 14161436819) (lf 16375513124) (lf 14161436819) (lf 14161436819)) (lf 113813212455051) (lf 8255135803) (lf 13825064984)) (node (node (lf 778273) (lf 13153894460) (lf 778273) (lf 778273)) (lf 64327403610181) (lf 3195205) (lf 13422559304)) (node (node (lf 8929043885775664726162) (lf 16375513192) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 68725987057749) (lf 3187075) (lf 120952655151164))))) (node (node (node (node (node (lf 90119) (lf 14496292952) (lf 90119) (lf 90119)) (node (lf 31339638579237) (lf 1062968266563846232) (lf 31339638579237) (lf 31339638579237)) (lf 68725718556749) (lf 3506557)) (node (node (lf 5033271307) (lf 9002983962463372509196) (lf 5033271307) (lf 5033271307)) (lf 1614019) (lf 1941613) (lf 107214866645050)) (node (node (lf 83418980840614172431630340) (lf 129749620686884) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 8634058124478159274122) (lf 14020088513050675347548) (lf 983064)) (node (node (lf 778255) (lf 14496235580) (lf 778255) (lf 778255)) (lf 64327672045589) (lf 3211591) (lf 13690994764))) (node (node (node (lf 7158066364012550996100) (lf 765686706262540296) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 64324987297813) (lf 12986944728738600517664) (lf 112163272884248)) (node (node (lf 112710479093899) (lf 9002893894868871446548) (lf 112710479093899) (lf 112710479093899)) (lf 918844288368394372) (lf 1657386792662171752) (lf 119859854393428)) (node (node (lf 14429642899) (lf 11408965674) (lf 14429642899) (lf 14429642899)) (lf 130305886871693) (lf 3178761) (lf 113260167282716)) (node (node (lf 1400995) (lf 9002920942854914785348) (lf 1400995) (lf 1400995)) (lf 53332287348821) (lf 3408215) (lf 1015904))) (node (node (node (lf 13221601413) (lf 9127657480) (lf 13221601413) (lf 13221601413)) (lf 100617260679318) (lf 1990891) (lf 12483584058)) (node (node (lf 9731956871) (lf 990885382684229668) (lf 9731956871) (lf 9731956871)) (lf 8486466157489704943750) (lf 68727597867061) (lf 13087244408)) (node (node (lf 10537361555) (lf 1098976173398360114) (lf 10537361555) (lf 10537361555)) (lf 13893189774) (lf 3490079) (lf 109962840309806)) (node (node (lf 1053944578863022218) (lf 115462009143366) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 103971162662587912732344344) (lf 3490145) (lf 109957605916744))) (node (node (node (lf 40133852209159) (lf 1098955282677432332) (lf 40133852209159) (lf 40133852209159)) (lf 68723570860085) (lf 6778560549) (lf 981891932828155950)) (node (node (lf 1204243) (lf 1062957271447273508) (lf 1204243) (lf 1204243)) (lf 118760746303684) (lf 66528440393833) (lf 837748701165731856)) (node (node (lf 86322065875085) (lf 1098986069003108408) (lf 86322065875085) (lf 86322065875085)) (lf 51133264076883) (lf 3359031) (lf 12214730806)) (node (node (lf 11745452175) (lf 120960372670546) (lf 11745452175) (lf 11745452175)) (lf 1810525) (lf 3482023) (lf 9932890132)))) (node (node (node (node (lf 1106053) (lf 15838576735) (lf 1106053) (lf 1106053)) (lf 64325524299827) (lf 105180088500219139439820828) (lf 3441023)) (node (node (lf 11476770955) (lf 9932406804) (lf 11476770955) (lf 11476770955)) (lf 1613893) (lf 7584194637) (lf 107214866972730)) (node (node (lf 85771907383428) (lf 11140562982) (lf 85771907383428) (lf 85771907383428)) (lf 59929625469003) (lf 14020088509751603462204) (lf 109956800512024)) (node (node (lf 1237135) (lf 16375513148) (lf 1237135) (lf 1237135)) (lf 1761367) (lf 3162443) (lf 119860592590926))) (node (node (node (lf 2483101701) (lf 1062924286098178056) (lf 2483101701) (lf 2483101701)) (lf 16376045746) (lf 942181) (lf 13087211544)) (node (node (lf 112710479093893) (lf 9932963860) (lf 112710479093893) (lf 112710479093893)) (lf 1630279) (lf 202317723697256) (lf 13087244372)) (node (node (lf 31337759285257) (lf 990885382684377130) (lf 31337759285257) (lf 31337759285257)) (lf 130306960629901) (lf 3375377) (lf 10469900316)) (node (node (lf 10847144912192639614982) (lf 13154189380) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 66526426882121) (lf 3277145) (lf 900818887963639860))) (node (node (node (lf 4765048839) (lf 8707836055084459556872) (lf 4765048839) (lf 4765048839)) (lf 66524279119897) (lf 1990819) (lf 1597524)) (node (node (lf 13892706443) (lf 97863514603556) (lf 13892706443) (lf 13892706443)) (lf 40136939708425) (lf 112434676557187077582258228) (lf 98965710602256)) (node (node (lf 12550627475) (lf 115460666966066) (lf 12550627475) (lf 12550627475)) (lf 50033618231379) (lf 3260709) (lf 11677925422)) (node (node (lf 7315218469) (lf 129755660517446) (lf 7315218469) (lf 7315218469)) (lf 1777864) (lf 3260771) (lf 112156629172300))) (node (node (node (lf 9740205143286557491204) (lf 108861046964236) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 4094074909) (lf 7047274567) (lf 107214463991860)) (node (node (lf 10403094675) (lf 13556596772) (lf 10403094675) (lf 10403094675)) (lf 50033081294923) (lf 66528305946681) (lf 10469212184)) (node (node (lf 86321998758028) (lf 14496235576) (lf 86321998758028) (lf 86321998758028)) (lf 51132995625029) (lf 3359035) (lf 12483166266)) (node (node (lf 1425552) (lf 14496366680) (lf 1425552) (lf 1425552)) (lf 53332555816989) (lf 3277173) (lf 6980100132)))) (node (node (node (node (lf 1597573) (lf 630578718649188360) (lf 1597573) (lf 1597573)) (lf 33538930286629) (lf 14832844956) (lf 10939924496)) (node (node (lf 13624369291) (lf 9932570644) (lf 13624369291) (lf 13624369291)) (lf 97926681079912863791333380) (lf 130307833233612) (lf 112163273048140)) (node (node (lf 98966516703364) (lf 11140923430) (lf 98966516703364) (lf 98966516703364)) (lf 59928551661581) (lf 909407) (lf 8053751832)) (node (node (lf 6509830173) (lf 1098997064119550012) (lf 6509830173) (lf 6509830173)) (lf 119311441748167) (lf 3359055) (lf 786516))) (node (node (node (lf 4630618117) (lf 9127297032) (lf 4630618117) (lf 4630618117)) (lf 31339772796967) (lf 1892581) (lf 878301993364799516)) (node (node (lf 918820095555379338) (lf 8117513229723985657876) (lf 918820095555379338) (lf 918820095555379338)) (lf 98531217785703672605851654) (lf 7852679219) (lf 117660831416406)) (node (node (lf 48932092846089) (lf 118758665027626) (lf 48932092846089) (lf 48932092846089)) (lf 1062970472097464460) (lf 3277077) (lf 918820091528314908)) (node (node (lf 1035923583015338118) (lf 8117513256112264724548) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 53332287332377) (lf 3244381) (lf 927840484922605620))) (node (node (node (lf 13355786375) (lf 76969572335628) (lf 13355786375) (lf 13355786375)) (lf 94905178124558541550665770) (lf 7852597349) (lf 1335408)) (node (node (lf 1187857) (lf 134148203675684) (lf 1187857) (lf 1187857)) (lf 57730333745221) (lf 16443654372) (lf 9664462864)) (node (node (lf 14698373275) (lf 9003001997752602951730) (lf 14698373275) (lf 14698373275)) (lf 102158438020455122562727954) (lf 3211559) (lf 112162266251316)) (node (node (lf 4093943821) (lf 115462277578826) (lf 4093943821) (lf 4093943821)) (lf 50033349713947) (lf 3211625) (lf 119853210615892))) (node (node (node (lf 110510650499205) (lf 115458116829196) (lf 110510650499205) (lf 110510650499205)) (lf 516155) (lf 66528037642313) (lf 107214598209590)) (node (node (lf 14161207443) (lf 14764703780) (lf 14161207443) (lf 14161207443)) (lf 99740291179273090748661770) (lf 13872496543863466033208) (lf 12482723864)) (node (node (lf 270363) (lf 16375513144) (lf 270363) (lf 270363)) (lf 46734814781461) (lf 3350935) (lf 113263120072776)) (node (node (lf 92487031319405306755432466) (lf 129757136912476) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 51133398229021) (lf 3375481) (lf 778296)))) (node (node (node (node (lf 1204363) (lf 8117197971152999383048) (lf 1204363) (lf 1204363)) (lf 64325255864341) (lf 778331) (lf 1335320)) (node (node (lf 1946296333) (lf 107762072190996) (lf 1946296333) (lf 1946296333)) (lf 112713432342661) (lf 7584211023) (lf 113262784675918)) (node (node (lf 3691175955) (lf 972868785957175334) (lf 3691175955) (lf 3691175955)) (lf 130305886871749) (lf 3219847) (lf 95667980976156)) (node (node (lf 303139) (lf 134148204068924) (lf 303139) (lf 303139)) (lf 118761685926038) (lf 3277139) (lf 14362083414))) (node (node (node (lf 9463472261) (lf 108860778528776) (lf 9463472261) (lf 9463472261)) (lf 100617327796375) (lf 1876131) (lf 11678277678)) (node (node (lf 3154255887) (lf 9003001981259928535060) (lf 3154255887) (lf 3154255887)) (lf 118210990497927) (lf 16309182643) (lf 13087146080)) (node (node (lf 3959660571) (lf 8707854088174666743850) (lf 3959660571) (lf 3959660571)) (lf 12322920488879339945998) (lf 3391773) (lf 85768350105628)) (node (node (lf 3959808043) (lf 8707854102468317904964) (lf 3959808043) (lf 3959808043)) (lf 66526963769417) (lf 3375457) (lf 981883681256456244))) (node (node (node (lf 13355901063) (lf 91268860657676) (lf 13355901063) (lf 13355901063)) (lf 12550815914) (lf 7315693637) (lf 1597564)) (node (node (lf 9731956877) (lf 120952453562404) (lf 9731956877) (lf 9731956877)) (lf 119310502125765) (lf 8121147507) (lf 810727103401459728)) (node (node (lf 51131384569877) (lf 134148203708472) (lf 51131384569877) (lf 51131384569877)) (lf 981902380672499858) (lf 3162419) (lf 12080578612)) (node (node (lf 1351139264657915916) (lf 9002983996548232970314) (lf 1351139264657915916) (lf 1351139264657915916)) (lf 990912328639266970) (lf 3285391) (lf 117655798022230))) (node (node (node (lf 109960357789828) (lf 129751768203276) (lf 109960357789828) (lf 109960357789828)) (lf 565315) (lf 7181262891) (lf 107214598438966)) (node (node (lf 1220629) (lf 118754235842596) (lf 1220629) (lf 1220629)) (lf 129207314784459) (lf 68727329366109) (lf 688152)) (node (node (lf 221207) (lf 1062957271447273532) (lf 221207) (lf 221207)) (lf 48933972254741) (lf 3260741) (lf 13422690376)) (node (node (lf 8929061900174174208146) (lf 134156257230956) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 53332555767837) (lf 3219847) (lf 13154115652))))) (node (node (node (node (node (lf 155655) (lf 14764728412) (lf 155655) (lf 155655)) (node (lf 31339638579221) (lf 9003074076237361938520) (lf 31339638579221) (lf 31339638579221)) (lf 51132995575837) (lf 3539325)) (node (node (lf 5033517067) (lf 1062926485121990668) (lf 5033517067) (lf 5033517067)) (lf 1630403) (lf 7584194667) (lf 107214866743354)) (node (node (lf 83418980840616371454885892) (lf 134148204068900) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 1679437) (lf 14020088513050675347516) (lf 1015832)) (node (node (lf 86441664369572614215221262) (lf 14764703804) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 64327135043605) (lf 3227975) (lf 13691125836))) (node (node (node (lf 1089541) (lf 74770817515528) (lf 1089541) (lf 1089541)) (lf 93091568025198314593337380) (lf 12986944728738600517664) (lf 13086916632)) (node (node (lf 86321394720901) (lf 111060607123476) (lf 86321394720901) (lf 86321394720901)) (lf 8412634141899923931268) (lf 1657386792662171752) (lf 13087014996)) (node (node (lf 12282159239) (lf 1098971775351849002) (lf 12282159239) (lf 12282159239)) (lf 130306960629957) (lf 3211529) (lf 10469670940)) (node (node (lf 1466531) (lf 115461874925636) (lf 1466531) (lf 1466531)) (lf 66526426882133) (lf 3424599) (lf 983152))) (node (node (node (lf 13221666949) (lf 129751499767816) (lf 13221666949) (lf 13221666949)) (lf 31339772813337) (lf 1925315) (lf 13087752250)) (node (node (lf 11745239183) (lf 97860293378084) (lf 11745239183) (lf 11745239183)) (lf 1646665) (lf 66528306045013) (lf 9663873040)) (node (node (lf 10537361547) (lf 11945869362) (lf 10537361547) (lf 10537361547)) (lf 13893157006) (lf 3522847) (lf 11677630510)) (node (node (lf 8633913991695749628042) (lf 118760544075846) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 14564376776) (lf 3514795) (lf 109959216529480))) (node (node (node (lf 40133852274697) (lf 9395732492) (lf 40133852274697) (lf 40133852274697)) (lf 4094124061) (lf 16443613413) (lf 107214061436974)) (node (node (lf 5570207763) (lf 13288128548) (lf 5570207763) (lf 5570207763)) (lf 110514207752328) (lf 66528440295481) (lf 927820694518611984)) (node (node (lf 121506572230805) (lf 13288128568) (lf 121506572230805) (lf 121506572230805)) (lf 48933972369477) (lf 3424567) (lf 12214796342)) (node (node (lf 11745419407) (lf 14093713490) (lf 11745419407) (lf 11745419407)) (lf 53332555817045) (lf 3506545) (lf 6375800868)))) (node (node (node (node (lf 1138821) (lf 16375513183) (lf 1138821) (lf 1138821)) (lf 29140480991253) (lf 105181121517887267174711324) (lf 3506559)) (node (node (lf 13624254603) (lf 91269397528596) (lf 13624254603) (lf 13624254603)) (lf 46734412161093) (lf 8389501005) (lf 109964249792584)) (node (node (lf 98966516703378) (lf 107763280150566) (lf 98966516703378) (lf 98966516703378)) (lf 59928551710733) (lf 1007735) (lf 109957605818392)) (node (node (lf 10335993998) (lf 1098993765584617532) (lf 10335993998) (lf 10335993998)) (lf 48934106587207) (lf 3195211) (lf 13825409102))) (node (node (node (lf 4630585349) (lf 765686707470549000) (lf 4630585349) (lf 4630585349)) (lf 134152566751380) (lf 942183) (lf 13087244312)) (node (node (lf 702640716170477700) (lf 129752305074196) (lf 702640716170477700) (lf 702640716170477700)) (lf 56630687948871) (lf 1990771) (lf 981902379597906006)) (node (node (lf 48929945329673) (lf 1062942977796046890) (lf 48929945329673) (lf 48929945329673)) (lf 1062970472097464516) (lf 3440913) (lf 10469965852)) (node (node (lf 127005875364007) (lf 129755526299716) (lf 127005875364007) (lf 127005875364007)) (lf 66526426882073) (lf 3359067) (lf 918833285667848244))) (node (node (node (lf 9597689991) (lf 1062924286098735112) (lf 9597689991) (lf 9597689991)) (lf 1405189058262892568) (lf 8929278100447367282850) (lf 14631329882)) (node (node (lf 11745222791) (lf 1098976173398310948) (lf 11745222791) (lf 11745222791)) (lf 57730333745223) (lf 112434528969722038816768052) (lf 109960827043856)) (node (node (lf 14698111123) (lf 11946229810) (lf 14698111123) (lf 14698111123)) (lf 102158438020456222141603906) (lf 3309861) (lf 100067638165556)) (node (node (lf 4093992973) (lf 134153707094086) (lf 4093992973) (lf 4093992973)) (lf 1794139) (lf 3309923) (lf 981896875395989580))) (node (node (node (lf 9740205143287027277830) (lf 891789699013197836) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 8389107765) (lf 7047274535) (lf 98966986260532)) (node (node (lf 12013707411) (lf 972888576092618788) (lf 12013707411) (lf 12013707411)) (lf 58829979639883) (lf 66527500640313) (lf 11677319192)) (node (node (lf 120956816408724) (lf 14764703800) (lf 120956816408724) (lf 120956816408724)) (lf 64327672045651) (lf 3440955) (lf 12483231802)) (node (node (lf 1466419) (lf 129756868477016) (lf 1466419) (lf 1466419)) (lf 51133398294605) (lf 3309941) (lf 891806191083634730)))) (node (node (node (node (lf 1138823) (lf 7305541231908302716936) (lf 1138823) (lf 1138823)) (lf 64325524332597) (lf 121510666272924) (lf 107212048072720)) (node (node (lf 13624500363) (lf 1098959680723943444) (lf 13624500363) (lf 13624500363)) (lf 97926681115941660810297348) (lf 15906717900) (lf 112163273277516)) (node (node (lf 1237015) (lf 129753513033766) (lf 1237015) (lf 1237015)) (lf 59929625468941) (lf 14093861976347205419070) (lf 117654187327512)) (node (node (lf 2214797329) (lf 1062970465587003452) (lf 2214797329) (lf 2214797329)) (lf 119311441748119) (lf 3162451) (lf 917588))) (node (node (node (lf 2483200005) (lf 1062924286098374664) (lf 2483200005) (lf 2483200005)) (lf 93696104730989123407855654) (lf 1925349) (lf 107212853379100)) (node (node (lf 918820095354028164) (lf 9002956945263654748180) (lf 918820095354028164) (lf 918820095354028164)) (lf 98531217821732469624815622) (lf 7718199347) (lf 119859854442586)) (node (node (lf 84628054144109948558278664) (lf 129753781469226) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 1062970472097415308) (lf 3293461) (lf 8043699236229295472668)) (node (node (lf 1035927981061849222) (lf 9002956971651933814852) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 66526426865737) (lf 3277149) (lf 981883680853753908))) (node (node (node (lf 11208351879) (lf 76969840771084) (lf 11208351879) (lf 11208351879)) (lf 94905178124558541550665754) (lf 7047258181) (lf 1335416)) (node (node (lf 1224988445433233416) (lf 108856349261860) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 48933166948361) (lf 134706416615604) (lf 9664659472)) (node (node (lf 1286173) (lf 491576) (lf 1286173) (lf 1286173)) (lf 102158438020456222074355730) (lf 3309863) (lf 12080283700)) (node (node (lf 7315365925) (lf 120959835799626) (lf 7315365925) (lf 7315365925)) (lf 104576584825608357357961242) (lf 3260777) (lf 119854821228628))) (node (node (node (lf 79174032212100) (lf 118756651761676) (lf 79174032212100) (lf 79174032212100)) (lf 516151) (lf 13282160193960349040712) (lf 963877534855512118)) (node (node (lf 12013756563) (lf 852004) (lf 12013756563) (lf 12013756563)) (lf 99740291233316286277107722) (lf 8389615707) (lf 13422362648)) (node (node (lf 270359) (lf 1098997064119550008) (lf 270359) (lf 270359)) (lf 64327135158293) (lf 3547567) (lf 13422461000)) (node (node (lf 102816619602099) (lf 134155183489116) (lf 102816619602099) (lf 102816619602099)) (lf 68725718605853) (lf 3424633) (lf 108858027065404)))) (node (node (node (node (lf 1335435) (lf 630578721601978376) (lf 1335435) (lf 1335435)) (lf 33538661720085) (lf 778327) (lf 107214597963800)) (node (node (lf 5167521805) (lf 7748515297854340235284) (lf 5167521805) (lf 5167521805)) (lf 125907571875973) (lf 7584210991) (lf 113262784806990)) (node (node (lf 5838659603) (lf 8707836071577133973542) (lf 5838659603) (lf 5838659603)) (lf 112713566560397) (lf 3285391) (lf 98966515908636)) (node (node (lf 319523) (lf 1099008059235991612) (lf 319523) (lf 319523)) (lf 118761685827734) (lf 3293523) (lf 14630518874))) (node (node (node (lf 10000343173) (lf 115457848393736) (lf 10000343173) (lf 10000343173)) (lf 12282380454) (lf 1925351) (lf 13087653934)) (node (node (lf 5301739535) (lf 11140382756) (lf 5301739535) (lf 5301739535)) (lf 7896134315035445444742) (lf 2007157) (lf 13087211616)) (node (node (lf 6107144219) (lf 9003001993354556440618) (lf 6107144219) (lf 6107144219)) (lf 12322920488879339913230) (lf 3473693) (lf 981870487116922908)) (node (node (lf 837765199679471754) (lf 9003002007648207601732) (lf 837765199679471754) (lf 837765199679471754)) (lf 53332287234073) (lf 3408225) (lf 981883683135504436))) (node (node (node (lf 13356032135) (lf 93467883945996) (lf 13356032135) (lf 13356032135)) (lf 12550815898) (lf 7315693605) (lf 878301994572759086)) (node (node (lf 9731956873) (lf 134148203708452) (lf 9731956873) (lf 9731956873)) (lf 110514274869385) (lf 8121147495) (lf 810727104206766096)) (node (node (lf 51131384569869) (lf 891820483057057848) (lf 51131384569869) (lf 51131384569869)) (lf 1089988771729391762) (lf 3309875) (lf 12080611380)) (node (node (lf 1433647) (lf 9003002010946742485066) (lf 1433647) (lf 1433647)) (lf 120960977617050) (lf 3375473) (lf 9127583752))) (node (node (node (lf 109960827576454) (lf 134149814779916) (lf 109960827576454) (lf 109960827576454)) (lf 581699) (lf 15906726091) (lf 107214598537270)) (node (node (lf 46731190542357) (lf 1062968266563715108) (lf 46731190542357) (lf 46731190542357)) (lf 8043708269824413548682) (lf 68727329366077) (lf 14362001432)) (node (node (lf 221199) (lf 1098986069003108412) (lf 221199) (lf 221199)) (lf 64327403610133) (lf 3293509) (lf 13422755912)) (node (node (lf 8929061901273685835922) (lf 9002984000946279481426) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 68725987057741) (lf 3375485) (lf 13288333382))))))
set_option maxRecDepth 524288 in
private def p14739 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5fc12c48cf8a8a01ea450c4290c2317142f3452d8b2a14b229fc49b0a7d147e28f857c8c1f1094306c50b0c1717b42df46098b9a16f22f4c19b013e233c2144545809e01440c745218a421512299c0d9095214cc2f44603807a02bc300c01700ed17f623088a08bf7100c21245f98ae617222f9c0fb097a07f22f2c043144105de27081768b8f00ac521445b88b6289a18bc317146d0f5e20e83d68b7700bc52745b384fa29022bbc19d14650ac60d28a1083c309e40f0427f84fe0ac215bc27f056d06b60cf81ac8357067c0d542f585020bd211dc277047508de13b823684ab09d412a41a9833a06a20fac1a103e90a5613e8294853309f414c435385060d4a159c27f05650ad613f82b4869f0a0c1a7435785060d5a1a8c28306a10cf6210833c8a4715dc29145738aee15ca2b4c5770ad114ce2bb8532830f171c0c345418b8e15022bac5c70b65002e2ba800a8aa315d42a8452b8aea14aa2b0c5750ac114862dd85208b7316ec2dc459f8b76167a2f1c5e50bc5168e2fc85a28b4f17e42d345ed8c0618022c9c6030b25156630185588b9b182c2e645958c1616522b6c60b0ad9159630585648bbb17742f645b78bba16da2d6c5dd0b5916d62f985b48b2317cc2c845ab8bfa16aa2b5c5fd0ad5172e2fd85ca8a3317ec28c45978bf6165a28bc6110a2d174630785168b9f183428b45cd8c12145a219c5cd0865172e2e584328a8f174421945458b9e10ca0c3c545030d148e2a381868017148c00545218a42002a28cc519001529c6023858284af09d412b425984ea09621c8c41f07210e4e20f8392867f108419f42f785020bda179c28105e50d5614183548847106c2114425883610922d8c1a50b610aa614282a885570a141554a69834a29a2532c28b14c929be0cd8428941f0a245074a3b851228ea180c289060128c613f8a309433011450c41bf834a06fa0e1c1a5038507060d281c0941b0a2450642a7850a0a9a151c28505450c16144830485ff0a2417f435b85160d6a0dbc1a3036d06ce0d181b28373068c0dc41c5834a07120fdc1a703f50d8e145836286bb0a2c1ae41b1834606c2161c287058507fe0d381fe83fb069c0fe41c7834a071a162c28705890b0614382c0857f0a1c15f430385120c0a1b0c28b06c1294e0d28a52936b011c2ce49b38272170429dc5f90a75159e2fc85668e2f1c5c26748b3829205b2450c4cf052e1c5e2bf85ee8b63079404881c2819f033c0658024852f09f414b45af8886006c0da43698b5e0da41bf837b113d16be2d7837706e622822d7c8b3070e26ca1afc28b06bd16961bb89b4884f054c061818e82ef107c1eb834d0b5e16c430586030b7a16945258177072105861d983fd084e06542e481610a8715dc2a143d7828613ec1a683d68857106c21542a980820aa21d3c3bb07660e9c38b4a6d8b8217de2fc85f6884f106c0ca83fd084d29ae0298a4d807e01da439c309062a21ca4c7c8bd137e0dd4501497f84fa00e40828a4d052d0d7e25e835e9137226c4c7837512fd0d7e07d835e94d30a24241844e94cf010c04042ab808a0aaa532c0f106c1298e00a801b00ed298601f810d14bf006403b41f3834207ca52ec28b01e20d7a52dc28b06bd29662ec85298b7614a252bc03f00f929560a4817094a7120c04b81c494a313142844a4f85b2115c14b457f8b7615fa29bc5bb0a6d29362c085398aea14e238cc4730e31292e1d984269493127c13c80bd03c1291e24f8a45891612a2214c41b0851290e097837f020915762fd855c847309dc11c45278a4e15ea520c02f0529283e0a5814705fd156e305855a8a7b16fc301853c8173283c2ca40b5816a003c05c41b5834606d2180c08f06011c660d18718947f29044d78a3f13452906520830b061221f2520c9d9062a21c251fc30f061221a251ec0d3068928ee0478302862f0c5c4d7831310f90c5e188831710d128e648b831510b928de43c89f5062a26aa2e2c5c70b8928d602188df004928ce22c81a8946311c402682b6945f01ac516c54b0a4f17f42934a2b81c201da514c51b0af1289e27e838509a1289601e80e10165288e0ab8106944302bc50fc165031d287627f84d0943704ac1204a19889610e4155c3290555285e1bb80e7020d0e76095839c942b041c29ac54d022b177429a410f822a00440874081811a02ba03fc081001a01fa509c2890906025c1804a11811a078c0e148df81da03ac0c748c991be2302462c1d111890a9614282a48b13069c11588c88aaf155c2dd8588941f182c2ef458d8bf616322c1c2850555146e28d858292930cac47c48df83a223622cec28511bd147e28f859c8bab11e428ec51d0ba9161628e8584928b0a1415445558bfa155246fc46b0555154e2fd8552919f036c298c5c3093717942984125824a04a40124497893610dc24b4123824e048c012471980be06da0c1c18302fe13e412c850b09b715b430585fe89b3136c21c84d8874b0ed41d983a50e31232607784bb03f508360c481708417062c0b84209841608241064203941e23241018215119523264a3820511b1082610488df040a2522105c20b042e080c10a88ce918f052412f42098412086c464420d9422082e105820d0442231a105c8d504162512508c8d1128208444ae4a0f9286234c1058956941b011450641138086044a506c31f0555) (q (ReplayFast.packedGroup 6 0x44240cc46f009206aa40bc48103891f0e25d822b156517c607781fc8bdf120424945eb808a11a457545c7936610922d5c47b061a0f4417945a1865626d22cfc3270abf11a45384551802e02ba0f0c0c103c1133e1e285ab0af5114630884aa886708940d4435380be293a150c41b07f6130c5258a6d09e90a7e07a8a5a842711542674115818a0c12082c59f0abd0216240849480cb070c21f81b480170114020804708d611a4150829f00160194042837710fd0216032837711f601941bb81d913f9009e0a583e28017002c013806590a622bc0ec888c804f10dc2288435004e003c006808500ca041441688110426209a082c4b301ce0a0c0ce8225020a20842a8835306aa0e341e782c30606205c40c846d08f60f44219881d022a285c0ab84168aa308942d085510aed04160ec884680cb11440328104856b11b4169804b0569084e1118a1d02b217bc29b8a1680cb11440328213044608744684213886a114403284b301ce084c2f585ef0b2e14dc1a98a17071a05643bb82c305a6235a109c43508a201942598437099e084c2d08539142e056446c42138966039c1a98355071a0f3c1618303079623fc47788e9061e0b4c3e1406581ce0a0c0ce822500c9041625980e7042604140d485490a9e15342cb85370bba0d4c1aa85c7142e13441c683cf02ae0fdc20b83cb11010416109885b020a17c450e8856820b084c0738539020a04b442a470d88de2ac2109c2250446215a042c08510fd026e23682d308f102160738451004e0a0c04289090136087c4cf409b92120674428806580ca06a2042c1d911f501962a78537020a02140328776810b026c3c1400b887210d40138011001a22b4109800b1416241c0ec88888017002c50288fd03b2220a005c43708a210d4013870d120a213c4438225001616842a881a8801712cc0738027001e00341a98355071a0f3c161830313a62784025808500151c36386887a8017067425980e70506002c2d0834a8e1b076447b434b86a60b461c683ca84270e8c1a582d105860e341ce881f0e1a213c1098a0a903f222440f8213825e084a386c70d025e0764415470d84260764483421381ce12cc1a985a10a7204141008213044a07ec46642d185a221bc47581d913a50b4638682d1161d1c36386812f161f213c41581d9103d15562aa854a95df02ac24b45618aba1522036c12f00d9151e1918aee83eb07d42b08546961b03c40864b0b886e2c2622284d4960f0f441aa4b05802e02ca058c011003a02c250ec37709662872581c4b914b52c060d4858105292bfe01782970a4e01aa57ec52915e92bee23384d5088a124257cc0ef03fd2bde23384d495eb012c0364acd806e04b456644d7888a135a546ca8d0351116e568845a950b00442c1418788b22a142bb4107884203040c3409b8a92153c28c85370136041a579c59f0a9d2b8601b8219025a2b82578c017016109fe236827e95df0f6451d44cf89d20dfc2674aed88d60aaa575c32b0b052ba625c84d495cf11fc2484ae5808a160a153c32b054d2b8e0b5811295c3041429a857695bf11a419382a2856f0b4c236804b056d0aa623582a895bb00dc082853503512b6e1ca8a5c95b312dc074835295af03c40884ad588d62b4e17182a895a317742a64a8184ea13e42e6450b89f2142a305c89512ea089446943ad89c20eb4278433d81820cf2138c3eb09ee065454082710c152b3e0558170959b01b4565ca2d035103160aa83de8187030c062802493af0bb44eb40d983360362564c19b085529fe13981bd14fd2b1e0f784bf045d2b0e201879a946b119414b41f9824600940fc82408e2b12742544711811a069451a43b195861c541d88710958b04ac1d040f581f203d40c747c7877e0ed43e34ac3877a0ecc3864ac18292063a55fc14904c10bf60a582fd07c12a5654a81c2957b034c1a34abb808e044255cc08d15712a865508294957312040e14ab7831616c41304a498b9a2922545c19b15152ad601e80ae9567119c26b4ab1809206b2557c4f70a152ab61fd819915590e7e095839e955b0ed4555c4250c17182c2844183837a060a554c28b05120f72553c14902dd2a960a983e08a87150c0b14a33891628ca551c043015d2a8623c851d0af52a7e0b9820b02e2038c01f807315112a7646f81108a8b00fc2a280249537151403b4a998c16109254bc0c10376078254ac48306892a4e01f81109523070c0df8483146d2a3e0eb88f481b302fc06c4a8d8b020a5a545c49d017e14ca544c145028e0092543c14b02e129262ef84a8817b127c05e85bd0b86156c24d85e314922a1c06c433d89420cf20f0c4a103c12a1e0e984a8950b11e428e854a950702f424f85328a5b14b406c4a81880610a253fc13d09f2096253ec46b128929ee0de8258944328842544607808a0a922c0c5510b01019e03383bf01b614c4215453d81820cfa0bfc403032a0274537853d0b8605fc24d80d88a87150c3034a7983b2217a29fc1630a7e036253bc05303691836306842894eb11a41514a7382960f82527c4730585290e0c580e28a7b065429e42f985f228f2519ca3314dd290627c8a47093e06f4508c5df0ab615b450881e0830713e428581830bfe156c0f04a3782aa0f82519c5bf0b8617b42f1850b0a2212a229eca6f0a7a058a513c08f016d2886308842a9423) (ReplayFast.packedGroup 6 0x13e4262817d0ac617fc1138507020615bc0e682548207131427c81f1049205f42ff85070a12138c2fa84f308a6158c1148a1d044e00dc2b38237156208e42378181023a095c25187a106f2100c1de81030a7211da0bec5650ada05f20a9c3f107ad053e0a9814e967f00f459f4b55897220f25a9c46b1419113621e844d09a92d4623582a2829f053c012415582aa0f8a5a7c0c9068d2d360238944944b0e541ec88e9088a0d6a3edc1e303e91f46210841d083e106c3ed82b90fa1023e0478a248d5701543554b4b803204325a4c00f00ed2d1e047804301652d161928b43811e02ca5a0c39506b5216e02a885a967f023c0124aeb8112023c1a246c58842107423d82f28d570b7c03e427f8842107c13f451f8a3e19c620e841f01ce0d42159c04b056507ce25b81f28cdb11ec17b450580be11cc16044f189e21ab436284c90ce113c626d86ab098a19b226dc4c315d5096626d825882c7064c139809d02c512ae27b83f10a090ebe084810b019d0e4e08d83af072501c615c8abc80df2b242e085c30bee178c278851309550006038800100dd2ce623f830494a3294459c4b3d866a0cc459dc46912892ce63ae879909961eaa2f0c4750eb514d60d181e8875b11d424f85e10759040601b81a90a6a0402584c4671612124a59bc435087e124a03dc07b009e01541a345e18bc212aa59ac19304e6027409f4b33808e0a923cfc79f0f4a0fdc395472987fa1ca20bbc3e702ed241623289049563092c558453d894214f2538c02d0aed07d62398a70834306840fa4b3190c62494513c1cb11a50c4e18988629397004400c807c8d670c8c51341d38d661ae41a686a8803f074c00f42c98592268416789ac85930b5416489ca960324a40e588668fab0fd420087d494f3119401d8b0090bf07240ea885e914300e401d888c8953228425443a5874a1bf43cc83c10f29074e0e981cd14f1074e0e98858965f1164169804b0f950286050872690270724409472987ce1ca242ac04910a920960e788248a430134290497f81ce0dd44bf4573846215cc116490588ba115c48249c188b2117c23289c0965b23e418488ec965711bc0c34087809a067c0438520965312d42684a2f8966134249dc3b112d9074e0e988c0916b01243e548a388be114c47e47cb805a28bc0d447c9927607244c944bd897a1f2238dc45f03511c4e22c83aa8e1f012c024891087db0fb43e540b78332288200fc87d1316073c49b40138026007c05b4451891a28821dcc42b08ea11421dbc8b506e6228a1d8c3b107721c3c38983b70e35184621184ad8c2212b22b9c0ef021915a60c680e28a2f0c2c4b5425784ea138c12481f10a2e15a42b9817d847205f412b4aab89860ecc1fd8aaa964f01340d645fb878217ea2edc2bd074114e629c85da964b25c42748974964725b44f8c9f109d627b23e4c0fb06c11f160fb87c904bd01e601e807887730ec41dc83c307761f12578c00d15e1142e201850a96430e541734b1f81920d0a4d4c84113520b644f64b1d811602240c74b1b808a02ba3e4c18904811f1e0068017016d0ee63e387d907721f2258cc043016e00740864a4189f209a4556450f898a143a197c19b14810586171832e81ff03fc0b04b1781de2b8a093c241047e049c0da499f84ba267c12f42a183320a8258ac1a3034e08fa287c50f08492c4e26184f49623010c0864b0f834e0a2c25e844e960f05a405b4a51899213143cd450f8b8216fc2fb85ed09ea143c52845c783320fe41c385c6938f27b44d482cb138d2bae265875c9533131426187568a172a642854ad181561c8a566c34d13d514ae0c884030782143654c850c824304841c841978332065c36a42b780960adc295806a959721ec275887e9567206c43d82d910d1222644488e09563046411c4a5b87c20f6c0a78a5a872713841c94aaf9052238416c88f680d32b2c0344a8d88da061a14cc03b05312a1609582428a8717dc278413f827e150c5574a7180be06d2527c48b091a1e2a525c0490a4d290627182a0945701741cc82c287631f1c1d84a1d898a13d250ac1c31417003c00b807c93c706641e0842a8aa300342a849e194b201aa2d9c01d015d149e017806b0a4e16ca180c323060117862fb85e0894b178c25249c3811a02ca445c9c313c60c2c445485590aa01aa3c3c787091e1ea24e9c0170385267e04981c280cf065c03343ab84322b321d3c269148105de1d58176874b0e9c1d2490981c22ad2437c03710dd220e1b88882820f09e408347c787821f1a0bfc27302fd241e20d8a4a91df119447742fd88220bf22ddc27d0b7523be01d829491d7011418f8a2691d30f6418148d7807e11ac16f894491a301541708a56919b00ec0d442a187660a8211cc4e3047120f60a583de86b3052c1ac841107bd20e602c818e8fbb20e43ee883d05a626b23eec7dd107520e646687dd1071233641e89a091130b2c473483d85b20b344e547dd908a0b2c41e43a98192063a1d2c3a50e360e941d487dc845307c4114433f817e127419f44bb89761352443c35d08722a12441c0e7160d220601b8a15035121be10c81a890b700f4070807a90af2b440d448558aa61492428c0430221213e01d8a8c8b1702340e1452b8a56162a416c053105700f451542a788d201141534821808a251240fc01d001e043240ec03f14be))) (q (ReplayFast.packedGroup 6 0x41e14382890681008632683070cb2112c21d84d504aa0084261848913f90086225843b09aa041c3268307010e008400a828705120a2c3468155082e1aec248816b02861a8458f80b282870a2414582ed13b6229c1bb89d4820f1934183844b0876135412a8143091a041a0a1c3070816101427d863a820f0a1414586be810f19340838163089610ec26a82510cb2008c00d8021088e09ec1428443050e0a2414584c3080a050c0ff8649038e06e4043865902c6041c0a182510046112c0ff84c3060e10ec26a841902ea0c1c142828904aa05dc0b5822e82eb041c0b186590986112c21d84d502e905de4458873134a0c3c435408793be280c4df89d112aa24fc49084b701d20a44149847108fa021a0bac3070876111c1428289092a008c142828b15c6226c13286428287041c0b184050cb2130c225843b09aa008c14280150516050c0ba879f021a263a0bac28705162b1408381630cb2130c183844b0876135420c83c9077a0c2c0b583688287041c0b184050cb2130c183844b0876135422382850512050c4ef89bf061212645044143820e0c1c20941078286041c32c81630c7218dc261849b09f205dc1348aab0a1205d412c4177820e19240de86328287058c0bb879f02861a9c35b83f1077d050e0bb864d0f3e19640b1844b0876135412880230042111c26183fb028619240ff81c712aa24fc129899882ef05dc0b186590d26130c34a80230036008400a8a41094509d612582a082ef0f940b184f904ea0ef40bb86750d4e106c2b8417787ca104432c8163077e0f9427c826909860ef428481770c090efe0b18659028613e413a86b70cf6107435e8691077a0efc2e785f71626092c314414382c613e413a83bd050e0a2c562868f028619d4353857182a61a640bb85d10adb128449e41778b8a108a0a9c3bd0692205433086170d522b2424f860882870a1c1458ac50d1e19640b184f904ea050c35886910d6e054c2ba85d1077e1af20a1c1630cb2130c143828b158a08cc27c81770d5e050c13485090bfe19242b68a7b0cc505de34781630cb209a40bb84e1098613e45558509033617fc30c86491502205433284a10d3513ee1f2879f0e75058e36081070c7613ec32c86670d5a09d41438289083615c435d83e70a8216f42e681630c4f0d0435041638942058a2b8c1070c760a2414580268a83241c0cc862e89f70a2414584fb004e1aea083c1070cb9058e3248668820f055c24d88d50c4e235449e86a3032204f453f85710a82041c0b18699102a185a46ac26b0cb2055c225843b09aa008c14280150516130c086889a8817235420584070d59235634b84090d2519d632c8287051619d2090c34d024119d627084e30ce92216142828b134e0e1c4f547dd913a0dcc45846bf940226f41b98a088ccf0a1c14584e10ccd02f60cd80bc8c430a2414585cd150213dc3104691850e0a2c27084e30fb91a3e20f841d0d5d046e143828b02360464482466789c62412331c2870516197c56286628c5b09e432486668c431adc0aa8686877f127424f869d0692199a1dec3a3077a0efc442868f07821a421dfc285050e0b9431043bd877a0efc1e186be877b18a41de862c90cb235449381cb10c9233623288cc927b1924330425b8292096a1abc41f083a0d5a185c28505120c2c4dd492d82220da2442c285050e0b9211fc1f7047d0c2e442830b13b922ee2388b2686d30a141458369137622ec1ba89fe920b19fc56286b4920709dc13c865e88a3127c2284815850e0a2458f418384d2060a324c1eb0c91204e0cd84a8892b125451f413f84e604fa3eec67b158a1ac2248c28909211926142828714c61f74173864890232054409881091bb1274510449b8936102420186a6893718dc1fd863881b3170c24d80d887730ef41dc4349850e0a241a448c5831205ba3d6c7ad132e24b40e688dc8f5b1eb446289028f5b07240eb893c8f3f052c554473b880a0fbc35d46a3850e0a2c08c811b0ce90d2606983488ceb19d456286a28e531224254470b92ea23ec10a898c8e131ca43cf460d8c1a0f0c1de870a8c1b1eb41e0870888030fa420083f90e750ce620181950c19025604a830485eb0ce417a478b87fe0fe43cd450d87f61e2a1c9c5a70725132e26583b50a19239610d821513290ece3ac83b30ead14361fd850c90af0ecc42b48e38c4a1c0a42bc6fd07821e62427c9c1120a239422988e28eab23f427589008c4b1e9c126875a8197032c04a818e87af0f5c43d462386422b9a2abc465109d002e152800b0545120e4b08a31145223ba15ac2b50aae20620e1c0970906070a2b7cafd0a9d159625c856387b20d8226bc20114a104fe1fb813e836710dc26b417981ca0d8206dc2df0551035e06b817901b5049e0df81c1003a049a0d8c1b3036210fc4e9456184de28ca256c4ad14dd040e13281028a730c945a34535877e10aa05ec0bd1591049e21f844503fa049a290ca990ebd145e3aa824d0f1113ce25e8ac489471894311802489230c1c1428255147d07ce07481f2889b03a42b081f287af26b418a89f8873f218c28b896086ab0cc459c833684af11341164255888e10ec2484239834a14d211bc39f03ea2a12114ca8902d9089e46f8a92833f067c29041f1802e2d220c0c46310ae28ba0bec0e706ee12cc1aa411d88d22b9a081c24903e2) (q (ReplayFast.packedGroup 6 0x21620edc1d903b62362238c1d710cd11762328a4a889f24dc0e4898a889723cc4f781d910ed1126469886303b225ca1c4c2550712063a223c97d106e0b644cd438f8ebe1c1c12687aa843b0e3c10e821b1161110e0238b3a860b0c143af4441825a22ba082c10515b10d16224843d09250bee17d834482430664090443b94b60d6a219c45902010afe12a82be882f0e0c1574411855e0e1c4c7440b8332132a081c6eb0dba1ba437181030dc90fb60a783e087ab084443043bd877a0f544ce84ed13210f5627584ef13290f4e1ca82be877f2b2c43143bd92ba256c2748958876f0b9c1cc82ea84bf023412f81be876b022c58343af831605ba1c8c169031d0e3e10e888c8717011419580b287130e6415f4369963a02ca1b1c0ef00490d4e06e818e869b18343ae4349829e0f7a1a0c01906c5087610c821d11f50cf6281850113f90cee231803708650cce1c783d10b1a165c336800906a10cbe4b789570a0625ca18ec8f911ea140c46c430b8966220a0a8c151043208144494151912a083c4a1414d82a2053401242c98592271a182c7590eae0cbc3a743018186038a03dcb4f00f50bc653484810665041e16e81068533119414c405b819e07a202bc05b00ae063a177c18b068e283a176c2d90aad0ade0288073009e1792157c2af056e22dc1c0889e856f0db41b788a4855f0edc45e40938126063a0d9c4670366124a150ca3d152909162208a7704890a4e01e80e10c0202ca148c02d030d0a2e11a81f2850b119410c8284851311941028284850f118c1088b28850b0a642c088cc84f723342328581053109e605f849d091614ca13bc037030d09d62308717053109c6007801d0221099613283fd07d9099639b83e70e6909760068b0484b300f454d425784ae215c3cc83b50e09095e38087a307761e52036c49f00d9095602e883884a70fdc59a40d181a2009211fc0c506020552036c3ff0e5100ae015806c802b005459f414f802a053a114c015045108e600a8a88840f00541d741ff802a2a7a061c015018507e600a81f883f7005438841f7802a1512091c0150245049600a8124804b005401241d3802a113a0bac1750665071e0ca850a837b066429a414188b221ba08ec31d0239033e00a81df0282033a0dcc2d3056d068625c829e833f101c3ea4177832217ea0bac33708220c12064c0c90689056e04f848d0a6504661e089e3049604642e0415382ea196c21e8449092619540d3848b02b6095c0a9415b828206940ad892e82eb069c0d2825c82b706f4322415382a619ac134866e82a709bc131868a828318f40a081eb0c290506329863d02b6050432581530ca9056e329863d028206943258655125223640e581cd1515054e0d28153151607440eb88c082a706940e781d51181050e46588d3040e22320a0c0d3047104e6245850682430f04287411f837a127c50884a68237005452180a71511046627181190a76159c2fb8139156213d407e8ac6820f0e541a940c188de116423c408790ce261c0ad88988047118414b402183362a0a00dc56b0a95005600a86c102a61964261801500421084225843b09aa0ef41438289003618b4348867b0c52092c58985f513b6273c19d862080370a1c1458ac502a619642618015089610ec26a808705121a1c3588155159a1ada00ac6490036005404385af0c8e08fc321401b810e191c1de865902a619741fd84230b8a008421082890516055400d827709c6192401185d109ee193a011c4a10c7d006e145828902aa19e4324844b0876135408386590cba054c1de83fb084616fc2f684ab09ee16f42ca85c10b4617142e480210842006c13d8443050e0a2c48181b90cbe1284060833d0a7a174417882ef09c2137426f86770742187c08b81990a460f540a083890716246c22e8039033d00561de865902a619741fd84230b7a156c2e085f7020e0084043844b00460a2414582010c9200540fd811b0cbe19cc0aa867904e218d454b825a8237138c1248b12802b0804143828b158a054c225843b09aa0ef40118015079224b2083c659004210840a98087077a0a1414382890516130c26484c7098213c4346866702aa1aec1f384230b8217142d3814305de041c33f827702421ad408d837307a6268419d85d08237054c225843b09aa1964442811a820f0a2c144868d02aa1aec1de827b050e2b140fb86b5069a27141c8894d055e047c0d0402182a6112c21d84d5010e0ef41428289051600840ba89b113d60db41ba89f70fba05dc08386830d3a0554211869b082a16fc0b585ed066612142554177850e0a24313417582a619641de84c30d421b041a488150cd2186c05e86c28043054c225843b09aa0084043865905120a2c34086970d2a055426183fb082627da0a9c08705120a2c33a86850d5a0554352841d09ee05d40bb869902a61a9a0bbc6a7077a1ab41458289010e1a140aa86a507d6108c20e85bd09ee19d40ba856d0b9905d613c893c82370a1c1458ac50cfe0ef4360862f0a82066408d824b1365058e271827482870a14144828b13460dcc4ea40218c9a021c32c82890516008434481550d721af40a181d307de0ef4142828705120d0434f82ed1346108c536828705162b1433e84e3077a18ac08c824b0b8e13d20a1c6590c9a00840b1844b087613540a1416389861b0a0a1c28b13d5) (ReplayFast.packedGroup 6 0x40c182875c82e712941e48173021e0874262417382e6082c52a8271102e237c59b850f03da07a408881fd001a286c0db44c58ebe1b343ac817f0e3d12961e48497064e0c1c16381ed042e1d7424d81cf077e078c0ea8a85037a234a24dc49b12f5128611c817081ef0f2407b8a1a82b305cc05688c50a1e05bc0a2814b04720d842ed4087810e056207bc0f707910306382878f0f4e03043d143b788fa0edc20444518f461d8c125870087f31c7c1338750839f073c42f8b0087d30fe41f487b8839f216446081cf11b1088603883c8842f0884385821704362362175c2e505d60154526424f8486093a1a3cb23068e2c92110c70b0442234a1a3c4ed09de27ea0aec347070a0dbc4544031806200dc42c408782ba021a225c34713ca0ddc4554347916227ac1b889f6819b03341a342fb804a033417d4227844e05b21d4c1530162005215fc3a9057d104638483f282bf227445682d9104505760ae815f10a50ff61fe83f281ef2b1407b841087d70fac3eb43ef8f561e8c201872e82071d7408186e10db61b240b186de84cb1024076419f84ca0fbc0cf442b872a0d7a068c9a901a20b5416d883a81a326b416b8844819b0334068440b93f626c416c88488813059c0c74373935a279c1b989fa880f13a459543f58e661ebc1fa87b688031eec1f587b687d31edc1f487ae87cf0f9c1fd87be87f30fe43d883e70f650fce2508794833f09940cf83f287df0fcc1f784070e7d0fe61fc83ef0f7900d601a885886b3135c290875c85fb1e14286878283a71024395409385fa0d640e940918122024a1dec1cd11210ece00885b2876321d41ba885287271c941398790861f1cac13987a4856b258453c88d2849f08b457c8230837b06f420b41af801a0b0a091c719035e04ac200812281b30c3c4b5401b849e006c0d44061857a0182037c25700de0e72060c19711b901be03780c10382095c4798985039224d2060c0c10bd6095c4b683bd00de080412b80c112da07b40ef89a905d6026424280d90dee1b3c3bf877b07621df45648a851516244c42085c10ef20ad41c940d991fa212c48e89b9132201242328a7903920eac18389391172010c4e1409d8e021b1c37686fb1592027406c40c184ae112c1d9806f03d6095c4b683bd0182162c21b8445081615ac4f7440b808a02ac26a8572877b0bac4d4877d0dee1dec3bf819903d61d143c08451075a2b443b943b384ae01bc1d981c101810ece0f681df00de095c10083bd114623cc420891313da00b41d981a8877b2814426891f11fe0ee653883b38aaa20620bcc3cf02f10ec61d886f6818303043e481d7039a24aa060c0c111fd0ec63b0824b0efd0cfe0c682428383078c0d887c5038213ec0df41b183c606c2076c00d169503ae588881f01da03ac1a98aa28537134c21684cc81731c5405c833e84a7122c12942218442255a0e8c5f1041101be0378257069a238c0e887590de2238c1c784d90eba0eb438f848b058e0ec41348751157e0ecc50384970bde1d54183829b14f226ea1d9c75d09d6140430843b1877a1d721d6c48b0332100c0bb82730a56183c2e184eb0a2212920e8c34d04ae0744382838f04de122c26289950366264a0e8c34d03a209341c7826f0916102c3cc434d84ae25b205fc33f017e14b20e8c7a3049a1c020dec1bd0e0a092437941bd849a14d20d5c3b30eb904e64928973039a234a060c8c303a2236a037c34d018224ec1d884bf00de1d743ac86f10a7a1d6c0cc81bd07721704289854280df12fc0d581390e0a1c04381824908ea01bc37985710d8d04e625f8138835704e438287010e061bfc23a806f075a1b1c0f586ee8273093431287a3033210ac2df85c30bda178c09c838e8183151449d40bd805a0304024846f0ba617642a98529035602f4035457183d608da09cc26f148a144409c456d893e28822a2c5450efd0d3649d834d0762239446d821712010d361a689f10eb915ae5278786873b23cc43b81d51309091609582450739143e222850e8ac7298423ec03f02ce2a6a0cfc19f0e79076e0ed847c8a9723c41b988fa80db066403644178eba1d3c12586f0882313cc1e440f381e600921cec39d05c22b12157c411055e0e1420b45178a2e1be22a2c753049a1bda2a0c8e9088a158a07bca370be503ce07b80f3031d14f63ae85e10ea514d6123876686bb0f641ae45238a46070a0acc98710f2056445542f1887e10dc22282f08a472af450940b7893e02da287c4390925071e39687a90f42071c3b6450b8022297a15bc017056d08a60a982288a1300ec51a430387b20c6c21b8303003a10e41b041ff82a607fa0fccb1503f109de2378276843b0874305450392c222541c38974882f0dc420b89b689f710fc00b81b489ef054c0614411931e10442d282ae89e3210c4d582d913e509ae421812d1155071e13581c689c7015c0da40a78146029c01244df83ea0b9a122c4bd048a0d82265c10902160092264c0ab01c5131e16988288957054c0b88173007e08e20a7c14f07b9128e0e5882e89432b0c393449b94f2236208dc153023605ba200caeb05890ff61fe83fb0e610fce13287cf0f9a0fcc39c42658802099224cc3b70791125602086aa86270c4c4b74069805a01a2227c44f11f1124646481cd03ae24a2244c1d7106911f643e88f903aa262a0edc1db08e2)))) (q (q (ReplayFast.packedGroup 6 0x745124167879e0d8203bc06500ed026e169804b013505361da835306d104f6245875e826f1244227412b915e0ef4446412788da0b3c23c41238606160c00780110a81047e27f829a822b093c1c840ff8346048a07ac315076103ce1e682ea81bf23dc26388e6819b0334240806501b307ac50a40cd890216c407181eb157102de1ca8220812f085453c4095812a23dc22b88e0812b116423289ac810b00f40708b4480f7038403f40759036098c43d4073824a0e8202dca61002f00fc00b807f00ee0adc02d401781c2005a02dc03f002e07c42858a6b00e6016c52a8b0b0389005e039801714aa019450581eb037e007a00bc07302e2052c0328a0b002e00fc03a8355092d01d6032807d00aa01ea039c15302ce11f403289cb141607da00bc03f02a2019403b8051009e102401f815100ca01dc02780510a1626d423588d7002e0cd40a98a8709aa063c06684450129005e03281ed14aa005a032c0b700e6019424a896680cb019403980d9010a02dc07082c710c625c44a1896711a62584170803300ea25b406f809712e9037e23383130c460e7a03ac085016e00cc0e5807503aa250203ac07301b202dc163807501be29e410880f312d20b844bb40df92c60b844af407580ca036405b82c700ea248c04b896508ce17ba04bc211080d01d606c80b701be01d4163809714f2080410780f3153a225a079c2010365019603280b71215025e25a821109d20dec13a4073816e038443182ad01b2021405b80e101be01cc03a82c701e6120404b80f508d2124a07ac39f04060ad204bc481034a025c0e18a530a46009455e832101ea0452079c0b7124a02dc51340d9816e03842244085810a0b8405b834c810b02dc07080df00e601d41a080f301fe0e7c183808501b103fe05b80e101fe1122079c1a7012e03ca07fc0b701fe0b8c03282c707920e34469890b0906259a07fc34105ca11a42f7406580e60d040f181c100ca02440d88a77047a10fc4cf812681b325cc06c8862816f02dc0f5807300ea1c1438387030dde127c30e8701083603fc37a814d04c206ec0e180c90df607842ad85df148903fe245849f04d213e41a184e7023d02de0f58363049605dc07f812b03d604dc3b687430ee202dc3b541378f8a1da43a087650ec602de24580b682570d8c12680ff01c2037c03980750c821d440a6822706c61894126838f03d605dc38f83ad0eb103fe0f5836302ee03fc1b180e101be01cc03a8063030604f413484f903d604dc318872d0e3a122c095849f023e106c2738342826f038406f807300ea018c0ff822907ca03f42048117026e1e5209ec06300ea01cc06f80e101fe060c134813c8307196c3988239031e128411481170f4a0f9407e8136827b03fc1b184f909862ab40a9812b83d6038403980750e561e843a484a107ca060a07fc36303d6055c09e817704ce04ac07f81970f421d240c187a482ef0e8c1d283c1046e1142095c363035607ac039807502ee1e6c1288393025607e4213824484a3092c3b283ad0ec505de3cd84f9027a09443d0874b02ee17e453d4251875a122c3a4879d093e107c2708342835704f4128836302ae06ac126875901fe1d5a1b1c7a706c606440ab81eb0e9a1eac245849f0f460fbc2544393803a07e21b1c0e101be018c1b1876f0e5e29544598ac107ca03f408b87a304ae04da1b1c0e103d601cc3d3874d0e5e1eac0c183e50955060e24f848b03050d0e27c8a810bbe17fc25384eb0a0d0d0607081ce800305040968a2d00010c3e2348ad2835f0a8c1528435035d016e02d81ec83d3093c0c74017949a005c0278053102e07a212cc0e104b10c160b580ea826f066409b853b0b8210920cbc19707e50bee29880d685d701fc03742c5832609e2049c81101260754251409b80d6296404d42bb815603aa106c1710212042c106429f9062253c16c894a84e3245c42388b511f109b61e482bd079905760ae844a84c70b4c436425b87922c841e6424f872e0a7a110c341058906b623781ac843f278423c420d89ee1022105cb2d11c1067e0cf81d283fb13cc50d41d393e6210c4e48b2f11e9017e0d1805f004906ae0d583f883a3273442388f9165e27e20a8c46b1699050e0a88142810b11a404241c7930e22ac10f88f4836f216443f822510a506ae13682630e41065e1fe81d30f4905ce16e8342818303041f387c107e21ef20acc1d104390486126812082332bc41d44103834e0d8a07bc1930a7d030620087b880e301c403780c101ee08c4535803f00ee014415b8a6114aa143c12740f780e203dc1a3875c81830304038806f0ac608c2060c49700e20cb419380c105d6087207bc06f103a0872060c1ab0739027617d82bb019901c624b807108d20cac2f781ce80e307b403880f70746125c163822104020c1c24280c1013a126c0cb8393061e237408c81c70f8a1d92065c9ab14f223d2038c3c901ee125c0a98071015a0294092823102b207b2038c0710791024e412882680e303dc24b815304622cdc0f6820700e211a419382dd0126040a038c071076e2a1c106833101960d52081c20d02060e820acc153040e1792081c50f14c903de24b8173065a0cac19281030766044c10e83c90eae0abc281839501ee105a081c49702e60cb40a980ad014a07b41e48159024a04442f280ef03ca286c104825b037a) (q (ReplayFast.packedGroup 6 0x3ce06a80f282bb1c0c38284750ded056e13981950806122c0e585110671053e231845f13f9030e10c8215113100d601e80c303fe0092019c035007600cc4344035806a23820a6c4b9087500960a98a67011a0594081802504be079446f40d984ae0362029c05300ed036606c82e31309036603f8041128a10dc59d80e101b2007a0a1c4fd070a1eea08dc04f00ed045610d84eb151903e62bb8a8d038202ce125844c80ef01dc03e40b187d61f6200cc45b0675004e0098027003223142af80b08033011400c83688163053c006401981c201142ce80190016009c06a8201029e074a009c013008a16740584013816a038410080270026002c06a819e8033009c009804515ca17ac21b80190166085c1f487ac816716c454e40198162004c5728439004e011407c8361003a006408d80b281f3004c57284371476181c01380b1075e05cc10e815d0f5e1edc3da83e913ad02c608780270bd6004c058821d02ba0fd4006c00d13e902c6572843903e20d841cb80b101f20d4a013c4130027011400982ab087a056c0b4802701460d4c09283c8804f004c022814d0286004c50c815b022a009a0adc0b5008a004c1da8013143203740f480450d660f8a0a7c2fd02971e2c3d284050f29004e009814b008a2b9421c843d02b6050c059825d029e02240f4415b829603740f4883c8027011400987c711d60fb2006ca8f130d002e16e8a7502b600344f482dd0015056e16e8395035d003616e800b054610d4152800d05860e544c182dd00160a8c21a82a5001a0b0c1ca81d711e1050e02281b2826b262c097c4fd130d041608281f282272c3c1204111839e03340ed405f8086237c02f410d93ea13fc4fb405189d200dc112833b030e153421785dd0425013e027805104c903c617d8ac881d300dc19d854f0a6e15242cb8225030205f41fb8a1681970e541ed40c3811a2ad2001c00314910216020859c80b30b8c599403980e20f3200bc1c70195000e00187ff00b2005c40287eb10121fd406187fd05b203a4042880300720db408987e4810b005c40280c30ffa02140d181830fca03941c18ae081d3202402c8017100a030c3fe82d90fd611643fa81d5010a03a440183950346060c1af87e501ca050c096800114f2040406a830702ae02c2074c0390fca043410288cd15e603a2076c219025a039c1b88adc818707540428045014f0b7453e405980b21f7a01cc3750a3e16ea00bc01700721fb200bc0590fbe005c053837d05ae04bc088403980b2005c01c812f0fbd00e600b80a706fa00e420f841b05aa133c107405980b2015441581d4814f000c3ff87fd002e0754042841f08362bb42358045100e0de410182c705be1f7c09783c50b52160c2f58a0d0b1a0c1c40686c51001005e3f2801703aa0214053881f014a26d43fe40a780b207540218085014e2c343fe8aed08d6054450687d102a603b40a740a780b20754021816502d6054c0df8ad70ffa0754042846b02a228341ee87d080b3000c3ff4017802e1f9405381d502a603c402180030112009402c87fe814f075404284b914ba029c061818901161792061c1d5010a12e452e8003031e04a41cd81fb0fd21fbc0e487f6814f03c40218b0d02a6059405380c30252063a00bc0170fc9044620f841b099e142200bc8090222075404280e1002e180a088c7df05aa115c20f841b005e044414b857d0b5a0f1409a87e70227115c01782970af614742be85b70af2165c0ea80990a2a10740bd8185083e106c176820110060d441a7800701ca10bc57f811315c611dc0ab815b0a6610340eb87fa82230d9c40140038222000c0ea80850ffa200c106843708ce203440487eb059607e42c3851b0b2215e40fb88ef10020c442a38806841b02140018ae9100504460888203810a11ac41081d482230754022808508d60b1c404827f0bd616745068587101a0c1c10688008007044440281d5000601140428ad514fa08443ef82c70b1e1614101400380061ff2088c11106ca0dac3f2821f01d20432088c0030ffa04442cd8591042302140ea8aed100e11ac21085eb141a0844406421f8b36164400181d5010a10843fe85a115da11ac4068807141a08462d588008223107420f867101d20d4407281d5010a1f94021811104561fca001c00306da0dd4108821f01d108463f2810d83aa02143f9880704562c5a001c0030af2146c1084003883a107c10f867106a20d3c00180e5085a0a5c16582cd0fc21f940ea803d010a005c086421f8b321614108c1f9101103a625b80e906ad083e16a8457052d08362c886c48407108420f82b283ff01440278a1e8233038408c4085810a20343f581d70ff1021604281d58fc61fac0ea87f88047118401185fd0af610bc2ea41f9859609fa042c7eb010a1fc40e487f8810b203c2428099019a07e4046838b09021ff42d882a1010a14e43ef87e5070e1fac404822505d907e628a842102f6061420d86e70a661f4a0fbc3090d8905b6106816c83e3221c1ad41e1807a05a446741cb891612a20e1c1eb0e8d0706538802d0add06fe0b28255099506861ca81a083670c7c5a1416782ce0bda0d8c4b306ee039c1a541ab80ca15a2091c31b0245069e22b8aa0834b0124017845708de0b6410f41a389722b6a0c1c395160500ae16d802a829b06340a64177831a093a0b8c39506ba) (ReplayFast.packedGroup 6 0x21ec02880890402045c0db405190fe01a408e8050811321fc43d806900a30144429807d806a03e40ed4069858e00d4429833b0a92165c43481b110ea0f2c1ca807508e20c3c43e405190fe21a4028887700fa0ddc1c2887510f201a443e8327092d01f6018807d10fe014443b816310d101a643480310aee152422c819d070a21e40918871050211ec044886d020e2174237806904ed02262bb854908b206742368a8d00d313042e5402b90c621a4058846b006215dc2a4845900c6067409683ab086601a4163807514fa0a8c008818310ea0a0c1b8851910f202ec09d832710fa075c07b40078062001c073808910ea02cc40d802b10ee0e5443d80750e26218a015c81b10f615dc516802a816721a456a80db055221dc43682c710f62a342778862816321a405880b310362b5443b813110c502c60588adc816721ec57088628163116443d408981ca039c5818874810b048c18d887516a202141b582c7103621dc57a800b10d901f6431886d10f6216408a887e80e30a6447782d510ee214c1e58375072a21d202ac2f102e9011e14683d7016e11d4010402d808e07ac0fa802d0316063406e816d079213641ac8a850289011e0a9804702d60594021802d04aa02240df810315ae07b40f384d9067e0d240604047805a054c0f681e7040e079419f81bd166100b60168165008e063a016c8df11a2038c0a98047031e2b042048147005a09b4265402d957613640858055005a01c428781590ea5015619b85170891011e1cc83c8805b0b1c22183cd058e01bc01f807d00aa02a2014c035058e03cc02380b105c60b7406f883513122604014898b01d211ac23684bb15d213644a389830402255c46c802d0e360a44059813480530b8c41a85eb10ce00a44ab82dd1302262416388d9022a2c244c640df81e602c401a804705ba0b8c16380df01f3003c584807081bf0434197831d08d612ec574821503ae27e442389cd12a227a401680f88163011c07980df016204140eb831c820b036403740e9821a04bc4c640df961203a2058c98b021a11ac06f832f09aa04341158951040227d44f784b913d20d940cb8b55074a1bf4058838d0496041206fc4d90219011e079859f03b60ca40b58418806b03cc023815116662cec0c0803502f6043201ac0f3008e2cec0ed80471676037c09b8047167627e4599894902a2085c5a68437006a04a4158884703be0ee448b40df82fa2ccc0238b3b03022d3421b843503ae04dc01a85b1011a0aec2f28a2b01be1e020c0c151008e085c5a684371676036441a898911b2262c53885490aa60734494818110ce04a415881df103224320c0c1d9131505f60a880e8806b038401a410d867a04320bdc32903b505ce22988f880a7010402940f392f6238407981d7135d03ce036896102e624c40bd817d0a92154c0c081df03c603ca0c0c0cd03d905f64d688e112c205cc49880cd012a21bc0d48a71113a00cc01a883a82f7238410a897a82e725ec0e488e082df003c038407780aa01da0b4c0a905ce1b3a0b1c2dd0eed04fe1e782f2826b0b4c0e04129826e162c0ed407395d201cc1e4401d87b2159400e82fe8243110442340c3818629e203cc55100f1047643f83d510b103ce4d6890f103220ea065c0f305d1005600a816081932a141e340b78f421c0c3d480b70eb61e5c1fd826f0242008205bc7a90e061e5c05b802109861e8452087c50ed902de01087650f521c0c3cb81630f4102a616383cd059101ee01f807700cb0adc03d400f80ca01bc1a2850f092e02dc23482e70192003c06583250152296c15e83ec81970194521825b07bd003e0648065092e02dc23482e700de2c241a2850f090a2d04094832507920ae40078b388193019424b80b708d201bc5848b37019a0c8419681ab1486096c1f1841503d6138c09a40b780ca01bc287849308fe047405b806505ce03240658a5a8193125c032832d1486096c1f140b780ca125c08e82e7092611fc064806f1612143c59b80cd090a02dc094832d0356290c1e48415057a07ac0da813582da090c0de835910c904a61988099015604a409a411d80ca01bc584849706560a7416e811d00ca01bc1e481fd148606ac09f8359028b06f44ba413f82da15ca09ac7270f361bf43c98191027d04762f5811d064e290c1f0412981d60aba08bc0ef1575042e1838497062d003e00e800f00ca0c0207fc135131903ce00982e68183082406083590e9e25e44a98235124103a61a38020817b13ac47d40278652009a04fc36f01d10186094806080bb017407f406d80da027603f80cd00f6073a036cb0900ca01c2033c307092d013e0278a5680431e8c3d387ab0042056c39740218f56019c134876f04de1d743e28767029200843c483ff091e1e9c4638abf03de02740f5870500da1d3204ec1bb0f4e1b5c0f6809f0bd229bc256881303ca018c2e085bf0a26063c03785670ab2164c08b83a303ba0c6411d82d90179019e0108789091e125c4c540218f4e1eac010874d03d61b5c0cd86570e0a03cc04c80ad04f2019c3c7877f01a6027451e88df028a0c8c0b740f380421d340f586d70336195c0b481cb1466158424e82690eba1e3c3b788b30212042c04e80f28043122c1d38a470ede179c0a485c500421b5c567870507ca06642144021893e0084409809907ca29520b4c3fb0f31))) (q (ReplayFast.packedGroup 6 0x2c0a78225067615242a6858d0bba016400489d913f200440014009870a02dc01b82250676153c29b80090b7215242c681cd09fa006424384af00be055c025805d02ce24ca02fc88102f2103a02cc09f13d2075c4c1400b870a004c18f8307129223b427e847b001623c418583d10b3616442da82f7081e020c02f400b8026252418f8329008a23641118143045e002c25e4003816e202c14d84d1050e139421884b112a2000c25e849d027d013e07580a500d101061718041009e295c02c80651679005619b805d00a2005200cc225003101de20884f08073143c57b803902de027201cc03900dd0016002878080bf055c02f405591ee02f4469401b83ca02441c880548003000400d40098002002202dc00100b5002e000800a80eb00040b4401582a60052039c15300e501ae00081e08073000401c406982a6132a02fc0011635017600083b280a300042a8404d82a6081a025c001010101260a98124808f000405a403f800207b201ec0010c2500ee00086d080670004365402f80021b3a016c0010da5009e00086d4803f000436c401d80a201fa007c235009a06b2002c0010d9e1c8c0bf877a800300040138051003a001400782e70fb6007c0fa80c70086017c02e8b1c800b000401e802d000a0074079802f08ca01d406a80330a4e012c04b8980806702dc016848d060e014403a80d50a8a080424b81d0805b0074034400580020074023803d015100060288027000200144218305022100160008047058e00bc013805100de0074079807502960324002858901520a7c0d1828906da20fa002c14b003a01240178051003a03cc03a827b0436102a000c01d000202a401d803300ea0074079802f004e0144037802d01d6043c0028201119a15242a7855d0afe00fc03581a30456279c145894e80d70144037801d045a10ac1b9404981e601441c0840a807f028414c403b80662452000c033122a0074079802f08ca00ec013805100de000403a80b701aa117402488b5060e01ac1008247091a14940878553005a22ec24b89cc80670074079802f08ca00ec013805100de035416c803f01360694488802d003a03cc0178465004e0144075810f000a08040ec8a7900ce00ca01fc01d01e60b640178465004e0144037800100ea035412684eb116a1f2c53c89190e1e0c1c0168b1915f628e2017c001003a03cc03a805101aa20a40178aaf11ee01dc01f88be80ef0144037802700ee00b438c847300f22b6c222843901d615a4089407980ee07d40ef81c300ee1c64028806f004e00b400e80f30a96043c1158a1b079101de47b801d01e60144414802f00de035417388e705a206e2013c05103d601bc1d1800100ea02dc03c8077008e1d1401381330ada1dea03bc07900ee0c1c028806f003a02a40af8001003a03cc03a8051025a20a4142838706ea212441f84b9034205dc1ca818b057d009e0008075008e04b4013407980ee0c1c02881eb00020074079807501aa0b1c0078047109e04b452584df111d01de2b5800100ea125c03b403f807e092c0d2403d83d607d2000c70700021bb403e80b68003044402880b700ea1c1c245801d01e603540558aef0df227e442388f902960b6400089f502d622ba013c88d004b075c44c401d80a201bc088801d01ba004c01384c9063e04dc01e8075016e07ac01280790dda1c1c03ec15b0e0101e6028841104d501de0288120807b01dc002803d01ba237c55d403d851a01dc002803502a6014401e40778132044203ac071019a249446981c912ad01c64b988d303ae255a034c2c700a20f34068404780a220a40238489108d011e02380cd003a024a023c05101e6011c100806914f220a2034c0b7060e123424b8846808f011c028c0e10221011e079884508ae011c4148835016e20cc2a28215027a003c019404783d620cc26f8544807f2154386403d81d60aec05181bf019500ce06a82708063038403c4025954a2a42010c03d00ed007600782a68037010c01240098012020c51180ae8023043407f400b82a60fb45398550800f11640b94005800a21ec003815c800b216400282c703b6218c4338497060e025a003c021000a0a3442c803308ca218c12681a90a9e15fc00888770016001c4778307029621e400d806d077e21f451f802b01ea159400e8171169e142a015c03f0235006e002802110b21194146803310c609340d4854f0afe004443b85490aba092c40d812d10a60efc1e682e7034621d40f988610f86076a003c005051a2acc002800b051e008442c8465051a00cc431824d0352153c2bf801110ee02a4468800680170014010885908ca0a340198863049a06a42a7857f0a1209ec163814b10f2006c005804f10a5006e002802110b21194146803310c609340d4854f0afe2acc284401187860eec284400b80da086414280470aad001e170887b00e2001642c887b08b201f44298031000a21dc43184ef0262086400d400580fa21a4429805115aa21ec40d885908b20014436807500960eac431400590c6214c0288869014e00440c1887501ce002c18382dd000e21f443d885908b22b5440d80310432050409680ed15c200ac2a4854f10f20014024858d0a52021442e88710a0a11ec17a400790a6014443d885908b221a456a881b10c608640968007026a0404436808705ba2b7a028c85910d2) (q (ReplayFast.packedGroup 5 0xc24c83cc8003003c00080eb0086231c1e4803f01de2afc067808d00922b02000c009154e003c00180050002002c55b84990721002602e8047001e0014000800d00260022006c005001e011c18382c70006104420a8016800b00fc0078005154e00340698abd07220e641e3400d800a2a9c008800f00d6052424b8003013204dc0068389015201d405b856b0eea2a2c3bd4011801e000c05680a5065a0c8c51e83c70092006c09b4005808e005417c800f0022000c51e832300ee001200ac019055a003c0088051000602641e982c1087e2cdc11f80b7002a1cc40198725091602e200ac0b7002a007400f848b04e6111a00ec0b7032602fc3c882530f190066007800301322af40548723002b02dc3ba8781058a00ba009c00305ce060c0aa8323018900460008030801f003c0a4808b121201ba007c25900dd00360f2803e80172c2c004c21d0462001e05b875f0072122c26c89fd09b61d5a000c06d000e0004038400780da002418382e3058e058400a833700f6001c5538a5280030b8c079806d00120c1c163802b03b6030c000400980da0a4c0ed400781e604e40008a79043204aa000c09900c6000425f801d058e00241d1800305c203cc04a88f711ce09f4236805b00da223445088f9000e003414a8579001e0e0c47a80110ca21e14013832301ae23b4297847b0bee002a008c009000603cc00e82e10002016c446809900c60e8c03688f7000e003c1c184230b8217dc47a809511420b1c00682950af223e4473846d04fa12fc078803d00760c8c476847b0017172c26e84f5001620b445f400f805a03c43ca400d803a0024170800300da0c1c105811905de0962005c8f708da069c14a85790a36154c518800f11760e3446582330492092c2c4888d12fe23c407d8b0280130084479807b111a007401c800105ca2bb447a8379063a1e6a003c00701e603f445080a911ce11b400481a7060e023c105400980ce069a003c0010bd6000c57688f9000e23cc47a837900120aa447a88ed11e60b1c16f88e7024e174c28d800b11e200341c6814c801b28c402988be80170c34199400996a6000603d88f711f6002c079800111e613a4446837f0bd623e422a801d05be239c09385d70bba0022005c8f7051a002c163885b1111002e02a807b111a23ec1c388f711420874011400981b2087408f400380020114053846b0bd604dc0468072800300042f589fd11f6075c4c640018bd6000c075821702ca002402b8001026d0026075828d006a00a4009831f008200fc3af804d009e01841e4400380260ca42f5800d0bd6000c4468025115d000e009831f060e0ca402285eb070a) (ReplayFast.packedGroup 1 0x1400380010006023400581c4800f00e409b40058072076a001c003000e001407784d904110016428800381d6042401f81650086033c03d818f00de)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14739 : (runProg 6 (evenMask 217) (s14739,get4 s14739 0) p14739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h40 h76 h82 h84 h86 h88 h94 h96 h104 h106 h116 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u92 := (R u128 (R u96 (R u88 Z1650 88) 96) 128)
  have u80 := (R u128 (R u96 (R u88 Z1652 88) 96) 128)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have good : Claims4 f s14739 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6603 u40 40) u104 104),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1288,Z7838,Z1288,Z1288⟩,Z2363,Z3874⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z7027,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2733 113),Z4480⟩,⟨⟨Z480,(R Z7286 u82 82),Z480,Z480⟩,Z1920,Z3196,(R (R (R (R Z4933 u20 20) u76 76) u84 84) u112 112)⟩,⟨⟨(R u15 Z737 15),(R (R (R Z7698 u40 40) u94 94) u104 104),(R u15 Z737 15),(R u15 Z737 15)⟩,Z2153,Z3641,(R (R (R Z5276 u20 20) u84 84) u126 126)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z6729,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1306,(R u63 (R u15 Z2421 15) 63),(R Z4084 u76 76)⟩,⟨⟨(R u22 Z267 22),Z7132,(R u22 Z267 22),(R u22 Z267 22)⟩,Z1757,(R u63 Z2826 63),(R Z4648 u126 126)⟩,⟨⟨(R u15 Z531 15),Z7394,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1958,Z3325,(R (R Z5061 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z7734 u40 40) u104 104),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,(R (R Z2241 u111 111) u123 123),Z3706,(R (R (R (R Z5307 u20 20) u84 84) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z6864 u40 40) u104 104),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R (R Z1390 u92 92) u95 95) u123 123),(R u113 Z2531 113),(R (R Z4198 u20 20) u84 84)⟩,⟨⟨(R u15 Z320 15),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u15 Z320 15),(R u15 Z320 15)⟩,Z1814,Z2968,(R (R Z4720 u112 112) u126 126)⟩,⟨⟨(R u15 Z631 15),(R (R Z7567 u92 92) u94 94),(R u15 Z631 15),(R u15 Z631 15)⟩,(R (R (R Z2024 u104 104) u111 111) u119 119),Z3456,(R (R Z5209 u20 20) u84 84)⟩,⟨⟨(R Z1071 u86 86),(R Z7766 u116 116),(R Z1071 u86 86),(R Z1071 u86 86)⟩,Z2261,Z3760,(R (R Z5583 u112 112) u126 126)⟩⟩,⟨⟨⟨Z139,(R (R Z6964 u40 40) u104 104),Z139,Z139⟩,(R (R (R Z1497 u94 94) u95 95) u125 125),(R u49 Z2549 49),(R Z4344 u106 106)⟩,⟨⟨(R u88 Z391 88),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u88 Z391 88),(R u88 Z391 88)⟩,Z1853,(R u63 Z3024 63),(R Z4825 u126 126)⟩,⟨⟨Z694,(R (R (R Z7645 u40 40) u92 92) u104 104),Z694,Z694⟩,(R Z2134 u106 106),Z3561,(R (R Z5237 u20 20) u84 84)⟩,⟨⟨(R Z1153 u24 24),(R Z7815 u116 116),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R (R Z2345 u111 111) u125 125),Z3828,(R Z6019 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1292,Z7851,Z1292,Z1292⟩,Z2367,Z3880⟩,⟨⟨(R u65 Z221 65),(R Z7035 u116 116),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u113 (R u65 Z1704 65) 113),Z2767,(R Z4504 u120 120)⟩,⟨⟨Z491,(R Z7292 u82 82),Z491,Z491⟩,Z1930,(R Z3200 u64 64),(R Z4969 u76 76)⟩,⟨⟨(R u79 Z747 79),(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),(R u79 Z747 79),(R u79 Z747 79)⟩,Z2157,Z3649,(R (R (R Z5283 u20 20) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1311,(R (R Z2478 u40 40) u64 64),(R (R Z4108 u76 76) u112 112)⟩,⟨⟨Z286,(R (R Z7152 u40 40) u104 104),Z286,Z286⟩,(R Z1762 u106 106),(R (R (R Z2883 u24 24) u40 40) u64 64),(R (R Z4664 u106 106) u120 120)⟩,⟨⟨(R u79 Z556 79),(R (R (R Z7437 u40 40) u94 94) u104 104),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1968,Z3357,(R (R Z5068 u20 20) u84 84)⟩,⟨⟨(R Z888 u20 20),(R (R Z7749 u40 40) u104 104),(R Z888 u20 20),(R Z888 u20 20)⟩,Z2246,Z3725,(R (R (R (R Z5311 u20 20) u84 84) u120 120) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6868 u40 40) u104 104),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1398,(R u113 Z2536 113),(R (R Z4216 u20 20) u84 84)⟩,⟨⟨(R u79 Z335 79),(R (R Z7216 u82 82) u94 94),(R u79 Z335 79),(R u79 Z335 79)⟩,Z1820,Z2981,(R Z4737 u76 76)⟩,⟨⟨(R u79 Z647 79),(R Z7587 u94 94),(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R Z2029 u111 111) u119 119),Z3488,(R (R (R Z5218 u20 20) u84 84) u112 112)⟩,⟨⟨(R u22 Z1081 22),(R (R Z7778 u40 40) u104 104),(R u22 Z1081 22),(R u22 Z1081 22)⟩,(R (R (R (R Z2291 u76 76) u106 106) u112 112) u124 124),Z3764,(R (R Z5784 u112 112) u124 124)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z6994 u40 40) u104 104),(R Z162 u20 20),(R Z162 u20 20)⟩,(R u22 Z1509 22),(R u113 Z2573 113),(R Z4368 u126 126)⟩,⟨⟨(R u1 Z426 1),(R Z7260 u82 82),(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1869 u104 104) u116 116),Z3085,(R (R Z4887 u106 106) u124 124)⟩,⟨⟨Z706,(R Z7659 u92 92),Z706,Z706⟩,Z2139,Z3579,(R (R (R Z5246 u20 20) u84 84) u126 126)⟩,⟨⟨(R (R Z1181 u95 95) u119 119),(R (R Z7821 u40 40) u104 104),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,Z2350,Z3832,(R Z6199 u82 82)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6714 u82 82),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1297,Z2383,Z3886⟩,⟨⟨(R u65 Z232 65),(R (R Z7075 u40 40) u104 104),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1729,(R (R Z2800 u120 120) u126 126),(R Z4584 u124 124)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z7363 u40 40) u104 104),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,Z1941,(R u63 Z3238 63),(R (R Z5019 u76 76) u124 124)⟩,⟨⟨(R u15 Z759 15),(R (R Z7724 u94 94) u116 116),(R u15 Z759 15),(R u15 Z759 15)⟩,Z2212,Z3665,(R (R (R Z5291 u20 20) u84 84) u126 126)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z6811 u40 40) u104 104),(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R (R Z1340 u82 82) u92 92) u94 94),(R u49 Z2518 49),(R (R Z4122 u20 20) u84 84)⟩,⟨⟨Z295,(R (R Z7157 u40 40) u104 104),Z295,Z295⟩,Z1786,(R u49 Z2917 49),(R Z4680 u112 112)⟩,⟨⟨Z581,(R (R Z7446 u40 40) u104 104),Z581,Z581⟩,(R Z1972 u104 104),Z3395,(R (R (R Z5072 u20 20) u84 84) u126 126)⟩,⟨⟨(R Z964 u84 84),(R (R Z7753 u40 40) u104 104),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2253,Z3735,Z5554⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6883,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1447,Z2541,(R (R (R Z4237 u20 20) u84 84) u112 112)⟩,⟨⟨(R u79 Z344 79),(R (R (R Z7227 u82 82) u92 92) u94 94),(R u79 Z344 79),(R u79 Z344 79)⟩,Z1827,Z2990,(R (R Z4775 u20 20) u84 84)⟩,⟨⟨(R u79 Z658 79),(R (R Z7616 u40 40) u104 104),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2105,Z3496,(R (R Z5223 u20 20) u84 84)⟩,⟨⟨(R u22 Z1085 22),Z7793,(R u22 Z1085 22),(R u22 Z1085 22)⟩,Z2300,Z3774,(R Z5828 u112 112)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z7009 u40 40) u104 104),(R Z167 u20 20),(R Z167 u20 20)⟩,Z1519,(R u49 Z2610 49),(R Z4420 u126 126)⟩,⟨⟨(R u65 Z441 65),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1886,(R Z3092 u64 64),(R (R (R Z4923 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,Z2143,Z3595,(R (R (R Z5257 u20 20) u84 84) u126 126)⟩,⟨⟨Z1236,(R (R Z7826 u40 40) u104 104),Z1236,Z1236⟩,Z2354,Z3849,(R (R Z6323 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6723,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1302,(R (R (R Z2400 u106 106) u112 112) u126 126),Z4032⟩,⟨⟨Z247,(R (R (R Z7121 u40 40) u94 94) u104 104),Z247,Z247⟩,Z1737,(R (R Z2804 u86 86) u126 126),(R Z4624 u106 106)⟩,⟨⟨(R u15 Z518 15),(R (R Z7382 u40 40) u104 104),(R u15 Z518 15),(R u15 Z518 15)⟩,(R Z1950 u40 40),Z3317,(R (R Z5045 u76 76) u124 124)⟩,⟨⟨(R u15 Z765 15),(R Z7729 u94 94),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2224,Z3699,(R (R (R (R Z5296 u20 20) u84 84) u106 106) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6839,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1364,(R u113 Z2527 113),(R Z4176 u112 112)⟩,⟨⟨(R Z299 u86 86),(R Z7164 u116 116),(R Z299 u86 86),(R Z299 u86 86)⟩,Z1796,(R u113 Z2946 113),(R Z4700 u120 120)⟩,⟨⟨Z588,(R Z7480 u116 116),Z588,Z588⟩,Z1977,Z3420,(R Z5161 u112 112)⟩,⟨⟨Z969,(R Z7760 u116 116),Z969,Z969⟩,Z2257,Z3747,(R (R Z5568 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1471,(R u49 Z2545 49),(R (R (R Z4248 u20 20) u84 84) u124 124)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,Z1834,(R (R (R Z3014 u106 106) u124 124) u126 126),(R (R (R Z4783 u20 20) u84 84) u126 126)⟩,⟨⟨Z688,(R (R Z7638 u92 92) u94 94),Z688,Z688⟩,Z2121,Z3528,(R (R (R Z5231 u20 20) u84 84) u112 112)⟩,⟨⟨(R u22 Z1095 22),(R (R Z7801 u40 40) u104 104),(R u22 Z1095 22),(R u22 Z1095 22)⟩,Z2326,Z3799,(R (R (R Z5848 u106 106) u112 112) u124 124)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z7018 u40 40) u104 104),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u63 (R u15 Z1573 15) 63),(R Z2671 u20 20),Z4452⟩,⟨⟨(R u65 Z450 65),(R (R (R Z7276 u40 40) u82 82) u104 104),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1899,(R u63 Z3128 63),(R (R (R Z4928 u20 20) u76 76) u84 84)⟩,⟨⟨(R u15 Z728 15),(R Z7684 u92 92),(R u15 Z728 15),(R u15 Z728 15)⟩,Z2149,Z3632,(R (R Z5271 u20 20) u84 84)⟩,⟨⟨Z1264,(R (R (R Z7830 u40 40) u104 104) u116 116),Z1264,Z1264⟩,Z2359,Z3861,(R (R (R Z6507 u40 40) u94 94) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6631 u40 40) u104 104),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1289,Z7839,Z1289,Z1289⟩,Z2364,Z3875⟩,⟨⟨Z194,(R Z7028 u116 116),Z194,Z194⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2745 113),Z4484⟩,⟨⟨Z481,(R Z7288 u82 82),Z481,Z481⟩,Z1922,Z3197,(R (R (R (R Z4934 u20 20) u76 76) u84 84) u120 120)⟩,⟨⟨(R u15 Z738 15),(R (R (R Z7712 u40 40) u94 94) u104 104),(R u15 Z738 15),(R u15 Z738 15)⟩,Z2154,Z3642,(R (R (R Z5278 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6741 u40 40) u104 104),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1307,(R (R Z2475 u40 40) u64 64),(R Z4086 u76 76)⟩,⟨⟨Z275,Z7133,Z275,Z275⟩,(R Z1759 u106 106),Z2860,(R Z4652 u106 106)⟩,⟨⟨(R u79 Z550 79),(R Z7424 u92 92),(R u79 Z550 79),(R u79 Z550 79)⟩,Z1959,Z3327,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z7741 u40 40) u104 104),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,Z2242,Z3710,(R (R (R (R Z5308 u20 20) u84 84) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6865 u40 40) u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1392 u92 92) u95 95) u123 123),(R u113 Z2532 113),(R (R Z4200 u20 20) u84 84)⟩,⟨⟨(R u79 Z328 79),(R Z7197 u82 82),(R u79 Z328 79),(R u79 Z328 79)⟩,Z1815,Z2977,(R (R Z4728 u120 120) u126 126)⟩,⟨⟨(R u15 Z634 15),(R (R (R Z7571 u40 40) u92 92) u104 104),(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R Z2025 u104 104) u111 111),Z3458,(R (R Z5210 u20 20) u84 84)⟩,⟨⟨(R Z1072 u86 86),Z7768,(R Z1072 u86 86),(R Z1072 u86 86)⟩,Z2262,Z3761,(R Z5754 u106 106)⟩⟩,⟨⟨⟨Z141,(R (R (R Z6975 u40 40) u92 92) u104 104),Z141,Z141⟩,(R u22 Z1505 22),(R u49 Z2550 49),Z4348⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R (R Z7254 u82 82) u116 116),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,Z1859,(R u63 Z3025 63),(R Z4831 u106 106)⟩,⟨⟨Z695,(R Z7647 u92 92),Z695,Z695⟩,Z2135,Z3563,(R (R (R Z5243 u20 20) u84 84) u112 112)⟩,⟨⟨(R u88 Z1156 88),Z7817,(R u88 Z1156 88),(R u88 Z1156 88)⟩,(R (R Z2347 u111 111) u125 125),Z3829,(R (R Z6075 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6645 u40 40) u104 104),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1293,(R Z7852 u116 116),Z1293,Z1293⟩,Z2368,Z3881⟩,⟨⟨(R u65 Z225 65),Z7036,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u113 (R u65 Z1705 65) 113),(R u22 Z2768 22),(R Z4510 u126 126)⟩,⟨⟨Z502,(R (R (R Z7336 u40 40) u92 92) u104 104),Z502,Z502⟩,Z1931,(R Z3201 u64 64),(R (R Z4975 u76 76) u112 112)⟩,⟨⟨(R u79 Z748 79),(R (R (R Z7716 u40 40) u94 94) u104 104),(R u79 Z748 79),(R u79 Z748 79)⟩,Z2159,Z3651,(R (R (R Z5284 u20 20) u84 84) u126 126)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z6761 u82 82) u116 116),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1324,(R (R Z2479 u40 40) u64 64),(R (R Z4112 u76 76) u120 120)⟩,⟨⟨Z288,(R (R Z7154 u40 40) u104 104),Z288,Z288⟩,(R Z1763 u106 106),(R (R (R Z2884 u24 24) u40 40) u64 64),(R (R Z4668 u106 106) u124 124)⟩,⟨⟨(R u79 Z557 79),(R Z7439 u94 94),(R u79 Z557 79),(R u79 Z557 79)⟩,Z1969,Z3359,(R (R (R Z5069 u20 20) u84 84) u112 112)⟩,⟨⟨(R Z940 u20 20),(R (R Z7750 u40 40) u104 104),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2248,Z3726,(R (R (R (R Z5312 u20 20) u84 84) u124 124) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z6875 u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1404,(R u113 Z2537 113),(R (R Z4222 u20 20) u84 84)⟩,⟨⟨(R u79 Z340 79),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u79 Z340 79),(R u79 Z340 79)⟩,Z1821,Z2984,(R (R Z4751 u20 20) u84 84)⟩,⟨⟨(R u79 Z648 79),(R (R Z7590 u40 40) u104 104),(R u79 Z648 79),(R u79 Z648 79)⟩,Z2083,Z3489,(R (R (R Z5219 u20 20) u84 84) u120 120)⟩,⟨⟨(R u22 Z1082 22),(R (R (R Z7779 u40 40) u104 104) u116 116),(R u22 Z1082 22),(R u22 Z1082 22)⟩,(R (R (R Z2292 u76 76) u106 106) u124 124),Z3765,(R Z5797 u106 106)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z7000,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1510,(R u113 Z2575 113),Z4374⟩,⟨⟨(R u65 Z434 65),(R (R Z7262 u82 82) u116 116),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1870 u104 104) u116 116),Z3086,(R (R Z4888 u106 106) u126 126)⟩,⟨⟨Z715,(R (R (R Z7660 u40 40) u92 92) u104 104),Z715,Z715⟩,Z2140,Z3582,(R (R (R Z5254 u20 20) u84 84) u112 112)⟩,⟨⟨(R u96 (R u88 Z1216 88) 96),(R (R Z7822 u40 40) u104 104),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,Z2351,Z3842,(R (R (R Z6207 u40 40) u82 82) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6716,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1298,(R (R (R Z2395 u106 106) u112 112) u126 126),(R (R Z3981 u20 20) u84 84)⟩,⟨⟨(R u65 Z237 65),(R (R Z7100 u40 40) u104 104),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1730,(R (R (R Z2801 u86 86) u120 120) u126 126),(R Z4596 u106 106)⟩,⟨⟨(R Z510 u106 106),(R (R Z7378 u40 40) u104 104),(R Z510 u106 106),(R Z510 u106 106)⟩,Z1942,(R u63 Z3241 63),(R (R (R Z5038 u76 76) u106 106) u112 112)⟩,⟨⟨(R u15 Z760 15),(R Z7725 u94 94),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2214,Z3672,(R (R (R Z5293 u20 20) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1341,(R u49 Z2524 49),Z4132⟩,⟨⟨(R Z296 u86 86),Z7158,(R Z296 u86 86),(R Z296 u86 86)⟩,Z1787,(R u49 Z2920 49),(R Z4684 u120 120)⟩,⟨⟨Z582,(R (R Z7461 u40 40) u104 104),Z582,Z582⟩,(R Z1973 u104 104),Z3399,(R Z5108 u106 106)⟩,⟨⟨(R Z965 u84 84),Z7754,(R Z965 u84 84),(R Z965 u84 84)⟩,Z2254,Z3739,(R Z5555 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6894 u40 40) u104 104),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1452,(R u49 Z2542 49),(R (R (R Z4238 u20 20) u84 84) u112 112)⟩,⟨⟨(R u79 Z346 79),(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),(R u79 Z346 79),(R u79 Z346 79)⟩,Z1828,Z2991,(R (R (R Z4777 u20 20) u84 84) u106 106)⟩,⟨⟨(R u79 Z659 79),(R (R Z7617 u40 40) u104 104),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2107,Z3498,(R (R Z5225 u20 20) u84 84)⟩,⟨⟨(R u22 Z1086 22),(R Z7794 u116 116),(R u22 Z1086 22),(R u22 Z1086 22)⟩,Z2312,Z3793,(R (R Z5832 u112 112) u120 120)⟩⟩,⟨⟨⟨Z174,Z7015,Z174,Z174⟩,(R u22 Z1520 22),(R u113 Z2636 113),Z4424⟩,⟨⟨(R u65 Z446 65),(R (R (R Z7273 u40 40) u82 82) u104 104),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1892,(R Z3093 u64 64),(R (R (R Z4924 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z723 u80 80) u94 94),(R (R (R Z7671 u40 40) u92 92) u104 104),(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,Z2144,Z3596,(R (R Z5268 u20 20) u84 84)⟩,⟨⟨Z1259,(R (R (R Z7827 u40 40) u104 104) u116 116),Z1259,Z1259⟩,Z2355,Z3854,(R (R Z6423 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6724 u40 40) u104 104),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1303,(R u63 (R u15 Z2411 15) 63),(R Z4048 u126 126)⟩,⟨⟨Z256,(R Z7127 u94 94),Z256,Z256⟩,Z1750,(R (R (R Z2805 u86 86) u120 120) u126 126),Z4632⟩,⟨⟨(R u15 Z519 15),Z7387,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1955,Z3318,(R (R (R Z5052 u76 76) u112 112) u124 124)⟩,⟨⟨(R u15 Z767 15),(R (R Z7730 u94 94) u116 116),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2230,Z3701,(R (R (R (R Z5297 u20 20) u84 84) u106 106) u126 126)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6841 u40 40) u104 104),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1367,(R u113 Z2528 113),(R Z4188 u126 126)⟩,⟨⟨(R u15 Z302 15),Z7166,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1798,(R u113 Z2947 113),(R Z4708 u126 126)⟩,⟨⟨(R u15 Z620 15),Z7481,(R u15 Z620 15),(R u15 Z620 15)⟩,Z1989,Z3434,(R Z5173 u106 106)⟩,⟨⟨Z1023,Z7762,Z1023,Z1023⟩,Z2258,Z3756,(R (R Z5571 u106 106) u126 126)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6915 u82 82),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1494 u94 94) u95 95),(R u49 Z2546 49),(R (R (R Z4250 u20 20) u84 84) u126 126)⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z7243 u82 82) u94 94),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,Z1838,(R (R (R Z3017 u106 106) u124 124) u126 126),Z4813⟩,⟨⟨Z689,(R (R (R Z7640 u92 92) u94 94) u116 116),Z689,Z689⟩,(R Z2130 u106 106),Z3536,(R (R (R Z5232 u20 20) u84 84) u120 120)⟩,⟨⟨(R u22 Z1096 22),(R (R Z7802 u40 40) u104 104),(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R (R Z2342 u111 111) u125 125),Z3800,(R Z5853 u112 112)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z7019 u40 40) u104 104) u116 116),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1659,(R u49 Z2706 49),(R Z4456 u112 112)⟩,⟨⟨(R u65 Z452 65),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1901,(R u63 Z3140 63),(R (R (R Z4929 u20 20) u76 76) u84 84)⟩,⟨⟨(R u15 Z730 15),(R (R (R Z7690 u40 40) u94 94) u104 104),(R u15 Z730 15),(R u15 Z730 15)⟩,Z2150,Z3633,(R (R (R Z5273 u20 20) u84 84) u112 112)⟩,⟨⟨Z1285,(R (R (R Z7831 u40 40) u104 104) u116 116),Z1285,Z1285⟩,Z2360,Z3866,(R Z6519 u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6635 u40 40) u104 104),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1290,(R Z7846 u116 116),Z1290,Z1290⟩,Z2365,Z3878⟩,⟨⟨(R u1 Z201 1),Z7030,(R u1 Z201 1),(R u1 Z201 1)⟩,(R u113 (R u65 Z1695 65) 113),Z2753,(R Z4488 u106 106)⟩,⟨⟨Z483,(R (R Z7290 u82 82) u116 116),Z483,Z483⟩,Z1923,(R Z3198 u64 64),(R (R (R (R Z4935 u20 20) u76 76) u84 84) u124 124)⟩,⟨⟨(R u15 Z739 15),(R (R (R Z7713 u40 40) u94 94) u104 104),(R u15 Z739 15),(R u15 Z739 15)⟩,Z2155,Z3644,(R (R (R Z5281 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6749 u82 82),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1308,(R Z2476 u40 40),(R Z4088 u76 76)⟩,⟨⟨Z282,Z7136,Z282,Z282⟩,(R Z1760 u106 106),(R (R Z2880 u40 40) u64 64),(R Z4656 u106 106)⟩,⟨⟨(R u79 Z551 79),(R (R (R Z7427 u40 40) u92 92) u104 104),(R u79 Z551 79),(R u79 Z551 79)⟩,Z1960,Z3351,(R (R Z5065 u20 20) u84 84)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z7747,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,Z2243,Z3718,(R (R (R (R Z5309 u20 20) u84 84) u112 112) u126 126)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z6866 u40 40) u104 104) u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1393 u95 95) u123 123),(R u113 Z2534 113),(R (R Z4206 u20 20) u84 84)⟩,⟨⟨(R u79 Z331 79),(R Z7198 u82 82),(R u79 Z331 79),(R u79 Z331 79)⟩,Z1817,Z2978,(R (R Z4732 u124 124) u126 126)⟩,⟨⟨(R u79 Z645 79),(R Z7577 u92 92),(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R (R Z2027 u104 104) u111 111) u119 119),Z3465,(R (R Z5212 u20 20) u84 84)⟩,⟨⟨(R Z1074 u86 86),(R (R Z7776 u40 40) u104 104),(R Z1074 u86 86),(R Z1074 u86 86)⟩,Z2264,Z3762,(R (R Z5770 u106 106) u112 112)⟩⟩,⟨⟨⟨Z150,(R Z6981 u92 92),Z150,Z150⟩,Z1507,(R u49 Z2551 49),Z4352⟩,⟨⟨Z406,(R Z7255 u82 82),Z406,Z406⟩,(R (R Z1865 u104 104) u116 116),Z3073,(R Z4842 u106 106)⟩,⟨⟨Z702,(R Z7651 u92 92),Z702,Z702⟩,Z2137,Z3572,(R (R (R Z5244 u20 20) u84 84) u120 120)⟩,⟨⟨(R u88 Z1158 88),(R (R Z7819 u40 40) u104 104),(R u88 Z1158 88),(R u88 Z1158 88)⟩,Z2348,Z3830,(R (R Z6143 u40 40) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6647 u40 40) u104 104),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1295,Z2370,Z3883⟩,⟨⟨(R u65 Z226 65),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1712,(R u22 Z2769 22),(R Z4512 u126 126)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z7346 u40 40) u94 94) u104 104),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,Z1932,(R Z3203 u64 64),(R (R Z5014 u76 76) u106 106)⟩,⟨⟨(R u79 Z751 79),(R (R (R Z7717 u40 40) u94 94) u104 104),(R u79 Z751 79),(R u79 Z751 79)⟩,Z2189,Z3661,(R (R Z5287 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6762 u82 82),(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R (R Z1336 u82 82) u92 92) u94 94),(R u49 Z2511 49),(R (R Z4116 u76 76) u124 124)⟩,⟨⟨Z291,(R (R (R Z7155 u40 40) u104 104) u116 116),Z291,Z291⟩,Z1765,(R (R (R Z2885 u24 24) u40 40) u64 64),(R (R Z4672 u106 106) u126 126)⟩,⟨⟨Z579,(R Z7440 u94 94),Z579,Z579⟩,Z1970,Z3392,(R (R (R Z5070 u20 20) u84 84) u120 120)⟩,⟨⟨(R Z941 u20 20),(R (R (R Z7751 u40 40) u104 104) u116 116),(R Z941 u20 20),(R Z941 u20 20)⟩,Z2250,Z3729,(R Z5547 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6876,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1410,(R u113 Z2538 113),(R (R (R Z4228 u20 20) u84 84) u106 106)⟩,⟨⟨(R u79 Z341 79),(R (R Z7224 u82 82) u116 116),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1822,Z2988,(R (R Z4770 u20 20) u84 84)⟩,⟨⟨(R u79 Z656 79),(R (R Z7612 u40 40) u104 104),(R u79 Z656 79),(R u79 Z656 79)⟩,Z2084,Z3493,(R (R (R Z5220 u20 20) u84 84) u124 124)⟩,⟨⟨(R u22 Z1083 22),(R (R Z7780 u40 40) u104 104),(R u22 Z1083 22),(R u22 Z1083 22)⟩,(R (R (R (R Z2294 u76 76) u106 106) u112 112) u124 124),Z3771,(R (R Z5798 u106 106) u112 112)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z7002 u40 40) u104 104),(R Z165 u20 20),(R Z165 u20 20)⟩,(R u22 Z1517 22),(R u49 Z2597 49),(R Z4396 u106 106)⟩,⟨⟨(R u65 Z437 65),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1873,Z3087,(R (R (R Z4904 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z718 u80 80) u94 94),(R (R (R Z7668 u40 40) u92 92) u104 104),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,Z2141,Z3589,(R (R (R Z5255 u20 20) u84 84) u120 120)⟩,⟨⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R (R Z7824 u40 40) u104 104) u116 116),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,Z2352,Z3847,(R (R Z6223 u82 82) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6720 u94 94),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1299,(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R Z3982 u20 20) u84 84)⟩,⟨⟨(R u65 Z238 65),(R (R (R Z7111 u40 40) u92 92) u104 104),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1735,(R (R Z2802 u86 86) u120 120),(R Z4608 u112 112)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z7380 u40 40) u104 104) u116 116),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,Z1943,(R u63 Z3244 63),(R (R (R Z5040 u76 76) u106 106) u124 124)⟩,⟨⟨(R u15 Z762 15),(R Z7726 u94 94),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2217,Z3680,(R (R (R (R Z5294 u20 20) u84 84) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1343,(R u113 Z2525 113),Z4140⟩,⟨⟨(R Z297 u86 86),Z7159,(R Z297 u86 86),(R Z297 u86 86)⟩,Z1788,(R u49 Z2921 49),(R Z4692 u126 126)⟩,⟨⟨Z585,(R (R Z7469 u40 40) u104 104),Z585,Z585⟩,(R Z1974 u104 104),Z3417,(R Z5158 u106 106)⟩,⟨⟨(R Z966 u84 84),Z7755,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2255,Z3745,(R Z5559 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z6905 u82 82) u92 92),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1469,(R u49 Z2543 49),(R (R (R Z4242 u20 20) u84 84) u120 120)⟩,⟨⟨Z353,(R (R Z7237 u82 82) u92 92),Z353,Z353⟩,Z1832,(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R (R Z4780 u20 20) u84 84) u112 112)⟩,⟨⟨(R u79 Z660 79),Z7629,(R u79 Z660 79),(R u79 Z660 79)⟩,Z2108,Z3500,(R (R Z5226 u20 20) u84 84)⟩,⟨⟨(R u22 Z1093 22),(R (R Z7797 u40 40) u104 104),(R u22 Z1093 22),(R u22 Z1093 22)⟩,Z2313,Z3794,(R (R Z5843 u106 106) u112 112)⟩⟩,⟨⟨⟨Z180,(R (R Z7016 u40 40) u104 104),Z180,Z180⟩,(R u63 (R u15 Z1569 15) 63),Z2664,(R Z4444 u106 106)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1894,(R Z3094 u64 64),(R (R (R Z4925 u20 20) u76 76) u84 84)⟩,⟨⟨(R u15 Z726 15),(R (R (R Z7672 u40 40) u92 92) u104 104),(R u15 Z726 15),(R u15 Z726 15)⟩,Z2145,Z3613,(R (R Z5269 u20 20) u84 84)⟩,⟨⟨Z1260,(R (R Z7828 u40 40) u104 104),Z1260,Z1260⟩,Z2357,Z3858,(R (R (R Z6467 u40 40) u92 92) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6727,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1304,(R u63 (R u15 Z2417 15) 63),(R (R (R Z4054 u20 20) u76 76) u84 84)⟩,⟨⟨(R u22 Z261 22),(R (R Z7130 u40 40) u104 104),(R u22 Z261 22),(R u22 Z261 22)⟩,Z1751,(R u63 Z2814 63),(R Z4636 u112 112)⟩,⟨⟨(R u15 Z524 15),(R Z7389 u116 116),(R u15 Z524 15),(R u15 Z524 15)⟩,Z1956,Z3320,(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z7731 u94 94) u116 116),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,(R (R Z2238 u111 111) u123 123),Z3703,(R (R (R Z5299 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z6849 u40 40) u104 104),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1381,(R u113 Z2529 113),(R (R Z4194 u20 20) u84 84)⟩,⟨⟨(R u15 Z308 15),Z7169,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1800,(R u113 Z2958 113),(R (R Z4712 u112 112) u120 120)⟩,⟨⟨(R u15 Z621 15),Z7484,(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z2001 u40 40),Z3452,(R (R Z5174 u106 106) u112 112)⟩,⟨⟨(R u22 Z1025 22),Z7764,(R u22 Z1025 22),(R u22 Z1025 22)⟩,Z2259,Z3758,(R Z5577 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z6925 u40 40) u104 104),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u49 Z2547 49),(R (R (R Z4252 u20 20) u84 84) u126 126)⟩,⟨⟨(R u88 Z382 88),(R (R Z7244 u82 82) u94 94),(R u88 Z382 88),(R u88 Z382 88)⟩,Z1846,(R u63 Z3019 63),(R Z4819 u106 106)⟩,⟨⟨Z690,(R (R Z7642 u92 92) u94 94),Z690,Z690⟩,(R Z2131 u106 106),Z3553,(R (R (R Z5233 u20 20) u84 84) u124 124)⟩,⟨⟨(R (R u22 Z1099 22) u24 24),Z7811,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,(R Z2343 u111 111),Z3823,(R (R Z5858 u112 112) u124 124)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z7020 u40 40) u104 104),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,(R u49 (R u1 Z1669 1) 49),(R u49 Z2719 49),(R Z4460 u120 120)⟩,⟨⟨Z459,(R (R Z7284 u82 82) u116 116),Z459,Z459⟩,Z1905,Z3194,(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106)⟩,⟨⟨(R u15 Z731 15),(R Z7695 u94 94),(R u15 Z731 15),(R u15 Z731 15)⟩,Z2151,Z3637,(R (R (R Z5274 u20 20) u84 84) u120 120)⟩,⟨⟨Z1286,(R (R Z7832 u40 40) u104 104),Z1286,Z1286⟩,Z2361,Z3868,(R (R Z6543 u40 40) u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z6639 u40 40) u104 104),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1291,Z7848,Z1291,Z1291⟩,Z2366,Z3879⟩,⟨⟨(R u1 Z213 1),(R Z7034 u116 116),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u113 (R u65 Z1701 65) 113),(R u22 Z2757 22),(R Z4500 u112 112)⟩,⟨⟨Z484,(R (R Z7291 u82 82) u116 116),Z484,Z484⟩,Z1924,(R Z3199 u64 64),(R (R (R (R Z4936 u20 20) u76 76) u84 84) u126 126)⟩,⟨⟨(R u15 Z741 15),(R (R (R Z7714 u40 40) u94 94) u104 104),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2156,Z3645,(R (R (R Z5282 u20 20) u84 84) u120 120)⟩⟩,⟨⟨⟨Z35,(R (R Z6753 u82 82) u94 94),Z35,Z35⟩,Z1310,(R Z2477 u64 64),(R (R Z4096 u76 76) u106 106)⟩,⟨⟨Z284,(R (R Z7145 u40 40) u104 104),Z284,Z284⟩,Z1761,(R (R Z2881 u24 24) u64 64),(R (R Z4660 u106 106) u112 112)⟩,⟨⟨(R u79 Z555 79),(R Z7433 u92 92),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1967,Z3352,(R (R (R Z5066 u20 20) u84 84) u106 106)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z7748 u40 40) u104 104),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,Z2245,Z3719,(R (R (R (R Z5310 u20 20) u84 84) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z6867 u40 40) u104 104),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1397,(R u113 Z2535 113),(R (R Z4208 u20 20) u84 84)⟩,⟨⟨(R u79 Z334 79),(R (R Z7215 u82 82) u92 92),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1818,Z2979,(R (R (R Z4734 u20 20) u76 76) u84 84)⟩,⟨⟨(R u79 Z646 79),(R (R (R Z7581 u40 40) u94 94) u104 104),(R u79 Z646 79),(R u79 Z646 79)⟩,(R (R (R Z2028 u104 104) u111 111) u119 119),Z3467,(R (R (R Z5215 u20 20) u84 84) u106 106)⟩,⟨⟨Z1075,(R (R Z7777 u40 40) u104 104),Z1075,Z1075⟩,(R (R (R Z2290 u76 76) u106 106) u112 112),Z3763,(R (R Z5772 u106 106) u124 124)⟩⟩,⟨⟨⟨Z159,(R (R (R Z6985 u40 40) u94 94) u104 104),Z159,Z159⟩,(R u22 Z1508 22),(R u113 Z2572 113),(R Z4356 u112 112)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u1 Z415 1),(R u1 Z415 1)⟩,(R (R Z1867 u104 104) u116 116),Z3080,(R Z4879 u112 112)⟩,⟨⟨Z704,(R (R (R Z7653 u40 40) u92 92) u104 104),Z704,Z704⟩,Z2138,Z3575,(R (R (R Z5245 u20 20) u84 84) u124 124)⟩,⟨⟨(R u88 Z1161 88),(R (R (R Z7820 u40 40) u104 104) u116 116),(R u88 Z1161 88),(R u88 Z1161 88)⟩,Z2349,Z3831,(R (R Z6187 u82 82) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6651 u40 40) u104 104),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1296,Z2373,Z3885⟩,⟨⟨(R u65 Z227 65),(R (R Z7061 u40 40) u104 104),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1723,(R u22 Z2773 22),(R Z4576 u112 112)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z7355 u40 40) u104 104),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,Z1934,(R u63 Z3237 63),(R (R Z5017 u76 76) u112 112)⟩,⟨⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R Z7722 u94 94),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,Z2191,Z3663,(R (R (R Z5290 u20 20) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6782 u94 94),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1339 u82 82) u94 94),(R u49 Z2515 49),(R (R Z4120 u76 76) u126 126)⟩,⟨⟨(R Z294 u86 86),(R (R Z7156 u40 40) u104 104),(R Z294 u86 86),(R Z294 u86 86)⟩,Z1782,Z2912,Z4676⟩,⟨⟨Z580,(R Z7442 u94 94),Z580,Z580⟩,(R Z1971 u104 104),Z3394,(R (R (R Z5071 u20 20) u84 84) u124 124)⟩,⟨⟨Z961,(R (R Z7752 u40 40) u104 104),Z961,Z961⟩,Z2252,Z3733,(R Z5552 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6881 u116 116),(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1420 u20 20) u32 32),(R u113 Z2540 113),(R (R Z4236 u20 20) u84 84)⟩,⟨⟨(R u79 Z343 79),(R Z7226 u82 82),(R u79 Z343 79),(R u79 Z343 79)⟩,Z1826,Z2989,(R (R Z4774 u20 20) u84 84)⟩,⟨⟨(R u79 Z657 79),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u79 Z657 79),(R u79 Z657 79)⟩,Z2104,Z3495,(R (R Z5222 u20 20) u84 84)⟩,⟨⟨(R u22 Z1084 22),(R (R Z7781 u40 40) u104 104),(R u22 Z1084 22),(R u22 Z1084 22)⟩,Z2295,Z3773,(R Z5807 u112 112)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z7006 u116 116),(R Z166 u20 20),(R Z166 u20 20)⟩,(R u22 Z1518 22),(R u49 Z2598 49),(R Z4418 u126 126)⟩,⟨⟨(R u65 Z440 65),(R Z7267 u82 82),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1885,Z3091,(R (R (R Z4922 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R (R (R Z7669 u40 40) u92 92) u104 104),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,Z2142,Z3593,(R (R (R Z5256 u20 20) u84 84) u124 124)⟩,⟨⟨Z1235,(R (R Z7825 u40 40) u104 104),Z1235,Z1235⟩,Z2353,Z3848,Z6315⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6722,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1301,(R (R Z2399 u106 106) u126 126),(R Z4024 u106 106)⟩,⟨⟨(R u65 Z239 65),(R Z7117 u92 92),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1736,(R (R (R Z2803 u86 86) u120 120) u126 126),(R Z4620 u126 126)⟩,⟨⟨Z512,(R (R Z7381 u40 40) u104 104),Z512,Z512⟩,Z1944,(R (R u63 Z3247 63) u64 64),(R (R Z5043 u76 76) u112 112)⟩,⟨⟨(R u15 Z763 15),(R Z7728 u94 94),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2219,Z3697,(R (R (R (R Z5295 u20 20) u84 84) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6837 u94 94),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1363,(R u113 Z2526 113),(R Z4164 u106 106)⟩,⟨⟨(R Z298 u86 86),Z7162,(R Z298 u86 86),(R Z298 u86 86)⟩,Z1789,(R u49 Z2932 49),(R Z4696 u112 112)⟩,⟨⟨Z587,(R (R Z7472 u40 40) u104 104),Z587,Z587⟩,(R Z1976 u104 104),Z3418,Z5160⟩,⟨⟨(R Z967 u84 84),Z7758,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2256,Z3746,(R Z5567 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6906 u82 82) u94 94),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1470,(R u49 Z2544 49),(R (R (R Z4246 u20 20) u84 84) u124 124)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z7239 u82 82) u94 94),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,Z1833,(R (R Z3013 u124 124) u126 126),(R (R (R Z4782 u20 20) u84 84) u124 124)⟩,⟨⟨Z671,(R (R (R (R Z7636 u40 40) u92 92) u94 94) u104 104),Z671,Z671⟩,Z2109,Z3505,(R (R (R Z5228 u20 20) u84 84) u106 106)⟩,⟨⟨(R u22 Z1094 22),(R (R Z7799 u40 40) u104 104),(R u22 Z1094 22),(R u22 Z1094 22)⟩,Z2318,Z3797,(R (R Z5845 u106 106) u124 124)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z7017 u40 40) u104 104),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,(R u63 (R u15 Z1572 15) 63),(R Z2670 u20 20),Z4448⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1896,(R u63 Z3127 63),(R (R (R Z4927 u20 20) u76 76) u84 84)⟩,⟨⟨(R u15 Z727 15),(R Z7681 u92 92),(R u15 Z727 15),(R u15 Z727 15)⟩,Z2146,Z3620,(R (R (R Z5270 u20 20) u84 84) u106 106)⟩,⟨⟨Z1262,(R (R Z7829 u40 40) u104 104),Z1262,Z1262⟩,Z2358,Z3860,(R Z6499 u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6728 u116 116),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1305,(R u63 (R u15 Z2420 15) 63),(R Z4072 u76 76)⟩,⟨⟨(R u22 Z263 22),Z7131,(R u22 Z263 22),(R u22 Z263 22)⟩,Z1754,(R u63 Z2815 63),(R Z4640 u120 120)⟩,⟨⟨(R u15 Z525 15),Z7390,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1957,Z3324,(R (R Z5059 u20 20) u84 84)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7732 u94 94),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R (R Z2240 u111 111) u123 123),Z3704,(R (R (R Z5303 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6863 u40 40) u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1389 u92 92) u95 95) u123 123),(R u113 Z2530 113),(R (R Z4196 u20 20) u84 84)⟩,⟨⟨(R u15 Z309 15),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u15 Z309 15),(R u15 Z309 15)⟩,Z1813,Z2965,(R (R Z4716 u112 112) u124 124)⟩,⟨⟨(R u15 Z622 15),Z7485,(R u15 Z622 15),(R u15 Z622 15)⟩,(R Z2002 u40 40),Z3455,(R Z5183 u112 112)⟩,⟨⟨(R Z1070 u86 86),Z7765,(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2260,Z3759,(R Z5580 u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6939 u40 40) u104 104),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1496 u94 94) u95 95) u125 125),(R u49 Z2548 49),Z4320⟩,⟨⟨(R u88 Z385 88),(R (R Z7247 u82 82) u94 94),(R u88 Z385 88),(R u88 Z385 88)⟩,Z1848,(R u63 Z3023 63),(R Z4822 u112 112)⟩,⟨⟨Z691,(R Z7643 u92 92),Z691,Z691⟩,(R Z2133 u106 106),Z3560,(R (R (R Z5234 u20 20) u84 84) u126 126)⟩,⟨⟨Z1129,Z7814,Z1129,Z1129⟩,(R (R Z2344 u111 111) u125 125),Z3826,(R (R Z6003 u40 40) u104 104)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z7021 u40 40) u104 104),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2732 113),(R Z4468 u126 126)⟩,⟨⟨Z472,(R Z7285 u82 82),Z472,Z472⟩,Z1919,Z3195,(R (R (R Z4931 u20 20) u76 76) u84 84)⟩,⟨⟨(R u15 Z732 15),(R Z7696 u94 94),(R u15 Z732 15),(R u15 Z732 15)⟩,Z2152,Z3639,(R (R (R Z5275 u20 20) u84 84) u124 124)⟩,⟨⟨Z1287,Z7836,Z1287,Z1287⟩,Z2362,Z3873,(R (R Z6575 u40 40) u104 104)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14739 ok14739)
