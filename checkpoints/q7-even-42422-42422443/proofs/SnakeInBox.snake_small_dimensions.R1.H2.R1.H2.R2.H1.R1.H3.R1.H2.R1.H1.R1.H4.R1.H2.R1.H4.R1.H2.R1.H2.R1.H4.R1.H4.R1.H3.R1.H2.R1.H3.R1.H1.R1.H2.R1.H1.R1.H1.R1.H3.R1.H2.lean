import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s38060 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 7748461248061741924360) (lf 57349)) (node (lf 2214830097) (lf 95663149309998) (lf 8560280133385698639910) (lf 2214830097)) (node (lf 125358017388738) (lf 8855355975473992138780) (lf 125358017388738) (lf 125358017388738)) (node (lf 7315693605) (lf 123151745450056) (lf 7315693605) (lf 7315693605))) (node (node (lf 9740205152083120300038) (lf 3506497) (lf 8117450174931155845132) (lf 9740205152083120300038)) (node (lf 1053937981793255562) (lf 1135009371618508858) (lf 8117477220718175928376) (lf 1053937981793255562)) (node (lf 120960038027460) (lf 136347495497768) (lf 120960038027460) (lf 120960038027460)) (node (lf 7584211051) (lf 1004400582565707784) (lf 7584211051) (lf 7584211051))) (node (node (lf 9731956873) (lf 3309929) (lf 115458653700116) (lf 9731956873)) (node (lf 3825639461) (lf 1080981571400237142) (lf 118760812511306) (lf 3825639461)) (node (lf 9076798002144061571270) (lf 7896044232040197341236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9298276040563618513076) (lf 122606955888682) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14563942537) (lf 878297595318222876) (lf 13288128548) (lf 14563942537)) (node (lf 3959840811) (lf 981863889644453904) (lf 3959840811) (lf 3959840811)) (node (lf 139103322218715) (lf 9150503894947532996662) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846250203) (lf 1098997069152944216) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1335431) (lf 3178773) (lf 909801898767892488) (lf 1335431)) (node (lf 303139) (lf 918841538447507508) (lf 111062083518506) (lf 303139)) (node (lf 8486466157489704943750) (lf 864786790262095912) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 1135043453861691464) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624369291) (lf 3162443) (lf 8117513225325939146764) (lf 13624369291)) (node (lf 11142328850567594852390) (lf 1008913531800387648) (lf 8560280143281303289912) (lf 11142328850567594852390)) (node (lf 8781650092016033906830) (lf 123151745450024) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040714415) (lf 1004400582834143244) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 3252619) (lf 9003001981259928535060) (lf 14161207443)) (node (lf 1098979476296319124) (lf 1135043458626453624) (lf 14496399448) (lf 1098979476296319124)) (node (lf 12691900403601495457864) (lf 1008905279020531764) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 16577781943) (lf 1004418177973239864) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698127515) (lf 89620667334684) (lf 16375513124) (lf 14698127515)) (node (lf 8389140539) (lf 981870486713860124) (lf 8389140539) (lf 8389140539)) (node (lf 794719) (lf 9298077849736501100602) (lf 794719) (lf 794719)) (node (lf 139105000128732) (lf 630578721870413832) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 1044909887589253128) (lf 4630683653)) (node (lf 88859811084653856798556166) (lf 107214598111286) (lf 9002839868166017318962) (lf 88859811084653856798556166)) (node (lf 58829979639883) (lf 864791188308672552) (lf 58829979639883) (lf 58829979639883)) (node (lf 108807751456828358694338600) (lf 9298276018015710412876) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 112710479093893) (lf 3293523) (lf 1098959680723779604) (lf 112710479093893)) (node (lf 16107700398) (lf 123158389325896) (lf 118760409858116) (lf 16107700398)) (node (lf 64327403610195) (lf 6715425586424339398702) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846332147) (lf 1004403881905946644) (lf 16846332147) (lf 16846332147))) (node (node (lf 99516339626131) (lf 3441023) (lf 990885382684229668) (lf 99516339626131)) (node (lf 135801968418983) (lf 1134986279256391696) (lf 1098993765584830546) (lf 135801968418983)) (node (lf 121510733373595) (lf 981883680853753908) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905775554793) (lf 1098986074036666436) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121506840682645) (lf 107214866432040) (lf 765703203366191142) (lf 121506840682645)) (node (lf 1024029) (lf 8043591149838238384156) (lf 1024029) (lf 1024029)) (node (lf 1013431976714764448) (lf 1116998268757803072) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2056383) (lf 945830694041714696) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13355786375) (lf 3195187) (lf 6789149493632830849036) (lf 13355786375)) (node (lf 31338833158153) (lf 107214866546746) (lf 9002983983354093436978) (lf 31338833158153)) (node (lf 59928551710789) (lf 918839882200645672) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943819) (lf 9150593984532266614870) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892722831) (lf 3318163) (lf 8560117993903508357140) (lf 13892722831)) (node (lf 133603213615283) (lf 1135019269370642508) (lf 1044942872938086468) (lf 133603213615283)) (node (lf 64327135043605) (lf 1008901980485746734) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306045013) (lf 778276) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 12282159239) (lf 107212047974416) (lf 945857082320945188) (lf 12282159239)) (node (lf 66524279119913) (lf 7084387473004291375120) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398294557) (lf 9298239976024551850036) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445854497302812360888) (lf 884799) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1319067) (lf 131952334995496) (lf 107763280150566) (lf 1319067)) (node (lf 565315) (lf 9150449837458353291292) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 9298140903429819285568) (lf 1892547) (lf 1892547)) (node (lf 8657969249) (lf 9002758780282980319240) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 548869) (lf 3482023) (lf 828737105475076104) (lf 548869)) (node (lf 6509830161) (lf 1008913530592428078) (lf 9002812842170206535722) (lf 6509830161)) (node (lf 1026932878448541828) (lf 1008892084881096732) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443580645) (lf 981902372551442504) (lf 16443580645) (lf 16443580645))) (node (node (lf 79174032212100) (lf 3195205) (lf 108861046964236) (lf 79174032212100)) (node (lf 2885984269) (lf 918839888039215168) (lf 120958627840056) (lf 2885984269)) (node (lf 990904631520952460) (lf 963882476215304232) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7449960527) (lf 1004410478170505224) (lf 7449960527) (lf 7449960527))) (node (node (lf 10805715081) (lf 3285391) (lf 9932996628) (lf 10805715081)) (node (lf 64325255864357) (lf 1080983768276009050) (lf 134153975529546) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 9297996781644673400884) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1135043461982748852) (lf 1004410480989077554) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 972865490509791368) (lf 878301993364799516) (lf 1044943972181000228) (lf 972865490509791368)) (node (lf 102816351084699) (lf 9298140877041540218896) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766813) (lf 9150593966940080570422) (lf 139103053766813) (lf 139103053766813)) (node (lf 2072701) (lf 1099005865245966440) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3326229) (lf 127552476479496) (lf 1597579)) (node (lf 1368227) (lf 981883680853491747) (lf 11409391658) (lf 1368227)) (node (lf 57730333745223) (lf 1116988373152940072) (lf 57730333745223) (lf 57730333745223)) (node (lf 15503777959) (lf 1008918473160163404) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143932939) (lf 3391821) (lf 990868891083964428) (lf 42333143932939)) (node (lf 11745452175) (lf 1135012670153392192) (lf 1098979471933669432) (lf 11745452175)) (node (lf 47834460741651) (lf 1008923970718318632) (lf 47834460741651) (lf 47834460741651)) (node (lf 1657395039200723052) (lf 1004410478438940684) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 801731996492808228) (lf 7748434236364146507923)) (node (lf 1499191) (lf 702640711539064848) (lf 134155183489116) (lf 1499191)) (node (lf 16711950553) (lf 7600977391653600460852) (lf 16711950553) (lf 16711950553)) (node (lf 66528440393833) (lf 122607895412792) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698111115) (lf 1008913529384468508) (lf 1098993765584617508) (lf 14698111115)) (node (lf 483357) (lf 1134992876326158364) (lf 483357) (lf 483357)) (node (lf 1843423) (lf 1116994970223018042) (lf 1843423) (lf 1843423)) (node (lf 1056879) (lf 81372987424776) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13221568645) (lf 3457321) (lf 765688905285795852) (lf 13221568645)) (node (lf 127005338427527) (lf 107214598209590) (lf 9002902918560800620594) (lf 127005338427527)) (node (lf 99740291233316286277107722) (lf 1008906378532012072) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136905372803301) (lf 1008923970718318676) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 918820095555379338) (lf 3408215) (lf 9002758786880050085908) (lf 918820095555379338)) (node (lf 16107700368) (lf 136347495497795) (lf 134153572876356) (lf 16107700368)) (node (lf 51132995624981) (lf 8264952088618760306734) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 14966489108) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339626117) (lf 878287698908119056) (lf 891810587452260388) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 6715425569931664982032) (lf 9003056064037875679324) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 1135006070466052148) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775325369) (lf 1004418178912763974) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8117288054694580748428) (lf 13086818344) (lf 7969795171841569341478) (lf 8117288054694580748428)) (node (lf 516151) (lf 7084369465202851627036) (lf 516151) (lf 516151)) (node (lf 843877) (lf 9298077853035035983936) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 74774038741000) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355901063) (lf 3359031) (lf 7305676342096147333132) (lf 13355901063)) (node (lf 10920724715757726105608) (lf 927848738104918074) (lf 7748515317645549535288) (lf 10920724715757726105608)) (node (lf 59928551710733) (lf 981890277923356712) (lf 59928551710733) (lf 59928551710733)) (node (lf 15772246187) (lf 9298167939321234718810) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706439) (lf 3473761) (lf 7748515297854340235284) (lf 13892706439)) (node (lf 8929061900174174208146) (lf 1008919579315667022) (lf 115462009143366) (lf 8929061900174174208146)) (node (lf 47834326425623) (lf 7084369478396991160372) (lf 47834326425623) (lf 47834326425623)) (node (lf 112434676557187077582258228) (lf 122610311200804) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12416376981) (lf 107212048072720) (lf 101162317971492) (lf 12416376981)) (node (lf 106115288719541) (lf 864770298124697616) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332555767885) (lf 7527136373262611120182) (lf 53332555767885) (lf 53332555767885)) (node (lf 9445854496202495295672) (lf 16375513151) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1826977) (lf 138549404860456) (lf 108862791794726) (lf 1826977)) (node (lf 1614019) (lf 85767544700956) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 9150666030031676768320) (lf 1925283) (lf 1925283)) (node (lf 17249050865) (lf 93467615510536) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293449) (lf 7748515291257270468616) (lf 77978150488493595035746308)) (node (lf 12953329821) (lf 1135014320159031342) (lf 828755797172748330) (lf 12953329821)) (node (lf 98531217785703672605851654) (lf 8265123215508996046876) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1080983764853276744) (lf 1892455) (lf 1892455))) (node (node (lf 80396297311661228071944203) (lf 3342661) (lf 8117477196528920117260) (lf 80396297311661228071944203)) (node (lf 7315218445) (lf 105564055699520) (lf 7969939296925250109496) (lf 7315218445)) (node (lf 12322920488879339945998) (lf 1117004865827602472) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 14966390792) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570207763) (lf 3457393) (lf 8560235087493820203028) (lf 5570207763)) (node (lf 7852171285) (lf 1080987066810892384) (lf 9003056054142271029322) (lf 7852171285)) (node (lf 66526426882133) (lf 7896071253637961613364) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 122607492759602) (lf 7986667575) (lf 7986667575))) (node (node (lf 972878685320413320) (lf 878307490923020316) (lf 972888576092618788) (lf 972878685320413320)) (node (lf 855786745484361882) (lf 810733698323644444) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 139103053652125) (lf 8265006138411358617658) (lf 139103053652125) (lf 139103053652125)) (node (lf 8389501021) (lf 630578717038575624) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 872488965) (lf 3473695) (lf 8117513223126915891208) (lf 872488965)) (node (lf 2751766533) (lf 1080971125033140276) (lf 990885383758381098) (lf 2751766533)) (node (lf 48933166948361) (lf 918833285130780712) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454227497) (lf 8265105227498765598796) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5167521805) (lf 3408207) (lf 882786895388770324) (lf 5167521805)) (node (lf 131403384971407) (lf 5637734435) (lf 7969885260326791331908) (lf 131403384971407)) (node (lf 102158438020455122562727954) (lf 1080983764853276712) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952553) (lf 945860934504169484) (lf 17248952553) (lf 17248952553))) (node (node (lf 10182836931262867980292) (lf 3219847) (lf 945847186716147748) (lf 10182836931262867980292)) (node (lf 93696104730989123407757334) (lf 810727101253877776) (lf 8117540285406610391122) (lf 93696104730989123407757334)) (node (lf 67626072694859) (lf 8265060178308352278580) (lf 67626072694859) (lf 67626072694859)) (node (lf 66528305946681) (lf 1004413780731969604) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1946329101) (lf 1134996726765027356) (lf 1098997064119549988) (lf 1946329101)) (node (lf 4362510365) (lf 783712102706954268) (lf 4362510365) (lf 4362510365)) (node (lf 1843297) (lf 9150593969139103825978) (lf 1843297) (lf 1843297)) (node (lf 2105595) (lf 747672307484622856) (lf 2105595) (lf 2105595)))) (node (node (node (lf 882786900221427845) (lf 3309867) (lf 909804095509135372) (lf 882786900221427845)) (node (lf 1035927981061849222) (lf 1080963977066709046) (lf 11946262578) (lf 1035927981061849222)) (node (lf 120410416439435) (lf 102259413696552) (lf 120410416439435) (lf 120410416439435)) (node (lf 136355080093924) (lf 1135026961187029076) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1140973579) (lf 3539287) (lf 97866467393556) (lf 1140973579)) (node (lf 63225610018867) (lf 927853686511222860) (lf 945863681135755332) (lf 63225610018867)) (node (lf 51133264076869) (lf 864786791604420654) (lf 51133264076869) (lf 51133264076869)) (node (lf 9224480056519836713138) (lf 122607492284452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5838659603) (lf 878300893047848976) (lf 972875381952888868) (lf 5838659603)) (node (lf 35737953558581) (lf 810727103401459728) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 9298122882434240004148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905641238745) (lf 122609103372362) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 990879889489035404) (lf 113262784528424) (lf 7305739406784581795878) (lf 990879889489035404)) (node (lf 1564855) (lf 7084387479601361141788) (lf 1564855) (lf 1564855)) (node (lf 106994141370981130044981282) (lf 981890277923520576) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 6789149491433807593480) (lf 2105473) (lf 2105473)))) (node (node (node (lf 22541129293831) (lf 3522871) (lf 8560054939110678544396) (lf 22541129293831)) (node (lf 1400875) (lf 981886984287633466) (lf 882806689282687032) (lf 1400875)) (node (lf 59929625468941) (lf 1135012667535654952) (lf 59929625468941) (lf 59929625468941)) (node (lf 8389501035) (lf 9298276029010826690656) (lf 8389501035) (lf 8389501035))) (node (node (lf 10035172900632860393480) (lf 3162467) (lf 882786898073387028) (lf 10035172900632860393480)) (node (lf 31339638579237) (lf 117660831105108) (lf 13288439878) (lf 31339638579237)) (node (lf 119311441748167) (lf 7896026217641687826484) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104933028083) (lf 12819152934) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14564139159) (lf 1008913528579162128) (lf 13153894436) (lf 14564139159)) (node (lf 136902151184567) (lf 9150449830861283524624) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332555702301) (lf 9150449851752004452406) (lf 53332555702301) (lf 53332555702301)) (node (lf 8255332411) (lf 1004421478253002834) (lf 8255332411) (lf 8255332411))) (node (node (lf 1826971) (lf 878301994572759086) (lf 118758396592166) (lf 1826971)) (node (lf 1613893) (lf 1080949679992668188) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 963882476215304264) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018081) (lf 7305712368694143107080) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1335429) (lf 3440913) (lf 9002893888271801679880) (lf 1335429)) (node (lf 1843361) (lf 878304193998700596) (lf 882798992701292586) (lf 1843361)) (node (lf 1035945575865442498) (lf 9298167905236374257692) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040927463) (lf 1117015860944044104) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 3293511) (lf 120955675049996) (lf 13624254603)) (node (lf 892941) (lf 981891934036115520) (lf 9002956965054864048184) (lf 892941)) (node (lf 1071978770998051014) (lf 1117005965339246632) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040943823) (lf 122604674187272) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403094675) (lf 3178869) (lf 8560262109091584475156) (lf 10403094675)) (node (lf 134702322573461) (lf 1135030264486920288) (lf 14093746258) (lf 134702322573461)) (node (lf 53332287332425) (lf 918833285130944564) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130743) (lf 1004411580903374904) (lf 16712130743) (lf 16712130743))) (node (node (lf 6107389979) (lf 918823944650850332) (lf 14496235556) (lf 6107389979)) (node (lf 9224227823600260169882) (lf 85766739132444) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9298167940976811278492) (lf 1080966172667084858) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 1153060609606975708) (lf 7453115184498247565320) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 8560262102494514708488) (lf 1409392645)) (node (lf 1368103) (lf 1135014320561684532) (lf 7748461271151486107698) (lf 1368103)) (node (lf 12101532535098123517960) (lf 1008905279020367912) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 62129453998121) (lf 8855446073854818779212) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112710479093899) (lf 3539279) (lf 972858889278357524) (lf 112710479093899)) (node (lf 16174817455) (lf 117660831105096) (lf 7748542345840383574084) (lf 16174817455)) (node (lf 1089990970752647314) (lf 1135030259721961512) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7852679251) (lf 105012756578316) (lf 7852679251) (lf 7852679251))) (node (node (lf 83418980840616371454885892) (lf 3506557) (lf 882798990016725028) (lf 83418980840616371454885892)) (node (lf 135802102669491) (lf 79170474672144) (lf 990907373990936658) (lf 135802102669491)) (node (lf 121510733439179) (lf 8265069185507607035956) (lf 121510733439179) (lf 121510733439179)) (node (lf 113643749955258445950812216) (lf 1004418178778546244) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 86322065875085) (lf 107214463729704) (lf 1099005860212703268) (lf 86322065875085)) (node (lf 8389140509) (lf 810733699665920028) (lf 8389140509) (lf 8389140509)) (node (lf 12987084341976450695200) (lf 963875879145504832) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105535) (lf 882780298319003656) (lf 2105535) (lf 2105535)))) (node (node (node (lf 4765048839) (lf 3457327) (lf 990868890009763852) (lf 4765048839)) (node (lf 57727112241189) (lf 1135014320695902262) (lf 8560235103986494619698) (lf 57727112241189)) (node (lf 8634058123378647646346) (lf 1080966172666970152) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449976939) (lf 1117024657037197396) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301985295) (lf 3473755) (lf 101165002326036) (lf 5301985295)) (node (lf 92487031319405306755432466) (lf 1008918479804039244) (lf 9002983993249698086980) (lf 92487031319405306755432466)) (node (lf 64327403610133) (lf 95663149350958) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329415253) (lf 122608700391460) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1499287) (lf 878304191582781456) (lf 1098976173398310948) (lf 1499287)) (node (lf 66524816023607) (lf 9150395787665754980368) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725987057755) (lf 8855446060660679245876) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956185273) (lf 14966997074) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 221207) (lf 119857706909736) (lf 8560118003799113007142) (lf 221207)) (node (lf 12953526433) (lf 864776895194464284) (lf 12953526433) (lf 12953526433)) (node (lf 1876163) (lf 1135012667535818816) (lf 1876163) (lf 1876163)) (node (lf 8658067521) (lf 7969741112153366380552) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 9740061023700435124228) (lf 3350935) (lf 828739304498331660) (lf 9740061023700435124228)) (node (lf 129205167055019) (lf 1080966176089964602) (lf 7969885253729721565240) (lf 129205167055019)) (node (lf 121509793849541) (lf 117653516124200) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584194637) (lf 105012487553032) (lf 7584194637) (lf 7584194637))) (node (node (lf 1224996691971784712) (lf 3309923) (lf 7969885233938512265236) (lf 1224996691971784712)) (node (lf 7852171315) (lf 136352529055828) (lf 972886378411655238) (lf 7852171315)) (node (lf 119311441649815) (lf 7084387492795500675124) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028021) (lf 882810541734133802) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12416360585) (lf 1135014318145765392) (lf 1044942872669356068) (lf 12416360585)) (node (lf 16711622837) (lf 1080943082922901520) (lf 16711622837) (lf 16711622837)) (node (lf 68725718556701) (lf 1080963973643829302) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599003) (lf 122609640243282) (lf 16980599003) (lf 16980599003))) (node (node (lf 1564815) (lf 107214061240366) (lf 7969939287029645459494) (lf 1564815)) (node (lf 97926681079912863791333380) (lf 918820091528314908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 1135019264605519944) (lf 7047258181) (lf 7047258181)) (node (lf 17248821441) (lf 8117369107938839773192) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 7969822176946659196936) (lf 90117)) (node (lf 4362346525) (lf 107214061338670) (lf 1044926380263669798) (lf 4362346525)) (node (lf 112163408068740) (lf 9150503880653881835548) (lf 112163408068740) (lf 112163408068740)) (node (lf 7852564549) (lf 131948912214088) (lf 7852564549) (lf 7852564549))) (node (node (lf 9740205152083120300036) (lf 3522881) (lf 8560172032700990390284) (lf 9740205152083120300036)) (node (lf 1053944578863022218) (lf 1135014320964337722) (lf 909828287046959160) (lf 1053944578863022218)) (node (lf 990904631520952460) (lf 138546787188776) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211047) (lf 860288693024784392) (lf 7584211047) (lf 7584211047))) (node (node (lf 88520417976457) (lf 3178861) (lf 118757188632596) (lf 88520417976457)) (node (lf 3825639445) (lf 1117010368419266646) (lf 120959835799626) (lf 3825639445)) (node (lf 8191327264458147414166) (lf 8043618184630142189620) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1135043461982863540) (lf 860288695843356722) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 14564139169) (lf 810737553593761820) (lf 945864778902454308) (lf 14564139169)) (node (lf 8254873651) (lf 1080943082922999824) (lf 8254873651) (lf 8254873651)) (node (lf 123709890977949) (lf 1080963973643927606) (lf 123709890977949) (lf 123709890977949)) (node (lf 16846250171) (lf 1099000919121363032) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597575) (lf 3195157) (lf 115457848393736) (lf 1597575)) (node (lf 319523) (lf 927848737702264884) (lf 909820590465564714) (lf 319523)) (node (lf 48933166964805) (lf 95662343831592) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040911015) (lf 927853679062138956) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624500363) (lf 3195211) (lf 9002956940865608237068) (lf 13624500363)) (node (lf 11142328850567594852366) (lf 1080969474624847936) (lf 990893080339775544) (lf 11142328850567594852366)) (node (lf 1728595) (lf 131948912214056) (lf 1728595) (lf 1728595)) (node (lf 8855513644349823500462) (lf 860288693293219852) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013756563) (lf 3375481) (lf 1044916484659019796) (lf 12013756563)) (node (lf 1098979476296319124) (lf 702640709391581200) (lf 134154915053656) (lf 1098979476296319124)) (node (lf 136904298930391) (lf 1080962874132201524) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577650871) (lf 972882535221231672) (lf 16577650871) (lf 16577650871))) (node (node (lf 12550627475) (lf 107212853379100) (lf 972892974139195428) (lf 12550627475)) (node (lf 483381) (lf 1008892084880736284) (lf 483381) (lf 483381)) (node (lf 778331) (lf 981886979388637242) (lf 778331) (lf 778331)) (node (lf 140754468896988) (lf 666607514057605128) (lf 140754468896988) (lf 140754468896988)))) (node (node (node (lf 4630814725) (lf 3326247) (lf 666609713080860684) (lf 4630814725)) (node (lf 88859811120682653817520134) (lf 918841538581725238) (lf 9002893911361545863218) (lf 88859811120682653817520134)) (node (lf 58829174300683) (lf 100060390408232) (lf 58829174300683) (lf 58829174300683)) (node (lf 108807751488355205487591464) (lf 9298140911126400680014) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 702640716170477700) (lf 3342675) (lf 7231871355800711905300) (lf 702640716170477700)) (node (lf 16107552912) (lf 131954482479176) (lf 120959433146436) (lf 16107552912)) (node (lf 48933972369429) (lf 810743595270570030) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662547) (lf 882810540257738772) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312389) (lf 3473791) (lf 1044928579017981988) (lf 10537312389)) (node (lf 135801968418967) (lf 6641611572038928285712) (lf 990910672525819992) (lf 135801968418967)) (node (lf 138003407855819) (lf 1008905279020630068) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905775554777) (lf 1099000917779185732) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 121506840682637) (lf 105564055535656) (lf 6789203551122010554406) (lf 121506840682637)) (node (lf 11658900736126495391772) (lf 8264952078723155656732) (lf 11658900736126495391772) (lf 11658900736126495391772)) (node (lf 9445746397716005191840) (lf 1135012667535720512) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2023663) (lf 972852292208590856) (lf 2023663) (lf 2023663)))) (node (node (node (lf 11208351879) (lf 3277107) (lf 7231871351402665394188) (lf 11208351879)) (node (lf 57728185999397) (lf 918836589504331834) (lf 8560280139982768406578) (lf 57728185999397)) (node (lf 42336231399437) (lf 927847081589604392) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040943787) (lf 9298167937122211463254) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 3375457) (lf 9002839851673342902292) (lf 11745222795)) (node (lf 6863008549520194945170) (lf 113262784577614) (lf 9003056050843736145988) (lf 6863008549520194945170)) (node (lf 102762974726248130400632852) (lf 1080959575597416494) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528305913909) (lf 1826852) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14429642887) (lf 918841536031588368) (lf 972878680487821348) (lf 14429642887)) (node (lf 66524816023593) (lf 837748701165731856) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605901) (lf 9298276004821570879540) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445854497302812229816) (lf 1564780) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319063) (lf 131954482479144) (lf 7748515307749944885286) (lf 1319063)) (node (lf 581699) (lf 9298023790048298139676) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 8855446067257749012544) (lf 1892515) (lf 1892515)) (node (lf 8657969217) (lf 6789167505832317108232) (lf 8657969217) (lf 8657969217))))) (node (node (node (node (lf 155655) (lf 3383707) (lf 9002839845076273135624) (lf 155655)) (node (lf 6510092321) (lf 1080971124630487086) (lf 7231952432688632627242) (lf 6510092321)) (node (lf 1630279) (lf 1080949679992766492) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1008923970718318664) (lf 15638241477) (lf 15638241477))) (node (node (lf 1138699) (lf 3227973) (lf 891789699281633292) (lf 1138699)) (node (lf 7315218469) (lf 918841539252813888) (lf 127555697705016) (lf 7315218469)) (node (lf 120960037978252) (lf 981896874993221672) (lf 120960037978252) (lf 120960037978252)) (node (lf 7449960495) (lf 1004411577682149384) (lf 7449960495) (lf 7449960495))) (node (node (lf 720655664502898824) (lf 3375473) (lf 134150351650836) (lf 720655664502898824)) (node (lf 64325255864341) (lf 1080983770423492698) (lf 8117513259410799607882) (lf 64325255864341)) (node (lf 1777753) (lf 864790089333997620) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 14966734898) (lf 2023543) (lf 2023543))) (node (node (lf 972878685320429716) (lf 837759151358033948) (lf 108858899480612) (lf 972878685320429716)) (node (lf 138001260109995) (lf 9150593946049359642640) (lf 138001260109995) (lf 138001260109995)) (node (lf 139103322218701) (lf 864793387868880954) (lf 139103322218701) (lf 139103322218701)) (node (lf 68727329366109) (lf 134153237332076) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597587) (lf 3391773) (lf 9127690248) (lf 1597587)) (node (lf 1400995) (lf 981891933230809140) (lf 134151828045866) (lf 1400995)) (node (lf 48933166964745) (lf 819754091852234792) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266164902) (lf 1080976068271833164) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140957189) (lf 3457357) (lf 1044912086612508684) (lf 1140957189)) (node (lf 16040452267) (lf 1135014321366990912) (lf 7453376426261984362564) (lf 16040452267)) (node (lf 63228026200147) (lf 1080981565829988392) (lf 63228026200147) (lf 63228026200147)) (node (lf 1657395039200723048) (lf 1004413776973873164) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1220629) (lf 3506553) (lf 828753594659684388) (lf 1220629)) (node (lf 31339772796967) (lf 7526974222785304559632) (lf 15570141288) (lf 31339772796967)) (node (lf 136354476007638) (lf 918833285667848244) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528440295481) (lf 1098983324787834936) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14698373275) (lf 1080953531236483100) (lf 990910671452045348) (lf 14698373275)) (node (lf 1024059) (lf 6641611578635998052380) (lf 1024059) (lf 1024059)) (node (lf 1827035) (lf 1135009369000935482) (lf 1827035) (lf 1827035)) (node (lf 1007727) (lf 7748299118475156291592) (lf 1007727) (lf 1007727)))) (node (node (node (lf 10000375941) (lf 3506473) (lf 828739301008506892) (lf 10000375941)) (node (lf 819750800901554310) (lf 963877534855512118) (lf 115460666966066) (lf 819750800901554310)) (node (lf 120410416455883) (lf 1080963973643681832) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621465828) (lf 1117010363385823316) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 918820095354028164) (lf 3424599) (lf 93468420816916) (lf 918820095354028164)) (node (lf 1466419) (lf 136352529055816) (lf 7969939303522319876164) (lf 1466419)) (node (lf 64327135158341) (lf 9150395804158429397038) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 1004418175557320724) (lf 16846315731) (lf 16846315731))) (node (node (lf 810733704834072708) (lf 89619861667856) (lf 909824986230177828) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 810727102596153360) (lf 1098999263142969436) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 8043744285419708792884) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141303956283625) (lf 1099000917913403462) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 990879889489084564) (lf 112161125400616) (lf 8117369124431514189862) (lf 990879889489084564)) (node (lf 516143) (lf 819740898920677404) (lf 516143) (lf 516143)) (node (lf 942181) (lf 8265069192104676802624) (lf 942181) (lf 942181)) (node (lf 1958079) (lf 1098953083654012936) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13356032135) (lf 3424567) (lf 93467883945996) (lf 13356032135)) (node (lf 10920940896786378440740) (lf 102265520816186) (lf 7969876246530466807864) (lf 10920940896786378440740)) (node (lf 59929625468997) (lf 1008911876090232872) (lf 59929625468997) (lf 59929625468997)) (node (lf 1126030764498567338) (lf 9298276025712291807322) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13892968591) (lf 3490145) (lf 7969876226739257507860) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 1080977173353726030) (lf 118760544075846) (lf 8929061901273685835922)) (node (lf 103367511432038939215151174) (lf 819754093060210740) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 112434528969722038816768052) (lf 14966161444) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14563860629) (lf 963877532305375248) (lf 1098979471933243428) (lf 14563860629)) (node (lf 12416639157) (lf 7600923328666862616592) (lf 12416639157) (lf 12416639157)) (node (lf 68725987057749) (lf 7600923349557583544374) (lf 68725987057749) (lf 68725987057749)) (node (lf 2056315) (lf 16376127604) (lf 2056315) (lf 2056315))) (node (node (lf 1269911) (lf 138551552344104) (lf 8560181054193896308774) (lf 1269911)) (node (lf 1630403) (lf 963856087936204828) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 9298276011418640646208) (lf 1990851) (lf 1990851)) (node (lf 17249050849) (lf 7969759126551875895304) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 7969876220142187741192) (lf 1106053)) (node (lf 15100813469) (lf 819754099167117364) (lf 7305793452179133595690) (lf 15100813469)) (node (lf 98531217821732469624815622) (lf 9150566931048665137180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 1117012562409111624) (lf 7047274567) (lf 7047274567))) (node (node (lf 9597722763) (lf 3162439) (lf 909804097791148044) (lf 9597722763)) (node (lf 303117) (lf 107215269298240) (lf 8117513249515194957880) (lf 303117)) (node (lf 12322920488879339913230) (lf 1135019264605519912) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 945860934235734024) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570256915) (lf 3482023) (lf 945837292856688660) (lf 5570256915)) (node (lf 64324987297813) (lf 1080987068958376032) (lf 118761349382226) (lf 64324987297813)) (node (lf 53332287348809) (lf 8265006135112823734324) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130803) (lf 1099000916571226162) (lf 16712130803) (lf 16712130803))) (node (node (lf 1269787) (lf 89620667236380) (lf 990902974870536228) (lf 1269787)) (node (lf 1126004372998078634) (lf 819740897712603164) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1135030266232520908) (lf 9150449853951027707962) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 114852675792889672658419804) (lf 6124949611188743929864) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 8560235080896750436360) (lf 1409359877)) (node (lf 6778331173) (lf 1116991674574110772) (lf 1044928579286925354) (lf 6778331173)) (node (lf 57729259970569) (lf 927840484519739432) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738601) (lf 9150548943038434689100) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5167620109) (lf 3440975) (lf 891794094777729044) (lf 5167620109)) (node (lf 131403384938639) (lf 10939433032) (lf 8117459212916736180292) (lf 131403384938639)) (node (lf 1089990970954113218) (lf 1117012562409111592) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140753663541480) (lf 1004418175020449804) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10182981046450943836164) (lf 3375485) (lf 972868784883023908) (lf 10182981046450943836164)) (node (lf 93696104730988573316399126) (lf 864770297587630096) (lf 972892975481421906) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961290) (lf 8855355988668131672116) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 66527500640313) (lf 13154902084) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6241361941) (lf 1135014318951071772) (lf 1044956066809085988) (lf 6241361941)) (node (lf 8389140533) (lf 6715425576528734748700) (lf 8389140533) (lf 8389140533)) (node (lf 12987084341976450695256) (lf 9298167921729048674362) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105591) (lf 765686706262540296) (lf 2105591) (lf 2105591)))) (node (node (node (lf 1105927) (lf 3391789) (lf 9395535884) (lf 1105927)) (node (lf 8486322024707295297670) (lf 1080971125167358006) (lf 134152364916786) (lf 8486322024707295297670)) (node (lf 8634058124478226456770) (lf 918836583665713192) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136355549880550) (lf 1080987063388209236) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1140973575) (lf 3277145) (lf 7969795161945964691476) (lf 1140973575)) (node (lf 32439284424723) (lf 112163272949836) (lf 9002956971651933814852) (lf 32439284424723)) (node (lf 64327672078421) (lf 8265006131814288850990) (lf 64327672078421) (lf 64327672078421)) (node (lf 2007157) (lf 105015708942372) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 819744752043212816) (lf 990889780730806308) (lf 5838921751)) (node (lf 31339772813353) (lf 7896017190651223769104) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810525) (lf 8265123228703135580212) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 1098989372571549770) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 270363) (lf 13086916648) (lf 101166210285606) (lf 270363)) (node (lf 1564847) (lf 837755297430192156) (lf 1564847) (lf 1564847)) (node (lf 1892581) (lf 1008911876090396736) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 7231871349203642138632) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 22541129293829) (lf 3326265) (lf 101164465455116) (lf 22541129293829)) (node (lf 3959808043) (lf 981891933633462330) (lf 9002893914660080746552) (lf 3959808043)) (node (lf 12249052438445024641036) (lf 112155286896680) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584194661) (lf 14965792804) (lf 7584194661) (lf 7584194661))) (node (node (lf 10035172900632860393480) (lf 3195235) (lf 9002893894868871446548) (lf 10035172900632860393480)) (node (lf 31339638579221) (lf 119859854393428) (lf 134153707094086) (lf 31339638579221)) (node (lf 135804250415315) (lf 8264961099116549947444) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641320629) (lf 14966636582) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10805747849) (lf 1080971122617221136) (lf 945863679390810148) (lf 10805747849)) (node (lf 16711622839) (lf 9298023783451228373008) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057693) (lf 918834384642572342) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255135803) (lf 1004423677276291154) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237135) (lf 837765199141748782) (lf 127554489745446) (lf 1237135)) (node (lf 46734412161093) (lf 1116978477548503068) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 1008918473160097864) (lf 1876069) (lf 1876069)) (node (lf 17249018049) (lf 97865662087176) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 108860778528776) (lf 1597573)) (node (lf 12953329809) (lf 864790095440904244) (lf 108863060230186) (lf 12953329809)) (node (lf 963883583311200390) (lf 9150666010240467468316) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577798375) (lf 1135030259721961544) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 3424585) (lf 127552744914956) (lf 11476787339)) (node (lf 1351139264657915916) (lf 1008911876090232867) (lf 8560262128882793775160) (lf 1351139264657915916)) (node (lf 999912930287337614) (lf 1135020364117164072) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943791) (lf 1099000913752653832) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 3277173) (lf 972858890620960788) (lf 12013707411)) (node (lf 134702591025301) (lf 1117024662070427760) (lf 134154512400466) (lf 134702591025301)) (node (lf 66526963769429) (lf 98961684234292) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577880279) (lf 12819300408) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361555) (lf 918820090991370268) (lf 14764703780) (lf 10537361555)) (node (lf 4362559541) (lf 918820090991149084) (lf 4362559541) (lf 4362559541)) (node (lf 1135028616763637916) (lf 1116994970222919738) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 140754468946164) (lf 76974940848136) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 972852293551194120) (lf 2483134469)) (node (lf 30239724216359) (lf 837769597188259894) (lf 7969822200036403380274) (lf 30239724216359)) (node (lf 1663051) (lf 1080962874132037672) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 9150593979034708475980) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 86321394720901) (lf 3162451) (lf 990873288056274964) (lf 86321394720901)) (node (lf 16174669969) (lf 119857706909768) (lf 8117477227315245695044) (lf 16174669969)) (node (lf 8929206034056095482002) (lf 1117024657037197352) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 122604942622732) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981059645553156100) (lf 3359103) (lf 891806189405683748) (lf 10182981059645553156100)) (node (lf 101717107859607) (lf 1008885487810969616) (lf 9003002015344788996178) (lf 101717107859607)) (node (lf 138003542139091) (lf 8855364995867386429492) (lf 138003542139091) (lf 138003542139091)) (node (lf 113643491687329514818043960) (lf 1004421477313478724) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 121506572230805) (lf 100066497314856) (lf 134148204101668) (lf 121506572230805)) (node (lf 434205) (lf 7527082315773431414812) (lf 434205) (lf 434205)) (node (lf 12987084341976450662432) (lf 981890277923422272) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2056439) (lf 891787497707962376) (lf 2056439) (lf 2056439)))) (node (node (node (lf 9597689991) (lf 3506479) (lf 1044912086343516172) (lf 9597689991)) (node (lf 31338833174537) (lf 864793393975787578) (lf 8117540267814424346674) (lf 31338833174537)) (node (lf 8634058124478159274122) (lf 1116994970222805032) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742795) (lf 1135039055815114836) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731956875) (lf 3490139) (lf 7748461254658811691028) (lf 9731956875)) (node (lf 102816619602099) (lf 1080976071694614604) (lf 8560280149878373056580) (lf 102816619602099)) (node (lf 64327672045637) (lf 1008901980485648430) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867109) (lf 122608834625572) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1761431) (lf 864780748316999696) (lf 882806686598234148) (lf 1761431)) (node (lf 66524279136297) (lf 9297969740255699828752) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555816989) (lf 9150593965840568942644) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956054201) (lf 14967046232) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 221199) (lf 119859854393384) (lf 828753598149492774) (lf 221199)) (node (lf 17248559289) (lf 7527136358968959959068) (lf 17248559289) (lf 17248559289)) (node (lf 1876131) (lf 9150548936441364922432) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 8117315064743311228936) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9740205138888510980100) (lf 3375425) (lf 7453367388276404027404) (lf 9740205138888510980100)) (node (lf 129204361715851) (lf 1080971125435793466) (lf 8560181064089500958776) (lf 129204361715851)) (node (lf 112713566560397) (lf 119852807815208) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501005) (lf 122604673597448) (lf 8389501005) (lf 8389501005))) (node (node (lf 1224996691971768328) (lf 3342691) (lf 8117459186528457113620) (lf 1224996691971768328)) (node (lf 29140480991253) (lf 138551552344148) (lf 9003002008747719229510) (lf 29140480991253)) (node (lf 118211661586583) (lf 837768491569725492) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905641205941) (lf 1004410480452206634) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14563844233) (lf 89620666974236) (lf 107759387836452) (lf 14563844233)) (node (lf 16711688377) (lf 1116971880478736400) (lf 16711688377) (lf 16711688377)) (node (lf 68725718491165) (lf 1116992771199664182) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980598971) (lf 1098993770618060882) (lf 16980598971) (lf 16980598971))) (node (node (lf 1826959) (lf 918841538044854318) (lf 9002956955159259398182) (lf 1826959)) (node (lf 97926681115941660810297348) (lf 7896125283639350624284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 113255335444552) (lf 7047258149) (lf 7047258149)) (node (lf 9482761497348356702400) (lf 8560090965708674318344) (lf 9482761497348356702400) (lf 9482761497348356702400)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 8117396129536604045320) (lf 155653)) (node (lf 6509830173) (lf 963877534318641198) (lf 7231925411090868355114) (lf 6509830173)) (node (lf 1026932878448541828) (lf 9298077833243826683932) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7852564517) (lf 136347495596104) (lf 7852564517) (lf 7852564517))) (node (node (lf 9731907719) (lf 3547567) (lf 882782500026875916) (lf 9731907719)) (node (lf 8633913991695749628042) (lf 105564055601216) (lf 115461069619256) (lf 8633913991695749628042)) (node (lf 112713499443340) (lf 927853678659469352) (lf 112713499443340) (lf 112713499443340)) (node (lf 7584211023) (lf 1004403881100640264) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731940489) (lf 3195245) (lf 120956211920916) (lf 9731940489)) (node (lf 7852204085) (lf 1135024766928781398) (lf 127556905664586) (lf 7852204085)) (node (lf 9076798002144061571222) (lf 8264979113515059462196) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1117027414004498612) (lf 1004403883919212594) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 14564139145) (lf 878300893853155356) (lf 972886377069330468) (lf 14564139145)) (node (lf 8254873643) (lf 1116971880478834704) (lf 8254873643) (lf 8254873643)) (node (lf 139103053766861) (lf 1116992771199762486) (lf 139103053766861) (lf 139103053766861)) (node (lf 16846119099) (lf 1098999268176199772) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1204363) (lf 3277077) (lf 118756383326216) (lf 1204363)) (node (lf 352291) (lf 107214463991860) (lf 115460130095146) (lf 352291)) (node (lf 57729259987013) (lf 918829986595848232) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781959) (lf 963882476215369804) (lf 16577781959) (lf 16577781959))) (node (node (lf 7453250302387237781643) (lf 3244363) (lf 972854492574449676) (lf 7453250302387237781643)) (node (lf 11142328850567594819598) (lf 1080971125838446656) (lf 1044936275868319800) (lf 11142328850567594819598)) (node (lf 50033618231379) (lf 136347495596072) (lf 50033618231379) (lf 50033618231379)) (node (lf 1974385) (lf 1004403881369075724) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 3424633) (lf 9003056024455457079316) (lf 14161240211)) (node (lf 134152566751380) (lf 6641530507245635469328) (lf 127558113624156) (lf 134152566751380)) (node (lf 15101272279) (lf 1116991671688036404) (lf 15101272279) (lf 15101272279)) (node (lf 9150697582724241866934) (lf 1004421476508172344) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14698111123) (lf 963877533110681628) (lf 990907372917112868) (lf 14698111123)) (node (lf 3959857181) (lf 1080949679992406044) (lf 3959857181) (lf 3959857181)) (node (lf 778327) (lf 1008908577555513402) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 6567707497755597504520) (lf 1056891) (lf 1056891)))) (node (node (node (lf 9463472261) (lf 3375401) (lf 81373255860236) (lf 9463472261)) (node (lf 100617059360903) (lf 927841589735833654) (lf 8117459203021131530290) (lf 100617059360903)) (node (lf 99740291233317385855918146) (lf 918834384642424872) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 108807751488355205353373736) (lf 9298276019115222040654) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 7526974222789667537028) (lf 3424597) (lf 91269397528596) (lf 7526974222789667537028)) (node (lf 131954281660560) (lf 136347495497763) (lf 127556503011396) (lf 131954281660560)) (node (lf 51132995625029) (lf 7527082325669036064814) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 1004410478975811604) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147990677) (lf 3506559) (lf 828760191729549348) (lf 12147990677)) (node (lf 7010591510958326464662) (lf 7084333429808762830864) (lf 9003002018643323879512) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 1080962874132299828) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905775456473) (lf 13289119814) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 121506572181645) (lf 107215269134376) (lf 97867675353126) (lf 121506572181645)) (node (lf 532543) (lf 9150395794262824747036) (lf 532543) (lf 532543)) (node (lf 1153045214564941984) (lf 918839882737614912) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2023647) (lf 990866690986508296) (lf 2023647) (lf 2023647)))) (node (node (node (lf 13355835527) (lf 3309875) (lf 8560036924712169029644) (lf 13355835527)) (node (lf 57727112224777) (lf 918841538850160698) (lf 7453367412465659838520) (lf 57727112224777)) (node (lf 59929625469003) (lf 105558753935400) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846250187) (lf 9298276023513268551766) (lf 16846250187) (lf 16846250187))) (node (node (lf 13892706443) (lf 3408225) (lf 7305793440084505690132) (lf 13892706443)) (node (lf 8929061901273753084066) (lf 963883583041880142) (lf 1098986069003436100) (lf 8929061901273753084066)) (node (lf 1761367) (lf 1116988373153251374) (lf 1761367) (lf 1761367)) (node (lf 68727329169461) (lf 122609640030244) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14429905047) (lf 927831143100301328) (lf 990893079265738788) (lf 14429905047)) (node (lf 11511056563710617616424) (lf 8264979093723850162192) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 51133398229021) (lf 8264979114614571089974) (lf 51133398229021) (lf 51133398229021)) (node (lf 9187586568371679461560) (lf 884831) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1319055) (lf 136347495235619) (lf 8560172046994641551398) (lf 1319055)) (node (lf 614467) (lf 918820090991411228) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 9150593972437638709312) (lf 1990891) (lf 1990891)) (node (lf 8657838145) (lf 7231889363602151653384) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 286727) (lf 3178761) (lf 7305793433487435923464) (lf 286727)) (node (lf 1319069) (lf 1116999921649516590) (lf 101166478721066) (lf 1319069)) (node (lf 47834058006599) (lf 1116978477548601372) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547845) (lf 1117010363385823304) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885787659) (lf 3260741) (lf 111060070252556) (lf 2885787659)) (node (lf 352269) (lf 927847087293972544) (lf 12348915768) (lf 352269)) (node (lf 61028197556295) (lf 1008918473160097832) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449927759) (lf 1004413776705437704) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 3408241) (lf 7969939277134040809492) (lf 1204243)) (node (lf 3557072917) (lf 1117012567442522202) (lf 990902975944425546) (lf 3557072917)) (node (lf 53332287348821) (lf 7527136372163099492404) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 1004418177570586674) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878684649324680) (lf 878304192388087836) (lf 1098987168514752548) (lf 972878684649324680)) (node (lf 138001260109979) (lf 9298167898639304491024) (lf 138001260109979) (lf 138001260109979)) (node (lf 123709890863261) (lf 7527136375461634375738) (lf 123709890863261) (lf 123709890863261)) (node (lf 8389566573) (lf 134155384815724) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 134149546344456) (lf 7158066364012550996100)) (node (lf 1466531) (lf 1008913530995081268) (lf 945849387484594218) (lf 1466531)) (node (lf 57729259986953) (lf 864790088797028392) (lf 57729259986953) (lf 57729259986953)) (node (lf 1908841) (lf 1117004865827668044) (lf 1908841) (lf 1908841))) (node (node (lf 1946296333) (lf 3490125) (lf 9003056020057410568204) (lf 1946296333)) (node (lf 11745419407) (lf 112163272884296) (lf 108864805060676) (lf 11745419407)) (node (lf 63228026183699) (lf 1117010363385823272) (lf 63228026183699) (lf 63228026183699)) (node (lf 1657395039200706664) (lf 12818939916) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 29139004465171) (lf 3539321) (lf 882796790993436708) (lf 29139004465171)) (node (lf 93696104730989123407855654) (lf 702640712344371216) (lf 134155988795496) (lf 93696104730989123407855654)) (node (lf 1794139) (lf 7896125296833490157620) (lf 1794139) (lf 1794139)) (node (lf 66528306077785) (lf 1099000916973879352) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 8043618171440365453450) (lf 1080971123422527516) (lf 1044953867785797668) (lf 8043618171440365453450)) (node (lf 8389091357) (lf 783712101901647900) (lf 8389091357) (lf 8389091357)) (node (lf 1827031) (lf 8265123232001670463546) (lf 1827031) (lf 1827031)) (node (lf 974959) (lf 7969660047360073564168) (lf 974959) (lf 974959)))) (node (node (node (lf 13221601413) (lf 3522857) (lf 882782497342259212) (lf 13221601413)) (node (lf 1035927981531652258) (lf 981891933365026870) (lf 118759201898546) (lf 1035927981531652258)) (node (lf 113813212455051) (lf 1116992771199516712) (lf 113813212455051) (lf 113813212455051)) (node (lf 1117024664621465828) (lf 1135024762163740756) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 918820095555379332) (lf 3473751) (lf 7231925398996240449556) (lf 918820095555379332)) (node (lf 32439284441139) (lf 138551552344136) (lf 8117513256112264724548) (lf 32439284441139)) (node (lf 46734814781461) (lf 9297969756748374245422) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 1099000914557960212) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 107212047712272) (lf 11945787428) (lf 1237015)) (node (lf 9076653868811560468630) (lf 7527082309176361648144) (lf 1099005860212736104) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 8265105214304626065460) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141303956283609) (lf 14966931530) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 990879889489084556) (lf 112163272884264) (lf 8560090982201348735014) (lf 990879889489084556)) (node (lf 1581247) (lf 7527091322972686172188) (lf 1581247) (lf 1581247)) (node (lf 876647) (lf 9150512907644345892928) (lf 876647) (lf 876647)) (node (lf 1827007) (lf 6272640657369000624136) (lf 1827007) (lf 1827007)))) (node (node (node (lf 7305658333200028598407) (lf 3473719) (lf 7969759128750899150860) (lf 7305658333200028598407)) (node (lf 10920940896786378440712) (lf 107214866645050) (lf 8117450199120411656248) (lf 10920940896786378440712)) (node (lf 51132458639373) (lf 1080969471201902632) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584194667) (lf 9150666047623862812768) (lf 7584194667) (lf 7584194667))) (node (node (lf 7600842263877932630150) (lf 3514795) (lf 8117450179329202356244) (lf 7600842263877932630150)) (node (lf 1482805) (lf 1117005970372755534) (lf 120959567364166) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 7527091336166825705524) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 112434676543674628493180980) (lf 134155384815652) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12416376969) (lf 981891930814890000) (lf 891820483057057828) (lf 12416376969)) (node (lf 136901614297269) (lf 7896071233846752313360) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332555767837) (lf 864791189650931766) (lf 53332555767837) (lf 53332555767837)) (node (lf 8389615707) (lf 16376389748) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269903) (lf 810743601377476654) (lf 111061815083046) (lf 1269903)) (node (lf 1663171) (lf 981870486714122268) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 927853678659469384) (lf 1990819) (lf 1990819)) (node (lf 17249050817) (lf 8560054936911655288840) (lf 17249050817) (lf 17249050817))))) (node (node (node (node (lf 1138821) (lf 3457291) (lf 8117450172732132589576) (lf 1138821)) (node (lf 1319057) (lf 878301994975412276) (lf 107763548586026) (lf 1319057)) (node (lf 127008023109831) (lf 9298140883638609985564) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 1135026961187029064) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403029131) (lf 3211591) (lf 115458116829196) (lf 10403029131)) (node (lf 892965) (lf 963877535526600768) (lf 8560235107285029503032) (lf 892965)) (node (lf 131405532717255) (lf 113255335444520) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 1004418174752014344) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570453523) (lf 3506545) (lf 9002956945263654748180) (lf 5570453523)) (node (lf 101716973740181) (lf 1117015865977405536) (lf 120960372670546) (lf 101716973740181)) (node (lf 66526963769431) (lf 9150449850652492824628) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 882810542673657912) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959660571) (lf 107212853280796) (lf 111057922768932) (lf 3959660571)) (node (lf 1126004372998078618) (lf 837755296490520604) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1008927827197264028) (lf 9298023806540972556346) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 139105067245789) (lf 6272523563778688778248) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 9002956938666584981512) (lf 2483101701)) (node (lf 29139809902597) (lf 1116999922052169780) (lf 9003056036550084984874) (lf 29139809902597)) (node (lf 57730333745161) (lf 98961684070440) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642313) (lf 8265123241897275113548) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 86321394720907) (lf 3457359) (lf 9932406804) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 13086916680) (lf 891820485607211076) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 1080987063388209192) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1990771) (lf 1004421473555382284) (lf 1990771) (lf 1990771))) (node (node (lf 10182981059645553156114) (lf 3391869) (lf 990883183660941348) (lf 10182981059645553156114)) (node (lf 101717107957927) (lf 79169669365776) (lf 9002984000946279481426) (lf 101717107957927)) (node (lf 104576584825608357357961242) (lf 9150503893848021368884) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 113643749955258445950943320) (lf 14966882372) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6241361933) (lf 107214061027368) (lf 120953527566372) (lf 6241361933)) (node (lf 532509) (lf 6862999529118679597084) (lf 532509) (lf 532509)) (node (lf 12986944728738600517664) (lf 918839882200711232) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2105583) (lf 801715503818375176) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617319431) (lf 3359023) (lf 945832893064970252) (lf 2617319431)) (node (lf 31338833174565) (lf 1116999922186387510) (lf 7969939293626715226162) (lf 31338833174565)) (node (lf 8043708269824413548682) (lf 102260219002920) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355549880548) (lf 1117015860944044116) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 3154255887) (lf 3359067) (lf 8560090972305744085012) (lf 3154255887)) (node (lf 63225878470707) (lf 963882483530252364) (lf 8117540277710028996676) (lf 63225878470707)) (node (lf 64327403610181) (lf 9150449847353957941294) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867123) (lf 122607894986788) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1237139) (lf 878301992559493136) (lf 1044932977064558628) (lf 1237139)) (node (lf 66524279136309) (lf 8264952072126085890064) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555817045) (lf 9150566944242804670516) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905641107641) (lf 1099000918181838922) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 270359) (lf 117658683621416) (lf 7969822193439333613606) (lf 270359)) (node (lf 1581121) (lf 7527109337371195686940) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 1080969471202066496) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 7305658325498614562824) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 40133315338245) (lf 3359035) (lf 7969822179145682452492) (lf 40133315338245)) (node (lf 90068884532267569981440010) (lf 1008908582051905594) (lf 108863999754296) (lf 90068884532267569981440010)) (node (lf 12249124504285601153036) (lf 113254932742184) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 68727060930637) (lf 1004379691844468744) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1224988445433233416) (lf 3228003) (lf 108861583835156) (lf 1224988445433233416)) (node (lf 3557187621) (lf 123158389325908) (lf 8117513257211776352326) (lf 3557187621)) (node (lf 119311441748119) (lf 9150404814656219037748) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664576181) (lf 1004418176765280294) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416458901) (lf 1116999919636250640) (lf 972885277557686308) (lf 12416458901)) (node (lf 12953526453) (lf 918813493921644560) (lf 12953526453) (lf 12953526453)) (node (lf 68725718556749) (lf 100061195862070) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980599027) (lf 1044950575089516626) (lf 16980599027) (lf 16980599027))) (node (node (lf 1564823) (lf 864786796906020910) (lf 11140956198) (lf 1564823)) (node (lf 97926681115943860034904130) (lf 1134992876326420508) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7315726437) (lf 1080976068271767624) (lf 7315726437) (lf 7315726437)) (node (lf 17248952545) (lf 7748434226463977652232) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1138823) (lf 3490065) (lf 891787500258377736) (lf 1138823)) (node (lf 15100813457) (lf 878307492533633076) (lf 8560181056392919564330) (lf 15100813457)) (node (lf 1035941177349128326) (lf 9298275991627431346204) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15638257863) (lf 1117024657037197384) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 3457353) (lf 9396125708) (lf 13624270987)) (node (lf 1433647) (lf 1008911880586788928) (lf 972878681830260792) (lf 1433647)) (node (lf 1071978770998050958) (lf 117653516222504) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040911055) (lf 122604942032908) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 3309941) (lf 9002983966861419020308) (lf 14161191059)) (node (lf 101167217918100) (lf 1135039058432458864) (lf 120960775323736) (lf 101167217918100)) (node (lf 66526426865737) (lf 963869282075738164) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577880247) (lf 14966784056) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361547) (lf 918841536836894748) (lf 15570108452) (lf 10537361547)) (node (lf 532539) (lf 927827290380107804) (lf 532539) (lf 532539)) (node (lf 1135030266232406172) (lf 1135009369000837178) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 1153060609606975708) (lf 8117197971152999383048) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 8560280116893024223240) (lf 4630618117)) (node (lf 30239321546759) (lf 878304194132918326) (lf 8117396152626348228658) (lf 30239321546759)) (node (lf 50033081294923) (lf 1116991671687872552) (lf 50033081294923) (lf 50033081294923)) (node (lf 108807751488355205487820840) (lf 9298167931624653324364) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 112709673787525) (lf 3227987) (lf 1044916484390027284) (lf 112709673787525)) (node (lf 16174817425) (lf 119859854393416) (lf 909834884116725828) (lf 16174817425)) (node (lf 51133264076883) (lf 1135039055815114792) (lf 51133264076883) (lf 51133264076883)) (node (lf 7718199347) (lf 1098983321835044876) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537312403) (lf 3383707) (lf 11408850980) (lf 10537312403)) (node (lf 135802102669479) (lf 1080943082922639376) (lf 1044950569519480914) (lf 135802102669479)) (node (lf 121510733439131) (lf 9150512901047276126260) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445145505848) (lf 107764958199876) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121506572230797) (lf 107214597963816) (lf 6789167522324991524902) (lf 121506572230797)) (node (lf 1024053) (lf 7600869292068403839004) (lf 1024053) (lf 1024053)) (node (lf 141302345474265) (lf 1008911876090298432) (lf 141302345474265) (lf 141302345474265)) (node (lf 2056431) (lf 909801896485879816) (lf 2056431) (lf 2056431)))) (node (node (node (lf 10134560903) (lf 3522863) (lf 76973061996556) (lf 10134560903)) (node (lf 57728185999399) (lf 878307492936286266) (lf 8560262125584258891826) (lf 57728185999399)) (node (lf 1679437) (lf 1135009369000722472) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 1135043453861691476) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956871) (lf 3244381) (lf 7969822183543728963604) (lf 9731956871)) (node (lf 100617462112403) (lf 1080976073842098252) (lf 990899677409542212) (lf 100617462112403)) (node (lf 51132995510293) (lf 918829987132964910) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867093) (lf 122609103093796) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12282159251) (lf 864770297789153296) (lf 891813885987192868) (lf 12282159251)) (node (lf 35737953542185) (lf 7084369458605781860368) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398294605) (lf 9298167918430513791028) (lf 51133398294605) (lf 51133398294605)) (node (lf 136904835801273) (lf 14967079004) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 188431) (lf 123156241842216) (lf 9002839861568947552294) (lf 188431)) (node (lf 1153027620231119008) (lf 864776895999770652) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925351) (lf 8265123235300205346880) (lf 1925351) (lf 1925351)) (node (lf 8658034785) (lf 8560036922513145774088) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 79791760605864921497911300) (lf 3440961) (lf 107761535320076) (lf 79791760605864921497911300)) (node (lf 837765199679471754) (lf 1116994973108994106) (lf 9002902921859335503928) (lf 837765199679471754)) (node (lf 121509793849485) (lf 123151745351720) (lf 121509793849485) (lf 121509793849485)) (node (lf 110016824881924623630630988) (lf 1004393985495842824) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 79724190736521) (lf 3178857) (lf 9002902902068126203924) (lf 79724190736521)) (node (lf 64324987412517) (lf 981902379597906006) (lf 1044943972449714246) (lf 64324987412517)) (node (lf 135804116164759) (lf 7527109350565335220276) (lf 135804116164759) (lf 135804116164759)) (node (lf 139104664461493) (lf 12819185706) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14564139157) (lf 107212853018652) (lf 1098986069003108388) (lf 14564139157)) (node (lf 1116998273120780468) (lf 1134986279256653840) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 105181121517887267174711324) (lf 1135007169977581622) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 16846315739) (lf 1099000918718709842) (lf 16846315739) (lf 16846315739))) (node (node (lf 8191210140627507527822) (lf 927848737299611694) (lf 8117540261217354580006) (lf 8191210140627507527822)) (node (lf 97926681115943859833552900) (lf 8043699236229295472668) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 117653516222536) (lf 7852630117) (lf 7852630117)) (node (lf 3162371) (lf 9002812823478508863496) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286725) (lf 3350935) (lf 8560117987306438590472) (lf 286725)) (node (lf 4362346513) (lf 981891932828155950) (lf 7748434245155675324458) (lf 4362346513)) (node (lf 125357547602052) (lf 981870486714220572) (lf 125357547602052) (lf 125357547602052)) (node (lf 6778560549) (lf 138546787287112) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731907717) (lf 3178821) (lf 9002893890470824935436) (lf 9731907717)) (node (lf 352293) (lf 107215269199936) (lf 118759604551736) (lf 352293)) (node (lf 120960038027404) (lf 112155823800360) (lf 120960038027404) (lf 120960038027404)) (node (lf 7584210991) (lf 882810539452432392) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715085) (lf 3244397) (lf 127553281785876) (lf 10805715085)) (node (lf 31339638464533) (lf 1008926176385433690) (lf 13556875338) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 9150422829054728552500) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135041812513980596) (lf 882810542271004722) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 828750302433935496) (lf 819744752848519196) (lf 990900775847247908) (lf 828750302433935496)) (node (lf 94905178124557991190806554) (lf 1134986279256752144) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 121510733389981) (lf 8265105215404137693238) (lf 121510733389981) (lf 121510733389981)) (node (lf 9298289549712696230074) (lf 127556167499880) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 1335435) (lf 3293461) (lf 120955406614536) (lf 1335435)) (node (lf 417827) (lf 963877534721294388) (lf 127554758180906) (lf 417827)) (node (lf 40136939708425) (lf 95663149137960) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 981896874993287244) (lf 16577781927) (lf 16577781927))) (node (node (lf 1155085) (lf 3375437) (lf 8560280119092047478796) (lf 1155085)) (node (lf 11745452199) (lf 1116999922857476160) (lf 9003056044246666379320) (lf 11745452199)) (node (lf 63227757764691) (lf 138546787287080) (lf 63227757764691) (lf 63227757764691)) (node (lf 1657386792662171752) (lf 882810539720867852) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161436819) (lf 3449251) (lf 765703198936973348) (lf 14161436819)) (node (lf 134152768102548) (lf 7084252365015470014480) (lf 14764834908) (lf 134152768102548)) (node (lf 16711885015) (lf 1135006070465953844) (lf 16711885015) (lf 16711885015)) (node (lf 2039929) (lf 1004423675531460664) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 981891931620196380) (lf 1044950569250865188) (lf 12550627467)) (node (lf 8389091381) (lf 1116978477548240924) (lf 8389091381) (lf 8389091381)) (node (lf 778319) (lf 1080966172667183162) (lf 778319) (lf 778319)) (node (lf 1056887) (lf 7231790284410349322248) (lf 1056887) (lf 1056887)))) (node (node (node (lf 10000343173) (lf 3424553) (lf 747674506507878412) (lf 10000343173)) (node (lf 127005875364007) (lf 927848737836482614) (lf 8560181060790966075442) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 100061195714600) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803303) (lf 981902372551442516) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 918813498284261508) (lf 3359063) (lf 7748380189865518874644) (lf 918813498284261508)) (node (lf 131954281660560) (lf 136350381572168) (lf 13154222148) (lf 131954281660560)) (node (lf 64327672045651) (lf 810743596075876398) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 12819005460) (lf 16577880275) (lf 16577880275))) (node (node (lf 12147925125) (lf 13086916643) (lf 882803388063301668) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 783705505637187600) (lf 1044956067077619804) (lf 9076653869361651925158)) (node (lf 138003407855771) (lf 1116991671688134708) (lf 138003407855771) (lf 138003407855771)) (node (lf 136905775456441) (lf 14966898758) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 720662262378037388) (lf 10939334696) (lf 7748434242956652068902) (lf 720662262378037388)) (node (lf 516155) (lf 9297969746852769595420) (lf 516155) (lf 516155)) (node (lf 1153045214564909216) (lf 9150503900445091135552) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2023615) (lf 1044909887320260616) (lf 2023615) (lf 2023615)))) (node (node (node (lf 11208417415) (lf 3326259) (lf 7231889365801174908940) (lf 11208417415)) (node (lf 57728185999369) (lf 927843788759089210) (lf 107764488110136) (lf 57728185999369)) (node (lf 51132458688525) (lf 963875879145439272) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846250155) (lf 9150593986731289870426) (lf 16846250155) (lf 16846250155))) (node (node (lf 11745222791) (lf 3440993) (lf 107762072190996) (lf 11745222791)) (node (lf 8929043885775664726162) (lf 981897981551394894) (lf 111063962566726) (lf 8929043885775664726162)) (node (lf 48934106587207) (lf 1135002771931168814) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676557187077582389300) (lf 122610042732580) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10134659209) (lf 927848735286345744) (lf 1044936275599491108) (lf 10134659209)) (node (lf 11511308765289750364200) (lf 9297996761853464100880) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 68725718605853) (lf 864791188845625398) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445854497302006923448) (lf 1826924) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1564833) (lf 136350381572136) (lf 9002893904764476096550) (lf 1564833)) (node (lf 680003) (lf 927827290380369948) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 9298167925027583557696) (lf 1925315) (lf 1925315)) (node (lf 17249050873) (lf 7305676339897124077576) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 107761266884616) (lf 155659)) (node (lf 10805813393) (lf 1135002774548742190) (lf 7969822195638356869162) (lf 10805813393)) (node (lf 56630687948871) (lf 1134992876326518812) (lf 56630687948871) (lf 56630687948871)) (node (lf 134155989721284) (lf 1008926169741606984) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 5033271307) (lf 3293509) (lf 7748542315054057996300) (lf 5033271307)) (node (lf 892971) (lf 927848738507571264) (lf 134152767569976) (lf 892971)) (node (lf 12322848423038629232654) (lf 1080976068271767592) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7449731119) (lf 12818907144) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422724115) (lf 3441009) (lf 8117513229723985657876) (lf 3422724115)) (node (lf 7852171301) (lf 1135026965952036954) (lf 1044946171472969802) (lf 7852171301)) (node (lf 48934106603593) (lf 864790090139303988) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147447) (lf 1004421476105519154) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878685320429704) (lf 864780749122306076) (lf 13556596772) (lf 972878685320429704)) (node (lf 138001260044443) (lf 9298275985030361579536) (lf 138001260044443) (lf 138001260044443)) (node (lf 139103322218653) (lf 864793388674187322) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389566557) (lf 5460866824533992112136) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 1089541) (lf 3359007) (lf 7969939270536971042824) (lf 1089541)) (node (lf 3557105701) (lf 1080962877555081268) (lf 972870985248866346) (lf 3557105701)) (node (lf 57730333745221) (lf 98960878764072) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500754985) (lf 1135019264605585484) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 42333143965709) (lf 3359055) (lf 747678904554389524) (lf 42333143965709)) (node (lf 16040452263) (lf 113262784528456) (lf 7748524331441874059332) (lf 16040452263)) (node (lf 102158438002440724053245970) (lf 1008926169741606952) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194345) (lf 14966423564) (lf 16175194345) (lf 16175194345))) (node (node (lf 46732801187861) (lf 3187075) (lf 11140382756) (lf 46732801187861)) (node (lf 93696104730989123407855638) (lf 9297861653864642740240) (lf 16375513196) (lf 93696104730989123407855638)) (node (lf 51133398278219) (lf 8043699249423435006004) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528306077753) (lf 1004411581708681284) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1286173) (lf 1116999920441557020) (lf 118754504278052) (lf 1286173)) (node (lf 532533) (lf 7527055294175667142684) (lf 532533) (lf 532533)) (node (lf 1827023) (lf 9150566947541339553850) (lf 1827023) (lf 1827023)) (node (lf 115457138689183988937637950) (lf 9002677715489687502856) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 891789696731217932) (lf 13221666949)) (node (lf 1035923583015338118) (lf 1008913531129298998) (lf 120958225186866) (lf 1035923583015338118)) (node (lf 120410282221707) (lf 864793387331960872) (lf 120410282221707) (lf 120410282221707)) (node (lf 131957033582820) (lf 1008926169741606996) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1171471) (lf 3490135) (lf 7305712375291212873748) (lf 1171471)) (node (lf 30240126951443) (lf 927853684363739212) (lf 8560235113882099269700) (lf 30240126951443)) (node (lf 64327135158293) (lf 7084369475098456277038) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 122606955348004) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175955) (lf 878297594512916496) (lf 945853783786012708) (lf 3691175955)) (node (lf 1515577) (lf 7600869285471334072336) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 8855401024664405458996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283577) (lf 1004421477716131914) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 990878240020267148) (lf 113260637044776) (lf 7231952430489609371686) (lf 990878240020267148)) (node (lf 1564859) (lf 9150404801462079504412) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 963875879145603136) (lf 942187) (lf 942187)) (node (lf 9445859000902036996286) (lf 6567788562548890320904) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1122313) (lf 3506487) (lf 8117333081340843999244) (lf 1122313)) (node (lf 10920940896786378424328) (lf 963877535123947578) (lf 8560172056890246201400) (lf 10920940896786378424328)) (node (lf 59928551661581) (lf 1116998268757737512) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478797) (lf 9298240000213807661152) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1187857) (lf 3539297) (lf 8560172037099036901396) (lf 1187857)) (node (lf 3825639475) (lf 1135020368882270286) (lf 127556637229126) (lf 3825639475)) (node (lf 103367511432038939215052822) (lf 819754093865517108) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 112434676557187076642734132) (lf 1004410480183771174) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 14563860617) (lf 1008895936393117712) (lf 909834881834975268) (lf 14563860617)) (node (lf 12953526455) (lf 8265006115321614434320) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057741) (lf 8265006136212335362102) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389615675) (lf 972892981051457618) (lf 8389615675) (lf 8389615675))) (node (node (lf 1564827) (lf 878300895061114926) (lf 115459861659686) (lf 1564827)) (node (lf 1728707) (lf 1008892084880998428) (lf 1728707) (lf 1728707)) (node (lf 1597603) (lf 112155823800392) (lf 1597603) (lf 1597603)) (node (lf 17249018097) (lf 765686710691774472) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1204357) (lf 3375377) (lf 882780301003620360) (lf 1204357)) (node (lf 1581217) (lf 837768497676632116) (lf 8560172049193664806954) (lf 1581217)) (node (lf 118211393151111) (lf 9150593952646429409308) (lf 118211393151111) (lf 118211393151111)) (node (lf 6912794663) (lf 1080987063388209224) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 3260743) (lf 118756651761676) (lf 11476770955)) (node (lf 7315169293) (lf 981890282822516800) (lf 945857084065988664) (lf 7315169293)) (node (lf 113813078204559) (lf 1080977167783411752) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 105012488142856) (lf 16175194287) (lf 16175194287))) (node (node (lf 10134659219) (lf 3539313) (lf 8117540251321749930004) (lf 10134659219)) (node (lf 134702591025331) (lf 1135030262339436640) (lf 127557442535506) (lf 134702591025331)) (node (lf 66526426882121) (lf 9298023803242437673012) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130775) (lf 1004410481391730744) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107144219) (lf 918820090991108124) (lf 14093533220) (lf 6107144219)) (node (lf 1126004372998013082) (lf 864776894657396764) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1135030266232520860) (lf 102260219117626) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 141304224719069) (lf 7305541231908302716936) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 8117540244724680163336) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 1135006073083625524) (lf 101167015591986) (lf 88255274414891845003001860)) (node (lf 12101532535098123534344) (lf 981883680853491752) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66528037642281) (lf 9298140910026889052236) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 112709673787531) (lf 3490127) (lf 945837291111481364) (lf 112709673787531)) (node (lf 12953444497) (lf 117658683621448) (lf 111063828348996) (lf 12953444497)) (node (lf 1089988771729391762) (lf 1117015860944044072) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8255348851) (lf 1044940126306500620) (lf 8255348851) (lf 8255348851))) (node (node (lf 10182981059645083369476) (lf 3416479) (lf 91266713174052) (lf 10182981059645083369476)) (node (lf 101717107957911) (lf 918813493921382416) (lf 8560280157574954451026) (lf 101717107957911)) (node (lf 104576584825608357357895706) (lf 9298077846437966217268) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 113643749955258445950943288) (lf 945863686705791044) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127537679366701088780) (lf 98966985670696) (lf 127550597431332) (lf 85837127537679366701088780)) (node (lf 1024065) (lf 7084360458003596869660) (lf 1024065) (lf 1024065)) (node (lf 106390194929471084095537184) (lf 105558754000960) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105567) (lf 828737101985251336) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764803079) (lf 3440943) (lf 972854491231846412) (lf 4764803079)) (node (lf 22542605918217) (lf 1135007172595253302) (lf 8117513246216660074546) (lf 22542605918217)) (node (lf 8634004080183119200394) (lf 1008908577555300392) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1925227) (lf 1135030259721961556) (lf 1925227) (lf 1925227))) (node (node (lf 5301739535) (lf 3391835) (lf 7231952420594004721684) (lf 5301739535)) (node (lf 92487031301390908245950482) (lf 981896882039767116) (lf 972885278900027460) (lf 92487031301390908245950482)) (node (lf 48933972254741) (lf 918829986596061230) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528306159701) (lf 107764957872164) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1237127) (lf 837759150552727568) (lf 97863783039012) (lf 1237127)) (node (lf 35737953558569) (lf 8855247882485865283600) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332555817037) (lf 9298140896832749518900) (lf 53332555817037) (lf 53332555817037)) (node (lf 141303956185305) (lf 14094426194) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 270351) (lf 117660831105064) (lf 8117396146029278461990) (lf 270351)) (node (lf 11806492703664705568800) (lf 9297996768450533867548) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990885) (lf 1116998268757901376) (lf 1990885) (lf 1990885)) (node (lf 8658067553) (lf 91268592222216) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 40134926016521) (lf 3326269) (lf 8560117989505461846028) (lf 40134926016521)) (node (lf 102816082649227) (lf 1008913531397734458) (lf 7748524324844804292664) (lf 102816082649227)) (node (lf 12249124504285601103884) (lf 5637734440) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 8389533805) (lf 1004384089891045384) (lf 8389533805) (lf 8389533805))) (node (node (lf 1224996691971784716) (lf 3260771) (lf 7748524305053594992660) (lf 1224996691971784716)) (node (lf 3557187605) (lf 131954482479188) (lf 8117540278809540624454) (lf 3557187605)) (node (lf 135804250415303) (lf 9297978767246163886132) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028069) (lf 1099000915765919782) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14563942549) (lf 1134996725959720976) (lf 990899676335603748) (lf 14563942549)) (node (lf 136902151184565) (lf 1008885487811231760) (lf 136902151184565) (lf 136902151184565)) (node (lf 51132995575837) (lf 1008906378532159542) (lf 51132995575837) (lf 51132995575837)) (node (lf 16980599019) (lf 115461539594322) (lf 16980599019) (lf 16980599019))) (node (node (lf 1826967) (lf 878307492130979886) (lf 134151559610406) (lf 1826967)) (node (lf 97926090784102505085681668) (lf 7600977378459460927516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852597349) (lf 1117004865827602504) (lf 7852597349) (lf 7852597349)) (node (lf 17248952513) (lf 7969795155348894924808) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1204359) (lf 3522833) (lf 111059801817096) (lf 1204359)) (node (lf 15101075617) (lf 107214463893556) (lf 891806191956049962) (lf 15101075617)) (node (lf 1035945575395639430) (lf 810743593928343592) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638257831) (lf 1135039055815114824) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476885643) (lf 3490121) (lf 134149814779916) (lf 11476885643)) (node (lf 11142112669538808283150) (lf 1008911876090257472) (lf 9002983986652628320312) (lf 11142112669538808283150)) (node (lf 1071978770998018190) (lf 119852807913512) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911023) (lf 1004396184787566604) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 3342709) (lf 8560280123490093989908) (lf 12013723795)) (node (lf 134152768102578) (lf 1135039060579942512) (lf 127557845188696) (lf 134152768102578)) (node (lf 66526963769417) (lf 981883680853655604) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 945860937456959544) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550643867) (lf 927848736091652124) (lf 884772) (lf 12550643867)) (node (lf 4362559517) (lf 85767544438812) (lf 4362559517) (lf 4362559517)) (node (lf 1826911) (lf 918836584202731578) (lf 1826911) (lf 1826911)) (node (lf 140754468946140) (lf 8559919828922833928200) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 9003001974662858768392) (lf 2483200005)) (node (lf 56628540153895) (lf 878307492667850806) (lf 8560118010396182773810) (lf 56628540153895)) (node (lf 50032947060747) (lf 1135006070465789992) (lf 50032947060747) (lf 50032947060747)) (node (lf 108807456308923179341512744) (lf 9150666036628746534988) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112710479126669) (lf 3277139) (lf 81371108507668) (lf 112710479126669)) (node (lf 12886327440) (lf 123156241842248) (lf 115461874925636) (lf 12886327440)) (node (lf 48933972369477) (lf 1135043453861691432) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 122605478903828) (lf 16577896691) (lf 16577896691))) (node (node (lf 12147925139) (lf 3408255) (lf 972870983906312228) (lf 12147925139)) (node (lf 100617327796375) (lf 1116971880478474256) (lf 9003056058540317540434) (lf 100617327796375)) (node (lf 138003542139083) (lf 9298086853637220974644) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955257345633878072) (lf 122608700719172) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 88521223348365) (lf 102265520603176) (lf 8560054953404329705510) (lf 88521223348365)) (node (lf 8389042205) (lf 810733700471226396) (lf 8389042205) (lf 8389042205)) (node (lf 1153045214564942040) (lf 1080969471201968192) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2056415) (lf 9127100424) (lf 2056415) (lf 2056415)))) (node (node (node (lf 11208302727) (lf 3162419) (lf 6272640659568023879692) (lf 11208302727)) (node (lf 57727112241161) (lf 102265520717882) (lf 972875383295377458) (lf 57727112241161)) (node (lf 51132458688581) (lf 105557948629032) (lf 51132458688581) (lf 51132458688581)) (node (lf 7181262891) (lf 9298140915524447191126) (lf 7181262891) (lf 7181262891))) (node (node (lf 11745239183) (lf 3293533) (lf 8117396136133673811988) (lf 11745239183)) (node (lf 133602945179827) (lf 1117004870861127756) (lf 9003002007648207601732) (lf 133602945179827)) (node (lf 64327672045589) (lf 927837186387722286) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727597867061) (lf 1564708) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14429642899) (lf 878307490117713936) (lf 12348489764) (lf 14429642899)) (node (lf 66524816023605) (lf 8264961079325340647440) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605909) (lf 9150666023434607001652) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445854497302812360920) (lf 15571083368) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 86441664369572614215221262) (lf 123158389325864) (lf 7305793449980110340134) (lf 86441664369572614215221262)) (node (lf 1597507) (lf 8043645193033766928412) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 9150566950839874437184) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 747672312182259720) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9740205152082650513412) (lf 3473729) (lf 7748515293456293724172) (lf 9740205152082650513412)) (node (lf 1053944579064422562) (lf 1116999922454822970) (lf 111063023042616) (lf 1053944579064422562)) (node (lf 121509793800333) (lf 131948912115752) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 860280996443275272) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 3211625) (lf 111060607123476) (lf 9731956877)) (node (lf 64324987412501) (lf 1008923977362178134) (lf 115462277578826) (lf 64324987412501)) (node (lf 135804116066455) (lf 837768492375031860) (lf 135804116066455) (lf 135804116066455)) (node (lf 1135043461982863588) (lf 105014769844266) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12416458889) (lf 783715955829489692) (lf 909835981346619428) (lf 12416458889)) (node (lf 1531963) (lf 918813494458548240) (lf 1531963) (lf 1531963)) (node (lf 123709890977997) (lf 918834385179476022) (lf 123709890977997) (lf 123709890977997)) (node (lf 16846315707) (lf 122610042896472) (lf 16846315707) (lf 16846315707))) (node (node (lf 1318945) (lf 95663149137955) (lf 8560262118987189125158) (lf 1318945)) (node (lf 125907840311429) (lf 8265060165114212745244) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315693637) (lf 119852807913544) (lf 7315693637) (lf 7315693637)) (node (lf 3187075) (lf 101164197019656) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p38060 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x517e3da879ea8bb017c128545b8b5616b425954598c4e188c3e742d7844e0b5a809c4c3099a404a6d4c20d030d30366068da9073e375aa2bc3ef023a12daa2ac77b072942eea2a90b7098a42eaa2ac4dd099a46929dec7e92779514e3f683dca8a30fbc25b544f8c26015c320944d80fe512e480881191c22042a24c215031d511e0ac834aa88b0fac30e841ca88708a430f824ca8830f3410b83dca70b03541e486870fc24f4c3558855a70a2152a1fc0d5054950f6107859128710e5e1e78396a8770f3c3bd8396a873067c0e654378cd2028c14150a98bf21902848c69f0d3617c2290c4e70a410fde1f083f68b8f1fd42e3507ba0f6424484084612151424683d909108be4212a1ac4330bf20fea848c46520f7424c848846b20f550ce3dd87b10ecd50c60ad850488cf119c23192dc807b00f4a16542f83c207ac0c4542d8bfe0ff2447c8e1111d50ae0f081eb031d50a65d68136a84f238441354258d621abc3e7503f912220a643c8828a02b40c481f84cb2029508e2ee85df0f0d202e314880aa8431f043de87bb048e0d340f982b484931f043de82490569507e28d85b6893b16a4070849ca83b0f343fc821f07b9506e3fc85c4a8331fb43cf54178d0e0f2c06a82a2a82b1a1c33b86a8a82716843f085b8a82303343f387cea8171fe4a05540f8e8e1d643e7485f925e217aa06c6770cf238f2a05c5a9043e171aa04c215280f0384085512da80e098412d912ca80f473c12b915aa80b06449638603265d06462fe85ff259106360c681e30321500e09384ba865f0f241975401806e0fe403d93ff901e22229e2c3c527894ff601b83f8a7f7026422a53f98342067422a53f78b5a4d94016819b03f94fd643d93f3927a21529f8c1e703f2042a9f7c5a10b7206dc472882b926e20aa9f6c21727d7056c0c753e98fc2168434284930d564f9e9c288ae819b1ddc3ba85f08193032400a80cc849f08a412753e58132115a405c22910154f8e9f192c727ae4ada9f1d3e308c6118484e53e3a60e11bc84653e184ae467a80fd00f2056118480f53df8c121d4c32653dd83b603da9edc7790b121e7a9ecc1970a6d4f5e234846120f94f5634386aaa7a71a1c11d82a4a72b16bc0759394a7a3026422c53cfa79e4b1c236909ca79f11ac238907ca79b4264993846f25854f2e2d0820b278a16e49e4c88111d723b447553c787920d5c9e2c20b07ad4f0e025800900594f060ac821706de063a9dfc3cf0f064ef634887cea77716ac1e787850f9d4ee6367812705cd074635f85f10e2a1c120e7c1cf03c207429dbc5fb046d4ed630b805908254ece10a810aa76301f4498c837101f24c440753af80ae01fa3b4c77b0f9d1d963b487b30ec94eb63f48798a7571ffc44353a98f16137c37653a7808a041406353a5835e04e29d1c20d03154e8606181b9037e07f29cfc88b120f2484483539d8d4a0b0a9cdc30f27331e3437648039006246c37653978e4605941a45393803a0054044538982e6059c0fe53838c06010427083fc881311fc204537f8d9a1e14174537b899e044409c53778e460594282537182722eb641c882592122092451c7410e961f3a202c04d0809225639e884190d224f4491483f812e030a400c5a90b8d1e8e3a287570f9d045e1f68116888f187c19d806704a104660ba816903f9045e33480a308ad01d604b82a70501002608c811703f9000e0018035233d001e9c1883e80074dec06a807500e6035c07780cf006a00cc9b890b50f464ddc1f48035005e0024001939308ba11ec8c78ee31dbe196c22388a31002210444a800726fe44bc8c0822900d62eb40dc81bf01724e225d6c03508f63b8c5f38bad272b1a8424e5393805e031c04b9391851e44f29c7c5af0d4212829c6c28f2281100e1f484028f474ddc01a919d0c160fa401784068f431e843d887a2a6af08b418c9356a71705641b58186a71307f408b802c908716bc24e4807900e210a44cc8e111314e1e3d786ab12764e1649e890a914324bc450489387d210223ffc7ff1125001e00380010c2a09029c1c92f11f94dee01a937b233d22ae48988aaa6f74dc40d780ef006a00bc147937aa6e70fa49b9538182b607f2439c80710e522fe40188bea6ff00240008613082123fe40088fe90c7200c431537d900222529bdc0c3012e44f29bcc3e9080d4dde01b803522e14dd64988840a6e718342045371806a00c4829536f8236052a9b6c92f107d213e490884ea6d704740a5536981f64d9e474881b9226206a9b2c15f02c600b20aec16102ba00b29b1c15702aa00b29b0c779034215329afc0d501f14d7633d80b108e9202e035825090131a1c3f085a301aa08242dc88e311d2202c40488d51036244429b80f708d21aa29adc31502360b9a384c0ad01e11c0e38485d70e050d469ad835f06a20d74626535ba6b635c41a98c6ea6b70d541b08c40a6b30e8c6c7535782361b141735355841a05640c75353833a068422c53518f6e1ed41f583ed094145ae0cf819d22d545660f281ed0399410e82182ef060245328a2d145060a0bbc1809158a69f129456a52418f721ec40cf8394a2d7046c01685eb05d145168b582f9061e45128b5d16b05ea4902821d23705ea457a7c7c06300ce07f201dc04b029500e601c803b006200d4821403b80723e8c01d8f8e807300cc01c803f1f21) (ReplayFast.packedGroup 6 0x23b2a0fc0d701f1506e09386cf05d15056009801f02955006114947285670f4c15953dd84024f729d0c04b274120262ab8808a7fb1c34a4b482d8ada20b29f7c51b29054f661e89446a79f10b4a2753cd845251829e5c20527dd4f1e1f09400a77b08a4a54533ba21a4cea9dbc7dd283d4ea63ea9414a73717f49d4516b8c0a4e6a4a2c3c52795250e9e793cc928308b48b5470984021c2249fc5ab293124f62d1949488cf11a4233403d88de00f249dc037286924de3bb93bc926b08a4a3c492f879650fa493c5a9283524861f0942c92270f849fe48ed8b464f62470c221276d236e3f293c680eb08ac03a43d7878a0f5a151c3cb054509d61128274910b081c9af45b98b4216e2209c3e308250cc61e483308487088c121424184460902152c3cb05490a7e1e5829e86670f24199432d87920cb2150c3cb054108de110823685b3089c16c43f987c20fe21fac3e107e90ff61f083fc895f0f9c257441187c6104229bc5a30a6d12462d384908a67168c2994815910a2052441c885110521c6442887090bb221442e484d910a213240fc885103d22b647688ac916f23b445b489f91da236a40ec8ed103921e6476889e90ef21e443b483d90f220f2409c8791025219e43c88668023238400848df91c2237a460c8e11181024648980909223244c48848b5922622d244ec9131139216648988589093244c42448c5924e2312465c9271195226e493889a923724dc49a48d7926e235a454c9371151214e49b885291eb24f447a4805927a201246ac93d11a9231e49e88c6915f24f44574875927a21d2434c93d10d12426484891a91a7242446948dd92422372452c921114920ce49788328ffb24bc3fe48bb925e22ea3d7c9430f5d23ee49f87ae91f325143d748f792821eba47ac93b0f5d174647b85d091e723d42e848f191e61742419c8f10ba120c647d85d0905f23e42e841df9062077a40ac83303bd201641781de812320540484011900a00423fec7fd00210e1e1e383868a6b168c29a44eb8b4a13aa276c5a509d913be2d284ee891f169c24744938b4e124a224c3e5089111161f2844489630f9c25845b78b4216da2d9c5a10b6516d62d085b4a95b08aca5652cb84164b2aa48c3cf2921101e1f484068b8f16a42e35453879a514aa2fc7bd28bd5176114945c88130fa420454318b5a50c2a38c22b28e151561e79454a87b02fca1e546387de518aa5fc375288152f61049412a9771f949e2424981ce09229fcc3ed27f14fee1f693faa8071b3ca0153d187da4f429c1c3e127054dfe116937ea7cb0fb49f253b587c64ed2202c3e9080952963059378a6c316249b042b587a60ad2250c5af094109f6115827c850308ac140427f845609fa2a4c5ab0a9110061f4840088b70fb422d445587da1152229c3ed08a54d6e116935a893716bc24d44998b5e126224fc5af093d0d1e1e8834686970f441a5434d87a20d32259c3ef09650e661e7839887270f3c1c94391879e0e42128c22904a10936114824c84a708a4129428384560a0a171c22d05c50b9e11682e689770fbc25d44b587de12d2125c2290495107e1f5841e8a1316b428445078b5a141a282c5ad0a090d161e8834486930f441a442eb845a0baa172c22d05c90ba611682e8850b08ac142442187d6108220ec3eb083910661f5841888370fac20d445787da115a22cc3ed08b112e61f784b88a0316b428045038b5a140a1eec3cd07b9170e2d485c28aa316ac2a8454d8b5615322a5c5ab0a95153e2d5854ea6a70fb49a945c18b5217022dfc5a90b7d17162d485c4a93b0faca52546d86e65272a2dc3ef28b550de11594368bdf17bca3653778b5a4dda9dcc22d27714e5e1e89396888f08a42235373809e4dca81fd03f07f552e608891e6904f23844138136a96f177c3804847924e211a467c8ed119d21ae493886aa95f52bc37554b5833e071aa59c6eb29630feca57c88f1239432608791e6a18f431c86454ad8552026c14054aba84e2472a54c0632942093aa53c6270c3e1d82159c7cf056607f2a52c06b0c521082a51c22d0ef61dd417554a181ce038c01643fb87c20feaa4fc5e10046093aa4ec3d10e3205641a452cb8b421f942db510da21a130426c84d521d1443688684cf099643aa886d10d09c24b2a8f1c7790b121e7225bc3ef096d431ea4e90c709c2478aa4ec4cf0996430aa4dc4cf25994b3e27084cf259d52660d480db03f9525e3ee85a5292a129446a88d7127a24dc47188c9283e0754276482d8fba146ca3f820511de525c442882ca92f0a640db549583321dcc2528534a92708540c354918ef60e4a9eec0ad27ba06daa47d0bb22e642c426491768b7716842dd548d8a36144465444078092101aa45c5ad0b5214aaa44c61f0ca1521e34986910be152161e881590689520e2d087dd283e1cd4a40c8e7124b249c492547f8b4208142b685b6a8fb319463384a518d151ee30f864ca8f30a9c13f5477855e1abc160533ba1e64b6426192d2a3f7448496f84cd2675479e1f08041026e40fc1fd44b78d9e12da864d0c923f613348f354759d9a3df42668f42896f049c25b54738fd24ef4a2c85f0a8e30fb433485f0a8df012c41f546d8bc2008c1284409809a10221cac3cf072951ae0f081eb030d51a60f481f7030d519e6d49465841a07ac0e55463823a12e2a30d45928b9)) (q (ReplayFast.packedGroup 6 0x2e4a0c87770ef60a04683880984e644f414a922880e755cc0538b5929aa50d4a6b8d5b0412154c2c881bd0b1255d4abc8d351aaa345466582b91abe30f440494610cf2560c0398d072ac61decaab5573aae634541ce8d07286a1decaba82c92b4f1fa43cf5575a9aa50d4a6b8d5b0fca2d6410485530b2216242dc8d35073a23a40588d07103655e40cf877b072e03dc665827904ee035c22c93951a7941aead3827304fa41aaab9d573286a535410895a529ae55d46ad55a79a0e332c13e8273052644f2ad2d0990526466aab9cb5929aa50d4a6b8d5b0aa6164469a80b12af2332c15c8d5f0cf24272aabc271072d50d66b19435076e3452a1acd6329aa0844aab94351ab61fe42e2858d038a34d46a387030cf655caacfd0291f7e09647eb5573a2124cbc2709533258d50d6aab80a729aa358c5ac95731abe0ae466594352af155ce6b187d716b2555c0538677187a55cca1a9597841216e4a30919b2b5223a2ab9cb590412358c33b80a72b0655cc66585532b2e518469a80732ac60a1c8cf5557a9aa08446b195571ab65074a0583ab1a0e067c0be81c6aaaf53541088b5904121f5caab85b911c64fccacf8d5f0fee0ae41ee8ccb187a0354abc836f19ea08ec146829eab3f1f5c5ac820929aa0844aab85b911d2244433b86a7187a554631c8d24a9ab2f14a6a95aeaa8b182438254f5a86e1202a6ad5a51ac6569c6af87e92aa20324a7a95a51ac6569c6af8b59178a080405682b91996035407b881b11d21fa4aa294d50b6955465ac8bc5040202b4ad38d5f0572332c06a80f7102e4fcc61e95b12b3e56946b195a71abe1fa45ac8bc5015a5514aa855b18cfe0a8c147909cab4f2f14ad395af876a3452ad5c5530fd653e2ad3d5a51ac61fb4ad380c92b5653d6a7a8d5aab5b162c2e255abab4e4e7461e80c92b4a358c3f68b59178a0804acb9545015a0804a5e9461233623a414a95a984ca244435355a796b22f140568c3d2b4e567e6ad941d2816567c0c28f9aab4f2f145ac80ad2b4e538484c55a796b22f1461e80ad0402154cacf9460ab4b0f045e255a3a6ce552aac7c26123352026a5e88e311aa1dcc0cc9527101214dc69e958f1995568646b88e4ab3f01dc692559d84261634aa1559b86de5072accd5450b71565e0538b590aa611f4a5e939511d234f440d959581ae03daac9d52f07f5564634280d7289d535e3f594d6ab1f10ec9ca558d841e021c016819b027a071a9fbc15b0a114f4e05d93f690ab1a1c9e988550d51562e0cd819d0059520e2a98557290556263f085710b7223a448882b719961a1cac3c6790d51561629a84c10f25560e31c80770d4e245c07d55818d0a10f435493e7092155fe46b88b0aafb242c354557b8c7201dca6155798412035407b881710364fcc47485b90f521f5c1518d6304e209cc6839577833e50eaabac553039a54de0d09536aae71f84104955f286a52f2aafc68701aa238c47493f310362444a0b955f01ed55c60cc8773101155be3d987bb0f3d551eaa394bca9ef033c07594f7289d55b63f4879f0b2255ae1db8d62aad31c6c3e75567887a1a3c24846c98d921f3aab2c68f0545558e33c87e1297a518447288e910a622a4488829b08ee1aa435382650c0e1a0c11b955b215155861089438aabf0a44354555d8c82556e47f8836aab3220447585baaaaf154c2ac9483a9060732aaac7790b021e7aaa9c0d50d0e513aa65d4cb01ed554610083cd0572332c61e80d501ee205c40d93f311d255242dc8d630f520a8c497827104e608ec6838cf50ef650ec1c981e103e2514c19c87ceaa9f0dbc67a554d91ce226c21b554b81aa03daaa4c5730fae16e2aa3c8e91222206c47193f301aa1a1c9ea892f04be03e2aa2c5530ab61e7c3bc8d54aa871fd42e2554187e64adaa9fc60d26f14e062d69380913b227447455178286545aa9ec8cb09dd54ee29293eaaa7353a469a55379aaa54d62aa8d46a9f71de40d094faa9b353643545533809a100aa98c7eb0b16536aa97c83d112154b69b385baaa574fcc40b552983e6061aa93c773087a14daa92c0d90925548e3c28550aa43144c206951f8e22054c277551d82b20d22a8dc29720d541b68368297245d546628c8d24aa2f04f4016551583ca07cc0c45513819e0384151868f1a79544630f950f80be093aa86c1f30315542e34b86b2aa1306842a755078d0a1242a82c629083d540e33b86a6aa0307b408554ff8eda14daa7ec26520555356a6a8d24a9f7112c2a754f984321712a7bc6851a7953d62c5821f0b8953ce2259394a9e3084c2c685c48d5b06ac3c2854e8d4f1ab43d486a6a9df160c2e254ed84e60a8aa75c81d110153a62b48d46a9af163ca6b485b91d6216aa73c81b01f153963048650a9c7244435554e18ada351aa6fc09901955376342840d0925536e10e85c4a9b353342dd54d784261712a6ac5191a8d534ea3c8088a9a3065c3b684a50a69533e2dc94cd91d62452a65c8af102d532634782a4a98f187ca2e54c58c16187432854c381f2245c35554c1917e2232a59c8e7119613b2a54c1f3031d5266a5e936701f1525e10c8800a92b23d44715483834235529b4c20901624da42dc547980b601740fe5473802220baa30d3692979513e07b86a9122f207c48b54478d2a127aa1fc603296550d62b58d46a85b1a5435948ed8eda) (q (ReplayFast.packedGroup 6 0xafaaffc3cf07a657caafec6bb021e209c1ad94ab826e52ac37555fb82f61d8aafcc6c505c957de0e2803aabeb1cb403955f3812e09f25d6c137175a2382af8c42d0c26015c20955ef807e57b609b8bad046d57ae2128613215157a630e841eabcf1af408a84ae90cb242441c482785ae209c43255e58a160622af1c60d080d578635982c0abbf182caeec04f26f1576e3058406a967137426694b3259557669b3958eabaf0f441e995d580be092aae9c3c70ede23d2ae8cbb91a4e0eb467d55cf87de2a2c5478a9515322a4c252843d0aba4c2a364c6cd0d91573686c928f0626457aae5c60d080957263fa94daab8f08640ad85c30f66141aae2c70d0a2e1cd2ae1c21d0b8d57063fe8821026d56fe0ad8188a907082406b94830b7556f605f820f0399233606b88cd118e22d447184930f52563aaddc07f126208da1fbc055006e01fc9ff83f6ab7306ac3c2854cab6f036c06e802cab6b06740cd95b3810e021401655b1843256b63f595aca9d753ac1eb55af843e249aad4c721069956663eb85590b714c0e2ab843d2605565e10985c2ab2b0874400559184125652ac7c2090b7556363888153066150362b98ca682bb057401682dd06914f0e04b822b278539be2b385611cad38e6a068e6f0cf638e2ac4c63519695606a1b822b0aa2027c0d282830bce00b2abec635197d55d60b28508aae71c3439c556d8336071aab5d07b08ce4aec237930caac7049409081fcaaa315bc2b88569181d553e1ba8186aa8f0f3c0cf81fcaa87067c1cb485d85021a6442e553d8d4203ac24f4d4782a6351a9fad3f5054554e60cf9454aa6f1b14382553583da52b41cb465591ea55f2329c6530ba61952a8cc2010fc215b4aa35513a6ce03daa74c7e104125642a70c0450185535602a8242a9071244a1ec8b511d141ae08d82e29ac705942834d5f82b6141a6adc3ef07da152a6aac19f0395351e388832e9a0f112c6834d3d8faa080433b80ad289d22cea9e88b29a6b06940fe4d1580de03e2683c7b10f6a153c0f6884299eb012c0614ccb832e14d261ec8ff11e12f1647f888896b3084caa14a35808e51e40164a3381b209c4ab248ad8092100a42ec66910852156312841e85431fd4a7c407380e62f141508d1510ba02fc0828d3510aa535c6ad8c3d115a53a43f290272b1e2512456c073054234545e2885529ae356c3f2885d020a02ec05a8a351466154c0e28945069e4d8c6d4485d854234540398bc5041e2d6403988ad1abe30f415d8ccb054234545e2885529ae356c3f2820f0aa616442c489451a6a35546a3839d06ae341c67a83cf033e1dec0ac81c710ba05ec08095191eb607f2456c2a11a2a2f14039820f115a2d66a1c8b58915b215469e82a11a2a2f14a6b8d5b0fca082c0398a351466154c2c885b91a6a0e7447486791a0e24440cf943b0d521a1c665808504ee563242ac2a12ad63452150c073178a083c51a8a33079a0af415b8d5f19961a1c42a80bf016a02ec07f8d350cf20a84a6b8d5b26c61f843548915121623ac45693f31ac641ac2ab8d550b5606840fe506b8b72466c0eb82870545358e5e294d71ab601cc05f8d35014e083c2a981c5037a16cc23b8d4703fa135c76442a180e60af46af8bc510aa02fc69a8679020a0adc6658687187a358c9d4902b233e242c143825727e60a8242ac073057a357c15b8ccb0d0e0f2c61e8bc5041e5354a6b94531ab61f848358d35290619e4354891511d616e40eb88552a9d41ae6658073178a083c2c8943d039a341c0ce906a9a7b2f14a6b8d5b0fc201cc107810b280e033c8ac8d3d0b22162469a8d550cf25602a6ac073057a357c6b18677286b4274149919e9a4b05640c54bc5978a56bc5e294d51a6a53846ad94350fd601cca8981070b8a351c2a980b3057a357c61e86791a4a55443534d25922a22b423b83f31a49538603983b51a2a0af4a708d5eaa27535469a8bc5286a01cc1da83a91a2a341c10d87ed28a60af415b877b1abe332ca708d5b281617142c08d55030a2172a70c073040a562242ec0730216501c06781ed1a7a0e5cab3827111722174a8954d5a86a2f1403995311ab608141da83a91a2a341c3f682bd056e1dec6af8ccb0fc21a1ca7080b72a6a53543545535851e0a543cd913d050253de2ea85e50e0953860398bc5076a345415e8d5f056e332c34394352a62356c3f0820529ee1aa448a88eb29c216e2a7bc299052a414aa6ac91511d65662a1acbc50782358a039d4d529ee3454039819f16b30e74683407396b25354a1a94f71a2a01ccab9839d1a0e1dec1cb8097018e012ca7dc20d03952d66a7b8d1529aa50d41ce8d070ef655b46af819f29f62d646aa943529aa535c6ad80732a6a4c9aa7dcb591aaa50d4a6a94d71ab601cc14a953523352d66a1a94f71a2a0e74683877b00e655cc0538b5929aa535c6ad820929f6153c69e843b0d0a035ca658490a9ef01ccab980a729aa50d4a6b8d5b16b2558c15c8d5f187a55d4a9c8b5929aa50d4a6b8d5b2ae6029c03995630572357c61e95752a6e28cc51a94d5042250d4ab19573018202e49b194d71ab60ae46af87e1079a01cc0538b590412072cacb94f71ece07f2acbc28f052a3b8c89e82a9274155e63bb8282aaeb1f84acb82952335558ea1a94d52ae6029ca6b8d5b16b2332cabc95392ae6332c039943529aa) (ReplayFast.packedGroup 6 0x1394296841f08b23e5c7cc86130cb614bc2e88f9d12122094376937b0f1206bc2cd46718626088446188bf117620f448c88e10dda1bac31786710ba104de14b902a815304442f9891f0f823adc35c81110baa17cc2e983e7229a089c17f8137284e23049bd90ad085a015c6f780a9002119be309842d00ae104209bc91d10461ae41f386ed0dd63cac41088bb026e18bc31d8ab10cde37ba411c6b90222455c17f882304be44dc1288329104d1f062f985d31f163dd4133825f0f8245a47c491368f8317cc18887c103622474a13937a9eeb0c447ba513b852244ea856c4af09ca107c8c04f758ba617cc7c581110baa208e7ba81378d72044425784b109ca14b420f8459026e208c40790ad2bc2462a856d0ad085a4602856cdef275e11a48bf4f8b82223ade1898eb6923f0444188891f1d6f0994af6491f8622417475b891e9f130cd4128491f923e1f0275bc31102223ada7c3c77b0f353e1630a94d49f03427c997829723413dee19a82e69eef441c7bb934d23720a5c8564f77822217542e9802f1eee46dc82090ab06263dd435c8111005e005400984af09621394296841f08b24bf49878057011e3dea7bbcf7721353dee189822102220f9cae04f77852e46727baceb711853dbe0ad85029ed71eec3d98f578dfa1e6a7a9c7232ae93d0618c95369e6f012c0a58f33804a032a78fd375106d3be616b885f10693a9e75395ff1df108f6111823d047e51ca78dc1150d7a12c2751cedf1d1e3a8a78ac10f02613a3e76f82871d1d3c1e3aa87029e07220c4964efd88fa5852433c2d910ce20c2763c7df07ad3b0e448882902653af62ea85e50dfd3ae629784b083bf043c0208826812302440ef4eb7905204da03ccedf00f2181c3008f3c80f301e4b0c4eb1802e00940634e93803a031a743c5df0bae194273fc017004a0312606c3fb02735304257407982723b1c7788e7f04aa03bc60680432c0e0c1c11b883b284e204403c8e871d623adc26681051d253ade75b8ef10086095418395ec9d6f0434b1f4eb1ac0e13840828f2b1d253a1e778804304aa0c1c11b883b284e581c7588111099a04da73fcc0d027239fc02196071d8e3c6c7438eb71ead3a1e7438f6a9d6f0c4c75b82369cff39fc7514e87879e0f447434ea3852a3ae2743c6c5062e0b9273fd5ff1de2095c0828e7e981b04e4b0382cb1de23a9c79b8ec3007e3034b0c8ea31d6e08dc12b8e869d6f133c08894289d4703bc1658c0d007e3bc47838f41062e3c5412a82371076204403c8e87820a3a1a03cc05500f1303617683131e0d1f0626786b9273104e609c96350bca1f047538c0d1df11f061e883cf20d60c541768ef107a60f3402187c1123e20f411b82551e66580475147c187a20f3c83582ed2c6a175c35a85df26ae581c3e08eb71d623af426586eb0e4e19423e0c3d12c6a175c2ef93572c0e3c0c78f87c10e4e3bf435a872722d6175c2ef86511f0d3bf63288f88981b0f3c1e996268f83581c1e893571e3e010c1e7906b062a0bb4b1a85e50d6a3bc43e081ef1dfa095411b883b111e0ff4375845d181a15347c293d108be3d4a606c1c5079e1ee43e383cd2bf6303278fcf1f1ef612fc0bd8f809e3f1354265817b1edd3c0e1e883cf20d60c5417696350d6a4d5cb038f331e3e3c0c7b584cb0dce1e347bb4f038dd63daa77ec3d1079e41ac18a82ed2c6a1ad41658f031dfa1baa799cef104aa095c7414f1f8e4e0f441e7906b2c6a175c35a85df26ae581c32882ed079e3dd47c484cb0dda3c7c1d08c549e3f0f346324efd87a20f3c83583152c0e0b2c78184cb1e3d04e6b038ef1079e0f4412c8f33008604e49ab963520d61ad4176831511c220e44848f571ed63c6c265872f0dd504e67638f3300863bc412c96072c9e238441d9427027213847958f5682733ab409c8e8fabfe3bf209cc0431de2096447096071eae20ec447942707c23bc430a83cf07a20444266813907fa24ec0d7845d1f160bac00b8025018a04147474f8b8d6a1b147c5564f879e0f44176831305ca1b147b54f8b87c23bc41118835106619747c5564d90d62062af0c42d275d3bc63e587b91de2578274bd44b0c7d39fe73f828b1d2d3be677c828b1e79592e309863eac931acc163564780264de2b22c6c328a13cae08881369e070f4479593571e0554be11b952f07f13d162138f44ac87179414256418ea2192ab1fc111079e0f44b0382eb0d8a3dea9ffd3ff07f558f6184823691332264417563b84ce00dcb1cc891102601fab1bc811275d58d61e783d12c67046c175563186ae3612864c4e1219158ae021962b046d556e02b955aac5f1cbc039562d807e0984add555b84ca56ea31ed55b0c7958ae41b88ff2bd519be3378832ab27564c11b5629879e0f441e9824b003e0bac2ef824c9e0f0f3c1e88f412bf23c1ab13c0970509589601b842d00ae24c2b11c3cf07a619a40518284a73721949cd4c3d987a1902b10d55b0c7d587632e88329de35874778561f917e225aaaec5fb2aba2382498c93100fd2eb608782fb175958761e883d32885586e01f8307175958661e983cd057d585e0278402ac2b14e49e8561380c2107ab08c60d081157861e983cd2bc1583e0fa81e7030d583636186feac1700fc09b56098c161002b03c3cf07a2581609386cf05d5580e0248892880b182c2025601820a)))) (q (q (ReplayFast.packedGroup 6 0x10401c83fb112220f47798eeb046e0c1c17d95051e523c442218e988b3f10942fc8ec91dd6010c11b883b102205ec9d78e9881230bb4006949d0bf21edc2d681e90b560244764817d06323bac79483dd1e22010c131947d0d7a045411b962b06b23be2048c2ed293a10942fc803929710036006817d1d920104a4e84250bf200e41fd88911052029c0488a2889d30c5c2e84091a93a184402084250bf200e41fd88870ffe015c20984e90cde224440988291176044477983e30b3e4ebc8f3813300f60994176820101ae39cc2e88ed1044e1af478d87fd10663de42208197012117463df81f10d8a0cd417382e5003e1742514c18502fa3b240888e7b061a582a006cef3001a3c7413182671cf6129e022805f2d390036a4e800d094d12ae04b82a704f9129e77184250bf2184402183fb111223fcb358640801b527401c84c51d92129c00684ab14520c047934a2985da012c0e2936f2d0912ae176804b1daa3ba40e2814b05de046c76844a7806e010c0bd8e7a801b131421285f907c618442d58e8d1dde1ffc2538833001a088411384131da2129418c8a28894f109430885ad0b56129c25586bd0826352c02b831902f63a02777c5a90b5620d4443823707f23ba422e96969d1b17e432b865b2d063b7411b962502f63a32431c5ad0b56516c25a85d7002e4de2407d6112ca5110e3df81f100be0cd47c4824b0bbe110c172465fabc6061478b45d18496110e15383968073203c1868443101e00fc2fd8039293a174432f8e89085a556a32fd4d5007e17ec26684252ab63a522e8c44329aa203c2fd949d0b5216b42e884d7099a3dc40c28f2104c658ac393852a8ba300e479a4443901e00fc2fd8221007252741f186110b5a16ac2d78ef71dde3d0c18984cf1e720fbca0184b528b63c240868025003e177c35a85e508b63cc42218e8928ba0ca412782d710c61744153865f1df53bde40785fb044200e4095949d07c618442d685ab0b5e1384a3a8ef707de500c25a945b1e260434012801f0bbe1ad42f282fb08b63d547c682d706520942221c5fb04420f8c02b969b106a1ffc3fe8833088619ba7c6c8630ba2196c7c6480f8072203c76c84e11dd9203e40794d51dc9203e01c84cd1db100e601c85d728b618347ac84cf1ed900e6203949d2d421024748812b00723b8c21685fb04ca4ebc4078837061a5a6ab50d6a11eba13247ac56a1a9aa3d7426f8f6cac8f07dc0f48188a93b16bc2d68ef3293a3d1ab16d6470835586e13285fb060e586c005962cabcb04ac75bc1e903ee579242fc83b284e04c216cc85f044e20cc16c86571d6d5a7e022969d820a0222b4dc265046d21964328236ad3305e476456959116241c33e4ef5ad2a3bd2b4bc1c50b295a56a148ec89deb16b42d78ef5293a3d22b49c4cb1e915a460959468ad1f098c11b46118c2618447a3968d8b5a16bc20c568ba6da203273ec25904ca39f2ac9c0432b255a2604b8280ad0f50a40be83011e415a1618082f51e09208e262845f104556ee02a95baad0716ac2d7809908b5587602693789c1316ac2d7847b27f52faeb3b85a90b5a16ac7068beb1c12382c3ee819727953aae21484251e753a7e74f96151d55518610494609ef308942fa961c9ea33d442978f78ad03159cb3fc5731c9d2f165e290a89e030a5c1448f00acfb10cc489567b835e165ab3cc61500aa097c1205677acee3d9ab1dc4332c7559de14b8ee2aceb1c3c47a5673886610947a3888d1d2159c610587e507ae4f2496544ad8ffa12b4419566f8866097c03f566d97e6156c70c56518f6e1f14b28566b8e4e522ab34c17b1d29599e06b82092a5b54b407c5665a8523ce2b31c265275d59862d685af1dee52747a5565f8b5216ac2b0856d1c695976a6686a8acb71b1408d831905d159669ab8f1091ef1cd449288f6acaf1af42575655a9021cf2b29c7bf0f6e16a42d5847f0f36164ab28c17d0ec2522ab27d63528d258fe3aa948aac6b1834aee488d8b5a16bc8bf480390062232b13c017096958662d485ab181e39442ad8e56ac2b16ac2d79607814619a422d56018d8a0ba2afdc01d018557b62d585af08aa114c00a85d5112557863d485b8a73316b42d59398aacb0364ab255c18f7e1edc9b9879aa7eb0814a9b85b89cbf16b42d585590ad6391a726c5ad0b5639342aa8e5ea78b1f949e280d90d1e4fd2acbc7e30d0a081ca71d4e307ad55d63f094bd2a6f533435554e3a9c621faa82c89110264ebaa80c4bf1d6650a62d685ab28515356361945aa853047425a539987de500a987c313046d45fe030841aa2d71fac2c79596a15b303c7d2c559180d3e763c281ab072d3e6603595049f2f16842b586dd276e3e2ea4087389eef1fbc3b347698fd21da27bacbc50c7d3cae0f095009d6f0dfc1414ab185123fba48fc91f05fa0bfc7d1491f9f4a0c4c7da491d8bca0a0a48cc02f0801230e3f7875f117f1f0c35948258ef21522411c52f1c4d0ffe2ee824e826f19a422c402f809a0124027860d07fe182c017813710462092413c2a7049d2096267909e904704dc26791a1026e133c14b932e8307060c0b881fc8f83164c0d0859c8ce306842a845f3801601fa017cf77005e04de8229109052e42d2054c2fd21a100be2ea85f30ba600bc00a80131f0202a47df86b902220f9c1108313026e3e8433884af0962) (q (ReplayFast.packedGroup 6 0x5a3c8b856ab9e061cf2b54c70f1f2d5a9e03484f9083d5a968778ef9224957ee00995faad471c0c30756a1867609427dec4611f795a762119180ad3714946af568f884e460244ec89d0b755a2e1059192ad0f103427756838e1e1ce2b3ec11b05cd59ae21684332569512ea25807ca92b1dcca4a5669804a030a8c9c51f2caa16ea8bbc70f0e7945be8c9917708ca45ba8c9c46108d6464ab31c315038d597ea4085baacaf067c1ca565388fa4f92828d05122de11a4826505188de11848285647812e031a79bc1c51e6d58ae01b843300aa59e4b45807cac4b083c0e3561b991e19ec65e560b98e20eac627560380c21072afed43709093dd67ba83f8abd731c41e08b96abaf007414055c7813e0a02a59c50d2965570618595fc8977155425d4f978fa63e5a9fec51527f94f36aeb93cc9d73048c75c4e99840a3a62704c2091c11559e2fd969aaab70414a7045d1807e1742096c4c902591da61e787689cbf1644ae04e4d9cbe3932737c55b1cdd553e10b954eaa930364ab355278332549aa68c56129a14ede2d093b6aa7715dcb2f4f8584be3e12a82c5252b8d53be10994eeaa030814aa443e1843254ea01ec3e10079249e10d8926a88f0384a2354bf8fda52fa9b0c5ab26c147a6309861523d1537e00c801b290d51f62fc967ca8eb013423d94dea80714e422c53cf8012052a9b8c5f900865a3a6b1c7231ac54dbe30487512911492630c861b0f9d47ae36283170e09209e30f8826a1fb182cb014f978a363e5a867c70f065d42b62c18b58a01b16e4a1e84929f1b06842a646d18f861ef436894869f1317842ec864a9eff01a420d4f7983d6078c0e44f738b0e12e279dc62108393cc63e587c30b5a058c2838f2980ca07f2793cf2721a60bd485c4f27861a0bdc8a84f1b841e03740fe4ef989b6138488f4ef79e363bdc77c842d25893bde77b900e9e373c6c77b900c9e373be49564f13884a4602788d2f3084a4cb2054c0a905f60c4c92940a98152442a77dcefb05fa0bec87e4efba19e0c4c9244ef98866109c9774ef7a052109480d4eef8866109c8f54ee9a8b23e3c1284eb983e207bc755c6c905d13a862d780e103f93a662ad85b6844314541104e478d3217c2683c57f0896341c2e281e103ca153c3de88429c130354a8994bc928b1f944a24d4b8cee1f543544d3581ae1a1424945418142150422c4c0d812e0a0a5f5c7e70ebd24fe10a893f2b6616ac69a4bad841e02fca034a2984220f7249dc6852ae919be26184d909ae2eb47a144bb8a1a24f4ad085b488870824acc42218fba55ca099c31305fe3b42006c00d0b3d00e6a6a8f58801b00e4a6a800d293a58447048f5d026604e67ac852f1e9904ce7ac85ad0b56139c25e8e46801b00347ad412d82223ae201cc00d293a0f8c30885ab0b5e3aac51485f9007259dc7649429026604b475a8ee71efe3dc4787822100861af409c8833110e0fe422e846127f63d3a09cc6570cb65a0c7a7412d826600e476494292cee28a42fc800d293a3aac0968ea11d663a74a8086bd022a139c0218c0c825b04cc01c8ec9285200345148ec9293a3aac1f1812d02f2110c7688ee50cde139c35e8115097e04e2221cec90bf2010c49d88871122222445d881311fe12ec22196631d2a3a0427395e688871c9c76484d1088614440e28bea927716a42d583f907f61174b4b84428cdf39ec77284bf127512ee33795ea888712fc2688f728267527400680391d923bcc9ab8335285204b63e2862d0f6e1d9c7558f5b0b5a3c743998e0d09ce3d6201cca290bf20034a4e8eab1de600e402083fb112220a441e8d4b08864e6436284bb021a04440998ee5025a23841318f21066a3a3618b82e6897700e42fc812b1de6479c17681f703d23ba2221d49d001a28a401c8eab0bf212ec8f3844305f63c2a25dc10d09763a32221d49d001a110c51480391d5617e402083fb110e22ec768810f29aa3a62221c039145217e4006949d1d56110c787810f23ce0bec77344439de6352c5148039001a527475585f927323dc4773811123ce0bb418384431e493ba6221818a9d330bec77284e72cad3a36088810f1e1939d608782fb23cd04ce09d813305da043408784bb1e1a3b9436282e7060e0cd47904e73993a145465044bb8b5a16ac36184ba9a9704ac0069646945328a45d6d4d51e7128a6514949d001a3cec27380391d5616b46fe4a29801a3ceca4e8ec91db250a479c84e70bf63ceca4e8eab0b5216b45148e8904ca00d47058dfd0a364f3a514cf3b0f6e16b43e2862d02f21d9c78b873304c632b232fc6c50e0113a601f9371046d00360068f350cbe3bcca4e8a29085a352c01c80331dc6586c78e84e9175a3c2a6a5d6351d9128a6af18e908ffb42b4604466f9dc60994748465f801a19bc771800d04ca197c748466f84c6099c76c95e31cf50036006859facee3aba048d6771ce90036a4e84250bf253540068091007201041fd8891107a167c77282630ba30c1c11b459fa93a00340488041084a17e401c83fb112220f477994d51e42167c772969b05da0bec2e88f0c8b3f3c840c28e94812317e4764942902fa3b9479080432d0e098c11b96252cd10036a4e800d01223b240be8eeb1e52098c180859e81230244006949d084a17e401c804107f62244414866f1dd609941318a291e5119bea4e84250bf2) (ReplayFast.packedGroup 6 0x518cbd2831caffb0104270943eaff70854bf157f9862e1e6abfbc6cf2f49482e2ff91e69fc73f8c1458fb6a2b7482c145915aafeb0d644a257f3873e29dab2fc7bd0f6a1e6c7ab965eafe35fa45ec83a91b155fbe3f09536afdb5b0cb62828b2d1d5fae2ad8e26ae9f085408597c12e9d5fa61da839d17a55f9e3de810b1e56036cbb48396afcb14aca15570f8f964e0429e970eafc7061c0c697e182b614aaa6cc7e129b13c0e3ef8f0307ad5f7e1d48d8cafbb558c25a57db8032009c06554d98cf25362becc2732ac95f5eb7286352a6d5f5631a86aaae931ef43da9748afa71f0c310972f2ef14be63e587c925f1443e88784cb21d95f463f183d6865b1c3c19657cf8fc61aa2be6d0b3299b533435357cbaab252eabe4c7e129b15f1e3da87c32f8b1be43b057c38df21d8aba1d4912e865152be0c1e303e6042abb7c1872ede051c06556d3ada60baabdfc2eb0649597e37a9090aad715bc2dc52bd8fba1454b2f8220a0f707ac0f980a526c5119e83d956b08ce11c423692bcaf7b0e9c6c64f039e061ceabddc43d2119090e02c8242af731bd419257b78b065422bc6c7df2f195ed62ae9746af673c0cab957b1861a442abd7d28b0e5a4a3abd6d28726461cbc98f57ab841616eabd4c91b0f255e9eb69802c81e703cc2dc57a5824e12e2bd1d00b084e49ca816d2c925e6109c81657a1828a36a2bcfc59709015e760a28326aec30b6cbb08394af371f5c806579984125adab45c7df2d155e5e0f085c4af2b105c036579387d25df45435791874e2f4abc7c389063d5c3e3de87c32e1d5e363e98de6a4f349e494d842524d55e2e1d28d8aacc7067cb318394ada71f2c3e4811f2da5227644e8436af13188421057878d8a0b9abc2c0e109355e0e06e806caf034094975842d263d4bde96a9037084e4bdabbfc66305095df681292c1084e4baa6ffc55b0ada37fabbdd025258210cc98f57378c125cdabbcc62108315ddebbc97772ef6145455c5779aef22c52bbdc51f2eed373e98092c12626208c98e4db99b72373c28b85111b6d5de6581851315955dde57f851715815dd63308456aee72a1c4ca83b1143d5dc63879746aedf1f2c3e4976d812a024c0fe576b809a030ab6fc065083913be386840d2dbe13babb4c66305015d9e2b88c86995b32dc2898cac9bb7027c0fe4dcf9b82143c6eb4db99bb636e428e8dceae974d8cba5802c9f17146c7c557658372032abb1c2db28aa5d860f58348aebf004c00e80caaebb007420e54958b42525474c575b84125aa2bacc66304fd5d5e21e9306acaf1bd4b9c42e185c2595abaac5292b85549620695250b755d4e30c864eaa4b50f4a92575180421072ba7c187027e051cadb574d823657daba5c13f030d0b7e1b582deae93163c3cf46a38bbe179435157478b4e549c3b988faae831f2c3de87c90f86521ca00822b045a5d020b0c349068e058412757458726571c1ca5743834e0a02ba0c34d03d60e62b9fc19f05b60e52b9ec229045a0d1ab9dc6632d115ce63de87b50f3523ee46b88faae6f18643254e478d3a391a889c7d30dba1ce2878d113097e43c2b9ac01b0052032ab99c58d29b55cc61f58508ae5f1414280816308395cb61f783eb0a015cae009801d037a032ab94c35922ed5c9e0ac837328910b7e16f951cae4b0c448d8572385fe4542b90d189084e45e239fc6c30e091cee39f87a70e755c663eb9718ae3f06840e4571d81da07f2b8dc205164d3e2e3ee86e30ad23e2ab8cc56f0b655c5e37186df194d43e628390f90a015c5604d8280ae27388470386e31a4d390672086e31a6d5c4698f92c1084a4baaabfd5272afe5522b87c55103d61422459c0d902a622cab86c6e500e55c2e36f86dd186922ce20687111165479677791e4ae134a2c93a842524cd3e2e7c585b2887318ec21c5707894a4c6ab82c5892a115c0e3ee85baae03009400f80ecadff0b6c9cb56fda44e10cc90a56fb82ca0d32b7cc21f2b595bde2b896f5815e4262b79c15309d95bc63ee8cba815302a47e5d1a1216a0bfc8a6491f923e3f2ab77c7d70ad616da459c8b309254aee2ae843d25753c4e789919ca23310f497f50f982be12e2875d0eb21f2109488c4f119e224b22789cf1322e15bb616d9454add707ac1a656e98596433ab73c54f0a920694a2856e58fc216ea859c7e10b653bee77d90b2adc716042a756e190d60cc2b6fc1dd09255b76219842d22d95b6e7df917108664672b6cc16304a55b5e02183fca897015ca25964aad8b5b1481556d5871207f2b69c12303f93a86070809501323a84b53849aada306ac0d184b8ad9f05941a556cd808608dab65d02b265610b497856c989964892b63d04125c2109c97e56c5a58e109c97840f3a6ce03ca44ac8952b195b0e90a921b084e3fa2b60c86906614be6ab184b8a56b4ad481d901d0846405a95ad2f9256a10ac96b52f9884e10c497c4ffd8eba194a48fc91f1f5e0bec7fe4f578f7a1ed47ab56bf98da0d6462556bd80ce0942b5dc37b0ca5463623f8402a167463485982ff2291465624080c6a0bb45ec82e846323295ae671586771c5d5ade3ee91929bf319dc33c8df8ad6b16143cc56b3a33245c42188fbead6306ac1cc516fa2de46548bd845f23695abe035824ead43019cb5056ad8cee19e464940078c2a59e4003863e9f97247c7e5568f9f7e))) (q (ReplayFast.packedGroup 6 0x4b12892c42f08464bba79dc0611e75430e8cc91f104b24c7a860d33b221a135c25f911489a3134c26892c8a0c7017ca004e4f8aca15c47274545814215140d65057a0ae06c483150b78c0e010ca97507f899e41fa146d047051a449a852d33f099a4492841d0831e673ccc86050838996138485b5063a162430c12c90eea0af418c826825921053d5e301804109c252c4377469f820a00be017869f2f823d5ca244f9fa0ae42927abc69f2f8200bc7ab821503113d5e3de87b506361e6a017c69f1f3e1abc34b86950d2619fc3e18f5704365f1cba7821d2a6257242c0810b0aa65f0406e96df28025f9c1a58525005e4a64bb8574f8d3e3e7c3578f572f8e086c34b86950d261f0cbe082152f42042cbf380dd2dbe43e4a0083ef25325fecba7402fb02e100c20080170bae00bca2894dfa62e4ba421690229eaf05f434f8f2b2c4a3e7c34b82150d3e1abcbf394bf0f7a1ed4bf88f570f36605c37a94df26f16026a8d9228988f0d646235777b01236261ab83631b1159763f0965d21653f6e7ed977704ca095c90046238c460932c0fca7b073e26b2a67c7e1299e1aa2c0ecc5f19020d6462157a58f961f0c87c852b2f4a14f49c0551bb0360a2ca8d581b8532414ac0bc10b280e605c77b581998be251463e581781ba3ceabfccc9118c20d646225173a012476c93891732549484615582c09fbf3f7c8b492111f913f7ebfc921104aa3f7abfcd00904ae476a908c26104b644da83cd16920f20a249085743a0723f6412c8fc2a0db1ef43da86632eb25fe4ba14f95b02e3e5282bd06d227e0a4482b53e1a3ea4f84815581785220a5c7d950a5a45e429414491aeae5f5cbc90191b704ae4102b97d72f1f9209647ef572f84ca5cbac0ac0df0215604e63583b51745604662f83b5173160266f2835b1add601e6358c4906b232dac01c20b040a2e5abf4c63b0c723962b9bc293050e417a7edcfdb1f8a096481e4f9fa97e3e7aa39d05b04ae41925d0c5551741086e10d94529f3f1a7cb9b82c080b30164a394f939f2609647cf5793a0b6097c8235777a366097c89a4abba18e095c55d573781be4ecab98d363292552e630194b8ae5f44dc12f91b6ae57435c87184cb21b5479e08884cd23cd597e19383350649595e265943ea533604494c8fc71f6209747db5299a532098c12a8fdca5334a64803562b8bfe17e48db52e18bf6180430392e0a803188c12753f7a33e11848c752f98c460abc127529984b23f428eac2592ab946f601b943ea2e7097cb155035a06a13842669298a06b49cc2679268a033476c14591bc9f5f40647d38fab09963eba80cd01909c2133481a5019a032133c8084f33899a46a2798c6bb0dd9382e00b8f32958f3fb412c8fcc957f1ae43764abba18e097c8dc92cf21792ade8b990b1099e45f2559c6f90ca12a160d5945493271444705469f81fe041c7989531017e1a7c3de87c30f961f24a1282bd05765cec4c94a5fa006458c12b91d493271a5434987bd0f6a1f0c3cd879f2cae1be42c2847f25f22a1477b90f92e5e264c1cb9491062e50aa4c9c7b50f7a1e7c2a9879b0df2264cbbb970f15662b1c55f8a5f15764ff455b4993950a264cb8797e92f2543e69fb852a950b1a541f58f3b00425c3a34fd40121f23cc405f9531020e03fc3de87b50f861e6c3cf8f572cae1be42c292f930060adc34f8a85300e5cbcc044a858f8614ac542815b2e61500687c87bd0f6a1e6c3cf86f92c225cdc77b83eb1e7652fc010965f058143e635098029e631f0c87c82bb0f7a1f2c3e494251e621ef43da879b1eae1bd4b95959f0f961ef43e487c3293e5002b95c9c713925c3e3de87b50f36572e7ab86f5290d3cc687c972b0d2a1a449f286930f7a1f0c3e587c9284a041c3da879b0f3e1bd4ae5970f1e623bdab95c6950d261ef43e187cb0f92509408380ff2b865724b9595331ded5afeb5f8cbaaff7270c4bd839f137d43e63da87c32ff643e437c97ff86f21d8abe7d0252332095c8f84cad995a145c28f8ca8a1f3194cc0186a1055e0adcbfd98150f6a1f0ca9998132e724f6c37a97ff21f23bdcc0b87b50f7a1e7c2a986530cfe567cbe75817ab3e603e640948d18ed5feec0a94bf05821a6c34f86a127ca5c3abb7cfd7301d5c3e08380ff2e1e5dbcbfd86f92e715c3e3e587c928be5cac1bc81710a5607f4b8781bd0b296056ba4980330275f6cb9a965eb0236044133825b23e56046945825f23a53f5ec088fd71f7d604612d8261225d603e8e9915f04ae3ffabe7cc7318fe19e4be7577198e632046118c5f18ea31446218c7b0fbe0f2cbb8580d8a52194a7ebc2551fad602e9338fff08664a2ac04d8092eee42445638abf0a362acac04ca852f260ed44ca58078d420fac79d80212cae4242c02cc7718fa15b45cc4a85a122264e54283b513255f4e6408c770a3631f2798c4191e765f4cbff853d1e61600ea5f82c0ab3f5bf4acf576f82fa05ac0a2976eaf9f317c63f97cf122a23ac96583b518fa535c5cc572b8f961f24b538f3b2e5607f271fc63b0c7238fa8dfd1bf04be099489351bfa286095c8df56fdadfa097c132912eadfb467412b91f2a4675bf47f44f959f2a0a2c7c84fa1851248ca558cfa115623f22836c28b20d95f0e3da87c32f854ec601a93b1046d60069b1818eaf4f08b4bd357ff9e765f4c00f84b8af4b) (q (ReplayFast.packedGroup 6 0x17c2c3ec2a70f9161ee292859cb0f31facaca45bf8fd616fac3bc69530eb1fbc359518d809a4632c39c7f50d6558f6131963cb0e30264063586f853a0b0a469c01f28a1225e4698896b0db024c04c8842b0d70124044586984c6174208ec11d0059619e3fa85beb0cb1fd4a165639806e1af6b1c83f885af1af416b5863810a5122c30c65b089158ee02a963ab0bf1a142b693f48103149c040585d8b0256bac2dc6f10dee391ac2cc3d10e321f3a09bc0a3026d18a603586288b8308642e057218c92191c2f852178fea1a542e281e5093d433600c8027018d3e3e7c78252a16342c418982fd2199484e9099217085a3f92b6ed8592dba5c82314c629083961667e38fb9084a3eea8a3c71f0a0d42c685882ff228d615e2ee85d50ca1615636482e4ae275c4cb868d1b0dbe3812c29d85315f62c843718a38b0a75c3457c86df14495c3636e970cb0a31b2c36387ceb09f1c6c3e786cb0a1161367178d2b0dbe38b2360c61f04a11afe36086bf0f9d5ece10387df2f660f5ac25c77b073161269e887830cd20e5ac23c76d0abe1e4aa64c39502521e143bf84b29e4b0364a644f239e4a3c8c0fe58458d1e08ec49757cb84165f2ac21c7150e2617c2c20c40b2a79478e3f386f923c560fe3f983771451589634286a89dff081c77f54c3840e035c3f1868529854a7e1bc8652a4770dcc9ec4effa9d603e2756c2cf065d3a3e3f0958e975b1f6cac788e711d2249448887350f8f1eb435540838fd21a5404187c7175a164435995db09152eb634a87e90d6603843e3944701060fac34a88430b5e1fa430e9613175a3ab474786090ca21c5c451893728221de401384589d5b4e24ada85e926a53a3eb12879b0eee4d4a5d6cedf2c463ab414b82891dfd1f1e082808381c21a5442194470b5e083c0858bad010616bc34a8e8f2475020e3e38625253e4d4c9e881fd01064d8294fc7bb0fd2175435986510e821e6a91dc7e9126e1f3c3bc93d097d71bc45f544fba4764a7c17e9162810713ec034841e81031c5c283400181060004040583d809a5292bc6d78d18ed60e620c97792f8f18943e757a3a492192ab8bd7172f8d49f6bd1927cb053145cc1445c38fe214a42e15835828604f41e994a103fa0674a8b57c780e632943728cbeae6718d461d4927af8e163410985a9124e60d406f9733021660943da85c102f605bc0e49547033a56d4c1c983b84520ad2c1ac58d2b5e60d2c1cd437050617542038488b06f00640108088b06b56741645833a86e0ad2c18c45b0eee1e7abebd7d7190560be2e99378a67f0e9c1d98d8e924f1634ace982f124e0b02988d311269214bc99f582fab3a0b0abeac7db2fa960a634287db0c6a1aac4878915119660a2c16d4eb01ed60ae0ac8186a1eb43d4883485f807e217c11b50f7a1ee4bd426e92ae9e07081c7815829916e13bac12c3ed07d21202c0ec6c309654d669ac83af073a33fa9acd3591a1d429685292e2aea3178cba856878e1a145cb4357d7afae30babfcc08900b6018424f57d78766317abe3d59d017e1634ad782c8af87106420f806510855e9e0308088af1b329431a8ca2ad575aac1eb57498cca114ab82c37514515b8e3de87b10d655b3e3ed97d6aab31f7c10594bb0a3e5562b57c6490c8e0332006c00d1ebd04ee10c8529026b1fc440040058276001409a562b86ea1c12ae7d6bb0591559e30e864ea7eb1f849fa551b83b61242850c4dd099a42825cac3a1172943d6873842521e94ff65cb8c71075a313a5efc56d0aaa2f7a97cccaf1972159c5d14ba18ada2e82908c6390d4d41b62aa93fc9c1b181cb154db98fba5e326c4c7792dc5360601a956685bf1c7416f42e18efe0b82559c7792e09219e39196ce8f9318a4b5744ad87ce12b2113c22710cd1bd61f695ce8d3f1ef43da861915661e6a017d06d0f961ef43e487c30dea5f0c01794250ca500be6c083e9005e1f2483682150d3e1f2c08084070bb6609400493892f4a56ca4c9d51b132638642868e0c9b031ed437a9595005e021483686f52f86086c3e192f927b2360479d8d5f242235ecb88980f1b7236241ab83630a323612908d2872f861f0c6af98289b031a8434a82c08deb1bd490886af301935a6bfc8d811ad2371a6c0c35706c63602908c7c3005e41b410d81050202042437a95312e92021497c93d90f961f240b781fd02f6021cbe388ad0a160c7490897a5813e5002908d7392f4e1b4c1f693e3139a290c56f8a8b133a2ab41ad863b04063c0a37ac02f20da05ec37a86190d5e60943274d6986b635a237ad06d005e0404084810504365ce4be386f50f7a1ed490886951e765e943cf4ab38dfa2acabf7d7ef2dc935eec0e8d679af60d6c1b18d66b0536084c07ccad301d35ee6bd83571b81609e31b863b1c2e38442ad8bf0b04b1bf41935823b046098c12e9132b04746b412a91feb0434a2c8e9825922bd605e839829124196026946907308de499abfdc7dd0b6d5f9e33e939f07e95dc60d095bcae9f47cc12a919ca26b09741319134aa5f11b483951d7a3ae4a8412c9164a0db54bc34b906d0d3e5002a97c02f297e0414908d2112801264ea8d851b1325546e7008e050a2a37f2a00d51b30124274144919ea273500414b829122715006833828b20994bbe423887ca1572c0458584a515ed3e868db8fa12155449689292ad0852) (ReplayFast.packedGroup 6 0xfac1f78f5300560fa4106815b0a0664b48fd81cb30a6067cbdf592d8bd6176437f83e907d60fbc0bd8145202a614c97dd2fb084e4b7ac95c3ef0a3214742878b15271b537457f4dcf8fd21e7c3bd992b0a32373a918d231271a46d2c53c3eb07de629a88bc3e907de4cc496a84cd222d48c614382952461373e3f4879f0f7a1e84c9383e90bc20fb41f784810d664b446e7592b95420e7453b52bbb24e0fa41f692bb160e15742408ad8a577649c1f483ed0ad215542408ad6a56717ac2ec98912e0a1c1287bc2a1324626a428c92b307d20fac98e92ed2586109c87b817b204d4ace1f483ed0ad212044ce50f787de44142669314a1cb0fa41f790f707e643949578ae715ca157425292cca55f0fcc1f483ed081a4aec57e50e587d20fac1f792b3255e132487250f787d20fac1f78ad715a22b54252840d21ed64a63a89544b24f06846ad59258aea15745875923b232268ac90c3eb07da19fc34284a115c5647e1f483ed09060fa41f6846715a5647634a8498b2375644a959564b233643c0f6991915ea068457983e907d60fb424d8ae3260612045695919b21e067c53695af1526535c1d08afab22f51543bd83190f39643ec87991514494e3e075938eb22b08340a281cab2270b6c842591194923d4c578590fb21e0ef457d590f85da17ac2ec990f0e0a1e82c87c2ed0bd600acc8782e72a7229b4c48839b1525643e17685eb0056008ca3682e90ef6550cc8780fb2475643e1069438b21b26e41d789c4b2171c641a394a702c16426a9996170391641e1b98d24a0bb0834aa35051a0a24172b8fc20d2e3d64162bc8bfeafa75f4cc828cb70a3a3282c82c51f0a32329297cd28f060246825d0cba125f1150e3e7854331a5640e37d8764b203147c6a158ff8a4a171a312c34b0c4a1c8cb0951d984764762c7ec36f2909464e3879192b1f70dbc43358f998a20e9c64158f78a4a502ac7ad2c92216133498d489d8a3e18ec44e4c078aae15c42b48c06b1e7189438b9612a16315bc2b48ca69e771a5479d408da1620232c78c21d02695b56bb6971ca1a7447485c82fd21a52cbe1da8b2e867f0cfcb6a58ef8fce1d9ac76c12726ed49fe230927eb1d745d48d184cd217163a63f38706b1cf1b0c25c52e181360274335517b8f861ed43b34e0da5c238348bd85f522f1639637886f70be1638e1e980e3014207f2c70c15f0a093e1e3f68f86b1bf0a0413e98dd8cce0e52c5ad8b5213552c6a5886ecb1b71c5c28258d9a17a0bdc8aa578980820fe2b81c5f90c2a3dd2ac9c6072b255bee34a97889233246420155f181c2620aa6ec15b0e2e149c282543d81ae144ca6e943d1d1d5536102855b0b714df630f8bc499d30d6c6745243aa9a5b9281fc2092e052f160ac96bc91e340fc00244a98e465bea1f3c433178a51f2046d24322f900c610b982a8023015c30983e7006217d4112808d0cba23c4417937d002212a4af8453f8cca14fc22c58d78c92610ac6ac0a30cd20a02c69d8510971192e2ef85d70c956346361853909715c5e1769716a4771c6491d58918fe66242c67c0c328016336684839d1a2d55a608684b8a95716b4ab448b58d920baa29bc43d0ee60664a93853711b2075c45a84909d431ae408894aa893b0ab412743ff843a026424e87b50f961a747509594823b011c08e40fb854e0ffc03a40f581ea075c07d47c78fb621f443f892512221f1c39e58cb83d60e52c64c557087a14de2dc95a10a6d631e2a995ae82673afc0998eecb18b174c2ef8706abaf093412585dd2bad630ea6694bcb1371fccc4d4ddb84fa026c6ed58c186c652eac5fc687317b1f84a9b8e8eb1771f84aaf8e8eae5714ec2595035a06a5caac5bd70b187d6136c5b909e9c836134b868e40b1732a2c544802c85af0fa49f14115822a0b5ac5bd2c908de4cbac5ad2c508de4caa988c5d90bd6273456f8ad315ba2b8456b86370dba1bfc98858b38bda0c7a948c3b7073a3682921d0b124860bec879526b8bfe17e4301934c9c7f38fc6488635191d43769359291099a4372980d321260211a484b58b18cf219ec72d58af8bc6176c326583b8bba17543255139845660ea842c71906913cf6ac581c69daf44e490c917b05124212753ced71d4e3b5c14b8f3ca667185431f52d7879e0f4418a82e2a5a31d44a72511b808e4f3c0dd9388a1e343c488d92d7099a4cca878d0f109ae130c9684eb982b20f443e793d9069a0dac1c68eb8ad831a3c45951938a3e1f7431d835b047645dc8c9892303aa5b02bffc6f92ffd088e5fc8e2f0ae638a202cc22300b162b62d685af313d62ae30f864eb153576c7af58a78ea243e255fc04d2a7d21963028865157d12c608884cf0d7212c2c52c47b009a03129e4ce8f27925f42c51c55f1279332e2b08ccab1431c5c28047a78f4e1e9425284ed0a6a232646b88c8b13f187420c41a583520692c4ec20d0311626e1b88a28b1330da4a0e58938356362425b9892b12f224c9f158958356624e3c28394b1230deca20588f8c3a584a2f6c5db0bda1bfac46c60d0801622e30486fe882b1a7420a849eb11311f49e841a5834a00b2bffc7e72ffd125e0f684970aa1621e32886b2b10b08642e357978fd6525aa91c49909361f0c0f985089b1306aca9147818fd61604bcb8d888efb1df43c085f0b1071a54421588181c2127ac3fc61b0e36))))) (q (q (q (ReplayFast.packedGroup 6 0x2b42c5909d0cf20eeca5f8a2092a31284014801b12ce25444b882b912e6424c06183e907da0b5c242896285af0fb416b509380520fa400d83ed0b1a163c2c18963018e25e44b6867520a210f4149909292a3254415c897292a32544c488974aa6f1be43cd496b92aa3d4c4b549518aa625444a484a112ce1a144a6904d8c6e4fd24acc1e107b9254625089670b4e154c2f5802b0052006c1f683ef042241344aa83c912a225d43ee870f057225cc34295e111c623d43b595370ce225644b6819f0eda0e544bc82e70b224acc0639662abc31f742d9851f12c154de1f683ef0ed61dcc338896c92a30ae42a9904d307e25442f5802b05ce12844b383ed12e61a143f095370b2254e4559896312b214dc4b65537877a25e2826d04d313625d2826c3eb07de3d4c4b582110942259c28a904d12a20da4a2982b912f225cc34286772cb941361f583ef1ea625ac38685150fba25341b082b912e618dcb2a85b28b87124482682b90b854656a9b85b28b87170c4ba8f8912d225cc4b0863507d20fbc98b92c5098a4c922e1d195043e170a8cac96912c225c48ca95218ada15544a4992712d94656c9583e907d60fbc98e92c3262a4bb421284cb264a4ca43a298a6a09b12448ca904caa0b541458a87e1163554163ed87dd162546568ca92b30bd600ac01185d90bc228a43d987b10fe61bfca8282a704a2550ca8e979d05d154163d993d92a4205142f585d90dfe00ac1739241228a28641d58a38a623067c17552b38422514a8cac2b907b646541bd80230bc23e24a8282110052179c98881cb03da067c14182b525665ce2988c3e907d605e477b959f1391465615c83ed07d2006c0148211262246540e65311b24e0fa41f683ef2a4206e4244846706f63e24988552180520fa400d83ed232a073aa82c36f04a1413624880290036030c8265345a68a2c6295ecb1316364af4580550193123d4c4d253458ab62c3a847c3ed07de209282ac6852f91413625083e907da0fbc2448467139a2b444ce80d705722b7434280ad1a7a2b84a5f8a21045e416482a904d098a647a846c43d1455408e06b86851a7922ae45585670ae62c1a455c9a90ab2269a248c4a1151e257c1f683ef20462a2c2488a5d1b122a6421e908d016222aa846d02311b300a400d80c691570fb484646f596b20312248c4911542128454790230dea1e0455546f591561244550895f20462a2c37a802900362d644c880c5015e15ec84c48ab89222a844af84a1151e408c5458781155622ac1d689909157154c2508a8f222e2a6421e952711b222ac9ae449189221284547908f091a257c011801b07d62a1c4e2808900ee406a847d5010aa6257c2508a8f0412423c55587d70b72238c1f783ed2a0a2a646c48a5d01ae169cbcd95d3268a2a542068a86a68b4d1455383ef29b94d161f583ef0e1e1c3451f8f531529423e1f783ed2a0a2a646c48a5d26c20ea44c84491aa0a2a64a80855312be08242508a8f20462a2c06b802900360fb41f788a72a4211cc9a287a90fae124455588af26c2238c0628a930b6a12fc847534592be128454795010aa60824a9093450b7154864af902301622a2a453c8a7115622bc47495e1092154162508a8f20462a2c21e895f00520fa400d83ed018e02c48288295212554062508a8f2046257c545802900360fb49818a99324e264406296f6a0470fb41f4902309014d16474881b2b214bdec938a98a5eb161c54c8a930dba611a811c4a1151e257c37a92f71542082406b92f50b22161c5558a992b3223a440d902301f14cde14c9590a047257c81189c4a5f7146454952f580520fa400d83ed25e94bde01483e900360fb4ace92f58186121296ad59d257700a41f4801b07da030c24147819516257c014801b07da535c3c08991018a2a6405797ba8deb1bd44e2511f87e62a4a88bc583324d408628f96cea02b08642e145238e2e148cb9646f589422a3c552868512be035c95d86f515561f5488b90151542408488f957b150d447e1008927132140865528aab0faa0fa41f68a8b0cea405c810962508c6245440e80f4a22f408c4af46f5954a257c37a8a992046445a37ad2bb12be1bd4811c077150d207e31b893a8deb14b455284a1151e035c1f5911f1542408ca8388b9103e03e410089910b1e249ca8286f4a04700ac0118029003610f4c5c858b07d20fbc8079023204e131454952bb8046006c044511fa22e2a6410480f9103623a4a5e85551525445e1f683ef15661de44c885490aa616142c08a8b154202bca3050fb8b0e649a87bc6750d51128635084a0a1db29743b690e59b122a6280ac0d7041203e440d88e9297a110ca8085531532649c4c848cd881a548428988cc89430fac1f680eb0941373e150992300460fa400d83eb21ee4aecc958dcf057a1fdc04492f7145217641f485e107de4accc48817d0ca243b48fd4dcfb2564aec2f585d91b9e4d1480a86ff0a5643ea80ad11721f643941f483ef202a447c1f497bf2585447e1f483eb25f54396c93802300360fac044944702f6073c05f90e4a1f70fa41f792d4a1db0fa41f790fb259a133c87651178bd617641f48707028a445c3a892c321f70fac1f7911f084a4bd426690faa23f4cdc266911ea68b373c1f794dd26895efe1f784cb26294d1695d97bea5ab4cc496a84cb26895efe2f585d90dfe) (ReplayFast.packedGroup 6 0xac011802907d2006c1f6863131721b9424247a5954e464c4e246e592be0b3c5558023003600ac014863131721b942c58aa10b2226441008553152601644fb80d5014e166454789c501ee205c40d93f311d261142da93b7147e534438c8aa68dcb008c00d802b005218c4c1298b88c63373c31886e515411e0628590c08dcb257c104805913ee0fb41f780b12a96646c40b8273115e2974aa490e48c6311741678aab0b321e0454744738aba552421e88b1115e229c46b88e308e616e42da84bf0f4a14ca167c3c1132218c4167890d0b0e1b9250ec20901ed24364868a9920a6295455087d700b227dc01580230052006c4af82090b72238c47488af10362a945479549317228748494aa58b3218c433b8aa4943b035450e42cf859e414e52a8aa1078226442a9855925ed373e2cc8a8e943b029c07b490d921a18c41f483ed090a1b92167ca5515421f5c02c89f7059e029c486934512bd243631883c1132202fc372c67b151518c61e08631121a2a946e78a868c6318c4846890d154a295455087d70b420f044c890ed00b227dc1e583ef0aa6161c54c8a932a264bd43c98aa70da61b9450e957b11c6235447a90530fde016438898a3147e29741b682db321555ee2a990ed14aa2a843eb95130f262a4c1f483ef0b66135426092beaa272a4c2a9908d14aa2a843eb85a121da01644fb83cb127224cc47588f50b661c2ca68c50b0a1a5cb454a463194aa2a84545890d154a0f044c88631324e2a641f6859926062a3a318ca550f1218c42968592a68b0354988c20923d3544c2dc463195320fb41f78630921b295455083eb07da0fbc988855323d25e14547890d15165d5c54c86319b1218c2486ca5515424c442a9805913ee1a1c3eb83c1132243b42c38a9915261aa4a67965d122a24340e9889f12365612988ca5515420f044c899271532156499351e980b227dc34397bf12bd46ee2c6982494ab0f044c891171532249c5458a9323761664547843d14a946ee1e08991124e2a4c545911715320fac1f683ef154a19d4bab8a8f2a462a542529318a047056c81150ed87da0fbc3b790eca11b01644fb83eb07da19fc3478499151d414ea6e8a94a0a315cc10287d70a1a5344ad085b69f972a2c0d786df87d20fb4b9a93e28b330fac1f6991c80b301642cc86df056e2aac1e08990915722ac9a289b28dbf016415b84a1151e016436f95311516254454c8f33887a2a4c52aca8b07d20fb4aa08a8692a3160484746df95262a842cc899109422a3c02c82bb154a2714c2f8639150d166602c82bb00b20adc2cc8aab154a128454783ed07de1b7c6c48a990b862a2c33b83ed2ead1b7e5558631875629722e1c3e907da02fc242459980b20adc1f68ab31532128454782bb154a122454584918cf25d5a244c3e907da02fc2c88488859f0fa41f6848908ce2a2a02cc4a10bd600ac24885c312a2166436f832914aa0b9c15c8f3300b2288c51882cf122a28c451186850052179c00d8d4b0c6228e2167c0d70aa623ac45b94bd2a0e28b42c68583211a288202cc0590bd60ca401582e7003600a42f382cf0c6354e42c88283018e5002167c3bd13d501662f585d900520fa400d83ed00b216342c78707018e08bc8288add15c22b4c33b86e52375016611783290bb217ac01582e700b2071446c85910e0e3f2a047c029018d016601183290bc209442f5802b05ce25442a984a107be0fa41f583ed212641445688add15b2035c34282090fc24034aba905323d245348c7912f233e18c4055808f05a20b3c32d8058a1270fa41f684849e670ae42f58329005629541738951094200a400d899f130a26b406b8685018625f411790931e6626a410487e12af62652799c9850bd600ac2ec83e900360fbc2c589b31346052c38386e51e660232849c3e907da41444ce4a5585720ca4a5f89510aa62954c1f82110bd600ac1ba814521260c7495ed311038d2956250899f136626b41ba96f68dbf12442e185990dbe25442a984a12f364af44c48a47307e0dd415c8a55283a294c5278685137a18dcaba579ba97e1b7a95ec49106d216642e189510aa6128495e899f13660ae44d696f78d0a352c48a88eb297a50744d452bd89220da4c1f85eb0bb21bfcbce50938bd617640e286ff064d1b7e84996f70dbe0dbc52c83bd14291b7e4a8855309420ae4514941d0fe65e6c1f583ef163e28c45898b1b13c6294c10486df06c23d4c95e579baf3619dc1de8a23145a1a14bdfc209299d5e6e5778b191642207c4f55793855a07f2b7bc985077a26ca849d0931312598e10b836f28a5424e01483e900360fb42c892b3018e4f8c1b78a428b3312442e190930b31408e1f583ef0a4a140a2ccc2b90b312af61f683ef14c2362455e4599835e00a400d80c30b320f0458f459992a212842cc902307522a0a811c3ad204629a22ccc3ef07da3624b3185992d9f0dd4a0e566387760f0451c4599835e0fa41f684850b31424e24885c312a2154c84982b9288206bc014801b0186080425080ad2cc62bac5899591103623a42dc950506ee0eec5185663815a1284b6789d12cc6277ab67c0ad004617841bd836f297e3e24128947328c20eec5165473af260994a395663ab224d9ca5e54418fda5102b2aca4f1ea62bfa849c1af12a200a400d82b90b1603142c583e907da424c9f18adca127)) (q (ReplayFast.packedGroup 6 0x2b7c2b49505279604bc486807292eb26bc1f683ef12e928364d781b701662b7a476cacb162a26bc10286a915f206dc56f85691f960fac1f683ef16421674b77934b11c6511c46a8aed11da2c344bacd89075229fa354c97515962c540db8adf15f215a47e582090b6a23a440d80b12a962834250959115d9170e1f683ef0aa21f042a4444388d256420dbcacb162a2be41f483ed036e2c6c2218b0d0aaa5e6c50686a912ea170c70446a9af362834a9a88e91222238c9f981b7163626445659505114e2bb4354828f2ac95e6e5659535036e541458d899111d2244435481b71636016433b8b212dea0ed44d756f58b226092a9acacb162a2be42218b0d0aaa06dca82908d9f9616ca581c8a715d9110e22190fb135d110e2c28b2107de0fb46c483ad14fd06de1f683ef036e36242c28a7f164260942c383ad135d06dec128b0d0bd617642218591135e06dc382890d876a52fc16741b7935e065c5658b15040a2be42aa8fcb121a01cc09781b7105623942da490d8fd252fc167879b073e1dec53f41b787d20fb40db85c3814e1212221cacb15f22c342f585d907de1bfc59085970b86110c58184a52636138cb8688c5828a5e6a271c3e907de4afc270931a88871db45658b1515f215547e589750886239c47188c511aa5bd429a8193033229fc271890d079e2b2c2f383eb07de43e410693810f7654d2271caf91f9604ac84684e2adeb0fa41f696f52f93071424256f595f20fa4b7a84cf099a4b22b7acaf907d2424e88584cb21cd2b2eb7a8acb15be424c96ad5c925a95ea6265910aaf370fbc8805773881a4ba2565caf915965dcc58691172a255dceb7a859915da0fa41f6843d256d5bd601483e900360fb4b7a8adf2ee62c84a6b979b018a4f8a84fc4cb213d5e6ebb98b2112a22c34b7a8adf15f20fa41f583ed2f0a2bb421e92b715970fcc5655773adea2b7c58d8af90bd617641f483ef0f1219d437f932f258e132c98c56f5adea424e22e858b21260f0459056f5b04a5bd2a98c0290036535ca9880c2adeb2be4014801b15be4d2c3f5895129ae536c58689af018a25d42ae96f4a69717ac2ec86ff15be2c6c57c83e907de2c842ba867525bb4ce496e84cb26955cb615d8a0cae3b18ec1ad9798ad0f4a644e4448f91c622bc47388cb2d0e10340ee848e9d331f7474c56f781ae03544cf84a113015b3602c89808f4b0fac1f7870d0f49597610498baaba70dbca4f93d8a23f0fb41f788f52ba61db488f476f87da0fbc3b7876d143236245154a2787d60fbc386870f144d54963479524acab0d8cad0c2bd059d23deabd91ff1f9643b431a88f6ab0b1fdc514557b87d60fbc386870f2ca9546e45b889f087a546ca7f4afd8b4a168c57e551388ba1b7aa80c3eb07de291c7a98ae492d70fac1f7896aa9a31f747e583eb07de1ce411087a58e1e1e929bac3eb07de27c47a98a04a68b0fac1f789d71ea626f299ac3eb07de1c343879500a2d71ec41ee4aab9f960b340148aaaa1cb2bf47a98a4ca0a75ea44724fcb9f9643948b59052a23b0fa41f581051ded414e829911ca5f75fcc4d452f7841a071c97ac1eb03154b6633f8498a23b447456051ff878a0f2c02c8a08a2d7144c2868ab4a23f2c1c6c48a76a23b64ac57a50ed8d0a1a1c57484a11411414e876911d0a1e145c829511d956a144409d8acaa1db142c6e790e5a1ca2bfc5788ab90a3a04ec58150e595e2146455c50c19352164456c5093935e163456f508d828a5c3283ac4a11405414e09d8af89f97142c6e748ed887a23b27b7ca6f1b122bf2799c2bd2e39373e1f583ef1edd2aaeaad8f9e954f0aec0444aa583e21f3a513ca151ea6289a550c29720e92a6610b86b107b92a561a794848487181cb6641158656090c08a486180b2280a121c86126ea090a549c19f07212a3e56a840d15a12a1e04482cc94ab0aeca4f408f803611740474a3f861e0c3488e45efa816165a166c3e907d65df4166434785b60d1c1a287bb31950b361668a550bde409454385d90bc219448128379147d2a1e54389c9151747fc12b91ac950f272452ec26504be44ca52ad025059a0dac51fd287139209848cc42cd943e17ac0158a3f14aa29041739151059a29848a882f91e4e29748d84a55947e295450f8a8715160d744e44a8ba7820b3a543d16307de468c1f69191143e2724545839b150e14bc55e4a8b8bb2178402c82cf293e0dc4899865104be46b2543ca1f07aa0eccb389773159a45ac5604a5d8bd600ac2ec801b0e0e54e40a54a559f8628fe50f822f139127de343868513f6128456849c58e161c34b968ad493231a1c3428aed0942283230bc7bb0f621d8a121c6170485257e1ea82c8921b0fa41f7910d25b222c688e84cd266920163dd879a8f4b29647a98b048dcb0f241e589f08c6300a42f382812aed124e2ab957e859f2a1c31882cf15560fa41f583ed2f0a2a3c2498a8b0dca26445598a99087a447c95b46e59f96124e3728aa1150e0fac31883ed2f0a2a3c02c89f701b21a3c97d85a1059e2aac1e583ef0b0a22c42448a991322156c10285b511c622bc4028493029a103454a8f530a1228fc38b87a491af15549db48b1859e2aac2c28a990c62064c0cb89910b2256f22c2c585211d229e1f583ed2f091b961678aab12a22a64318953115160fac1f697851e662a3a318c059058e) (q (ReplayFast.packedGroup 6 0x1616008908f0aa60fbc9b0858512a206dc7e583a9135226744d189490fba08242db88ef11064cd43d789851f160d844be47afa97e0b3cc60897c8e5727bc50a823b13711b7e47d893c80230044a6b81990dbe0ea44ce46df80220664a6b86de88df06dc1f583ef08dd12ee83e909f2129120e342974683330fa41f6858b2a62120a008c1b70022066458387dd09762b5c2cc8ae70e5625b424483a9134d1cae7e5958f11c64fcc1ce80592fb2281a25dcfcb097625b43d78a070a6f0e7402c44bb857a0e7416741998022066429b84bb059e0af429b81b7002206643ee86a909760164167872b20da00a400d80c7293e00a41bf85e7050a0fac1f788ed13f62b544e68f53102a290a476d49f00520dfc2f3828511da4dd44a789b50e1e5c744fc48ed9f961ebc4a6896b102b08ec146d73705191ebe104903f0162568a395c02906fe179c142801b15a6280c13982bd12d2031c4e9949f26d202c4824825720bd12ee3548fcb2596238c46a872b2a4e166425d472b8d5206dc7e583eb07de2b4c8368ad51ea611a452146a98aaa155c56944bb836e3f2c571906d097514de0cc8011073a2b6457a855d00b228242cc957f15d10666008819906fe0fa41f684810b224bec1f683e909021644242802900360b3c15e80c283330664b7a83a9134506661f483ed0332164424041998aaa06dc83687dd0b321dcc2d183c71f960fac1f78199266a267c4d28f53131211a402c89810d1e23d447185b283330664221c39f00b106660db83a520da16645068199297e27ba0ccc1b70fba0f1c7e581992a021a3ca4a94bf144d06667e587dd078e1c3ca4a868f297e288a008c1b707d60fb41f795050022066457b8b13161641b45808443073a0164505868f2a462baa221c3eb07de41b45808f5314a61c3c3b985a10aaa0f1c7e5949511ea26b447193b7041212244b94199802254147e5819915e62c1c2218ae70942229c503965d12d9110e22193f30d0a0e7402c8a0701b253b2221cfcb11c651fc74789a7091225b20ccc3c70ee606642d19505036e2bd42218af52a0a06dc1f48f89158218d447b84cb2589110e2d190ed2af623e444f8ccb08ba4304c1241d7894a5bca0ccd505036e3f2c0cc81d7114e110c342868715c627f4836855500b212eea80846986b259c2221d505036e0fac1f7844308d211be386870f322111a61e38fcb292a268c2c89918888754143b985a3078e06dc7e5906d0aaa16cc47188f50e1e110c31b934488873f2c8ca41d78ee6168c1e381b712d241b42aa896b0e1e075c47a88e32bc1075e342868712ce12844a7419983321dcc2d183c7036e3f2c1048e8f11c6075c38684bb0885075e7e58e8f11c6168c0db83eb07de075c5788f5314921c3c221c8f50d0a1a1c83a8ae283af3f2c74788e30b4615540eb84430e1e23d4342868715ca128450244439f963a3c471820908d223d4aba872b2792597402c937483af3f2c74788ef11c608241f583ef03ae11a447a870b0a12053440a80d501ae110a234c6850d0e110ea8084a126e9075e7e58e8f11c6082438788f50d0a1a1c0eb805906b24f220ebc3eb07da0fbca9189fc802354141e381b707d60fbc476801115a62b6456e89f715ae258c83685a10aaa1dcca5e890d15a900460db83eb07da0fbc22181d700222bdc5898b0b20da548c58040118886075c2509505078e06dc00885a30ee611a4abd90ed0f5e2444bea8ac088d31dcc2d184a12a0a0f1c0db8fcb07d60fb42ab85b311d611a496c88f888d31c3438793752ae225aa008c3c7036e3f2c1f483eb07da0fbc5798b07140e26bc4b685690b4216cc06a98bf0d0e082470488e311d2533c9f988f5103611a423782a30ee203e495580112571110ea828fcb07d2110c02c89910d0a14dc5798b07140e25b42b4820929063824a6780a727ad110ea828fcb0d5214dc5798b07161625b42b485b30416520c47494cf1036110a506c39f059d26465898b0b0926282a476c8a703ae26444768a0d0d0a1a3c5054a0daa0a3f2c29b8af3160e2c2c2b490b311d22444ac349af87d60fbc386870f21c926462d39505078e06dc7e583eb07de2b4c56c8add13ee2b5c83685550ee62b5448690b291db229c0eb85a72a0a0f1c0db83eb07de01644768ad315b22b744fb8ad720da082c2aa877315aa4edc486cf5311c659d452148ed80b2229c0eb95051f961aa429b8b071616082ca6c453791da155c29b48ed878e06dcabd97b515e91aa63d5868516262c2c10581993191075ea8283c7036e3f2c5718ae915d62b9c2d0906d0aaa1dcca8085b30e1e23ac47c868713fa5fd402c41b7836e1aa453f41b7921a06dc56583ed07de36240eb85932695075e1f783ed1b122c347e58acb162a06dc56f890d16362be42b490b311c622bc4c888ed12ea2bb421e950703ae53624bac4a10c611aa67e58acb162a06dc56f890d16362be42b490b311c6235447686a907da25d45908ab3161a549c58149759f962b2c58a81b715be243458d8af90ad242cc47489111322541487b490d91da1aa41f683ef121a2c346c4936114fe2c841d095a0921b2b2c58a81b715be0fac354944715da2be42b48fcb057a0b3c96588e3115e5524b9648ed8d5206dc56f8acb162a0fac1f689750b2a2c34476944726062bb2476c9af12ea2c340cb8a0d11da2b2c58a8af9036e) (ReplayFast.packedGroup 6 0x54e4c8a82e688d329340088a73036e11747e585950b2611a41c24483887a120a2d0c1b70fba3f2c2d988e9103616844b6448387d60fbc7a9801114e60e0c22e81b70bd6176431884830dfe164c58786dd265118c622e8595070600447e583e907d62af429583f3255e4ac2241c77b135e5cfc1c284831455168605895908b0b2c1c21e8ae8811f0e0c00883ed07de023c53d8d891616161485583e907d60fb41f7952315d610f42d04585811e0fbc1f6801114f6362458583eb0b0a2c04a91911915d516161f783e9257e06dc1c1808f002229ec1f783ed1b122c2c2ae95130b0a2c4c338870d033e17ac2ec86310e0a1bfca2a96ed23d63d0452992b302a60b3ca59835921b519c638683ef07da36245858fcb0dba1b8c58f8a310ef654e4b9f82cb14a6054c0eb88d1118e21c4471832f25964edc1a782cf03fe514a318c3ef26351616a8983ef07da00440478a7b1b120e0c0db85eb0bb2161485594d70dfe2c7c2d2c6dd2635161604785a50b0a2baa2d2c08f07de0fb40088a7b1b122c2c1c1843d07d20fb42d0d541158516161f583ed07de548a25dd5390ef61fb495991eb0f35023e04782d688c7118c964449187d20fbc25d408f88ba00a400d80c70b4a023c2ec801108ba179c1f583ed020a5e14b9a8ab3092255dca9c807523d63e2488e968689230fb4539849114d1023e22e80290036032c7e58011070616142d2808f020a0b341f583ed2f0a0fbc559858f038a16843bd879b0b6f1ecc87c45a194e6168453445a5870606dc2f585d90dfe169436e8675265d16962f585d90dfe16141c1845d002200a400d83eb07da0fbc5418d890b362c3c16b81c50b422bbcbc280c68b430fb41f7843d261243fc26792fe8b0b0e0c2f585d90b0a1bfc29b8679078d14de22e87af0aea14dc4d945858b421dec8478383036e17ac2ec87a12ade50643cf8705059e1fac2c285a51f962c1cb38834f06b25d8c52645a58706157433c93268b43423c1c1801114e615742d083e907da0fbc98592cd08c24ce22d0c3830022423c539855d094a29bc33c83ed261a0fac1f683ef087a548c534458587de0fb46c4855d0aee110c4d387eb0426067cc8b81ca89070d7c7c544438ad2157458343c787d20fbc96e4383836e0f1c57b87db07062bec0088a6d1f96544c0d795773246163c57a844314060164154820b32425362221c1af3246163c57a8fcb0aa616cc47188af07de0fb46c48af32a9225d457143c7836e0f1c1c18afb002229b47e583b51346067cc8785530b1e2bd44e983632ce10f1e1c18afb002229b41f783ed1b122bcc22e82cf057a25a446c8385134602bc2cc97bb15c50e1602c863087070fbc1f6801114da3624579846f08ba06dc01483e900361f4c33d8383076e0b3c15e80c727c50e0e1db8af70eda168c02c8a0307961a1c32a41958ade1184829971880230eac0ca8011036e0fac1f78afb13660e147a98b0507062b848dd8b1920da43ec587438380220fac1f783851ea62c142d2819513660e0c0db87a515f60f1c1f6853708862c3c836893d1632227c4768b1f0fb6120c47c92d915dd110e0088afb032a26cc29b83eb07de0e147a98b050b4a0e0c0db87a5078e3f2c88b844316322bbc3ee85b311c623bc47a88830d1e284402c98c113d514de2a9992732490e16008819513660e1458c9117161e06dc1e38afb0706296429b8aef0b0a2b8421e83e907da55045664483878e1f6c2414585802206544d98385124e2c6229bc5a30f4a3f2c1f583ed07de12842cc8a11163e16143ed88f9119e075ca918b04870b00440ca89b3070606dc3d28afb078e0fac1f685a10fba16dc5878555070a238c47a867f0a6e126457745b7836e1f742d08011032a26cc1c187a5078e3f2cc9384430aa62bbc2d988e311ea14de34785371421110e008819513660fb41f786710f7a0fac24c43858fba42321c1c3ed07de1dac3b98671161d06562f585d900221bfc1bf81b71f9600ac01485e7075a2bec47b819516321f7410285b711c6110c1cf8059050a1b7c17583e907de0e141c192052412132c90346df875a00441cf805914220b3c0db8195163208147e587dd15f623dc2db88e308861dac1f683ef0ee62c3c2a881ed03c20e9451c93f306d20e141ee93512aca2bba221c7dd0b421e941e388f508861616347868715de166458f4195836e00442c283ad15f623dc0ca81af06fe00ac01485a9121a1b7c3ed87df163e0164167859925aa087c2bf81ad161e23ec1e68fcb004600a43d3814d1e6524361f683ef0ed61dcc587857f0a911b7e0db83c7002216141d68afb11ee1e941f583ed07de243457784a10b32341c5088b1f2a462bf458786870dbe2c12486c1b7002216141d68afb11ee1e944b38b1f25aa15fc587890d0887110c508490d8b4e0f1c34788f9113e24324b3c5a7036e0f1c0088585075a2bec47b87a50d0a23e444f98250afe2c3c486c93d11f7408c58248f787da0fbc2a985610ada2c3c58c8d5b0a9207843d885c491db408c58283e907d616645778acd07e6103495647af8f5e15ec2bb8afa8f5f2b842bc8ad28b0b00442c283ad15c116160d7951280230ea42c28011211e154c1f7936112a206dc4d4897d0fba4cd47e585b311ce23a449289110f5e26b44ca863b2caa1cf240ac4cf09c51ebe99a8fcb0c6e1cf49ea83632d99)))) (q (q (ReplayFast.packedGroup 6 0x17ac2ec86ff07d20fac1f783c9068d089e08981b70dba0e0c2f585d90dfe0fa41f583ef1ea6089c1e29899059e0ee41e4d2c925e64c6c1e584cd2f5210340a289a4878b0d1cacd82ce868f023c1d983b9144246ec4c2422787d60fbc7a98113036e1b740a885eb0bb21bfc00883ed14ee2bfc6c49707160d05460a88059076e089a0a8c3c907be3f2c0db8113044e15ac16b88e30fba0e0c2d38151078a0d1c1a7840f087a1dbc4f7868f11e910f60db83c9068e05441b18011293e270416d8a94868f05447e58113044e15acb38415187920f7c7e581b70226089c2b582d711ce249416781512226289c1b4840e82a30f241ef8fcb036e044c113856b05ae239c49281510fba17ac2ec86ff00220d3c2078735293e0d1c12e91f6868f27041a389b8881f0fac1f78f53002206dc385870d144e29bc16d951c87933f2c0db8113044e15ac16b88e7124a00441e48a3d0e1e444c1ad89c087933f2c0db8113044e15ac16b88e7124a23ac3ee83830b4e0fb41f78d89081e0f24387911306b20d6c02c843d11f21db44ed443d8d1e26d2207c3ef07da36241138a4d081e0edc02c440f8bd6176437f8151036e1f7411381131f9615ac16b88e51236611c3b683f511d616c41c185a707d60fbc37289f10d1e23e438590f887bf3f2c0db8113044e15ac16b88e327e6239c4928383002217ac01582ed076601641ef82e7081e27c451e83bf131228cc549440f8e1e0d5488943df844e0ecc150c2cf00b20dbc10b83dd0f66574a113c151036e3f2c08983ef07da00445418d89161e155416b88e7124a53442f585d90dfe0fac1138a591ea65c1c582422786b627aa0a8c1b70fba16c41c185a7022600447e583e907d60fb41f786dd0dc61b8436b985315061e946c48b0f0aaa0b5c47388eb11960a84220815114b20f2411384cb0a624ab424688f8844f0fbc1f680111506362408985eb0bb21bfc98a84e3118a165a0a8c3ef07da2a0c6c48b0f1f960f7c1f58f5305b62c1425292e909da492c2078151044d0ff6047801107da0fbc5328d8915ad0fd67e5829523610e0e1c181130bd6176437f801107d20fb41f783f507fa4b2498d84c5099a4ca4849844314d2362421e444387ea0fa41f583ed07de126c24c81ed0f7a154421ed7c90b2d0ff61c18113036e3f2c36e8aef163212844538599142225e4b2e8b1e87eb044c2f585d90dfe023c00881b707da0fbc5328ae115b2362436e856b0b264ca21c1c3f5022617ac2ec86ff1f960fa41f583830b323e2477b8f112e2205ec40a90f48707044c2f585d90dfe00440db83ed07de2bbc53486dd1b120e0c98d43f5a0460f2e08985eb0bb21bfc00881b707de2b341c285a4822700440db83ed07de11bc5368afb1b121f4c57985a30eda0f2c0898ae3094216645018af70d0e4e1c31a8ab482272ad421e83ed0bb217841f5811325ce1094328930482272bec1f783ed002229b46c48af30226023c56983eb07fa4ba429792ed0b1a268c1fa868f14060ee402c43f587960fbc1f6801114da3624579876d0b4606dc3e9846f1f9623e446788b709de0fd221ec11307d20fac9568ab507fb10341fad02315e1044e1f683e907fa4adc1fe8fcb036e2bec1f783ed002229b46c48af315ea156416b88e311aa53fc3b685330226168c3e9846f079623d43468689128e023c1ef843d0db61b54419882f110e23041fa848f095d10f62f585d90dfe06521fecaf51f9606dc57d83ef07da00445368d8915e6156416b85a30fa6238c3b6846f079623d43478a030d1a1a242f585d90dfe0fac246843d25e6016410581b70fa6023c4a383df0db61b54419888707ea0ff401b889d13a510f61f483eb25590f2e1e283cb10c10f1e1f583ed07de14aca918aae870b2ae42528abc87072b9c252902315c90b5e3ee85b2811f023c1f6918f052a4c1a150c3e907da0fbc95b84cb25fd06561f69308811f0e0c00881b70bd617641f483ed07de0654047852d1b12254437f8a830dba11a4964408f832a023c2cc838308ba06dc2f585d905421bfc16b86dd070a00a400d83c72b921bd21e3c3e907de166c0e298f4870b0fa4231849085af2c3c21e8aee8543065415082d70b1e1174b9a42a18542023a0cac383032a154c221908f0a6d06561c1801107da0fbc1c2852d1b1229dc0ca83c708d30fcc55e43c787de00449b08779036e1f747e585b311ca22a41f783ed1b12263422e802307d2006cac097350166419c1478476832b06dc00883ef07da0e146c48a770fba3f2c1c1845d0bd617641f486ff0b862a0c3b586dd032a4b221c2c08f0b320e0c22e8011036e3f2c2f585d90b0a1f742d988e7119624941e38a6915ce11a42ca8593070a1dec24186d30e0a5cfc52385a18e1e0d6439c44838ef655dc106819f079e11747e580290bce006c14084830dc6288c0a2973f038e291c063870f03ae037c9c08ae489070fa496483f3155d11a60db87dd07063f2c2f585d907d211a437f8aef0dba1db40ca92de88d30044534808f0bd617643bd87e908d21c143ce4469a97e0b3c1da899f033e64521e3c1b70fba3f2c2d988e7124a023c00885eb0bb210f44d78a730906293423483c7134e16843bd87e90f3a1b4c3828739297e0d6416745a1811e2c3c1dc82cf057a16821e3c01114e60e0c2f585d90c621bfc587867b078d18c60cf85eb0056) (q (ReplayFast.packedGroup 6 0x8c2f0825105760faca23808f07fa103c12b823b140a27f4206915c87bf01bc01183190bc209442ec83e907d62b0c32783df04ae5b7221ec5691289103e04783e907d6474421391ce87fb008c2f082510576023c01485e7139229044fc823b0502406489543dfa3ca3bbc21691de87931f94be543c7811e3ffa1c2c08f07d6109c219927a8707082ca9243479fc6402218cc0111f96008c00d923b07920e0c18c82cd14aa022218cc0110e320dcca36923b07920fac1f78f53011e17ac015949f0d2e0c6455a83c7068e0ba450f837f07660e145668f210ed10d1e0088373247605641e49913068d0f1e008923b293e008c00d8aa68633004491d949f0046006c5538319002248eca4f86970a521fbc38c837328da05641e4823907a2023c2f5802b07d20fac1f78da928d21f3c1e382e926fe0f7c3b48597115640d493e90df062228921e3c011011e0fa41f583ef3226103c81a87512e110c66008923b0a520dcca36815907920fac047802b07d2006c0bd83fd0296644c18c927d078e103e4d1839f14d90f1e1e3808f1f96131cb3892fa87fb00441b9817b078e05dc91d949f0d2e1c64a368159079208e41f583d1011e17ac015802307d2006cbd0894105d20f7c93e83f509963c5cbc943f5875e28921efc0110bd617643a8800d0ed21c1a1e4c059293d0e0e561838300220dcc1f583ef1ea6023c7e585d907d217841e483df0c9e49e21efc08f00220fa41f583ef02f62bdc855903524ee49a43a8842525290f26008946d0bd600ac1f683ef1b1229ec17483a1073e2c7c8f189ac87070044a36837307d60fbc7a985eb00560fb456183c7215636241c182e8878f023c1f483eb07de49dc934842720010e0e0ac801106e6644cbd0981e83af1c440eb42a180223f2c011801b2eaa0e0a047c3c9078e0f541a78011076a0ebc1ce808f06ae64344be86f92f39023e1e483df07921dec150801107ea28544c2923b011e55da1fac7ef2a6d0f7e0088a19147a263437c923b028a597a1e4c3c7069e00441ef89eb06ba0d5c51c8a59073a0564c898a8285430f242ec85e10542193c00883e907d60fb41f79785223a3c4ca6e93e3090a0a4c14a8a8f21150f7e1db83c68793257c1e3c5d9078e1784150864f00b2008c01485e700360f24044911d07970a04a0043c98bb20f1c2f082a10c9e0fa41f58ef6878f0b3c02c802300360af4044949f078e3f5c4a643c79f96006c00882cf057a008c1508089059a0164a4f83ef29ba14a491d8fd713ae277c4de83c5919a16644e841b792c2081c7e587e50b7606dc4748aaf1036128444289f88707022429482cc85430a840088023003602244e4838331220b3a1c1c011069e0d741ab8a1f148251b40ac82db068f5e84530839f13290a86150834f00222724520821506ae0b3c3f983dc85430a840088719069e17642f089c928da48ec1ae949f143e0b6c53082bb0c9e094c1d08acc84a71f9cbe241b781ae54b20cccf951561065e219921c832b1fcc3f782c482a31c641a541138dc60d7cbd9408f854e527a008c195011e00441f583ed07de05440cb8a6515b20ff46c486a90b2a094c0ad85090f66044a0cbc151032e0d1c4ca81b703322b0a0dbc8a7155e1a140db81951582004455e8ab50ac241344e44347832e05440cc8f8907d20fb488e84848227044c113c77b0f3d06660ca80290bce0fac1f781990f861a5c87c82811555066608987e9033105460cb81130912065c10781950226023c00881b71f9600a42f38a6515b20ff455683cf2aee067c4ba86a915a20b5c47388cb0502037c9c0852b15aa05444e2840d09d5065e0cb820d0226023c00885d90052006c1138a65018e067c0e384bb028a0b3c1d78a20844f5bd40894197832e25240ca89a9132a06dc7e5903f11d2206c473892504125bdc1f583ef044e43e468a82cc844f1ecc0898011131a1dec0db819513521f7499a8fcb0f361b4c39a863b12f9065e0ca808f002206dc01483e900360fb41f7822714ca2b4c56c83fd12c603146c485610fba065c2ca80ad210242849e54253832a3f2c1f7852b02a24cc2113c1951f96008c00d82270a562a1a113cdcf2576154c1138f89032a06dc01183e900360fac0448ef7078e2b044b08ac3103e2722113c3eb07de056c28487c30f6606662ec85e1310d06568118113011e0fac1f7819915aa05440ca8ad12ee62ab20cac1130332023c0a8859915ba2ab40db83ef0c6a3e2498b4151811e2b4c9a783fc822706541f783ed00222a0c6c48b0f0226054458284a507060facbb983ca82a306540a89023163106560ca83c9022606dc36e85eb0bb21bfc1a39023078906560db83830b4e1f4c3b685eb0bb21bfc08986dd07923da4129984712660d1c0ca848d11ea1c3c38682272046292a1e4c253022606dc36e87d302a20e0c2d385eb0bb21bfc00883eb07da0fbc53b91ff2af63624583984725e624cc88f848d26110f161c18011078a10341e543c587da0fbc7b7434787d64bca129c113036e1b742f585d90dfe0fd41298347076e0b3a1a3c15107de06dcabd91ff0fa60e0c2d381131f960fac1ea821700b22824347911f1246444c1a785b707b9094e2f585d90dfe044c0db86dd07ea089c015802307d217841f7834700b20b3c129941d06ea05f417390c701521caa1a3d0230772044c0db86dd0706) (ReplayFast.packedGroup 6 0x170c1c085328b8708a4316982104ba098c89745338bc208a4116948514a20d5c2e14381845208b4bb7948500de12ec298838106ae254ca618a4487030f5425d858f0a6208b41159237241a14cc1c0959714cd17861a785c30976163c31582c88b8712ec2f38385162213b456d84bb0b1e17a4298802708ae170c55189450ae2155c4d58ab31611006e00d8a888a670e1425d853112de259400d895a89db12ec29985e10bd6163c276862b8c566244c57462b84560dd41bd862b0c6e19c68ce8631850e489a315c073074629f2276c22d0bb6009c11485e304560064821821731225214a29864d304218ac039940109da030a315c35b0bdb295c1d58a3a85e745348af82f3216917ae25d85e10bcf163c53c83a3075628bca5f8b1c8bc314cc16445d98ad62a422e1caa314f20e8458e453389760adc29985c30b0e5dc22e6d1db254a09648b4453389760adc29980bf0b8514ce01385e9097614c422d84850bb600649bc438589760e1429982b701be44e43da94f10b87163c2d3898f0752296a2d3c39d076a262a2d2c2072fa1168e55483ab14b51666551839d14f1163e116822b07220e4c0f687bd227114ce25d853307091546a0582c88a6714cc2ed85e30c9e15422c2c57f08b5154629897510bb608a400c9379306e3bdcacf89c68a6714c42ed80270bd208a4115801905761a5c3fa959d056a030c0f285c50afe116c9bc8484870b12ec1c285328a9751cc7c98f90870b0e1429885e90bb6433401384570032625a1c2c5e90a62009c22b82bb01be44e43da87bd0a965f6c08297b729ae56541c285510cf219ec58e45518bb608a42f1972f1fbe1d7432643858bd2009c22b89cf13b20e14bab454b843a042c29bc8ad27c514ce25d8533056e037c54491390f7a138c11597db29ae550c9484533a19a138a298c0eb0d4244e2291c8c91279138e11594008977138c4fa839d076e27cc25d8a0e89df009c00c93db018513b61168145063913ae3fb83dc89c7138c4f984eb074627b2275c37509c627cc11684eb13da0c7ca5f8a0f075a25fcc1f85ec89d7138c4f983a5074e25fc9598a0e891b149c24644e3845a08ac271839103c20e4c3d8837507b9138e116822b152625fc4f69491077e283a25dc22d04565242250c69b056912461bd83750e05123e00882150286545cadb80b50215123638b8d5f02b6085c15e837b27da062c02397a6891318dc00d448386d228a2237c7bb0f6625641ca446980223cac05d958a88c71f748bb444389e23e62220c0410c065702207c39507220ff633396888037082c342801a87eb0a9c16043ef8e861d343e743ed8b9a5a521f5d3ab07f10fa6a468e7287bf386c5f785671c1d0f1e26e84cd25250f1630a85fb04b219021c2c9cb13c219d44f443838e2a18aa1bbc04102223b0c1fd42cfa21a4cec3c088b0859b07940f681ca826b5df4079c13501e6108c80d42a58fca3bfa150c3b3180906de008877f0f065c8209ad00f01e710ac21892ac815f15842bc856d1cd1023e1028571015e03ca014c5510a961de42ce401b8fc6538a008c13500520a8400d86a5011e00442ec83e90bc20fbc294864f13be2b045168af50c720de49379295070a1334803817b21c104d61fe81b7059d016630183fa805300447e582cd00361a941f483ed005201641ea82c90212041409a9301090a0ff456c40298052179c14082a500361a94008831986f60b02152cfcb011e458c94e828b241d0a860db83af059d06dec48801080570824aa9402395763eba00dc1b700560a841c180230632006c1bb82a507be0faca2382bb078a0f1c1fe8a4e878f0fd411d83c687eb0ff450443c787fa2824047801107de2ba4792885710d656349c643c5aeaa0042152c08f00220fac5208961288e0aec55789f901b21a3c11d82a510ae4fcc435887b2b1a236c55c852315810dde1678377057a25821bbc2cf00b2008c2f0825100223f2c1f4801b07d60af44aa8089129e0b341e3823b0eba3f547ee84251fa506de2f0808f002217641f483eb1586193c0db82cf06f65c220dbc01107fa04ec589402b81de0e0c01183190036022401583c5148100ae00d802301de0224150838306321784128808f07ea00ac7e8823b13f206dc02c402b9f96006c01180ef01120b342f08251002217ac0158755036e016416789f906ee08ec1738a1f1fc23ec417e8fce836f3f2c00d802301de02241668011036e14a456043f58706006c01180ef07bf02241e2cfcb059a023c00883e907d63bdc3ae8ffe85430e0c01183190036278c4de83c50112004415089df07fa0b3c1bd83c6878b0aec4da89c907d6511c4e8868f00223f2c1f794dd1166275a1c1c31900223f2c1f583ef00de0b34a6e85290706278c4e489bd13ae277c1e2944705762744b6089b4878b27241e2894c8707008c18c85e104a20e0c1ef840f07ea3f2c03782cd00220fa41f787550eba05f455d440f956a01dc4b443f580223f2c03782cd0a52023c1fa8ac107fa01644fc823b23a50ff60478fcb07910fd60478fcb00ee103c4b889690476253c02c96710aa654821efca4100ee25521c1cfcb00de0b34008852907de537401183190bc209441f583df288e0aec15e82cf07ea0ff42208a4f1496291c4f887e507050fd600882bd059e3f2c03782cd07d20fbc1bc87550eba05f455d83f48883))) (q (ReplayFast.packedGroup 6 0x25563038043099652c2281c60309b611ac3c58803124114067ce82ea82bf14040af85028cbf18243a9865e92a706ac3c28f9d072a63549dc8d8892a31de4b5a494f8e2e1d8a4a6c7e10d55252e39581889293182438349479a3a34842868d1a928301a4794493f83561e14adc84b7072924f645981c892731164332879e92670834a3581c6921b08e4a2c861f001923ee074802c91f30dac69248f783421624c8a48f5841a07ac0e388ed816a02ec39548998f924e54314471b84125262280c5011ac61c6c17344119132104246dc649036e1df40d648d98ef21e6a468c0952ec91916adc96531b11123e09e848e8c87187c11486090e96228c35f86670be1172632285c90c852326019807e8a471884be341d78a46075a008c01131c9231e00898d6823b004408e477d80221df2462c01130fd069600881a49183004479e48b780224f4a459c0112b1522c600896ae915f0044c2148ab802260d2453c01130b5227e0089720910b0044c00487b80225cc2438c0112b952186008970e905f004483d481f80225d2a40ac0111c8d202600897408f5f004449f46d180221b423d3c0112b651e9600895b48f270044adb415d802205723c1c0112a2d1e0600893c28ee70044848476f802228d23b6c01127791dae00894868e6b0044a0841d180220742066c01101991cae00893628deb00449b2402d802200b22f8c0110be119d62b186850cea1f543b6951b12721e4a372c25926551b862ed85e30c9d1b7e2ff93c68db746fc5638fb2851b0a3424246d7a0b6450c14891b68d97418412c90768d5307bc552448986c6122234dc70f2e391a362fd963c8d13053c756462b8a265b021b6c36d322517b63f297aa8bd71b2cb95403186de00c22f4c5fb30d1179e0ab98628b330264c52458f8e262faa2c2c11b25ad138e008829d00365282239c5771c9d0e163ef972887030a2c7f5428d8916161c22d40278bfe19f200cc01b045620241468385003202fc2714019804e08b411580192922298c33c822b01b3467c041c2872451009e1468385045a08ac00c9491004e17a427180bf29ae11cc04182bd01b2115c559838114b6082c53a4473803608ac4048a7881b30e1400c94d7051a138c05f80a7045a08aca48801b004e17a404182bd08ae2acc1c08a7514ce298c53880d908e629aa1c0c01b073a2a2454e8a8d09262a5a070c0e110850a3600d858500320e142cc87e90b1e0a341d19705136d0a361c280190b321fa42c7801b045208ac14683a32e0a0e04509458f8b1e00642cc87e9070a08b41159491003608a4b828381137e285c51d823b045e449c147913680571f8401545c3843263fa2d3c7eb2aa9168e10294128b3361bc00d4385845a08ac00c94910b320e142d38a5a870b08b4115801929220e122ccc22d04560064a4885990752263c1c2d4bf07091666116822b003252442d340198b320064116822b076e0f042d18a93131d166600c822d04562aa41ce83b515022a4c4d8458f8036161614e82be8a6700842f1841e869b05641a645318b0a115a00cc5c30b32006c114822b003219dc298823b0bb1006600c85c3003608a411589e915020a3611d827323820a5489340198036170c00c82bd0b3214cc4f4823b045608a414681053122163cc57972f0bc30a3c8df4533845a08ac5498329045219dc29985d9a26e0a1c8e045c3845a08ac2ec8a930b86261c1e08a568bb30e042f6459980320af42cc8b1c8b8708b4114822b07260e443dd96ea8b3308b411583ab14f22a4c1e089aa8977078c1ee4381845a08a4c7e4019803212ec1c0458f845208ac7d882871f99006600d822d004e08a4115801915260e4c1c880c30f7607ac146834d0a6627a411d8a568a67006c29883c10476261a25dd891097514c6116822b07820eac4df8a9312f513be12d9132897708b41ba94bf31650e161c283a30776262a1c2ca170752260a1c0c381142e0eac51b4381877a0e8c540408182b6020200dc01b09760e041c289c30b1e0e744df4385856e252a1c0c381003612ec2778531139e270c15c838513c113be1ce84bb0036163c4df438584560e14a7484ed851e0a5489e4385845613b21c0c01b070a277200dc385097608b4114822b00361a5c15a82b903da0e0454e83b7162e612c1ce8a7489db029ca004381870208a411584bb00361a5c15a80cf041213b43f284ef128a16e47eb88e900de539a277c2bb0456009c00c98cf0aa608a41158697056a07b40f2858f073a0ebc0e58145142d13b625d801b057608ac15c8381041214c40138019151a500405390cd0186564440d88e909da1ac42998aa90b222a442cc855509de2a5a2ccc22b246114ce104853289db0ae434b86b3011e1f442768aa88a671f5c276c5d90b710e06114822b0976006c34b82b503da0ae415d822d12b60e044bb984b073a255a1c0c2bb05720edc4ad408f8fd21aca00dc229011e006c1c0959e803713b425d8531011e14cc1a780df22721ef43da82b70b1e0e142f1862d27be1e6c1c085c31c721664567801b15b5166633c85988b8708a49f0453384525dbc1c0c10509c5023e276822d04521784821976f00de170c1c08533315e62440478aa28a67170c11485333041023e1c284bb0a6208b4c48895b151a2a2454e8a1b01ae1f8449d831d011e15a40a289a08a6708a4ba743818bc2) (q (ReplayFast.packedGroup 6 0x3bb20f8cee303e23abc14b8f6683e33a444be81331eba203c0f88091134a3d7c4b38f351dc6010c2198265126236024d3c1331eba16a42d59696934b3b8c0998f5d101e3cd4c5689a5084e3d1a4d2c60702fa2646764809123ce3d64a6a93991eda0bfc78546df80ae1b7a4becf5b13223a421fbc04307ed00367af897d0019268e77294291d7d19be33789a31e863b3425f94291ef9268e33784d50982599476249a1812259847a186071329267e01a955c932326440f880910b5216b44c98379128d267623f8404932310d42158f5f0c8362b47a341f183ee07a40f881fb8256061a0f8ced51d0a07ec0fb85a90b5a07a40f886411e4626442954995806a095cadd49919d8250a4790803501221c9c4c88751315a577c7968f191e2e1ae42139656932300d404881331eba3d7cb3b861104ca3a94aae880f08663c5a17fc60305fd25fe0488ec91eda3d64a5c8f3492c33a6c74a84cb1d111efe0fb81e9031d19060fb81e90a16063a2d7c5df0e090fde0488e89287e3a6a17cc5ad0b5e5a342e9962c85df16a42d6899281230bbc0488ee3061a5a62048c2f905da04cc7ae83f71cf63a041868e77023657dc04843f787ee0bbc17c82ed02663d74320830d2cee3b240be8f0f2e9a3ad2320c7bf05de58fc77343f792c21efc17786412bca0fda320c9611ebe10d43df800d04be184417c85fb1d6e25fc32088fd26da3e1419482952cb125fe12f85a90b5a0fa24b0c7bf12c20bba3dfc7bf1ed9225e01a805504ae01fa3dfc30f1dc50bbe17787bf1e5a0be478282ed02663d7476a83131d8259dc08d95f71d491f3601282828f7f0bbc17c8f0503ee1f143df800d04720d2c9ab89908f7f1efc0fb81e912fd1efe30482ef05f23c14362822d05da1f343df81f70f6e07c43e293572cb6225c1a542f985de0be417b82f51dda3b544ca817d1d7d26561fb87531d7e3b9c0bc8e7b0b5216b4c56899308563b6a1fbc1331eba53542d485ab1ebe3b24b3b800d1dca05f474e8ee72c22071476c8595097e10bc0bc845d1cf625f41fb498d898610a44c6496185da1d4c7439544921b3a6c7a184271e95225e7a0890d0be20e5c3a8827912c10bbe1778301112d0bbe4ca800d10460d3c177812b13210bbe1a787c503ee0bbc1a481331eba0bb41808ebf023657dc77582991d390bbe1a781f703d20bbc0c54995932a0d3c4c84995869e1f140fb823906960c041778897860a3bb20a5c0470295148644b852085df0d3c9ab968505de3b4217fc2ff219126464c8830d06023b024c8ced506063afa4c7c61d0841263627389872c3e579a4c5cf35084e3a424c4d66d1c25261e27393b4930b181417e8f308d771ae435d8ee527323b424c1c6350c722e9a4c0c3632c6125fe411818a92fb08e473e8ee292eb578cb2741338f7e04cc3db85530f3d25c67af800d2c7651f2099c13312ea25c4b0c49758b5216ac05789750aaa157c60c49758b5616a40578c150ad630424b8c1330b5216ac4b88fa5181125c62d485ab2d0125be06b86850cee513a4b1c03f23a9208e3a8948a8b77180ca5796d68907145c72442e18d6a1ae435d945b1e1904e608582c8826707c42a981e9039a072c09981390906393405395bd0b5616bc170856b0aaa1434721846d0412035c41189630f3216ea4b1c7dd0fca39acc1f8de090471edc0f485ab1aae0ebc6f083dd02fa12444b142e183e2154c0f481cb0272120ca1487bf0f6e16a42d682e10ab225bc6a483af074637646d583dd2a8658544b8817d312208bc41183e91cb925be0f899148f3323a440d8a1c85c31efc3db81f10b5639441de83b7075635046e882e11b45120e09c89750f32154c0f481f103961efc2d483bd076e0eac241852f0abe25bc6d296152a85120e3df87b70b5207c42d58d531bba36b4170c48314520b849ad839492eb154c0f481f1039650a47ac496f8b5207c42a981e903961edc3c783bd076e3d546a18dd3063628a23ccc5a90b5a16ac7318e69094a395a236cb810ad62e2209cc5530f7e1edc3cf41338aa61efc3db81330f3225ba099c5ab0b5a60742d485ab08da04cc71a813912ea25f4b0a8f011dd60a44767497d9ea20a5c4b841398b5216ac23681331c6a16bc9fd813892eb3aec74e8eb3051614bc74f49719dba14bc77249639dce0c3c7c148239e9e14bc7b841338aa607c44b199150b5611b44ba896d0b5e25c44be8133104658549fd8eeb1d9e0a4474e41338b5a16aca149399303a04ca4bec46d0aa61efc3db85ab2bda3b743cc94d526e63b944b58ebe92e325c42aa822f191525ee0828979808a3a4c04449779926156464549759a5e1554695497386c22e6a4b7c46d0b5216ac4b6896f1c69208e2d58ee51db2208c76e4971845e321a4b7ce3d0abe38a24b6c96d0ad6155471b496d9c5e1564713496b8a5e1324713496388da16ac4b1896992d215b4bf5496997fa15545fc496780aa015ca4e496580263a4a238c6b90d763ce49cc8f0888db11b47b384651e9911b62d585af27f657b42368f3f08e23aa2236c46b08da3aea4b1c5a90b56258c6048bff0aba30424b1c5a90b5654ec2398e2892c30dcc38c923b0ece187ca87824f031a4d54a0a495b8806100400985d3083925662c094da92af1bcc3b144bb8e225bca237c36908de5d841a487b109751bce37d86f30be112be08884cd095d) (ReplayFast.packedGroup 6 0x46624f1c61105cd236e9ec923b0c361942010c01f0042007432388da9397272c4f1908b0512487a4f1c28b052e41a24f0c6af2ea5277e332845a93b7151c35448a3a47626e4328861b114527668cf8791233526c61ab823b13610a161c7828493af1de40d6444f879e06dc0f8412d8d7204b217cc2f90a3e145c6a640a5834a113c05249d3834e00b24e8c3cd0fee1aea4e6c10103d10bee869831305f64982178c9cd060e0bc486849cda1b20bec91b49cba09e44ec8c549c9a282416414891b4821f48f408790de938b15cc2ac8bec9357068c01648558ec61c4c17344ff89fe2152062c04b02ce05cc3df89ab018a06e425149c3a24a5c424e0cc39186a5d6c615489584760d6c44a49bf8f26042a4dec1e52a5126e61e8815903d126de7ce97f6913b1f741048077113926d609f814709c526ce10a80df03d126c613692ef297526be1b597a088df0b6c23749ada8e212124d5c0190f7e012c3c180c49353138c15a49a7854e63524d2c06700c607a24d1c1ed27f24d4c34c849e824f049c3678f7a934310cc1329592895f1ae425748c980ae099c21688c89323181c73a498b90ce12da4bfc73512fb06e40f4423787a60f4411b8ef090831f6c1ad86371a8e210439b49758e2e149c3b144c592ea131488a84db21d1131626284c721e525d688791208f3b1dec3ce4971813e07a24b3c211296925866fc8df50cf6387a4a0c351185601cc1ac8c2c801b00344a04643801a190a291c00d0a450fbe00683ee92ab0034c2a4937801a638a498c00d2da9150e0068542921b0034c6948f1801a417219fc00d067d1e8e00687a2830700340c148b5801a376a455c00d1169228e0068eb8911b003488d4863801a5f72411c00d309d203e0068eaa8f9f0034bd147c5801a22aa3dfc00d2ed91ede00698508d7f003435f4781801a60e23b7c00d1f1d1da600694d28ecf0034c2c4735801a4f3a375c00d27111b9e0068ee88d93003478d46bb801a4922337c00d2849190600687688c23003436445ad801a551a2d5c00d0f0116a600695628b3f00343b744a3801a51e2159c00d0565124e00693a088e3003449b43f7801a5162195c00d27990bbe006940e85c3003439a41fd801a228a0fbc00d277d046600681188013003400441f1801a1f3a0f4c00d03f9077e1b1851b2ce104ce63a8c73184631f4628849318f502469ca885c807300344a0841c801b0034099847103e100360f881e91d9200e4006818510463db4270860300823c7404881f70f8a522c3938ea11eb24e64785834905c2077ca63832b1de507a601c817b001900e601c8f5a826700e42d485ad026614ac7ad41338072003409981851eb504ce0f883f1001a1edc3e281e90ec605ec09984a31d9213344bf4133801a1f143db81e90ec605ec39385ad0b5604cc25986b51d9207c404897fd1ed904ce0f8809102663d742d485ab1efa3b2c3018f57008213843c4967b11e107a601c81f1001a1edc3e281e91ebe1d9c2fc817b132107a6a6a80910b5a16ac3a88f7103d2347468f84a51a3500e601c82ef09ce3d6401c81f108465354a1493991eda3c2c17f8ec8807319047af949d03e210bc01c8ee303e2024412c959285df0fdc0f8842305dd00e60f883f10cde12fc01c43f783e2108c28580910b5a34740f4c1331eba07dc2d481e90f8a16acbff83790b2e05140c541f19e6a07c47ad83f710c63d620f8cf3503e200343db85a90b5a1f1429595db030a1d821fbc1f11e6a3db4006888d1e8e139c26098a90a1607c47b687b70b5a1f14316872d0ebe392a1f3c5df0bae193a17ccd210a2a347211bcd770476336a0fdc5131c9507c679a95e3001b0f9c2d485ad0a561c9c17c823703f607c41a7946928523a5400687512bbe3a6c74489610d720fda006c72705f208dc0fd81f1069e02443db87c51ebe1d84006861112ea55740218e8885f308dc2d485ad05f20f9c29589750ea23a24238d6731ebd0be60f8834f03ee07a40c781f1069e1edc2d487c508e20be443190f90ec2577ca344471846e1efcb2898ad13163a2a11bc6bb07ce167c0f881fb04c200d41a780910f6e16a42d687c50a561c9c3b09469315a50a4aef890d0c0a08dc41c890908e21bac373898b1e5d1b9e213969288e311c435c84271e911aee0f8834f02663d742d485ab101e164c2ca86bb1cbe51a235dc59f03e207ec130803501221b9c121883b10221aec9d789a08d7702440f881fb04c2564c2d585a9101e04cc7ae85930f121aec2708091048620ec4088607006a26549d78ef48dcf16ac2d4880f02663d742c987890b3e07c40fd8261006a02447a184710c0a08dc41d883910222424373872f1261203e0f881fb04c2024422e90b7101e3cd2498cf5f315a4ebc797480f8b3e0be47b681fb03e2098401a80910c0a08dc41d8811275e3d1a35dc6b912a9167e35d8f5b0f7e203c4d3859e901f11740f887bf2c6a208c4b88f348f7f07a40fb81f1069e061a35dc50b07cd07ee0f8834f03ee07a40fd818e87cf07c41a787be83f707c41a781f703d207ec40787271cf6024475f89a307ce3d7cc5687512bbe3b6c7768ed90d76132c21391bc901f16a43e2880f1ebe62b44988ebf285243e2498c1f1069e5a42407c1f1069e07dc0f4818707cf39ec0f882670c2218b40998f5d2cee3a7440789a71db211741f389710e5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x317c1db8c8282c3093419f816095cb0e244dc4ab59dee013436f830986125a2236fc6df155f486c14591808dbf2abc14586df15c12abe570842d244d2a862e985df0dfd2a26132944a846f08dcc0d919e8efb4bc4963842526551b7e216919c861317549bc4237852a2b92041c6af01060aec11b98d515d508de55083090c9257c4a22801326f22a843f783092be25d4432384190e2e113ca228237020e0af404186491dbe00e433782e1004206f405f916f15690c26041919f0d5e020c11b8aa106123b7c04c94470c92191c082810700321df417787a308572a2444243098d5e2a8432482372c3a0c2411b808301de10ac8b89181231e118436f442b820a3efa184c23715420414324961d2fda2b4409a408395420aec1848295046e03fc357842b30da2174041442b8d5e1fbc557808286130a5455080ef046e0aec97881050d5e020c81580571ec61fbcb448ad10cce4c843b381fd05de10aca21932f1fbe4a34302830895e706ac2ca4af1850e48ba576c0bd15d92bbe8f0846123d92bb605b872a95d30a3c89344db8bfe136c3c597e686130c249d84aa195422ba4575d13d051e467a574caa1052a020a571d21522e20a2c9634ae19fd20a2c7df4adf9fca0a2c7dc4aa1b0ae08dc15d968893631cac0168009031508dea0082bb0d5e1ac455098d52be22abc138822b0c92191c15e862d15c60d3c3ae87472b86040c13f86670ece07c49f895db00de12149f18adf15c208dc66b89b11b692b86570943495c70aec35786b115426354af882bd15c65f049f894490456192432387450f46040c573c66704fd2abe1158647155e106438b844e95c71ac435795db15c650d2572c29321392b8ec6a93e3090a191cb01951115c631cc572829522bd2b966da8357247635ca571c22b0c92191c5708745020609fc33387a31d460a5c76f4ae193d62ae414b907d0846422255cd69d22e12ac65588ab917a20eac5f14aa1954250024d8c9b11ae52a8655082150216615ca564adf98c2323464293c518492b7633381f095b740ec13091ae95b34c8414b909695432a8415d8109020226e4c2b95c695af457c839829725192a8615d98572e2a4ecc15d985704fe0a040d383cf2e2a3a1cc6a86b10d5e0af408495db03d212149f18a0327021bac0b68d692b862a8455d81f10c820e2c18e8a8115ab45144f74ad398be0f2463e4ad18e8a1fbc11595ff089e1e8c3338c0c959f08ac0b48009009e07a40368acd813e00b236bc26704c21b5a148d05b0522450a565cc7918ee143463e4a0d801a28340f44ac7a35a099c7e1454783d614242a384b89587314c1ce8c6092832504039836319d12b06c0b907895434a745509162957b5cbc14a829928e63e4255dc61b0e492ae61ce83b717ad2ad69488d8d07563722558c3b507820ea46ca4aaf84fe09f42ee975c95572aac6e183ab1b152ab63f4879a95570edc1ce8d9c95531afc3088324954f0ebc1dd83bd17c52a96366831e95473a5c000464580e6640468d43078c8a0c1c184910a953b0bec0468431123d111e2238188952f07940f980e7031e062c0238088952b122c2bf96068cd719ac2f84a91813e0a0a547c6bb27bd2a36a4495a89513012c0c64a878fb61cf2541c0bd016e21ea540c6090d7e1c0240fc147103d234602588d094a71f0c3da87628eff63b49cb4103879e07c40fb877e81fb03f408180450f4a02d452944afa1b24a1494792672706530425748b7816a22da53fc11f13c529f63c296b081971efc0654a7b8f6e5142226c44d108529e6006841e94ef26941254a75adce12ca539c06304a129c61b5951c94df0fdc1284a6d840a080459d415fa772057a535c4dd098929a626284e123f51dfe3bf85f08e3f52ac38f85f085f7434c17d97232361299e533916d085245e2533c42f08464622532cb8716a20e9c5b1446d88da15542ac8b8694c7085c39a4a4f8bba293a530d32f0e5e4caa52dc4cd09c2428a52cc5a928a1295e291841c94ab3ffc945842d24e9294e39581e8834b06942a74a518506179417546658cca07c2527c5e50e4929363ed87dd1c2d292e8d69175084a4612524c72503e1291e8ba90b909ba46aa522c61126b5290e3a4875b03e129061e9872b136528f60f281f3136a061a27fc06909fd28ee04d80ec947308340e34a37ad8e59ac80b84252039065e9098a37032e3f9a51bc425084e3fb251ace011bfe2fa2519c16b02ee07a2518cb6107562dca516c11727c5094e51687bb04a528be04b840f04f9289604a80c2944328945104a2d8df228ae3f3879a941f28ac5078bd894570edc1da8bf4944f070c0de81e89447288c1db83b5181d28961db8b2e944737641e08bdc94432c9c1e08b728c8b0c1c85a445b812e19a4a1b864508b5287eaf583b5076e2ea250dc4e10626564a50cc20d2701285e3098a0a942b1cac4784a13808617ecb2596371201284659483c116f9283e1e08dc2941b13e420d4a0b8bf23dd2504c17f02da1efa503c17f02da07a2502d6a1049e16b4baf4a0382de06040f449fd8f7e031a4fdc11b005927e608380ff03d104a60f681f302511df63be89de93ef1cac9d149f586b201ca4f9c1a50a990c1e183830b23411e3e3c8878f265d27c6302803f261d27be17c807293db028404e86ea912b1c3c44a42fda3324c8c17e924c93d7425c4f4d321052e) (ReplayFast.packedGroup 6 0x590c17549ad8bba17542f289ac9bbb1c84a874ddb8bba17543274dd1aa7a045a665c66719960a0a6e7c56d0ad62fd26e3c7bb0f621d7a60dd1030362425a4c1c983183618ec5d24dad902a127a6d1cc731bee18dc6fa4d8d8c7218d46374d8ba5c6137c96d4d77980218dc6014d739c5a321c31b8e2a9ae30c3417a90d49083078c0e3444f8fde113a388c7111081267e132899e822714440894377899a0dda460c01911811f1610687c495fb0ebc57e4a7f83ea29fa2d0c7df0b4135b6362850091eb006447a444189c21102298c6690a61356e3628e8c93670f4c4d949af82b226ba3cec7ed0f3925663f589588cbf0c5c32f4aff8d9a2bfa1fbc23907ed353600082be8347068ca6445718ae24fd2003c25f000d0576b9e815c90c3006443049638c2a258a674cc2519d23022516c45d1459351e93f928c9a5f20744254d159a2a435c26192689a4b44dc90590ae8cd700643354981930235b41ad8dd69a3f0dac9ec4d15897e135c86d4531814614c2683c3072b9931869f18d6895732ae48cc4c479b721f5c6f54be180321e0c51c4a8d951a19425e4cbc917c20d7c1ae8c9097c331841b08dc6979330c41ae8d0c94d7132453592d2849f177400e824e8d9f1b3cb68941a93eb33b44fa8d0c972f32946238c64972b118494049dd824607a2315c42b27d618ac00d49578c8e1fbc46389568907120c72a49d580321e4a4e7cb990762317a4e3cbe106b62f224ddcb97172918ae4ee89c71376273c31589d495df095c5774b97a7fa0ee41cf8c5c972b2ea45ca8b9699d315dc2bd8e5699b73a8c5544ccb87160c92645c5e50cce2aec0f8466b8ed619aa46cc8d9035931ee4588aac98a7335411d8d7094d347ec534949b098930962d89551184907ee28c851f03f531465dc8d0b0772349a2d4c5a912193096111856b0ada301260ac7d720a616e2607d027258610cc9924c078e2e63ba5fec76b03e11c7e38f81f095e71fa43bd8aad0f3e0c5c579945497db2f1410a89a51366093a5f5c6970c452f8e08182ea97bb26941274bd78d860c925eac53b0b252ede35f954486bb0d741b18072976b1dec5564a8b8de21bdc0a4c76b0d6505060a0814900592976ba18a5d15152e4e0a3813f00592e262d484b8970f068c3d34b818fde45ec3594b639de22d8c12d82551cf12d8e7788e8304ae3b4a312c7c90c492cbe8b1929b04ca400a449c5d311252c9e0c388ed2f812c8613082551fb12c7e11c824d07ef3bc41fb4b1db0ae1aca58dc52314f12c663f786af0e8e113a0ebcc51188631ec63c81d718ed2c5e2168fbe962b00640e681cf008e22ca589c293050e41ba588d40d173d2c3e5538bb7076e2f1a234c01908d2072a586c3a9176d2c2e1cb8ab096130e741da8bd4960f61b42154b05adb60a1c9194b03864a2c0625b82ce86a30d445194aff871a048c1754afd873a0ed45da4afb872e068c4f18392835306a40d3878695ef4af41924aeb8ae62fa2551d005254209948b248e18c7a23824b4c2db14e125062b6856b1751158645f8e351c5215845ff48bf980e25a23dcd67118c2318c9818c688d971b2c5cd8569173d1b2e2b697668bc3142c9f5980e88431b7463b435191a23caa184c9c3132504266f881091bed0af6a97928885771b2c82541618d2e418a084c5151be5041e1e781e881070d444a040018212020c15d80010fde1accb9d84ed0212020c15d80010fde1accb9d80d880d3006457b400182120aec0008069009a0c2406c4069884213b2000c0190106042408380ff020a0aec0b087c90d4a03bc7068001016a02ec39585ad2be6178406c40018106042408282bb02c21f2415e806900021ee4b978a1e8f73020c7068109020a0aec0b087c90d4a03bc21085e1940a2a2457085e1156a1854551400181061ee408481050dbe0aec0b087c9057a03bc3f484710d665a24017837d0652000406c480d917e3f22000ca0515122b84acf8001101a4db47c28ab480d3020c0848105057605843e482bd2532287c3dc810701fe04143f4942d0d661a4c017806929262ba60258734938b2e9c5c98359172d1f2ea1687f50a550f7e1ef89c51bfe2fd23dcc7b90f961aca502d6db051648ca210c083021203fc08286df0576058415e95ff012e5a2442e85dd0baa11c403489f908422812557c5551829108620e8013052a4de4b6d406980d2056c2104a89852a2ba245fc2871fdd1b7e3d988be821304243e586930d2a1b7c7958161042a00e236fc1091e760582084c0830d660424a0080830d661ee415d816131aa57c410a8f2b021600e42ee94ac82131ee4a00816100c2040408482bb31aa57c4b01841b0bba0a0404f938082c305849788083046e04140b096cb0d4a2baa0b0c08302c21acc15d82372e762abc3528083046e04140b086b305765cec36f8afb15c203bc544939095f7020c15d81610d6608dcb9d8ab495eb010c30a8af485230a44145829720e12be6af1876095ef00443cd4af584b2282a0b0c083057a1a943f48237020a058457a918b203a4bf4b658265067d2bd6b658aeb81de40ac995919f151317ec544416181060aec15e87b30f721fa411b810502c213b255ad22705164672502ca0f033e2aaa0b0cab5020e03fc0b082951f7e041c07f96890bba57cc19f96fd140a02fc5074a89806a2a220b0d6890bba57cc0b09299067f)) (q (ReplayFast.packedGroup 6 0x18aca24815b042a150c0fa8a9728560c243b3c3c5093d18ae54b82c90586085c350818f26fa0ad2202c767152e08540858767289210142b8c01911d910163b385e72892056c4c782150a865c9c0cc862d01e618ac05b8405026a31d463e8c7f173231cc34285708eff07d454b818d0ece179c10a877e8ecf06642a18713b1220b22249c4931952143c65044938a26146464e41f583ce07d40c741998032150c0c682c10d5e066491d93c11496091415f4199831a03cc54b8543033250042a1818d01e62a5c0cc86af0582000400c86470e26290452596bd003a124a389d8910a8519a63dd87130cd5066635782c10002006432487ef0332255c74a86670cd23a8caee89750ece4f8c4218c731912311459b8c8d119a32124abc22b0096025caff872b0925150e2a186528eff16ac0854543952e03cc00086af12ae2a6415f82b50c3e2f140c7820d2912182c58585431f3204d4c0845438d5e1ac4160877f0e464ddc6b1854311312c2ea44860b0d82202cafd81351af62b02563cc8118860d546174a9783ca52a24abc019031a03cc4ab820d02861784442809713d5255e000818d01e651bc463d7d313d506664ab88c681e703cc1608a970eca50cc94c819907030634a159355041a05140c786e71c125af20ccc381057e2a5c0c680f30eca4a64153943322f60b04a15819905925c9c2f393571c1e0e643f38ab083330e0415f8a9701e64a64153943322f60b0400087ef1c1e57ec0cc4a97831a0e0415f801901e60b04a15976f0c3e51dc1538bed178a0b240c7820d149657eca004a4b8fde1b04707946d0c2e06dcb2d448f891e0b22463c7ef0c92191c46382410ec52906520800106123a7a520c2bf05922a5c35782b4870303cc160942b042e4f043f9838128661b9c94c43c58c3a29e21c0c217031e055c9e086c12edd0c2652986092ea5065e6cd839d1b8103ce0798309057e0e0415782a700320b040c6942b032e013c0cc8893078a0b249aa96e3011e2c2a1e2c18d032e013c1848381057e0064160942b11260f1410688850172585a449cbed148202dc44943c5809e57ecc178250832f0c241e2815928920afc1c080f3158e0a9c15682c1031a066424980991132358c4c98a4b032e0a2c51b435d86ba37041b08d0a878b03cc18483811016270c6b38e8c861303cc10b93c127da063c1c08ea110165af42e981992c3a0c245634381a53203ce3298a99057e5dbc153940101e65dbc30f8bc52912182c160818d0ca62a6415f82a700022a5c24980991132358c09a8993250e0e048cc40f3aede187c5e2818f041a5224305865315320afc1538001078a202c36080f32bf6359c56043c5857e0f1415386c12bf63e7a13dc27b05693ace645827e9d5f1a849c780eb30653ab63f38e0f1d3d297e35d85f0878b0f1452f4e89816602c45914adb9b023c7cb3c438187022b6a597c52d2ad12bc63508eaa958f2cbc56382631d1113be277829515e113be27791ae9d5703ac15a424f854e3a8415f846f04fe093c13e419983322b02754c2b5057d3496130825b225a44c485781111a493a9612a828b1f993a8eaee84849d430a9caeb41a9835207c274fc2bf0592037c15a4e9daa7a0b0a74dc03700f53a5e26a84d721c50bfe870926f254e0bfc91f4e958cc6199c0fe46ef823e0baa374d2a5201209948b445cb8dde172c3744e93ac4a4f9c69a4e9185721f22746d28b1ffe09948af4e8ba5661c0a744c26120713a1695982c89d0334d406b94ca9cfb025c73dc2ab2ed12c86906928d0516457a36bd4cd1d1d0e06130838089df0a3c89f43c5964213ba0ccc6d7033109063a587411cf501f601a83c500aa185447e890126da2044120965d00f939ee17086bf12910b061e682c09cf33edc21a91669cef1fcc73b44ef89de3f0a091c123072d39de3f782c89ceb047c1744e738fe628a2734d6ad2c350af615e9266902b205424c49ab87260e5413b89aa955f02bc2b58aae9b935ef46e44e559a0a0e846ae4da187360ecc6d04e4f9caa370c1df8bd887a7393c70042c187a60afe16082be9c7f1c6471f4e63a86e4e5272fc77b035938fe3b98e3e9cbb370431b8dbe9caf562465b4e5587660ec45fa45238a46107a727d6711b6d379e6c883a71bcd2a5654a84849c9b24b4426826e8dcb1b948fa4e4b861e5ec2604c6b3285a5dd255bd083156d11ce2398c089c93467484d82972655258e4b1910889431774a2e84a09c8f43148838259216938fe71f82e09c87371471783b31a552b36b7d86b294d70afca8582c885430a846868bbb077234da160c00105810a861508dc9077e2f6a150c3b10541148ea11852294d304dc9ca4a67959a07a2420c1eb10811a6624d98810d3215024eec5d3296d047e08f89dc898b29a426284df14d5292e5338a4a8fe31fc43f587029c13174c2ef98e89b1b36347044e3f848e0e0a330c66108a5276e69083c91a1516a64ed85a89c735e1c36281078246047c08382e49c6f01cc71b8c2f0c6e348a71bc63b2e65368e71f8da29c6b198422c4dff8fce1d826c5d6a51bfe362a332c6a30d7d198633086649c4f2c0417d40e1a2fe584c34e80e09c1f1d9c5374d1787820ed468b4dd19ba263526c6c63b1b1a37a2704cd8d18d937feb528ef909ba4d220d8d099036244126fcd53d14592a1616d8a849bd714fc0f84de18712) (q (ReplayFast.packedGroup 6 0x1e5435f819089d7029c06494d7028a336cc45832683eb51ac4de87668323583cc1587b6807701e4ace83e1007613ac0fa94152bd20642511d41d057d07d6357807907c200ec0fa8a3d0b4d25c690a96c9245507d63589497043207d2275c03b00f208641f0946b2c1e0f140c8c971280100ee03c95b12b3a1ac4a4b8219000200ec0b58b07079a0f3c558403b80f20f8435894f90afe0004ace84af096a57ecaf4803b2b620864357960f30561c5419381e709d65fb40c88ac689d7025c645828083cf0ae4041403b807601e4ace83e103ce13aca0a95e9158225c62428a952a7a63522d3d6cf057d13ae01d80790d62525c10c83e10d5e507456e81f5890a2a54c6a94370146588ca9e85a72f1e0f120f3c48500f21ac4a7c857f04320f84357946b137a583c1e2849f2c0e2b0201dc0792b3a1ac4a4b821907c20004afd95e903ce11740b5803b160e0bb47538b631dbe3a0c7a290b683cf01e41f086b129f215fc000959d095e12d4ad886af2c1e1c5481a941d144501e603c8236818f026c4b8407994ce000475880c9014e079c1c086b10d5e00640fa84eb15ca050c0b5852b2c8e031c433801d30da1efca2280792fda2b52572c1e72fc52b56590904312ea01ca275c00103ce299c5c080c883eb06340fa93eb09d64d540a28bb713c62b542774a6783ce0e045b98ae514ce079c00080192fc62dcc1c080b9038a10ac240852b10ce2e545f6c08316412e564ab82a931a9299e5b981e70702299c572c48528026354a1b82a915ae020c572948494cf2dcc35783810002299c01d89bd1d51299e0f38a6696e7079c5b98b81828a5f8a5b9c23703ce0e043578a6715bb0afc51eca3d0569299e000946f2fc526d614590ca92eb33ac1ac8d0a807700ec257c0172cd1079e11b89750d5e07941c082bf056a615c07981e7181a26d4257808314ce5212257c1e701e625d4c2b86af03ca0e0415f82b5181a26d41068001107e005c064845d0d6212bc533c38b155a5dbc1fc44af82ee079cc4a852b121a139425749b58d621abc9688a810c3619024bac6af070203cc35881e5057e0ad40bb985703ce25d44da8327063a182496888db0c3a1aec6fc838b2bfa35a24dac1e730ae05dc0f282bf056a2b5c4bacc0d064e0c741c58adc84b726d409f814700da299c15a41919fbe096c0c8897516cf0d841a98d84965b030405c872a961705ac583c7bf19e92b86c048e41251d203e08d880e8dff026460445a79d0e1fd430486ff25a2162c2d3861d0902485cc184801b01211743fa8001019253bc3158801026e1a5475582be95bf1c544868327206a390a56ec6bb25a1096e81a8faf04b6431a566c00114d52b2e4a985969577514481a4a8b8fde006454545c78716171a552d8950b252a667448b9b015a2cda406cae110192a5e3f78019089e203a531c75101e5058e0b18a6292432a943744027804e2482531c0e92f29295e7278c50949757fc56e8c0c8da30b8c3684a41813a116251bd6e31dee50b452b48ed91da30fa003d28b24ce474c7ff85f9000d0fe61fc8c71075e30fa518cba3078232e2505d2a723ba097c8054a05aa863e74ba449c18fba599a4ddca31076e2dcc1ce8b66912726ec449846b172926ee93892a308be4a0a1fcc3bd076e30b21f6c3f907da282a013d39f004d263e2b38e6692eb3f7c6928ea51f462b7c8f38fc091db0f045c848cda2b649c231fd44d0c7d231e175960531c1224e936846524c92006c0493fb0c551ede55d866e8eff1edc25947158d7e622a249c49315951ba618f9633064d19a6009841e86bb0d7462f8c2f06be3202315cd4724cd04e625f9284820700641e781030f7619ac308839281e704e409d80f2816718ac05980b1165918ae5fc80ad16fd179e6408c790a2231da2f0cb35015a2e622e3c6670f0d150e63f8677190513f61fb8bdc891f13f452c421d843a605209cc0f304322a5ca0e848f02726214079448f803203cca0e8543057e50ac0fa8219152e07a44dc818d07c213ac025842b0b8e23b41ff880130f23dfc3da848f056a35ec4498a05146d171ec4282c88a870afca1581f501e6086454b81e902ae26e43608543056a13ac2e381388a871ed4a4b448f81e6507450f8a0f250e39e414a86e8880b047c1734309857e1fd4a854199987e2704598418f809e1cd2079c5e101e608340c78157031a0c2400c848e81e70664202917b0c5617840c687652e4e4d5c2f39433061207d4079942b072a150c74f8e0f0fce26ea2a1c199080a18ac8bd8a970bc20afc89c82150a8518ae18482c90bc36244202454389d6042a202c543061203cc20282c9042a1782202d3ed080917862f084ee880b03cc202454380320c2454b84eb0a86006427580f3042e17844f54543a7660b22275ca97031a255c04b821508550e0610b84ea86130c240cc8b8086130c2407988c6861300640c683090d2a0e041068b0687031a54000986d19e90c260c68a970002255c0cc81f506121d948bd94330a860e04ac28ea88a873ddc38a87ef286645ec02580012bf633d47078099056a19a415f990314c50c260c68a970002255c0fa80f328560c2450c8405b01e13ba184c001031a57ec54b8957014e0664079942b2dc60c2453587e9072e26ea184c001042e4fb43fb8acd0bc25e0463e8c81166a31d43ee95d92b2106660cc877f080a) (ReplayFast.packedGroup 6 0x304a4e4cb1313912bf645981cc931f0eec57e83a317a10b961d783a3077a36520d9c98f0ae6156c735412385ce048c17241b1836606c2584c11b2cfa2c241714cfba97e0b2257bd56d15ed33d675880c92aee0baa15ec2bd03e129a65348af099d303ac1624995956e26547d74b0d95fa2c3467c42b185625c5266dce6d079237a2187cd371a1a0e8467e4305861e0c1497c4731af5a1cc4bd7430fa5f20c3c8af47318e621ccc9964ca984125c6a645c11f05c528fe51f972521713226421849b0d3a107a264c4c909be131c8804c7980be61aa639c4c9262a133c88244c9a2164c6c264932898cf4c7499184c726252bee57d926b22fa17dc8bc4c618bd6127a62fc3cf05c5113601685eb0899314670186371c0918863109612911b22340e34c458fd6536a5d0c427230d15865d08560986f10947f84c2da1ce441c2198fa8918b23146af46cd85c61b341cb41b3836606d4822406d80da00b217ac30d05ea4342612c7ab299d25064a08560931f263c73847998f3216ca60cc7dd0e713046122837c97af16f46f54bcf806e01047d147c18f822f842ce482384723bc42ef96d910452e5e0be8324958f08343c1894a8ccb199438248bf99f6342c1cf8bb888e722fc5638472972b07b40f281c688635dec218842f086a403a218d2c5086240a25c0c33706720e3435481e891f7574447d979117e923ee1df83a51b390bde17b90b48bd7039447d450d87362f4a1a6c34d06f90ece1d9850d1a2234041d08d508a1f14742878e6083f317ac0fc8b1b0a7a218a5b9cb1103112d8e8aa912904be3ed2588c1c1037607a24edc0a913b5132e962931709964cb24cac995218d11b62368b5496131b34aa1438d83d20e3473a4afba4d618142fd92e28ceb01cc61f8c3b186630c461b970b0ce92b96abe8cbc95c32b842bc857719252b865d4857517352b7e6a485591a812b7699f8dd9073636aa56ac5550ad6355a1d9cad51bce0ecc1cd8db28ac32c446504473917e11cc2b0471fa9ba4ddc1be450582b614143d9871e95ab39546894ad18c6e1a9a563c5610aba15dc6084ac3a0aa318a560cc190abe304254acf2b14ed1516b148544844733a41114a7f99420f24632471f8f761f0c38f45098f92093453b86230c4e07ac0f685a90a1129ee9ad82e702aa0622241c483132515161268a7715fe0fda092c1250a8929ae53582e50d462552535c39715f607b4351840494cf4ee40544107820e0b9a51bd53d10162bc2241c1fb090526de4db960494175fdc5eb84b893eb392c8d083112169275e11c8ef1038606f44d287cc938b1e0c6d44893837e27f23e6c1c3037a24c23b3c24d07ee1dec11c8ef1049a092c53b83f7003a007c4eb471584c2099c8d9425b87520f046ce400784b61c5400343cda14a4b3c88884cb21dd0af6333838b0f9a22aa12dc007003203cc3a286af089e0af412d976f280250dc24293e315850af600380f30e8a0f343378019036e0ae4573940104b7001c12d80f30002006416082bf057a07940f989bd01c6039c3c18b068e2b1fbc12d8acc857b1abc15f8ad10569096ec48800683eb1abc227403bae2e62dc039400780761c5400392b30ecd015627182be800f001c15e838103e9001e15e83810e2a001c0a18145041a03cc041816b10ce096c02a46bd916a5002003c715000e583c1068da902ae00ecbf187f5146d0af64fa800680ab00044fe958507a2020a003c7150076299c00381450dbe4f644e240078e2a299c0a287030286001c01d8001057a1174b898054857b1af415e987111251af63818e4100ab282c9549273254e477480585f5006e015435e4a678e2a001ca334a5b9b6e0edc7034a3d94b641fc84340078702299c00381f58e2a083401d80010dbe29ac15f93d90f6a07d40418145147a52d4a1b4a6787021c5410681c5305635ec003c3810076001a4e2d299158d25d64ba89c4930326045cb41f983da07e458d49f58076602a4e3cb092fbe2f6a31fc0550c2a18fa4bac9c706c60d5c5e74801984a641471e47b7858228ca3b3c7e91599001e35282bf053a001a38ac03b0702000453587e90c574a6450f45179c76145c7184531813628ca275c0cd0f35096eace852a83eb1214630406d8e5601b20f3c61d25a10646a8f8c6680f3317c64183b9173100ee03c825b03221ac4a7c803b1e6e08da089cdb51bde2dd46fb8df1022634620c8c03b0d6201e4a7c821907c21abc00080192c1e061c0fa81e709d6535c2c080c900a220bcba484530bca0642275c1e72802079c03c821930561ac4357825b030e29fc0aa960f176e0f84a3583c50076000406494ef283a451403984eb10025fb44ba44eb80e618ac56f41e78d5e583c358807907c208640c3815514f660ac12d8a7f176e07d401d800103ce535c0648a2d283a02a40398d0d19da34ac1ac903483cf1abc03c83e10432583c0fa86b129f214c40c3815514f660ac12d8a7f176e00ec2758a2d15c2079c7598d890b36561405489f48c5734341ac8cec89d71ac43578c8b00020324b4494ef2b0a079c3158ade84b71abc27594bf15ba01e435894f909d61604a5f83e10432525c38a816b0d5e00ec00c813705820afc12d9395313d13ae357807907c20864358949729f21c5401d81450b36000427594010582615ca568a33013e06ac14147158d621abcb0783270e2a)))) (q (q (ReplayFast.packedGroup 6 0x55cb07946b305600e405e80ff00020f9c6ed86c1057e2964578829d00362a0c9f280288b2b02f4244c0011ff908a66db8e011c0a380c2448dfa843b08a4035802c805300a42ca8473246106ce915828b234102f601c8215017a0b0410e9891057e1ba40ac982b28da48ec12281b28dd30874c4882bf0072149c07f89dd058202f428582150dd205ac4bf82530ecf140450746e993ba6244a3585b70dd23bdca1d97f08dd316dc000829d146e277400d8ef7150625846ca928d2056099c99545b7aa6658742ed8a82843b0b0405e803901fe0854bf1852b009605ac4bf87bf043a219c39196ff02ba01ac12282bf297e2f4c280c4ed2d950876160803901fe02f410a97e3146605ac4bf821d056e52fc1ee87b30a021f2412690f90bbe2a84b6886e88a034a645188941246246342cb8b05152911a63e48623163e208c234421d817a08745608a1e843b00e416080bd042a5f8c0b580ff12fe2924405821d1dee2b04c08421da31a58d43d041b38f7e012c2a340bd807203fc0be80bd0a4e1d541bd8379057e27740d989f5043906ce77b918d0f422a9a05ec1b3017a0dd45828501062e10162028a0e8a0300e40d980bd06ea0dac5828171058227e40be8325136e2bfc5078a490f36202c2db40bd8366085405e8703160a14041b782b707b61d9c5338cd7851e30ba533c28f1a8d19c66a9959f185d14061be821d0a021016a4897f0817b00640d9803902e20b044fc82150f7e14ac0be80ff0002183c338836f056e0f6c2848b0519ae10540b184eb2e261014054811f005a299c05e859c94cf299c1dd8be8880b38dc20291b899af0b0400083df10b702a466d467186fa2c1410e80a90a030cd46a941b38072587430685d7231a0b0407f821500021e840be8d0d06d60c9408f85010ce206cc918421d97720ed46854039842a00e410e810b01be288a01cc2150216037c9f8800100725004b8a82b10cce1e8cc1d46a38d460b9a01cc21d2f82524c10a810b01be142ca00971531aa17742ea8271042a042c06f80cf280e4fc479580012bba00e47518a2d1dee37cc66b8be51bde37d434382a30ada216c8594d95973231fc63a8c7d040a4152565c0010ca50f1e93683c721bd274e0b5822b001228cc4e988b48edf08e4778982b28d61dba551c7510ca51c5638a8aa2952b06ac5e94a5190ce48ec2954a49800252fc0178e9e946b0b04a5f8eac8ccb179422b45af8ba616ba10ec215058219942928529021633f410e836f07b65004b8a82b10bba17943338a488ccb0854332837519f9236651a83d28ceb027c08f838914a119961608171042a00046c2836f06f60adc33a88d92802635445a89530b2a5024332848491b319d46c282b706de0b040b88215280222d47c38aca8f3b3e1c46c46759b0a0f6c15b837b0cea1c0c3cf877b15ce500233acd85056e0dbc1608215152a361415b837b06de0b040b8817d042a0004a0098d5116a1e744a9810b280e5c54c1d848708e63f6c4fa86749b0b085467e491d813e0e2448e8e748ccb183438187970cc9350e30691ea80af015c6a14133ab3e04ca6b8c36f27b21ecc1ee4d69ab3e2b4a6b3d78b17b12c3e143829524312a9e5538b0e9aa7567c6a34a4d80e638dc6758d1d185e330c4f78a4c9aa35fc4a2a8a0e949b293444a4d4787762e626a1ce9b006e4ffa688cfbd1f91263e3d88d11131d2f4e12d8bf507562f4a351c6a313c50bce17882f29397272c7cf84231dad35060808a029a6f32240518a369a2731f46898e1886170c2cb174b139ae26362476cb1311d927767cc82b515e25de2401c60310051d9e126876713b9263e4c78b0c85ef1d940c5815b02b2020c68382f685fb1d9417e8d0713dd0bf63b282fd1c6e4c7a5c3cb8723ad349647881cb03de066c73a836b05d504a603584192ef21774141812887bf0854000836f056e0f6c1ef40cb8582032a68bd0a723660a5c9a34d0d93ea336e71b867094d7336c1e48d0c8f8f18d43e343df87be2bfc5354cfd99fa042a686cd8d1cb9336e6898d0d19b5344e31d86371c2d33f606f82be95cb0f2472b46cd8d9a29ea4fdd4011d422af2148c2911f4110169a6828b24690f7e0f4811f13f5048e2029715024506ce1ef81b3304e2b9467e89829a2300644d582be970f46cc12a920085ef38dc4f7929a85eb0bd417b914c834f069c5c34d0d8c723862680c19d26a6293c71a4cfd8ace15cc6574c5fa7760ce4c4a4c5d9b42372236dc39d076e3172147d72f051e1b6a0afcd6302bd307606481c313f92c3e68b8b0e94cf299c2624c1789e213124f1cc5f13c5224e064804b1125304e3b582c297a30dd41644b1387760ef45d44adf840e53ac0784ad595aa350c6ae85751a612b5656a8d2b0ad634da56ac5690ade3522567c25d23392b067468ac12052098c7df4ac184ce09848ce47158e2a40f41318fc482530ad409489a8902302746d645f3902217ca2afcadf15aa35742af8d529427155c2b78e50940b1094509496f8faa25ba08bc117140927ee04f8de084f7038c13d42b18cc60ac22a3c22d13f510460bc8ace86a305ec1a843e387c61042234c7bb0a8d083e107846894270994509497f809625fa49cc099127101a63f38068955f5ddcc0344db88d6136a3fec7fd155e2b02419c6810d0620ca56fcadf1a850af673d82bc836706cc60b8c1d0ab2) (q (ReplayFast.packedGroup 6 0xa410a80010862092c2c7836f06f6502c15b859b0839163e0148431049608542cd8029042a0624a17815502b2354455394a30b1d092e10a8cfd02160dbc15b80dd049619c20c7c94b01fe063a2c7c02930f208541a78189285e05641be87e70dce163a2cdc0ff15d11656b8a98dd1169163eacf83fe8a1b056c02998da89d71d94c77870688b725243ca81fc87fb295ca2a83fc85f756fca178a9d078a296495a82cf1a8a19e46954057ab7e5454a1783c514b20b3c68d8dfd00ae31dc17d808d1df608bc273860323511076adf8189149a264c0aa8a3f1ab63c9a01cc029042a06240ac837d2b7e50bc01c8b03062e354220ac58f14f50ffec02981880af015c68d43fd917e359c1d8850c87c3192caa2438daa2a29ec08d85e52e2a1b321a9d3f722e10d46a408a86868f0e3463b4285813e1aa43338284863f11cc6d18d16836736345358ae48357260c5cc8bf30c6e2fc20c9d0c704aa2ada0b1c3531ae900a60148105046d02f6bc697e918a101e67318a3680a708543d78b88807336dc1da8be88053142c10a8001007203fc01495ff00a601e409585ab02fa28cc5748193017a149c2928acb049e058c94c8c81173231dc63e882d1b2902f610a803901fe00a4aff807915d228cc0be80971cf6093c0d580bd247619d418f41ab80f200e401495ff01fe0854574824f06a205f4029852b2b5a2b2c94c80cb97320f04641407980a600a4000807902b6524c7fe80cb06ea0dbc750867081970004c0883f52b3d01e601c8029012e39ecaff821500f260ac06582b72d120ff4c4885e50bba1c940f887f90a55032e014807900a600041fa976f302101e601c8029012e39ecaff80ff0306032c03c836f056e0e24527968880f300a4029800107ea3ff4acf981080a700e401495ff01fe0854029816b0b562ba403c824f2f0501e610a803901fe00a4aff805315d228cc004835102fa16ac0258097043a01e41f0886709e2058c33a845b068e0adca5f95f3036606acbcf4347842a00e401495ff01fe014c5198009012e012c10e817d00f2219c33a8527159616ac0b183e115d2142c00081b330165b6c94c8975155e5afcc0183b5052a2b0a0d9d635063d01e601c80ff042a00a4aff80530012025c025821d15d228cc0be8079247619d404b8e7b063e02f6aff87430e9a02f41f74079807203fc10a80292bfe014c0048097009608740be8acb0a5601e4a0e862a80a700e401480971cf657fc11580ff042a014c0d9818715060d1c77b8acb0ea21d143ab87a31496332c3bd83dd154d0d1e0ad815702aa57fc04b8f991efe5a9c27f8415012229a42ef943728a256e49dd8bd70a561f9c2ce41b3807200a404b8e7b01fe57fc0c180cb00a600047fe8ef70366149427b8389068e1fec1efc0bd0d510e2604b8e7b056e0f6c1fe86a8868f014c01c80011ffa3bdc0d984f109ee149401480971cf603fcaff8183019661f41a7850b042a0e241a3938b0cea2e5cbdc86fd07be0ffc412884308e63f6c3dc9812882b025cb44885d0bba10721c4c053007200047fe8ef7036613c427b8029012e39ec07f95ff030608541c4938b0cea2e5cbdc86fd07be12041ffc45b082a51c21efc7970f2a1aa21c4c053007200047fe8ef7036613dc01480971cf603fcaff8183019661f410a8347923a0d320d9c0390052025c73d80ff2bfe060c065805300023ff477b82150a5601e40d982b707b60ff442e878083675b6c77b987d143e04de14a972e819757fc3a4875b148602f61c78a4a80f356b44ac975f026e0f7a029c0390052025c73d95ff045603fca3a804d2c3a16dc421872b0ba617543068183181a5a2403a838f071226ac15b8a43064a5e0c1be834d0e461062014c001005214a4329803901fe00a42928215017a05ac02580cb05822ba40d9845d0f7e00240be852901de01e477b8019005a5e0cb678053057e09146bd8e0d068d06ce4ee85a680f302f401c80ff05820854014816b0096032cad687bf001205f42948525000258748c696350bae176c2e295af28ae00b43da82bf1d3e277412281b3158201e20d9ca55036626021efcc89083506ceb6581b32462131c8cb828b244902f60148529007202f41ef85b707fe006454196cf1dee08540c381572716000407782bf1af60a7419384eb12c22a84b5e917289d70b0462287eb14921e5453743ff842a061c0ab82c10a4a03fc4ee8f7f2d4e13fc15f83ff0d3a32242f195af15062f5a1efc215017a4e2c16080290a4a00e407f817103060dd43df82bf13ba0f7cbaf8e0b2a663bdc50782c10fd625645248e5f14dd0f7e10a8029007256b429280ff017a0dd415f89dd0ecd0e3664e8ca5194660a464a40bd805214a410a80bd283a60ac5f640bd805200e405e95332fb6382cbaf82c10a52149407f821502e2060c3df838d0fe216bc38194db083e256477b8699035a524471c833507be335cacf89ce871b0854307838d07b656bc3ce859b03562c1447d438d85820afc1be8aa70fd61e6c2758775071a508205ec0290a520854ad680010e063432014c5953122085401c80ff017a00a40be85950a4e1d44374816b05820afc51987bf053a277400d881f2f0651dc12287a315fe0c7a1a3c347278e2332374c2c115d1165656580bc805316540149891042a5f840c34057811a247c02b8efa805308542ca818702b6) (ReplayFast.packedGroup 6 0x4f4046806a80a700a46d4818d00a6178cb534057813e00a410a8057028604f40b4808300d7501cba889be80af027c014821500ae02ec05f80b52a6603840b88019034e1d5438194d70a5603fc4fc84f7116e23c4513819b034201acb00834d056e0e245828100834f006410a802900ae02ec04f80b501c205c407f89f911e2289c0cd81a11166069c293837b06e612d415f8c8b00f204a20d3c029017602d40cd821d017e54cc00089f51c6e362cacf8c34826714ac60b822882030afcad7852b082e04ca04fc029042a040405d809f01be058e09e808c81bf0064029409f8052040405a80bf0176027c2b888d102fa1b2400c8ac6813f027c0808029042a05c40b187550e06535c295801901fe22dc06f978282c705c4285834f020200a405f95331dee08540b1852906f60dcc07f88f11916276a0b1c019005204040b880bb01fe27e4513819b11665e0c092836f056e56bc1ed84690a55049660882be820300a410a810b01b63cac06e8be081c3252cadf853281bf16bc05b82b7182102de15f836f04990296a9c8aa48147275458840a194d606cc569409f8052085447a8188811b15c4041c9d512fd015e0148215172a042a029c029042a2c9a01cc4bd09a64c6a014c2c100520854000803900a60a7406f801b00ae021404383e71bb6194c04181790dd61cd44d8808d0c121d043a586f92ea606a2046c05301be085402b8087010a00a414e801b010605e44d886eb0e6a027c01c80010ca6069c15b8a530c2e28d4558408380a600e402b802901be0a7400d80010ca60f9c286988f2a7a085452c95db010e0214c8394c7010626c415b8105011a1824ba982b504ee028c2428a2d138d0236012990714a60b3c15a827705d60c8c9ac40838072015c01480010ca60854c83805301be0a7400d83e70a1a623cc788ddb2bb60d3c0b696bb253e1d4c4d98107034e2a441ff81051395015e029829d0036037c01c8029042a0004077810b01e60f9c329929f2e4e1d4c53d8ae903122bb4b0482fb00ad014e01c800105fa194a01cc029042a00e40428087024a028414e80df003626c402988ad016e020cbd286ea8107028406f8039010a021c0928053056e578c2038327005208540c581590bae000417b8107131e5652029c0290072020c0b380a101be08540428087024a0a7400d89b1126e4e5402989c304961baa041c0a101060adc10a8039010a037c0438029024a0a7400d89b1004a00040c588f902b634dc8bf8105011a63c48bd94330eca1be4b2280e107ea128441780a513e6122c22940e1853a006c1c1827b0de502368bf89c31af60c9c3699645071a02f41a38e031c0a35d46fe926f22ce43844c887108107085401c80850142037c0438029024a0a7400d89b10e6a062c0f5815b02b234dc8bf89c3020a0adc04187651c720ff2041c029042a062c0ac815b004a0004041808d0b5e5914b5e84fa811b062c0ac815b004a02341718b0104ee02f414840a18072021c014816301c2059c09f8101115a101c2e985db2a1e1e4c3d387af0dd60254050809f090e0afc52485ee82030afcc488163007200a415f94bf2816038408086eb020a04fc0b3800100321e9c3d780a10b2e121c233831e81c3058c092803901c2578c19340e18072058c10a8029024a062c0ad815503e6021c04282f11386041415f841f01c245fc310940b297e178cc6a844d13620294228847313910bc601c8163042a00a4092800105e20bf6c4882be85e323e4aea818b02b6055417882fd2c8a10741c6940b297e264cc11854321e10bf6580832285e331dc7028d7506b60bfa0b1c039010e08541788039024a00a410a8001031607cc0ad815905fa04940148215031605640ad81f302c600e404280011386107c07084ff0ba6177cc6a810709d616bc42d4163807204940148215000210c40c5816303e6056c0ac82fd880e578c2eb8107057e502c17e44318072021c10a82f182021cd20b1c039024a00a410a818b03e605540ad81592baa10c4c7887652c8a38e427d82f118ee058c68d42f189f60bc4179894685e3608cc7582f1185d13ee1c6982118ed10c6014821503160564aea815b00020afca058a4d132610c471394530e0510c663b8b6705fd02962cb80a50b3910760c588f902b657546bd964505fe0e3668a90dc85ff31dc66c80bd23b235d20c7c3451bba5472046c2ff1c6e02f427d8e970119049601c8029042a05e40b6838d024a0dac0c7829d01be26cc00d81a700f2014c4e184070ba617542eb860d28ba2a4415a96d30649101654882b4824b00e40c7829d003605b44d981a701be0e340bc8029042a0adc09289c3080e175c73a860d01522c32092c29d003605b44d981a701be00a40299395286e049438f89dc87ff02a44a389da871b00e40b6818f13660a7400d824b834e0adcbf8418f8072041401c816d042a063c00c81a70d79014eb0185d322fe580cba885dd0bbe014c2824229845231da0c7c039042a05b44e64039805203cc10a8001031e0dac1ba8cfd007254ccb0e847f0c1a1e845078a1f2b3e0fd440585008073063c1ba834f005210c401c8315049661e4507424b805210c400083ff2b3e0fd42024039805210c40c7837506f200e20c7c029042a0064125838d009a54cc05b818e871b00a410a8cfd02165f04795836f056e0e342ca94008497))) (q (ReplayFast.packedGroup 6 0x2960a2813d0046067c00c989101be02940838117038a050c0a2813d033e0f3c106801909c609dc4468884822f00a41624107833e2c241c840df828604f4011819f079e0834014801924764d544dc89a509c617ac51d95112866550a052c7ef014a0e549ab8854814b06dca194023833e0f3c00c85290a4e008c06f813d028a050c51984e30bd6041c0528117096e36242c987e72aee13ec0b1806324761a8a083c0230052037c0cf83cf146605ac449915881bf008c29481a3014a008c29481a3041a037c08381330b261e140148527032a36246e895428267067c2c49577038e612409941078346008c2938529033e0f3c10681070b261f9c3bd8b1a820f037c293819f041a0f3c53c869d0bbe3e6491d80290a52008c0ca8785092e0fbc5218327020d068e1068d54832b067c1e784b72a7206541a384b528a21e1453e95090bbe29e46e84195896e0f3c5ea85930a720e649ca813314f200342ee9715191104ce24c82b10935037e01185270a52083401480df096e029425b819f03920d1c4b284b508361e1453e8dd12a11037e01185290052067c10680193122072c08b8d890b2613ec1644023841a00a400c8133004616b45968967032a006406f82c8832b04cc0148019041a008c2d68b2d12ce065424382c8832b04cc00c820d004616b45968967057d008e014802301d6065401481a3004603ac0fa44f5833e0834c8a847d296907d627a82c48347008c3f784f501d63532011c133033e083401181ca81bf1d140fa402381be0ab41068133033e071c06080df09c607cc29381a3096e039c20d918d312216442a9802300520834099819f038e03041e784fe804714a4285834f030a008a06fc20d0266067c0e380b9231a62442c8855303e6149c294850b079e00a43e689d7081e037c03284b7137a0d3c011c75d0eaa3bdc0114133833e0f3c00c813d028628cc2f5850d0b0e0714099850d0b22050c0cf83cf146604f4271814502fa0834aa18a930f622c2491d850117b904ceb0381330baa3a8a286c143033e0f3c519813d09c600a400c85eb028a05ac10694391262103c031923b161259f42f281328a036314a5344ff8ed226f227dc7ef079e2ed43ca86f10dee1d0c5fe44f586f628a21f1c6b907c513ae663823b19dd0a16308828489a7147461a40dd8f761ecc1fb80dc86731ecc19c89e289930e0416144bd8fbe0d8cb5544a980321be463d44a181aa12263ee851f00ee54b2243c7ef2a15120e4b287cd019107960f2950c88d362140c844678ca65224003445f80525e9a228c2550ba11136305865082ef05dc0148b0a886300a4161441d8d5e3182044c0290111105e1be8f53283612a2203c7b30fee0d32202c6090ea20e34c4541d183e20fbca7b81d087ff313c1e48c5687fb1dccbbf43f58f6620121e9cd331a6234a449d8b4c871f1e5c3ca86f90f9d0e363cb87950d7e297a1c4c60110bd0e0e7d78ab704ae431a1a3c019002e007c758893c867f100420185d30cd10cf627b8b1a8647182cc55431fa2de2c3c9188287052a117c91142ff93520b0a17dc75523d50bde44f8dc685e3475c89a8b86859f08249af42bd83da067c202429182ce1f12142cb81020d09ee352824b80520b22114c7c70b49087610e87e12de1087665a87db196d085645a838f050a198cba241fb814607c20d9c0f90353033c24f41a7a6ce03d2090d45128ae04840c541918906264c0fd850e825308ac395812882c7050c09e822b005a22cc298413382d6050c09e820d045604a400e809b0f8a274a094c2830502138c478410b96f602b45f94101931626da011c3d300460cfa07fc02917a103f62c881ce81c3005c00f808881bf016c07640dd867a093206dc191188102fe3338a90817716443d040b5857a637a051c6670501027e3d696b6811b13246394087b1625ae2042c335020d020e19b891d03d101ae27a8a5880af18442e381f080a71d441f04029858200a410a806b0176014c0a2816280a7014c014806b016a02ec00c80fd10f5014e035805300520854000929f010602140bc857112fe006402b4085810600a403580b50176085400c80fd1295020e244805280d7014c01480010dc201ac04287a50106021c04686eb14710236014821503e6036c3c1818a810f00a400080530dc201ac3d281791471020e014800100a61b8403587a51a8101ae00080530dc200a410a97c102163cac36480db00ae3ff44e240578052036c06e87832a29014e029810500a6021c0428029042a015c0b3813d01462c5202bc053010e021401482151181014e0148053028a037c0148053135e051410a8001069e0de41ba8d85017602fc05a953300d60384405850b02e2006407f89f9057e23c4513819b034222cc53493fb00ae020c6ad8a0b02521494acf80a114fe4c5c98292c5220e4c941f9896a810700040298029028a26bc1ba8d85017602fc05a9533042a01ac07082bf02e203fc4788a2713f2066c0d080191166015c19286751609015e4058a690a160dd41bc834f00ae020c6ad8a0b025214946b440838266131429284b480d708540298375005205141bc8d85017e54cc05a80bb069e000477b801911ea252c28580ff13f223c4513819b034222ccbc183f500ae282ca47806b29ae2aaa035c001014218c202bcdb7073a365a029c029042a027c02b80530286) (q (ReplayFast.packedGroup 6 0x2d2041c2c101050a16160828482c70b040b145958582165233ac2c10ce91e4e160891c80d70b04035445b8582116a3c0c2c11915048e16081228eff0b0460e476d858234020fcc2c103f1142616085088ed30b045eb476785822c42282c2c10a091d86160877e8ebb0b04513475b858227f2247c2c1091d13f616084fc8a470b042914241858209023acc2c11ce90f1616083c4823f0b0408f4661858219823a7c2c11c1d1d261608aa88e8f0b045064745858229e239ac2c115011cae1608a028e3f0b04537471d8582286237dc2c113490036160800c87df0b041f746e78582255235fc2c112191aee16087a283070b040c146a9858222d2337c2c11155190e16088628b4f0b043df458585821afa2a1c2c10f01128e1608768892f0b0439a447185824e02210c2c10d751046160866e87a30b042514337858211c2177c2c105dd0b8616082e083fb0b040fe411985820462004c2c1001107c616081f083d30b040f44315855e418a16fcb2b18062fdc4e08bfe83df0b04a6e871703de286213fc2c10fd21de435d424780c25a7a115ce87311502be3fe8e6f015e59fc72842199a26320c63f8c8100522cd41048219282623a448885431a961eac2108c14843315ac63b41338c6a346a034c13306e61c640348dff0dee51b43628019247663bc2938f9907a20bf2034c2c1003204cc91d87190c3e0524458847100d10526c48824a826704ccc488055026662440118aa68267624416081330e320dcc12582df24760064b2f86fb0ed605247bb818d0c86017cb4f9400832b091c15f4149849648ec099965f0ea21fbc00c82df0df60522099c2c10e320dcc12587ef28da0b744b482df24760064b2d8147028a1d843b194a70eda192444f817714661dac35486672801046e2d38195195d038e160820d04322aa457b40bf8582125a02bc2c1057e0aa4115802902ea05a416481e900ae0bbc58c80be80af0b0401482c90d620afc154817502d21274153817d02f2015c1be834d0f761c7408d80e30b5a2dcca1b95a72a8a1b9c7c0411b8582531420840e386fa05d445198570c12038c5da8aa680af09fc02b827f055604ca02bc2c10eb20c54177880f0ef60b0418a811b067216144078c5f00ad09fe18a811b067205d419b827e8dcf4f8c2428e4084ff0c5413f83db06f90cde16083370106031ca5682a90dce1ac4c1d437185821abc54b413385820c5411582bf02660dc41ec802919162c64161427fa6b61614357864a81c70b04141827f1522038c08c409fa04218d404f4711915a5a8a10cc21927151c1e024845e8de7083446046eb88f661c2374d52b01ed07ee1608827054e007406e81fa8d330b045db462b8c82292a310c2c10c55086e10d82c28a730b0429c44bd8c7612f22f0c6990891042e0d580ad0bc2188408546e785820ac40fd45c78626171a370c6e30e1e30621fbc7950f2e0fda364c4f12c89197e19c86c50cbe356cb0087970f2a07c44048a8e8d7b1454bfd40598082138402c46a3ae72023a34cc52d097119c6219825f2e0519a631b8c828c6308440e3420384063b1a315ca09274d016640180588c4318dc5bc4611805220fa307c29521790cee19d8a768be744244da90b4806b00d485a80331f7d17beb7088568b4f169c4b645db80921262066c0cd0f3d174619a8d5a8b8f00fc4f895ef0be620ea2dbc5892fed15c601480c883df07bc2b845ab858225fa2c2c585148905de160817687fb08ac1fe45a9842e35c22d3c5691425123e0f1848e893b00a44ab40c58582031219cc7c30671018e031849c8b3f006411c8ef10fd22ff22cdc04b0186164e0df82c112f9163e1058029195101f612f807c87db17d41f642418c1209021e8c3d11c7d10460ba84108ae307842d4456385822c1a247c1f3091d0c3e62e830e8a73031c14045338032083457e4531809e4daa287d8f9185d143622c881108a514068ce8b172301086e10d82be89ff4fcc14f40f981f2245c4a64035806a00fc7d442239002088a27dd5d9143912de5c98326893701cc1ad8cf28933017c04444978f460bbc079441580ee30fa1e7c1ed26a632221ccc1f3069229ca1c8c26704c22ad48db4347aade517c17042ff85ca28a4ac287b505fd0b9616482bf0d2e0ad213bc20d031606341c892f68347303454881c681db38bc1d38d9e80ab0b94c6683ab076e33e2011c20d00520f3c0cf802300aa068c13b818911e2062c251837b0e8e092c00c844f0d2a1a5c9c980ec84ef068c0118055003209dc0c68b1900aa008c13b80a5031909de011805504ee05b430b816d0052006497b83472a8509de0d180550046067c1e7820d00521d4c0c682772969068e01181a322f661d4106802300aa068ca19818b2a8606341c8896704950e460148019068f01145969646834701540cf8a39034600a4106819f079e09de022876883eb0aa415f41b78b223ac20d1c3790046083402a990703461054a9c41a380460154c4e815502ae54541bd8379041a641c0cf81a31ab606dc1cc87bd318a094475441b7814a068c3a7837b057e0aac35941a386f600a41648023118506560ca8cb90ac632320cac55712ed02961bd824a80ab04f40a180a506f605a402a88f08267026c15880a305dd02961e7819f02661bac052820d004604f40a180df01264562099c02301e5037e00c859f1109) (ReplayFast.packedGroup 6 0x61449388ad001a149429494d70052058408980bd283a038a05ec927074e03b44568161316a535c29481130e060614006809d0a4a02f40b189a30e566024c268a412e261cbcb86830b0bca0fcc7358e65096612948744163924e14dc07640bd924e0e9c07688ad02c262d40288529017905861d38051301903b602883a70a52194c028800d013a0e9c2928927005203b408bc583034253bcb8f95af0f625edc2a680991d620b14a28953d0cc903b61d38525124e00a407684b51d620e9c292820d013a03b45ca864281db0e9ca6b852901da1c0c089c55100a2092a076c92729ae0e9c2948525013a0034028811301da06bc0148961022e1544164411795f65c4c08b934106ee4b92089c0ed0806246400b84b512c24c62076cef701da589c20140ed9dee2464a6f40e38e06044c7208f1080a303b41848927074e14a40068b59215a1fd40b080ed013a535c10680292c1208acc2b845302c601440c2816f097a23c49f18327061d01461d3852930ae1abc49396090fea00a402882e5000e05c40c188f1152101461d3852929ae08ac4939609013a083400c861f178a07a43ae8187033606740718051024a00b20b1d0ad124e0e9c294800d0fea0584c2b84530a4a1abc3b094d704565824076809d0052072415682a905a20f141c18a5b2d1e058c03b880c82c7058c5bf42d18a5208ac014832f05a20f164bc940085a3501455b82d12fae0bb44ca432f994e0edc63242d192e20b1e14596c4839303b415f4163a03e2bbcb6240ed8fea42b400683a70a52249c07681618d2a6474a16849f30ae2902076c3a729ae14a43fa97050e060ae48568b59013a1494493820d0052006407681630d5e05842d481c901c21c4425a86d083930e9c04e82b90fea5c1410694d70a5214948568b5901da058c0b097590d5e249c0068029039205c424194008393001c4de89190c864a64a6f850e82c31a4c0b080b70edd058e15c86b330ae3a1c3c381f113a21c94018950f0b5103b604e83a7124e00a4514896702e2120a032c72f0c7a1a32006c3a70a4a535c106800d0b0616f403280ed078a1d1434e9873074e249c1068525001a16f4a6b85831f3201945348430822f442c616971281db0e9c00685251f32160c493820d29ae16f40328a69013a14a401481ed033e148c03080ed0a821db424a85d50062228cb2440ed813a07ac10683a7001a16f429294d70b06067c2918061030e249c00984031f32019453481bd03da07e4294988327c6045c24897052d76368c1e680ec82af14fc4214065865e10642a1819f284500361d38525124e0834032800d12b66424201840103da06740d080130baa11646444065813a0e9c2928927041a00a40ab816f00c2584c8bf85dd079e072401ec0450eb5003604e81cf074e05c41a7820d0b8a1ed43e895af0a4a3e6404e852929ae249c01480a702c60034032819f0342190c163884314d24d4c2f28ebd1a4a131419282d114ca00f406a85fc858f0e9c0b180650a4a08340b885c50f6656bc7cc809d0a52535c20c85df15423494192834c82c70e9c29289270836107c2ee83cf074e149420d8171041a2d64ad7802919d207a20abc20d0b8a1ec404e83a70a4a249c0c389bd28d6055cb538f791efe17742ef8c8900d615349e8409d874e535c493814502fa585c04e81bb0372067ca0e8943061d027649383a72c2e050c09e817d02f60514292852929ae083401480190f6e17ac1638583038a5074197865908aa1e0c0b1809d2a864f8c1874455865e1c0c00e845527c6390481681128cb30e9c0be82c7038a04f40a180190f6e17ac493961729ae14a4292814502f650742c197490e0600a49f18e4102262f2493e42c780520e9c09e81430f6e138cad78b59058d17f6103982c8aa31fe4b8244bd808a06f425143a7805262142a842d185a2343a197c00d08350b466ec83a71b1d08f645381f0846b21fc488887d10d6211c03b86390fc61a9c77f86ab04de09b430081dd01a21eb432c8235065e1a24168823c85fb0bf425e442b808a10aa25ec029168e00f466f80d719b233943df8ce100522d1c1048489184d06ce10384bc807b339466c803d0a16147c670988500520b1c6728cd9007a142c28f940b19c100f666c8ce513fe28040148b470f7e33843ee82092b1e239c474889b103624440d98ce30c6a1f1c613807724225fbc5d6809f01ea10e42fe8361007a331c44394bf10661b5467347c780521f1c5a341b38d2a1efc6708cd900522d1c67287dd2b1e23a440d8209184e01dc44e840b03651f1e3ee958f11de220c66898c1184d1efe3df8ce314461f243e38cd08f9333646728029168e502c613818500ee18ec3e48cdd2b3a5be45d883c119cd1f2605890291f36615cb44880c8f8f0edc1da8ce729ae2ec23dfc02927391c7e0c2940a81db03b4695466183e21de433046fb8df61c7a3dec677299d197e3f486988577197c15d47b9b0421ebe3d7825504c647ca3d7cacf225d097612e825504c6480a32fc65f04aa098c83247a781260254395425da36e097489b465fa0b6097482342c18582197a19dc2c106751e961608a068ddf0b0437740df8582037a1a3c2c1068d1e8e1608a088f3b0b044f644838582120a10ac2c10429031e16080c683a30b040e8438d85820e3219ec2c1067910161608404871f0b041c740b58582))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c5cd8d77180208d40b28bfb0e1a2a1c496888304a608f45ed4253846a169412942a18a222fe211ac2a1180208d45ed816517f607dc0148b2b17360d845dd94bf180a111c5ff851507f90a8611a8bdb069e0e0211ac36d03ed05960b28bdb046a07dc5f282a117fe0594aac8bda854307dc0b282a117b50596129835902ca2ffa1acc1f7047a10745f24165843e0d645e6872302ca07dc1b7969b047a14949f582b90c490d665f281f700522cac1ac8b9b0d36170c5ff435983ee1c3c5f28c01047a18d45ed82a106b25a2c5ff425380522caa0fbc25303ee092a129d891180507de601989108aa2f6c0fb8253069e0f22129c1f708b22fdc34a8bdb08aa300c4cc83c9138e094c2278b9b0e320d5c5e6425397b6300c1db83af180a094c5dd41f797b610245f284551806144c0fb8bfa88132f6c22a8c03069e52ec44088eb17ca144c2048bfa88b30004595845517b62e6c5f280d70fca01dcb3382a50a2608d45fd4455980604ec5ff40658c2a0192229c8b10d75111e09d8c030d4a08f21fecc0117fe3a3c47489112a060edc5ed98911aee2e6a11ecbe5047a0ff42238bfe847b2f9460086350e4e114c5f28c010c6a00a4595836f06ea2f345dd8b9b0e1e01dc11e892d109a08bc137423d8c6a08f454344538ca64a2a223c34f28390ff60148b2b083a30041fe89731775107610482b9173612845d743fda97e30143ee80291656147cac788e9122218d4a814235869e0f540fb8c0306b20d7c5e68bbb0e4625a44e341f787aa006438b852729ba08d43f787631eee1b0c44f81f7138d0a86292988505420db61b18b9a854330040148b2b17ca08a411ec51d17f108d6600813b00522cac4cd8be5047a0d3c1bc83730b4a2e6c5dd8235179908f65ff802916560ff447788830b4a149c0148b2b0102102c20e8bf713321c5c0ad83d5138e0a843f3877b047a253a150c3d5138e0a841b68bcd06ae2e6a1fecbff07fa2f9220ec2070fc6035c3428d351d264fa480688b90c5a220c2d2834f0f22301c602440997ca149cc428bff07fb17b428c8bf8879f078497a4259a386096491f43cd879a404c80884d7205d0f367d38fad097e3eaa1d3c5f704ca171a1c4c0290032056c9f59431031601849c9811c8707349c33b8d228693069c81f43478fba13ea1a1c09305090c8600c876b17c5042608485170a26147c71942ff9b721cf2170c46b23350b7645d812c84a300fc1284291a9f214aa128c9f11076509c41a88bb06262194258856726f508b69b7818500021d44304817b25a23a1c070822b0d26186c2d788db0c820bac18e420f8cbe1c0a0a3c09729c104fe75782c281bf037c0c6813f028e55bc25480e2835b10744ef414781be063468f88610fd207c400080e129460c7209fc00101c2083a06fc0df07ea2ab45da8d1f1241037e09f8147028a12a4430860901be038cab740df8fd2000432081f10ef24de40038173272606b406f420f86420fd45568d1f2945070e2f98287099a48b20dbca890bb1065630484210c9d0576154827c819b1b1406686fd02ba0ba40cd965b041a28e40db81ca82bb067cabb80cd0dfa175410694ad137238e2066c1c1019a3d045ca884111e20704362820f0fd203340ae8705045a1dac3ca81f123d63d040ca81c305d6535c1068a5111f1070e00b801f0de506561a0862704a2007c337415d844e596c0e740cd8d8a083c3f481c3044e0334afc831702b903360e1820f0fd2089cb2d94650d8a08b4ab780cd052207043828317032a0d2a0e1c6c5045a083c3b587e903821e540e1840923d61c140f882e106860b741a0875d0b4e001c02d804500590b860e181bd0b221fa437d8007008a591c67a4291838208443f691eb07b9092688193210712466210dd3671d1d083e0e091eb1d0907460148cfa839b00643b5401b853a006c3b941c180460e9c3f386f90dee1bc4959820f038221040e78795172a0064014820d147224cc97b8759033a1d0c0e8834907fa0cac17241c1841e0e9c00c86f10dee1f9c0e08029028607343ca81f10ee6304a0e6c20d256600643f3879f068e14cc0e687771522092415f41c1874e006437b87bb0f861d0c457956f038206ec09e814301be4b840b58766841f0e9c00c820f037e06e4959821b07a20a4415f421b81e61d441c1420f85fe129c1d392b3079e0f341d3800100321bc437b87e7043603cc3b9874303e20b843ca8249041d0bfe1e683a72566006437886f705fe0f3c000821b0ee63a7a1e7ca6315160b2217fc3cd074e041495982ff0b220b3417242ff820a01149d38eb101260bfa1e6c3a700321bc437b86f90fce57cc60680970ee617743bb81d1068e03cc1e2c591274d0e9e3a98383951605220b5c16902ce05ac079415d828a0834ab79465059a3554a3385a70dde01140ae805f06950cbe0b487c4861f089c52540ed81da1952185d1b509ba42fa184ceb131cd04a610680c702510ace15984fc85a3531c22342c59b9e2bac703428582d205d42d541c9850a02a20c3c6090b0a17c20b1c2172b7d05862108650822f1e24381411380ba016c2c940ed9eca0a5477040e3b0ae3a1c00c988b0c12551434f838c817b17bc497409d8c125902028cacd049500f656e8d0f19fe0e846a4400d801a02741d38525124e00a40288117074e03b4493816f041a00a401e83a701da) (ReplayFast.packedGroup 6 0xa400c82bf0592138c1978697023211d409282e503c6015c203950a88eb04f40a182bf09c60514034828508ea3a84a004475828a04f40a182bf09c600a416486971cee0b9402b950a88d300b415f420b841608245b844218fca311a1e2c3c529c109e63f4862a8207131400080c90c823dac3bd95a7155a1fa400c847d011e108416d82bf04f2040a22dc4db0b9e140a21fc209091109462638250806f00dc338433b83d60cea21ec14509e90ade3dd82b682bb005425a409b81360572148c60d0e7d07ce0f6829083c707b40f1406b83e601aa1c6c00109490d16363848e867b16540f4425d84ba1732199c50b08d10b6e304838c856f1ecc19e418f82b2063a151c45b2a890a460f0867483c707843c9406b83c601aa13dc2db0689089e81f9367059d067613196210bd1039e3f4829080fb1bbc192402b80562e9c27d807d005700ac0068cb68057039c65f802b07822e9a073c02b00fb2e9c1da8c6f077652fc039402b80fa32ec113802b18de13f41db8cbe80fb09ec015c02900fa32fc3f6802b1922039c65d867913ca2cfc9ed820901620a8c65994cf28265184c6187ab0d061a0447188e511d22354454881b08ee11d450e8433215217e401b843f03b6034c47e84ad0a6901f61de807306ea0eac62d83bd00e611bc626819f005632442b7867b0fae039c10883dd0f624904aa182cb005209c465d8b3f058602c49b494bd31865efc154806f11ce23943d681e901e621ac42988a9029a142c14d8477066610cc03e402b805632ec073c2272b0900ae014802b197e1644ab792b30fda1a9410882c327b632cc073819d033e0adc155843d13910aae15582830eee07c215bd3db19660b0c2c881b9056a0a9c21e923081cf279c0e5811901ce0cba015c02b18520adc59f84ff09da0ef4318814500e513b60cf84ec89ff08244f380a7018202e44b78c9901d62854276c3ab18b500ae33b83ab18b613b4343802b2f7e029c2a9956089fb4acc637802905920e742628c5a887b155465241f783ee0b22151c5691949089e1a7822719220a8c637843d19490a8e0008b3f044e324410487f7057230a405880d52a96205c40d93f311d20e6c65f93db1966155c2dc87a9054609c4139957718b50e6e3eb956a844f089c1a78c6f0b625f4c1e4422787360ae41ba836f194a254c6598555044d0e6e1ba8c5b074601ca113c5b1044e32fc1ba83bd00e5089e3f48591044e0e6c63782b928322b9c918439b996e1f940008b3f041216e44a288e9103613fc64c9591014e13f426280fd18b605141cd807289ff0d3c1ea8001076a2e9c2c880bb098a55bc15f80cd2a3a01e227ec3b5174d13ee1e08cbe89db00a459f44c98fda3e1cabc879a898b54e400080cd176912ee0008af3176a0334a9c411b991a324c08d85731f1a01c20d8c1cf0361100604b976a82df05bc0c082a90e5616b454885d50cce100225ac025012e26a2259d83d000d036627680d889631814300932e856b0b243f6956f28be073c166830f0569127e08280c8822762440394009808a051c089800885df13fc40b41878cc6199c177411d8d5e061a030c01902f2294c421849f0f3a0184c79988f023a50c2254c60d0d8a07320d8c1b100e1129634b86952e0108563a8988a8427084c2c681ca837f031c10a98de805b00a42644009803251bc04b81b9037e151c0168a2f05520022250c47f046d12563c584df1a9112461168aa2890b1d343cb960c88d7183c891442b842e0f743d98381283a624400c8237085612142358494890b121400c8217046e124424a842b003a0f440dc89f6892b1214b4f8236890b085c00c82370856221404b84ef283a4fb4242442b802a10aa235c01d110a194c02f846b0f72603a248c0f300524e4ca7089ea890b62440c844839c420f045f9446b82b60e2428344598052031222ac75125a208acc73827f0ca5113e3a8960925a2187430d8aa12b6243e2223c61d2d4d0fde1fb8aa088830afcac295fa883f05a40ba8538883b2bc4b6f414b81c2052a204c043179d100635d816087fb4e6c4f843e38a923e342cc430582fa0c120e4c2ed0392341a1d7d0b1197215d4650433f867e0ebc48c9318867f13c419f43afaa66246420085d30806004c20f84f1212a0a5c8cb403980724c54260932886db013437543598db6582a07cc20901f10b7e293945085430a8412a914d22e2468422090b4854347148f090c5088247da144c48527c601c2134c0f30c121d44233425f84223552129d3270f1a4ca211ed1f104aa466211ac01918f508866ef839d1b5d07de3f493da80e3094c0388bdb05422ffc11a83c880e308f400082a104a607dc39387f706b218b4038942d05bd059606a823b2b1a21bc436881d10922164078826905120a7a038c1f717360d64319862f0c7618b411e82b9175e00041508bff04a62cac11a816517f61c344cb807104be0db45e681532b1a02f443788690d1e1a2c46789230976547c1f1822086db01bc1b78ac086b308f40008b2b05422ffc0fb823502ca2fec386979917c90a8611e81f704a62e6c0b28bfb0e1a00045958be503662f6c03b863b046a2fe415094bf17761b8c1178e4d0e750a8611e81f704a62e6c0b28bfb0e1a00045958be503662f6c15c8baf0c7630143e988952b362f32129c16517f60a840fb423d82ca2fec0fb82a103ee)) (q (ReplayFast.packedGroup 6 0x46407387ed08ba073c49c95332ade517c187831e8233036c07894d7023232842ab8c9f005207da08cc0db01e2535c2a985690aba32bc08ac1a102230074a7d40f181e2036c1d780290aa62d6416440f1b18e0eba073c211034200740e540db88ba036c5708b9f0af6329a06dc0db01e215dc65085530fd6536c07885650aee327cc2e855301e215dc2b28c9f01ce2ce463b8c651946405401585bf0a1608a44c0835f186a2a141cf8c5481cf16fc80a852501cd03c606d95ab1745036e22e86ca81571824327861d31565d4c3a5819507ce02ac15187850a760bb4c508493250e47c49759313022a4934b2d910302221334960899d18360922055c7950b2d026e014817502d2158a01cc03918cd01e628a957329021af202bc12506d60de41ba834f003a0034106802900f235542a9805701362ccc5b78b5d16e218ec231892b11d60b5a04dc057003a083403c8d550aa652d40538029033e04941b5837906ea0d3c006809b015635bc3878c6b00ee18ec1a780f51032249454382ff1bc6164425d40ab8fba40fc1a3834911ce033c03b88cb124a11c46209177085a036a04dc02b1bca01dc10581a70b69015e00e820d00f235542a994b5014e067c092836b06f20dd41a7800d005259c404d80ab005601dc02b80cf15be1f6473881f52aed015e014800d069e0de41b5812500f2067c00e820d1aaa154cb38809b015600ac03b805703064092055c207003a08346aa85532ce252d4053819f001a3b1c440881d0156312403b81b301e21c3406784711b0d02ae1038ec710fa249443587df0b421b4c19282cb219e07742fe409b97162cec5af87df0c760e14491892d10d2220c1db83d7171a0754b74945480f304941b5834f001a00a40948079013602ac43e892507922cec5af863b070902aea5d839d16c9026e03c8129024a0dac1ba834f001a026c38781b3073a0ffa04dc3c9073a359203cc129024a0dac1bc8375069e00a403c809b188201dc5ae409b80520034387809b16662dbc31d91930fba5adc8bb8b4503aa24ac49188eb10d216cc1988553047226ec050c01d00520ad43f48861322a55bc16681cf07be0b9204dc70f003a0034106807718d61f74ac797990412239c05089250e721b4c63296a918e223dc3f488610e920c946348af70dde155405380cf0f3101e6094812506d60dd41a7801d001a0834014807918d62dbc6b7863b0e1e026c136884b108a212440e8869125203d4196873b05fe029c16586d32f722bda04dc12906ea00341b580791ade31ac31d8d9100522dbc1a7801d041a08e411d8cd301360b4c09e814f05ca068c0b5409b801a01e41ba836b1ade31ac54d8a9f00522dbc08c8143013608e409281b9047e08e41a781290c7602ac092814505da00740d781bb0cae20c4414813108d506ee014828315224e4c0c18a5c83730de4014985705062a449c981832f9d05ae092816b253e1a5c0dc41a38dde17940d141b982d61ac47f9816f2499050e006807906ea0dac6b78c6b0476334c094863b1b2200a45b7812506f20d3c00e820d0d6a0b540a186ef02d6615c14193931fe505ae92e81851ff5050e07581431b9502ae055823101ea34bc137414f90de20740a741458c7608cc137884b109221e449484390c061cea0a1c2d50ee2050c0a2814f81ea029c5ca41459032205c423887504de0a1c1c3414383b2074c867964d283d0466006837500f231ac1b58d6f005208e417281ed025218ec092870f16de0d3c00e820d0286046454391770e760bfc6f187d10da6164443081c70e920c9475882ea823324ac496881d109a03d4149826e80f304a4092836b06ea0d3c01487dd00f22ccc5b08b5d12ba18ec387919322ee5adc5a2892b124624b40ea88eb10f221a442690cf06620b5c21c8437027a09bc16a8239047e154c303804308163abc5b5840d16da056c08c82e502870074166411987e204941bc82ed003a08340d780c705060b64c2b88210262046487540798fba089cb3381430d36333c03c8d6a8287308403c8c62825304941b5837906ea0034014802b02522dc403b8145005637945b88d930286082ca0f80791b9905160068de500522dc4105881b11d2563c2da842111ee08842aa8dd68287335462982cf01aa09cc1774129869e0f240a1412586f20dd409281290a32147c1ba83791bae00a41bc8b85069e52ec440881d128a154c00e806f01ea029c0e74129803a08340148057001a04a46f28143873a36c2094c00d0a3a04a46e9413d85a6053c86741298a3a0074106802900ae00341ce8da4824b142c00e800d041a56fc0c84119803a0fc40c28c2c816b1b1437740579aaa12f4a5a40558e6200aa01ec3b30079007609e814302d6015c00e88f109c611a200ec16b041a04f40a1801d03d2138c02b8468803b015c0a1820d003222cc02a802d07ba1ecc00e824527b1007600e814500aa624438180572b0a06840dc81bb02d604f40a1800d20d64514039855f28022b5c7c081290e5e60ec68b4055803a051402a401d80ae05ac0a2813d02860834014801925660afc16484e30f8a13143f485ab0ece0074ab782ab2801015e02b83db06de05ac0a2813d0286083408c84e3016a57dca00810783da0ac44f1833c816b138c0f6915906860494083840f067202d2092d5f301b104660a28285046d015e0a2813d0286) (q (ReplayFast.packedGroup 6 0x297430482c081ff0fc481b8a470486098412b928723fa03e618b81268157023402088290262043400284d700ba04ac1f880ab01f203fc5238295268503fe4f58105008a591422f815f1ac60c5c4db8d5f03ca051c1a2875c81f320a404680410262043405598e72c8a1b1402e883d092201ac27980f90486061407f853b02120114082877f094e04047b9814682130614248810904ba0a5c15d4109862a0fbc0f887972802093c38140ff830a0bc425389c9049e269c367937f0a9d03e6046849107e2383402088290262043405586c9000a5914272800b00ba04ac07c918723660c2c309842508261ffc44382e12f1103e641480410262043404680ab31ce04ac1f898d10a7a06041e8969f14720a22055c08d10520014266883d0256465c14a80ab0922061494b9371267902ae1f890f0811b20a400284e1265e0a5427091a0811304140a340819f8210cc8d34061808201fc7e38fc51f8217e4c6896450d9213947dd861308261ffc4438d112f11017e02f8c371ff5017e2138433248d017626e8004808f00340384013802604ec329401392f643f400993e31286011c014988f1bb6194c9c9940329b9011e009802921fa4f8c6ed93931d3a115a009c653008e004c22f802900de18b47148c871c562dfc0738e232a7a544417e923b270a35fa023c05d0c12004c023845f0032017c040875300c10206c1d88c502110186030805d0026011c01486f90102006400e939313ed02062ce8223093e5692030c05f00ba004c22f802921fa18b41f08753010201841f3894880c307043788071011a04bc030830121b2499ca2b813880c345c485a84bf28ae465a02fc05d0026011c02f83e123321d4c943814f060230c202fc013008e43f4960805d0c12117c02f910309ba133498e9313071e5834361859d0ea60204106812080bf004c023805d0636007422c928700e2425c0a781b5263a02ac329405d8026011c22f802900de18b407f80f9003a01c402e9287029e32346478b3714da321c36597ef30be1c6c33f81a91909017602e80ff02e603e41768013008e117c87e815100c20f9c32980890e4e020455c805f0926048412a91ef23ee478435c84c10b75018607f8013008e43f4014862d1bde13440ab805b0ca601846f68df51be624ec5ba4157802602220a8d26724ea4a3c26a84231bdd03fe02e80ff064e017207cc0ff00bb004c22f802900de18b402e815102ae54f40bc89f51a6234cc5a68cc50d0e03e20abc1791a52011c22f90fd0152057c5808e2282a30174009804708be43f4014806f0c5a05e40a880a902be2c047148e2b01ce2dfa0a8cd311a66039c5a640f981aa03e2073c0d70d0a03e202ec01300ba0222046cc311a6234cc5a68d2b30be5464694953d1989017602f805d003e004c023845f00520f9c329808114a60544bfc82e7228a34c46998b4d1a3234b4a1e8d28808f117c87e8029092206140bd83e70ca603840448d0705be020402f83271862039c69540138032004c00a81a30ca6064c3a884b7008e068c0c7865303261d44183852707ce005c16f87570a16005400990fd005201bc3168c311a6234cc5a68d2b0fc20824b3397ef01ce0234694867f0c3e018c0ab874e8327064c0238045002a004c3e081b08327068c02381e5031e194c1f380170052006487e862d0fce069c30481950df20704ab38dad0ef61de42398192834f1f9c18387630c2e1c64195832705ce0a8461841a3869e063a0c9c2e905ea0f4a0c7c0450052573c56b414f829e46640228ad8829f022402f823c8233025c13e9769163261d2078c14f0dcd01e600e946e805b092c6518079174a003465a80f1196215540148b3d0412624401593b70a36239c492802d197a5104a5f834f06de30ec3708c4a805b328c03c8ba5001a32d40788cb10aaa00a459e8209312200ac9db88e91036239448d821d0f121b74c2383bd1cd20eac99b8c3b18b2325c1ba843d272a00b2078c029167a01e45d2800d196a0824106801d194606840788cbd0ad61f5c08881c70b0e029c647839b11ca22a408c8c6d312200ac28d879926ba0eac067843b18b21c74c49411980f22e9400e820d01e20edc65e40f1834216240e5407980f231641d283ad023230ea03cc1a3187601e40c781b880f3064c0158ca3034630ec37180f1195600a459e8201196a08742b683b100f231b41aa8c4b2cc60efc65e41a381e232ac0c9802b0e1a328c2888029167a08040d781d1197a15e436e81a7196a4edc82893ef11ce32c431688cb034611bc625893f3126547c2ce84790816027463f41a783a232f40c781a2832762440d34119997a52fc1cf8c6c81e303c40c78c6d02320ee465e4119823203c60148b3d0402328c65a856d078232f40d98c3b032603c4015821d276e1b8c1d888e718da24943f682172cc60f74625834f2d0503c60d98c3b0a4e1c5c0dc821701e106e61d88c6c83670f0465e94bf034f0ed463641a3877231b20c9ccb51946146463f418f87765b3c61d4175990e0d8c716416b8a36381a04ecf13052a1df2029c60900a60e3c04e414f85c60e343c0414b8f4653820a2c01d3139050e00e8029029504f60c795d4825300740b98167008e00a42d380c2813b1d44550809c824b106420d85df11a50466292979681e302041bd838881cf064c55d40db81b600742a980db01e2) (ReplayFast.packedGroup 6 0x14c5a58ceb19861c3c06a823b00ba1cdc491892d27e6213414f828704d501761b7837500a633ac15c8cc304760dec039870f00522d2c01787f7042e0d3c3d487d30fba24bc05e8d271a42215c0a681532df200344238d1d29ee1424064826b0a725cda029c37b06ea01cc01786d3002a0ae41b7834f0052014c02e873b0a3a2d4202ec36f00520dd45a482b9168608ec1bd80730e1e00bc3fb8217069e248c49693f310d22134792958d066209b45a78b5303ba01bc34a829f041e09c4284828e80a701cc369807700a60184136884912521cdc387805c80c3014c03986d3047201ac660869b022e0182035c07701aa08ec02e892b103a1c245d9800d087e33ca02ec0292b8a1cdc39d8cf10e16142c0b197a71abd014e03986d300521f4c3ee80530472018411d8cf719e65be400685af09d6623467680c900ba2eca030c029199a3324b7c800d0b5e0bf4c468cc501922eac02ed4e507e6415a029c7a900ee09b4422884927e624a4497873b0a3a0bf201dc2b906ea0dbc1bd82170052356c71c838d2e02083cc32402f80ba05c40c2805300c20dd41b7837b042e0d3c03582b90fee02a42a294011f0200bc29c803b30ae2af2035c2b9042e00a403994011d4214e40639857157a13240cc405d80a601841ba82b90fee0dbc1bd8217005227ac035816d2726038402e406b93d65454adf89ef301e072435789fa80c30054014800d00c2030c51280930306502a030c71f00d600341ba801505720dbc1bd802900c250044fd986504e22cc460f8b91186602b410080d50dd25592035c2b906f6085cc2b9401310a05c429c406185721fdc10b80a901e20184c2b8e8728020e2c0914061842e0ae43fb80a90a8a2af405483bb277200340148b9911da5be42018b9f153228f4616405da8023e0473d8281020e615c0e480730e5a392200ac37b00a60ae400a87f700ba500402fce7b0d65017600a98570795014e1bd87f705720364b44973b163900be3fb80a91f0e03c2005c01d00320444166819b00d90016414800500823c5402984d70016454414a925e8017002c414800509c2010478a805324a604c408684cd00ba20f4095849100be00bc24896450d92139492798d100820fc470680610486061412c845126e24732030c3f11c1a4554894914b2292455c230842507d64ed202fc491021a017c361964531ce01ac279806122a6498c9b88185021d018629d853d0302061439582b30732174c242405f892200be92c914f26e2061491c400b9052001427080411e2a014c9298131021a002c26684d700ba20f4409807b005e49547fa805f26de49646c0914e80bf3fd48e3966f24b21d44071402f902620f402088291e2a017400284d7099a04c4005810d00a61384929807b0d86639cc68853b00fe1b24017845500c25cbc14a8b62805f20a40028041026204342708f1500a6494cb22883d09ae1b0c409805d099a01ecc6898e70a7601fc095802f0eaa1d341f79397055e2c7a017c6c331a2639c29d807f0d925914279808100be01ac29e802f0e062a840468a7114e61c72046d87b0afe2fcc5f78bf514e2553c5e58d7b0b1e5aa2017c589005e1bf45dc402f8f2e07c4382859f00360c74017862306d20b22040c101042901fe7fb915104863604130825724ba4a1c8e486090c3e1d4c9ef8705049e19aa03dd25b1ff2495c361964531ce1b242799245084e454c6c0889724c6472c10a86090ea251ec3bc859e80a701044148131021a002c00284cd00ba20f4409812b011a02ac07f8053010203bc2e8807b00fe1b14b2298e709e61de407c871502031d44304859f28f501fe1218fc5234a01fc3648ba081df1b14266812b042a03bc03d87150d920182077c3171e0d020602980ff015602340208829026204340058005099a017441e8813010218247ed824300c21b248d24081808220a4098810d011a03fc095883d000a017426680ab00a60bec03d86c90016204c040845500c1020622a871480f70fc481890bb078e0984121405381fe02343628041105204c4086807b2c8a639c279853b01de020402982150c12167a040c813107a20a402e8005099a0104098800b021a023405580ff00f6020407783350d922b0403040ef902620f4414805d000a133402081310016043404680ab01fe01ec04098e72c8a135c43b8867069e0c5c78396010f1216dc2c0837f07860f245e14081b1ce14ec36483f11ab635b4040810925320182040c2a70c4609341f783f680c30fc412196dd00c101ee07f80ab011a01044148131021a002c00284cd00ba20f44098873100e04ac0808d5b2f0e020403d824f052a070a03dc80b0d8a01047e091612306109c464807b234e03bc02982150ea2510c06682b912e902061f881092532090c040806082030fc419481010212048409b824282433f048988f85234d0426029860905f6001a080c3290d8a0d0419a81091f824584080807f06ce10cc39380e3234d04061338101234d0426121810920024dc408090328213360413092950203014c10a8795082103fe055808d008220a4098810d000a133426b883d02560fc407f83cd2346090c1308257250e17448fc40ff81560234020882902620434007800500ba20f4c73852d09ae04ac07f98d1020246447e183f1235e17fc23098611142221cb5989128203090c0798317024e)))) (q (q (ReplayFast.packedGroup 6 0x4b4430c85e30ea2615c2ef840503ce18246d680e501d20b340a0992880ff4b443a88aa10ea2023432992d10ea218642f198570bbe101430d86b104fe1984a7c808725a218642f1875130ae177c202861b03ce43e403f8e7f31cd023696885e30bbe1d44c2b81e70c12194c40a827f0a19021e968861f011901ee3ed86aa807703cc1348017aa7e113c00b8454802301ec30f803b00320044a728691010d00ee01d807b003222c403186af017d018e2538236807700ec03d87e900023a1ca44860b00c6129c25780c912a20fd43d0858b08fa12e444c90f90269018e03d8bb530ae24d4a00403b80f6187c01d985729ca018c262893526fa50043ae87a080f7024c00a807b0002024c0c282370d5e006422998570fd20afc0ae809b016612bc064976b0156254435f852b019e13dc13c80bc819f3d4cb47837d0206303416396c28167000411b807b0d5e006422998570126026c2628057181a02f420b852a8157006422998570fd2182402982db03ce058413f84812a7a277a04dd4d72b620322049c23700f6000404993930922026a049c4b3046d01ee3578237015612cc05987a1002a1fa407381f10ef2190405980ab01263a1cc2b8237133a04d430e807b31125f0a03dd43100f6518c68f80ce81cf02cc1fa407d86d201f2067c8c7064902f630e8001057e107417240b3815608dc04998570032014c30e983d026902ae11b87e90126615c00080192726576c02297f90156182402982db02c209fc4ef8481274d02ae000939301370f143d040938126021c11a40938c922782046c22d311a001a043c019116207f203fd88d02fa4f8c0d8407ba8360d32008c01129c9004e03d8013011901ee03d8e5a8027004c03f8c0a80f7004c1e08c0a8027023403d8e5b003a004c04389670756369a03dce030052535c0238e531cb2147c0498dd500f6004a049ce5907920d7c0e88d44811b02046ea4087801a394c03d8e5b0fae021c2a98029170600640538b2d0eba033c9884087803a021c6ea801304be01ec6d383ab1cb5021e00e820d1aaa0e746d340818052257a03dc59100f501fea5f83bb1a8901ee106801d03a235546d383a31a8901c62b7936880db1f5c2b791e8802700b400980291706535c72992b331220dbc72c8d830d36380a009c0131a8a0ef472d4013a97e396c00983ab1b4e00744b34013805225e40438e5b307e396401680130756369c23783751b060d6c8b44013805225940438e5b002601b40068e5280db60fc72c87d3005a00a45c1856f26d2098412b826506ea26bc8ed86c1254901ae00e853080d313c40924061803a026a005c00b057d017600a82be80a71ac408e40478e2600ee01d81c1046900ee0e086a2804b056c0a24013990e37bc009800116fe01dc01d834f004a3714a0e8e2905720bf4167881b11d2205c9f9820901aa1224716848d00d238946bf85130476563c3d4892e802700ec1a78def190e38ac31c80471c5200a45bf82c300ee08240738e232a7a102c44e92431c5a142c03480f31016004c3dc40479bde321c7158639004a3714014800d16fe01c406480b300ee0804ac18087297e34ac117905b00263e4201dc0251b8a37bc643802916fe01dc01d801506ea0dbc1bd8d2b1afe38b46b9822f0d3609bc714884b001a207405980f48077321c6f7802916fe01dc01d8e2b0c724a2c0098ffe8077321c6f7802916fe01dc0128dc50572507417e8e2901aa08242448e2d091a01a401d4025804a37bc0298e2d2ab20ed40238e2880a700941ea82bf00520b2434b8c871bde2dfc03b8e77027638a41e482a5076a144c067807103de3892012cc87004a05d201dce2502ca35fa012c35700d235fa00ac00b003a085c01481690ac65004005801d042e05a41ba801505720dbc20f86a90bca199c9ad839503da125a005c2b90fee0dd41b78217005e002c316802500ba00ec35996e30d225d14bac403b804a002c15c821700a6062401d84ee80a70094005862d002a0dec014816d2f4e014c19984ee80a71b7c283403b8c5a0dec10b815b02da0cec406828f086a179a012c00b005e005415c87f706de085c0c281712a7e18b43528e0d0d661a445f58539160a06dc147880d15c6102431f400b805e0dd400a82b90fee0dbc1bd821700a600ec117802500c206140b8953f00165b6a012c053005e0dd41b78217004a018617a805d8052356c71c80e12a290096029803b045e00bc1ba801505721fdc1b7837b042e00a40c281712a7e002c5899179217a356c9dc8545077a00948d38abd018613340668e06801700a400c985728861abc39a94e505b6187429c94010b4e002c061403b807600bc1b7837b069e01740158c430e1e00a459a82b918461b4c10b8c7d04121f7439b892b11d62074030850b301e56fc037935e80c300ac63e87dd0052563c59a405d80c200ee017803b00ba142c035406186f6014c0178375002a0ae41b78217005201840358d5b2bf21b140aa80e103123c1ca7b877b024501ae02982b906f6085c5898f2730ae05c429c80d880c300a42858cad02b656fc07097a71ab6451ca728b1280bb1fdca4b4053805e1b4c15c837506de0dec1a7802900e6014c6178b311856307c38780d52f3230e402e892b09a61cea02ec029166200345c88201015a207407b405386f60dd4039802f0da60ae41b7834f0052) (q (ReplayFast.packedGroup 6 0x10c04d862d0002578c63c800914c2341c4b191f48067012494680430016026c2fd80010d4a0024884803f006640acaf18c79265e01948fa4033846e010c0049109006600f2024c237008601240049109007a061481580338bf601a401991f4809300f40c2902b0bf6000402491f5017a01ac8844049807a010c04d81852056007c0339108807b08dc990803d0086002c31686df00964a3403a802b090e012406c40758c5a1b7c005932101365b8c00c87270e5a4cbc306961130ce01d40478871066e0a44282980e80eb026cb08932730ce183400580010032583405283e3015e2cb40a2403da642010c005809b0c5a1b7c3838d5f00964a3401e802b0e5a4cbcb08986707d100f636f87071abe5b8c24387ef02760de43af80c500922a2c0bc82f50726624401e404b8c5a0d3c3998f770055010e021804b069e08dc1f88075048e001a021d28d0086033c0514043846e010c2fd862d0d4a4c84217807523ea1b949998901111e0fec26b80da80eb08dc25386a5205601d450292f081b7018488440cfa51a467c00d80db00ea033a06dc433030a40aa067d1f5046e1a9457a845d0c42018481580bd2211028e8cf92f100964a343528185140a40aa025d2f10c260fc48cf82370c5a0274021801b00021a94131819d142e442422e804b2c8e036203ad87d01b1007e00d919f003e4cbc55f8236803f01bc316801f0d4a27c441b88ff2c964bc403a8443263101a6037862d003e5b2c219844301364c648c68abf264e0944997403380de18b400f80330d4a185405e96cb0866026c8c68abf264e4cbc189825101464c64393806909e21f2a05ec06f0c5a007c01986a50c7d02ce748862930ee02ca00dc5fb0035011e3f78af88047008c1da8bf0804700a401180471b320e8470f40b39af60d741a780d902b2000412793d904f61c8436f9857089a0a0c9c98006815701bc2858348814b036c08d40a38bf62382050c9ad051901d626783a680ab309460a40398c6a18e40154009813658d4b0b80090942020a004c09b0016585c250823700aa036401c95df2656467cb1a83052bba1754004802100ea40ac14e8adb23e9015601c96350f4257742ea85d32bbe0a5406c8009295a025c014859b2d4e14046414039ac6a00e402a4009820a0022035c0d900f208da027c0d92c8e08da01cc0a100725f4c0354039809e529401c40838f1e094a01cd6351b8e28ac0508083007201ae8cc8295264100e6b1a84930e2e1d7c3f980a300720de403540a3869e31946538ca10f1e2512050c5c101071284b0b4055abbe1d9402a401b8bea467a005c00b0036026a00ac0152d75006e00d806780c208da024c09700cd006eaef804f01462b02005c09b0142012424c809b0016028404195db017a46743839181216a1ee48978185233202cc8a6898d232e02941bc832506ea1834361960d0036023c12540a5abb61ee48ce8707230206148cc912f229a26348cb80ab090e0292059c0bd030a466438380832bb6460485a80cf233a1c1c8c08185233210a485a815f01661c9c1b993b9232e261c26185208167467405980ab00e6183436291970c6e006c38084e7011e353a067d5db233a10a41bc8317234213643968e048107576c2ed87b90bb601244fa82f50c1a1b1400d82ed02fe033c2719787010626a2067c11f0552036205fc7a32ab502f60148c792bb60a5437240a389321ee2050c00b01360284c1e82368143567c017c2a701b1007ea7e932a8017026c00580d9003e0284acf82bf0862004401740a1803e037415f83d907b6028419d81be80cf39f415f80a307b607c200fd76f1582209ca2180110c16007c033832706465224842871906e1028619a83d907b61512005c09b2bb6028405e800b086102f609e87b88143576c05e80bf030a028486140bdabb6142c05f80a11c8e02f418c80c5b0ea12a446140bd857e142c383940b06ea057c05e830d13dd02feaed85db0f7102f6aed919d1a8602ce8d089f52be902ae03982910e5a4682050c3352ba9017e3fb805e81374b1c14a91708127027459a408d8f4e5382043c52d088901fe0148cfb0285014e01480e08077071418e402181b25a2411b40118052004400b8609046e00840c683cf008a129c07084a313c2236c10b82c90d6200ec11580df0d3100ee35885850032004430487410c8e0c8418e8240804300a401087130ca6008611b804b2c6a00a400c80110c121ac4357802130ae1944233822b02c2187406280e127260b6c13f81ad0901008600e81fd00765a7c0b3817300b600840f4403b807600463a980110052192c5e895448023004400c8052802301fc1b5831b002a1d4c00b8011041a0b4415f80e3014100463f4807f00220dac00a802900321d4c1a780170c121b4c31698570ca2038c0b0861d04fe16fc3bd88c50322236404d808d0126075c5b481df16ed01fe3a9860923d6182400a875306fa056454640538ea618245508ebd00a6193203dc68500f5005e00b807f0ea208ac071848109160264043409b9b82366c1cf8bf281271cec781892b1b7636f45ec88eb1d3102364c4873b125a220c0468f0304062ca2046cbdf1b79021e248807f0ea2182432989e108ce005405582be80ff1d44565807f25a218642f1875130ae177c202801d039e021c9f292d10c36079c3a88aa129ae2acc18490f8810f) (ReplayFast.packedGroup 6 0x12cb678e1a809702f4710816b009600047108209015619a403340ab80960004710903f11de220c1a78c830c6e0d84c608bad1a4e370c36980ab02065e745fa40ab8aa6012c1ba82c5003a073c010842b014e02aa081c04b015a040c70a81af00021f842d1931111ce096c50783bb03ba21acc4a8d27059611bc6be98911c42433c1ad8c82820706bc00087e1009616c42ad954d11ca23a4415881b015a4f74a308a0f077604ac0378d273122085c1ba97e2807300e40164101a882036a011c571046d0006000802280ff000403f40138002004a016c0010059029600080a481ff00041c140f980020862046c001011903de0008e6881e300040d540ef800238da074c0011ff9039e0008d3a808f000402340e580023562071c0011ac10386000843080fb1d2403e408f815e13ba03cc25d0055019ec5e96e50f5a0d42028c0d726210066028973900ce00640a44067b122014451587770eea01e412540198032023a028d89100ce1f9c07081fd00a1038637886f7039a0522033c14900ce5b8a038c7d700e1037e00e827681bb0c4c1fe40db8002092a067c21b14390336c48852a819335241e08bbe818f37dc0588044818b4f2c0ed93108187000412598910ca502f600081488133083404c40a18002194c9964081835e0202014c2a9018e1d74050401f8052007a004c029001102de014846c803700a400d40938052024a059c029142102be0148400814b00a409f40198032114a051c0290199026601484bc811b00a4085408180525daa03cc01905ed01d601484ae80db00a42b1406b80522592034c0292bf5019e00c88b080cb006437a406380522d4202fc02916b501760148b4a80b300a45aa405780522cc2027c0291645012e0148b7c809300a459a404780522d5a022c02916f5010e0148b4c808300a4592403580522d02017c0010ca5009e058806c8047009c0119891004d008e0118dbe804f00bc70e803517e2009c0208d23297e387c1d68d9908de010a020ce1d004e0d840164027804e0104a208e1e8083009ca0e8e1d002600d45f88e17040a3e5c1df83ad2d521c2c6918d9912d235e201ace1d004e004c014800d003a08345bc8e172fc6082428d8041008a4acc01a8e1f2d5235e2022ce17079236fa020ce1d0082010e6bc835b00590106013801d041a0034bf18035801a009c106801d02b2062c0318a50804f009c1ba802f810236fa013c02717e2348c1a78013005200345bc8e170412092cc48836f1c3a35e4371851b2d521c3c70f8c190fda24ac9ed88eb11ae3842013c3bb1a45008600e9466803f54e406687a0801f04140464009801e022c9d280c2800f0f6c1ba836f13c50006004803d046e60f4003800100d600bc01a8237002227d406c80970d621abc0fd86a50136008415c82a900820a0c5da8043052a46847df90b50f1a1384022801f00b2173c35c8027232e3bf41a94045ad1e5acc22388f1143e01dc51040438136467c99793e12212286c1fc8057143d010606c8007030e615a010c237000e036400c80210232615a017c0d9046e001c00095db0c42052c02e8045012e006415487a5142a06f4a7a401f8086466a003c02f001208dc06c803d012e39f41c0800100321ac415f81f5093a007c000800728d626740888400805f08dc00480d9005e00f69958037852a4672017c2a700021104413401f808a051c0b789f68013002414a801e803700640d295092bf5002611b8009216a03640008078801318b401b803d231a026c004845d003600bc7df401b80021e8c0a581bd01b2017c0fa87a48013000401e862112ca002407d80d8801318b47df8037231a026c020800900361a94897959f0c7d00f601b803d231a026a01ec04722be002400d86a500921174bc4888911fe129c01e4049808a000402740478c5a457c560804b0136011c024845d06a61fdc37f404ba31a00da024c62d15823efc3528009025600d400d915f0c7e44bcb71800107e2011c22e83530192026460489a72a861fa41ac40478c5a3efc3528009025600d400d863f225e285c0599180807b18b403240378012011c04d8037007a465c00d915f0606479a01bc03d232e0024023809b0036007c1708001005e3efc0a581af06ed00be31686a5006e44bc02486b30fee00bc15f40498d261a5c05b403da33600f402485d500961a5c0104065a25e1ebc999404b808e026c020801f05c200248cd84dd00360fec4458907007a01242ea89d90c5a1acc3fb8009003e006c00086a50cfa0fb432d865d231e44f415f81f50132269cacf87b929c20af43d240498d8618b40e6808f30ea5832023d19b157e00f6004801f0036000435291a10f16010c04d836d231e196c232803d0cfa465c16e890280874684095804113ea116a01ec78b0cb6119426d867d0016241447f964b266617248c0912f0e5a110c8cc4009803e18b400d96e300021a9401e80431f7e5b6c219843506da00248cc918f216a0cfc8c68abf0cb611748cd91a10f1619f448188bb025a465c278961d0bae29d2021c247007b007c31686df2dc6000404e850123020db40378429323a46640c295332bc64634046915f008e46848cd93ad2b3a1e2c3978e45171e39c4ac284212ccd007e8cf803d003e442411b8033803a05da00fc049205600cc01e8043013617ec00f80bd23e901260198049251a))) (q (ReplayFast.packedGroup 6 0xcc0708007001e08440cf825f0016003435080eb2a7a4e54c36875d056e1da427c80cc801b004c007825f0016001c04c819f042200d4006806b0012029c06c804301f61d1cacf809d012600b407b8c7529d231f2005c0070422002406080b9001611f49ca80cd00ca00a406c400f8032005c003800f006a567c560836f101500662b8801929e6001c0078035002600249ca847d2b5e032c2b08c0e806b62440174019802e102c00980a7003200b401a8ba9009e2e743ea86771d2500d601f83c1006900fe01682011d020f0464d4019800e005c0348629288a003cacf4017800e003c0098009014e54f400b81050156000405983c1077a2f9c00194e92d9e2fba00bc01701d23bda00bc025002e0272003c007033e07840f5806d012a556ca174007800e006451487b101be0e5a00cc00701e6022410b916b072d001e02080bf00ea0dd410b836f00c2000c00c80a90d9a39f4003401986ea00fc00c404385520382020c375007e004c001801d0e0627d201fc37b0fe628a407980692d3d009e38180259a0e0c9c00140198e06004e3bd87ed0f36006400994408033028ca9c40138ef601843f6879b00ea52fc1b780031ab60bd2005c19f003a084a001c0030036036c01c87030026006400580e32e1a00bc077932c8017000c00d80db00721c0c0398637004a002c1f880030036036c01c95af0e06087c3fc98f7015600bc26581f901390066617802d0026000c00d80db00721c0c039863500320096b8680a08027000c00d80db00721c0c03980131a92346c31a802f265a1e3499540198006006c61f400381b60384001802d007e011c00c80e701ae6244039843f000100660898003005a011c01f800130822272001c003003201cc01f8043004a012c28580590692010c01f804b0a16009c001802500b2033c069801900e6013402086790ce658e402b4059803201cc02c804d841218dc0264059815a2e4202bc04b046e002404d404b804a010c0208003003201cc01386790ce600fc02589e90692033c03780d313d6023c02b96390135015e104863701e60d3c033404b800600fc00c805700e5009602080270cf2346400e804300060064039803f0176164407e86d328ca55bc025850b13de009412385068097006403980ef1759010e02e804180060064039803f00b2010c02082050096027a021c0270cf201640218003003201cc31a80bb0b2255bc00e8011039e517c55a80db0fda0c3a02cc03f00060064039851f0c6a0824026c06700970d3c0804003804e000c01f80ff0532012c28c8d488097017c74788e91036040c07a4027804e154c01f804b00321e84369804d01de01743698073007e2eb402bc51b0c89013600c80730c6a147c353890f122a2494475873b2dca0d3c0ff945301b5012e001803f00be02ac05e80730c6a147c36b4027800600fc01398c3009600640558639187d012e01f802701de630a013c003007e017c00c8073009a00fc001805f003201ccbe6863700ad000e01f87e10cee012c02c820901b6018ca5e97bf3186015447288e92abe0eac34186810bee214c454891100b602c4038802726ba11dc068800307ca10cc03b829b133e1b744d04077844a09d4428884f111e23cc36c83fa80b7016c61840638f122b5202cc0db007e012c021806331220162031c6772e3223a448880db00b6015a025c03f07821e24025804100ba01dc03d851900c501ee33b97cd0c6a044c06d40778aa6045405b404b809619dc06d83ab007e0074c4880770aa61564088825f0342340a03bc073007e082402a98c32e1a04ca025c03f00962f1c03b807b0ad6032203dcbc70fc20824a5e87bd2abe1a145d594f3177901de0258bc70cee00fc1048bc12b3223a455389111722016e5688112809700fc05683c100b6355c2ad94610206012a02dc05b007e0f0405687e108960ea46848d890d5a62542a993b928c20314553806f025600c202dc03f078202b43f08d3f01ae4c442b68d4880b301cc026c51b00c5009601282f8807f036c01f8cc93122016a01fc04d1aba00fc1a780e500b21a1c06a93a9075634f44858d0517864fcc514819f282e1ec4aab405b809a357401f834f1872126c10b815907ba1ecc9ec82ad0756341447883c11785013601f834f288100fe026803f1a42039461c863901b6005402d9041052a3f1a02dc0db002a34840728c390c7201641bd816d1c9201cc053969f048e02fc25380f500b623c440e80a5122a01ec69c403f80b200fc690404d817a348407280730c6a030c945403f80ee30e201cc5292815008e31d8038803756c4a6b802280132afc004932f052a4682004c0332a6611fc004919b052a4c9a004c009216a0a54884400987e2002ca99847b08ba11fc02684df003612c418989f1106a20e44508909010260f400493072656020c043400989be004c01f831313e220eca13800911be20d4450828b0f16037433686b5011606bc30880750bc24882045c4e9165e15f2040c251052a4c6200dc4df2a6611ec22e919f231e1e2c32d801b232e04b429788bd114a2374224857d0116020200dd533233e11ec23f804d062203643d08495012e332c192801b2fed021e0098f610b961bb44c287db0e52173c35b925101da5fdc3428086820b02ac33b80008207105402f40ab81b602ac693804b1c3600341dd8bf48157) (q (ReplayFast.packedGroup 4 0xac007828f052a0a642a580af2db5004601580150022004c002959e802300541ba805306de0074001801105c60bd200ac02b005e00143dc40118016259a004c0090022036c01c801b020a001401780788023002400d80ab01b60dd40084013802a036a004c0bd001100461de8002801f0014b9780151fbd0026702800f001238640228001297a23a4488802f002200dc35340118c5a3864002802b2b3e0114000806f00fe5184053808d01fa031a007ce19008a08245648ac50002001408280ab090615acc6187bd00aa0edc1d5862d0d061a042fb86d91b82366c61e800b12ce09740bc972e801338642a985550ada384c5f987792832007c0cb4005846e001406d8375000a0384156801301b60f641ed82af0b0a0024030800d85ea000a004c3170109001606d800b0956004c06d800d002e1b1425380110012383400583d515c62c842f9800f08ba20345828913112221cc00c82ed000a06bc03a82eb06520e441b2401980165804afc807531363a2a00bc31d05e6000a007c0db0026129c2b88211001a002c4de80210062003c05a803a8013036c00b80090855005e009860d01b60f6c07082af0b0a6244b15401381b60384006800b055e0ab401283db07b2072403e8002801f4acc0068e73004d0036030801d02ee04a4079400b800e) (ReplayFast.packedGroup 3 0x38400080030e4e00bc004803c8003036c0058001283a51040018727005e041407c932a8003036c1a7800b0092000c393802f00021f6c01e80d9046e0aa400280a7000e025c606940b286e199c07c8c7d0122506463a855300a1002e0018727005e000431b803c80131c9c011400580120aa40018727000a036c10b800b06de63ec4dc959b2fc9002e06d82a90016060c1ba817d03c60032005c0db0552085c56b80330016005c05a802480130aa40bd872b03d607840c28005002e07cc1a587b307ba036a001c0bd01b60054009801100120dd405f80031c920eec0784009802200540098009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38060 : (runProg 6 (evenMask 217) (s38060,get4 s38060 0) p38060).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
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
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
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
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h30 h40 h76 h82 h84 h86 h88 h94 h100 h104 h106 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38060 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3320,Z6823,(R u1 Z3 1)⟩,⟨(R u15 Z760 15),(R Z4343 u106 106),Z7392,(R u15 Z760 15)⟩,⟨(R (R Z1759 u100 100) u106 106),Z5162,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u49 Z2548 49),(R (R Z5770 u100 100) u106 106),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3618,Z6997,(R Z166 u12 12)⟩,⟨(R Z1072 u86 86),Z4510,Z7663,(R Z1072 u86 86)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z5275 u84 84) u100 100),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u63 Z2808 63),Z5980,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u88 Z385 88),Z3799,(R (R Z7152 u40 40) u104 104),(R u88 Z385 88)⟩,⟨(R u30 Z1299 30),Z4684,(R (R Z7798 u40 40) u104 104),(R u30 Z1299 30)⟩,⟨Z2236,Z5526,Z2236,Z2236⟩,⟨Z3013,(R Z6344 u118 118),Z3013,Z3013⟩⟩,⟨⟨(R u76 Z609 76),Z4132,(R (R (R Z7258 u40 40) u82 82) u104 104),(R u76 Z609 76)⟩,⟨(R u30 Z1452 30),(R Z4884 u106 106),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2377,Z5623,Z2377,Z2377⟩,⟨(R u127 Z3164 127),Z6686,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3412,(R Z6861 u118 118),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4388,(R (R Z7461 u40 40) u104 104),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,(R Z5211 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2632 113),(R Z5788 u100 100),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3661,Z7023,(R u65 Z238 65)⟩,⟨(R Z1151 u24 24),Z4540,Z7682,(R Z1151 u24 24)⟩,⟨Z2029,(R (R Z5294 u84 84) u106 106),Z2029,Z2029⟩,⟨(R u127 Z2852 127),Z6052,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3854,Z7169,(R u65 Z447 65)⟩,⟨(R Z1337 u94 94),Z4732,(R (R (R Z7825 u40 40) u104 104) u118 118),(R Z1337 u94 94)⟩,⟨(R Z2266 u12 12),(R Z5547 u100 100),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3062 127),Z6472,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4162 u106 106),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u79 Z648 79)⟩,⟨(R u30 Z1504 30),(R Z5068 u84 84),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5679,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6729 u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R Z6881 u118 118),(R u1 Z44 1)⟩,⟨Z940,(R Z4432 u100 100),Z7577,Z940⟩,⟨Z1885,(R Z5236 u84 84),Z1885,Z1885⟩,⟨Z2671,Z5816,Z2671,Z2671⟩⟩,⟨⟨Z291,Z3704,(R Z7052 u82 82),Z291⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4576 u100 100),(R (R Z7749 u40 40) u104 104),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2139,Z5418,Z2139,Z2139⟩,⟨(R u113 Z2943 113),Z6124,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z491,Z3883,(R Z7198 u82 82),Z491⟩,⟨Z1382,(R Z4783 u84 84),(R Z7842 u118 118),Z1382⟩,⟨Z2330,(R Z5567 u106 106),Z2330,Z2330⟩,⟨Z3099,Z6566,Z3099,Z3099⟩⟩,⟨⟨Z710,(R Z4208 u84 84),(R Z7305 u118 118),Z710⟩,⟨(R u30 (R u22 Z1520 22) 30),Z5110,(R u30 (R u22 Z1520 22) 30),(R u30 (R u22 Z1520 22) 30)⟩,⟨(R Z2502 u104 104),(R Z5715 u100 100),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3256 127),(R Z6758 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3555,Z6920,(R u65 Z118 65)⟩,⟨Z984,(R Z4476 u100 100),Z7626,Z984⟩,⟨Z1930,(R Z5259 u84 84),Z1930,Z1930⟩,⟨(R u113 Z2738 113),Z5858,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3756,Z7115,(R u79 Z335 79)⟩,⟨Z1268,Z4620,(R Z7766 u118 118),Z1268⟩,⟨Z2156,(R Z5490 u106 106),Z2156,Z2156⟩,⟨Z2979,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z555 79),(R Z4012 u100 100),(R Z7232 u82 82),(R u79 Z555 79)⟩,⟨Z1409,Z4838,Z1409,Z1409⟩,⟨Z2355,Z5585,Z2355,Z2355⟩,⟨Z3119,(R (R (R Z6645 u40 40) u104 104) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z742 79),(R Z4242 u84 84),(R (R Z7355 u40 40) u104 104),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5146,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),Z5746,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3272 63),Z6778,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3335,(R Z6827 u118 118),(R u1 Z7 1)⟩,⟨(R u15 Z767 15),Z4356,Z7422,(R u15 Z767 15)⟩,⟨(R Z1763 u106 106),(R Z5174 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2569 113),(R Z5774 u100 100),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3633,(R (R Z7002 u40 40) u104 104),(R (R Z190 u84 84) u100 100)⟩,⟨(R u22 Z1082 22),Z4518,(R (R Z7669 u40 40) u104 104),(R u22 Z1082 22)⟩,⟨(R Z1975 u118 118),(R Z5279 u84 84),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u63 Z2820 63),Z5992,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u88 Z396 88),Z3823,(R (R (R Z7156 u40 40) u104 104) u118 118),(R u88 Z396 88)⟩,⟨Z1303,Z4698,(R (R Z7802 u40 40) u104 104),Z1303⟩,⟨Z2241,Z5531,Z2241,Z2241⟩,⟨(R Z3017 u106 106),Z6412,(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u76 Z613 76),Z4140,(R Z7262 u82 82),(R u76 Z613 76)⟩,⟨Z1490,Z4897,Z1490,Z1490⟩,⟨Z2384,Z5648,Z2384,Z2384⟩,⟨Z3177,Z6706,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3420,(R (R Z6866 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4401,(R (R (R Z7472 u40 40) u104 104) u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1826,(R Z5220 u84 84),Z1826,Z1826⟩,⟨(R u113 Z2636 113),(R Z5798 u106 106),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z256,Z3672,(R Z7032 u118 118),Z256⟩,⟨(R u88 Z1158 88),Z4550,(R Z7687 u118 118),(R u88 Z1158 88)⟩,⟨Z2087,(R Z5299 u84 84),Z2087,Z2087⟩,⟨(R (R Z2883 u24 24) u40 40),Z6064,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z455,Z3862,(R Z7175 u82 82),Z455⟩,⟨Z1341,(R Z4758 u100 100),(R (R Z7829 u40 40) u104 104),Z1341⟩,⟨(R u76 Z2287 76),Z5551,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3073,(R Z6488 u118 118),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z659 79),Z4176,(R Z7282 u82 82),(R u79 Z659 79)⟩,⟨(R u30 (R u22 Z1508 22) 30),(R Z5072 u84 84),(R u30 (R u22 Z1508 22) 30),(R u30 (R u22 Z1508 22) 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5691 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3234 63),(R (R Z6741 u40 40) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3512,(R Z6902 u82 82),(R u65 Z65 65)⟩,⟨Z962,(R Z4444 u106 106),Z7604,Z962⟩,⟨Z1896,(R Z5243 u84 84),Z1896,Z1896⟩,⟨Z2684,(R Z5839 u106 106),Z2684,Z2684⟩⟩,⟨⟨(R Z297 u86 86),Z3718,Z7067,(R Z297 u86 86)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4583 u100 100),(R (R Z7753 u40 40) u104 104),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2143,Z5427,Z2143,Z2143⟩,⟨(R u113 Z2953 113),(R (R Z6144 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z502,Z3980,(R Z7218 u82 82),Z502⟩,⟨Z1390,Z4813,Z7850,Z1390⟩,⟨Z2342,(R Z5571 u106 106),Z2342,Z2342⟩,⟨Z3107,Z6580,Z3107,Z3107⟩⟩,⟨⟨Z719,(R (R Z4216 u84 84) u100 100),Z7327,Z719⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5116,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2509 49),Z5724,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R (R Z6762 u82 82) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3572,Z6937,(R u65 Z129 65)⟩,⟨(R Z991 u24 24),Z4484,Z7646,(R Z991 u24 24)⟩,⟨Z1934,(R Z5263 u84 84),Z1934,Z1934⟩,⟨(R u113 Z2745 113),Z5865,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3761,Z7131,(R u79 Z344 79)⟩,⟨Z1286,Z4636,(R (R Z7776 u40 40) u104 104),Z1286⟩,⟨Z2204,Z5510,Z2204,Z2204⟩,⟨Z2988,(R Z6220 u82 82),Z2988,Z2988⟩⟩,⟨⟨(R u76 Z594 76),(R Z4024 u106 106),(R (R Z7236 u82 82) u118 118),(R u76 Z594 76)⟩,⟨Z1421,(R Z4849 u100 100),Z1421,Z1421⟩,⟨Z2359,Z5599,Z2359,Z2359⟩,⟨Z3123,(R (R Z6649 u40 40) u104 104),Z3123,Z3123⟩⟩,⟨⟨(R u79 Z746 79),(R Z4250 u84 84),(R (R Z7363 u40 40) u104 104),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5150 u100 100) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),Z5750,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3292 127),(R (R Z6786 u40 40) u104 104),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3357,Z6842,(R u1 Z18 1)⟩,⟨(R u79 Z787 79),Z4368,(R Z7432 u118 118),(R u79 Z787 79)⟩,⟨Z1788,Z5183,Z1788,Z1788⟩,⟨Z2594,(R Z5780 u100 100),Z2594,Z2594⟩⟩,⟨⟨Z218,Z3641,Z7012,Z218⟩,⟨(R u22 Z1086 22),(R Z4526 u106 106),Z7673,(R u22 Z1086 22)⟩,⟨(R Z2001 u40 40),(R Z5283 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),(R (R Z6004 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z415 1),Z3829,Z7160,(R u1 Z415 1)⟩,⟨(R u30 Z1307 30),Z4710,Z7816,(R u30 Z1307 30)⟩,⟨Z2245,Z5536,Z2245,Z2245⟩,⟨(R u63 Z3037 63),(R Z6444 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z617 76),Z4148,(R Z7267 u82 82),(R u76 Z617 76)⟩,⟨(R Z1494 u94 94),(R Z5059 u84 84),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2394,Z5659,Z2394,Z2394⟩,⟨(R u30 Z3197 30),(R Z6714 u82 82),(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,Z6870,(R u1 Z36 1)⟩,⟨(R u22 Z876 22),Z4412,(R Z7484 u118 118),(R u22 Z876 22)⟩,⟨Z1833,(R Z5226 u84 84),Z1833,Z1833⟩,⟨Z2660,Z5803,Z2660,Z2660⟩⟩,⟨⟨(R u22 Z263 22),Z3682,(R Z7043 u82 82),(R u22 Z263 22)⟩,⟨Z1171,(R (R Z4561 u100 100) u106 106),Z7736,Z1171⟩,⟨Z2108,(R Z5304 u84 84),Z2108,Z2108⟩,⟨(R u88 Z2903 88),Z6078,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R Z480 u12 12),Z3868,(R Z7182 u82 82),(R Z480 u12 12)⟩,⟨Z1366,(R Z4770 u84 84),Z7833,Z1366⟩,⟨Z2312,Z5555,Z2312,Z2312⟩,⟨Z3087,Z6540,Z3087,Z3087⟩⟩,⟨⟨(R u30 Z688 30),Z4186,(R Z7286 u82 82),(R u30 Z688 30)⟩,⟨(R u30 Z1512 30),(R Z5095 u106 106),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨Z2454,Z5703,Z2454,Z2454⟩,⟨(R u127 Z3248 127),(R Z6748 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3524,(R Z6909 u82 82),(R Z87 u82 82)⟩,⟨(R Z967 u84 84),Z4458,(R (R (R Z7616 u40 40) u104 104) u118 118),(R Z967 u84 84)⟩,⟨Z1912,(R (R Z5248 u84 84) u100 100),Z1912,Z1912⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z5846 u106 106),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z302 15),Z3724,(R (R Z7100 u40 40) u104 104),(R u15 Z302 15)⟩,⟨Z1239,Z4592,(R Z7757 u118 118),Z1239⟩,⟨Z2147,(R Z5457 u106 106),Z2147,Z2147⟩,⟨Z2961,(R Z6184 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z525 15),Z3996,(R Z7222 u82 82),(R u15 Z525 15)⟩,⟨Z1395,(R Z4819 u106 106),Z1395,Z1395⟩,⟨Z2347,Z5576,Z2347,Z2347⟩,⟨Z3111,(R Z6624 u118 118),Z3111,Z3111⟩⟩,⟨⟨(R Z723 u94 94),(R Z4224 u84 84),Z7334,(R Z723 u94 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5127,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2524 49),(R Z5733 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,Z6767,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z147,Z3579,Z6943,Z147⟩,⟨Z1023,Z4494,(R Z7650 u118 118),Z1023⟩,⟨Z1944,(R Z5267 u84 84),Z1944,Z1944⟩,⟨(R u22 Z2762 22),Z5871,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R Z374 u24 24),Z3765,(R Z7135 u118 118),(R Z374 u24 24)⟩,⟨Z1290,(R Z4652 u106 106),(R (R (R Z7780 u40 40) u104 104) u118 118),Z1290⟩,⟨Z2217,Z5515,Z2217,Z2217⟩,⟨Z2992,(R (R Z6266 u40 40) u104 104),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z601 76),Z4036,(R (R (R Z7250 u40 40) u82 82) u104 104),(R u76 Z601 76)⟩,⟨Z1427,Z4857,Z1427,Z1427⟩,⟨Z2363,Z5606,Z2363,Z2363⟩,⟨(R u63 Z3137 63),Z6656,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4320,(R (R Z7378 u40 40) u104 104),(R u79 Z750 79)⟩,⟨Z1712,(R Z5154 u100 100),Z1712,Z1712⟩,⟨(R u113 Z2540 113),(R Z5755 u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3296 127),Z6809,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3394,Z6847,(R u65 Z22 65)⟩,⟨(R u79 (R u76 Z791 76) 79),Z4376,(R Z7451 u118 118),(R u79 (R u76 Z791 76) 79)⟩,⟨(R Z1812 u100 100),Z5189,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2621 113),(R Z5784 u100 100),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3649,(R (R Z7018 u40 40) u104 104),(R u65 Z227 65)⟩,⟨(R u30 (R u22 Z1096 22) 30),Z4536,Z7677,(R u30 (R u22 Z1096 22) 30)⟩,⟨(R Z2024 u104 104),(R Z5290 u84 84),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2846 127),(R Z6024 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z437 65),Z3842,Z7164,(R u65 Z437 65)⟩,⟨Z1324,Z4720,(R (R (R Z7821 u40 40) u104 104) u118 118),Z1324⟩,⟨Z2253,(R Z5542 u100 100),Z2253,Z2253⟩,⟨(R u127 Z3051 127),Z6460,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4154,(R (R (R Z7273 u40 40) u82 82) u104 104),(R u15 Z634 15)⟩,⟨Z1499,(R (R Z5063 u84 84) u100 100),Z1499,Z1499⟩,⟨Z2398,(R Z5669 u100 100),Z2398,Z2398⟩,⟨(R Z3224 u118 118),Z6723,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,Z6875,(R u1 Z40 1)⟩,⟨Z917,Z4420,Z7572,Z917⟩,⟨(R Z1844 u40 40),(R Z5231 u84 84),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2666,Z5811,Z2666,Z2666⟩⟩,⟨⟨Z282,Z3688,(R Z7048 u82 82),Z282⟩,⟨(R u88 Z1217 88),(R Z4568 u100 100),Z7742,(R u88 Z1217 88)⟩,⟨(R Z2134 u106 106),(R Z5309 u84 84),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2920 49),(R Z6094 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z484,Z3878,(R Z7192 u82 82),Z484⟩,⟨Z1371,(R (R Z4777 u84 84) u106 106),(R Z7838 u118 118),Z1371⟩,⟨Z2326,Z5562,Z2326,Z2326⟩,⟨Z3094,Z6548,Z3094,Z3094⟩⟩,⟨⟨Z702,(R Z4200 u84 84),(R Z7291 u82 82),Z702⟩,⟨(R u30 Z1516 30),(R Z5105 u100 100),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R Z2478 u40 40),(R Z5711 u100 100),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3252 127),(R Z6754 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3540,(R Z6913 u82 82),(R u1 Z104 1)⟩,⟨Z974,Z4468,Z7620,Z974⟩,⟨Z1922,(R Z5255 u84 84),Z1922,Z1922⟩,⟨(R u49 Z2701 49),(R Z5850 u106 106),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3738,(R (R Z7111 u40 40) u104 104),(R u15 Z320 15)⟩,⟨Z1260,Z4608,Z7762,Z1260⟩,⟨Z2152,(R (R Z5466 u100 100) u106 106),Z2152,Z2152⟩,⟨Z2971,(R Z6196 u82 82),Z2971,Z2971⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4004,(R Z7226 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1401,Z4824,Z1401,Z1401⟩,⟨Z2351,Z5581,Z2351,Z2351⟩,⟨Z3115,(R (R Z6632 u40 40) u104 104),Z3115,Z3115⟩⟩,⟨⟨(R u15 Z731 15),(R Z4234 u84 84),Z7340,(R u15 Z731 15)⟩,⟨(R u88 Z1649 88),(R Z5138 u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2528 113),(R Z5737 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3268 63),Z6774,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3613,(R Z6980 u118 118),(R Z162 u12 12)⟩,⟨Z1064,Z4502,Z7655,Z1064⟩,⟨Z1955,(R (R Z5271 u84 84) u100 100),Z1955,Z1955⟩,⟨(R u22 Z2769 22),(R Z5962 u82 82),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3773,Z7140,(R (R Z378 u24 24) u40 40)⟩,⟨(R u30 Z1295 30),(R Z4668 u106 106),(R Z7789 u118 118),(R u30 Z1295 30)⟩,⟨Z2224,Z5521,Z2224,Z2224⟩,⟨Z3004,Z6310,Z3004,Z3004⟩⟩,⟨⟨(R u76 Z605 76),Z4048,(R Z7254 u82 82),(R u76 Z605 76)⟩,⟨(R u76 Z1436 76),(R Z4865 u100 100),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2367,(R Z5614 u100 100),Z2367,Z2367⟩,⟨(R u127 Z3153 127),(R Z6668 u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4332 u100 100),Z7383,(R u79 Z754 79)⟩,⟨Z1735,(R Z5158 u106 106),Z1735,Z1735⟩,⟨(R u49 Z2544 49),(R Z5760 u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3300 127),Z6814,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3324,Z6824,(R u1 Z4 1)⟩,⟨(R u15 Z761 15),(R Z4344 u106 106),(R Z7395 u118 118),(R u15 Z761 15)⟩,⟨(R (R Z1760 u100 100) u106 106),Z5163,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u49 Z2549 49),(R (R Z5771 u100 100) u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3619,Z6998,(R Z167 u12 12)⟩,⟨(R Z1074 u86 86),Z4512,(R Z7665 u118 118),(R Z1074 u86 86)⟩,⟨(R Z1972 u104 104),(R (R Z5276 u84 84) u100 100),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u63 Z2811 63),Z5982,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z390,Z3810,(R (R Z7153 u40 40) u104 104),Z390⟩,⟨(R u30 Z1300 30),Z4688,(R (R Z7799 u40 40) u104 104),(R u30 Z1300 30)⟩,⟨Z2237,Z5527,Z2237,Z2237⟩,⟨(R Z3014 u106 106),Z6402,(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u76 Z610 76),Z4134,(R Z7259 u82 82),(R u76 Z610 76)⟩,⟨(R u30 Z1454 30),(R Z4886 u106 106),(R u30 Z1454 30),(R u30 Z1454 30)⟩,⟨Z2378,(R Z5635 u106 106),Z2378,Z2378⟩,⟨(R u127 Z3165 127),Z6688,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3413,(R (R Z6863 u40 40) u104 104),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4392,(R Z7466 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1820,(R (R Z5212 u84 84) u100 100),Z1820,Z1820⟩,⟨(R u113 Z2633 113),(R Z5789 u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3663,Z7026,(R u65 Z239 65)⟩,⟨(R Z1153 u24 24),Z4542,(R Z7683 u118 118),(R Z1153 u24 24)⟩,⟨Z2083,(R (R Z5295 u84 84) u106 106),Z2083,Z2083⟩,⟨Z2855,Z6054,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z449 65),Z3858,(R Z7170 u118 118),(R u65 Z449 65)⟩,⟨(R Z1338 u82 82),(R Z4751 u84 84),(R (R Z7826 u40 40) u104 104),(R Z1338 u82 82)⟩,⟨Z2274,(R Z5548 u100 100),Z2274,Z2274⟩,⟨(R u127 Z3063 127),Z6474,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4164 u106 106),(R Z7278 u82 82),(R u79 Z656 79)⟩,⟨(R u30 (R u22 Z1505 22) 30),(R Z5069 u84 84),(R u30 (R u22 Z1505 22) 30),(R u30 (R u22 Z1505 22) 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5688 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6731 u82 82),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R Z6884 u82 82),(R u1 Z45 1)⟩,⟨Z941,Z4436,Z7596,Z941⟩,⟨Z1887,(R (R Z5237 u84 84) u100 100),Z1887,Z1887⟩,⟨Z2672,Z5831,Z2672,Z2672⟩⟩,⟨⟨(R Z294 u86 86),Z3706,Z7058,(R Z294 u86 86)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4580 u100 100),(R (R Z7750 u40 40) u104 104),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2140,(R Z5421 u100 100),Z2140,Z2140⟩,⟨(R u113 Z2946 113),Z6130,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z496 76),Z3884,(R Z7199 u82 82),(R u76 Z496 76)⟩,⟨Z1383,Z4799,(R Z7844 u118 118),Z1383⟩,⟨Z2338,(R Z5568 u106 106),Z2338,Z2338⟩,⟨Z3100,Z6568,Z3100,Z3100⟩⟩,⟨⟨Z712,(R Z4210 u84 84),Z7320,Z712⟩,⟨(R u30 Z1523 30),Z5111,(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨Z2503,(R Z5716 u100 100),Z2503,Z2503⟩,⟨(R u127 Z3257 127),(R Z6759 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3559,Z6922,(R u65 Z126 65)⟩,⟨Z985,Z4478,Z7627,Z985⟩,⟨Z1931,(R Z5260 u84 84),Z1931,Z1931⟩,⟨(R u113 Z2739 113),Z5859,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3758,Z7117,(R u79 Z340 79)⟩,⟨Z1282,(R Z4624 u106 106),Z7767,Z1282⟩,⟨Z2159,(R Z5491 u106 106),Z2159,Z2159⟩,⟨Z2981,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z556 79),Z4016,(R Z7233 u82 82),(R u79 Z556 79)⟩,⟨Z1412,(R Z4842 u106 106),Z1412,Z1412⟩,⟨Z2356,Z5586,Z2356,Z2356⟩,⟨Z3120,(R (R (R Z6646 u40 40) u104 104) u118 118),Z3120,Z3120⟩⟩,⟨⟨(R u79 Z743 79),(R Z4244 u84 84),Z7356,(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5147,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),Z5747,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3273 63),Z6781,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3341,Z6828,(R u1 Z9 1)⟩,⟨(R u15 Z768 15),Z4360,Z7424,(R u15 Z768 15)⟩,⟨Z1765,(R Z5175 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2570 113),(R Z5775 u100 100),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z194,Z3635,(R Z7007 u118 118),Z194⟩,⟨(R u22 Z1083 22),Z4520,(R (R Z7670 u40 40) u104 104),(R u22 Z1083 22)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5280 u84 84),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u63 Z2821 63),Z5996,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z401 u104 104),Z3826,(R (R Z7157 u40 40) u104 104),(R Z401 u104 104)⟩,⟨Z1304,Z4700,Z7804,Z1304⟩,⟨Z2242,(R Z5532 u100 100),Z2242,Z2242⟩,⟨Z3018,(R (R Z6424 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z614 76),Z4142,(R (R Z7263 u82 82) u118 118),(R u76 Z614 76)⟩,⟨Z1491,Z4899,Z1491,Z1491⟩,⟨Z2388,(R Z5653 u100 100),Z2388,Z2388⟩,⟨Z3194,(R Z6710 u118 118),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3452,(R (R (R Z6867 u40 40) u104 104) u118 118),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4404,(R (R Z7473 u40 40) u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1827,(R Z5222 u84 84),Z1827,Z1827⟩,⟨Z2645,(R Z5799 u106 106),Z2645,Z2645⟩⟩,⟨⟨(R u22 Z259 22),Z3675,(R Z7034 u118 118),(R u22 Z259 22)⟩,⟨(R u88 Z1159 88),Z4552,Z7733,(R u88 Z1159 88)⟩,⟨Z2089,(R Z5300 u84 84),Z2089,Z2089⟩,⟨(R (R Z2884 u24 24) u40 40),Z6072,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z459,Z3863,(R Z7176 u82 82),Z459⟩,⟨Z1343,Z4759,(R (R (R Z7830 u40 40) u104 104) u118 118),Z1343⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5552 u106 106),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3080,Z6490,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z660 79),Z4178,(R Z7283 u82 82),(R u79 Z660 79)⟩,⟨(R u30 (R u22 Z1509 22) 30),Z5088,(R u30 (R u22 Z1509 22) 30),(R u30 (R u22 Z1509 22) 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5692 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3238 63),Z6742,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3514,(R Z6905 u82 82),(R u65 Z66 65)⟩,⟨(R Z964 u84 84),Z4448,(R (R Z7612 u40 40) u104 104),(R Z964 u84 84)⟩,⟨Z1899,(R Z5244 u84 84),Z1899,Z1899⟩,⟨(R Z2694 u100 100),(R Z5841 u106 106),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z298 u86 86),Z3719,(R (R Z7075 u40 40) u104 104),(R Z298 u86 86)⟩,⟨Z1235,(R Z4584 u100 100),Z7754,Z1235⟩,⟨Z2144,Z5429,Z2144,Z2144⟩,⟨(R u113 Z2955 113),Z6148,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z510 u106 106),(R Z3982 u84 84),(R Z7219 u82 82),(R Z510 u106 106)⟩,⟨Z1392,(R Z4816 u100 100),(R Z7851 u118 118),Z1392⟩,⟨Z2343,Z5572,Z2343,Z2343⟩,⟨Z3108,Z6600,Z3108,Z3108⟩⟩,⟨⟨(R Z720 u94 94),(R Z4218 u84 84),Z7328,(R Z720 u94 94)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5117 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2511 49),Z5728,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3261 127),(R Z6763 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3575,(R (R Z6939 u40 40) u104 104),(R u65 Z130 65)⟩,⟨(R Z992 u24 24),(R Z4486 u106 106),Z7647,(R Z992 u24 24)⟩,⟨Z1941,(R Z5264 u84 84),Z1941,Z1941⟩,⟨(R Z2750 u118 118),Z5868,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z346 79),Z3762,Z7132,(R u79 Z346 79)⟩,⟨Z1287,Z4640,(R (R Z7777 u40 40) u104 104),Z1287⟩,⟨Z2210,(R Z5511 u100 100),Z2210,Z2210⟩,⟨Z2989,(R (R Z6228 u82 82) u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z595 76),Z4028,(R Z7237 u82 82),(R u76 Z595 76)⟩,⟨(R u76 Z1423 76),Z4851,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2360,Z5600,Z2360,Z2360⟩,⟨Z3124,(R (R Z6650 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z747 79),(R Z4252 u84 84),Z7367,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5151 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z5752,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3293 127),Z6788,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,Z6843,(R u65 Z19 65)⟩,⟨(R u79 Z788 79),Z4370,Z7444,(R u79 Z788 79)⟩,⟨Z1789,Z5185,Z1789,Z1789⟩,⟨(R u49 Z2597 49),(R Z5781 u100 100),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,(R Z7014 u118 118),(R u65 Z221 65)⟩,⟨(R u30 (R u22 Z1093 22) 30),(R Z4528 u106 106),Z7674,(R u30 (R u22 Z1093 22) 30)⟩,⟨(R Z2002 u40 40),(R Z5284 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),Z6006,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3830,(R Z7161 u118 118),(R u1 Z424 1)⟩,⟨Z1308,Z4712,(R (R Z7818 u40 40) u104 104),Z1308⟩,⟨Z2247,Z5538,Z2247,Z2247⟩,⟨(R u127 Z3045 127),Z6448,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z618,(R Z4150 u100 100),(R Z7268 u82 82),Z618⟩,⟨(R Z1495 u94 94),(R Z5060 u84 84),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2395 u106 106),Z5661,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3198,Z6715,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,Z6871,(R u1 Z37 1)⟩,⟨(R u22 Z877 22),Z4414,(R Z7486 u118 118),(R u22 Z877 22)⟩,⟨Z1834,(R Z5227 u84 84),Z1834,Z1834⟩,⟨Z2662,Z5805,Z2662,Z2662⟩⟩,⟨⟨(R u22 Z267 22),Z3683,(R Z7044 u82 82),(R u22 Z267 22)⟩,⟨Z1174,(R (R Z4562 u100 100) u106 106),Z7737,Z1174⟩,⟨(R Z2130 u106 106),(R Z5305 u84 84),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6080,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R Z481 u12 12),Z3873,(R Z7183 u82 82),(R Z481 u12 12)⟩,⟨Z1367,(R Z4773 u84 84),(R Z7835 u118 118),Z1367⟩,⟨Z2316,Z5556,Z2316,Z2316⟩,⟨Z3091,(R (R Z6542 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u30 Z690 30),Z4188,(R Z7287 u82 82),(R u30 Z690 30)⟩,⟨(R u30 Z1513 30),Z5102,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R Z2475 u40 40),Z5704,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3249 127),(R Z6749 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨Z88,Z3528,(R (R (R Z6910 u40 40) u82 82) u104 104),Z88⟩,⟨Z969,Z4460,(R (R Z7617 u40 40) u104 104),Z969⟩,⟨Z1918,(R Z5249 u84 84),Z1918,Z1918⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z5847 u106 106),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z305 15),Z3729,Z7102,(R u15 Z305 15)⟩,⟨Z1247,(R Z4596 u106 106),Z7758,Z1247⟩,⟨Z2148,Z5460,Z2148,Z2148⟩,⟨Z2965,(R Z6186 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),Z3998,(R Z7223 u82 82),(R u15 Z531 15)⟩,⟨Z1396,Z4820,Z1396,Z1396⟩,⟨Z2348,Z5577,Z2348,Z2348⟩,⟨Z3112,Z6626,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4228 u84 84) u106 106),(R (R Z7336 u40 40) u104 104),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5128 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2525 113),(R Z5734 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),Z6769,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z153,Z3587,(R (R Z6975 u40 40) u104 104),Z153⟩,⟨(R u22 Z1025 22),Z4496,Z7651,(R u22 Z1025 22)⟩,⟨(R Z1946 u40 40),(R (R Z5268 u84 84) u100 100),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u22 Z2766 22),(R Z5886 u82 82),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R Z375 u40 40),Z3767,Z7136,(R Z375 u40 40)⟩,⟨Z1291,(R Z4656 u106 106),(R (R Z7781 u40 40) u104 104),Z1291⟩,⟨Z2218,Z5517,Z2218,Z2218⟩,⟨Z2995,(R (R Z6268 u40 40) u104 104),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z602 76),Z4040,(R Z7251 u82 82),(R u76 Z602 76)⟩,⟨(R u76 Z1430 76),Z4858,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2364,(R Z5608 u100 100),Z2364,Z2364⟩,⟨(R u63 Z3140 63),Z6660,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4322,(R (R Z7380 u40 40) u104 104),(R u79 Z751 79)⟩,⟨Z1723,(R Z5155 u100 100),Z1723,Z1723⟩,⟨Z2541,(R Z5757 u100 100),Z2541,Z2541⟩,⟨(R u127 Z3297 127),(R (R Z6811 u40 40) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,(R (R Z6849 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z792 79),Z4378,(R (R Z7454 u40 40) u104 104),(R u79 Z792 79)⟩,⟨(R Z1813 u100 100),Z5190,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2622 113),(R Z5785 u100 100),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3654,(R (R Z7019 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R (R u22 Z1099 22) u24 24),Z4537,Z7679,(R (R u22 Z1099 22) u24 24)⟩,⟨(R Z2025 u104 104),(R Z5291 u84 84),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2847 127),Z6028,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z440 65),Z3847,(R Z7165 u118 118),(R u65 Z440 65)⟩,⟨Z1330,Z4724,(R (R Z7822 u40 40) u104 104),Z1330⟩,⟨Z2254,(R (R Z5544 u100 100) u106 106),Z2254,Z2254⟩,⟨(R u127 Z3056 127),(R (R Z6466 u40 40) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4155,(R (R (R Z7274 u40 40) u82 82) u104 104),(R u79 Z645 79)⟩,⟨(R u30 Z1501 30),(R Z5064 u84 84),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R Z2399 u106 106),(R Z5670 u100 100),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z6724 u40 40) u104 104),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R Z6876 u118 118),(R u1 Z41 1)⟩,⟨Z922,Z4422,Z7573,Z922⟩,⟨Z1871,(R Z5232 u84 84),Z1871,Z1871⟩,⟨Z2667,Z5812,Z2667,Z2667⟩⟩,⟨⟨Z284,Z3697,(R Z7049 u82 82),Z284⟩,⟨(R u88 Z1218 88),(R Z4570 u100 100),Z7744,(R u88 Z1218 88)⟩,⟨Z2135,(R Z5310 u84 84),Z2135,Z2135⟩,⟨(R u49 Z2921 49),(R Z6096 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z485 u12 12),Z3880,(R Z7193 u82 82),(R Z485 u12 12)⟩,⟨Z1375,(R Z4780 u84 84),Z7839,Z1375⟩,⟨Z2327,Z5563,Z2327,Z2327⟩,⟨Z3095,Z6552,Z3095,Z3095⟩⟩,⟨⟨Z704,(R Z4202 u84 84),(R (R Z7292 u82 82) u118 118),Z704⟩,⟨(R u30 (R u22 Z1517 22) 30),Z5106,(R u30 (R u22 Z1517 22) 30),(R u30 (R u22 Z1517 22) 30)⟩,⟨(R Z2479 u40 40),(R Z5712 u100 100),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3253 127),(R Z6755 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3542,(R Z6914 u82 82),(R u65 Z115 65)⟩,⟨Z978,Z4470,Z7623,Z978⟩,⟨Z1923,(R Z5256 u84 84),Z1923,Z1923⟩,⟨(R u49 Z2706 49),(R Z5851 u106 106),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3739,Z7112,(R u79 Z328 79)⟩,⟨Z1262,Z4610,Z7763,Z1262⟩,⟨Z2153,(R Z5469 u100 100),Z2153,Z2153⟩,⟨Z2976,(R Z6200 u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4006,(R Z7228 u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1403,Z4825,Z1403,Z1403⟩,⟨Z2352,Z5582,Z2352,Z2352⟩,⟨Z3116,(R (R Z6636 u40 40) u104 104),Z3116,Z3116⟩⟩,⟨⟨(R u15 Z732 15),(R Z4236 u84 84),(R Z7341 u118 118),(R u15 Z732 15)⟩,⟨(R u88 Z1650 88),Z5139,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2529 113),Z5741,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),Z6775,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3614,Z6993,(R Z163 u12 12)⟩,⟨Z1065,Z4504,Z7657,Z1065⟩,⟨Z1957,(R (R Z5272 u84 84) u100 100),Z1957,Z1957⟩,⟨(R u22 Z2773 22),(R Z5964 u82 82),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3774,Z7141,(R (R Z379 u24 24) u40 40)⟩,⟨Z1296,(R Z4672 u106 106),Z7793,Z1296⟩,⟨Z2230,(R Z5522 u100 100),Z2230,Z2230⟩,⟨Z3006,Z6312,Z3006,Z3006⟩⟩,⟨⟨(R u76 Z606 76),(R Z4122 u84 84),(R (R Z7255 u82 82) u118 118),(R u76 Z606 76)⟩,⟨(R u76 Z1439 76),(R Z4866 u100 100),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2368,(R Z5615 u100 100),Z2368,Z2368⟩,⟨(R u127 Z3154 127),Z6670,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4336,Z7387,(R u79 Z755 79)⟩,⟨Z1736,Z5159,Z1736,Z1736⟩,⟨(R u49 Z2545 49),(R (R Z5761 u100 100) u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3316,Z6815,Z3316,Z3316⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,Z6825,(R u1 Z5 1)⟩,⟨(R u15 Z762 15),Z4348,Z7413,(R u15 Z762 15)⟩,⟨(R Z1761 u100 100),Z5164,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2550 49),(R (R Z5772 u100 100) u106 106),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3620,(R Z6999 u118 118),(R u76 Z172 76)⟩,⟨Z1075,(R Z4514 u100 100),(R (R Z7667 u40 40) u104 104),Z1075⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5277 u84 84),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u63 Z2814 63),Z5984,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u88 Z391 88),Z3811,(R (R Z7154 u40 40) u104 104),(R u88 Z391 88)⟩,⟨(R u30 Z1301 30),Z4692,(R (R Z7800 u40 40) u104 104),(R u30 Z1301 30)⟩,⟨Z2238,Z5528,Z2238,Z2238⟩,⟨(R Z3015 u106 106),Z6404,(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u76 Z611 76),Z4136,(R Z7260 u82 82),(R u76 Z611 76)⟩,⟨(R u30 Z1456 30),(R Z4887 u106 106),(R u30 Z1456 30),(R u30 Z1456 30)⟩,⟨Z2382,(R Z5636 u106 106),Z2382,Z2382⟩,⟨(R u127 Z3166 127),Z6698,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,(R (R Z6864 u40 40) u104 104),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4396 u106 106),(R (R Z7468 u40 40) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1821,(R Z5213 u84 84),Z1821,Z1821⟩,⟨(R u113 Z2634 113),(R Z5796 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z244,Z3665,(R Z7029 u118 118),Z244⟩,⟨(R Z1154 u24 24),Z4544,(R Z7685 u118 118),(R Z1154 u24 24)⟩,⟨Z2084,(R (R Z5296 u84 84) u106 106),Z2084,Z2084⟩,⟨Z2859,Z6056,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z450 65),Z3860,Z7171,(R u65 Z450 65)⟩,⟨(R (R Z1339 u82 82) u94 94),Z4754,(R (R Z7827 u40 40) u104 104),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u76 Z2275 76),(R Z5549 u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3068,Z6476,Z3068,Z3068⟩⟩,⟨⟨(R u79 Z657 79),Z4168,(R Z7279 u82 82),(R u79 Z657 79)⟩,⟨(R u30 Z1506 30),(R Z5070 u84 84),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5689 u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),Z6735,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3508,(R (R Z6894 u40 40) u104 104),(R u65 Z62 65)⟩,⟨Z960,Z4438,Z7601,Z960⟩,⟨Z1892,(R Z5238 u84 84),Z1892,Z1892⟩,⟨Z2673,Z5837,Z2673,Z2673⟩⟩,⟨⟨Z295,Z3710,(R (R Z7061 u40 40) u104 104),Z295⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4581 u100 100),(R (R Z7751 u40 40) u104 104),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2141,Z5422,Z2141,Z2141⟩,⟨(R u113 Z2947 113),Z6132,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u76 Z497 76),Z3885,(R Z7215 u82 82),(R u76 Z497 76)⟩,⟨Z1388,Z4802,Z7845,Z1388⟩,⟨Z2339,(R Z5569 u106 106),Z2339,Z2339⟩,⟨Z3105,(R (R Z6574 u40 40) u104 104),Z3105,Z3105⟩⟩,⟨⟨Z715,(R Z4212 u84 84),(R (R Z7325 u40 40) u104 104),Z715⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5113,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2504 u104 104),(R Z5718 u106 106),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3258 127),(R Z6760 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3560,Z6929,(R u65 Z127 65)⟩,⟨Z986,Z4480,Z7644,Z986⟩,⟨Z1932,(R (R Z5261 u84 84) u106 106),Z1932,Z1932⟩,⟨(R u113 Z2743 113),Z5862,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3759,Z7128,(R u79 Z341 79)⟩,⟨Z1283,Z4628,(R Z7768 u118 118),Z1283⟩,⟨Z2189,(R Z5492 u106 106),Z2189,Z2189⟩,⟨Z2984,(R Z6212 u82 82),Z2984,Z2984⟩⟩,⟨⟨(R u79 Z557 79),Z4018,(R Z7234 u82 82),(R u79 Z557 79)⟩,⟨(R Z1415 u12 12),Z4845,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2357,Z5594,Z2357,Z2357⟩,⟨Z3121,(R (R (R Z6647 u40 40) u104 104) u118 118),Z3121,Z3121⟩⟩,⟨⟨(R u79 Z744 79),(R Z4245 u84 84),Z7359,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5148 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),Z5748,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3274 63),Z6783,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3351,Z6839,(R u1 Z10 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4364,(R (R Z7427 u40 40) u104 104),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1770,(R Z5176 u106 106),Z1770,Z1770⟩,⟨(R u113 Z2575 113),(R Z5777 u100 100),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3637,(R (R Z7009 u40 40) u104 104),(R u1 Z200 1)⟩,⟨(R u30 (R u22 Z1084 22) 30),Z4522,(R (R (R Z7671 u40 40) u104 104) u118 118),(R u30 (R u22 Z1084 22) 30)⟩,⟨Z1989,(R Z5281 u84 84),Z1989,Z1989⟩,⟨(R u63 Z2823 63),Z6000,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z406,Z3827,Z7158,Z406⟩,⟨(R u30 Z1305 30),Z4704,(R Z7813 u118 118),(R u30 Z1305 30)⟩,⟨Z2243,Z5533,Z2243,Z2243⟩,⟨(R u63 Z3024 63),Z6428,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z615 76),Z4144,(R Z7264 u82 82),(R u76 Z615 76)⟩,⟨Z1492,Z4900,Z1492,Z1492⟩,⟨Z2389,Z5654,Z2389,Z2389⟩,⟨(R u30 Z3195 30),(R Z6712 u118 118),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,(R (R Z6868 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4408,(R Z7477 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1828,(R Z5224 u84 84),Z1828,Z1828⟩,⟨Z2647,(R Z5800 u106 106),Z2647,Z2647⟩⟩,⟨⟨(R u22 Z261 22),Z3677,Z7035,(R u22 Z261 22)⟩,⟨(R u88 Z1161 88),(R Z4556 u100 100),(R (R Z7734 u40 40) u104 104),(R u88 Z1161 88)⟩,⟨Z2102,(R Z5301 u84 84),Z2102,Z2102⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6074 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z465,Z3864,(R Z7178 u82 82),Z465⟩,⟨Z1363,(R Z4761 u106 106),(R (R Z7831 u40 40) u104 104),Z1363⟩,⟨Z2295,Z5553,Z2295,Z2295⟩,⟨Z3085,Z6492,Z3085,Z3085⟩⟩,⟨⟨Z669,Z4180,(R Z7284 u82 82),Z669⟩,⟨(R u30 Z1510 30),(R Z5092 u100 100),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5698,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3241 63),Z6743,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3515,(R Z6907 u82 82),(R u65 Z68 65)⟩,⟨(R Z965 u84 84),Z4452,(R (R Z7613 u40 40) u104 104),(R Z965 u84 84)⟩,⟨Z1901,(R Z5245 u84 84),Z1901,Z1901⟩,⟨(R Z2695 u84 84),(R Z5842 u106 106),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z299 u86 86),Z3721,Z7097,(R Z299 u86 86)⟩,⟨Z1236,(R Z4588 u100 100),Z7755,Z1236⟩,⟨Z2145,Z5430,Z2145,Z2145⟩,⟨(R u113 Z2956 113),Z6168,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,(R Z3984 u84 84),(R (R (R Z7220 u40 40) u82 82) u104 104),Z512⟩,⟨Z1393,Z4817,(R Z7852 u118 118),Z1393⟩,⟨Z2344,Z5573,Z2344,Z2344⟩,⟨Z3109,(R (R Z6604 u40 40) u104 104),Z3109,Z3109⟩⟩,⟨⟨(R Z721 u94 94),(R Z4220 u84 84),Z7329,(R Z721 u94 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5118,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2514 49),Z5730,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3262 127),Z6764,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨Z139,Z3577,Z6941,Z139⟩,⟨(R Z995 u24 24),(R Z4488 u106 106),Z7648,(R Z995 u24 24)⟩,⟨Z1942,(R Z5265 u84 84),Z1942,Z1942⟩,⟨(R u22 Z2757 22),Z5869,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨Z349,Z3763,Z7133,Z349⟩,⟨Z1288,Z4644,(R (R Z7778 u40 40) u104 104),Z1288⟩,⟨Z2212,Z5512,Z2212,Z2212⟩,⟨Z2990,(R Z6232 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z599 76),Z4032,(R Z7248 u82 82),(R u76 Z599 76)⟩,⟨Z1424,Z4853,Z1424,Z1424⟩,⟨Z2361,(R Z5601 u106 106),Z2361,Z2361⟩,⟨(R u63 Z3127 63),(R (R Z6652 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4314,(R (R Z7370 u40 40) u104 104),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5152 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),(R Z5753 u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3294 127),Z6790,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3366,Z6844,(R u65 Z20 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4372,(R (R Z7446 u40 40) u104 104),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1808,Z5186,Z1808,Z1808⟩,⟨(R u49 Z2598 49),(R Z5782 u100 100),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3644,(R (R Z7016 u40 40) u104 104),(R u65 Z225 65)⟩,⟨(R u30 (R u22 Z1094 22) 30),Z4532,Z7675,(R u30 (R u22 Z1094 22) 30)⟩,⟨Z2015,(R (R Z5285 u84 84) u106 106),Z2015,Z2015⟩,⟨(R u127 Z2840 127),Z6008,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3831,Z7162,(R u1 Z426 1)⟩,⟨Z1317,Z4716,(R (R Z7819 u40 40) u104 104),Z1317⟩,⟨Z2248,Z5540,Z2248,Z2248⟩,⟨(R u127 Z3049 127),Z6454,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4152 u100 100),(R (R Z7270 u82 82) u118 118),(R u15 Z621 15)⟩,⟨(R Z1496 u94 94),(R Z5061 u84 84),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2396 u106 106),Z5662,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3209,Z6716,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,Z6873,(R u1 Z38 1)⟩,⟨Z878,Z4416,Z7487,Z878⟩,⟨Z1838,(R (R Z5228 u84 84) u106 106),Z1838,Z1838⟩,⟨Z2664,Z5807,Z2664,Z2664⟩⟩,⟨⟨Z275,Z3684,(R (R (R Z7046 u40 40) u82 82) u104 104),Z275⟩,⟨Z1181,(R (R Z4564 u100 100) u106 106),(R Z7739 u118 118),Z1181⟩,⟨(R Z2131 u106 106),(R Z5307 u84 84),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2912,Z6084,Z2912,Z2912⟩⟩,⟨⟨(R Z482 u12 12),Z3874,(R Z7184 u82 82),(R Z482 u12 12)⟩,⟨Z1369,(R (R Z4774 u84 84) u100 100),Z7836,Z1369⟩,⟨Z2318,Z5557,Z2318,Z2318⟩,⟨Z3092,(R (R Z6544 u40 40) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u30 Z691 30),(R Z4196 u84 84),(R (R Z7288 u82 82) u118 118),(R u30 Z691 30)⟩,⟨(R u30 (R u22 Z1514 22) 30),Z5103,(R u30 (R u22 Z1514 22) 30),(R u30 (R u22 Z1514 22) 30)⟩,⟨(R Z2476 u40 40),(R Z5708 u100 100),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3250 127),(R Z6751 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3536,(R Z6911 u82 82),(R u1 Z91 1)⟩,⟨Z972,Z4464,Z7618,Z972⟩,⟨Z1919,(R (R Z5251 u84 84) u106 106),Z1919,Z1919⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z5848 u106 106),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u15 Z308 15),Z3733,Z7104,(R u15 Z308 15)⟩,⟨Z1248,Z4600,Z7759,Z1248⟩,⟨Z2150,Z5462,Z2150,Z2150⟩,⟨Z2966,(R Z6188 u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4000,(R Z7224 u82 82),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1398,Z4822,Z1398,Z1398⟩,⟨Z2349,Z5579,Z2349,Z2349⟩,⟨Z3113,Z6628,Z3113,Z3113⟩⟩,⟨⟨(R u15 Z727 15),(R Z4230 u84 84),Z7338,(R u15 Z727 15)⟩,⟨Z1606,Z5129,Z1606,Z1606⟩,⟨(R u113 Z2526 113),(R Z5735 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z6770,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z154,Z3589,Z6977,Z154⟩,⟨Z1049,Z4498,(R (R Z7653 u40 40) u104 104),Z1049⟩,⟨(R Z1948 u40 40),(R (R Z5269 u84 84) u100 100),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2767,Z5956,Z2767,Z2767⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3769,(R (R Z7138 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨(R u30 Z1293 30),(R Z4660 u106 106),Z7783,(R u30 Z1293 30)⟩,⟨Z2219,Z5519,Z2219,Z2219⟩,⟨Z2998,Z6272,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z603 76),Z4044,(R Z7252 u82 82),(R u76 Z603 76)⟩,⟨(R u76 Z1432 76),(R Z4859 u100 100),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2365,(R (R Z5610 u100 100) u106 106),Z2365,Z2365⟩,⟨(R u127 Z3151 127),Z6662,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z752 79),Z4326,(R (R (R Z7381 u40 40) u104 104) u118 118),(R u79 Z752 79)⟩,⟨Z1733,(R Z5156 u100 100),Z1733,Z1733⟩,⟨(R u49 Z2542 49),(R Z5758 u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3298 127),Z6812,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3397,(R Z6854 u118 118),(R u65 Z24 65)⟩,⟨(R u79 Z793 79),Z4380,Z7458,(R u79 Z793 79)⟩,⟨(R Z1814 u100 100),Z5192,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2623 113),(R Z5786 u100 100),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3656,(R (R (R Z7020 u40 40) u104 104) u118 118),(R u65 Z233 65)⟩,⟨Z1129,Z4538,(R Z7680 u118 118),Z1129⟩,⟨(R Z2027 u104 104),(R (R Z5292 u84 84) u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6036 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3848,Z7166,(R u65 Z441 65)⟩,⟨(R (R Z1335 u82 82) u94 94),Z4726,(R (R Z7823 u40 40) u104 104),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2256,(R Z5545 u100 100),Z2256,Z2256⟩,⟨(R u127 Z3057 127),(R (R Z6468 u40 40) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4156,(R (R (R Z7275 u40 40) u82 82) u104 104),(R u79 Z646 79)⟩,⟨(R u30 (R u22 Z1502 22) 30),(R Z5065 u84 84),(R u30 (R u22 Z1502 22) 30),(R u30 (R u22 Z1502 22) 30)⟩,⟨(R Z2400 u106 106),(R Z5671 u100 100),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R Z3226 u94 94),Z6727,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,Z6878,(R u1 Z42 1)⟩,⟨Z925,Z4424,Z7574,Z925⟩,⟨Z1873,(R Z5233 u84 84),Z1873,Z1873⟩,⟨Z2669,Z5813,Z2669,Z2669⟩⟩,⟨⟨Z286,Z3701,(R Z7050 u82 82),Z286⟩,⟨(R u88 Z1228 88),(R Z4572 u100 100),(R Z7746 u118 118),(R u88 Z1228 88)⟩,⟨Z2137,(R Z5311 u84 84),Z2137,Z2137⟩,⟨(R u49 Z2932 49),Z6098,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u76 Z486 76),Z3881,(R (R (R Z7195 u40 40) u82 82) u104 104),(R u76 Z486 76)⟩,⟨Z1376,(R Z4781 u84 84),(R Z7840 u118 118),Z1376⟩,⟨Z2328,Z5564,Z2328,Z2328⟩,⟨Z3096,(R Z6562 u118 118),Z3096,Z3096⟩⟩,⟨⟨Z706,(R Z4204 u84 84),Z7295,Z706⟩,⟨(R u30 (R u22 Z1518 22) 30),Z5107,(R u30 (R u22 Z1518 22) 30),(R u30 (R u22 Z1518 22) 30)⟩,⟨Z2492,(R Z5713 u100 100),Z2492,Z2492⟩,⟨(R u127 Z3254 127),(R Z6756 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3543,(R (R Z6915 u82 82) u118 118),(R u65 Z116 65)⟩,⟨Z979,Z4472,Z7624,Z979⟩,⟨Z1924,(R Z5257 u84 84),Z1924,Z1924⟩,⟨(R u49 Z2707 49),(R Z5852 u106 106),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3745,Z7113,(R u79 Z331 79)⟩,⟨Z1264,Z4612,(R Z7764 u118 118),Z1264⟩,⟨Z2154,(R Z5474 u106 106),Z2154,Z2154⟩,⟨Z2977,(R Z6204 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z550 79),Z4007,(R Z7229 u82 82),(R u79 Z550 79)⟩,⟨Z1405,Z4827,Z1405,Z1405⟩,⟨Z2353,Z5583,Z2353,Z2353⟩,⟨Z3117,(R (R Z6640 u40 40) u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u15 Z735 15),(R Z4238 u84 84),Z7342,(R u15 Z735 15)⟩,⟨(R Z1655 u94 94),(R Z5141 u106 106),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2530 113),Z5743,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3270 63),Z6776,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z164,Z3616,(R (R Z6994 u40 40) u104 104),Z164⟩,⟨(R Z1070 u86 86),Z4506,Z7659,(R Z1070 u86 86)⟩,⟨Z1959,(R (R Z5273 u84 84) u100 100),Z1959,Z1959⟩,⟨Z2774,Z5968,Z2774,Z2774⟩⟩,⟨⟨Z380,Z3793,Z7144,Z380⟩,⟨Z1297,Z4676,(R Z7794 u118 118),Z1297⟩,⟨Z2231,Z5523,Z2231,Z2231⟩,⟨Z3009,(R (R Z6322 u40 40) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u76 Z607 76),(R Z4124 u84 84),(R Z7256 u82 82),(R u76 Z607 76)⟩,⟨(R Z1442 u84 84),(R Z4867 u100 100),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2373,(R Z5616 u100 100),Z2373,Z2373⟩,⟨(R u127 Z3162 127),Z6672,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4340,Z7388,(R u79 Z757 79)⟩,⟨Z1737,Z5160,Z1737,Z1737⟩,⟨(R u49 Z2546 49),(R (R Z5768 u100 100) u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3317,Z6817,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3328,Z6826,(R u1 Z6 1)⟩,⟨(R u15 Z766 15),Z4352,Z7417,(R u15 Z766 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5173 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2551 49),(R (R Z5773 u100 100) u106 106),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3632,Z7000,(R u76 Z178 76)⟩,⟨(R u30 (R u22 Z1081 22) 30),(R Z4516 u100 100),(R (R Z7668 u40 40) u104 104),(R u30 (R u22 Z1081 22) 30)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z5278 u84 84) u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u63 Z2815 63),Z5990,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u88 Z393 88),Z3813,(R (R Z7155 u40 40) u104 104),(R u88 Z393 88)⟩,⟨Z1302,Z4696,(R (R (R Z7801 u40 40) u104 104) u118 118),Z1302⟩,⟨Z2240,Z5530,Z2240,Z2240⟩,⟨(R Z3016 u106 106),Z6410,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u76 Z612 76),Z4138,(R Z7261 u82 82),(R u76 Z612 76)⟩,⟨Z1473,(R Z4888 u106 106),Z1473,Z1473⟩,⟨Z2383,Z5639,Z2383,Z2383⟩,⟨Z3175,(R Z6702 u118 118),Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3418,(R (R Z6865 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4400,(R (R Z7471 u40 40) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1822,(R (R Z5215 u84 84) u106 106),Z1822,Z1822⟩,⟨(R u113 Z2635 113),(R Z5797 u106 106),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z247,Z3671,Z7031,Z247⟩,⟨(R u88 Z1156 88),Z4548,Z7686,(R u88 Z1156 88)⟩,⟨Z2086,(R (R Z5297 u84 84) u106 106),Z2086,Z2086⟩,⟨(R (R Z2882 u24 24) u40 40),Z6062,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3861,(R Z7173 u82 82),(R u65 Z452 65)⟩,⟨(R (R Z1340 u82 82) u94 94),Z4757,(R (R (R Z7828 u40 40) u104 104) u118 118),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u76 Z2278 76),(R Z5550 u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3071,Z6480,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z658 79),Z4172,(R Z7280 u82 82),(R u79 Z658 79)⟩,⟨(R u30 Z1507 30),(R Z5071 u84 84),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5690 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3233 63),Z6738,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3510,(R Z6901 u82 82),(R u65 Z63 65)⟩,⟨Z961,Z4440,Z7602,Z961⟩,⟨Z1894,(R (R Z5240 u84 84) u106 106),Z1894,Z1894⟩,⟨Z2678,(R Z5838 u106 106),Z2678,Z2678⟩⟩,⟨⟨(R Z296 u86 86),Z3716,Z7062,(R Z296 u86 86)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4582 u100 100),(R (R (R Z7752 u40 40) u104 104) u118 118),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2142,(R Z5424 u106 106),Z2142,Z2142⟩,⟨(R u113 Z2952 113),(R (R Z6142 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z499 76),(R Z3946 u106 106),(R Z7217 u82 82),(R u76 Z499 76)⟩,⟨Z1389,(R Z4806 u106 106),(R Z7849 u118 118),Z1389⟩,⟨Z2340,(R Z5570 u106 106),Z2340,Z2340⟩,⟨Z3106,(R (R Z6576 u40 40) u104 104),Z3106,Z3106⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4214 u84 84) u100 100),Z7326,(R Z718 u94 94)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5114,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2505 u104 104),Z5723,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3259 127),(R Z6761 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3561,Z6936,(R u65 Z128 65)⟩,⟨Z990,Z4482,(R (R Z7645 u40 40) u104 104),Z990⟩,⟨Z1933,(R Z5262 u84 84),Z1933,Z1933⟩,⟨(R u113 Z2744 113),Z5864,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3760,(R (R Z7130 u40 40) u104 104),(R u79 Z343 79)⟩,⟨Z1285,Z4632,(R (R Z7769 u40 40) u104 104),Z1285⟩,⟨Z2191,(R Z5493 u106 106),Z2191,Z2191⟩,⟨Z2987,(R Z6216 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z593 76),Z4020,(R Z7235 u82 82),(R u76 Z593 76)⟩,⟨(R Z1418 u12 12),Z4848,(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2358,(R Z5598 u100 100),Z2358,Z2358⟩,⟨Z3122,(R (R (R Z6648 u40 40) u104 104) u118 118),Z3122,Z3122⟩⟩,⟨⟨(R u79 Z745 79),(R Z4246 u84 84),Z7361,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5149 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),Z5749,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3291 127),Z6784,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R (R Z6841 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z786 79),Z4366,Z7429,(R u79 Z786 79)⟩,⟨Z1782,(R Z5177 u106 106),Z1782,Z1782⟩,⟨(R (R Z2593 u82 82) u118 118),(R Z5779 u100 100),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨(R u1 Z201 1),Z3639,Z7010,(R u1 Z201 1)⟩,⟨(R u30 (R u22 Z1085 22) 30),Z4524,(R (R Z7672 u40 40) u104 104),(R u30 (R u22 Z1085 22) 30)⟩,⟨(R Z1999 u40 40),(R Z5282 u84 84),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u63 Z2826 63),(R (R Z6002 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3828,Z7159,(R u1 Z414 1)⟩,⟨(R u30 Z1306 30),Z4708,(R Z7815 u118 118),(R u30 Z1306 30)⟩,⟨Z2244,(R Z5535 u106 106),Z2244,Z2244⟩,⟨(R u63 Z3025 63),Z6432,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z616 76),Z4146,(R (R (R Z7265 u40 40) u82 82) u104 104),(R u76 Z616 76)⟩,⟨Z1493,Z4903,Z1493,Z1493⟩,⟨Z2390,(R Z5656 u106 106),Z2390,Z2390⟩,⟨(R u30 Z3196 30),Z6713,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩⟩,⟨⟨⟨Z35,Z3460,Z6869,Z35⟩,⟨(R u22 Z875 22),Z4410,(R Z7481 u118 118),(R u22 Z875 22)⟩,⟨Z1832,(R (R Z5225 u84 84) u100 100),Z1832,Z1832⟩,⟨Z2656,(R Z5801 u106 106),Z2656,Z2656⟩⟩,⟨⟨Z262,Z3680,(R Z7037 u82 82),Z262⟩,⟨(R u88 Z1162 88),(R Z4560 u100 100),Z7735,(R u88 Z1162 88)⟩,⟨Z2107,(R Z5303 u84 84),Z2107,Z2107⟩,⟨(R u88 Z2892 88),(R (R Z6076 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z478,Z3866,(R (R (R Z7181 u40 40) u82 82) u104 104),Z478⟩,⟨Z1364,Z4767,(R (R (R Z7832 u40 40) u104 104) u118 118),Z1364⟩,⟨Z2300,Z5554,Z2300,Z2300⟩,⟨Z3086,Z6536,Z3086,Z3086⟩⟩,⟨⟨Z671,Z4184,(R (R Z7285 u82 82) u118 118),Z671⟩,⟨(R u30 (R u22 Z1511 22) 30),Z5093,(R u30 (R u22 Z1511 22) 30),(R u30 (R u22 Z1511 22) 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5700,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3247 63),Z6747,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R Z6908 u82 82),(R u65 Z70 65)⟩,⟨(R Z966 u84 84),Z4456,(R (R Z7614 u40 40) u104 104),(R Z966 u84 84)⟩,⟨Z1906,(R Z5247 u84 84),Z1906,Z1906⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z5843 u106 106),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨Z300,Z3722,Z7098,Z300⟩,⟨Z1238,Z4590,Z7756,Z1238⟩,⟨Z2146,Z5432,Z2146,Z2146⟩,⟨(R u113 Z2958 113),(R Z6176 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z524 15),Z3992,(R Z7221 u82 82),(R u15 Z524 15)⟩,⟨Z1394,Z4818,Z1394,Z1394⟩,⟨Z2345,Z5574,Z2345,Z2345⟩,⟨Z3110,Z6612,Z3110,Z3110⟩⟩,⟨⟨(R Z722 u94 94),(R Z4222 u84 84),Z7333,(R Z722 u94 94)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5125,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),(R Z5732 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3263 127),Z6766,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨Z141,Z3578,Z6942,Z141⟩,⟨(R Z996 u24 24),Z4492,Z7649,(R Z996 u24 24)⟩,⟨Z1943,(R Z5266 u84 84),Z1943,Z1943⟩,⟨Z2761,Z5870,Z2761,Z2761⟩⟩,⟨⟨Z353,Z3764,Z7134,Z353⟩,⟨(R u30 Z1289 30),Z4648,(R (R Z7779 u40 40) u104 104),(R u30 Z1289 30)⟩,⟨Z2214,(R Z5514 u106 106),Z2214,Z2214⟩,⟨Z2991,Z6256,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z600 76),Z4034,(R Z7249 u82 82),(R u76 Z600 76)⟩,⟨(R u76 Z1426 76),Z4855,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2362,Z5604,Z2362,Z2362⟩,⟨(R u63 Z3128 63),Z6654,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4316,(R (R Z7377 u40 40) u104 104),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5153 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2539 113),(R (R Z5754 u100 100) u106 106),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3295 127),(R Z6791 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3392,(R Z6846 u118 118),(R u65 Z21 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4374,Z7450,(R u79 (R u76 Z790 76) 79)⟩,⟨Z1809,Z5188,Z1809,Z1809⟩,⟨(R u49 Z2610 49),(R Z5783 u100 100),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3647,(R (R Z7017 u40 40) u104 104),(R u65 Z226 65)⟩,⟨(R u22 Z1095 22),Z4534,(R Z7676 u118 118),(R u22 Z1095 22)⟩,⟨Z2016,(R Z5289 u84 84),Z2016,Z2016⟩,⟨(R u127 Z2841 127),(R Z6022 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z434 65),Z3832,Z7163,(R u65 Z434 65)⟩,⟨Z1318,Z4718,(R (R Z7820 u40 40) u104 104),Z1318⟩,⟨Z2250,Z5541,Z2250,Z2250⟩,⟨(R u127 Z3050 127),Z6456,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4153,(R (R (R Z7272 u40 40) u82 82) u104 104),(R u15 Z622 15)⟩,⟨(R Z1497 u94 94),(R Z5062 u84 84),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2397 u106 106),(R (R Z5665 u100 100) u106 106),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3215,Z6722,Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,Z6874,(R u1 Z39 1)⟩,⟨Z888,Z4418,(R (R Z7571 u40 40) u104 104),Z888⟩,⟨(R Z1843 u40 40),(R Z5230 u84 84),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2665,Z5810,Z2665,Z2665⟩⟩,⟨⟨Z277,Z3686,(R Z7047 u82 82),Z277⟩,⟨(R u88 Z1216 88),(R Z4566 u100 100),(R (R Z7741 u40 40) u104 104),(R u88 Z1216 88)⟩,⟨(R Z2133 u106 106),(R Z5308 u84 84),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2917 49),Z6090,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z483 u12 12),Z3875,(R (R Z7186 u82 82) u118 118),(R Z483 u12 12)⟩,⟨Z1370,(R Z4775 u84 84),Z7837,Z1370⟩,⟨Z2319,Z5558,Z2319,Z2319⟩,⟨Z3093,Z6546,Z3093,Z3093⟩⟩,⟨⟨Z693,(R Z4198 u84 84),(R (R Z7290 u82 82) u118 118),Z693⟩,⟨(R u30 (R u22 Z1515 22) 30),Z5104,(R u30 (R u22 Z1515 22) 30),(R u30 (R u22 Z1515 22) 30)⟩,⟨Z2477,(R (R Z5710 u100 100) u106 106),Z2477,Z2477⟩,⟨(R u127 Z3251 127),(R Z6752 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3539,(R Z6912 u82 82),(R u1 Z92 1)⟩,⟨Z973,Z4466,Z7619,Z973⟩,⟨Z1920,(R Z5254 u84 84),Z1920,Z1920⟩,⟨Z2700,(R Z5849 u106 106),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z309 15),Z3735,Z7108,(R u15 Z309 15)⟩,⟨Z1259,Z4604,(R Z7761 u118 118),Z1259⟩,⟨Z2151,(R Z5464 u100 100),Z2151,Z2151⟩,⟨Z2968,(R Z6194 u82 82),Z2968,Z2968⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4002,(R (R Z7225 u82 82) u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1399,Z4823,Z1399,Z1399⟩,⟨Z2350,Z5580,Z2350,Z2350⟩,⟨Z3114,(R (R Z6630 u40 40) u104 104),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z728 15),(R Z4232 u84 84),Z7339,(R u15 Z728 15)⟩,⟨(R Z1631 u24 24),Z5137,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2527 113),(R Z5736 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3267 63),(R (R Z6772 u40 40) u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z160,Z3604,Z6979,Z160⟩,⟨Z1063,Z4500,Z7654,Z1063⟩,⟨(R Z1950 u40 40),(R (R (R Z5270 u84 84) u100 100) u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u22 Z2768 22),Z5960,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3771,Z7139,(R (R Z377 u24 24) u40 40)⟩,⟨(R u30 Z1294 30),(R Z4664 u106 106),Z7787,(R u30 Z1294 30)⟩,⟨Z2223,Z5520,Z2223,Z2223⟩,⟨Z3002,Z6292,Z3002,Z3002⟩⟩,⟨⟨(R u76 Z604 76),Z4046,(R Z7253 u82 82),(R u76 Z604 76)⟩,⟨Z1433,(R Z4864 u100 100),Z1433,Z1433⟩,⟨Z2366,(R Z5613 u100 100),Z2366,Z2366⟩,⟨(R u127 Z3152 127),(R Z6666 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z753 79),Z4328,(R (R Z7382 u40 40) u104 104),(R u79 Z753 79)⟩,⟨Z1734,Z5157,Z1734,Z1734⟩,⟨(R u49 Z2543 49),(R Z5759 u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3299 127),Z6813,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3399,(R (R Z6856 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u79 Z794 79),(R Z4384 u100 100),(R Z7459 u118 118),(R u79 Z794 79)⟩,⟨(R Z1815 u100 100),(R Z5208 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2624 113),(R Z5787 u100 100),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3658,(R (R Z7021 u40 40) u104 104),(R u65 Z237 65)⟩,⟨(R Z1150 u24 24),Z4539,Z7681,(R Z1150 u24 24)⟩,⟨(R Z2028 u104 104),(R (R Z5293 u84 84) u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2850 127),Z6044,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3849,Z7167,(R u65 Z446 65)⟩,⟨(R (R Z1336 u82 82) u94 94),Z4728,(R (R Z7824 u40 40) u104 104),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2259,(R Z5546 u100 100),Z2259,Z2259⟩,⟨(R u127 Z3061 127),Z6470,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4160,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R u79 Z647 79)⟩,⟨(R u30 Z1503 30),(R (R Z5066 u84 84) u106 106),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2401,(R Z5673 u106 106),Z2401,Z2401⟩,⟨(R (R Z3227 u94 94) u118 118),Z6728,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,Z6880,(R u1 Z43 1)⟩,⟨Z926,Z4428,Z7575,Z926⟩,⟨Z1880,(R Z5234 u84 84),Z1880,Z1880⟩,⟨Z2670,Z5814,Z2670,Z2670⟩⟩,⟨⟨Z288,Z3703,(R (R Z7051 u82 82) u118 118),Z288⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4574 u100 100),(R (R Z7748 u40 40) u104 104),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2138,(R Z5312 u84 84),Z2138,Z2138⟩,⟨(R u113 Z2940 113),(R Z6104 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u76 Z488 76),Z3882,(R Z7197 u82 82),(R u76 Z488 76)⟩,⟨Z1381,(R Z4782 u84 84),Z7841,Z1381⟩,⟨Z2329,Z5565,Z2329,Z2329⟩,⟨Z3097,(R Z6564 u118 118),Z3097,Z3097⟩⟩,⟨⟨Z708,(R Z4206 u84 84),Z7304,Z708⟩,⟨(R u30 Z1519 30),(R Z5108 u106 106),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R Z2501 u104 104),(R Z5714 u100 100),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3255 127),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,Z6917,(R u65 Z117 65)⟩,⟨Z980,(R Z4474 u100 100),(R Z7625 u118 118),Z980⟩,⟨Z1929,(R (R Z5258 u84 84) u100 100),Z1929,Z1929⟩,⟨(R u49 Z2719 49),Z5856,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3747,Z7114,(R u79 Z334 79)⟩,⟨Z1265,Z4616,Z7765,Z1265⟩,⟨Z2155,(R Z5481 u106 106),Z2155,Z2155⟩,⟨Z2978,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z551 79),Z4008,(R (R (R Z7231 u40 40) u82 82) u104 104),(R u79 Z551 79)⟩,⟨Z1407,Z4834,Z1407,Z1407⟩,⟨Z2354,Z5584,Z2354,Z2354⟩,⟨Z3118,(R (R Z6644 u40 40) u104 104),Z3118,Z3118⟩⟩,⟨⟨(R u15 Z741 15),(R Z4240 u84 84),Z7353,(R u15 Z741 15)⟩,⟨Z1659,Z5143,Z1659,Z1659⟩,⟨(R u113 Z2531 113),Z5745,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R Z6777 u118 118),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3617,Z6995,(R Z165 u12 12)⟩,⟨(R Z1071 u86 86),Z4508,(R (R Z7660 u40 40) u104 104),(R Z1071 u86 86)⟩,⟨Z1968,(R (R Z5274 u84 84) u100 100),Z1968,Z1968⟩,⟨Z2806,Z5970,Z2806,Z2806⟩⟩,⟨⟨(R u88 Z382 88),Z3794,(R (R Z7145 u40 40) u104 104),(R u88 Z382 88)⟩,⟨Z1298,Z4680,(R (R Z7797 u40 40) u104 104),Z1298⟩,⟨Z2235,(R Z5525 u106 106),Z2235,Z2235⟩,⟨(R Z3012 u106 106),(R Z6342 u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u76 Z608 76),Z4130,(R Z7257 u82 82),(R u76 Z608 76)⟩,⟨Z1447,(R Z4869 u106 106),Z1447,Z1447⟩,⟨Z2376,(R Z5618 u106 106),Z2376,Z2376⟩,⟨(R u127 Z3163 127),(R Z6684 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z758,(R Z4341 u106 106),Z7389,Z758⟩,⟨Z1757,Z5161,Z1757,Z1757⟩,⟨(R u49 Z2547 49),(R (R Z5769 u100 100) u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3318,(R (R Z6822 u40 40) u104 104),Z3318,Z3318⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38060 ok38060)
