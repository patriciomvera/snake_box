import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s26750 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178845) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 864770301345923088) (lf 1368227) (lf 1368227)) (node (lf 57729259986953) (lf 122609640030244) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676909) (lf 1098986069003108372) (lf 15906676909) (lf 15906676909))) (node (node (lf 11342520455) (lf 963877532305375248) (lf 11342520455) (lf 11342520455)) (node (lf 33538124898317) (lf 8264979106917989695528) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192721) (lf 1004421476508172344) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577781943) (lf 972886377069330468) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035389081661512712200) (lf 837765199141748782) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 65424633258023) (lf 927841584031531062) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555816989) (lf 1098953083653881864) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 1062942977796210730) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 117658683621448) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 122604673466376) (lf 12685107357) (lf 12685107357)) (node (lf 7047274535) (lf 972854491231846412) (lf 7047274535) (lf 7047274535)) (node (lf 3309867) (lf 6936804531906789441586) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1204363) (lf 3211625) (lf 1204363) (lf 1204363)) (node (lf 8486322024707362447522) (lf 7084306414808068325404) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 58829979639883) (lf 1062972118746890278) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040911055) (lf 1098969576328445988) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 878304192388087836) (lf 11476885643) (lf 11476885643)) (node (lf 129754989961356) (lf 8265069178910537269288) (lf 129754989961356) (lf 129754989961356)) (node (lf 133605361377491) (lf 1004413780866187334) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056435) (lf 134148203970596) (lf 2056435) (lf 2056435))) (node (node (lf 14161240211) (lf 837769597188259894) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 1080969471201968192) (lf 1515577) (lf 1515577)) (node (lf 70925010313305) (lf 7305676339897124077576) (lf 70925010313305) (lf 70925010313305)) (node (lf 3219847) (lf 12348686392) (lf 3219847) (lf 3219847))) (node (node (lf 103364831715482) (lf 1080977173353726030) (lf 103364831715482) (lf 103364831715482)) (node (lf 96718788228421268288241696) (lf 122604673957896) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 66528037642341) (lf 134149814779916) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522875) (lf 9003056040948131495986) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 101716168335497) (lf 963856087936204828) (lf 101716168335497) (lf 101716168335497)) (node (lf 13624713357) (lf 13289119814) (lf 13624713357) (lf 13624713357)) (node (lf 132507124990184) (lf 753700) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 9731940485) (lf 783718705078321192) (lf 9731940485) (lf 9731940485)) (node (lf 3959873587) (lf 8264961094718503436332) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 1062972121162809418) (lf 47834326425623) (lf 47834326425623)) (node (lf 140754267570412) (lf 11140825126) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 12282159239) (lf 102265520717882) (lf 12282159239) (lf 12282159239)) (node (lf 1531963) (lf 1080977167783411784) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 801715505831755784) (lf 1925349) (lf 1925349)) (node (lf 3326221) (lf 108864805060676) (lf 3326221) (lf 3326221))) (node (node (lf 1826977) (lf 123156242038880) (lf 1826977) (lf 1826977)) (node (lf 1663171) (lf 1004421473555382284) (lf 1663171) (lf 1663171)) (node (lf 131957033566376) (lf 6174310420) (lf 131957033566376) (lf 131957033566376)) (node (lf 3211591) (lf 972880879511273532) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 107214597963811) (lf 11208417415) (lf 11208417415)) (node (lf 102816082665643) (lf 7600833269868454576168) (lf 102816082665643) (lf 102816082665643)) (node (lf 113813078204559) (lf 860288695843356722) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315699) (lf 972878680487821348) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 837764099630121004) (lf 9731956871) (lf 9731956871)) (node (lf 7852154901) (lf 8265069181109560524844) (lf 7852154901) (lf 7852154901)) (node (lf 15101272279) (lf 630578715964833800) (lf 15101272279) (lf 15101272279)) (node (lf 2105595) (lf 103365502009386) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 927848738507571264) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 8855446074954330406990) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 891787498379329544) (lf 7047258181) (lf 7047258181)) (node (lf 3440927) (lf 14093533264) (lf 3440927) (lf 3440927))) (node (node (lf 6510092321) (lf 756683910288834576) (lf 6510092321) (lf 6510092321)) (node (lf 118211393151111) (lf 14965932052) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129722712109) (lf 15570108436) (lf 62129722712109) (lf 62129722712109)) (node (lf 3539279) (lf 1044950569250865232) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 155655) (lf 3375457) (lf 155655) (lf 155655)) (node (lf 88255274378863047984037892) (lf 1008885487811231760) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745221) (lf 134155384815652) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584211047) (lf 6174670868) (lf 7584211047) (lf 7584211047))) (node (node (lf 756683911430455428) (lf 1008913528579162128) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59927477723173) (lf 7600923341861002149928) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728595) (lf 1004421476776607804) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 1062960569982205988) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 720655664502898824) (lf 95668450951214) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407757334) (lf 100063611781174) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 191321466445852) (lf 828737101985251336) (lf 191321466445852) (lf 191321466445852)) (node (lf 8657969249) (lf 107764085456946) (lf 8657969249) (lf 8657969249))) (node (node (lf 33537050976269) (lf 123158389325896) (lf 33537050976269) (lf 33537050976269)) (node (lf 864795044787617948) (lf 14966390792) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16577798375) (lf 93467883945996) (lf 16577798375) (lf 16577798375)) (node (lf 3506479) (lf 846774591849726002) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1597587) (lf 3244397) (lf 1597587) (lf 1597587)) (node (lf 1384489) (lf 6715389547731715719196) (lf 1384489) (lf 1384489)) (node (lf 12175328513094792527882) (lf 891817740988891178) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1974385) (lf 93463857414180) (lf 1974385) (lf 1974385))) (node (node (lf 1155085) (lf 107212853280796) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852366) (lf 963862687287787560) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16443400389) (lf 972886377539240006) (lf 16443400389) (lf 16443400389)) (node (lf 16846315739) (lf 7305676356389798494246) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946329093) (lf 107214598111286) (lf 1946329093) (lf 1946329093)) (node (lf 35737953558569) (lf 927847084408291392) (lf 35737953558569) (lf 35737953558569)) (node (lf 106390194929471084095471648) (lf 101164197019656) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293443) (lf 127555697705016) (lf 3293443) (lf 3293443))) (node (node (lf 270363) (lf 1008923975214694486) (lf 270363) (lf 270363)) (node (lf 141300197728441) (lf 1044909887320743944) (lf 141300197728441) (lf 141300197728441)) (node (lf 62129453998121) (lf 8560117989505461846028) (lf 62129453998121) (lf 62129453998121)) (node (lf 3440961) (lf 8707709980683172020280) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 3473785) (lf 1105927) (lf 1105927)) (node (lf 101166412513416) (lf 85769960620060) (lf 101166412513416) (lf 101166412513416)) (node (lf 13557596300) (lf 778320) (lf 13557596300) (lf 13557596300)) (node (lf 1990771) (lf 828760191729549348) (lf 1990771) (lf 1990771))) (node (node (lf 10537246853) (lf 864783498371137576) (lf 10537246853) (lf 10537246853)) (node (lf 837769598262853778) (lf 8264979109117012951084) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 135804250415315) (lf 14966030416) (lf 135804250415315) (lf 135804250415315)) (node (lf 137455329968316) (lf 6936804525309719674918) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 14563860617) (lf 963872585778118714) (lf 14563860617) (lf 14563860617)) (node (lf 94905178124558541550665754) (lf 1080981565829988424) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925351) (lf 9002812823478508863496) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 129755526299716) (lf 3490065) (lf 3490065))) (node (node (lf 1826971) (lf 6346382602065745772560) (lf 1826971) (lf 1826971)) (node (lf 1459205866317692932) (lf 105014769303572) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 7181262891) (lf 91265639432212) (lf 7181262891) (lf 7181262891)) (node (lf 3424585) (lf 7453376426261984362564) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1122313) (lf 756694357259911184) (lf 1122313) (lf 1122313)) (node (lf 102816082649227) (lf 8855211866882985787432) (lf 102816082649227) (lf 102816082649227)) (node (lf 1071978770998050958) (lf 891817741525762098) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8121131109) (lf 1098979471933243428) (lf 8121131109) (lf 8121131109))) (node (node (lf 13892706443) (lf 107213927022636) (lf 13892706443) (lf 13892706443)) (node (lf 3825508373) (lf 8855401020266358947884) (lf 3825508373) (lf 3825508373)) (node (lf 51133398278219) (lf 74769206771720) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105535) (lf 11409162282) (lf 2105535) (lf 2105535))) (node (node (lf 6107127827) (lf 1008911876090232867) (lf 6107127827) (lf 6107127827)) (node (lf 35738222026797) (lf 8855419057754612645974) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693605) (lf 8707773004689676255240) (lf 7315693605) (lf 7315693605)) (node (lf 3178789) (lf 15838576720) (lf 3178789) (lf 3178789))) (node (node (lf 15100813469) (lf 7600833256674315042832) (lf 15100813469) (lf 15100813469)) (node (lf 1035941177349128326) (lf 134155384815636) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1639370194860933164) (lf 882803388063301652) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3342673)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 8265069165716397735952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852041) (lf 1004400584578973734) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927759) (lf 127550328897556) (lf 7449927759) (lf 7449927759))) (node (node (lf 5033287691) (lf 107212048367632) (lf 5033287691) (lf 5033287691)) (node (lf 130304812884139) (lf 8855301938875533361192) (lf 130304812884139) (lf 130304812884139)) (node (lf 12470512451469747699730) (lf 1004411581708681284) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 113643491687329514818043960) (lf 129749620490276) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 87970662154376) (lf 963877534318641198) (lf 87970662154376) (lf 87970662154376)) (node (lf 101717107859607) (lf 1008906380142968886) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 1044909887320260616) (lf 778327) (lf 778327)) (node (lf 2105569) (lf 11946131506) (lf 2105569) (lf 2105569))) (node (node (lf 85835946946058649289785356) (lf 13087211592) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516143) (lf 882810539452432392) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 101164465455116) (lf 16040911015) (lf 16040911015)) (node (lf 3424565) (lf 9002893911361545863218) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174537) (lf 8264916049926136627228) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893197963) (lf 12819251250) (lf 13893197963) (lf 13893197963)) (node (lf 13577312605488510992464) (lf 12348489764) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 80999653353768227677749252) (lf 963877533110681628) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384971407) (lf 8855446054063609479208) (lf 131403384971407) (lf 131403384971407)) (node (lf 16376332498) (lf 1062958376529264710) (lf 16376332498) (lf 16376332498)) (node (lf 16846119099) (lf 97867675353126) (lf 16846119099) (lf 16846119099))) (node (node (lf 5838659591) (lf 963877534855512118) (lf 5838659591) (lf 5838659591)) (node (lf 8120705081) (lf 8265123235300205346880) (lf 8120705081) (lf 8120705081)) (node (lf 140752589668512) (lf 9127460872) (lf 140752589668512) (lf 140752589668512)) (node (lf 3178761) (lf 108864268189756) (lf 3178761) (lf 3178761))) (node (node (lf 221207) (lf 117658683899990) (lf 221207) (lf 221207)) (node (lf 1153027620231119008) (lf 1004393985764278284) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 108807751456828358694338600) (lf 294932) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3547567) (lf 1098979471933440056) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617434119) (lf 3219847) (lf 2617434119) (lf 2617434119)) (node (lf 1400875) (lf 963856090218020892) (lf 1400875) (lf 1400875)) (node (lf 1695823) (lf 1564764) (lf 1695823) (lf 1695823)) (node (lf 7718199347) (lf 972875381952888868) (lf 7718199347) (lf 7718199347))) (node (node (lf 1171471) (lf 963877533915988008) (lf 1171471) (lf 1171471)) (node (lf 8929061901273685835922) (lf 8265006130714777223212) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002144061472918) (lf 122609640112210) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1056879) (lf 846767994779959334) (lf 1056879) (lf 1056879))) (node (node (lf 14564139169) (lf 1080966176089964602) (lf 14564139169) (lf 14564139169)) (node (lf 138001394393267) (lf 119854821228616) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990891) (lf 7231970428395444469768) (lf 1990891) (lf 1990891)) (node (lf 3277077) (lf 127556637229126) (lf 3277077) (lf 3277077))) (node (node (lf 1564815) (lf 8855139796094808195088) (lf 1564815) (lf 1564815)) (node (lf 1876165) (lf 105015306240020) (lf 1876165) (lf 1876165)) (node (lf 15906726059) (lf 12616957972) (lf 15906726059) (lf 15906726059)) (node (lf 3244363) (lf 945863679390908484) (lf 3244363) (lf 3244363)))) (node (node (node (lf 40133315338245) (lf 819744752043212816) (lf 40133315338245) (lf 40133315338245)) (node (lf 8633913991695816810658) (lf 8043564134837543878696) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 62127843434569) (lf 1004421476105519154) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 1044938474622779428) (lf 2023543) (lf 2023543))) (node (node (lf 7600842263877932630150) (lf 981879287706239020) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7852236837) (lf 8855446056262632734764) (lf 7852236837) (lf 7852236837)) (node (lf 104576584825608357357961242) (lf 828737101985120264) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056383) (lf 129753781469226) (lf 2056383) (lf 2056383))) (node (node (lf 12550643867) (lf 1080969474624847936) (lf 12550643867) (lf 12550643867)) (node (lf 33539064438813) (lf 8855446081551400173658) (lf 33539064438813) (lf 33539064438813)) (node (lf 15906709733) (lf 76968230027276) (lf 15906709733) (lf 15906709733)) (node (lf 3326245) (lf 127557845188696) (lf 3326245) (lf 3326245))) (node (node (lf 12953329809) (lf 774698308798349328) (lf 12953329809) (lf 12953329809)) (node (lf 48933166964805) (lf 778276) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507057873069) (lf 1044932977064558612) (lf 132507057873069) (lf 132507057873069)) (lf 3293523)))) (node (node (node (node (lf 1138823) (lf 3228003) (lf 1138823) (lf 1138823)) (node (lf 127005338443943) (lf 8855446040869469945872) (lf 127005338443943) (lf 127005338443943)) (node (lf 99135754491495030974873608) (lf 122606687223846) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16175194319) (lf 828753594659684388) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403029131) (lf 878296495806578716) (lf 10403029131) (lf 10403029131)) (node (lf 129754989961386) (lf 981877083783888936) (lf 129754989961386) (lf 129754989961386)) (node (lf 14430134419) (lf 1004421477313478724) (lf 14430134419) (lf 14430134419)) (node (lf 8255332443) (lf 1044953867785797668) (lf 8255332443) (lf 8255332443))) (node (node (lf 5570453523) (lf 1008913530592428078) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 927847081589669952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827031) (lf 8560036922513145774088) (lf 1827031) (lf 1827031)) (node (lf 17248821441) (lf 103366441533496) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914386186381) (lf 981897981551394894) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564847) (lf 1004411577682149384) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266164902) (lf 118756651761676) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359035) (lf 972875382221635634) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3506545) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999397) (lf 864776895194464284) (lf 57728185999397) (lf 57728185999397)) (node (lf 129207314800843) (lf 12617244732) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192107241) (lf 13556596772) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95117487743115) (lf 1008913529384468508) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260750) (lf 8855220876281263800364) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106587207) (lf 122609103142986) (lf 48934106587207) (lf 48934106587207)) (node (lf 17248985325) (lf 108862791794726) (lf 17248985325) (lf 17248985325))) (node (node (lf 1499287) (lf 100066497855542) (lf 1499287) (lf 1499287)) (node (lf 12953526455) (lf 1080969471739166784) (lf 12953526455) (lf 12953526455)) (node (lf 942183) (lf 129751499767816) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 12617220156) (lf 3326217) (lf 3326217))) (node (node (lf 1319067) (lf 1080983768276009050) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 1004400582834143244) (lf 614467) (lf 614467)) (node (lf 1080992019110461608) (lf 111055640756244) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260741) (lf 7305793462074738245692) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208302727) (lf 3408255) (lf 11208302727) (lf 11208302727)) (node (lf 32438747488267) (lf 6715389554328785485864) (lf 32438747488267) (lf 32438747488267)) (node (lf 100948774286038799349235726) (lf 15839256684) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16443662515) (lf 891813885987192868) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723147) (lf 92369916461096) (lf 5301723147) (lf 5301723147)) (node (lf 4094058517) (lf 963864884029227052) (lf 4094058517) (lf 4094058517)) (node (lf 66526963769431) (lf 1044953867785855064) (lf 66526963769431) (lf 66526963769431)) (node (lf 974959) (lf 1062940778772955174) (lf 974959) (lf 974959))) (node (node (lf 118759605141654) (lf 105564055601216) (lf 118759605141654) (lf 118759605141654)) (node (lf 138001260109979) (lf 8265105228598277226574) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 7305793433487435923464) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 118760812511306) (lf 3391773) (lf 3391773))) (node (node (lf 4362346525) (lf 7600815242275805528080) (lf 4362346525) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 107764957872148) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250155) (lf 655380) (lf 16846250155) (lf 16846250155)) (node (lf 3359055) (lf 8560199086184591867974) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79791760605864921497911300) (lf 89619861930000) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 8855256902879259574312) (lf 1417261) (lf 1417261)) (node (lf 62127843434513) (lf 1062972119552196658) (lf 62127843434513) (lf 62127843434513)) (node (lf 7986667575) (lf 1044942872669356068) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907356971112272592904) (lf 1080971124496269356) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 11363716799950965997588) (lf 1080959575597318190) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 999919527894007962) (lf 945830694041583624) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 1958111) (lf 8707691958588081111082) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 105561169879104) (lf 12550627467) (lf 12550627467)) (node (lf 4094009373) (lf 122604673818632) (lf 4094009373) (lf 4094009373)) (node (lf 15906676933) (lf 801717702841630732) (lf 15906676933) (lf 15906676933)) (node (lf 3326247) (lf 15838576732) (lf 3326247) (lf 3326247))) (node (node (lf 303139) (lf 819734305072136208) (lf 303139) (lf 303139)) (node (lf 57729796874311) (lf 107764957872164) (lf 57729796874311) (lf 57729796874311)) (node (lf 1974509) (lf 1044936275599491092) (lf 1974509) (lf 1974509)) (lf 3277145))))) (node (node (node (node (node (lf 90117) (lf 3244381) (lf 90117) (lf 90117)) (node (lf 1400995) (lf 927820693310603280) (lf 1400995) (lf 1400995)) (node (lf 48933703852101) (lf 122610042732580) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941677) (lf 972886377069330452) (lf 1941677) (lf 1941677))) (node (node (lf 9731907717) (lf 981874338628845584) (lf 9731907717) (lf 9731907717)) (node (lf 59927477723179) (lf 8855274917277769089064) (lf 59927477723179) (lf 59927477723179)) (node (lf 12396644407632502259728) (lf 1099000916973879352) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577650871) (lf 1044943972181000228) (lf 16577650871) (lf 16577650871))) (node (node (lf 79724190736521) (lf 878304193596047406) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424633159703) (lf 963870381587365942) (lf 65424633159703) (lf 65424633159703)) (node (lf 191321466445914) (lf 747672307484622856) (lf 191321466445914) (lf 191321466445914)) (node (lf 8658034801) (lf 8707836073776157229098) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129237069845) (lf 117660831105096) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953559213) (lf 1004393985495842824) (lf 12953559213) (lf 12953559213)) (node (lf 7986798631) (lf 1098955282677268492) (lf 7986798631) (lf 7986798631)) (node (lf 3359023) (lf 7969822200036403380274) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 756690504137375772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 50033081278475) (lf 1099000915765919782) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911023) (lf 11408850980) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 864780749122306076) (lf 13624369291) (lf 13624369291)) (node (lf 1433647) (lf 8855364989270316662824) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 108864469598278) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2056427) (lf 1062977062656868388) (lf 2056427) (lf 2056427))) (node (node (lf 14161436819) (lf 864791194952532022) (lf 14161436819) (lf 14161436819)) (node (lf 4362543159) (lf 105561169920064) (lf 4362543159) (lf 4362543159)) (node (lf 53332555800609) (lf 7453250292487068925960) (lf 53332555800609) (lf 53332555800609)) (node (lf 3227907) (lf 115461069619256) (lf 3227907) (lf 3227907))) (node (node (lf 846764701413228684) (lf 113260637388878) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11806492703664705601568) (lf 1004418174752014344) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 62129454227529) (lf 6936804511016068513804) (lf 62129454227529) (lf 62129454227529)) (node (lf 3350935) (lf 7231970454783723536440) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160359) (lf 981870486714122268) (lf 128105521160359) (lf 128105521160359)) (node (lf 15906463885) (lf 14966898758) (lf 15906463885) (lf 15906463885)) (node (lf 140753663541484) (lf 15570108452) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 95118293082253) (lf 819747502097350696) (lf 95118293082253) (lf 95118293082253)) (node (lf 102816619585683) (lf 8855256905078282829868) (lf 102816619585683) (lf 102816619585683)) (node (lf 103367511432038939215151174) (lf 122609640030288) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058959936815292) (lf 127554489745446) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 14429642887) (lf 107214866546746) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487979) (lf 113257751363656) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 7748434226463977652232) (lf 1990885) (lf 1990885)) (node (lf 3375377) (lf 13153992772) (lf 3375377) (lf 3375377))) (node (node (lf 1269911) (lf 123158389522528) (lf 1269911) (lf 1269911)) (node (lf 1728707) (lf 1062972117002059788) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 127550328438804) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 1044938474622943292) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355901063) (lf 105564055560256) (lf 13355901063) (lf 13355901063)) (node (lf 96218878664843) (lf 7895981175048344272936) (lf 96218878664843) (lf 96218878664843)) (node (lf 131405532717199) (lf 860290894866645042) (lf 131405532717199) (lf 131405532717199)) (node (lf 16309182643) (lf 101161244229668) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 864785697394393132) (lf 11745239183) (lf 11745239183)) (node (lf 4094107685) (lf 8855364991469339918380) (lf 4094107685) (lf 4094107685)) (node (lf 1777879) (lf 630578717038575624) (lf 1777879) (lf 1777879)) (node (lf 2105591) (lf 107763548586026) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 963877535526600768) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 1008919574282502222) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 891787499184635912) (lf 7047258149) (lf 7047258149)) (node (lf 3473695) (lf 14496235600) (lf 3473695) (lf 3473695))) (node (node (lf 1319069) (lf 6862963493724590800912) (lf 1319069) (lf 1319069)) (node (lf 127007486173319) (lf 122609640030228) (lf 127007486173319) (lf 127007486173319)) (node (lf 1639371844329750628) (lf 15838576660) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3178833) (lf 118753430536272) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 1080943082922901520) (lf 1368103) (lf 1368103)) (node (lf 48933166948361) (lf 1004396186532397094) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211023) (lf 134148203872276) (lf 7584211023) (lf 7584211023))) (node (node (lf 1138699) (lf 1080953530431176720) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 7896071247040891846696) (lf 59926403915789) (lf 59926403915789)) (node (lf 63228026216531) (lf 1099000917242314812) (lf 63228026216531) (lf 63228026216531)) (node (lf 113643749955258445950943320) (lf 1098989367538040868) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 79724123619464) (lf 107214061240366) (lf 79724123619464) (lf 79724123619464)) (node (lf 101717107957927) (lf 8265069186607118663734) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 846751500763168776) (lf 1826911) (lf 1826911)) (node (lf 8657969217) (lf 111062620389426) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129237020685) (lf 131952334995528) (lf 51129237020685) (lf 51129237020685)) (node (lf 532543) (lf 860285394489851912) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 765688907835981836) (lf 15638257863) (lf 15638257863)) (node (lf 3522863) (lf 7969840214434912895026) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7158066364012550996100) (lf 3309933) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31338833174565) (lf 7084324429206577840156) (lf 31338833174565) (lf 31338833174565)) (node (lf 12175328519691862294538) (lf 105014769614890) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 62129722695761) (lf 972870983906312228) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 15944059559947) (lf 927831143905607708) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142328850567594819598) (lf 8265123222106065813544) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443449541) (lf 1004421477447696454) (lf 16443449541) (lf 16443449541)) (node (lf 16846315707) (lf 7453250308979743342630) (lf 16846315707) (lf 16846315707))) (node (node (lf 1243008891726479364) (lf 927841589735833654) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 66524816023607) (lf 8043744292016778559552) (lf 66524816023607) (lf 66524816023607)) (node (lf 106390194929471083827036192) (lf 103363220307976) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3318163) (lf 129754720993336) (lf 3318163) (lf 3318163))) (node (node (lf 270359) (lf 1008923977362178134) (lf 270359) (lf 270359)) (node (lf 869299194305118368) (lf 1062954524547579912) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66527500509225) (lf 9002839847275296391180) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473729) (lf 9002902921859335503928) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617319431) (lf 3506553) (lf 2617319431) (lf 2617319431)) (node (lf 127555698237606) (lf 8043708243428550230044) (lf 127555698237606) (lf 127555698237606)) (node (lf 15839346828) (lf 14966997074) (lf 15839346828) (lf 15839346828)) (node (lf 7852679251) (lf 882803388063301668) (lf 7852679251) (lf 7852679251))) (node (node (lf 11610988677) (lf 864783491928686632) (lf 11610988677) (lf 11610988677)) (node (lf 1089973376620322978) (lf 864785691287486508) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798002144061571270) (lf 129757338239056) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140753864851644) (lf 7305739406784581795878) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 14564139159) (lf 981886984287633466) (lf 14564139159) (lf 14564139159)) (node (lf 94905178124558541550600218) (lf 117655797940296) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 6936804508817045258248) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 134153572876356) (lf 3522833) (lf 3522833))) (node (node (lf 1237135) (lf 7084252365015470014480) (lf 1237135) (lf 1237135)) (node (lf 11953940559313576148996) (lf 1564692) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040960235) (lf 11408850964) (lf 16040960235) (lf 16040960235)) (node (lf 3457353) (lf 891820483728162884) (lf 3457353) (lf 3457353)))) (node (node (node (lf 22541129293831) (lf 774708755769425936) (lf 22541129293831) (lf 22541129293831)) (node (lf 129205167055019) (lf 774711502937882664) (lf 129205167055019) (lf 129205167055019)) (node (lf 1071978770998018190) (lf 1004411580500721714) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1675405039932162148) (lf 103359462211620) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 11745222791) (lf 927836092177694764) (lf 11745222791) (lf 11745222791)) (node (lf 7852204069) (lf 963864886311043116) (lf 7852204069) (lf 7852204069)) (node (lf 67626206978123) (lf 765686706262409224) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056439) (lf 115460130095146) (lf 2056439) (lf 2056439))) (node (node (lf 6107389979) (lf 1008911880586788928) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 981902374564741206) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852564549) (lf 945830694042075144) (lf 7852564549) (lf 7852564549)) (node (lf 3195173) (lf 16375513168) (lf 3195173) (lf 3195173))) (node (node (lf 1319057) (lf 8043555114444149587984) (lf 1319057) (lf 1319057)) (node (lf 1035945575395639430) (lf 122606686879780) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1639371844329701420) (lf 891810587452260372) (lf 1639371844329701420) (lf 1639371844329701420)) (lf 3162451)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 8855364976076177129488) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 1004410480183771174) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449731119) (lf 129749620588564) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885902347) (lf 774704900767768604) (lf 2885902347) (lf 2885902347)) (node (lf 130303739125901) (lf 864783495485456424) (lf 130303739125901) (lf 130303739125901)) (node (lf 12470512453668770955282) (lf 1004413780731969604) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 113643749955258445145505848) (lf 134148203872292) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1204243) (lf 981880387217866798) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 864793387868880954) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 1098953083654012936) (lf 778319) (lf 778319)) (node (lf 2105537) (lf 127555295051826) (lf 2105537) (lf 2105537))) (node (node (lf 85837127537679366701088780) (lf 963883580894396494) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581247) (lf 882780300131205128) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 103363488743436) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 9002902918560800620594) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3441009) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999399) (lf 8855211860285916020764) (lf 57728185999399) (lf 57728185999399)) (node (lf 15772377291) (lf 14966734898) (lf 15772377291) (lf 15772377291)) (node (lf 13577380161132323242064) (lf 12616957988) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9887580933094851559428) (lf 981874339434151964) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131403384938639) (lf 1008898683561574440) (lf 131403384938639) (lf 131403384938639)) (node (lf 16376283332) (lf 1062972120894373958) (lf 16376283332) (lf 16376283332)) (node (lf 16846332141) (lf 101166210285606) (lf 16846332141) (lf 16846332141))) (node (node (lf 5838921751) (lf 981891933365026870) (lf 5838921751) (lf 5838921751)) (node (lf 8120639529) (lf 981890279936835648) (lf 8120639529) (lf 8120639529)) (node (lf 1153045214564909216) (lf 118756383326216) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3211529) (lf 111063291478076) (lf 3211529) (lf 3211529))) (node (node (lf 221199) (lf 117660831383638) (lf 221199) (lf 221199)) (node (lf 1597507) (lf 860280996711710732) (lf 1597507) (lf 1597507)) (node (lf 132506789404841) (lf 97859890610196) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178821) (lf 1044936275599786040) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4765048839) (lf 3416479) (lf 4765048839) (lf 4765048839)) (node (lf 32438747504683) (lf 8855446047466539712540) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535523139655) (lf 1826908) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577896691) (lf 1044932977064558628) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140973575) (lf 1008898686447255592) (lf 1140973575) (lf 1140973575)) (node (lf 3825623077) (lf 8855301941074556616748) (lf 3825623077) (lf 3825623077)) (node (lf 9076798001593970114710) (lf 1062972121699680338) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056863) (lf 846767995585265702) (lf 1056863) (lf 1056863))) (node (node (lf 14564139145) (lf 102265521111098) (lf 14564139145) (lf 14564139145)) (node (lf 103916399583387) (lf 1080987063388209224) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925315) (lf 7305757404690416893960) (lf 1925315) (lf 1925315)) (node (lf 3293461) (lf 129755660517446) (lf 3293461) (lf 3293461))) (node (node (lf 1826959) (lf 6862945479326081286160) (lf 1826959) (lf 1826959)) (node (lf 1613957) (lf 122607492284436) (lf 1613957) (lf 1613957)) (node (lf 16040943819) (lf 13153894420) (lf 16040943819) (lf 16040943819)) (node (lf 3260747) (lf 1044942872669454404) (lf 3260747) (lf 3260747)))) (node (node (node (lf 40134926016521) (lf 837759150552727568) (lf 40134926016521) (lf 40134926016521)) (node (lf 8633859947400709554314) (lf 8855220874082240544808) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535523123217) (lf 122607492628530) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121147495) (lf 891820483057057828) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 1008900885470511148) (lf 1187857) (lf 1187857)) (node (lf 7852236821) (lf 1008900882584829996) (lf 7852236821) (lf 7852236821)) (node (lf 104576584825608357357895706) (lf 882780298318872584) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023663) (lf 134151828045866) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 1080971125838446656) (lf 14698127515) (lf 14698127515)) (node (lf 4362575917) (lf 1008926171352268890) (lf 4362575917) (lf 4362575917)) (node (lf 16443580645) (lf 9395404812) (lf 16443580645) (lf 16443580645)) (node (lf 3162407) (lf 129756868477016) (lf 3162407) (lf 3162407))) (node (node (lf 15100813457) (lf 7084369458605781860368) (lf 15100813457) (lf 15100813457)) (node (lf 57729259987013) (lf 1826852) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941739) (lf 1098976173398310932) (lf 1941739) (lf 1941739)) (lf 3359063)))) (node (node (node (node (lf 1204359) (lf 3260771) (lf 1204359) (lf 1204359)) (node (lf 127005875314855) (lf 1080943083460100112) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877768) (lf 1004418176765280294) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175194287) (lf 846767993437601828) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476770955) (lf 783715955829489692) (lf 11476770955) (lf 11476770955)) (node (lf 129753983303820) (lf 1008898681950765096) (lf 129753983303820) (lf 129753983303820)) (node (lf 16309248211) (lf 107758314094655) (lf 16309248211) (lf 16309248211)) (node (lf 8255332411) (lf 1062968266563715108) (lf 8255332411) (lf 8255332411))) (node (node (lf 12013723795) (lf 1080959579020197934) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 963875879145504832) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827023) (lf 8707610875103090622472) (lf 1827023) (lf 1827023)) (node (lf 3162371) (lf 107764488110136) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 1008919577168183374) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581121) (lf 909832137216704520) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 9395994636) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 8560262125584258891826) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3539313) (lf 2483200005) (lf 2483200005)) (node (lf 57727112224777) (lf 8265006121918684200988) (lf 57727112224777) (lf 57727112224777)) (node (lf 129206509461643) (lf 14966816828) (lf 129206509461643) (lf 129206509461643)) (node (lf 141303419347177) (lf 655396) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9731940491) (lf 1080953531236483100) (lf 9731940491) (lf 9731940491)) (node (lf 1071961176664227982) (lf 7084369473998944649260) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254343) (lf 1004418179181199434) (lf 65426915254343) (lf 65426915254343)) (node (lf 17248985277) (lf 111061815083046) (lf 17248985277) (lf 17248985277))) (node (node (lf 1761431) (lf 107214598504502) (lf 1761431) (lf 1761431)) (node (lf 12416639145) (lf 963883575726948424) (lf 12416639145) (lf 12416639145)) (node (lf 942187) (lf 134149546344456) (lf 942187) (lf 942187)) (node (lf 3178765) (lf 127555966140476) (lf 3178765) (lf 3178765))) (node (node (lf 1319063) (lf 119859854639194) (lf 1319063) (lf 1319063)) (node (lf 680003) (lf 1004413776973873164) (lf 680003) (lf 680003)) (node (lf 1080992019110461608) (lf 5369004052) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3293509) (lf 882808886426894396) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (node (lf 58827831894059) (lf 6862963506918730334248) (lf 58827831894059) (lf 58827831894059)) (node (lf 100949364644900102929465358) (lf 16376127604) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16577880275) (lf 909828284765110308) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301723143) (lf 107213658980392) (lf 5301723143) (lf 5301723143)) (node (lf 7852236851) (lf 1008900880974020652) (lf 7852236851) (lf 7852236851)) (node (lf 66526426882121) (lf 1062972122102333528) (lf 66526426882121) (lf 66526426882121)) (node (lf 974943) (lf 9003056034351061729318) (lf 974943) (lf 974943))) (node (node (lf 118759605059720) (lf 105557948653632) (lf 118759605059720) (lf 118759605059720)) (node (lf 7010609527555859234970) (lf 8855401038958056620110) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 882780299124572168) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473693) (lf 127556905664586) (lf 3473693) (lf 3473693))) (node (node (lf 6509830173) (lf 7895963147455695224848) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821732469624815622) (lf 122608700391444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 14093533204) (lf 15772246187) (lf 15772246187)) (node (lf 3440975) (lf 1044943972181082182) (lf 3440975) (lf 3440975)))) (node (node (node (lf 9740205152082650513412) (lf 107212047974416) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 33538124898341) (lf 819747499211669544) (lf 33538124898341) (lf 33538124898341)) (node (lf 62128917192777) (lf 1098983324385181746) (lf 62128917192777) (lf 62128917192777)) (node (lf 16577880279) (lf 1062957271447273508) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035389073414974177288) (lf 94568939716652) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1499191) (lf 864791188845625398) (lf 1499191) (lf 1499191)) (node (lf 1126021967331868826) (lf 972852292208459784) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1958079) (lf 846770193803214890) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 107215269593152) (lf 14698111115) (lf 14698111115)) (node (lf 12953559227) (lf 122606687084582) (lf 12953559227) (lf 12953559227)) (node (lf 16443547845) (lf 828739301008506892) (lf 16443547845) (lf 16443547845)) (node (lf 3424553) (lf 129757942218856) (lf 3424553) (lf 3424553))) (node (node (lf 319523) (lf 864770298124697616) (lf 319523) (lf 319523)) (node (lf 44535120453641) (lf 122608700391460) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175177901) (lf 103359462211604) (lf 16175177901) (lf 16175177901)) (lf 3359067))))) (node (node (node (node (node (lf 548869) (lf 3277149) (lf 548869) (lf 548869)) (node (lf 1466531) (lf 963849490866438160) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 14966030372) (lf 57729796874309) (lf 57729796874309)) (node (lf 1957999) (lf 1098987168514752532) (lf 1957999) (lf 1957999))) (node (node (lf 11342520453) (lf 981891930814890000) (lf 11342520453) (lf 11342520453)) (node (lf 59926403964941) (lf 837761897721184296) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396716465226540187664) (lf 1004410481660166204) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1112522164304265398) (lf 1062958370958917668) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 88520417976457) (lf 864786796906020910) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855654) (lf 1008906378532159542) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1567305453124927516) (lf 9127100424) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 8658034785) (lf 101167015591986) (lf 8658034785) (lf 8658034785))) (node (node (lf 51129237069837) (lf 119859854393416) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953559197) (lf 860280996443275272) (lf 12953559197) (lf 12953559197)) (node (lf 6912794663) (lf 91268860657676) (lf 6912794663) (lf 6912794663)) (node (lf 3408175) (lf 8707691962986127622194) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1597579) (lf 3178861) (lf 1597579) (lf 1597579)) (node (lf 8486322021408760414342) (lf 8855193845887406506012) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12175328519692063694914) (lf 12819185706) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040714415) (lf 828755793682972708) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624500363) (lf 878307490923020316) (lf 13624500363) (lf 13624500363)) (node (lf 25841409253391) (lf 927833890268758056) (lf 25841409253391) (lf 25841409253391)) (node (lf 14564352197) (lf 122608834707526) (lf 14564352197) (lf 14564352197)) (node (lf 2056411) (lf 1099005860212703268) (lf 2056411) (lf 2056411))) (node (node (lf 945853788618670227) (lf 878307492667850806) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 3825655849) (lf 8265069192104676802624) (lf 3825655849) (lf 3825655849)) (node (lf 106389051217826615441096736) (lf 765686708812726280) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3260675) (lf 118759604551736) (lf 3260675) (lf 3260675))) (node (node (lf 103364630364300) (lf 113262784872526) (lf 103364630364300) (lf 103364630364300)) (node (lf 11806492703664705568800) (lf 972852292678778888) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66528037642313) (lf 7305739392490930634764) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375425) (lf 846777891189915704) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 128104447402121) (lf 1008892084880998428) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906414733) (lf 13557555274) (lf 15906414733) (lf 15906414733)) (node (lf 140753663541480) (lf 15838576676) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10537279629) (lf 837761900606865448) (lf 10537279629) (lf 10537279629)) (node (lf 133603213631667) (lf 819749698234925100) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038939215052822) (lf 122610042732624) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140754267570364) (lf 129753513033766) (lf 140754267570364) (lf 140754267570364))) (node (node (lf 14429905047) (lf 927843788759089210) (lf 14429905047) (lf 14429905047)) (node (lf 32439015923739) (lf 981902372551442504) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 7969795155348894924808) (lf 1876163) (lf 1876163)) (node (lf 3408145) (lf 118760409858116) (lf 3408145) (lf 3408145))) (node (node (lf 1269903) (lf 131952335061104) (lf 1269903) (lf 1269903)) (node (lf 1613893) (lf 12818087956) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 134148203511828) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 1098981670956695612) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13356032135) (lf 734172510832263184) (lf 13356032135) (lf 13356032135)) (node (lf 129204361732267) (lf 8043555127638289121320) (lf 129204361732267) (lf 129204361732267)) (node (lf 1071978770998051014) (lf 882810542271004722) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2007157) (lf 1044936275599491108) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 878307491996762156) (lf 13892722831) (lf 13892722831)) (node (lf 4094107669) (lf 927836089292013612) (lf 4094107669) (lf 4094107669)) (node (lf 15101272279) (lf 76974940848136) (lf 15101272279) (lf 15101272279)) (node (lf 2105583) (lf 108863060230186) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 981890282822516800) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 1080977168320561230) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 8560181037701221892104) (lf 7852630117) (lf 7852630117)) (node (lf 3490079) (lf 753744) (lf 3490079) (lf 3490079))) (node (node (lf 10805813393) (lf 7084324422609508073488) (lf 10805813393) (lf 10805813393)) (node (lf 1035945575865442498) (lf 129755190755348) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 13429734148749317144620) (lf 16375513108) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3211601) (lf 9003074085033454960744) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 79172890853392) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729259970569) (lf 12819152934) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584210991) (lf 118753430536212) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885787659) (lf 1080971122617221136) (lf 2885787659) (lf 2885787659)) (node (lf 59927477723149) (lf 8043645199630836695080) (lf 59927477723149) (lf 59927477723149)) (node (lf 63227757748243) (lf 891820491177246788) (lf 63227757748243) (lf 63227757748243)) (node (lf 113643749955258445950943288) (lf 118753162035236) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 87970662170764) (lf 927837191689322542) (lf 87970662170764) (lf 87970662170764)) (node (lf 101717107957911) (lf 8265105215404137693238) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 882780298319003656) (lf 794719) (lf 794719)) (node (lf 8657838145) (lf 11946033202) (lf 8657838145) (lf 8657838145))) (node (node (lf 51131384569877) (lf 131954482479176) (lf 51131384569877) (lf 51131384569877)) (node (lf 516155) (lf 1004400582565707784) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 7969759128750899150860) (lf 15638257831) (lf 15638257831)) (node (lf 3375413) (lf 8560136024794692288562) (lf 3375413) (lf 3375413)))) (node (node (node (lf 872488965) (lf 3342701) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 774704902646890524) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698537163) (lf 122606955659306) (lf 14698537163) (lf 14698537163)) (node (lf 111225898279995991999184976) (lf 1062942977795899428) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 15944059559941) (lf 927848736091652124) (lf 15944059559941) (lf 15944059559941)) (node (lf 96218744414351) (lf 8855419032465845207080) (lf 96218744414351) (lf 96218744414351)) (node (lf 134154915823812) (lf 1044943978019749958) (lf 134154915823812) (lf 134154915823812)) (node (lf 16846250203) (lf 765703201487142950) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237015) (lf 927848737836482614) (lf 1237015) (lf 1237015)) (node (lf 66524279136297) (lf 8855401031261475225664) (lf 66524279136297) (lf 66524279136297)) (node (lf 140752589668568) (lf 107761266884616) (lf 140752589668568) (lf 140752589668568)) (node (lf 3326211) (lf 134152767569976) (lf 3326211) (lf 3326211))) (node (node (lf 270351) (lf 1080981569252753494) (lf 270351) (lf 270351)) (node (lf 9445602264933595545760) (lf 1099000913752653832) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 108807751488355205487820840) (lf 1062926485121794060) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506497) (lf 9002920936257845018680) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764803079) (lf 3539321) (lf 4764803079) (lf 4764803079)) (node (lf 127554691580040) (lf 8265069172313467502620) (lf 127554691580040) (lf 127554691580040)) (node (lf 129755929673868) (lf 14497079384) (lf 129755929673868) (lf 129755929673868)) (node (lf 7986896947) (lf 891810587452260388) (lf 7986896947) (lf 7986896947))) (node (node (lf 11611119757) (lf 878307491728326696) (lf 11611119757) (lf 11611119757)) (node (lf 1089971177395601554) (lf 7600923344060025405484) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8191327264458147414166) (lf 134155384815696) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1056891) (lf 8560118003799113007142) (lf 1056891) (lf 1056891))) (node (node (lf 12416458889) (lf 1008908582051905594) (lf 12416458889) (lf 12416458889)) (node (lf 103916399648939) (lf 1008926169741606984) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892547) (lf 8560117987306438590472) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 13288210502) (lf 3178773) (lf 3178773))) (node (node (lf 1564823) (lf 702640711539064848) (lf 1564823) (lf 1564823)) (node (lf 11953940559313576148996) (lf 778260) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846266603) (lf 11945787412) (lf 16846266603) (lf 16846266603)) (node (lf 3162443) (lf 891820484533469252) (lf 3162443) (lf 3162443)))) (node (node (node (lf 40133315338247) (lf 878296495001272336) (lf 40133315338247) (lf 40133315338247)) (node (lf 129205167022219) (lf 7084333443002902364200) (lf 129205167022219) (lf 129205167022219)) (node (lf 8781650092016033906830) (lf 1004413779524010034) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007283) (lf 972880879511109668) (lf 2007283) (lf 2007283))) (node (node (lf 13892706439) (lf 963864889196724268) (lf 13892706439) (lf 13892706439)) (node (lf 7852204053) (lf 8265123224305089069100) (lf 7852204053) (lf 7852204053)) (node (lf 51133398212635) (lf 9126969352) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056431) (lf 118758665027626) (lf 2056431) (lf 2056431))) (node (node (lf 10537361555) (lf 1008911876090257472) (lf 10537361555) (lf 10537361555)) (node (lf 4094124077) (lf 8855446079352376918102) (lf 4094124077) (lf 4094124077)) (node (lf 7852564517) (lf 1044909887320621064) (lf 7852564517) (lf 7852564517)) (node (lf 3227941) (lf 127557442535506) (lf 3227941) (lf 3227941))) (node (node (lf 1581217) (lf 8264916043329066860560) (lf 1581217) (lf 1581217)) (node (lf 8486466157489704943750) (lf 122606955348004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175177963) (lf 97861903990804) (lf 16175177963) (lf 16175177963)) (lf 3227987)))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (node (lf 100617059377319) (lf 927820696129224720) (lf 100617059377319) (lf 100617059377319)) (node (lf 57730333745161) (lf 1004411579695415334) (lf 57730333745161) (lf 57730333745161)) (node (lf 16175194347) (lf 1099005860212703252) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033517067) (lf 774708756574732316) (lf 5033517067) (lf 5033517067)) (node (lf 130304812884109) (lf 927833887450136616) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698602707) (lf 1004418178778546244) (lf 14698602707) (lf 14698602707)) (node (lf 113643749955257345633878072) (lf 1098993765584617508) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3422724115) (lf 981891932828155950) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 864793391090106426) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843423) (lf 91268592222216) (lf 1843423) (lf 1843423)) (node (lf 17248952545) (lf 129754318340146) (lf 17248952545) (lf 17248952545))) (node (node (lf 85837127663781805736280084) (lf 963883583041880142) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564859) (lf 1004410478170505224) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 107761535320076) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 97862709542962) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3457393) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 774704905868115996) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698504331) (lf 14966784056) (lf 14698504331) (lf 14698504331)) (node (lf 13577380161132323209296) (lf 13153894436) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9887652990688889487364) (lf 981891931620196380) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 855780147877691534) (lf 1080956277599633448) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16376332484) (lf 1098987173548294214) (lf 16376332484) (lf 16376332484)) (node (lf 16846332093) (lf 103365233573926) (lf 16846332093) (lf 16846332093))) (node (node (lf 1237139) (lf 1008906383028650038) (lf 1237139) (lf 1237139)) (node (lf 66524816023593) (lf 8855446067257749012544) (lf 66524816023593) (lf 66524816023593)) (node (lf 876645) (lf 9127559176) (lf 876645) (lf 876645)) (node (lf 3260681) (lf 12617121852) (lf 3260681) (lf 3260681))) (node (node (lf 188431) (lf 1008926174237950042) (lf 188431) (lf 188431)) (node (lf 565315) (lf 1004396184787566604) (lf 565315) (lf 565315)) (node (lf 132506789388457) (lf 107756703219732) (lf 132506789388457) (lf 132506789388457)) (node (lf 3195205) (lf 1098979471933538360) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9597689991) (lf 3359103) (lf 9597689991) (lf 9597689991)) (node (lf 25841543503883) (lf 1080949680529866780) (lf 25841543503883) (lf 25841543503883)) (node (lf 61028197556295) (lf 15570821224) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846332147) (lf 1098976173398310948) (lf 16846332147) (lf 16846332147))) (node (node (lf 3154255887) (lf 1008913530189774888) (lf 3154255887) (lf 3154255887)) (node (lf 3825623061) (lf 864785694508711980) (lf 3825623061) (lf 3825623061)) (node (lf 1777753) (lf 1099000918718709842) (lf 1777753) (lf 1777753)) (node (lf 1007735) (lf 8560136018197622521894) (lf 1007735) (lf 1007735))) (node (node (lf 101165808402568) (lf 107214866939962) (lf 101165808402568) (lf 101165808402568)) (node (lf 138001394393259) (lf 123153356161096) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925283) (lf 846751502105542664) (lf 1925283) (lf 1925283)) (node (lf 3326229) (lf 134153707094086) (lf 3326229) (lf 3326229))) (node (node (lf 8191210140627507527822) (lf 7084306408210998558736) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1630279) (lf 105015708942356) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 13288128532) (lf 16040943787) (lf 16040943787)) (node (lf 3293515) (lf 945863680062013508) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740061023700435124228) (lf 864780748316999696) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633913990596238000266) (lf 7084369471799921393704) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 62128917192783) (lf 1044940128856637490) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121147479) (lf 107757508788260) (lf 8121147479) (lf 8121147479))) (node (node (lf 44531361882121) (lf 1008913530458210348) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852040213) (lf 1080958476622889004) (lf 7852040213) (lf 7852040213)) (node (lf 120410684874907) (lf 909801896485748744) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023647) (lf 6789203553321033809962) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 105561169854499) (lf 12550627475) (lf 12550627475)) (node (lf 4362575901) (lf 1080983765390327898) (lf 4362575901) (lf 4362575901)) (node (lf 15638241477) (lf 828739301008375820) (lf 15638241477) (lf 15638241477)) (node (lf 3211559) (lf 134154915053656) (lf 3211559) (lf 3211559))) (node (node (lf 15101075617) (lf 819734301850910736) (lf 15101075617) (lf 15101075617)) (node (lf 40136939708425) (lf 122607492284452) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726061) (lf 846777889042399252) (lf 15906726061) (lf 15906726061)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3309923) (lf 1335431) (lf 1335431)) (node (lf 100617059360903) (lf 6346436651858344083484) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135754527527676485861384) (lf 1004421475300212774) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040943823) (lf 1044926379994693668) (lf 16040943823) (lf 16040943823))) (node (node (lf 13624254603) (lf 878297595318222876) (lf 13624254603) (lf 13624254603)) (node (lf 1062952877763674252) (lf 1080956277062434856) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14698569875) (lf 1044942872669577284) (lf 14698569875) (lf 14698569875)) (node (lf 8255266875) (lf 127550328897572) (lf 8255266875) (lf 8255266875))) (node (node (lf 14161207443) (lf 95668451344430) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 981890277923422272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843297) (lf 93467615510536) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 108863999754296) (lf 3187075) (lf 3187075))) (node (node (lf 846764701413228684) (lf 1008919579315667022) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11806208975238779568160) (lf 1004413776705437704) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 62129454243881) (lf 127552744914956) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440955) (lf 1044932977064902706) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999369) (lf 864776898415689756) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058124478159274122) (lf 13154902084) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1153054011731837160) (lf 14093533220) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537246859) (lf 107212853674012) (lf 10537246859) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 819749695013699628) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48934106488855) (lf 1004421477716131914) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248919741) (lf 11140726822) (lf 17248919741) (lf 17248919741))) (node (node (lf 12282159251) (lf 864793393975787578) (lf 12282159251) (lf 12282159251)) (node (lf 12953526441) (lf 981897974504865864) (lf 12953526441) (lf 12953526441)) (node (lf 106994141370981130044981282) (lf 7231925392399170682888) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244301) (lf 129754989428796) (lf 3244301) (lf 3244301))) (node (node (lf 1319055) (lf 1080987066810892384) (lf 1319055) (lf 1319055)) (node (lf 1614019) (lf 122604942393356) (lf 1614019) (lf 1614019)) (node (lf 128108541542568) (lf 115454224138260) (lf 128108541542568) (lf 128108541542568)) (node (lf 3342661) (lf 8560172059089269456956) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 3506559) (lf 11208351879) (lf 11208351879)) (node (lf 90068884478223274941366282) (lf 7084324435803647606824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100949364644900102929432590) (lf 16375513183) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577880243) (lf 101160438923300) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 783720904101576748) (lf 5301985295) (lf 5301985295)) (node (lf 3422855189) (lf 1080958476085690412) (lf 3422855189) (lf 3422855189)) (node (lf 66526963769417) (lf 129757338239068) (lf 66526963769417) (lf 66526963769417)) (node (lf 909407) (lf 97867943788586) (lf 909407) (lf 909407))) (node (node (lf 972878685320429704) (lf 107215269199936) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9224227824150620029098) (lf 8265123242996786741326) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315726437) (lf 8560172030501967134728) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 129755928952906) (lf 3490077) (lf 3490077))) (node (node (lf 4362346513) (lf 8264898028930557345808) (lf 4362346513) (lf 4362346513)) (node (lf 98531217821735768159698950) (lf 122608834625556) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9224444023324234301610) (lf 14496235540) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3457359) (lf 111056849076298) (lf 3457359) (lf 3457359)))) (node (node (node (lf 9740205152083120300036) (lf 927831143100301328) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 24741897609229) (lf 7084387486198430908456) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750363153) (lf 1099000916571226162) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880247) (lf 1098986069003108388) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389081661512728588) (lf 107213927415852) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 31339772796967) (lf 8265006136212335362102) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126021967331803290) (lf 74772964868104) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1827007) (lf 8707755008982864412714) (lf 1827007) (lf 1827007))) (node (node (lf 14698373275) (lf 113260637044808) (lf 14698373275) (lf 14698373275)) (node (lf 103916399599773) (lf 1004379691844468744) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892455) (lf 882782497342259212) (lf 1892455) (lf 1892455)) (node (lf 3457321) (lf 134155988795496) (lf 3457321) (lf 3457321))) (node (node (lf 352291) (lf 8265006115321614434320) (lf 352291) (lf 352291)) (node (lf 57730333745223) (lf 122609103093796) (lf 57730333745223) (lf 57730333745223)) (node (lf 16175177901) (lf 972880879511109652) (lf 16175177901) (lf 16175177901)) (lf 3391835))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 3020234789) (lf 981863889644355600) (lf 3020234789) (lf 3020234789)) (node (lf 44535120437257) (lf 129757338239012) (lf 44535120437257) (lf 44535120437257)) (node (lf 7584211051) (lf 118753162035220) (lf 7584211051) (lf 7584211051))) (node (node (lf 11342585993) (lf 1008895936393117712) (lf 11342585993) (lf 11342585993)) (node (lf 33538124849165) (lf 864783492264230952) (lf 33538124849165) (lf 33538124849165)) (node (lf 12396716473473078722576) (lf 1004411581171810364) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 66528306077785) (lf 1098987168514752548) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 720655664502898824) (lf 878307492130979886) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 1080963973643829302) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 191321265094684) (lf 801715503818375176) (lf 191321265094684) (lf 191321265094684)) (node (lf 8658034753) (lf 103366038880306) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129505521685) (lf 123156241842248) (lf 51129505521685) (lf 51129505521685)) (node (lf 12684992669) (lf 12818907144) (lf 12684992669) (lf 12684992669)) (node (lf 16040927463) (lf 747674510131773452) (lf 16040927463) (lf 16040927463)) (node (lf 3457327) (lf 9002839868166017318962) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1335443) (lf 3195245) (lf 1335443) (lf 1335443)) (node (lf 8486322024707295297670) (lf 756690507358601244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175256455500754599946) (lf 860285396771553322) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8855513644349823500462) (lf 909820588183601188) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7453250302387237781643) (lf 89620667236380) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 8265105207707556298792) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443449555) (lf 1004418178912763974) (lf 16443449555) (lf 16443449555)) (node (lf 2056379) (lf 93469628776486) (lf 2056379) (lf 2056379))) (node (node (lf 1946329107) (lf 100066497462326) (lf 1946329107) (lf 1946329107)) (node (lf 8120639543) (lf 8855365002464456196160) (lf 8120639543) (lf 8120639543)) (node (lf 106390194929471084095537184) (lf 97865662087176) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3285391) (lf 12348784696) (lf 3285391) (lf 3285391))) (node (node (lf 103364831715468) (lf 981902379597906006) (lf 103364831715468) (lf 103364831715468)) (node (lf 106115557171361) (lf 1004421473286946824) (lf 106115557171361) (lf 106115557171361)) (node (lf 66528037642281) (lf 828739303424589836) (lf 66528037642281) (lf 66528037642281)) (node (lf 3408193) (lf 8560136028093227171896) (lf 3408193) (lf 3408193)))) (node (node (node (lf 107761535877253) (lf 3449251) (lf 107761535877253) (lf 107761535877253)) (node (lf 128105521160329) (lf 1080949679992668188) (lf 128105521160329) (lf 128105521160329)) (node (lf 15839346884) (lf 1564752) (lf 15839346884) (lf 15839346884)) (node (lf 140753663525096) (lf 16375513124) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 11611021453) (lf 864783491727163427) (lf 11611021453) (lf 11611021453)) (node (lf 133603213598867) (lf 837764093523214380) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311441748167) (lf 12818546768) (lf 119311441748167) (lf 119311441748167)) (node (lf 140754267504828) (lf 134151559610406) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 12416376969) (lf 927848738104918074) (lf 12416376969) (lf 12416376969)) (node (lf 67623924949035) (lf 1008923970718318664) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 8707664918298619166728) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 127556503011396) (lf 3457297) (lf 3457297))) (node (node (lf 1564827) (lf 131954482544752) (lf 1564827) (lf 1564827)) (node (lf 1459221259681833026) (lf 14965571604) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7315742763) (lf 11140382740) (lf 7315742763) (lf 7315742763)) (node (lf 3342663) (lf 1044938474623041596) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7305658333200028598407) (lf 878287698908119056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102815948431499) (lf 8264916056523206393896) (lf 102815948431499) (lf 102815948431499)) (node (lf 999912930287337614) (lf 1004410480989077554) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8121131123) (lf 1062950674377408548) (lf 8121131123) (lf 8121131123))) (node (node (lf 11745222795) (lf 94568939323436) (lf 11745222795) (lf 11745222795)) (node (lf 7852236857) (lf 8265105209906579554348) (lf 7852236857) (lf 7852236857)) (node (lf 1843417) (lf 7231754255613330292744) (lf 1843417) (lf 1843417)) (node (lf 2105567) (lf 111062083518506) (lf 2105567) (lf 2105567))) (node (node (lf 3959644179) (lf 981891934036115520) (lf 3959644179) (lf 3959644179)) (node (lf 4362575931) (lf 8265123247394833252438) (lf 4362575931) (lf 4362575931)) (node (lf 7315693637) (lf 8707754990291166740488) (lf 7315693637) (lf 7315693637)) (node (lf 3522847) (lf 15570108496) (lf 3522847) (lf 3522847))) (node (node (lf 12953329821) (lf 774698305577123856) (lf 12953329821) (lf 12953329821)) (node (lf 963883583311200390) (lf 134153237331988) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1639371844329750572) (lf 846774590507466772) (lf 1639371844329750572) (lf 1639371844329750572)) (lf 3244369)))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 8043708236831480463376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333810761) (lf 14966636582) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449960527) (lf 1044953867785797652) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033271307) (lf 89619862323216) (lf 5033271307) (lf 5033271307)) (node (lf 103915460059277) (lf 8265006128515753967656) (lf 103915460059277) (lf 103915460059277)) (node (lf 12470404365078690807826) (lf 891820484734795844) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 113643749955258445950812216) (lf 6174670884) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 87970662170760) (lf 963865988708352046) (lf 87970662170760) (lf 87970662170760)) (node (lf 135802102669491) (lf 8855446061760190873654) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 891787497707962376) (lf 778331) (lf 778331)) (node (lf 2105585) (lf 118759201898546) (lf 2105585) (lf 2105585))) (node (node (lf 51131384569869) (lf 10939727944) (lf 51131384569869) (lf 51131384569869)) (node (lf 516151) (lf 1004406080123928584) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 97865930522636) (lf 16040911047) (lf 16040911047)) (node (lf 3391797) (lf 9002857882564526833714) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241189) (lf 7600833263271384809500) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772278987) (lf 1062972119015325738) (lf 15772278987) (lf 15772278987)) (node (lf 13577380161132323242088) (lf 11945787428) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 24740957921293) (lf 963859940924637212) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971431) (lf 981877085797302312) (lf 131403384971431) (lf 131403384971431)) (node (lf 14497235140) (lf 1044943972181205062) (lf 14497235140) (lf 14497235140)) (node (lf 16846250171) (lf 8707628905994274553894) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838659603) (lf 963870386754863158) (lf 5838659603) (lf 5838659603)) (node (lf 4362543145) (lf 963875881427320896) (lf 4362543145) (lf 4362543145)) (node (lf 123709958062240) (lf 108860778528776) (lf 123709958062240) (lf 123709958062240)) (node (lf 3350935) (lf 107764756545596) (lf 3350935) (lf 3350935))) (node (node (lf 778273) (lf 1080981571400237142) (lf 778273) (lf 778273)) (node (lf 1153027620231151776) (lf 122604942032908) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 108807456308923179341512744) (lf 8707836057283482812428) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522881) (lf 1044936275599687736) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4764852231) (lf 3187075) (lf 4764852231) (lf 4764852231)) (node (lf 127555698237576) (lf 8855364982673246896156) (lf 127555698237576) (lf 127555698237576)) (node (lf 15839297676) (lf 14967046232) (lf 15839297676) (lf 15839297676)) (node (lf 8255332403) (lf 97861903990820) (lf 8255332403) (lf 8255332403))) (node (node (lf 6346382602072256233604) (lf 92369916067880) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1089973376418857106) (lf 7896071249239915102252) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9076798002144061571222) (lf 1004421478253002834) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1056887) (lf 9002839861568947552294) (lf 1056887) (lf 1056887))) (node (node (lf 14563942537) (lf 1008913531397734458) (lf 14563942537) (lf 14563942537)) (node (lf 103916399648923) (lf 1080983764853276744) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892515) (lf 9002839845076273135624) (lf 1892515) (lf 1892515)) (node (lf 3227925) (lf 118760544075846) (lf 3227925) (lf 3227925))) (node (node (lf 1826967) (lf 8264843985735028801552) (lf 1826967) (lf 1826967)) (node (lf 1459221259480481796) (lf 1826836) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906726091) (lf 12348489748) (lf 15906726091) (lf 15906726091)) (node (lf 3195211) (lf 8560181070686570725444) (lf 3195211) (lf 3195211)))) (node (node (node (lf 22541129293829) (lf 783715955024183312) (lf 22541129293829) (lf 22541129293829)) (node (lf 6862972516324592599178) (lf 783718698971414568) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 53331750412361) (lf 1004418177570586674) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007269) (lf 103360267517988) (lf 2007269) (lf 2007269))) (node (node (lf 13892968591) (lf 963877534184423468) (lf 13892968591) (lf 13892968591)) (node (lf 4093943829) (lf 8855419034664868462636) (lf 4093943829) (lf 4093943829)) (node (lf 67626072694859) (lf 801715503818244104) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056415) (lf 127554758180906) (lf 2056415) (lf 2056415))) (node (node (lf 10537361547) (lf 1008913531800387648) (lf 10537361547) (lf 10537361547)) (node (lf 4094124061) (lf 1080981566367072342) (lf 4094124061) (lf 4094124061)) (node (lf 6778560549) (lf 1062924286098538504) (lf 6778560549) (lf 6778560549)) (node (lf 3309861) (lf 14496268376) (lf 3309861) (lf 3309861))) (node (node (lf 1843361) (lf 8855211853688846254096) (lf 1843361) (lf 1843361)) (node (lf 44535120453701) (lf 1564708) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177963) (lf 972875381952888852) (lf 16175177963) (lf 16175177963)) (lf 3277139)))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1597573) (lf 1597573)) (node (lf 96218610196615) (lf 8265123208911926280208) (lf 96218610196615) (lf 96218610196615)) (node (lf 99135754527527676485877828) (lf 1004413778718703654) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175194343) (lf 11140382756) (lf 16175194343) (lf 16175194343))) (node (node (lf 9597722763) (lf 774704902311346204) (lf 9597722763) (lf 9597722763)) (node (lf 103365704237196) (lf 963862685005971496) (lf 103365704237196) (lf 103365704237196)) (node (lf 16309215443) (lf 972885278027612228) (lf 16309215443) (lf 16309215443)) (node (lf 2056315) (lf 118753430536228) (lf 2056315) (lf 2056315))) (node (node (lf 5570207763) (lf 1008901984982138926) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 1080966172667084858) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827035) (lf 6789149491433807593480) (lf 1827035) (lf 1827035)) (node (lf 17248952513) (lf 134152364916786) (lf 17248952513) (lf 17248952513))) (node (node (lf 85837127663781805736280076) (lf 981897979403911246) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 891817738707189768) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 9395896332) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 1098976173398556722) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 31338833158153) (lf 837755297430192156) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772246155) (lf 12819333180) (lf 15772246155) (lf 15772246155)) (node (lf 13577380161132188991568) (lf 13288128548) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 9887652997285959254020) (lf 1008895937198424092) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1071961176664260774) (lf 783720897994670124) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 111063492853834) (lf 1761367) (lf 1761367)) (node (lf 16846266557) (lf 107763280150566) (lf 16846266557) (lf 16846266557))) (node (node (lf 1237127) (lf 1080963977066709046) (lf 1237127) (lf 1237127)) (node (lf 106115288719529) (lf 1008911877701107776) (lf 106115288719529) (lf 106115288719529)) (node (lf 876647) (lf 127552476479496) (lf 876647) (lf 876647)) (node (lf 3293449) (lf 118759872987196) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614215221262) (lf 1008926176385433690) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 581699) (lf 12818939916) (lf 581699) (lf 581699)) (node (lf 131957033582820) (lf 108856349065236) (lf 131957033582820) (lf 131957033582820)) (node (lf 3227973) (lf 9003056044246666379320) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134560903) (lf 3383707) (lf 10134560903) (lf 10134560903)) (node (lf 58827026571307) (lf 6420241649148895789096) (lf 58827026571307) (lf 58827026571307)) (node (lf 43435743043599) (lf 15571083368) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662547) (lf 846777889042399268) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301739535) (lf 1080956280485314600) (lf 5301739535) (lf 5301739535)) (node (lf 4094058533) (lf 927836086473392172) (lf 4094058533) (lf 4094058533)) (node (lf 53332287348809) (lf 122610042765400) (lf 53332287348809) (lf 53332287348809)) (node (lf 1007727) (lf 8707755006783841157158) (lf 1007727) (lf 1007727))) (node (node (lf 118757994446984) (lf 105557948629027) (lf 118757994446984) (lf 118757994446984)) (node (lf 102816351084699) (lf 131949449314376) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990851) (lf 8560136001704948105224) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 13556645962) (lf 3375389) (lf 3375389))) (node (node (lf 2214830097) (lf 756683907067609104) (lf 2214830097) (lf 2214830097)) (node (lf 47834058006599) (lf 105015977410580) (lf 47834058006599) (lf 47834058006599)) (node (lf 16846250187) (lf 13556596756) (lf 16846250187) (lf 16846250187)) (node (lf 3342667) (lf 8707908145663846449220) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205138888510980100) (lf 878307490117713936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633913991695749628042) (lf 819747495990444072) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750412305) (lf 1062954527366152242) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121147447) (lf 972885277557686308) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035172900632860393480) (lf 1080958479508570156) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 11363716799950966112292) (lf 864786794020339758) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 1126021967331868874) (lf 74772159561736) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2023615) (lf 6936804527508742930474) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 105564055994432) (lf 14698111123) (lf 14698111123)) (node (lf 35738221912093) (lf 1080987063925211232) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443613413) (lf 9395535884) (lf 16443613413) (lf 16443613413)) (node (lf 3309863) (lf 15570108508) (lf 3309863) (lf 3309863))) (node (node (lf 1335331) (lf 7896026197850478526480) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 122607894986788) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507057823917) (lf 101161244229652) (lf 132507057823917) (lf 132507057823917)) (lf 3473751)))) (node (node (node (node (lf 1597575) (lf 3342691) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 6862945485923151052828) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 122606687322150) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 1062940778772611108) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476787339) (lf 837759151358033948) (lf 11476787339) (lf 11476787339)) (node (lf 1062952877763674252) (lf 92367030386728) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309182611) (lf 909835989198389318) (lf 16309182611) (lf 16309182611)) (node (lf 8255135803) (lf 129749620588580) (lf 8255135803) (lf 8255135803))) (node (node (lf 12013756563) (lf 107214061633582) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1008911876090298432) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555800657) (lf 7231889363602151653384) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195139) (lf 111063023042616) (lf 3195139) (lf 3195139))) (node (node (lf 87971467575436) (lf 1080977171206242382) (lf 87971467575436) (lf 87971467575436)) (node (lf 11806492703664705601592) (lf 105012487913480) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 66527500755017) (lf 129751768203276) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506491) (lf 1062947375842820146) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3252619) (lf 4630814725) (lf 4630814725)) (node (lf 10920940896786378440712) (lf 927827290380369948) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15906463941) (lf 14966882372) (lf 15906463941) (lf 15906463941)) (node (lf 1153054011731837160) (lf 14496235556) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11610988683) (lf 774711505823563816) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 7600878308063751618604) (lf 1466419) (lf 1466419)) (node (lf 65426915254295) (lf 122609103241290) (lf 65426915254295) (lf 65426915254295)) (node (lf 16443613373) (lf 118758396592166) (lf 16443613373) (lf 16443613373))) (node (node (lf 14429642899) (lf 878307492936286266) (lf 14429642899) (lf 14429642899)) (node (lf 105565532897448) (lf 1008919572671742024) (lf 105565532897448) (lf 105565532897448)) (node (lf 1892581) (lf 7453286321284087955464) (lf 1892581) (lf 1892581)) (node (lf 3293453) (lf 134153036005436) (lf 3293453) (lf 3293453))) (node (node (lf 1564833) (lf 1080987068958376032) (lf 1564833) (lf 1564833)) (node (lf 1630403) (lf 1004418175020449804) (lf 1630403) (lf 1630403)) (node (lf 131957033582760) (lf 118753161674772) (lf 131957033582760) (lf 131957033582760)) (node (lf 3162439) (lf 891816085681651772) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 3539327) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532266470469812234) (lf 774711499716657192) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405532717255) (lf 16376389748) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315731) (lf 945857082320945188) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 819749701120606252) (lf 9731956875) (lf 9731956875)) (node (lf 7852154917) (lf 94566053642284) (lf 7852154917) (lf 7852154917)) (node (lf 1549304248956297288) (lf 1062977062656868447) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 115457138689183988937637950) (lf 101166478721066) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 118759605141640) (lf 927847087293972544) (lf 118759605141640) (lf 118759605141640)) (node (lf 9224227824150620029082) (lf 8855419053356566134862) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852597349) (lf 7453376393276635529224) (lf 7852597349) (lf 7852597349)) (node (lf 3359007) (lf 134153975529546) (lf 3359007) (lf 3359007))) (node (node (lf 6509830161) (lf 8855193839290336739344) (lf 6509830161) (lf 6509830161)) (node (lf 127008023109831) (lf 12818448404) (lf 127008023109831) (lf 127008023109831)) (node (lf 1941613) (lf 753684) (lf 1941613) (lf 1941613)) (node (lf 3490127) (lf 1044946171204337738) (lf 3490127) (lf 3490127)))) (node (node (node (lf 9731907719) (lf 963859940119330832) (lf 9731907719) (lf 9731907719)) (node (lf 59926403964965) (lf 837761894499958824) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843385361) (lf 1004410481391730744) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577781975) (lf 108857020432420) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035389081661512728584) (lf 819750800632234030) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 30239992635415) (lf 864791192066850870) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 1062924286098046984) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445859000902036996286) (lf 8707773023381373927466) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8043618171440365453450) (lf 113262784528456) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107373) (lf 105012487421960) (lf 12685107373) (lf 12685107373)) (node (lf 7047274567) (lf 76971182948364) (lf 7047274567) (lf 7047274567)) (node (lf 3162411) (lf 134156257230956) (lf 3162411) (lf 3162411))) (node (node (lf 417827) (lf 8855301925681393827856) (lf 417827) (lf 417827)) (node (lf 48933166964745) (lf 14965932068) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941733) (lf 1098981670956531732) (lf 1941733) (lf 1941733)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p26750 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x435a865c3952195191e28b8646a1670804859509b8a32426a6e4c2031b9142b61ca90aca0ff165c83f508983be422282fc70d20bd42562e49094a10f198c843502f840a40ba82ec38d20b941661db9058a0cb145c83250258732409215bc399056d0af61cc82bc88db146c236426f840609ba139c20304e509c6101827089ef145c27b443d878210f2233c51b08cd119628d846488d7146c2354319872e0c6218ec39706390c7e1cb831e86c70e541b1435d872a0d721adc39506b5089610082248443080411042278402089a13ac20304e90b2610282c8859b081416644a38786128a10fc201043d0fae1df83ea89a7146426944d18a321342267c519099d0c5e1cb831686370e5c18d42d1840a0b42165c20505950b3e10282ce84ef080c13b43ed877e0fb21f4c3bf07d10f961df83e487cf0efc1f344cb8a32132a266c51909990eb61c983ac87570e4c1d54a7b8c3229ea27fc51709fd13ee28b84fa89f3145c27c44fd8a2e13f2297c5150a5d14b628a852c8a63145429850dd877e437284ec203213942360f3908ca05b146481641a7840a069a81ac3972069179e10085e6a1d3043c02e82228573087c11285910571439e01e83cc8ef7211c3bd4795908e1e52872c05d03a9438e30d863ea1c307ac087483d8f7620f286fc1ed075d4376032859707d9436e07580e700550f361da83cca1b3153400f8222a1af14343868526a1ab377c79c81891b35434e1cc80e3204943460bd80df03a9433e2b885bc9da7078476950cd83d60552865c6a706b914ae286852aa19316342de50c78c2e18542ad50c5872e04e418b50c38d1643064068845908e211285fc0c3034942f62c685b8a1771b8c37586c09da71434386852720c20e8a6e4c3c10bb6156a6c3cdc91b0e0624769435f872a0d7a85cc1b90386055285bd0af216b078c0e181a0a167016411250b18b2a164437f50af83c60552146c28d1aed42b6353835ea0b71c3c82d50ab90461cde4038736a15304e418e501d877e162c1f4481f840216341104783a03a1e0a326c0d50555160e2c1864d060214f4108872f103d0d861ca8360a14f0e543538360a13b176c052827485770e6415d40b1811a171c058909d213d42962b085b0a1470adc850c6230c3e156a84fc1fd011a097a3bfc2850efd14ce2e381fd011a14cc12f909da0361cea84dc13b099d426601c9092a12f06e40e18156a12b07f404a825ea127159c1e7477f8ace171c1da81fd011a00e412f877f079d1eee40387ba8ea7201c3a947558f461d527fec5971ff9424638986c6a11f18341c880d5055142361c2908b8e260eba844c50d0e121204294504583e20eba1e5c3b50ace0f2a299c08d2089044638c8532821704440de810a8a6714540fa853282bf07ac072810882b7056c0dd815ea10f048c2514307871e0c1a842c033079601dc841c7330f69417e1c5905ea10300cc1e5507f86163ff283ec7a520f7215c3c150799b6208b46e350778a1a14a40c9907590161d6642987588d431a8c350855aa0e7038c08750719c763af41168d30844708041114ffd84023ff2837c22d1d210ec61c983b0a0db15cc2dc506b8d4a1b1a834c60d0c69419e306820d055511a628d80ef08d14196354849b09f5418e28681e120be14a4830c7ad1023204c408505f83c20e9282ec69f02d60d2282dc6150dfd069e3318123059906960d281b9034d410629e90410bd141662c2805307b5415e1169055841201e4829c76b0e67214439950518c36190a827c04d00f51c863da804d0e421ccc03d504d8d4e1bfa825c70f0d814126414876ca08f08ec1045045805a03d405a50438e3a1eca820c825109e205a81fc62b0b8a17923a8c1e302b11c9e3dc87270ea204aa81ec35303a940ee1e590398bd240de3db8829907e20a2819c19b020a033a3bfd0330efd40d6341814506351f363e69033909e1eca818c7cd109e1da2817c6610d620b3a816c683028a133a815c3bb0c96045c2495029905e1d42813c6190c85409630d82ba8c8f1a9427d45eb8a2a14ca2f3c58d04860c4403082248a6b17ac29a85e68c8319043728646a04717142f450138a6e16ba234c62508d11b2e1cc82b88d93146c312846c800b1b2437086ca8007001400190128ef3146c234472f8e5e1de2810c7770f8b201c3e2501f8dbe18d442a901d90ae20c23dfc84f0f991c7638e87be9c4f171c2e28e26a037213c3bf50198f821f3a807c5c7201d405e09d81d48fdf1c9c3f750158afe0f62410c72110411f0639087c0a027171421450118fa220fc3f6500f904a17a2806c5e90fab1f3442788248eeb21443ba42b587320ad2395c72b0fa91dce4278772a0170404804c80f0e8f20dc3a35007827e050c0154141828204f40155005826e04d401543af87260eba801c6a502e613ea800c0d501fd3ffe32185710c893ff6032822494f7145c216846887470e2c1d14a7594ea0cc4191832f14f529d653a8aff064a2a4a53ac327066629d27fdcd8905163bc27fccd771c8a0a147114ff7851636827fac1bb0386068a104c1f904113fce100854b058a089a7f7cfef05ce0b8c7234ff19c660b7c7834fef9c620bc47964fed9e7a18ac79d4feb80ba01840ea43c9876a0f22670cfeb19c200b40188d7099c33fac674803719c13fae01780350076338a7f4c2830512388a7f3c1e10741) (q (ReplayFast.packedGroup 6 0x182c3a187490fb220e48e0518f885a47b23edd18f0fb547c60bb81d4a3df138c26851ed8dc21b948f5c4fd23d307143bc479f8eba1e7a8f3c79b0f0947960e284fca3c7085415b82b50de6478a8cec45d08b615fc8ce842aa3c7072c18e51e1892a40b28efc59700ca0faa87bc0ef21ed47763a087bca3b720843da435f872a0d7a8ecc1c5021d475e1bb91d2a3ab176c3bc513d8d4a44f288cc1e122311ff63fe880aa3a70e8c8e8c197239f1d743d651cd81ae03f28e5d1870799415e30580d720ad472638b90dea08b1c5c82251c784c2429a8e2c16d02de00aa8e1c07f0055470622e83fd0c69422e0f8908aa37f1d1c3b151bd906218ca876c5a900e643b28ddc171214d46e60b681a0a347183406a87e10fb21d2c3c58831234546de30680d51012203c83d8747105e468e84791a301f946d637186eb0d8d46ce3a0882ca36317e436351af84a63b828d6c67b0dfd46ae309845a86bf1aac1af91a98cba1bfa8d3c717075d469630982a8a3470a1431951a190421daa8cfc7ad102214aa8cec72b0ec9466e301829ca333035407e51978de60af28cac71321bd41a6407882f0e8e202483d80d50c1a41a4326823501fd464e2e88270a02f146480b51318e2a44c23e5c7cb101d446e387911aa323094c1a5518f8fea13120f4c1e909ce14ba8c6c6a502e644f2881d1030c65462e064819ea313107c22d5185815e461230fc2b50576187c13a51878ee21ef28c2c0d504a603f48479183a0f61d0a8c0c1cb02a945fe3889104a2fb050418e517b81ba11728bcc71121e945de2f4807b0e7220b28bac71722b113fe35884fea2b307b48ac51738bee156a8b8c087021545be26b83d70cf204cc262516d8bfa19028b5c08722d307ac0835167890244628b2c1390635444e3059112a2c7035c22e84010c6907d638c81f522b1458606a915f8746449407e42c78d5605d41638362a2bb1834895883b0c65456e38a9104a2b30cf41d84d8b8516362a8abc16b0d3e0d2a6c6cd8d05163c0a8aac66d0d81454e0b584f2a2a306f40e58156a29f07ac086514d80b2088a8a5c61901ca409c08684430ef1452638a90f4a28f16341115145a24a0e8a8a1c58b08c943be30c80e50c8a3ffc877846aa28305cc27e513f838a042289ec42d09f944ee35f84b4a27341242f4513783c6067a89ac0c503ca449a899c0c5021944c60f48530a25f10b4896c17d0d6213f231bc6f309a118c631b86d10c6144ae0ec91298e160e8a893c0e5021944963a487aca247038c36551218e1a0e8a88fc5ff0cde1b0288ec18b1bc141d683a8196a23717e481350f981c643e288cc70d222a0e8a88bc15b02720cfa88ad0610a51444e06b845aa223035c8514a7b81ca29ea887c5730b7944364178634a217031c22751098d4a13f2883c60b07ae117241dc7af107544160f98530a20743f42955101a102022287fc52921fb204441c50fb8fb21d0a87cc61b0d9543de31286caa1eb139c29650f38c260aaa878c57521df162c2de50ed81fe40ee81d8634a1d71d1c3ad50d18fde1ee20aec1cb02b942a684490a3a01203fa849c2351c8542163dd8764a103015402b81d48e531ca43b250778ae216e2831c1ed0761402e240900b2111416e0db881aa0af03f4319903b8e9620ea819c61908d5405606b80fea00338d42b58e469fcf186c15b47a186961e8440a485f8246198c167485d876a40ea15cc2010571216e1cb90a88b0707ec2c148598732428a42bc1db20ed214e1da908490a300c482b40b1850a02c2427c38b20c5211e28b90d08a670a1429946a38d46416a146c289051919361c8864c907f0ed48494837876a420241ac7170c85204e1db9014900f010481943a587160e92154c3910551097e0fe825e84bb07f412e47ff83ba4002294c50d0a510f6e1db83da86130e3c184421183f60842107c1fb041d084e0fd821285570e441554429877210a2182c38f06091ec61c58fe687430e2c1d0439f87160e7a1cec38b07390f1e1da83c6879f0ed41e74491877612421ecc3b707b10f761db83dc891f0eec24744f38a1e13ca22dc51308b51d863d887608f5f1ec43d747a18f621e823c5c7b10f151d2e3d8874a836f204c0db475d90261d723efc8130fbd1e8e40987fe8e93204c3a4400d8f4600323b8c7a30ee11d063d187408e731e8c39c4729900e1ca239fc8070e7d1fc640387f0905f20dc41a47dd906e1f723e5c8370f951e1e41b87868efb20dc3be4791908e1e423fac8470fe91f2642387c88ffb214c3fe479b90a61e6a3c7c8530f1d206642b88188e5b215c39647fb90ae1fea3f9c8570fe51f6642b87d88f33215c3cc479390ae1e4a402c82f10091fe641787f8900720fc40147e7907e1f9a3e8c83f0fa11cf641f873c8fcb21443f24767909e1d9a38dc84f0e351fae42787ea8dbf216c36f485590be1b7a40ec8590dbd206e42e86de9033215436f453d903614f240bc8190a791d9e40b853c8ecb207429e41b78eca06da3b1c763036d1d863b381b68ebf1d840db472d8ebe06da006c72d00191ca6394800c8e4b1c9400647238e46003238fc71f00191c6e38d800c86930e341a4434b871a0d2a278c50f09e1130e28884c2898b144426244598a26116222ec51308b9109e1dc842688570ee4215442587721092249c3bb0925149e28685268a4b143429250d783c2) (ReplayFast.packedGroup 6 0x1efc39f8721184a49ec5ef808d181a4a3c6208bc518891c86110881f181a0e541cc8bf9052209dc04580b718a2063c61b46f18442207c5f78c550ac60e541cc8b8704764a4c104876f0e7e4a7405a86f10116472a378c221103e2fbc62a8563181a4a3c5d98c29170a30ac200804d047603d482a4221839a0f145f78c0d04421bc45bf41cd8e4207345db8221981a09e45fc8bef04fa30920e6c81f17de31542b18c0d251e0734034823b04121dbc39b87bb195a3234950904e839b207c5f78c550ac630349478395072e0e645c58209039a08a410f822124de00642a48b9118ca09dc1e68b850f6e171c41485e89717207c5f78c550ac63034947876f0f762e2c61e4721987a1c8440f8bef18aa158c5cd823b230e32b25cdc721103e2fbc62a8563181a2e6c1048229173f49bc5c34b9b97de31542b18c0d251e1dbc3dd8b8b879a0fcc62041cd97de31542b181cd181a08241148b8b24de2eaa390cbef181a0e5c1cc872100b2089c2a4929b17de31542b181cd181a2e2c62c4721903e30f4606827917f22fbc62a8563251e31941e687b30f7e1c845cb8b8504fe2eac2218b9b173e02545e2c5c908a610a2390cc0d04f22fe45f78c550ac60734947823b0e4230a45c5827f25312dfe606827917f22fbc5d9827f17891bc622284410de22f1240fcbef103e2fbc6068c6916fd4abe22983d8995b2fbc0188cad079931560e68c54a55b111462c52ab8afe16ba954c0b72366408a953c4530b921cec3df8428a54b406421452a19722100464647818f021cfc93d4cad839a3034947840d07ea32b25e2cc0d04f22fe461e8c59184a111413e8bb696ff4a7c5bf8bd505ba31825bfc2e92541207e01d8bc516fd07361cb8c0d0732207c12281cd037e090c0aa52a185a64a7c5e8508380660f348418078a5170a8414b91cb8ba209da63ac739209d31961f9840d172d2fe61ca8397073209c4945826e8b5b20842d64bd9a4d61e0c3264b8ba53e2e2c5fc8c6505ba2f625c5cbef25422e2c16e8bca98d309049374b8ba53e4a3c63d8c6918ea472c114823b24de2e2a8e5d2a5007e472c10452a584f249fc613827b0d7e318a8e5c3f323954a8e3dd83cca5434a7c16f8c30a53f0e541cb8399196b0b2c164854b0036089a634c395072e31a493e8cb4a53b023405a46f18de20e5437d8397073209e494d85490bba089c00c826ea5370e541cc827904fe09c4612472180621004390529985ba2f9294bc39507324a562ed80a504ed331e2e48428978b00c40178bc497bf331c0c58bdea52703d46235053a0a60822948c51301ba06da947c39707324a362cb8065044d4a2e2a48019044d4a2602d83eaa50f02542e4842aa50b1eec1e742d1872a0e5c091866305a14a0e39e80b48f0f1e1c3b15281872a0e6493c527f872a0e648c9527d8cb20b2a93dc08d016d1cf639e876ca4f3026c1375277880215fc02683daa4eb162c1f552738ca204642485271a0124932937c397073249b602c821ea4d7183431952698e16457e0ee915e940749a45018b3f08f22822501c48108ea280a934ca0b168211dc5a95267807e0f1c8c3d187041149961018201056d46a633091a8a4c719b433790a084cb1b2c15d82650432156a2f5c1ef027617ac37184d0a4c319d426d868aa41707cc38a85eaa35703748d547f78276055a3f9c1df01ae482c29541a3818a07940d146d181ae1fdc3f987dd10121174368924ca4bf07b41d5525d8812429292dc04b006601ec84183c8a4b305f435884faa4af037c070802aa4ab05bc0b691c38106470a892d1250749494e1bf90a6a4a31a0418f524f8e1a49328e6c1df08ee4732926c1df08fa14aa925c67902660c22924c2371c85491e6948f29047638c2922c80d101e211441786930db218b291ac4a709a548ce91a9232949f11ec2378a4ea48711d4523507583b6059428090750a4d1e7e0ed879ea48336741458e42a47f36441458e30a47b1694558523b9c7e3dcc1458d98a47305142694ff79c8e3fdc7bf52378cea1a3a08ec121023a07525b2c39502e2075250aca1516ca2d5c23c8b4296cb11cc23f8b64942b286c50a84711419481e37086ab0d5e3ffc2ad518ba316481c01551d584e618748ea4b6396c611c45aa523588f611d45a1523396ca11bc5ab483d8c4a03bc235466b8ad60f3441e866aa46309f45f7522f9c66364c13e8ee0a3ef04cc8fb522d86d2455e1299156a45712045aa5229869648a41d1512184a60da434f816b22420d2c914c79b0f4d489e04d92258ba209ca911d07d055146ee1c091baa443078489051538d3e454a90fd21f142a11bc506521f88fa11dc5a1521d82e242b24fcc32313f1479e0ee908f0e1641ec3d283a4a37b1a7c8f3479f82c61a7c280834b0f3e065a2e0c819237916fe2df853f0b81486e80480fca38f05c48e350578e12077c82b5219826619e40db8797060d46fe8df80fca42f01040675215892a133a909c04b042147e631291f8a4230ad40e5831ea41f176413a520d827a0c5a905c45b24131f74407520782da067a902c2c120b9480e1608348a403051426851ff827613428fed0db057510d621a84950dd613ea8fdc3c3078213e28fcc0ef0575479e129908f23ce0d2a8fbc679060d10d624a84f9099e10d480351f588d2427487b51f3886a05ec27e51ed82b602148028158a383))) (q (q (ReplayFast.packedGroup 6 0x304637c86e70a2a146c21f929314892dee28b851b08a613a459e445588aa307428c85170786421c60884a716f5115661d8c1308aa2f3a639c453183130ee5e78c3b183d31b628c8517022e045460d904d182130ee61192db07fa15841e687bd0eaa1ecc38e92cf0a2a146428b8c3b168a2d1c1ed8501001204aa61dd2db0a32145c25c8c1b0786421c60882dd17d5308e01f8bea96f70b846114455a5b60ff428a85190382072428b8c1f08aa305c2208bb1033e062c5208a451486136495c4455a5b60ff45bd85190382072460f8455184630ec2548bb1033e306c0c584b9148111561fe868708a930ee2208c170a32145c60f84a925c6306a5dcc6e703820164120830b186e0cfc2a582cb075e0c2c37e81d325a502c637e81d305ea0bbc17482dd0162308c6458c8318fa0164120830b186e152c96a40b185d202c425592b481630b7417482ef191202c46098c8518fe319c1208659177102c60e781c101620562291c26124a502c696d83fd05ba0bbc2548523016230ea5dcc6f903a6016496e40b18162090460745238a3207040e48c7318de12e42918c6d0882067c96f8bb88a47146428b92e0816312a496d83fd0a2a146428b80b10616306c60f84b925ca110460b84e9256e148c5b352e5983e14640e081c9033e2ec496fc18b148102c632c80430076145c28d82cd0596008400d8341069a4b7c220843f087a15240448c3701e6307c6058bb11842062c05852df89524b6c1fe85190a2e4b7c60d8c1f182e4b8e25c92e189d22d1296fc65905960d34166801b0dfa074c15c4c8985ba0ba417786f903a6320460e8c8918e2090402c865925bb0c2c10f82cb069a1b2a96dc5190a36310c86e8c0ea5b3073c0e08156a5af0c2c19f52d585964b4e1a682b8a5a3006c16652cf8afe15f462185190a360f92966c09b04e54b2e11d8b888e4b33143928caaa59313a439252c789722daa962c03f07994b0e28b851b013a10f2960c51b19a6330c65d8ca70c56114c5a04bbb87fa0fcc64c4bb5976a4a845dd500b83be402a660ccc109d2334a92ec62b0a3e2d4a3bfc3410efd208e204882324b921460258850985f0a2c13e8c2ea57f114c1ec51dda3ba02da5a5c4b91695411e2b19046a57b158c10452bb8ba209d25e9c1e10e1a0e9483090d6978f2f4c16f8bc6a57329242808b54a3b7145428c851716e62d0e5b584d716a11c9628b851b07f2114c59e45238a32145c26c91da82330ee461481190e49148627684eb20b5115628a85190a16145c28d8b4316aa2d445a5845708aa148c29084ed09d612f425d905aa56f14645a552b582a631fa614c4e91851318632c8c60a5672d3c23a8b3c8ca3145428c8b4708ea2d221ecc0530b0a0f62248c6510921292e28b851b08a613a452547258fde1c92958d0c10d25013e027871aa55f17142748424a55b146428d900ca547045c09552a18a2e146c94dc0a50bb610f294cc659059d4a4e31e8a3ea51f00d408b83bb0e4e4262942c019019d036e06c80db0e354a0628c85172099490e28c85170a360f941f38549003210f291cc34d07112e2e01f8b8aa44708b492d51a581ba46928edc4dd1689474e0ed910d0a51472e06e86132445461e82a83a4a27f1c242409089221b43f431a50d1818e45aa84fc70b073d415688687aa90474a8c411504d8786421a806c05b07cd293e100824a947f293c9218a3e9a0f1c3c8264ce786760c722d7d1db0b5d32de0dc913e9963014c1074cad87f2204a651cca305be0b846744ca399de0bd46834c9f8a76124a646c755025531ee35284f698ef152c1124c6984e6152411147218aba1c848d0820898cb11446284c6382a2052c0ea4c61869a0b3a628c08f18a131562bf8401009a0f62628c5c5085108862bf8401044130f62e38285213d30de185822498571a9c3614c278b02484a3bac7750e3d2f9e18582cc97cb1a0c91c4bd7811e1714806842897a300dc0188ce6979343441e74b9197de2e445e48bd105ae0b745eb4bd197a20bbc6314bd582ae091c0ac4bc9976e2fbc61e8b9117921afc5f38bd105ea31ea5e4cc3717922f9416e8c76979315bc01f83cf0f7a1dc46138bd1179209fc5ea4c2785ba309c13f8c2a988b08a419f4c4183b2474a61bc28f25012f9e16f82dd17cd30a608c8c2897ab15bc01f8397072608241698229067e2f52615c56f007e0e5c1c983cf0f7a1dc410482e904520cfc6304c298ca2124a606c5c70bd12f7e1d2884d8f5e21325e2c8230f760f1a5d9c4e909252e465c88bee9757171c2f24b8b971608225cfc395072e49f25cdc02105912e5e206883697232f2c1ca839705ea0b2c32c8c5a97174a143b74b85851608225bfc08f09d210aa40fc4130afe01342d7807908f20f620e6c1cd18624a7c60646f1a0921792110c04d255d07365f78c550ac6207c0e682210de211045c28b7f04121db43b5882910422e2c3909023196d2e2e0e692ad0de12e160e686f108821114110881f17de31542b18c0d251e32c46518c9f0c5617142f2882d0ee20824114823b24de2e5a378cc0d251e2dfc3788c4096ff31545f78c0d045208ec5cf46f198aa1bc4110881f17de158c104876b1042311c390c57f0c561c82378c6f118b11c861fc85ae8de32edc0e6843f0442207c5f78c550ac630341cb83990de249bc02c8229044e08242a487690ede) (ReplayFast.packedGroup 6 0x82267fccff05ba351a651cca31a020b746a44a65a0ba2992977c4e10221459e1f480eb05694296971806522cd2f165e290a493e70c9c4f952ed93be2764975c47513b93a1e03082249c9b3a1c6db82e11c994b4604c92d088c7118c22352e990be0c7a973c70524814b960be8362a5c701941114b27964e11bc59a431180c20c42949c0e725254b8637291589a27328c68952df87424b764268692a583071496082b4a5ab0d3c16752d3892a12b202bc05900ae0c7a942c00f25094ade95b8ac506462b52968c199019d4b2e12385be8f8b0cf42df47778eee1f1482c43118622089273fc3f11cfd4b160a9814709a149ce0f09272a587013484147cb8f9614aa017c02f1a194b061a980a10c3d4ade193833115754ad60f09240a563076c920529381360ad2948c3d709894a3e1bd82ce820f072c08350d7a1ae41843d852738e1a467c3d850aba15601e2933c1f10761494e01080cea4931354295524189ba489e958852aa437062494752198cee1a4a903c05b20392b8e23b8ae2a403430429551f1908a20ca8ebc0e3056918b6407882f0c5945868b08a68a38f038c0f2810e80fb00cc3de873900f9470602d83e8a2cf189464545af8b5e0f328b1c5c510b9458653585a514bd457600580b6a20f0c2c9688c36983b0abc13841ff88fe307208cc1ff0231208e2b0882284cb428413250e78a22486284cc6ed240d421e23891c090bb159c42e5067807a0f3a368c4730da1415e2b792668fe711dc3f94bd98c1a2f62823d2411ef540fe23c9056a0671c2c8ae500383ba4582293c1db0a4d2fde0ef8bf6832f14040cb4b85806e2e12212c5610849341e1ca8d069fb700e41e74fd38aba40fa7e7c39125213f2e0ee91989f4311c48834f9783be459a7c9c39120cd39462b792c484bb0a1412e4cdd848a337270ac3772255382e0189046984f08d46134ce78272339a5e8c03f17a1381627285ea9be30dfc8e34def876a42623d8c70d0f6137ae14992269b7f03948194d6d8a2e400a6b2c1b9038a04326b0c8eb11e611bc4734b978ac22e5a12ec08d0b8e09726aec61f04dd356e21880e908cd3566341920099bb15cc8644cd78b0e162437f43078cee0c1a507c09b012e1b2a503ca0f169a281c23b8b3c9407284450144fb82e613ea507ca0f08fa11cc5ae4a0f942e11bc5074cd183c6055a664c2e905da344a65fc54d0a8a16da5b0c5ab0b4a235a50cc06307cd284e0e181bb033d28465098a1108e611fc5b04a11942628442388a18993f174c21e4a1388fa11ec2378a129917163c1f44c8980be0752641c23d249132065928473163d30ee58584731609116606b847708b130ce6198def05ae36fa619c2ef05b23942611cc81184630ec2008c32984732046118d5b07f23572640cc83187632046194c8398463562640cc3b08263f2a619cc331fa530ee2038c3a98ff31fc16e82f51f2d31fe70582df1bd931ce63982df05ba3812639cdeb05ea3e4a636cc6d1f420bd46f84c6d85be0b7470a4c3b881a0fd47ed4c3388260fec7e74c23984635b41f98d60984710141f78d64970f07341168b86984346a41674c1f8a3603940ea45278a02149a328c4d90ca1307630580d70f5a1eac3a487df105e458c07f4c118706422a602c61d0ab52ffe216918f0a6206e40de84fd0dda1de25fbc0d50902486c8444bf583b61c348eb484f8e1a213a5e0c0d708f2182c22e4bb9813609d25d9c6e50dda1b025d8c1eb108e470c28b91f096b7182c89f419782ca065a525c1db0329065e0ed81968ca31c1491b453b902a1ebc82f445585ea0b845fa442587e6439a058d2db0382072422a8425095214ec0588bc1199e067c5e78cd70316166c66283f91496304465e40b1979e11542128651078a4b640588c048ca34b6c1fe853b0ca212e428c81c103922d6c0cf8a4096b712e428a85190a2e2d142808b468ca310942548c4a8a77109425492db0a76110437c86e70a32146c2cd84450c7a19446648cd1197e3374315845309722d6a328cbb10df21b9c2cd863d07fa0f5428c851b258212e42748b3b0ca232e25d8c3fd0a32145c5d884b916892ec637c86e70b3618f428a851719a6330c392c62b0a3e2dc229dc455084a335c2208cbd0952333c27492db07aa11043928cbc8923045c5d94425884a2f3a243c4b924e5109622a853b090e10940e781c11839121e5d892db08aa2ee4212853b00b230fc5dd8561007a0f343da87e50f721fe43d987eb0a2a2ffc5fa811505aa12445fb8c1704823014009851f0112137c54d80f30b4e121a5dcc4551772300e63882dd18052ee6212853b08aa300c1748bb9190130765dc815889230b7460084b90921306e08b811518dd305e28c85171817195c2514beb8cb22f9a29dd2d908ab11542558c3e88ab14ec5e7845525b52ec616e8c3288ab00f41f98561079a1ef439c8bf302a64b2c22a4b7b8e0a41d229dcbcf17e60ba461a4455a09e2e22212cbcf183e4b6c5bd8c1307e6308c2b083cd0f661fac3df8455183631b45d88c1709d2124c29d8c7308492ec622a8c1b16f6304c61192db07e615841e687b30f7e1fac3de874117621edc41484432586306461085c30c56178a5d8cc6d1762062c5bf8c172542302c93d827d17d52dfe2748c9f16fd2dee22a8c1b183e4b6c0e081c90b3630641fc8b7b182e11045d8819f0316)) (q (ReplayFast.packedGroup 6 0x3d367a68d309e830fec2038f408817102c20884031a59102e698840b1e854e2e9c58f62a72f3da413f8ee8a72b161c83b53939dde3cec13d8e42a7234e446988f67081a3d0a9c8d391080a104c69653919a6e101c7a3538fa62a47640878c1f00bd4e366998e3f04763dc27e1c13b09a52aa654f8a9b09b22a5a553caa909b613745534fbd9f7a355c6a884051aa93ef67de8413081a3eea7decfbd080e3f0a6c6c27f1b194cce1579332a71734cc2038f4480fb01f441b4775822e1dd29c4c04d00963b5a9c3c04d00963ae29c2c28b22714e0e01d8cf29e9b0fd47a6537fa6fe4e069c08f5107e23d1a9c0c3fd08123d029bfcf4f1e8a0fcc7b8512b9fd244aa9bece431dde09fc7bd537b9dc609fc71a4b139c6e09fc7724a37946e28e4565837116254dc69bd93711e8e0fbc7a8537b9e863d341f98f669fd33fa4778827b1c8944ae7708f3d04fe38ca82ac70922192b1e3859055225528de51b837706d62b1a51bca2d06d228da9b5c70726d60e92593d2fb0b4a4432592c5a50c69292e0b2850114952c665928b1f16322c82592cb2708f62c9239ecd991ee238fc77685630e794de638583a4a6ef3d1482b8e3ea6eb36743448da0860b19dc18253738e1618ca9b8c3f9080a3d0287ed0fd0c614dbe8cf905e963311d458c51038e12440a98cc1e124031c342959061244118be385862e8e7b09f439e44c3a1964c6485642638cea130a05cc26301720a6a5b1d23316c62dda741c69509c63a0a7c1c70509b248043284e619cc20b747c140a78386072c05390048f971bec37c85d504ee1f2c04f81d4a6db11dc58c536b909a1a429afc2c900424d7a14bc203052d4da60298210a6bf0b2400d935ea6cf213491b53659bea3e0416e8e56a6c7078429546018c02156a872c24f049602041134e998df61be474c90e5044d4d861c186032121489e382867509b2489a9afc0f11d3927e633a934c93e727e44f98a0093f30cc44fc535d8cee0cac96f534d83be4d3295ac70725694d36382847d24814ac6382846f25614b560ec92d4a67b18e499e5053a0a601ea4fbc67513ed320664089fca5ab0dd496f51558dda1b948aa45f78b6a17dc3204f9d83b24b7a639c3f318e53a7637d86f902364b52708ce111d3a0b747ce47cb81424d3220dc7cb08354d6e2d287da8c4f153c2aa8626a6b3163c1f6532da65a1f6a9abc65905994d560728466a6a71c143838b34a6a31404599534f8ade420a96fc70725bd019e07080669d3301845b74d479a8e3a629a6c5d504ed4d2e2b992f8a69315d497c4b758a022dd20ddc58f07c9041e0dd8106a62b06ec98a437d85360a841be8276a687080c14d5341a6864d049a484d913054d0e9a189c2a69313749a0534786622c229a2c0c70215294626b8a50a68726cc26b8990a68326ac26d8988a67f137426c8b1a961b19d4586533d8ae24be299dc66f17654ce62b39082a39f07641ba9321239e06428e8c1d906ea47449904b6f8df61bb437c86e516dd4cde04c809703a94cd602280cea5eb1bec37c82af05624bd281ec6fb0df24ca497f903c93b3277423789d8898b047c1a782c880bf017c1f441b58cea0f5c0da84c4a66717541394aa99566135c55452c5a3824b12998c0a103a92dbe858822696932d245b784d716ad2d2626e84d9169147660dc91d8a65f07141b152e5840608144b292e512794cb63328690a62306ec988532b825a0c7a994c5d504e148461018201040a4842993c8e911ce156a925c20d24954c9623783d70a5648248bd532388fa27a2399c0dd08de1cca990c1d906ea0e8298fc1df08ee14aa86bc33121ad4c762a585510c4d4c6e0f29312a63305e413953178cda4c3e37686e5261d4c560e5810ea62703146b2819ea623072c086530f8bf21b02986c37515954c2e24b84cea61304b4269449b893610b427b43198402081418c53078baa4b32982c5870b714be62c385b6980b1884602469589c61a527ecc4730e653a0e741855a9f930c8c97c4143899e132c0a183e89d070f0c1df84ca9abf08141e186630ab52bae56d847515ad23ee47d88fd0ab523d647988f50ab52b9e19592189397272c57984d715d5272e26e84db15cd210e74183f51cf11e3e2d285ab14d11b3e101820123ad1a5624b909a8d231a5436786908f1b357c7ec840d1f910c1e07881d485ef076c4e541b1858219dc17b878f0f1a06c4183478f85ee1e343c7879910860d24366868c8f2719dc90c82c1248221040d583078f260c1a8f7c13b23dd4c0e09d84e324294c0638292b093d327a423789e6a5ff027c139473382660f5c33c8732a1d345348745293869a09c2749c7050a55393e0a2831e9c9b4a4c30f4d13890211d44f44c6d8e0a2ad23edcc6d1c9a1f6c7524c7f98fe3a4c6dd82e11c9d328e6518d129ca7016c23347db85c20bd4729472988461ca2399c7db08b91c7e399871ea5fb0dcc93951158e1a44543d852fb8e1214aa726cc6d1b8531ce6398e4ca5f30dd493941b5836a117297bc40d080239ca97ad2c103a94bce26e92f188de49ca955c03f079d42ae02690ab25552c962388b248c5b1c24316852aa5ab047c0ea50d786ea435a94ec14506393e6e3b882089c1f11ec4f64d498dda1b941c086c69a3f00c401f8d1e9963161465843098f260c226a3ce0f05ba3e6a680c11f25a91cf601b929d0e7a) (ReplayFast.packedGroup 6 0x4ffc4db89b5175247ac1ef8b4d0d2a48d4a0291e9979a15ec8f4523589c610e28f5c4390d2a43d421c93ff0a1e14348f58ba9136a26dc5e68c0508d6072c217855b0cfe48d49fa51eb979a143c286857b0ae6323c5a64ba9a1ea143428793ff136a26dc21c8bcd23d62ea4a0184650cae30125d4c4390d2a43d49ff91eb0a1a143c4da89b7180a2ea28f5cbcd0af647aa5d4c50d27fe43d42878439169a0f7c4da89b7179a1de40728a1708fe2dc45d4855b0bde409a9ffc439085a12549ff51eb8aee111a8f4c573192d1aa621691ea887343d42868511135226ac2878b67179a1aa424d842d27fe12a42238577180a47a421c46a98a1e14342888b67085a143c286851116ce2f349ff91e5094e12a42c58c97168d10e6354855b087213f2a04c42d088d32762c59288975315dc2b9863c97272e4c5d48c9c909b0e94426868c972710142098b92995f18841ef846a991f32bc20283f9191d336632b909a992f336464b840f19393366202840319b112860bb802a82871aa40a194070ab5050e250867b0285501e21984f69953501c64b83ef1951501e1fb8403191d2e96a038c97080e2e92a03c41108062e4aa02c42f0ab5500e23284670de650060e584d2a3cb119423386ed23c94ffe27b84f90dda47a227fc17d09fd4ff628785110a1a138c5b346a98d521ab42ad53fb8c321de2657ccaf07de32729fcc70f204d4fde072846a98bb4be42db858b08d52ea62038ba897e31c3c3214bcd98ba2fc417a8bcca5ef0274015452d812e02743bc425f80f21ce43f441678e2a14b2049d01b0126097c0b3871a88571714215511583c244528b9d329252a1de22f8c5f122e534460328d109fd707bc2974e4b8e2a186429881bd08d537a67f582269a1f392c17a82df1bd1210e68792f7108534462cb83e89a1f344468683f31a1d4fd633f84d0a41f0d549074e4b9b6a0b8472540e781ce0ada9f9c5490a8216f232fd1a90595196e32f865b0dfd4fc633d86ff0cbe134a073c0e704e94fbe2c682248fcf1f9c3db46558caa194c37f53ed848643229b3c1dd0e0e4d9c1d2449b8d52126a9f5c6a706c54fa60ee8369074543ce06e90f2a6df184c106864c8c031c2c0f0847b26dd17d62fa8600a7cf182c23c8632a7c7077489280fe97bf1c249f146518e0a0cc45ef86508d171c0c24093e3101a203c422882f0d164f9636c8634a7c7077c240852aa7c3183406a90eca7574eac584cb09047208cc70b537f82a64dfa9efc5cf08794f762c986fea7b7335c2db53c7a78e16fa9ecd097033d4f5e8ef82bb0c4a06ea9ead2650056436c02c82baa7a7080415e53d1802a007404453cf83ba4e929e6c3c1077a11328cbd197063d302e25a8c0b095d4f2e0ee83a283ff077438581ff07452c963818b24a79304e40aa536b83ba4daa8a2c1dd228a03da9e3c2490b1a16da948c67509b64a429e2c8e711d200aa02fc54b00bd4f0e1858124a783022402a805b08d54eae79493ab1c6147c62d28703265a47c431a53bf80b6022296ed2dd07494ba61c19194a4531bb4370863e964f1c0c23d8b26828b05146ac902d243a4ba27f6cfed1e69467e38381e120be13748cf42a98dda1b8432141b382720c7a0d4c36904a61c2c30681a9055206b40d9922883531e1483d879b0f4a0d2c0d49128a77b46948d587df0f111a862d985b50d414eee8e59220a77302c462b53b7848616fa8e9c70923a54ed60c5818f1ba1447688e8d9ca7530efc9d453b3855e41ba9d8cd9d04fa3bba9a9d005176144860f091209d4715bc751530b8cf64c2a971c70326a545ee309917a983b175460e4b858ad22e128a0c6a522811a5633d8694a53b1a0c94e521d8b2e4b8a8fdc381243914862878520886b47ec21a50ed88fe43b2852cf291e360fcc78e5055a0aa4bea584cec30456390a53bca7716120cb419a8afa955316448524aa7954e2aa2584cb0906522c8a9cac63927294ebe2d385ab275b2d4c5a78501148d4eae1178eb2a753163c2ad4ffb8bc63fe681b83c69d9f178c3f288269cd33b3c1178e689d373fe46d78ffb04fa367a748c22f1d8936b66bf8e9b1b5a09f47484c8b80b6322a9d0c14703a93afe71f8f71045e3afa87fd09d089141be02c939c89eb028c27a817e9e07014c1094d859b3a08bc6c24d819b023cea76cce3b1ece08bc75e4d819c6608bc75a483b9b0220ea74dcd7f1e0118be31793789c571c2487f863294ef2a1c54f832b14ed362e9d0937895d72bac56e4d7f9afe09fc6c54d7f9afe0a147144daf9ff209fc7fd4d819b1a38ac1428d809adf3b648378d6e90773c0c6d7827d1d3518be41d862ea74f2a1c52f837714454e969d09128a74707840ed8a20a74320ec9b94cc7812a331a9cfcd771b62062c7204fe584060a62766d0052199387619a832d1575386611b8d149a9b09fc76e4d198ada3dfa68bc5631fc9340e70c8d171a22340c1198d089a2f345c11c822b1a31345e68b8d4c9c33386411e8231046e387270ccecd1c3208d47324ecd847608b47664ea38ace15847514fd78ac615a42b78fd6a73b16441114d17845e345a800d0010ada15bc7a5539984fe372a849d0931a6e4e646825093a73a424c70b539d847608b4761539b9a6e08e46825399847608bc68a44298f9a10a27a6cd391a0a09fc68e4f419e9a3d0c7a08d2c9e9b3d347a083ef1a5d)))) (q (q (q (ReplayFast.packedGroup 6 0x259c30f816102ca05ac452893f0702068a3b0d17f0c3f00941de80170782504c30f9417019d187e30f81e912dd187ea018967282602a4188862d12e6241c43b80d5004a154c0ef861f17ee03f42808743114a41ec066908f04e6239412991bb127d18b62fc942c8c3f120423b897312c2115e1df83c127f90c46a14940508ae500c845837b004a154c608827522461be4071861f0e26499c0f88399005215340bf81d522b20c4222bd40b28522294a17896f285a50044b0940512ba059428081db0bbe144c1de83bf078611bca0785251012203c40a882f1fba17e44b9860b0e1218b4a158d631faa326c7e684ef08ae0f5c40c876112c619c49844d638a020efc20683f3010e358a7eec50107823f72a17d17f280950b61de83c1088d50ae4b988cd0b5218d2a14c1ad2809509e0678e9aa84b0c4c112533183da0ce409c93310635508e27184cca1d743ac0cb54218e26418aa0cc37b23295016a02908d2831507ea0f89c30e12271aa0fc7030e0a26fa421c2071085507606682a0a8373a6c9e241e783ce0e141d55419a826009400b80cf077a0f04a0bc603088d50563a480fea8270ef41e08448a8231c4c8ac540d82761332a02d405281a25bc43b85f912ba1c3ca07940112c211dc1de83c321c625ec25784b30b361c1474984e30cca20344b1884524c1503e26e897aa81b44c401283bd002e0f0422384490bfa033a593c4dd164d5016a028069077a0efc4ae8cbf184550164b98877281a1c24a02896ea81b21dc4b9940112c211e406b940512de077c07f8747101e2f7c843895ca80b50044b0860b08f2035ca0280ff0e92257441c8b2512f5502ea018966a80b075c0f488a4a8070f041e18c7aa8031894a0046d187ae45bc26b86d0a8030efc1e080ef08d94ffe12993faa7fb186423253fba39a460c8d246c981de1b2291bd29910be047c323419582c6076c38284d90a4e2034404880b108a1e643ac905d032a0b547fec2e1246d39567fe91f89be729746e2c33114d52d960f18b649b6707b438b833907610b6e16d82f11be50b6e72a8dc505b636ca72ac2d905e639529f2c4dd066249ca9efc5930d064a229e9c339218906ae33b81aaa76b3a6c45f535988ea2a5220dc4dd0b56106a9a9c4e32135176604193528147028c21e43558bb20d5413b4c8b8c32322a595cd0f165517362e585cd0dfd0c1e99b8306a6631b8c1d84fd7a142156c2e886ca95c727bc5718af09d472a8c23b8ab09cf7393c091902c9cf33f5c7518e7b0aba39e2615c71318554bde01c83cc9ff33fe429a5241852248922d7c5610b0216ba91ac2a101360a6290cc5fb0531437690e8ffd21ee40d486e52098c324d628f5c0e527f547a606b84d71f4248245ef51d78bf2190a8d6c1db0a0214a2149c5d105262ee2749c1df1d253a1e2fc870f21c5367e09c8e86851b0a3472282871b3d393e3418e4e9cfb3c5c16e8de496572cac73e47818f0230f28d3cf7f1b420a147794f8f83da4f223c9c5a50f25123602683bb0e3a1c6c24692769bff152c2a185b69bcf0b7c17882f51bcd37ce6f982dd05de3e3a6f9cdff05ae37ca8c4c2150575461619e925ea2e709bc0749172a2670e0c1d7510d8f5a1f7c23c860b01ae462406b84790f5a1eac3a4882f01fa4f9c05485df089543f61608f80a12314648d650618a96150c2de4f918706469a0d6c0e303ca44ca0bbc479274904060bb849d09f103ee07d81ad02011ff638187a90f56211441793e50d251e4e26e870908f61e4a279c5290ffa13ca70cc6a7212138061c1925e99bf0b847234caf8e2e499a311c0e323ae1b2c0ea86231d0d32a624090fd2111325e137809f2661323e19a905e979b08ac1168d28974b38647594b938c1a2dce3848bdf090244325b8c70917be12048db4b6b83ae46125b4c5a7047d2d76379906f06392d66101829e967711249ef844e9663153c2a385b69657343c7c882dd1c01285e2a485410b7121362a785470b7121062a485410b6d1c6610193d28e2b431c31f40b7806a062405b43098ad21bc45c241ab89ba1c142d5832d041a4864920884103560c2236ec329041a3aca36dd3b51ae606346c944398a32146c21c46d388a60fdc25c8b3a885310a472844938c96124a250c74d025510ee5ef906126f110d68638644828710d427381428873162c1f24435828607bc297814282f705ec25041af80824bda0a1c5110a1a144c0d78b59167e050c271843a828714340d78513087226744cd851116b2143c5ae8bcd095612541e98143086a19fc0e19214887706bc5d28c97240e32a221ccbcd0ae615ec29f81af0a26143459f8c8f23822e4a0d7c439231e06ba1f0ca5308fe273a0d7d1790a1a143c21c81af169a4ff48f489b5136e14445b383210dca1b8c5e6813b23fe426c1ef83e109521264741815902b6325c9f981bd010a1de421d802a8c5f07c41d541af8a1e14340d78b4d035e2dac21c850f0a1a18bc389870f16621b4c5b8462f835e10e4287850d0e1e2dc4287850d0a222d9c5b58439179a18a423f85a5142e1ae40728cdf195e13962b985b6835f2dac21c86dd0a1e06bc28887150e3213945958b690da62d142d2862e8da72f3433286db035e1b4c315884c96d72dac5b984e589ca3faa5b5c50f0a222daa5b9c50f0a1a2dca0f9c1f30a5d2ea6a00846a887310e487a850f0a1a) (ReplayFast.packedGroup 6 0x6ae00b917903261ca44c183c1126219dc27784570a22109404388d10b5606ac1968911256a0c42212c01722f2064c394893113060f042124511932a260c1e0895d1102077c8888e9288af115c1e0c3c108fa11bc23d8881132a47ac4d744ef80d2005c3948931130645e40c98425877a0efc2128c2288af500448881ab11a2115ca0884d288af0cac8cf44258b362e2c269832b12dd0f0e2d5832d269906b629d9362832b1584212857f2109064e00b87291355007e1c08d62802f0f0c3878193032a45e444481ad0aae15142a9854d002e23d42fd845709a64f34054801f06ca0d9c36386a7129d115e0f68f90803f222443084d30e0e457a00bd179032626241e181951112007c1de8017077e115c2698b8b22ea022442188d488af257419893670cca2b9a1e1d179032626fc452941f032a22240d68907280626dc33a851107820f0c4c48cbf0b4a3f7c7f084ef203d06b68bc862d137e11fc4c44193832a06b40c9847d08f618b44464193832a00941de80170782064c13c8df1019e11220c9c705032a500c4ae83bd0782115c442886d0c06113405480cd10ce076c0b2850116f6215c0c982f31f05115e4ae8705035a4934407882f077a0f04347845708991a3e2ef86030bf223e42d2863088af077c0d68195004a005c34780cf0c06115a347cae70cca3e0c44c832103ce134a22bc025002e033c0ef895d0e0a493440a87af08ae0c84700833109a5115e3828f830cca00141b283830742134a0d6c19528062574014801f004a0ef400b83c1035a21ec4c281df08ae4f14301844d015203344548b7b06ca001433281931f05115e4ae8e93101e1d1c0ef83bd0782115c485919916e202a464d898c88af257474988150f5e1c14151831127d248841bb8942835b21ec23b848108ad06568bc83bf078206549aa862d035a1a3c49f898c8d1f11bc23d89a0835b26244ce8471137d06568bc8195131206548bc81ad0d1e0cc433a895d077a0efc45c92d50b3616ac4b388d48d1f06b40ca81eb0cea500c2ab80290a8a154c2a6831109a61c4c6088b8b21ea23d43e688b9136e24641bc82cf129e059434f825306961e74422889d12ba0ef41df868f265a19946398d0e913b0c84933468f92ba1a3c996941f0b5645d446a41ad832a0ef41e18ae7095e1994273898912c219d44ae870706621a3c42588490fbe20bc0d689bf114a2c920d6c3c123d626741eb917b035a24620cac8e9032a22664ae870526c620543d781e106620e9240ec50121ad06560f594030622134c60887cd211a364438286750a22065445a8899114222740b5869f06da094c1a5879b103a1814309892511590656382895d03b6240c0ca891512e6258c4cc419586de14040ca490383b62574481897312c6251a3e6c5570052154c1bd84c30f9a0eaa474c7052806257401283bd130a37c4454850121ae134c60888e906f241d40548963167537c61de83c3096619944b08daf83c20cc47c1494392ba00a400f8025002e22a4485894306624bf46f893c4924b0efc1e089248a4f1c142934d91871a0e444814d6b8e26499a0c9c7050a4e202c3ac81db0a0205945bd82e50325358e38786a72361326e2fc844c98a33b7c718827f1e552dc60ef8b7088af115c4c64c41877e0f0423e846f11224d544d24be59dbe38c413e8d909793077c8514b8b8a8a15342de91750b6d2b9e1de83c3096525fe07190e092f7021c86649738c264c924b7c1e1256a489c33b893092cf021c611472989c61ca20dac891134a03540da478d877a0efc1e0878c92c70efc1e0935490c3035c06a886092bb1354394895c92c34234269432589a607b4188891f0aae00a446d90d9064a24ec09c8339062e4a3c1d54325864a492a4aed34109aa3faa0bbc60b02ed24fe1df83c108ea4d544bf49339c62415c78d492d83c60674494c1c302b12496072846c920f0e2c1c88311123123963858634914b182c3068861933a500448c47cd86720b32394c3bf07865032378c0af18811b4671f8eed04fa3662308c1c90dfd183e01f856f179230a2048c7cd18a1013e048804e8ad715bc5c54211859a0bec1084459a05e13da20bc0310ad21bc410443b38c1a182c4d281b5a802247a07cc58526d101b60ef870d114a14ac4078747101a2114a0085fd00da01c438790e30b362b9c4d293cd01ae02a407c407180da077c386852b101e1d1c03880f9015206d2131c70f0c7d06d61de85fd07821132038c61b2802034406b9189125901b62fe81df0e1a14ac406884500da264438790e30b362b9c466892880db17f4a0081df0e1a14ac406884500e201b4387940321c6166c36888cd0e1a0ecc1df83c3127624b4430893311ca06d47e18930836b077c29588090fb2203442287f50f920f5c0da929124c2098c0978459082e183c308856b09161ca2472c67106624ad2368c5fd0e1e438c2cd94010e1a0efc1e18ae7134a1b444d9813b284523362ab8029067608548f190c504c20b3a452c47d08ee115e22b897e90ef02a43b0c5df1b5d187e057919889a71d844b7895d077e187c1e0935512c211bc188890701ba184ca07850d07220ef41e1940310ee23944b388a50a02076c29288090fb21cb422e845b025a0f5c4b18be509a62494338897b0e0a06ac40c88cd09de021c6b583f51fa12396a018025077a031459d4877a806)) (q (ReplayFast.packedGroup 6 0x6c4298899b0f1a234c40a89bd0c16144c102820104061b3c93282b5110e1c7c37986e50dda03440e2921106c624d44a6886122b225aa430c38f040a0804101870b03ba3c347748ebd10af0d14180c34705fe0c0482d48158402080c7f3478d836208041018fe70f191e9e9f583888f3b19c418f478d836214c4367878d0f3a1c7c4458477133d1e762a3854f045208042dd8ed88f1b06c43678229074208044de871f109a3b6238fc3a1036214c43c6871f110d1e361d081b10a62120423c899a8ebb21d4439836b10c91ca67cb91190e3f11d443e47198b4a2b1a316c62d112a0dac470462d86d20ddc44f435d91ee25c41b4895086b70814101835b06ba071437687188a6303bc312871889c321ac27088ec874306c4932820304020ad40de83a089c315642a385550a9e23ac46f8fd9264d0e863728530836324240d884d51fd61d7448b41b1921218b444d83a10e5223740d8891722fe21bc05784e1123611fc6cb44e18362245c8bf886f12120e8439488dd003a153c10185f91b5a20ec23984e1121a0fac72541b1921218b444d879d0e3e06c44828ed32402140423d847d08de244c48d886f14f62432316c79d0e3e06c4482878d073a1eb440881e9122e24243c6871f036224143ae924f25e218b23aec4dd123918b6437913512190e863948015004618b4067879d0e3e06c4482917f122e1c343ae87590f4e1e341d0475d8e520054011862d019e45fc48b889b0152205438f81b110ad18b631681e9122d18b60d88905018a21bc38f879d102a1e341ce87a50f321eb43a48811040a47ec48081990eba02a410091cd121a44f4489920511fe393c48793f9123618b45ef479d836224140f081d9122e07a444d475d902a081435f85f912361d7444d879d18fd1d7639488dd036224142fc891b102a1af4054871f004600540c08e15019e1eb4882875d122e215e0cb8913074a0e22421c2dd0321205638f872911ba080c40e881522552076101922e902b1c7c39481b1120a08142aa8203015217e448d870b09863cd47708f071c6624041a2879d11361e3416e91ce8f3b03140f4886f0902245a394c2030e5248643c6879d11361ca438785fd06ca06c448281d92686409c05480c7121a21bc1ce87ad0e9247348bc89168f9b177c9a147a1819a17f45ac479d870e1cca3cbc20504060dfc865478d83622414198891c8e67033414b472992361c7c8bc8917121206c4482847b27ca2472393c0a926851c7e0d88905040a080c1b290cb06ce2402061c0c3052d1b6e1c186b184064862347c2030763180c14c41b1840a08040d893d311fd06c634783b10c3e24041028203123a06c416083271f0e3e0477a8e490d7e0e0c7c2827f11b906c60f6861f12020814190833d11820b040d8891b1f2223741038e2e8363187c480891d0582230434783b1040a18a42d3884d03623e34103838311b91a3e30f890106de423444d43b18e2607b41d8861f1202081419c833d11fe2304160868f040e23741c18de68d1f0814717462d89ae242230fc20504060dec86543a582fa0e922d1c387217d155e16183628aa727844ed84d913b91536072810e8a8b477c9ef885a8a770e040d045258ade15847214425807a1092288cde31c8a0b7478a44ef9ed63764269c2f51c75115e01e8117084b1c9c1e643c1808602221dfcff11e7d0ef636d90d48767076c0ec81d713f90e9610282030d620d8a192c1cb02b10c463859186853b184c39941ad8e1a06b20f3c357059d06d6147920e8357035c23b90a3263d067605782531b11064e5e68ba480e31efc663406d8dda1b12014c71f00f500962408632803f078c0ce4017802e500c4dd895d22f2270c4c88c41003e0c44269891f03da00944488c11211a23f43e688bd12aa076c0b2850106f21a7c12987a10a49009600f84d30e2607b400b8311123e45e44e1895d004a45d489989c716e223f2012c017003e0c4448f80d522f2270c0ef899118821ca44d988db064a01cca0a8796803f005c8bc89c3132231044ae85570a8a154c2a6870d26c6203c3a3807111f600a444880250e1e17ec00f88db0b7a01cc87187ff123d009600b8029112201c44ae917913862644620870d26c6203c417874703c21ca44d989c7197e0ecc8f493730c6a06d42d180ff01fa2f5c03484010f19007e00b8029112225748bc89c3132231043869363102a1ebc91083650aa615142ab854d00e223ec4078747004a17ec036891f1f9602a414e8277003e0dd445e40298aa615142ab80170a9a01c447d895d22f2270c4c88c410e1a4d8c40687f503c21ca44d983bd077e064c46d80870052308c48f85b712e636fc4d24193802e45e44e1870d12ba26446209363102a1ebc0f0832f074900a6a0088cd005101c64ae801722f2270c4c88c410e1a4d8c40a87af03c20dcc1d14029934a45bc49d401783561ca400b91790326260c1e0895d0052220474988150f5e077c407874703ce323c468833b02720bec21281e302aa01a419892fd0ffe4de4477891100e226ba212c729002e45e40c989830782257401488811d2606ac0ef880f0e8e079ca0189a7103a22c20f3c31109a6244419c8e0103ce23bc30f88b0805306ac00b917903261ca40f5802906760cb604393c88053260c468802907820cd48cf402983d6155c014831109a6304499887cd059d) (ReplayFast.packedGroup 6 0x17c2437c0171d99029e00b80a690db005c6024867802e2ec2430c01724c5216600b91c290af005c92a4853802e495a132c01704c9207600b918a902b005c85047cd802e42623d8c01723d91e8600b90c68f3b005c42c4141802e05023c9c01720091e3600b90068057005c015455b802e156a3c1ccdf1c5d19361009093275608a406181b10406054c8bc8ebf0c9a388c70b820d0f060cfc1bd83831242094c46f4783840a080472785e28c9b0804102864d0e673ac416e8dc68c9b0814117864d0d1f0b74789464d9b6208bc6f0461181861e5c1c3889e8c0b101497b45e38bc6263c4c384d91301178e2f184dd09ae26c22f1c9c109b626a22ddc56710a5164637686448aaf071c30845559aca44da287c60d11c90f0e33b83c285b70d9416d445b8d4a1b0221dc1e108750d1697a8344853b135c14e442982ea155a1d8c70d26c50e865c38bee871f0ce47c741b5813606d20a1c14318910db600b82a30362436a1a3c5df1b190d162ea903c86030cc496a42ff871e439a152c5911d3108c60c98e171c6208c46824257840609569cb8e3a8347080c0bbc5f91d3505ae2b385e2818706c4101836d02ee46bc061817706da0a940d88391040a08043d085f907421e4c8da850f02d6068c43580d503be0954054825711d6184c23b91cd237e1d0c096907b0f320c7c326905d05fe237a12bd11b018509560d282a48347030c38782a50bf241ac0118555226a031421e844a818705dc1b682a504ae0c040618255068a238c46f834711e648843d28799034605cc90288f0868f45fc12b434586da095c22d82a484ab095c15280c504aa081410082a51fea1e3212ac257054a030c12a836d0a8e08042a785bb117d0c068458257854a423412b429f82d646f212bc20307620db4302825502ee06c41c882050402080c43588f711c6035430681dd0e1644a47708eb518721e941a283470e5a0c0440c812d0f3a237a12ac17706da06c410191ae82ef0db41028203219606c43c188730d1e238414f89510e6624f4719912b103a3b840ee870b0bbe1114054844304ae09540bb90031e5e3ccc23f8428853f081410190cb053d1e0e15282050406432c0628783233623823c1c2a5018a20741b6c2a506da03141b682a51aca068a358c0e50ef10db63c1836706d90e8638782a50f4217e483588f086db1ccc3c183a10d620db44714793854a1e8489888f28f07081410190cb07420a7e14f88e10bf244aa27ecd8904f635da14fc2a50302081410190cb0bf613f414f43a1854a42341d04733a11a0a921d0c2a503d21ccc1b38733040a080c86581b110e625444a681dd0c1a0dcc24088e107424de419889528e670a941028203219624f41b6873311c50a968bc82a48c5b488483e82aa86bb1c1c4e042a7927a058c45142a5854a180c7f282a58c5a081410190cb036208043c188e1112a23cc0b181db06ba181475a8347054e0a9416088df0a624654471435d840a080c865835c8a6314340d88391040a080438692210f5a1e940db853110311e0e31682050406432c0d88253129a081410190cb0362094c12a825706ba080c8958205219620747198443088a17e47998f2f12a23cd423a847b085118b68ca87830c591e3619d83168c5b081410190cb0d1e18b4471478384f2081410190cb06ba1e32012c60d0e12423c3c180248c5b18b4770478d84063b821d0c7ab105e1eb43a481b104064dcc1d08fca8cf30d9c33c475da4424f2c443471f8f4a41ec3d6839101aa07743268303036d096e1a4825b069519e619190fc8c0b081478345bb8b763602298c671265514860f181a089fb033444f445d807249ea22dc0c510390e862ef80a9053d0e6e102820127a5096e12d8582871702a43e64369a18a230a1aec35d11c20de444f435d86da0dbc44a435b8e12182c81d91cc852f09e40118203002a509a0d8c1b107420a5c367871f06b611dc40a888a852f0e843c681b1052e081410082030d9e49947f382b510d21bcc30286e50dda222c06881c5039648441b1915910e61c24101887503c20d7443583691dd238ec13f93a486bb21d40f0887310e214341ae838b03c20e3c1c3886506460b040b18fc9222a439c26a850110fe4854441438b871e081410082031f123bec42b8ed086bb0d94399875c852f1e340d882050402080c93282b50de61bb40e2921106c60a5c46288c305823c3214bc1b1052e499437992110dca0d748ac892286bb06c4932820104063f9c14b83a106ba25c410286ed056a07141b1893d07160c844bb879312b10e2e101820124ca1bb437c86e51fce0e642a393db149d0d769709264852f0e840ef850d036214c410082030e1a0a5c1ae838b2442443493282b50de61814068921110c224aa1c5c297040a080c78683431dd10d761a0839b04060d6c40a838b06ca0ec41ae438b81ae077c100820324ca0ad437986050dda07140e59211126e0e2c19589c487171c341c587b1222a49cc3d684d50fbe117422d83d5083e134427e89ad137219e40998520852f06c41d08297040a080410192651fce0ad4376932f12a10d6e298820104063f9c4cf42978e1a077c2988205052e4464910910d128a0e944cb850123f622aa14bc53104060d941ad894510ce238414b82990152177c81f48678406219c81f8283051238a2433c20305020a1c71443a18742))) (q (q (ReplayFast.packedGroup 6 0x30c0d8887d022221d41c2838306f62194435887303b6058c12991a50f1220443ef8fcf25f646b4093411190fa00740d880510c1a030c1b28729244207849d287ad0f4a1eac3ef907b105e46ac8d2850f083e15740bb886502521404439928704a61efc807401d8362064406a805102d20a8c314862701860d9400e8393070a0e0c1bd8713116e22ac44a889f0a2a0a7c12988b3277a423c352841f0f121bfc08884f70fbe13244578fa1114d00760d8819101aa01440b4860d01860d94101801d1156257c1c393cf24d221dc47541ff8362035430680c306ca080c4b588b7279e49a41c385df01523a6c479401d832201440b480c306ca007445181ff114d00760d880d500a218340618365004e00740118203002a0e1c3eb93cf24d207fc2ef80a9283506460b488b910c905a60b49179110d05a60288169054e06441c581b101aa183400e854f06ba0fa41d288f3022213541cd8e0509c10e960eb81b101aa02bc5b59199129a25143a187d91f424bbc4a4438b8362238c5b5893c86bb075c0d880d506ba03f43a1907b211e06c41c5825312810e2e013801d004600549e2435d804e00740118015015e4f120c8c1b101aa030c1b28027003a008c00a870b0bb6064447542a781860e0c028819d22f225aa0cec1b101aa18340618365033909666f28dcd05be36c20d1c84d0c9906769e7838b24d105a63cb80510252030c1b28027003a008c00a816911d60dec471819183fe4f120b4c0510252075c0d880af23321d143ac80230302005406780c306ca081410193eb02c2210a094c18101860d940d88023040600541bf837b019e21ac43a8761206501468bc88bb00a204a40b481910f2e25320c8c61103221b6c3cb893c8323030c1b281b10e1a446491090030a021eb405487df0f2e25144a591ab0e1e17ec352845b083e113425484f682d306c409480d500a205a48bc80c306ca067412c81df032222ac451931924421eb43a487df01fe45ec1ff88a68323077c0618365036206440d180af23321d1c3d59221127a1a9c972419181860d9428081912232238a12cc1b101aa030c1b288f3116e25ac1ae85da833b01448bc80c3033a0dec4a6419d804605a400a80cf0252014445d80c3033a0dec44f419d83be1c5c0d8819d034602bc8cc87430fb2187c4a2894b23561a9420f84f70bf2116c254844c834723841d288f0833b030c0c8837b11c106460ef80c306ca06c405790eb233104a6028816922f2030c432888710e60e94441850106f6030c1b2911910e901460b488bb22f2030c1b281b107220674028886510fa221c0ed81630db6144c06e88752632488488c87ad0a021f7c0db8127910646ac8bd84bd0d4a107c0d14051833a22ec36d83d703be14340d880d5033a0d040b488bb01860d941c881f70bf614ac15388a310c6257c9a180a901fa46fc9fd87430e8a096483d87d90eb243cc8d58191032e014409481270e4514ae0d880c306ca1c34393900287af06740b488bb22f2030c1b2899b116e1b6c4b585fb07ae0d743ae43d7840208140d881d70a5624d472783d68a5706c406a80c306ca0c8c1ce87ad0e921c9c07e419d833a05a48bc80c306ca06c4432887d110e21ac0ed816304a64ef48d2841f0f121e1440887df1f9e1e6c8bd91910d9a1a5c34f852b110612f40d1c4f7092a21fa0cec16922f206c40ce899b11e622dc12981d7015e46948c19198833b008c0b48015019e22ec0d181b1040622ac0ce88ea8347030c1a083890046005406781b1034614c43c490f322ea22fc106839b11bd14c60ef8749202a239c0399175117d05a60618385117645e40618365036205a443e888710ea48843d687df2356107c0bbc0c303620e041c3914110e621ac890888282d3030c0d887d702d2266c1c08387129a23cc12993bd234a107c3c291410f3648b44da41698362030c1b282030e1a400c0548169070e05dc47541698362030c1b2870d200648843d687490ffe00b43d2907b0fbe446498c8613235645ec8d290f3011e05a427588bd0e5d05a61ff804d0772030c1b292210f5e1c340ef850d036203541c881f710aa12ec82c87c70f8600343e8928702d214c438f89268faf030c1b281b112be0e041c3893d11c6094c9de91a5083e1e148a0879b22ae2592397c069036208048d5917b234a43cc94387d70e5e41c407c43d793521eb43ef917b07ae261a45ed1ab22f646949b783ff250e31d43eb48bba2f222f445d899f137a030c1b281b1070a0e041c3897112a223dc9108253239522f60d8888b22f226f44cf80c306ca22f44b8931924421eb43a487df0ffe45ec1ff898a917b030c0d8838306f623dc4a880af27fd1c8e39187d1250d210e6bb88431b1d22e60f48886916b267c239898a9163030c1b281b110ea259414f893c915b1e4c0ab406380c63222188c33103ba0c422edc0af22bd029605285db04e522a60b8853a914b082c858858d27712286076802a913b016c1e044f382ca076c279489b8902077c854489988f24baa33dc4cb1ab219ec16648918a9e151c2de47f18fe220aa446c55b0d4616da3bbc387034917663bb80f88b1f163c9ee4017802e1762444c0171fad17d600b85f4910b005c8fe41af802e06ba38ac0170e2905ee00b817a886b005c21a4881802e4f5243dc01723891a8600b86a090e3005c8be45f1802e) (ReplayFast.packedGroup 6 0x145c28c81a3209a06ac5f143038a2a14641818453197a32ec28f84b9168d0c0e28a85170a362cfc59e851f03e90bf6215800b09250be62e3904085bf146428b8c79209a334a155cc5f17e60bd45e742a78b4a16a451342978ac2419a142d2ad1955096e63784b918d5095e12b825b254230bc603828517d9096e660828b03fd095e5e18baf177e09fc2748bb4846b062c5e741ff97fa13a460041f7888a12ca0faccbd09d2333a0dbc019011106ae66a82f51801068e0d18bc717d1068e22a8c7d05ba30220cec5190a2e13a496341918bee1e8421a86430b6617c20c2c815110905a69bf90a4827f02840a693a0825b48746ac41298cf604fc2664015834e13fa000c01522360002049c70f23ad014610282010676431200ec20504020da200ac0151116223c00e820516624d6c43c4015840a080400a80511272431419d81a311b1014604980c306ca06c4102820100a24314190833b109a193446488d703ba0e7430687ab119e20bc23f8b2480a3024c00e805102d1024e00a81b1073624dc3068093126a077c593892681270e6c10081f5109a230c9e89092802b04a400e81b1040a0054106812d01260cf446c884d030a391c71782e11b6106160968093067a06c400a820d040a061416f8f7d16c2233a0c2cf1705ea3732096c015040a04b2094c01d05f606c400a820d025105de6bb8d8f05be36820b4c33f14ea024a094c01d002a0144467812908fe235a028c54f0a8e16dc0d880d5003a030c1b282a3040a080412690e500d20c840a987db02d207741ce87ad0e9203fc7f58050825b0bf478b82eb1c5d04a60d880d501860d94096820d124624dc0ee81290c1a06748f38d8b24d20a1446f412d8362035406183651192235c0ee81290c1a06748f38d8b24d20a1445f4015840a080400a4129865e0c8c4614093840a3cb471882df1e090076000801d0126030c1b281b1040604a435f812d02ee235c43488c90e16400c0ce80a9276905de09481a2825b04a406186bf07060e1414b81a3117d04a68bc80c30d7e064414b86bb0452024c33281b1040a151c100854f0b6e092c190833d025205dc096860d030a25dc4ac84dd23e1064606183850d7e024c8bc819102ef05dc4b8419181860e041c38385030200040d885470402153c0c880d503fe1c248c685b7049a092c034832127c622c4471419181860e1c12b886a830b030c1b281b102ee1834385818510f2229c4c793cf2796400c56380ad03160cc42d087a923ce30343c8882d1f360be20c2c1b10c1a030c1b28185111e1c6443241858e1606c4061836527961eb43d58749105e1ffc2878415263243d4094417781860d944e2898b27ca45e4094416992ee25642d28970825b030c1b2911912ee25644b888750b4a137434541298362221c4e089bd130e25ac2d2860d0621049e0f18929226d04460ef80fc812745e4000801d00a3014444589bd08fa262a028c051110e11ec43c405188fe12044c3401d8c32030c35f8bf0802b3ac470b82df1d8d000600e8015000222d400e800100a211f423b897c80a3000400e9149133611cc4c3401d800221f48bc888708de21e200ac001002a21f42388878802b11fc23c897c8003030c1b281b100a2183400e811101aa009400093cf24d24c64910862d0f5a1e943d5874920f620bc3ff908f0a1e00b402585c7050a0052012c1df01aa1c2430687e10fb2468c3c5874b101220c484782ab01fe03f45ef926b0c6a012c01685c7002b157420a823522ed00060288111024e00740ef81b10e1214343069113178200540bb80011c56440c27584ed02d100060d881850842108c1dc80d503ee0004844889b17ee2d6c404802d009a15742bf87fb0bd241044128699012612342784001836206140ef850109d613b400091cd004a1d1c40792fa80030ee40ef81b101aa1c24286860d01860d941c8800117264bec0d5855d101241a4016804d20f61e6440c878104b60aaa000c3d50e1214340d8860d0722081410084d5000218d480f8839106219c425d8fcf20f604b409482aa8003166c2ae857f07fa193481188251056209c38e873f104249ec2d8800109b20f6a0c2c42303be0354384860d211e4fec3c4907b10221d2441891ad01fe49ac31a802d0aba4aa20bbc01d0222077c02887090a1a06c41018b71236e14a427584ed004a02a46bf816989aa0f540d8860d072208141008bd90c66170441c867109763f3c096812986060c7c268892e804b077c0d880d50e1214343068391239a0d6c8df8743210e166c25e907b1032193415583030bb100560888051024e444c00e81df03621c2430680250f1220e4847926b0c6a157400a928700461f4c8db88050a0e14a200ac1b101aa18343c482ab1782014c8479113012a1c2441c926b0c6a15741dc8015004730343ea9286802b06040d8860d0e1220e431a855d0b36171c3c482ab0a1a0e44102802303ee005413c828504fe033c8ce8d790c9a193c2c1881a824f030c0d8895f07060e141bd88eb11562dac4a2402583be06c406a80c30e9203f4012895f07060e1447580af115500960ef80d50e9203f407f8709102214a45ef850d0722444c5e0808f07fe049c25e81b7030a141c40087bf08564a1c012412781aa1834093883120f6423c155928720324162093c60d24d618d4215901924ed0446028801d0e12)) (q (ReplayFast.packedGroup 6 0x11f40d6444d837a460221cc3970272068a20dc70503be01cc20d443583d6038c0d1442ba7ee4f02211c4230856275c54d93f726b110ae23d847113ba4fdc5504423953a2ac44ef846f27ee2a8a210c495280d0ffe2ba85bc87e70d3442f43f189c64782030c06100ba068a1edc1230cc62f9a1ebc2071c850f1e353837b0d890ed61468f18874b02840d1439d81ae182c876439b9c8e3df411d8d3a871717f488540638de6164c35883e8801b00340314385801a163a09fc00d027d0da6006888c86bf003432f4307801a0c1a1adc00d0b990d1e0068b64862300346314303801a325a16fc00d0c450aae00693f0850b0034610425f801a4f6a12dc00d266d095e006865a846b003432a4211801a37a2107c00d220107fe0068cd683eb003468341d5801a46a208ec00d0239074e006835e839f003484041c9801a1a8a0e0c00d216106ae00686fe834700340ea419d99064e6a0c3c3fb08a6013412f84848307003410086b30d7217cc858855a81f30164122914681bb120455040db8b0a1d9a06cc5ef0c8500360068c5281630a2c82b407b8062012c116807a801b2fcc00682e9179d01263df87eb16fd003661a8049001a082c05893b9034612c2058c08b096a15cc9f6408b87a24fb2027c549229901260a9800d0416013c62b92db00921bbc373808b094a2f3c058840101b2111436040d98dde074c37385150382072428d819f0d8217e40848a03199a2ef40c580d88163003410592db038207245d68ba30162067c5be818b01b20fe45d040d98dde1b9c28b86c114860bd421f81fe816311045ce92c91741022e00680490355013e00680490a32145c28d82430b1a432483093f3219e15d425984a3004210f4223404984161bf437786e7114a4ee4121910e801b2fcc155832103f2012462b8439009e022c00680b10956129c5ed8c1319222e5464a803b022e014c11683b7209e1cc439a871d0ee61c6c814905907b203e406c812b0306061c16e82fe81634b64006c0b1009e012462b84390556135406e824701b64fcc2df84a91886312c31485150a32145c25c8b45168e13a428f800c81bb135496c408b8092315c0e781c1078a022c26a815701b7146428b851b048e4fcc2df8c0b004210f42fc84468117022c058c153189d022e045804f055601241908c4f0cca129c607856f078e1ef43aa87b30e3a00fc1da81f90a2a142c28b905907b2488c5bc8b81174607d408b84c10302060c0c380db0ebe2114348835c8117013c0248c57087230540458cab02a602c2045c3c509aa022a058d2231731022e25792810339013e0248c570872022c0278c3f07e2310a027c08b187e012462b8c4f02a610e40278c1507ea2e0a027c2ab0162313c253804918ae10e40a9803f0ade4aac3de8755041e0374027420f83ea0fd45ee92a3194d07d65c092a3174503761168b88809f15bc95587b3007e07e419080dd033a0fd402782dd170106765ee82dd18d503762b7803f25561ef43b8820906f203743dc88050e721ecc3f587bf0ee607e419082bf0d7e08d40278bdd194e2e64659849109d2012c03a827f255e14e428193fb041d013e3f5877307720fd407c8b811746045c0c1818709d2123c02782fe81bb2e3c1fa8c868163022c155804918ae145c28d80dd033a490c0588c99199e32ac60b83f500422e9c21e824727e502c692182ab094e02c4653419d997a129c65d40dd81161224257804918ae054c21c808b016232445cc8407194902c60a9808b187e0fd45c4408b855612ac627804918ae10e415584a90956073c28a85190382145c0ab824727e616fc04580dd194e13a48ed84db0161037662585150a32145c25c84e9033a02c626e8b66811718a421c8c4307ee00365f0803b076e07e428b851b198632e460c8117254210fc220843d00a630b46658dad011600342b485c7105a1792024c2ab009212ac05880dd081e0ff496c92ad19490376662841307f20a12058c2ab009212ac058822f0cca073c0e0821101ba07d2108c1cf0a2a14640e085170a362d345a28a99067a055c0438b51163a281c6d741f585562f3c0248211057e12a4255803b016208bc0fa825b194e095c1818cc284af10fc22082df04ae1c8466141f5995607d4950843f0882336c1a387211989096e27483bb05562f3c02482110cb20f4410286f90b361bd42cc855b0b8612a401d8563016208bc96781f904b612e42458ca10ece10fc220876904ae082212dc5150a3207040e48b47152e140419d8a410a760b2a108c4a9095600ec05885150a32145c60d82dd18e2084412d8c6b168a2d1c82c8501191a1f1a108c1cf03820376956815680932f3c15580b10642146428b851b009208442578c0b2502044c00d83e706b600ec2b1822f078e1ecc3de82dd0e3a1dcc3aa8c6b0256014c07c8cb1102641640c1818701ba0bfa108c049055602c41178153062230fa024cbcf055602c411785150a321bd428b851b06d2129c0a982dd009232541ad8b950cb210042098c9105de0f9c9218c850036324c94782cd09d2339c5558a8d27ca2aba024c563016208bc96785190a360fcc955840d0f662e645c6877307ce1964024801b04210da62578369250210246014285850a2e9a1b4cbbb0a32146c64c8c91082a40345ca435da5722d421adcbfb05ba319a188d25b171106ae25981a38912) (ReplayFast.packedGroup 6 0x16cc12190d30bde11146f591d9037e176c3ae84fd0f3628dc0f2938f08861ebc70b8d051c4638dc71c8e350096114c03847af84f63b9c7728d1d1a3e061a3cdc5ef22e2021c22285b3037e1eba3aecf351c663ad46958f2f0096101c9a745ef83a6090c8699171020e09e43cd912a86b73cfc17a8dd083a745c40438107208a030c114824f049216d42d987cd088a18ec31c81d323b24c546f585db0faa1d741ad85ef0f851d7613c875d251a3d0451b47d5888a3cd47198d2b1e5e101c2b780f300f91f36043824922e2041c13c912b01364ccc5f8475da3b2082c0e681e5238e1d723d7c1eb09191be67b982891c7d0fd66828e3707ea38d227ece3b04f63ba2140d22f09fa0a1c1408e228c2b3dc42028f44858f09e493f86f8851b0a347198d9305163cf2083c7230bf216cc2da9175010e45c408382790e1e476487086430c2a4c6c060838927d6081416346f9984a48c45db41078f5e041c6f586f90525041e13c81070f5d1f1e01e8db08cbf103c7a34107810e07ac8b5810701c6197a3e1c31b0f221b8c3798ffe8f5f1d9c13c91710f374c1c5f847978ad234623c8c67d06351e2e33e91648f1307fc8674785869a0b2c2a88bb88f071c14861924c84af138c342823504ad1e062ee855a8ee3028413a42c78ab60b1c42947678e1e41423b0c85910a64382349c7030d251d7e06080bb10dd1abe2b986b504bd1aae1b186ab0d5d1d762c682108ea315c435e86b704bd1d2635583628e6b1bac39a47439cee0fbc74046278f26189a32dc65b0605197e912865f24fe037c0d147358bba19f2397c041013a06bc3c6811d099d1ca681a91de8e4f10c43bc47238bf219022c8c6e10b211c86030821e8e3f0704108471997f206f497f854904211c2e33e81aa801b00341f346ff8082083a37eca8724e62a6a37cc1eb01c60e641a98269034603040418106844b07041124129834e04a237ad0910cfe156a268c4d1166d1bbe222913a8dcf154413a425784ae12ca357c6af0ab51b6e1c283e88cfb1a0433e855a84d30a8c0d8839904d20d4c3c981a28da71ad40d545d78bae06aa362d0911b911a8e19e824e8d332cac651840d0fb51a562e8855a8cf70d4c1c4465f86a6028495d465b86a6068a32ac6b70d7a06aa308c6110caa354c1f78d508cab0fec2038fb88c9f2bec1938b22837f06fc0e8810e8c6700cc2b090aa8c5b1654a12435b841607340ea831506b6156a313c1750345188e0e281bd0341187e5478a9309b22a2a0e9c0c301c6222430d90f923b2074c1494483880242aa1e4c51f09061f9c1e4461381c60414859888102ea10e228bc5171f8918467df8d5507ea3eea2fec6b90469176e06185da8bef05340a3825a827f027c09f45f1829a17ae0a381a283e307c408645e986164a32244c4891a2101c6019807900e21cc22edc7cd06c117660e082268b1f053c0a481a28aff21ec0d144cb89961e0a29dc0551ca514e617482ed1c8d14c63c987508a1715441654507858609b401544d1864e2bf20b3c1670afd0cae8ff84ba81b306fc0e8810c80a7014c04384d080a7134400080530a0e45e406c858f0aea16cc8ba85310655141e29d84d0865714e44f9847d243e142c195850680a7036402982e91c75173637186f30c85170609a81248b6304e42d8453b810e14ea2d8c31d0b1216da2d0c5f9140511ce25d8f6282cf11cc0b38ad688e74c8c2398ae08aff27a44f640d981b2146612384d089970bd473e417b96263d4a06cc05301b20bd4718416788ee2b6a06cc58f00a6481c2ba857f088210fc79684ab0952134428c817b1e42168414d84cb0b6e059c6b0855b0e1e0362265c6530cb216dc2658167097639822d0d29b1b92496483292950b6e0714812417b888210fc25485190956481c2c484cb02f64a6c14d917909763c920bdc0430952153c040817b0c8d163e2c6824507fd15fe2bf8f208b0748fc795457fa40e3c747968f1f1e4e12ac2548f251e46114c2bf451984f23a6c28c909c8a6b2e1482485348aff1b4c1fb851f0bd62cfa029c4d1010e014c6ec453ba2f2280a029c0530a7514f66d8811985d63792029c51d14061c3c26892070a7a37541228dc700a612946ed8ddf1b62147450185b3000215d406c855b02324c5c32141199796111421f86391ae6375c0ea808f006e04646e6453d8aea134412280010a3a280c2d9853122ea487c12392070afe03642ad86950a7915fe37191ff0a7b37746e784d909ba4cfc1958b028a7713448bc8a0322ea134412391791b9e280c2d98001048a15d42988539990227cc1918c3a8a63339c371867d01b2156a295c2eb1b9d036630a80d88a37281450484d91419146692c929a8a2f0bd46fd451583aa0b32289c85b0b1216f2287c471149914364eb84771529142e4fa84771601141e9b689fa8a0738fc6ee82dd1e1d0bf67238e391c8a385c7208e3d03f60bf227fc5f90b7d13c642f912d20990bf62b285c5077213a432588170a7a1f443f782fc89db0e4c38b81fe85e30bbc1788de489a30ffc26885be89d738c41728db089c33c641778dce89a3161c04944c19d3612ea25ec1eb2622056225dc9cb15be2b6426c8ada897305e40ba802a885715d425c8043085512e630c9304891f2764239847d154112369c78f408917078c42b81a30206067a244c44323d50ec623d83b088ab))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc8ba809314d607ac1948a6114be123426e829d08de3d8c2718a6283a7214c80b4193a2fe0e84043824d0b3607ac19490e101c24074085833b0642000c0c98ac115e62b4433b800315e617e406285cd047a28c41958f9c83270e84043824d0b36042c19d81eb06520c84001819315762b2c56a8acd0cee4ac40e941938742021c126859b03d60ca487080e1203a042c19d83210006064c276919f09ba11bc55f80c50cee0c0451744ed821607ac1948003158a2b9423785f9018a173451a832b1f91064e085800315be2af433b80030bf203142e6832b03250e860f583290642024c0018a5d14c2297c1d0848da2fe299a1d0ca6b08de467a194c70f2295074e0628a2a83271efc39840f99d3a0b22049c22901f2074c049858d1b3e030200bcd9f03d6005a049c0f9012632bc0f5800303264f241944193832638c2049c1d301f208a4049858d0bce030610581cd03d6476400b40938452074c448809302720e5c86981eb01f2042c870825b01c20304062802b04524fcc9668db30bf20aa42148389041b1c3c363409383a608a44489061012603e41d090d303d6153400180f321c20aa4070901d188a20d427687a10aea123455b8abd041a34547628eb7270e16ea049c1d30c72024a0e9c0f912fe074c114820b039a07ac2c890e90e1e07021ffcadb035a2b2a0e9d09301f307ac114807f0106074c07c90d303a608a400183ff195e1f6c04986f310b6025495b87cd0db90ffe11481d31122418403f81eb02a61ba404986f30c2e1e842b987de83a71c3c11481d307fe19120e9c70f00064eac0a9920b1d7e19143798c8b065503e607c93f327de43e407181d308711f8e199832f15a91f7e0018153258a482c25d8e3f1bba0bd47ba47db845201fc0f58dbf0dd2138c64e472f86a20b2a374c89101ca47ac6df9127193a43bc37186e90e5d1b7655e8ab70dba2b2a3ebc06104451f566d8822f1b8d1f3603b920707df3c6c1f78f1c8f7f0dd4516479b835a2bca2b7c6ed0d8d08f61ba8a30846f15bc11e8e71046e355a11ec239047a342a2b7cfa71cae08ec6a5422b8456395c70d82331ce108ae2b7823904563b5233ac67515b10e7e383839e8ecf05d442c476188723404862432b89aa0caa194ce1d15aa0ca456244b9872a12e2398cacb15be3e745164633a67618ca38dc1cd038118ce8aa87a08c4f2b2c9398ada86c732dc1b1844a825b04b47274363814a0d8a001c5f90005183e0208627005515be764822f1f4d12e625c858e82830e5c0a0802b0346047c18f419d833a491a155c2ab27ea156a242c22b1db50ffe30d906e87973c6c78f8f271e0a3c8c3078e30877336840fcce4704fa3bca0c3cd851aed025671d8ebd04563c8203cc395034501c66ca8e3504fa3b8a001c0030c81019e77b8e5704fe3ea200bc43521d1000e038879b0c52418444883ff0ece43e400b804521e215d403b84410b7a43243d0858900060f2c0338e2d1c3e3a143e18e8880cf18cc05d80f3030e15bc033802b02263d7401881f927120ee404a871b0e621f8c03c8485045a114c76b418780623abc77e8eff045a061a319cef11a36359c3e18d68879735bc7808a6f04a607d453f400380e2224483080170aea1e8441a90c90f36456c8788dbf088201dc3b390f907fe18a407980031c4e1efc7118e1702f60f2c71c456f81761e4a001c27f0ad215bc3198ead1d523aac02680028c6709fc11686328adf34946908d230b8a114c3b04017802e15bc72247c38b920f2a3b0cecf090915be00b876707fe18a471185db0b8e159c7fd43cb812a114c95292be820b3be413d8fa8802f005c3b390f900e2451c00d8019001e22443b04017820a005c3b383ff01e6176c762856f009608b484141058ece43e408280f91e9904163b38f4d002e0414038889120c220d43d085731efe0bd46f141058f3617343b380712256040c082906107961f0c21c81391a020c7a3e1c071067d0f2e3b383ff00e231443878a770c861bcc42d40178ece43e40388891002e451c007801900361d8200bc6290f3601c49f9889107fe1d9c87c87bf002e0f2c079827f1d4e176c025822d26710f2e3b38f4c802f09fc079810301f20d8475385db007e0f2c3d987b50e3a1f942428451240e05ec95f8ee7013a005c21e47bf8ece09521ffc0710ece0ffc12a8f4d07f6101c0bd90f10bb501de03b805287ff1d9c1b082a907fe1c3c0ff43ff8ece01c412a83ff0e1e409c8e0817b07de176a3b3c07127e609e43cd87672599184e02086128f5f1e4c0ac47438e860fdc2018e72885739fc73a4077a1e210aa001c453090a1f8c3f487bf0e72000c03b479b84f23a6c038876727e64bfc8a7475d950e4c6454d46c3950e06b454d4633950e2a6c54a8a6f06e64eea2f7c4e30fed176e9bd8f48891338cc79d823b1a55120e67682dd1a4d0d866128c5904fe2fba10ec5890d09079610e802a83a7028413a827302ea186c44041078e1e1b0a038c1d300e21904043824d041607348b88107208a03cc314822904f211148ec8591272212241b08a37090607942cb938e89133a1c6f54483a726120c13d8c232726347c7728d1d0ac642aa0e9c229020e021c8b88071049a190431480f30912074a241cd051c6e18cc71a41d39c663cec6958f310ac600c4241407183a645c40438107208a03cc314822904f2) (ReplayFast.packedGroup 6 0x3ae9eb80eb01de0f9a02fc05f1a2214fc8b348f19c8e3b1c1168d3a802b005416548ef8d661ae412f487590ea0bbc16b8dec91db424c185825881f332d41af82b301f10ad61b682b480fb03d403e48eb806600f467448e99c6a3d1c11d8d2c90870c2c65a42d985b2210c71748e7a3be40b494648e5849a0cec946436786ce287a2ecc24d0676176233ec67d03651986233846501da4e7202fd0f71a22198402f82b491c738ec82b8f4291c3217c12c48df9c763d9c11d8d3091bb39047bb823b1a69030684d86f70181156675a8d2b24b63cba2abc55909450d66186830f06b2155c0d148db834e12ba46bc9d7153a120454d48d588fa11ec4ef48a181d22282036c6e500d906ce0d9833e86b3068c1ac888491a740b419f40c18276133c37180c091a3169c31840c18dd61bcc06044f5859a04d40ab4121824213d22fac66d0d660e142fa47e3834e0b6a28bc6eb0de61bdc060407980f20b32179c2f30a2d1b163f18df28bcb1b142f248cd918642ba455c8ab14bd21be271821c89a321bc887425784ae175a191c4d106460cc458848c98cfa216a1d2c09f0749231600992529187032405e87928a1b143432146a18d42412a460cf1b1c62314482b48bd8f42190a45dc01b01e2005a45cc779110203b41f54105820a20fa286d027193d123e247850c8d8b40dc1e642838d4e0e220b5d2970d89041681b816a80cf04141418066916f19b4337855a916b353c17a8cf0910f221c5438331153d22ce5598331151d22c67d190571cad224600d8890915f16a457a48ab93ae02bc51147d78de21f5a18ecd1106390aae09d80c105561bcc66c93a8914f2a9c79248a5817645a233cca5d14b219e452d450d8a1a2a6a451d3a70eb905760de815c910f0cbc1998b2291073fbc44188871e7d0f960ff855a863b4a741f28a190b260c7244fc62501de0af244cc0af148922560d583850d09224600c817f00c1223e69c8d0505163392141c28305123892082c1051ccd223623d91d2911718348814889815e065a443c2eb1c65221600b82ce91073fbc78c488190da119243fcf991c1a0b7474b487d9646169c5904879a47a2aca43bcb1906ea143a18fc31f028121d67c482dd1bf5145e28b8e6a90e71c741ec43bf9cde361c1178fc6863f008418f81a285b70b6c1df48718d721acc385486390c63ca2437c6b503fd21ae3158de290d3066c0cc81a290cb0e5c00b920c8e6b1bcc39a4285859e4c7414242f39bb20bcc7b54813902636c200bc11b002d218e3158f2a8147111c23580a28fd31a9c0ff47318e621fa242bca5f15be169c56e431f863e05e494c4855a25a217a40ccdd510323d5203cc11f023601e4165484d85ea38fa327c5390c9d210e1778834890f38dc71e84871c5d084e2c0821290733a6c1a6828c906b0b74783482d9c66415c797482b8c060a6c150837f2529197e17482d51c5d185632f8614904f1f6c72848259c62373c16e8f0490374c7411a45d78ba6175a0f8c0e503e11f362e38e228a7b09e43e645398a7214f240cc2f51c6d205e71c82f51bad204e1798e468997132c72147ffa01a4a2431086b08e7b3afc39e465f8ffe197c7a147ff88061cce2048f6686b70d6c7194637845e1cca265cde105ea3df212cc4cb04b10aae31b82aa8e6316ac3988b388fd31cc4548470b872e1c2a3f3ce5510791f9687b909d0d911e0601f87808f7f103c3df47df9d2239123edd04307b11f360528e9a8a1f28fc522850f14a51efe1fb8f508f3b0b1c32a82808f233b047bb822f1c811cbe3978f46854f0a9c52a85ab144903769768ea325da226406e478d90da11aa3c2c81505750a1e6ce8e43050e3cea3c0c0391aed1cc62d485a515251cbe75b822f1c690ae6937805924da038c15c471b9c7e36641438f368d1f37843478e428a0f080c28341838bfe060a279c50109e50c960de83248e330a3c3c246f9855a1c6220dc47d0835009624080248d5b499444242658d9e0992330c6cf0f3910d6330872e88431ab42104399873210d21e3c713078d1bd623c91128d9f1b3c00046f184161c6a374c70324890b7e1cc82de86ef0ddc378430985160c220a2c683028919460f086508dbb078c9ec440b88164e2a327cdcf1c620bd479646279b62372c13e8d728c271be479b45e79c6a3d241458d948b7736c46f1828b1ae5164671b8e391c2e38ec3e18e228a9b374c71a82dd1e110706001800103810fbe7a58e3505ea374a0dbc3ef1e41004600881b6885710ac74644ed8f22080418b448d853609dc1c5c29b069a0a8218cc31910e10ca63278323268d000e194800281270dfc13b4017823e068a001c093002e01dc1c580028743069c259432d9bfa39b416e8f8a8653021c049429d8f1a133a0e0c7a10f01024e9a28002802f45b4001c003002e07ac19680928007005c0e08caf00064ada049c0930006005c6578a5d1b8a070600b81c1010e073622690e08383000c00b809303d60ca4530848d14be11bc790419395961efc31340c18dea06aa00bc193041607340f5823d002e0904121833b21c21644071870f0bb1005e0c981eb047a082c0e681c10b1a179c8a38017018243e430d8d6501324fcc3098bb88383064c0f5823d0e1e3a1c0e0423d8416073402c91d900c1070610581cd21d2451c2c881c08327024c00190d3032645d419c8a5714b2)) (q (ReplayFast.packedGroup 6 0xec629392b3076211bc5af432b84520cac0d6832c89170e2c285848c86c71bf41b18ab3151e2ac41cf83bf8b4a1ff21b1d3a324e62a2c5498731244d0cb6398887c86570cac196891e865716ac2d38b52863f06b443c42db8316142205cc1eb0172454408742d1810e0cfa0e9c2d1063d04b6043926d21660ae41cc85490ee102e603184b1017204b419c87e2825b02e4061808700c612c40a3833f120204b4043808303d612646ac885310b2405c0bc80a100be0512096c06309620c7c16d40b980c612c405c83c711c102e604380630962020c0a3833f12020cac24b84991ab21a0c0e9812d1c9e0e641008aa910b2195405c81790711074e0f58205059e0d3c0e9432b80c612c412c831f840a0aac82641f1820602ec2f581f1023a05fa155c1eb093a211c42c41f18206096c307406383e2018c6b541f18956018c0f58159027204d40ad808726ae29d4412416b82f21d9a084c13902ad018e25584a903d614bc0318109010e031436e4109a11a168c0f580030b7e0cfc469813902ae03140d286bf02120e5c2f1848a8213313424582030c9a20ec45f40638956018c0439151010e4382031c16b021207ac255852f0952000c2df806303e2234c7b7831f1eed07c603180030b7e05ac08481eb095614bc33684a90af60e4c389836310fe07c4708831f26a6503437586f30cfe47043588929085e103c48182aa863f2a9c26d85a7065907c625580630cda0d8c43f81eb0a5e1fdc2f1832a80c7000c2df816b021207ac255852f0952018c19f88d30272055c03f808303e2178c55384db077e13d4185830f063e03940818ed9223a143a27ac0030b7e1a3a0f8c33f0006140c102830b061e0c7c07281031bba3d8c6cc818b0a1d018e25584a903d613d49a9940d0fee19fc8e0805b00c611040f844f5895607ac297816b0212000c33683630a0616fc55384f509b72d4c5b684db16ed13d6001868f077f4ebc196c5a916a90cae25581eb22a20f4c196416b89521a9432383bf09ed04260f584ab0a5e19b4254857b00060f4c0848c11067a1c4c3e2832b06c621fc70884f526a650343fb86eb0de619fc02d892900c6103c21f844102d63a6c42b44f5954e24ec25d436386720d8a195c4a9095619b40f5852f07a6042419c83930656051c03f83630a06057c9a9940d0cfe470460f8063077f11046b24363a8320b2a195c33903d61fdc27a850302bf18044a2410983d6000c084814700fe021c03b88d306560cfc1cb832102be21fc7088aa71692169c2d483631646292449e8375088a1afc0c183be86c7169c2d4862b109e2c8a195c33f072e000c102830b061e0c7c0e2885301c60394081800d05860cac35f86030be60ef497f8a3f050212ec458432b81e6112c415909d0a7a0cac39e431f872e0c7a1aeca990a02288a0afc66502be0c841ae86011a8e0d8c32893af0b4a2a5a300c4dd09b225021aec94306ba180449c8b4282bf4eb40af84dd1a8e4ebc15381378a022ab2084c1eb22a2425c0ab8439026a0b34084887f03d61fdc8a885e3065904260f59151026e1114084432d914a22b20afcb7514a904de8a881eb212e10e419f90d102ae1fdc190866500060cb449f894320be1ea43fa813702be48cc0d6894596864ae449cc50114a104de09b8441017624543c989a3131e24e48b789b092874d4451e493f83d6055c3fb915106420d8c3288373127e04224a0ca410a022d1249fc137088202ec48a879313264bcc4c04363a67e140a196d09703d61fdc8a884bb18660cb435a838927d6080c13488ad01760d8a49ece9f1c260b747cf493b840e390249bd35d161a4b7a33bc67713ed24d60e581251141048609084469263149471a85631e8d24be9d88e429257008424c829c82533564094491385ae3732399cced122634ea201c0010056100c06745158e661452322c70f24121912494ce091d1e0b747ca491d9c763cd41778dd881ef077489280f6922f247497b48b1922e3f02115c22b116108de11b88b0880721ec09243c988060f22493c5171d051e1636787848df30dec61546cb838a1be22eac5d50d951a56101869491ef0004001898a8e87000400188f68c1f0e5430746af8d761aba0b4c169184506561db819488571d0c215478389ba1e0a492caaf0a022aca251cae31a2627b423c8ae0831f248c0c7818d1ae905ce0d0816d02e6128a491cdf51f4a062c6d1443b945628c4519843b1391130e2e884c3232513f627e8f349243241c763411f859a0b2c08f90a68d970ac497f436d86da2054365491f96ee06b459c45178dc6145a48ec03923b908c60ce90bd04610bde0ef82f692372d74385491989e212c248bce0705de3a3237dc1d10df61de248ac77908ce18841f5491385ea3412488c6630246243a02ec24304820cec23488e500b91986234921d0cc1243e450890d90da1de2485cd01033d0176232846700ba2dba484cced1bc210046ea49079b8e0bd470b44d389a63daa482cd3501ea366a481c64d119d19f633e833e906b374441a8e3292030e5c19f48ff97ce152c61b48fd8b0215845e248fb861e0d440d548f99e8e415c72148f59e8615ac71d4733872a0b22393c02b11421c9a30ac6150e6521364268ddc8e673d8c3998f4291e72a9c7b145f58d7217d2006cc1f001901d6018807487cf017c94643a18742096202fd0f700bd) (ReplayFast.packedGroup 6 0x1694348407f8b4e0f5a031c6bb0da5007610080650055005e36082830009005605083570dce2212006c1eb2626000c03180870b7e03640318103001a04e40f5839704b602ec00b81f30029005e04181eb0f5e080400e4015802a036403180bb0c2a0034063833903d6040c21c8161010601fc09c839704b602a4070864d0056183c00b8389146e20d2070c08714be233c5118a9b150e219c1ae8bf4817703640318103001a04e40f5839704b6054c05d801d04020364031810303d601fc043800d02720e5c12d860f02a6020c015801702164cc421c80c7146e05d44439364803b021c17d81eb10ca4eac00e88588177018c0a9800d09c6151400a937080c7036406380bb000616fc03140c58672431442d86e30cba1d841d6406381b202ec00681eb0272055c27384d527920c842f7838f072e096c00a80c500c60c2c8ef8c2320e6476463487a701ca20d2031c00321264e444518a9d150e2a6c23a8bd300c6476489e8a94818b038487040bb801a04e419d897a801b000c00680870b7e036406380d9001a040c041807f018a030c0f580bb0136183c3c9811e8177003409080c5021e18bc05d4121818a0364006810f0c5e021c081808300fe030c00a81eb09c612e4090937114ee28dc78c4121857218bc08180a90ffe04842218b9122564eac00b8678823f04b46ae410f801a054c06280c301b202a400a8b91095e051c081807f03d6219c0f8400d81b2031c006410d9bc21034676400d801a076a06fc0df261a28b2072d0ad146d003606280c301b21d7c00680c5232a0cfa006c0d9018a030c3af8229002a03640548b9109ce138c26a80c503d6000c190814b067a003408693b71082043c83980e5259a047c43b8558823f13f40c9410d8452000c079824d23be04340879073047a0394365822715d644ac2a58183074104360c9893101be3cbc69592c31e61037e1b983791471003600180df1bfe21040548b91021e41cc8ec80e5259a003408f861107ea21dc43a40df849a477c61140c581be07ac0718d6b0189038e271813b02b1031600a80d9018a038c08680830886040c03f83890d7e44ec25c84b3225a009c2ab40c581be073205dc0d903d605640e18135018a02ec42c4121a5121ffc2a781ae821b037c06c81eb00060e248bc83950242020c043810302d6163c0869017042105ae090808701b2040c041807f0712037c0f58003038619ec0b581590a9e151c2dc8a7518a206fa090c0df01b242e4062875e81bf005406f81d101be04842ef81eb0bde47640e981dba2a243820e9c33d072600540f5800309aa139c0a587c5001a0e6460f8c230e42424c54d8a9514de288c54e847503b6222a090c01501be04840e8c153227504868ec801501be180c06c80a903d62e4435f913b0966052c0d3839904b649043d340e3818e036206fc0d9018e04840e881cb03d6036408185ef038a055c00684e701ca038c06f8321002a000c0e9833d0f8a1c846119093153e288c54b8a9d152a2a6c0ed84751f0619941d041d383a207141c48447014a1e9c0d39259096610f464f86bb0a92095a090c0d9002a07ac870808701522e442f58153067e0dec09084ae829349d407588e481b300540f5800303ca0364061914f0396037c07180e5219a25ec0ac885909c640341158b5d0216074c1618149251609a4441914d0aee15244384149854216fc9b88149051a215a115c003229e072c0f280d901be25ec0f58159219a0394271900d0c5e038c00a926d089e09a413c85bf14ea429411593ab150e0dd451142698b7e4894140937127560aac47c4211a4da16fc53a93ab114d05266f08f471b3a3dec7b6921b1e7504360f5843904d20b7a06cc21101b1042e18b831b0b2a43a206cc0d903ca35aa06cc10b010e35940f2801503d603641cb813908720e6460f80df089e2cec224843302721af435b85ff018a246a06cc0d903ca12f206cc10b010e01fc6b281e5002a07ac00184e3029216fc1cc821f089e4eac08680d901be0034912937114ee2f9452f42aba2c2215c3c788ae837f0e240df84b88423180c15541e5842246540f242ab802a113a0f2c2110186042c0a3815303d607941cb8d650872307c06f8015095e0aac59d4211802a042c0a9913b089d0796168810a82f3477c15e889f037505d61c4835302ea05e41a781e5232d04de7d98df9031636a2027d0c5009e13b2031c35d08f604dc5124015802a018c3274203a01a470433f9352818b080c10287a70185005600a80c50aaa00520dfc64d117d02e61a380b90342071c44240b9833210e416540158172054c0858045037e47640f59073021e12940a58003002a08a42df909304021c849e18852802b02e40a981bf03d6138c0a591d9001a042c2738063000603cc00a8339067a084486f82f30dca108a108c3a9088a096421a86c0802b02e40a984e30216111425284e700c600140a981bf03d6052c8ec800d0216111426a8321002a0d9400180f306c62ecc211401586ca07ac0a9810f01ca052c08591d909aa0c84001833b002a166c22084f909de2c645b1850f25c60764990893708de1eb200ac33b03d6043c07280e1021601140df91d920e60c84001824d0402082c10888530a9604942208015057e10d42ec870109de2c645b1850f26421ea43d6879510220c141d88b05161e11c4585446f9022))) (q (q (ReplayFast.packedGroup 6 0x44ac0b345478956056a2a2c6871bc9150e0f28e0f13dd07360e689148a6f02040aa40379d363da46cb8e3b1dd200dc2b48304872328940578a6883e70aac04380af11560e440f94515a722143e0a986148a17003450145098ad2158c7bd44fd8102021401544fb979613ec5cf8c5b05ea2fba27dcc3105ba2fba085c5c7021513e62b0860489ef228423344f5a2ba04aa1dbc11300550e462d38a0a81b70edc06d412187221e1c7c94079824201e226dc66114050d66021835889a3006c0098088838f07140e3417981de05e20c9c6f7032503160f680c4899b004c495445b8e22116a1d6c6f3075911861bd8e1885ef078400682f681470714051444990da22e2118c22904610fa635d84d087c71e7474d436d8d9e0db207cd29f01f10f7e102891085b30d9416c439389ce1ec21bed2290006000438786c10cda1c521b0c5f906c219021b8d30f0c850d868e491750e2e0e4c26891c90e2e0dec6d981ed0bf2000c3219051204e4d7c12c421b852643fa0c7cff30ab6086c1664189831e248c6d381891bed094e12983710f3d057e26784cd0b260fa208ec62b082d033606687050e0e2c7a066cb550e1a2c8a049c6210ef203a423283df0b260f8c2c585970d6211a42a7845122f2024c08e815f02a60d8422492170082033401580890c2a0df431144499d3612ec75f84da86c3054c1b084610452112426dc6d11b323dc47ac8e3f1dda00dc6639031257911860a9889d0c2a11243688ebf26ed11263ce84ba86c3054c90b86ef0c45057e3108779037a0714232858b0b2e1ac437d824b02bd044623e92710221024e3108779037a071423286b10df6024c1b0815f841e22740208448812718843bc80e908d2057c2a486030542024c14d415f8c4211941ef917902a61de407481c50b260f8c2c585970df6153c020802b0112339c23086450bea111c88484a9062e170493e837f123a13d47f68f371e72057c26d44f589ea378c1778e4489eb13d46eb8ddf1bba37846ed84e90e4913d61778e411c7e390c0c6851f0c56294a230c62108ca0f8c020854f0ef203a401583df02a6040425883d7a09a09621e0c24b01110d862cb858b0495050646a88d6823b18842a480a525fe1de2066c3e30b16165c27a86210a9e152432080cd023a14b496680c900560d8422087790c460df41e09093028207a41eb437d8a9e032443d854b04960df41c084bc86fb1704254825886c3153c1f1811d019221ec05481e311862e440d18461088d04761f1862106c203342c5864108c210c408e81a4819b13dc06684f50a9210c41be44f7819a0f8c31083618a9e1de40e281bd01d2207208ec6210ef20d8422080c902390d8627a86210ef202941f1858b0b2e3a6c0a0844f0a9e010c163c87b226d0506849824d14bd04d676c88e2823b18843bc8593023a110c0f48655188e0b1c0f2411d823a066c227411d8a9e0f8c43d802b0b26165c0a0811d188e04d40d1411d823a07a40f2411d8a9e0f8c43d84f50c421de4052854b00f20d8408e85c089eb47e42cb883c89e339941fc8e58801700d41e687bd0eaa002c48b40b7806a02dc0c4800b801604aa276c031041221443b4847910e5013611d804c8613158c3159013061112f619d82ca8973092c37890e4895f1b44497868707710bce0d282f2893b06940a544758dda13ec64f44718e6a4592237ce411b360a2c7bc443b8ab6086c46444238aee0af4477440183c605640068001118624b21fac00d0002230a1f6c0eb10790f9623285d508cd0f5e7a6825526fa104c46b42df8192100a0e3c1c3038e196a0eac1d505bd0ec601b828b25062e121d6c6e3061e145219ac707066a4b721ccc63b0f110e5e1fb84111a5d0e562c584e486c700349df435d80b20d6e020808886b30164044420184761004026c04d0401013e09c804e86572e14184876b0a6e16b218fc04125a20044403820e85e30d6c1788812863b159c202862b1ff10c6e7a18f691bb23d5c01e9162862f180c1c3941c820f0aa4083430d921606920bcc1790d910c1693d91b318190bce14083bd02950b7e1ac807885a3150c29f9106857b1c3c2b986b30bda18e42fe83e4857318ac20285e4835b2214167802101e1052e51a814b22f228c20a5ca2d0296137415c8a33057a06b46d98a2a857b28a415e8a1d001a272451a83c314590af615c8a3322ea28ac0d6c1ad066228d215cca35001a18a428e82b914560cc421d42b9a82228d400689c903be4bec407882f112e224c50e88d10b4e415434586070c120a0e2b286672081052e516814b08fa000c4e4426984d21c24636426995621c0c559425785920b2c01086e6847b1b942b7422ba01203ea044c00d0111089e00680ce842306ac187835e840300c482941f3941a02bc52441f181d61b220f5c55b0fd22ee20f2cadd13ce120456d41db8026006c04440f180aa03c20e9cf131a4e08ec71741d1838a24d20e6c3df124d06fe6bb8ce5047636720c9c0610c5905d6382870915e905ae36c92e6829728b423d8a32825b0eec3ba4121861a00540d1411f8f362b52087c4b50966131c278410d821a374a011c4e90045028619580a10d85042e2b493851709040e204854c81cb0e141f540e19c9e49441f640d9924a289a063d0c10d2502ee53a8887063a308a050c73106560c7a043c2a7144629242d38a468107) (ReplayFast.packedGroup 6 0x3f4a073c21901cd0cb672d8e5f09d2398a18fcd8303163a820ecc1630691075e0a581d903ae2792188c2bd241d0c1e30c86a8860b13ec2fb430389f617c217ec4fb08450af627d83a4857713ec15e42b989f60e6215ac4fb063d07ae27d81ea842313ec10840e589f603920eac4fb03a9005627d8014856313ec47d42a789f60fa2148c4fb0fad0a2627d8894850f13ec442428589f6224213ec4fb10d109ee27d85d684ef13ec40d427589f61952139c4fb0d5d09ae27d858e84bf13ec3a8425d89f61b6a12dc4fb0e3d089627d822480c313ec030423589f60e1209fc4fb027d084e27d8368841f13ec1af41ff89f60c1a0fec4fb062107ce27d830283cf13ec12f41cf89f6096a0e4c4fb046906b627d820e835713ec80b41a389f607fa0cac4fb039d063627d81aa830f13ec0d1418589f61c3c35281fe830713ec00180012096072445b416b80b60d6a0b4c4fb050a008445d416782ce2b72026c9091b6237546f08ced0a1201320b3c0af148d050646b814113ba11fc55840e781ce1e12089c4fb030503861968731150d02d672182891ef5021e59385a508f605aa03cc4fb03c615fa031c1ef0725017e27d85f90b9a000c00085b30aea19b41b44055851a0ef424e401f80be3562005c4fb003e002c02a8e430a9608a484993ab029a003417a8f7d0d1e0bbc32c8d811a02018c37f829a80c713ec2a5800b1c86007c02a80630e5e08a484982ef1b021a3c17a8f7d1ef63bbc00681db063e4a643bf818680c7002c00f805526fa08a484993ab02a63afc021836300c63b6400687bf0c823fac0f240638452424c9d5804300160d8c7a88055003e3bbc76181531d7e0a6c2208f5b1db21efc3e14055803e002c7778ec30452424c9d581531d7e01547a3804306c63d4476c83f70f8610fc7ad40558452424c00680550f22018c27d8295063d018e292854b0016390c01d83cf0f7a1d0400f8eef030e24bc88e845c80ab152c0058e4305de3602005d09300c64eac03481531d7e152c00f8055030e1cbc498807908121e44005913b050101e62048035079a1edc41487b90ff21ef43a087b32036021c0468e9b0fbe002c12e8bab016a03542d3889b09bd018e2a58055030e00d400f80870f22062c0318e9b0fbe1574182406380aa061c2a587910316424c021822906c6007c043808d006a4eac0a98ebf1db2103c21f859104fa08bc93d8eb9254e3aea02ac229212600349d58041003e021c0a98ebf00aa3604031872f08124efc03c80e104f6110c2c840e189f601e400f9093008208a400681db056a4efc02a806312624eac0a98ebf0e5e10242a5803d079a1ecc38e901b1b02021c0fe814d05de385c71b83d908a2110c71c85c9212a06541a083430c9206b47174079a1264eac02a80631262054c75f872f0812152c01e83cd0f6e20a46c0801f010e1f7c7f48c0c80c7111427d9093008208a41b1800d275617dc00f8299242e11040f486231db2119c0b34055a1264eac0a98ebf029a0154222806280ab13ec849800d275617dc020854b02a63afc0a380010e5e24c42048079030221a42128055076d01e627d9093275600342fb801f010e485c14a87df0b8e01e2043cea7045e388a03cc4fb212600349d585f7242e0a543ef827912621cbc2a5803d05723b62031ced90a5e1f7c3208791081e497200fc4fb003e08a4849800d275604fc0a98ebf029a132c178892104b208bc2c080e103f60fcc1a68e471c7a157c1dd864b00c6061c1d69241252a09dc3ef8e390b8615443b281ad0e563192031c28f0526427417e401f8452424c00693ab0a96054c75f814d00c6360404382ef05b2390c32c80e1003e01e402084fb03b6079c10740798c060a8200fc4fb0cb204fc0a3814d04e60c0c03c835700aa465419f85070082007c06f40e188120ff471a8e37016f010c1b1408780c602dc1149093275600340ed8041029a003400086ad010e1b9437685770d8d02de2a587911b0206341518187006a038439789311fb61ecc3de87730eaa1d0409580b705de0b640048113050e385c32c82cd05f6084a070d09304524eac0a6800d0002010c2bd81db010f1ab40c286f30dca19641d781b280c708a484993ab02a63afc00680e1051e021c130806303b64a640b4804306c61efc76c4169a1264eac0a98ebf0e5e1024347408789f6038414781870a961e440c59093275604fc1aa8291028e053435d837f0eee1f2c31f82110d1e08a404340e189f64eac1149093001a04fc2a58147029a03849208273060615041c0837d0f22485c0c3818b0296411c15381f281c313ec8498229275605340a382b1001a04fc90783450a9603842a085d104d61aec1be8791042205a490b818700c6062c153868e82d313ec0e2909304524eac0a6800d0575038627d8229212600349d5813f04ea0d348fc814d028e0ac402a8b0900020dec1c0833f0cfa485c070857b02d2018a15dc31f033d0ac627d83450576196a031c3ad00c6061c2a580350452424c9d581531d7e1afc34786370fbe38bc2ae81150f22062c212812b1c6a1d3402183630fd612a4243406389f6424c9d5814d0cb20d341658885061e0ac403143ad8452424c9d581531d7e051c00681db04b20eb41f984cf01d6132c490822f1c8e38dc71e86871695152e3ea8de08017062c00543e5907a02941f241678532)) (q (ReplayFast.packedGroup 6 0x12ac149836d0796013c53a40f981f2007a025c04b003e018407cc6bf0349032632c812c8097007c03086bf009642dc85a862306bd012e07c801f00c215dc35f86b30d72003400080c9020a012c15d81e6820b1ae422185f90226017413b40c9a376007c03086bf062e00340008105042e42d431180c900f104163118e4c81f3007c03085770d7e1ae418b800d000237ac14985d123f6196434a81eb0432012c12540f182860482073c1430ec503360a1872c812f050c36f40858d761ad40c6408184aa0c6a030c0cd00c205b41c0801f012e0cec93e81450332078c006800101ce020419d8625054a093404289350605039e0668061012e0cec0a2816d0332007c0f1800d0002195c073862510da0a942bd824d08c60c0a073c01f019a018404b814502da06640f1800d00020206430833b054a0934040814703fd0336030801f2696007c0b680610b0e1bcc35a818280c3025c19d816d003e1ad435d81e30392063407c806110de2f52030c1e3028a05b40cc801f062e025c35d81c90d6a063407c8187039e0e0419d927d001a03340739151049a132403082de81cf078c0e7833b24fa000404280810056126420140cd83c6066400f86bb03921ad40c680f9030e03440e78381067649f41b280a904520c5c0068001211a07a414486850cde15242be859501ce09340788069010a054c49a850309524e0428d81a10d1e15340668823228a4cfc58f40f98676051c09d821d0d0a16541264097828a05b40cc801f0d6a1aec1c081e3001a00040b8818d012e09f421c81ab01f2026c04e8a0f0bba12e42c483b681f31ad435d818d03921e4c020821d049d025e35a86bb031a072400081cb012e11340ac8537010a12ac015819b01f2092c2c483b704e6170c31481a10352075478d81051e5507560ea81e585d2374a0eac10505d2378a0d4ce45020a38d20d0c1a10f8e38d20d0c03f0076374a07cc6f1042a1a1407c84c90b81066e29b81590d6a1aec0ff902704e6092c25c8315094e17020b8c14502da066400f81e3001a05c40e581590a6e12ac0cd846303fd066e30d82b32696092a0b8c145033605b60f181a102da007c0b89299025905160d4801f027312ac227412d906a0b644898db0809709340a3862306be093201bc44b213a14f401b401f803e193a023c1e3033e284c0e2835f2171007e0258145070e04b400f800d03c600040cf92c10482085c16383d3008d012e006804b028a0e1c09c812d03d213bc225853d0293150c0f2847d08fe2bc209cc145070204e40a441a99426078c0ab819f038a0d7a09cc6b70d7a1bcc09c4149828a09d499e804b028a00341c382750702007c0f485ff000213bc501886d23ea096433188430962054c1264145834a04b60a2838104b2217c0d4812d176642ec025801f001a07a4259885f088213bc50180ed08ca12c49a98153029106a60a2819b801a0004461827c828b0014096c12d0d7a0bc2096c2f107021adc096813984220962096c4450b96003402581e90bfe13bc50182590c42357c259404b8bf2007c00680010d421c3c5d9863e806f128c01b401f803e012c050c70f0b7d012e0508317061e0bc4360812d062e0bc4025800d00020ad4466412d94263a6c0f183108143007c17886bd0d6e068c83b801f05e21adc15c404b803e0bc41c0800d0002423402586bd0d6e15c49ca93f30422432433e404b803e2ecc5f885be803f0964327908d001a0bc4187801f0dca1c3c35e83170702012c096813926fa07a4190884300160ad40a0836909aa028209cc2b725ae193a096c2f10096066c18b8381003e1c3c00681e924f22ee42a88259050e0ab4077800b01ba13ba025c01f061e0c5c37186e507c6078c0cf81c5002a096200fc01f066a0bc41c0831703c604e418882bd25761b0200fc1d503520cd418782f1070207a41dc892f0c4e012c1768be502a61b44553801f0289012e178830f0c4e0ee417d838119c209640da82f5120e217c6bb8e231a0a07ec2c08e3d011a012c096921283ab0cd40da800a835307a4006830f05e20cd48468381033606a40dac2590616193a0d4c0a906ca002c0fb8bb30d8218fc34b86a5036a0adc12c864f0a720afc0ea80d10352275453e8a91151a0a7c53641a983522ab45588a83224229ca0d4d09f0f4a1e640d48a8113a6120493441a98352417453841f784b2217c0fb4335a11a0cfc327430f85e20e041b28317001a4234362830f13e227944f1839f04b21e9415f885f0f3235b482e89ea861f0bc41c08365062e42340f4830f15a22b2457981dd0e0e0e8c12c87a5057e217c3cc8d6d20ba2bb2187d08d062e1b141788381066a2b5452e864f067e0c3c12c885f06164d4c0058acf0b3627e4565433585e20d9491087a50f32423418b86c50702193c19f830f04b20afc42f8d6d09620f9c26a833508aa2b7a1f3ca6514b50c3e1878258866b423418b82f107021b14327833f03be096442f830b09624d4c00584d50b36115433a833483f32f94497868903f24dd21ecc43f0c790eee2108516876f15cc0e4855a84d71ca41f34099812e026413543af86ba002a1d6c5770d7217cc11a855a874b0a840a54399834616f21c9c8010a090e168a8846a86d3445c668435f801a0004042808100f10d5e2df8f6686ab018411243498d7e030c17e43458ad244e410443439052) (ReplayFast.packedGroup 6 0x4ec029419ba2f2111479b818f034a0ef479c8f3b0a3e103c52241999102119c32b865903a1004600885be8203040422c41938b1605fa0c8c0950275063e6ec84d31c76247416e80131e1906262c5813c830f1afc00f86b90d6617fc2f9845100020f940c3866d0ab6044c3c688810346071421f8443214e4dc451b8f2f1e6a3cc46c98f3b1d6a1f6c27c41878d7e46520c2c1c90225060e00584db11bd05fe2b8813c82e748ac5ab417185ee0ecc51d416f8c9e163408d416d807e23aa017c03d007600ba0b4c5490a8204f202ac2a100a9057e0278f2c82b336ac17a8d7a829f18649e04145970a468418441438d661ae40e483ac827b16f404a85b6827715d49a491430b6d04e639f8753031613d209acf3708123cba093c359001504860068000823b162c08dc4e5012a443a08cc5c9047609fc08e4111886a13141aa410b85e249f40964033807200cc01f8ce2820b041402788b4820b34246648ce881f3025432040f79cd23eda071c2331c4103762c28f02817b1f9c10f40bb801a050205cc1df0b4a021c72182eb0d1502861158e92813b1c1408840958e1e17e42da85b3000600042e691d7262e084a040ce2f002638ca033cf7f04fe3bca018c031270501866f18f7f05ea391202fc32913e611f4191404f85d20462008c01100060004027870f0cda0642027c003002217e409c809900c2485a008c1530ae6053c66e8513221e162430b800300020bf4153818503ea497c53a801f0006076c008817f009e06b402081890749013e13c83b500ce012e04d92168047008c510836f14f9008e1ba83668027003435f80130046113a009c4ab0096013c35d86b50422056c32c804b0596013c04283150d761ad4108805f059e006c00983c0809f196402582cf004248dc027405f80be15ec35d86b503cd017e32c804b0af61aec00f82050f4202141658681040a1e8402f863f032216f202fc3890c7e45d42de404b80960b0c02f86590af608143d080850246046c00d834d0d761ad4255826303460edc10e80810381017e02f80850096048c08d801b06fe0d342bd802309563fac102844b012a3a6c0a48472812b145c040c42f02bd017e32c8d010096048c3238021009f15ec011820510da327c225404b8cb215ec01186bb0d6a0814225804b0f420f640d1805f0b79012e0118659059a112c0278d010102012c25486468103008c32c82cd089645e41bf834d0af61aec35a8205010a1c2c341842f0956280c6d68472809f15ec01186590d761ad410280810de2013a040c37f069a15ec01186bb0d6a19641028081034608d434085990f4221b40058e9b22f2128c6cb8f691c76042c77440818cb215ec0118205009f156c21b844a8047008c35d8659040a19bc45e40238cb2007c011837f118a0b341a682050cde013c2209179008a12a4255890f205a280c7b182550975015e0188344809f19bc32c801f00460dfc46282cd250a0dec1a686bb0d6a0814223809d035e015c04a804f116e1c2c31090f50101013e1a68433085e174c50b804f0562424c05d88c0812b1aec35a82050de20c5413d88b680af08140d7866f0cb20b3435d8057062a085413d818e80af09cc12640378de2088a011c01f0cb20b3c462828f04f20b2c09e801b0042004c42f8d01040a015c2bd844122f21cd4042886d006e1e840ff809519ce0cec01182450a8d008e5018e3b1eae3d847b28f691dd2142401140958af600dc9ce8319260a05445019353001623ca02bc01f0cb20b3c462828f04f2008491b82cb0d761ad410284470a1a015c04a808504220c5434080a120da4eac87a80dd085e22da050c24b0ae616c204ac659059e111c91b8021040a174c64f8621116d01e682b8e4480af1964167801b004248dc102805700f2025464f886d0c4243dc2b982230269025632c82cb0d761ad40428211062a025447a40578cb20b3c02b8079845223d202bc1db11ea4e4483885732179013e21e825d1082308a025c659040a113c64f857b10d900de15181b11029007e00f81e30cda22a401b86b50c460a1c096403783c622a400f866d009e012c18b908d03d2028401b80bd00ae021403c80b9226e049c186816f067e0c4c6ae86830982140a03cc01f014200dc0f188a9017a015c04286bb00964234027866f06fa003400081e91186078c1b48199032a010405480690002073c0ac827d00560c8419f82110326034473d800b0a0609a42a980f70c3d015e025908d003e0da40f188a90cda013c0068001236a069431190b5008201e4143815900ae0cfa05ec0a1009e007c2558e7909c6129c337837d062e00340f48181017a03ac3f28a0326e23d846ec84571e8502f60f18317017a49e450981f2817b013c00f866f01420df40f1804b062e00340f480bd1d3644ac12a81990d760504148800a817b0aac0a48f668103280c1ab8255055500de027801f0cde0df433681e300960c5c0068001211a07a40c086e51a922184436932902d2038c253808108ea02f401b40e38de6078c1b4906f0366049c4618158810312ac2718a0303764dc404040a181c6012c05040e3803e19bc0258398817307140cf404f809e03e40f1801f0d7e012c0068001211a19b485a8623017215dc2f981130cf9013e07c81e3003e15dc35f804b211a19b407191b9216a188c85b815902e6110c1a382870082)))) (q (q (q (ReplayFast.packedGroup 6 0x8a406f844300fa47e4052807107721e0405e8247125e24843138405052e16bc17a87bd0f7235dc711939f1c821d0440282db011a120405940bd805a0bc403e825f049901f606f844301da40040168229048609049c880bd1656328c03e8176817b45e400680bd0c060bc40e48a03069a0d3c1a883db061643dc25686bd02a2096a06fc00d22f2280c178860308d2037c01f81230a7e043a091d179001a280c000802d021e064c049824c821f03b400691790c060524178802d045205fc126815307de248408784cb0c2a12bc47e40eda2f2003450182f1017a180c000802d0af210fc09a8143038a03a407681c90306064c126809309fa054c35581230961060e23481831102165c2f486aa83073fcc3a44143a2f2003450180010af2180c21f877910da192431085cb026a111422881490772096431388171abe0bd47118e3d1c82331c8088490826b00343019179140610fc23482f101bf17449498258817b0cf4016d179005901fe6d8823b1bc100de09a8f3a805b063c2fc84ff001a280c0a081e70c0613fc0068a030292050421f80bd02a617fc21f8443005a10b42e7800d0002050c01b800b003e14541cd88e911ba4eb406f86bd0d6e1bc42ad864900fe19aa06fc01f01bd00de1e3821b05021c4c35b801f074e002c8fa8036817b180c27f861522f200340a08a030292002c0c18451017a1b740df40bd9406016405e830b025a1afc0da41bf805a06fc474938d11ba0f2428f88988307110c0f48feb001a060a0f4c01106b60534006835d088614ec297800b03d106262ba8188821f17e412f8445034240041f783cf0f6a20843de87390f661c743278443031e043c0a984b4821f132c0d0900104b21ccc0ff810f103107fe40f8221047638e206fc0df03fd08161ef825883ff364c24488aa832737fc0c988808287180c000818708be050a0fdc00d012105ce0b98a0c836f38c40db8eb283ef0c943c641578c0e2172068c44108c90286383833123a1027600f800d22f205040018ab1153a13744ef8269249a203c3a3880b0eb220243cc85bf144a07dc54881ed03f607fc06283911112027405091cd155a03440348aa3227a10b424d912f038631ec1438157094a129c34c41ff8c064d8470084610d2e0ce454180e314f107ee1b78379150629a4301846083ef0dd49f241f58c161c243f94107860a485a061c59b0bf2041c061870f05521b1a061c5f90c061acc1a486bf018607d432c83ad001a061c8bc809083eb3cec78982d71c8507ae08b84e900920e4a0dbcf1d1e3606dc4134175881e18ac5ab414f8282053c247414b8ad2345a062d17903d62bc400689ef15ea07d4578814b15d22bd426c817503d600344f781df15ba0524926880d101e1dec3ca88450e8e07dc561838f00d203fc06880d5018a2ae4105821514d20aac199823e83ef0c9c6e78ffd23ed07ae57881eb15a648843d68811001a27bc0a58ae915ea13640a48e9283d707dc0f58ad283ef0d940f683ab15e22bd400689ef03eb0cf419c81f514d1052e00f814b22f22bc40fd81f70e86140457783d107764c0a0fbc1f722f22bc20fbc1f703f72bd4271851d001a2b740a484dd1fc507de2718743003e052c2808aef26061084969867f116d07d656183c315b907ae00f81ea806f0a1401b41f3823616242c3808483c307840ef8a0083df0004450809083d70dd41b9814a834b0ab40fe418580ce391a071c36f0349036e35c818480bb07ec06d405180a2038a01fc05d0cc100c601f8030838f06e40e34015838a0052013c027099906361fd84ec81ef23b40ce40e3867610ea00ac1b90029036607b80d90472038a008c01102a6193a008c4e7002217e40c6800d001605040c741e9891e063a0c6c60300b20d7435986b9044a1bc435f80c30aee054c0c6869505e506362a886590f1503662428ea4800707ac00181f4815f02bc37a90fb2399000e0f48003156a12040c74003803e289c28e88d900061c3c4f081f30bf60d84549870d03ee2a141b58633244207bc3d680d910221a94183911f031a2a941dd8aa7263d07de0f985fb0d4e0dfc10641f38006278400f8a2714d602bc88d8aa5239a1d143ac81f3155e0de444441f38006278400f8a2714d602bc88d8aa5239a1d1c3d585f90e1e1a943638365244207ca0fad149156507ce1b08a9283df07bc00f8375144d07be559800313c2446423e8a9e83d72a7c0068ab513c211fc0c741e9801a2782084c33f03de04220f3c6610015076e2088d3683ab026c99a41c9803e0e220e0c3430ed906ee17482e31ba106ce5918375149106c6590847d16690246501818e806735dc71c8e35012237ba016c03317a234340168d7c835f10bc23641a981260faa007c019001e201c00692d1032906960b1920283470b74676419b836a248205ac0b51e7506660c7819900a6066c32081a48333030c0d48199035e068c1e88043088221b429d84b1093e125c4508914834706640d141af835206c4220846509c606ba0d8c1a90332030c02184410a76119439384b1093206be0499288833306a40cd8043018612ac254857b08820664049928926a61bcc061852d236a0a720d6c00d029106ae2b4832a8353066c02a4089808614ec0c88088814f0c940538779122a4c2c43641a5a2f2142a0cdc19b0956068e0a98882833717e40cd819f887e) (ReplayFast.packedGroup 6 0x366255804300a6038c0468359229203640a7407789563cb40c784e322f205fc6e784ab00a6142c049928900ee18ac17a84f1011905fe029872282e30194795416d8aba07041044169896e0fb2063cb7325f61b640634151983a003499440998082026205cc4dd017104e601a8138828708b40c6403f8a1600fc005824d0175044e2998ef281d703ac3f2410382061a3a06dc3f519a101b60d9847b028500c60bf82f7006205c2032d179001100462408bc917bd00262fc802d0012097c1a48882801305a403680650bf207ec01680110496002400f8603031e4dc46ad83e5035a05cc0bb81f880cb17cc2ff802d0022092c8ef81af0c06007c00485f903f6019413a888280db00b4127801080cb00b4125859702a201948ef86e500da05b481a82c520c60e22004c6030bf200b435f811301b619640fd86250012130c135414388fa050a008c5f90b7e067c0c780010c2a00449c8419f8bf216fc0cf802d011a063c0b985a706663ca20cfc5f9032702ec0c7416d8c4a2dba0b4c001031d05060a08de082032154080409585920b2c00d8c76811306c40a440779f6e018e6e782f51cc9014e02180770a3209142ba8053012a47e40b481891bfe4d240cf80d1011210c429e80630326075c25281b7091a06b40c740898112014a02ec05d0f650506435818e82430ab4132403183ba0502017c16d006200ba08dcde10a8a377203cc1a100f2153482b87cd10b901e603c8f488123048408d400d801a02420b9c00d02e5029e09080a683af04840fb41d5801a0782083c00d020d074600681ee829f00340a741cd801a07520b8c00d02e1012e006804a839700340eb40638242018a0e2c12108e106fe09082c6837b003499a41b7824207420d9c00d07c1030609080c0835f048428b41a9801a23120cbc00d2509064e090878c832304843c54187824214c20c1c121115905fe00683b282f300345084177801a485a0bac00d1429059e09087b0805704840154165801a27520afc00d13c90546090855a829700344fd4149801a27fa0a1c00d13a1050600689ce827b003450d4135801a27f2067c00d140100f601e812b20521ee414b883f1ef502660068099019d03ce2a483eb035d03b6204905681c7023c0464001801a000205ec8f10e660bd483c40a9865e0cc400140a1817a1c8a046c0a1283202340769179003e4eb45238b1706de3ce2046c01f01420034505808d0706059a046c08d01520312046d17916a6003450580ed169e007c5238365032e1d6c3a391cd16821d5c3fd8799014207b49d6808d162e1a7c3cf825301c641748a9825115f22c1c15f841f067240d40bc40a98706028600f917916a62c84386800d141603b45a78a4702ca4eb41bb80c501e6180c05080a906ea4f2c3d687a3089e112c0cc837f083e454c58b40f3801a282c8bc8b53164203b4079801f148e4eb41ba8905223103ce054801f01432d5c8bc8b2101da2d3c52393ad02ca0282076d17911ee04d40c780f301da280a09ac00d141503b624d842d231e479463d86a5046a125407641259c86391c7228e3f0d0e05d2000c5f90001043e061815a812347e404840f9954e1d72076d11f0891023e2fc80f8801300340c34001800215e48bc85a1087e064c8bc85a1087e023c2528009021e45e42d0843f01da00b40a086611a050026255802d08ce11340348008811f45e41e98603087e16840008579011e22040c384f7093e12c2047d17907a6168421f84690c0611140008579005a049429d808e824b00b40ad41238ada052a08fc48b0536099c5cd411b87a2249a013c4e3004d041600f8a3c816716942d48002814f0744486408f814e0c948ea917304da0732024c11f07fe021c5689379077e047a004c02d020a0024092810500120bd4004802d02bd002608d84a5026a11140048ea11bca3a5418f8035022e01242504009811e10fc0088123094a02cc6e08dbb1b7a370c274813d0fa61f3c3f787c1092600240878db708a632b209ecdc1094a36f42748dbb087e109c229810f1b6d02ce01680b305da398a059c035011e129421f802d03160bb472e8e5f065a07ac08b902b00921fb439d87d1016611dc2134135888a00b409a8d7b1ae20bb46c14135888a00b409a804f1b5504d601682f5024b013c6e741238322014a08dc43f005a046c09182f50a55048e0278fac8237396c6dc82ed1d15043e02d820309c606a2082c02d020903b6016824e81bf1a948f940c38ae6030c028813d0b7e4be42c5824722f20e140fd40a388d607ea03ec7050d1a4304294405fa73236c2028c4e701be0254006805108a20242028c07d0236037c04a83950b1a00342b992f91bfe05a42558229012211ac02881f3230a188c0c7805f1e8206cc2ac407d831e046c2c484a701be02541ca858d001a00042b992f91bfe05a4255834909aa19942cd8a031ab650243c68ba9014606f40e5805103e601f4290805f02aa3d0419080ed139a27ec33b830080bf091c02f81b680fb01f48c28013024900be0178db481db1a449b5884b163a2c7c51c88110a4d037e2df80c383e6030a064ccf305ba34f205ec5f90e1e190c30b811b0e1e0dc2046c46106f600b41d5407d867a13f40aa40718d9a1b5c31a402d8bf200b4006800122f2180c35980910d7e061c06483ac805b063c076800d22f2180c0a48a03005a)) (q (ReplayFast.packedGroup 6 0x18400082f10096056c06180b10169012e0c782f100ca0004309828d2256026c030827902ee100406180b50c56103c0464005808a06f40f1818280030194895828d04f2007c025800500a2000201ac035002f09e400b4035806a0a347f58008806b02040328093018616ec030801308de01b408a80350bce00f416e939e806b045405c8035031604ac3a7880305b6147c0c7409380ca16ec2c1806104f250840e4883905aa01b2040c71b0d7e48ea036ce2f0516363a02ece3d04fe3baa023cd4d1c5d00fe22080950276034a006c2d505ca0ba40404001807e00040ce800c807f0004127400d80ca0184000818f013a218c3158e4305d20502000c02d00c200040c7800d02a2390a006c02d00c200040c781511bc20bbc79d868f0026132a000c18f001a4e44000803f012612ac0488cec807f00349c88001031e104c25584ca8003063c00693910002011c0ed805c801b063c0a1810701760494036803f001a044c0c4813b01a220aa0a1c4e7031e102c0c48142817745e405d4143872e3d3c1fd8d32817705c42058575031e041c0ae8142807f00fc036c16b272100fe0c78145001202ec0368173088200fa0b9d0470826223a05dc18f02b605c40ce824f017505c6028864e80db05ac0c7814501a600240368e9b088204ea0b5c40b00a201d20acc0b301390546315808c829f05140c7405d831e018402e8f70814302840a8403f814200fa046c0a101190036050800c813b028404e40c581420312044c0a1011104ee050813a829302849e34145814206b20a1c0a118b904f60508dfe81c30284070413781420aaa05dc0a10175049605093b682370284971411381424d22083c0a102f10406050814881eb028459c40e981422cd206cc0a10279032e0508b2c8173032c02980b91b39032e25580b9021e367205cc0a1095636640c7808f017102f603080b1831e0176050862b00b90256050864f012a063c220815322f200fa04ac3d1008a110425882050142193c0c7802d02ea046c092809185ea001a047c001011718ac030405d811a011e209840f1a65005e8bc80a105e2007c0048bb300ba0f4c32782590116005c0e492390dc20d3c04781b5067610a42df81d10606132c00581fd01b20aac0238002811f028401880d3064200240d384b109aa07f407481bd107203140d6804881171be43898339041d0176259864f01160f5c05084b50012007c263806100ea001c0fd808d0aca063c22783e5035a05cc0838f4d02f6178433383ef0742066c02e8836811709643278101005a116c21680d280eb01d403b83ef011e1cca03bc0a12596193a03ac00707de132c327840d08121ccc0a9884c800f001c06540678c56063a003c0071e960964178864f1c8e049c1238d3b011e08a40168061016236840339056800f032c0298d3b04b20bc43278e47005a1e5c03b818f000e36842208f5f0b8a01d40458ec7024e019c20b814303122062033c02d04f2019c38c834d0121022e045864e80eb02840298575045242f405e40079c8e0bc412c8d3b01ea001c11480bd036a02541a0834d0225001e5c283b10ede001c39b807481973df4327802d00c204dc0658f7481f3063c016840f01f104de0c780a10c9e00b40308f7d0c56023420981531a7503e6050862b028a0314114800b00f30e2c03c40cb8142063c31580b9881e0232053c1b504b20bc419f83a90221015e0d0854d016e171c7118dcb05ba3b7200ec01d00ae032c8bc829504f2018405c866f0cda004c06180a70d1e153418e818e8173007402b917906fe0e0c14a836504b242ec030885f26a601e405085bf0016028404e84cb016618ac07c40798616025202bc64f003a0a3c093917907060a5413c866f0d761ad40098137029e015c1ae819c80af02840a790dd04f202740018057038a11040ac88b30662059405c807882b34294460405794ea42cc02b8d28829f028400590c5013a29d4431818e826f15243788191001629d471880570ad6010a093c0a10b7d015e0308edf1c62171c02b40d9a2f212d48a884410ef2034a051c0d101a5007606580a122f2002411e801d09a205ac0e880a2803b45e400492e9236a08f4002866f0142002491a81fb01b2064c05085bf0016454400e846a81b3028400485bf03f648d425380d9001608c419f801d061606dc23540d98142064a069c0a103f502de2b39039107d029e05084410952029c0fd40939c86104c682408f880e063a03bcde300ee378c79582e91c890186047806080ef030c03b4091866e0722047ce451bc60bbc28880131e7901de17a8f7e80db06241f2402781a603fa00ed1df004e0072031c59f0ce64c02023d1a70d0e20ea021cf1b1a5205c4021818f00da1104031804700c6014c032886301c501b602987231fd6142c29d809300da0fac03b861d012101de28583250ef101b6192846680c705fc7f580b700ca142c192846b07a245540eb40479e4a014c207808f008e3fac09b806c80b708a40298126808701dc0c780d900a6018c06c805300ca18ac02180b706b2110402d86410119016e31583f909e23b2c117814e808718ac255804300a608a407183f90882053c02d9179037e373c0ac82f5011e01b40c58e62829f13c46d2828b0a690366255804300a63edc7d8862b01b20fe42208fab1b563ed41b1808f008e373c0c5917900d9) (ReplayFast.packedGroup 6 0x1ccc048905700fe08a400180910e6641e416893ec800f056c001c007006e06641778015095601940128003028202740718025000e06641778ddd1bc200f6207818e806f00fc00a803d01860004001804120ae001c01b403f82a600f201bc037007e0bbc6f04041800e374c1778f2e807f001c01b82ef1ba610246ee403d800e06ec270401585e2001e00a8007002612ac00180250a061a3c0c7808f081e038c04e4007802a009404a8015007a001a01cc065071600e2003c065004a000c03080070996024442686871ae605040d5403d82a600c400a8069078a010c009804e802b00fc00a815304b2153428180c3020600f201fc015029a054c0328001000601840d0856904121dbc3dd803f0cb207cc680819500820d6c19d88da8083054c03280610002000c2b58f451b2a03e47a3403f834201d41e683ee807b00040019056802b0004001856b002900c641282d305d2373200ac06903ca010a001c22900620054020800309a20cbc6e782ef1e32193c63088248063019400a82290082000c000803d053600c401f832f1e510056023803d002a012411493b300b218b4029802d00f1014e01682a1010a096200ac0590452012409f804118d2007c15683030cf600540964049805a08a4000805b007a018402380490096004c02b404b805a0152024c14d014d011e00580c300ed0106103822900824ba409b404184521344093800b00b2508447f868e807f08a409b403d84520ebc018c229024d009e0a28048804b45e4012802700a6043c2ba80530292009c01882590073217c2584031805a062412c802702520e2c2208918804f05c409e802d004e00d4150812700a20dfc25e8258804f45e4012c001029d008e0918208802302a4001400985ba3512001c0e1024e45e400180010046004408d8333004a03a44b4896d163e11fc039800904162da43be877b109220cc0138630804b008c8bc802509020222012c0110046077c001833301c2489c09380250072023458d80c71f5e135419f91e1006100e60ef8333244e4d3420d80870ce20f548f780ca806300045658b1d0a0200743bb8a38804f0ccc31a86d90c0e1824141868c804b077c001833322f2046c0008529101a203c3e4877b0e8e00940138031011a255c4ad913f0db2181c304828300f900c603984dd083900968bc8024804f077c0138333244e00f407d823f01fe405401c80d500624d3420d83c30ce60f7481080dc807b01cc0378031811a055c89f401196460004070802322f22cdc00181df01ea1c241ce807327c22bdc594862501de004418b8ad480232ca40088b3301ea1c2423e8a3d128646b4805888d1952203405686d70c0e1f24279841f08da0f5405b84188047033c0a59179026a00040af810100060ccc18b8031010d002600580038006059404e8a87024e038423f917900122a3c26e8b931d2629b44068809000221143cc8a5d007a2a2c00f8a21007e1e0c04186d5064229d481a82bf00463cec0ec837f14f900fe04e816500062a1c0709179151e007c26e8b9314da000452e8009007e008e1b28029004500fe5439179151e059400180e1007e4d3436a809d08fe137474986e9024e007c51080630cce19a40008a5d10121e6446388cb1e760dfc53e816305f20d2a01fc003013a05945439179151e007c510803d151611fc26e8e9310161d6453a82e705da0fc45258a8c807b027400180e1150e45e454784dd02ca2e4c53691e902d22a22019c2dd1a81009e03580268053098414c40258012018200cc5ab02b10046082802502c205f458a81c3037200a43528011165e4c0c21086e3223e06ba008c0cf15ee03541c680df01ea006459b870903aa12040088aff058204cc07882ff019a000c19088092492059a008c0cf15ee035407a860d00322cdc38481d51646135c8768011000601a419d8154805300640048029165e125498184e30842030433790ba8053006459b80cf01ea12dc0148b2323d207c4594402980322cdc06780f5085a2ca48f48b22804b03d400c8b370e120754067848112f225d48848647227a107c59480d70c1607d437a80af0fc21f643ee802515aa1d2c4188af70a46125458a8b2f071a058c8f480e7026204bc25f809700e21a6c34e80fd27ce40542ae9041015a02ac2ce8028803303d40678bff165211e40c740178002022c062400fa6e20144215400184f20004007801709c6139c00480d300c23a6c2dd803d003220e4036803303fa0b542c14033801e139c004801701a603bc29e8061003220e403684510b760b8416e8ff7095600ca00cc017001e139c0048e9b01a6138c13c80a101d6011c1388019013e03ca00bc00f002e09e4271804101a60fb4052803f00ca111a023c0eb04dd00f60e3835301d5005e00784e704f20194007801700a24df401f85db00c2017c0d0800109c6129c069805d08a220fc08b87b3007a1c740c0819701323d3462a817b0d761ad4072404189ce003a01fc00f006b12ac273803e801f09e401a806500c2012c0208001001e0204049802b0136017c62882d505da06140098046812700840c381a8810300d402582790082051c0a681cf003e089a025c06500c2056c0258081018602c49be4081806a12d47f5803e8097012c13c803501b6073425a404b806a000406d82790352056c63080c30d1e019405e400180ca))) (q (q (ReplayFast.packedGroup 5 0x241268415006e0052006c075012a096400581530071002e005864f001a001a007c65f0015000e001800e803b000c275401b8006390a00bc0031c6900560018e3e8017000c6d8400980063412003c0031c610016719800380ca000c00280308007001c00e80c3000a000c00481d30476068a003c007013a01840338008800f000c0038043049d001e0038009800a0964061868e800f001c002812c800f002400f80010452002c00d80ed000d002e0008003005e4af43b787bb000a2e5c2a64009801200b400b818e8013007c00e84a90006166c126800500420114220828f017e002410b802b212e1702004c4a90ac6166c01680010006002416e81410046002c00a8ceb19fa33d45d587f11851008e25480030b3609342b180010402009c0464009800208a400280030046002c6778d3f001200ec0b64023800a018476e8f0b0232063a010c01d0af6000c2cd824d005a0a6c01082af0242194c042402180420b74001801f003a12a42cd80230499009e20a88e71c05008e2cd802d0002000c473804c80430004114800319c24af43b780050002363c6e681391e21007e114801f0002000c01792bd0ede1eec002854d172e120a00fc4ab003b001412c401b800a000c0644015800a000c67c82dd1a85002e002800319fd00260028003006633da003c0050006002467d4005800a001c92f80130c9d001e002800b004a000c0038095002650641c7810a800f00b402a8013000a001c17883a707520004005802500061ccc265823b1c161dbc19c87370222056403d8920800f0014005802500061a8a002c0050002002c0018015006a006c254800706420074062833f205a007c08484bb0396009a00dc00b0082005600a806500a90056009864f005a0014000800b004a000c19f8ce101ee008c3b4877305f6002c01280030e66132c613819a800b005400580250006093c126803f006a011c5f58021000a2fac00d800b061649f401680290bd22dbc8bc80a2808f002c020c025012900fe00a800b004a000c025824e802b002c0128013012a002c0128003049e09341ed84b10002002c0128003049e00b41148ce100461da480d824d061600dc0e48015068201840488dcb187a35ca01bc30b098a00b408f81a5053500561a682568017000c01b8001007e00b400a80c3008208a4005848920fe0bbc0264041806e00fc0168015018639e4001802f000208243b787bb0082011c1778de119da2e5c6e94047800220b2021c00302de0922020c0031f7a0bbc086403f806e0004001803f02b60144441403f800606ec6948dcf05de3e8c79d840d046d00de00980158c9e01d4000800307de) (ReplayFast.packedGroup 2 0xe11482790016009400680c3023a000c499800f00260074002400d801608a432782470486009403a80171242496c399400b8036019400f800d0036002c0049391082a12ac00a400b801a006c00584ab007a0052005c50f00150036032801b001a007e046808b031d003612c82f10016006c03a8095001a)) (q (ReplayFast.packedGroup 1 0x51400181270036019400f80070006049c00d81590166006406c8073000a0022003c003000e4ba4008400582a6000c093801b002a0564204805b002d) (ReplayFast.packedGroup 0 0x8bc8001031e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26750 : (runProg 6 (evenMask 217) (s26750,get4 s26750 0) p26750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h74 h76 h82 h88 h90 h100 h102 h104 h106 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u126 (R u106 (R u102 Z2391 102) 106) 126)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26750 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3742,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4857 u124 124),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1828,(R Z6212 u82 82),Z1828,Z1828⟩,⟨(R u126 Z2797 126),(R Z7136 u74 74),(R u126 Z2797 126),(R u126 Z2797 126)⟩⟩,⟨⟨(R u76 Z175 76),Z4028,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1084,Z5254,Z1084,Z1084⟩,⟨Z2050,Z6476,Z2050,Z2050⟩,⟨(R u127 Z3062 127),(R Z7260 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z379 u24 24),Z4322,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1356,(R Z5609 u100 100),Z1356,Z1356⟩,⟨Z2352,(R Z6747 u74 74),Z2352,Z2352⟩,⟨Z3264,(R Z7472 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z671,(R Z4566 u100 100),Z671,Z671⟩,⟨(R u126 Z1536 126),(R Z5960 u74 74),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u49 Z2598 49),(R Z6912 u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3524,Z7567,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3794,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z965,Z5062,Z965,Z965⟩,⟨Z1885,Z6288,Z1885,Z1885⟩,⟨(R u127 Z2849 127),(R Z7187 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4144,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z5288,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2121,Z6572,Z2121,Z2121⟩,⟨(R u127 (R u126 Z3151 126) 127),(R (R Z7289 u82 82) u110 110),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4422,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1394,(R Z5714 u100 100),Z1394,Z1394⟩,⟨Z2466,Z6784,Z2466,Z2466⟩,⟨Z3320,(R (R (R Z7505 u24 24) u88 88) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4640,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨Z1629,(R Z6004 u104 104),Z1629,Z1629⟩,⟨Z2658,(R (R Z6958 u24 24) u88 88),Z2658,Z2658⟩,⟨Z3596,Z7631,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1004,(R Z5151 u100 100),Z1004,Z1004⟩,⟨(R u102 Z1957 102),(R (R Z6366 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R (R (R Z7211 u24 24) u82 82) u88 88) u110 110),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z286 102),Z4194,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u26 Z1236 26),Z5348,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2204,Z6624,Z2204,Z2204⟩,⟨(R u126 (R Z3224 u110 110) 126),(R (R (R Z7316 u24 24) u88 88) u110 110),(R u126 (R Z3224 u110 110) 126),(R u126 (R Z3224 u110 110) 126)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4474 u100 100),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1447,(R Z5765 u100 100),Z1447,Z1447⟩,⟨(R u113 Z2526 113),(R Z6811 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3380,(R (R Z7522 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z746 79),(R Z4714 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6084,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R (R Z7049 u74 74) u82 82) u110 110),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,⟨Z3644,(R Z7713 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3922,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1051,Z5200,Z1051,Z1051⟩,⟨Z2016,Z6402,Z2016,Z2016⟩,⟨(R u113 Z2956 113),(R Z7233 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4266,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1298 26),Z5393,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R u106 Z2269 106),(R Z6713 u74 74),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3248 127),(R (R Z7400 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,Z4524,Z618,Z618⟩,⟨Z1497,Z5832,Z1497,Z1497⟩,⟨(R u49 Z2544 49),(R Z6849 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3463,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z768 15),(R Z4782 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1809,(R (R Z6144 u74 74) u104 104),Z1809,Z1809⟩,⟨Z2757,(R (R (R Z7092 u24 24) u74 74) u88 88),Z2757,Z2757⟩,⟨Z3688,(R Z7820 u104 104),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z887,(R Z4864 u100 100),Z887,Z887⟩,⟨Z1832,(R Z6232 u82 82),Z1832,Z1832⟩,⟨(R u63 Z2811 63),(R (R (R Z7154 u74 74) u104 104) u110 110),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z190 u100 100),Z4036,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1094,Z5260,Z1094,Z1094⟩,⟨Z2083,Z6516,Z2083,Z2083⟩,⟨Z3086,(R Z7270 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R Z401 u104 104),(R Z4330 u100 100),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1366,(R (R Z5615 u100 100) u124 124),Z1366,Z1366⟩,⟨(R (R (R Z2374 u38 38) u42 42) u62 62),(R Z6752 u82 82),(R (R (R Z2374 u38 38) u42 42) u62 62),(R (R (R Z2374 u38 38) u42 42) u62 62)⟩,⟨(R u63 Z3272 63),(R (R Z7491 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z688,(R Z4576 u100 100),Z688,Z688⟩,⟨(R Z1547 u90 90),(R (R Z5976 u24 24) u88 88),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2622 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3542,(R Z7581 u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3813,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z970,Z5075,Z970,Z970⟩,⟨(R Z1894 u38 38),Z6314,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2859,(R (R Z7195 u82 82) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z247,(R Z4152 u100 100),Z247,Z247⟩,⟨(R Z1153 u24 24),(R Z5301 u124 124),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2170 106),Z6583,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3162 127),Z7298,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u26 Z476 26),(R Z4432 u100 100),(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1399,(R Z5730 u124 124),Z1399,Z1399⟩,⟨Z2478,(R (R Z6794 u24 24) u88 88),Z2478,Z2478⟩,⟨Z3325,(R (R Z7509 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z726 15),Z4678,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1645,Z6019,Z1645,Z1645⟩,⟨Z2666,Z6979,Z2666,Z2666⟩,⟨Z3616,Z7641,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,Z3862,Z88,Z88⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5155 u100 100) u124 124),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R Z6375 u24 24) u88 88) u104 104),(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨Z2912,(R Z7215 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u102 Z291 102),Z4210,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1282 u90 90),Z5359,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2218,(R (R Z6640 u104 104) u110 110),Z2218,Z2218⟩,⟨(R u126 (R Z3228 u110 110) 126),Z7332,(R u126 (R Z3228 u110 110) 126),(R u126 (R Z3228 u110 110) 126)⟩⟩,⟨⟨(R u76 Z600 76),Z4490,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1470,(R Z5776 u100 100),Z1470,Z1470⟩,⟨(R u113 Z2530 113),Z6817,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3397,(R (R Z7529 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z750 79),Z4752,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R Z1734 u38 38) u42 42),(R Z6110 u74 74),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u49 Z2719 49),(R (R Z7064 u74 74) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3654,Z7733,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z141,Z3982,Z141,Z141⟩,⟨Z1063,Z5205,Z1063,Z1063⟩,⟨(R Z2027 u104 104),Z6414,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u26 Z2980 26),(R Z7237 u82 82),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4276 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1302 26),Z5405,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2300,(R (R Z6731 u74 74) u82 82),Z2300,Z2300⟩,⟨(R u127 Z3252 127),(R (R (R Z7404 u24 24) u88 88) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z631 15),Z4537,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1502,Z5854,Z1502,Z1502⟩,⟨(R u49 Z2548 49),Z6861,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3488,(R (R (R Z7550 u24 24) u88 88) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z788 79),Z4791,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1814 u100 100),(R Z6168 u74 74),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2778 u38 38) u62 62),(R Z7097 u74 74),(R (R Z2778 u38 38) u62 62),(R (R Z2778 u38 38) u62 62)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z941,Z4879,Z941,Z941⟩,⟨Z1836,Z6244,Z1836,Z1836⟩,⟨(R u63 Z2823 63),(R (R Z7167 u74 74) u110 110),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4044 u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1111,Z5265,Z1111,Z1111⟩,⟨(R Z2107 u42 42),Z6536,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3095,(R (R Z7276 u82 82) u104 104),Z3095,Z3095⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z4348,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1375,(R Z5648 u124 124),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6761 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R (R Z7497 u24 24) u88 88) u110 110),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨Z692,(R (R Z4584 u100 100) u124 124),Z692,Z692⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5990,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3566,Z7596,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z978,Z5084,Z978,Z978⟩,⟨(R u102 Z1901 102),(R (R Z6350 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2882 u24 24),(R (R (R Z7203 u24 24) u82 82) u88 88),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z268,Z4168,Z268,Z268⟩,⟨Z1171,Z5307,Z1171,Z1171⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u110 110),Z6594,(R (R u106 (R Z2185 u74 74) 106) u110 110),(R (R u106 (R Z2185 u74 74) 106) u110 110)⟩,⟨(R u127 Z3166 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z530 15),Z4448,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u26 Z1407 26),Z5743,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R (R Z6799 u24 24) u88 88) u104 104),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3351,(R (R Z7513 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z731 15),(R Z4686 u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1657 u88 88),Z6040,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2671,(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),Z2671,Z2671⟩,⟨Z3620,(R Z7672 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3868,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1023,(R Z5181 u124 124),Z1023,Z1023⟩,⟨Z1977,(R (R (R Z6386 u24 24) u88 88) u110 110),Z1977,Z1977⟩,⟨(R u49 Z2932 49),(R Z7222 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z300,Z4232,Z300,Z300⟩,⟨Z1287,Z5369,Z1287,Z1287⟩,⟨Z2240,(R Z6660 u110 110),Z2240,Z2240⟩,⟨(R u63 Z3234 63),(R Z7346 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z610 76),Z4502,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1480,(R (R Z5781 u100 100) u124 124),Z1480,Z1480⟩,⟨(R u113 Z2534 113),Z6829,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3417,(R (R Z7536 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z754 79),Z4765,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6118 u74 74),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2733 113),(R (R (R Z7084 u24 24) u74 74) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3665,(R Z7748 u104 104),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z154,Z3998,Z154,Z154⟩,⟨Z1071,Z5217,Z1071,Z1071⟩,⟨Z2036,Z6432,Z2036,Z2036⟩,⟨Z3018,(R Z7245 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z349,Z4294,Z349,Z349⟩,⟨(R u26 Z1306 26),Z5412,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2318,(R Z6736 u74 74),Z2318,Z2318⟩,⟨(R u127 Z3256 127),(R (R Z7409 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4542,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1508,Z5863,Z1508,Z1508⟩,⟨(R u113 Z2568 113),(R (R Z6884 u74 74) u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3496,(R (R Z7558 u24 24) u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z792 79),(R Z4797 u124 124),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1820,(R (R (R Z6179 u24 24) u82 82) u88 88),Z1820,Z1820⟩,⟨Z2783,(R Z7104 u74 74),Z2783,Z2783⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3769,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z950,Z4898,Z950,Z950⟩,⟨Z1841,(R Z6268 u104 104),Z1841,Z1841⟩,⟨(R u127 Z2840 127),(R Z7176 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z225 65),Z4128,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z5272 u100 100),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨(R u106 Z2113 106),Z6552,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3136 63),(R Z7284 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4356,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,(R Z5709 u100 100),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6776,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3300 127),(R (R Z7501 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z705,Z4632,Z705,Z705⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5996,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2645,(R (R Z6954 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3589,(R Z7623 u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3831,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z985,(R Z5138 u100 100),Z985,Z985⟩,⟨Z1911,(R (R Z6359 u24 24) u88 88),Z1911,Z1911⟩,⟨Z2886,(R (R (R Z7207 u24 24) u82 82) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z276,Z4176,Z276,Z276⟩,⟨(R Z1179 u88 88),Z5324,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2191,(R Z6604 u104 104),Z2191,Z2191⟩,⟨(R u126 Z3214 126),(R (R Z7311 u24 24) u88 88),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4462 u124 124),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1426 76),(R Z5750 u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u49 Z2515 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3359,(R (R (R Z7518 u24 24) u88 88) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z742 79),Z4698,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6052,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2695 u124 124),(R (R Z7045 u74 74) u82 82),(R Z2695 u124 124),(R Z2695 u124 124)⟩,⟨Z3637,Z7688,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3882,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1037,Z5195,Z1037,Z1037⟩,⟨Z1999,(R (R Z6394 u24 24) u88 88),Z1999,Z1999⟩,⟨(R u113 Z2947 113),(R Z7229 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4246 u124 124),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u26 Z1294 26),(R Z5376 u100 100),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2248,Z6679,Z2248,Z2248⟩,⟨(R u63 Z3241 63),(R Z7381 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R Z4514 u100 100),(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨Z1492,Z5824,Z1492,Z1492⟩,⟨(R u113 Z2538 113),Z6839,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R (R Z7541 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z761 15),Z4776,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1788,(R Z6130 u74 74),Z1788,Z1788⟩,⟨(R u113 Z2744 113),(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3680,Z7773,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z164,(R Z4010 u100 100),Z164,Z164⟩,⟨Z1076,Z5244,Z1076,Z1076⟩,⟨Z2040,Z6444,Z2040,Z2040⟩,⟨(R u63 Z3037 63),(R Z7254 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z375,Z4304,Z375,Z375⟩,⟨(R u26 Z1314 26),(R Z5470 u100 100),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2343 u110 110),(R Z6742 u74 74),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3260 127),Z7432,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4547 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u26 Z1517 26),Z5874,(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u113 Z2573 113),(R Z6904 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3506,(R (R (R Z7562 u24 24) u88 88) u110 110),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4836 u124 124),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1824,(R Z6194 u82 82),Z1824,Z1824⟩,⟨(R u126 (R u102 Z2793 102) 126),(R Z7115 u74 74),(R u126 (R u102 Z2793 102) 126),(R u126 (R u102 Z2793 102) 126)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3745,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4860 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1829,(R Z6216 u82 82),Z1829,Z1829⟩,⟨(R u126 (R u102 Z2799 102) 126),(R Z7140 u74 74),(R u126 (R u102 Z2799 102) 126),(R u126 (R u102 Z2799 102) 126)⟩⟩,⟨⟨(R u76 Z178 76),Z4030,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1085,Z5255,Z1085,Z1085⟩,⟨(R Z2052 u38 38),Z6492,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 Z3063 127),(R Z7262 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z380,Z4324,Z380,Z380⟩,⟨Z1361,(R Z5611 u100 100),Z1361,Z1361⟩,⟨(R (R (R Z2369 u38 38) u42 42) u62 62),(R Z6748 u82 82),(R (R (R Z2369 u38 38) u42 42) u62 62),(R (R (R Z2369 u38 38) u42 42) u62 62)⟩,⟨(R u63 Z3269 63),Z7481,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z678,(R Z4568 u100 100),Z678,Z678⟩,⟨(R u126 Z1541 126),Z5968,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u49 Z2609 49),(R Z6916 u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3536,Z7573,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z966,(R Z5063 u100 100),Z966,Z966⟩,⟨Z1886,Z6292,Z1886,Z1886⟩,⟨(R u127 Z2850 127),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4146,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1129,Z5289,Z1129,Z1129⟩,⟨Z2135,(R Z6574 u104 104),Z2135,Z2135⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z7290 u82 82),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4426,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u26 Z1395 26),(R (R Z5715 u100 100) u124 124),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2467,Z6785,Z2467,Z2467⟩,⟨Z3321,(R (R Z7506 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R Z721 u110 110),(R Z4642 u124 124),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1630 u24 24),Z6008,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2659,Z6971,Z2659,Z2659⟩,⟨Z3613,Z7633,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,(R Z5152 u100 100),Z1005,Z1005⟩,⟨(R u102 Z1960 102),(R (R Z6368 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z7212 u24 24) u82 82) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨Z287,Z4202,Z287,Z287⟩,⟨Z1273,Z5349,Z1273,Z1273⟩,⟨Z2210,(R Z6632 u104 104),Z2210,Z2210⟩,⟨(R u126 Z3225 126),(R (R Z7317 u24 24) u88 88),(R u126 Z3225 126),(R u126 Z3225 126)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4476 u100 100),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1452,(R (R Z5766 u100 100) u124 124),Z1452,Z1452⟩,⟨(R u113 Z2527 113),Z6812,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3392,(R (R (R Z7524 u24 24) u88 88) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z747 79),(R Z4716 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6096,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,(R (R Z7050 u74 74) u82 82),Z2700,Z2700⟩,⟨Z3645,(R Z7715 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3931,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1052,Z5202,Z1052,Z1052⟩,⟨Z2019,Z6406,Z2019,Z2019⟩,⟨(R u113 Z2958 113),(R (R Z7234 u82 82) u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4270,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u26 Z1299 26),Z5394,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u106 (R u76 Z2272 76) 106),(R Z6714 u82 82),(R u106 (R u76 Z2272 76) 106),(R u106 (R u76 Z2272 76) 106)⟩,⟨(R u127 Z3249 127),(R (R Z7401 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4532,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,(R Z5833 u124 124),Z1499,Z1499⟩,⟨(R u49 Z2545 49),(R Z6852 u110 110),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3464,(R (R (R Z7547 u24 24) u88 88) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4787,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1810,(R Z6148 u74 74),Z1810,Z1810⟩,⟨(R (R Z2774 u38 38) u62 62),(R (R (R Z7093 u24 24) u74 74) u88 88),(R (R Z2774 u38 38) u62 62),(R (R Z2774 u38 38) u62 62)⟩,⟨Z3689,(R (R Z7823 u104 104) u110 110),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R Z4865 u100 100),Z917,Z917⟩,⟨Z1833,Z6236,Z1833,Z1833⟩,⟨(R u63 Z2814 63),(R (R Z7157 u74 74) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z194,Z4038,Z194,Z194⟩,⟨Z1095,Z5262,Z1095,Z1095⟩,⟨Z2095,Z6532,Z2095,Z2095⟩,⟨Z3092,(R Z7271 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4332 u100 100),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1369,Z5628,Z1369,Z1369⟩,⟨Z2401,(R Z6753 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3273 63),(R (R Z7493 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z689,(R Z4578 u100 100),Z689,Z689⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5978,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6939 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3543,Z7583,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3816,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z972,Z5077,Z972,Z972⟩,⟨(R Z1896 u38 38),(R Z6322 u104 104),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2871,(R Z7197 u82 82),Z2871,Z2871⟩⟩,⟨⟨Z249,Z4158,Z249,Z249⟩,⟨(R Z1154 u24 24),Z5303,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2176 106),Z6584,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u127 Z3163 127),Z7299,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4438,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1401,Z5738,Z1401,Z1401⟩,⟨Z2479,(R (R Z6795 u24 24) u88 88),Z2479,Z2479⟩,⟨Z3326,(R (R Z7510 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z727 15),Z4680,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1653 u88 88),Z6022,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2667,Z6981,Z2667,Z2667⟩,⟨Z3617,Z7659,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3863,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1018 u82 82) u88 88),Z5167,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R Z6380 u24 24) u88 88),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u49 Z2920 49),(R Z7217 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z292 102),Z4211,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1283 u90 90),(R Z5363 u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2236,(R Z6648 u104 104),Z2236,Z2236⟩,⟨(R u126 (R Z3229 u110 110) 126),Z7334,(R u126 (R Z3229 u110 110) 126),(R u126 (R Z3229 u110 110) 126)⟩⟩,⟨⟨(R u76 Z601 76),Z4494,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1471,(R (R Z5777 u100 100) u124 124),Z1471,Z1471⟩,⟨(R u113 Z2531 113),Z6818,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3399,(R (R Z7530 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z751 79),Z4757,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1735 u38 38),(R (R (R Z6114 u24 24) u74 74) u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2727 113),(R (R (R Z7068 u24 24) u74 74) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3656,(R Z7734 u104 104),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z147,Z3986,Z147,Z147⟩,⟨Z1064,(R Z5206 u124 124),Z1064,Z1064⟩,⟨(R Z2028 u104 104),Z6416,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2986 u42 42) u62 62),(R (R Z7241 u82 82) u104 104),(R (R Z2986 u42 42) u62 62),(R (R Z2986 u42 42) u62 62)⟩⟩,⟨⟨(R u79 Z343 79),Z4282,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1303 26),(R Z5406 u124 124),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2303,(R Z6733 u74 74),Z2303,Z2303⟩,⟨(R u127 Z3253 127),(R (R Z7405 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4538,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,(R Z5855 u124 124),Z1503,Z1503⟩,⟨(R u49 Z2549 49),(R Z6863 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3489,(R (R (R Z7551 u24 24) u88 88) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4794,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R Z1815 u100 100),(R Z6172 u82 82),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2779 u38 38) u62 62),(R Z7098 u74 74),(R (R Z2779 u38 38) u62 62),(R (R Z2779 u38 38) u62 62)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,Z4880,Z943,Z943⟩,⟨Z1837,Z6256,Z1837,Z1837⟩,⟨(R u63 Z2826 63),(R (R Z7168 u74 74) u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z211 1),Z4125,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1112,(R Z5266 u124 124),Z1112,Z1112⟩,⟨(R Z2108 u42 42),Z6540,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3096,(R (R Z7277 u82 82) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z406,Z4350,Z406,Z406⟩,⟨Z1376,(R Z5653 u100 100),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6763 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7498 u24 24) u88 88),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨Z693,Z4626,Z693,Z693⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5991,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z6948 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,Z7604,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3828,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,Z5085,Z979,Z979⟩,⟨(R u102 Z1905 102),(R (R Z6352 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2883 u24 24),(R (R (R Z7204 u24 24) u82 82) u88 88),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z269 u38 38),Z4170,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1174,(R Z5308 u124 124),Z1174,Z1174⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),Z6596,(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u126 Z3208 126),(R (R Z7308 u24 24) u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u15 Z531 15),Z4452,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u26 Z1409 26),(R Z5745 u124 124),(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨(R Z2505 u104 104),(R (R Z6801 u24 24) u88 88),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3352,(R (R Z7514 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z732 15),(R Z4688 u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1659,Z6042,Z1659,Z1659⟩,⟨Z2680,(R (R Z7040 u74 74) u82 82),Z2680,Z2680⟩,⟨Z3632,(R Z7682 u110 110),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3875,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1025,Z5187,Z1025,Z1025⟩,⟨Z1978,(R (R (R Z6388 u24 24) u88 88) u110 110),Z1978,Z1978⟩,⟨(R u113 Z2940 113),(R Z7224 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4238,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u26 Z1290 26),Z5370,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2241,Z6668,Z2241,Z2241⟩,⟨(R u63 Z3235 63),(R Z7349 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4506 u124 124),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1481,(R Z5783 u100 100),Z1481,Z1481⟩,⟨(R u113 Z2535 113),Z6830,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3418,(R (R Z7537 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z755 79),Z4772,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6120 u74 74),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2738 113),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3666,(R Z7751 u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z160,Z4002,Z160,Z160⟩,⟨Z1072,Z5219,Z1072,Z1072⟩,⟨Z2037,(R Z6436 u110 110),Z2037,Z2037⟩,⟨(R u63 Z3023 63),(R Z7248 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z353,Z4298,Z353,Z353⟩,⟨(R u26 Z1307 26),(R Z5413 u124 124),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2319,(R Z6738 u74 74),Z2319,Z2319⟩,⟨(R u127 Z3257 127),(R (R Z7410 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4544,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u26 Z1511 26),(R Z5864 u124 124),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u113 Z2569 113),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3498,(R (R Z7559 u24 24) u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z793 79),Z4827,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1821,(R (R (R Z6180 u24 24) u82 82) u88 88),Z1821,Z1821⟩,⟨(R u126 (R u102 Z2787 102) 126),(R Z7106 u74 74),(R u126 (R u102 Z2787 102) 126),(R u126 (R u102 Z2787 102) 126)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3771,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z952,(R Z4901 u124 124),Z952,Z952⟩,⟨Z1843,Z6272,Z1843,Z1843⟩,⟨(R u127 Z2841 127),(R Z7177 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z226 65),Z4130,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5273 u100 100),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨(R u106 Z2115 106),(R Z6553 u110 110),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3137 63),(R Z7285 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4358,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1390,(R Z5711 u100 100),Z1390,Z1390⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6777,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3317,(R (R Z7502 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z711,Z4634,Z711,Z711⟩,⟨Z1606,Z5998,Z1606,Z1606⟩,⟨Z2647,(R (R (R Z6955 u24 24) u88 88) u110 110),Z2647,Z2647⟩,⟨Z3591,Z7624,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3832,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,Z5144,Z986,Z986⟩,⟨Z1913,(R (R Z6360 u24 24) u88 88),Z1913,Z1913⟩,⟨Z2896,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z2896,Z2896⟩⟩,⟨⟨(R u102 Z277 102),Z4178,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1180 u88 88),Z5341,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2197,Z6608,Z2197,Z2197⟩,⟨(R u126 Z3216 126),(R (R Z7312 u24 24) u88 88),(R u126 Z3216 126),(R u126 Z3216 126)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4464 u124 124),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1428 76),(R Z5762 u100 100),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u49 Z2518 49),(R (R Z6805 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3372,(R (R Z7519 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z743 79),(R Z4704 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6072,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2696 u100 100),(R (R (R Z7046 u74 74) u82 82) u104 104),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3639,(R Z7690 u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1038,Z5196,Z1038,Z1038⟩,⟨Z2001,(R (R Z6398 u24 24) u88 88),Z2001,Z2001⟩,⟨(R u113 Z2952 113),(R Z7230 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4248 u124 124),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u26 Z1295 26),(R Z5378 u100 100),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2250,Z6684,Z2250,Z2250⟩,⟨(R u63 Z3242 63),Z7396,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R Z4515 u100 100),(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨Z1494,Z5825,Z1494,Z1494⟩,⟨(R u113 Z2540 113),(R Z6841 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3455,(R (R Z7543 u24 24) u88 88),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z762 15),Z4778,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1789,(R Z6132 u74 74),Z1789,Z1789⟩,⟨(R u113 Z2745 113),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3683,(R Z7779 u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4012 u100 100),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1081,(R Z5245 u124 124),Z1081,Z1081⟩,⟨Z2047,Z6446,Z2047,Z2047⟩,⟨(R u127 Z3056 127),(R Z7255 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4306 u124 124),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1341,(R Z5598 u100 100),Z1341,Z1341⟩,⟨(R Z2344 u110 110),(R Z6743 u74 74),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3261 127),(R Z7437 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4548 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u126 Z1530 126),Z5890,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u113 Z2575 113),(R Z6905 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3510,(R (R Z7564 u24 24) u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4849 u100 100),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1825,(R Z6196 u82 82),Z1825,Z1825⟩,⟨(R u126 Z2794 126),(R (R Z7121 u74 74) u104 104),(R u126 Z2794 126),(R u126 Z2794 126)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3746,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4862 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1830,(R (R Z6220 u82 82) u110 110),Z1830,Z1830⟩,⟨Z2806,(R Z7144 u74 74),Z2806,Z2806⟩⟩,⟨⟨(R u76 Z181 76),Z4032,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1086,(R Z5256 u124 124),Z1086,Z1086⟩,⟨(R Z2053 u38 38),Z6496,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z3068 u124 124),(R Z7263 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z390,Z4326,Z390,Z390⟩,⟨Z1363,(R Z5613 u100 100),Z1363,Z1363⟩,⟨(R (R Z2370 u38 38) u42 42),(R (R (R Z6750 u24 24) u82 82) u88 88),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u63 Z3270 63),(R (R Z7489 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z680,(R Z4572 u100 100),Z680,Z680⟩,⟨(R u126 Z1542 126),Z5970,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u49 Z2610 49),(R (R Z6918 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3538,Z7576,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3810,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z967,Z5070,Z967,Z967⟩,⟨(R Z1892 u38 38),(R (R Z6294 u24 24) u88 88),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2852 127),(R Z7190 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4148,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1141,(R Z5290 u124 124),Z1141,Z1141⟩,⟨(R u106 Z2164 106),(R Z6576 u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z7291 u82 82),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R Z455 u74 74),Z4428,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u26 Z1396 26),Z5728,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2476,(R Z6786 u104 104),Z2476,Z2476⟩,⟨Z3323,(R (R Z7507 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R (R Z722 u74 74) u110 110),(R Z4644 u124 124),(R (R Z722 u74 74) u110 110),(R (R Z722 u74 74) u110 110)⟩,⟨(R Z1631 u24 24),Z6011,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2664,Z6973,Z2664,Z2664⟩,⟨Z3614,(R Z7639 u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1006,(R Z5153 u100 100),Z1006,Z1006⟩,⟨(R u102 Z1969 102),(R (R Z6370 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R Z7213 u24 24) u82 82) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z288 102),Z4206,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1274,(R Z5350 u124 124),Z1274,Z1274⟩,⟨Z2214,(R Z6636 u104 104),Z2214,Z2214⟩,⟨(R u126 (R Z3226 u110 110) 126),(R (R Z7318 u24 24) u88 88),(R u126 (R Z3226 u110 110) 126),(R u126 (R Z3226 u110 110) 126)⟩⟩,⟨⟨(R u79 Z557 79),Z4482,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1464,(R Z5774 u100 100),Z1464,Z1464⟩,⟨(R u113 Z2528 113),Z6813,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3393,(R (R Z7526 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z748 79),(R Z4722 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1712,(R (R Z6102 u74 74) u82 82),Z1712,Z1712⟩,⟨(R u49 Z2706 49),(R (R Z7052 u74 74) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3649,(R Z7717 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3978,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1053,Z5203,Z1053,Z1053⟩,⟨(R Z2024 u104 104),Z6410,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2965,(R Z7235 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z335 79),Z4272,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1300 26),(R Z5395 u124 124),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u76 Z2275 76),(R (R Z6717 u24 24) u88 88),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3250 127),(R (R Z7402 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4534,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,(R Z5835 u124 124),Z1500,Z1500⟩,⟨(R u49 Z2546 49),Z6853,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3465,(R (R (R (R Z7548 u24 24) u88 88) u104 104) u110 110),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z786 79),Z4788,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1812 u100 100),(R Z6162 u74 74),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2776 u38 38),(R (R (R Z7094 u24 24) u74 74) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3690,Z7852,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R (R Z4866 u100 100) u124 124),Z922,Z922⟩,⟨Z1834,(R (R Z6238 u24 24) u88 88),Z1834,Z1834⟩,⟨(R u63 Z2815 63),(R (R Z7163 u74 74) u110 110),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z200 1),Z4040,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1096,Z5263,Z1096,Z1096⟩,⟨Z2099,Z6534,Z2099,Z2099⟩,⟨Z3093,(R (R Z7273 u82 82) u104 104),Z3093,Z3093⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4338,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1370,Z5639,Z1370,Z1370⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6754 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3274 63),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z690,(R Z4580 u100 100),Z690,Z690⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5980,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z6941,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3563,Z7585,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3817,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z973,(R Z5078 u100 100),Z973,Z973⟩,⟨(R u102 Z1899 102),(R Z6324 u104 104),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2880,(R Z7200 u82 82),Z2880,Z2880⟩⟩,⟨⟨Z258,Z4160,Z258,Z258⟩,⟨Z1167,Z5304,Z1167,Z1167⟩,⟨(R (R u106 Z2183 106) u110 110),Z6590,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u127 Z3164 127),(R Z7300 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z512,Z4440,Z512,Z512⟩,⟨Z1403,Z5740,Z1403,Z1403⟩,⟨(R (R Z2501 u104 104) u110 110),(R (R Z6796 u24 24) u88 88),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3327,(R (R Z7511 u24 24) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z728 15),Z4682,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1655,Z6028,Z1655,Z1655⟩,⟨Z2669,(R Z7020 u104 104),Z2669,Z2669⟩,⟨Z3618,Z7666,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3864,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5168,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R (R u102 Z1975 102) u110 110),(R (R Z6382 u24 24) u88 88),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u49 Z2927 49),(R Z7218 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u102 Z293 102),Z4212,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1285 u90 90),Z5365,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2237,(R Z6652 u104 104),Z2237,Z2237⟩,⟨(R u63 Z3232 63),Z7340,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z608 76),Z4498,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1478,(R Z5779 u100 100),Z1478,Z1478⟩,⟨(R u113 Z2532 113),Z6826,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,(R (R (R Z7532 u24 24) u88 88) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z752 79),(R Z4758 u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1736 u42 42),(R (R (R Z6115 u24 24) u74 74) u88 88),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2731 113),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3661,(R Z7737 u110 110),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z148,Z3988,Z148,Z148⟩,⟨Z1069,Z5211,Z1069,Z1069⟩,⟨Z2029,Z6420,Z2029,Z2029⟩,⟨(R u126 (R u106 Z2997 106) 126),(R Z7243 u82 82),(R u126 (R u106 Z2997 106) 126),(R u126 (R u106 Z2997 106) 126)⟩⟩,⟨⟨(R u79 Z344 79),Z4290,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u26 Z1304 26),Z5408,(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2304,(R (R (R Z6734 u24 24) u74 74) u88 88),Z2304,Z2304⟩,⟨(R u127 Z3254 127),(R (R Z7406 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4539,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u26 Z1505 26),Z5857,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u49 Z2550 49),(R Z6866 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3491,(R (R Z7554 u24 24) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4795,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1817,(R Z6176 u82 82),Z1817,Z1817⟩,⟨(R u126 Z2781 126),(R (R Z7100 u74 74) u104 104),(R u126 Z2781 126),(R u126 Z2781 126)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z948,(R Z4881 u124 124),Z948,Z948⟩,⟨Z1838,Z6260,Z1838,Z1838⟩,⟨(R u127 Z2834 127),(R Z7171 u74 74),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4126,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1122,(R Z5269 u100 100),Z1122,Z1122⟩,⟨(R u106 Z2110 106),Z6548,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3097,(R Z7282 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u1 Z414 1),Z4352,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,(R Z5661 u124 124),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6765 u24 24) u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3298 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z694,Z4628,Z694,Z694⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5992,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),(R (R Z6949 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,(R (R Z7614 u104 104) u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3829,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,(R Z5086 u124 124),Z980,Z980⟩,⟨(R u102 Z1906 102),(R (R Z6356 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2884 u24 24),(R (R (R Z7205 u24 24) u82 82) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z270 u38 38),Z4172,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1176 u88 88),(R Z5310 u124 124),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u110 110),Z6598,(R (R u106 (R Z2188 u74 74) 106) u110 110),(R (R u106 (R Z2188 u74 74) 106) u110 110)⟩,⟨(R u126 Z3210 126),(R (R Z7309 u24 24) u88 88),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4454,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1412,Z5747,Z1412,Z1412⟩,⟨(R u49 Z2510 49),(R (R (R Z6802 u24 24) u88 88) u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3355,(R (R (R Z7515 u24 24) u88 88) u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z735 15),Z4694,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6044,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2686,(R (R Z7043 u74 74) u82 82),Z2686,Z2686⟩,⟨Z3633,(R Z7684 u110 110),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3880,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1026,(R Z5190 u124 124),Z1026,Z1026⟩,⟨Z1989,(R (R Z6390 u24 24) u88 88),Z1989,Z1989⟩,⟨(R u113 Z2943 113),(R Z7226 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4240,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u26 Z1291 26),(R Z5371 u124 124),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2242,Z6672,Z2242,Z2242⟩,⟨(R u63 Z3237 63),Z7350,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z4508 u124 124),(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1482,(R (R Z5784 u100 100) u124 124),Z1482,Z1482⟩,⟨(R u113 Z2536 113),(R Z6832 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3420,(R (R Z7538 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z757 79),Z4773,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1765,(R Z6122 u74 74),Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3668,(R Z7755 u110 110),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4006,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1074,Z5236,Z1074,Z1074⟩,⟨Z2038,Z6438,Z2038,Z2038⟩,⟨(R u63 Z3024 63),(R (R Z7250 u82 82) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z366,Z4300,Z366,Z366⟩,⟨(R u26 Z1308 26),(R Z5415 u124 124),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2339,(R Z6740 u74 74),Z2339,Z2339⟩,⟨(R u127 Z3258 127),Z7411,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4545 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u26 Z1512 26),(R Z5866 u124 124),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u113 Z2570 113),(R Z6889 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3500,(R (R Z7560 u24 24) u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z794 79),(R Z4828 u100 100),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1822,(R Z6184 u82 82),Z1822,Z1822⟩,⟨(R u126 Z2788 126),(R Z7107 u74 74),(R u126 Z2788 126),(R u126 Z2788 126)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3773,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z960,Z5057,Z960,Z960⟩,⟨Z1844,Z6276,Z1844,Z1844⟩,⟨(R u127 Z2846 127),(R Z7185 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z227 65),Z4132,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1126 u88 88),(R Z5274 u100 100),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u106 Z2116 106),Z6559,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3139 63),(R (R Z7287 u82 82) u110 110),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4362 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1392,(R Z5712 u100 100),Z1392,Z1392⟩,⟨Z2454,(R (R Z6779 u24 24) u88 88),Z2454,Z2454⟩,⟨Z3318,(R (R Z7503 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z718 u74 74),Z4636,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1627 u24 24),Z6000,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2654,(R (R Z6956 u24 24) u88 88),Z2654,Z2654⟩,⟨Z3593,(R Z7627 u110 110),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z990,(R Z5146 u124 124),Z990,Z990⟩,⟨Z1923,(R (R Z6362 u24 24) u88 88),Z1923,Z1923⟩,⟨(R Z2906 u104 104),(R (R (R Z7209 u24 24) u82 82) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u102 Z282 102),(R Z4184 u124 124),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1181,(R Z5342 u100 100),Z1181,Z1181⟩,⟨Z2198,Z6612,Z2198,Z2198⟩,⟨(R u126 Z3218 126),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u126 Z3218 126),(R u126 Z3218 126)⟩⟩,⟨⟨(R u79 Z550 79),Z4470,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u76 Z1437 76),(R Z5763 u100 100),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u49 Z2524 49),Z6808,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3375,(R (R Z7520 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z744 79),Z4710,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6076 u104 104),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z7047 u74 74) u82 82),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,⟨Z3641,Z7694,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3885,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1046,Z5197,Z1046,Z1046⟩,⟨Z2002,(R (R Z6399 u24 24) u88 88),Z2002,Z2002⟩,⟨(R u113 Z2953 113),(R (R Z7231 u82 82) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4254,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u26 Z1296 26),(R Z5379 u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2259,(R Z6696 u110 110),Z2259,Z2259⟩,⟨(R u63 Z3244 63),(R (R Z7398 u24 24) u88 88),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4516 u100 100),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1495,Z5828,Z1495,Z1495⟩,⟨(R u49 Z2542 49),Z6845,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,(R (R Z7544 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z766 15),Z4780,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1791,(R Z6136 u74 74),Z1791,Z1791⟩,⟨Z2750,(R (R (R Z7090 u24 24) u74 74) u88 88),Z2750,Z2750⟩,⟨Z3684,(R (R Z7799 u104 104) u110 110),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4018,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1082,Z5247,Z1082,Z1082⟩,⟨Z2048,Z6448,Z2048,Z2048⟩,⟨(R u127 Z3057 127),(R Z7256 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4308 u124 124),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1343,Z5604,Z1343,Z1343⟩,⟨(R Z2345 u110 110),(R (R Z6744 u74 74) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3262 127),Z7459,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4558 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1534,Z5956,Z1534,Z1534⟩,⟨Z2594,(R Z6907 u82 82),Z2594,Z2594⟩,⟨Z3512,(R (R Z7565 u24 24) u88 88),Z3512,Z3512⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4855,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1826,(R Z6204 u82 82),Z1826,Z1826⟩,⟨(R u102 Z2795 102),(R Z7123 u74 74),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u26 Z875 26),(R Z4863 u100 100),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1831,(R Z6228 u82 82),Z1831,Z1831⟩,⟨(R u63 Z2808 63),(R (R Z7153 u74 74) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u76 Z184 76),Z4034,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1093,(R Z5258 u100 100),Z1093,Z1093⟩,⟨(R Z2056 u38 38),Z6500,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z3085,(R Z7264 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R Z400 u88 88),Z4328,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1364,(R Z5614 u100 100),Z1364,Z1364⟩,⟨(R (R (R Z2373 u38 38) u42 42) u62 62),(R Z6751 u82 82),(R (R (R Z2373 u38 38) u42 42) u62 62),(R (R (R Z2373 u38 38) u42 42) u62 62)⟩,⟨(R u63 Z3271 63),(R (R Z7490 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z684,(R Z4574 u100 100),Z684,Z684⟩,⟨(R u126 Z1546 126),(R (R Z5974 u24 24) u88 88),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u113 Z2621 113),(R Z6928 u110 110),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3540,Z7577,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3811,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z969,(R Z5071 u124 124),Z969,Z969⟩,⟨(R Z1893 u38 38),Z6298,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2855,(R Z7194 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z244,(R Z4150 u100 100),Z244,Z244⟩,⟨Z1142,Z5299,Z1142,Z1142⟩,⟨(R u106 Z2165 106),Z6580,(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z7293 u24 24) u88 88),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u26 Z465 26),(R Z4430 u100 100),(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u26 Z1398 26),Z5729,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2477,(R (R Z6793 u24 24) u88 88),Z2477,Z2477⟩,⟨Z3324,(R (R (R Z7508 u24 24) u88 88) u110 110),Z3324,Z3324⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4676,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨Z1644,Z6012,Z1644,Z1644⟩,⟨Z2665,(R Z6978 u110 110),Z2665,Z2665⟩,⟨Z3615,Z7640,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3861,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,⟨Z1016,(R Z5154 u100 100),Z1016,Z1016⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R Z6374 u24 24) u88 88) u104 104),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R (R Z7214 u24 24) u82 82) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u102 Z289 102),Z4209,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1280,(R Z5353 u100 100),Z1280,Z1280⟩,⟨Z2217,(R (R Z6638 u104 104) u110 110),Z2217,Z2217⟩,⟨(R u126 (R Z3227 u110 110) 126),(R (R Z7319 u24 24) u88 88),(R u126 (R Z3227 u110 110) 126),(R u126 (R Z3227 u110 110) 126)⟩⟩,⟨⟨(R u76 Z599 76),Z4484,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1465,(R Z5775 u100 100),Z1465,Z1465⟩,⟨(R u113 Z2529 113),Z6816,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3395,(R (R Z7528 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z749 79),(R Z4724 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z6104 u74 74) u82 82),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨(R u49 Z2707 49),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3651,(R Z7727 u110 110),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z139,Z3980,Z139,Z139⟩,⟨Z1057,Z5204,Z1057,Z1057⟩,⟨(R Z2025 u104 104),Z6412,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u26 Z2969 26),(R Z7236 u82 82),(R u26 Z2969 26),(R u26 Z2969 26)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4274 u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1301 26),Z5404,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R u106 (R u76 Z2281 76) 106),Z6721,(R u106 (R u76 Z2281 76) 106),(R u106 (R u76 Z2281 76) 106)⟩,⟨(R u127 Z3251 127),(R (R Z7403 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4536,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u26 Z1501 26),Z5853,(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u49 Z2547 49),Z6854,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3467,(R (R (R Z7549 u24 24) u88 88) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z787 79),(R Z4789 u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1813 u100 100),(R Z6166 u74 74),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2777 u38 38) u62 62),(R Z7096 u74 74),(R (R Z2777 u38 38) u62 62),(R (R Z2777 u38 38) u62 62)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z940,Z4878,Z940,Z940⟩,⟨Z1835,(R (R Z6240 u24 24) u88 88),Z1835,Z1835⟩,⟨(R u63 Z2820 63),(R Z7164 u74 74),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4042 u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1110,Z5264,Z1110,Z1110⟩,⟨(R Z2105 u42 42),Z6535,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3094,(R (R (R Z7274 u82 82) u104 104) u110 110),Z3094,Z3094⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z4346,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1371,Z5647,Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6755 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R (R Z7496 u24 24) u88 88),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z691,(R (R Z4582 u100 100) u124 124),Z691,Z691⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5988,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),(R (R Z6946 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3564,Z7587,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z974,Z5080,Z974,Z974⟩,⟨(R u102 Z1900 102),Z6344,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2881 u24 24),(R (R (R Z7202 u24 24) u82 82) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z261,Z4166,Z261,Z261⟩,⟨Z1168,(R Z5305 u124 124),Z1168,Z1168⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u110 110),Z6591,(R (R u106 (R Z2184 u74 74) 106) u110 110),(R (R u106 (R Z2184 u74 74) 106) u110 110)⟩,⟨(R u127 Z3165 127),Z7305,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4446,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u26 Z1405 26),(R Z5741 u124 124),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨(R (R Z2502 u104 104) u110 110),(R (R Z6797 u24 24) u88 88),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3328,(R (R Z7512 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z730 15),Z4684,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1656 u88 88),(R Z6036 u82 82),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2670,Z7029,Z2670,Z2670⟩,⟨Z3619,(R Z7670 u104 104),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3866,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5169,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R Z6384 u24 24) u88 88),(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u49 Z2930 49),(R (R Z7220 u82 82) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z294,(R Z4214 u100 100),Z294,Z294⟩,⟨(R Z1286 u90 90),Z5367,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2238,Z6656,Z2238,Z2238⟩,⟨(R u63 Z3233 63),Z7342,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z609 76),Z4500,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1479,(R Z5780 u100 100),Z1479,Z1479⟩,⟨(R u113 Z2533 113),Z6828,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3415,(R (R Z7534 u24 24) u88 88),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z753 79),Z4764,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R (R Z6116 u24 24) u74 74) u88 88),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 Z2732 113),(R (R (R Z7083 u24 24) u74 74) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3663,Z7738,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z153,Z3990,Z153,Z153⟩,⟨Z1070,(R Z5212 u100 100),Z1070,Z1070⟩,⟨Z2035,Z6428,Z2035,Z2035⟩,⟨(R u126 (R u106 Z3008 106) 126),(R (R Z7244 u82 82) u110 110),(R u126 (R u106 Z3008 106) 126),(R u126 (R u106 Z3008 106) 126)⟩⟩,⟨⟨(R u79 Z346 79),Z4292,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1305 26),Z5409,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2312,(R Z6735 u74 74),Z2312,Z2312⟩,⟨(R u127 Z3255 127),(R (R Z7408 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4540,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u26 Z1506 26),(R Z5860 u124 124),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2551 49),(R Z6867 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3495,(R (R (R Z7557 u24 24) u88 88) u110 110),Z3495,Z3495⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4796,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1819,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1819,Z1819⟩,⟨(R u102 Z2782 102),(R Z7102 u74 74),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z949,Z4894,Z949,Z949⟩,⟨Z1839,Z6264,Z1839,Z1839⟩,⟨(R u127 Z2837 127),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z221 65),Z4127,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5271 u100 100),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R u106 Z2112 106),Z6551,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3124,(R (R Z7283 u82 82) u110 110),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z415 1),Z4354,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1388,(R Z5669 u100 100),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6767,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3299 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z695,Z4630,Z695,Z695⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5994,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,(R Z7617 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z984,(R Z5128 u100 100),Z984,Z984⟩,⟨(R u102 Z1907 102),(R (R Z6358 u24 24) u88 88),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2885 u24 24),(R (R (R Z7206 u24 24) u82 82) u88 88),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R Z272 u38 38),Z4174,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1177 u88 88),(R Z5317 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,(R Z6602 u104 104),Z2189,Z2189⟩,⟨(R u126 Z3212 126),(R (R Z7310 u24 24) u88 88),(R u126 Z3212 126),(R u126 Z3212 126)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4458,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1425,(R Z5748 u124 124),Z1425,Z1425⟩,⟨(R u49 Z2514 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3357,(R (R Z7517 u24 24) u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z741 15),Z4696,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6046 u24 24) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z7044 u74 74) u82 82),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,⟨Z3635,Z7686,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3881,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1027,Z5193,Z1027,Z1027⟩,⟨Z1990,(R (R Z6392 u24 24) u88 88),Z1990,Z1990⟩,⟨(R u113 Z2946 113),(R Z7227 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4242,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u26 Z1293 26),(R Z5374 u100 100),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2247,(R Z6676 u110 110),Z2247,Z2247⟩,⟨(R u63 Z3238 63),Z7368,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R Z4513 u100 100),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1490,(R (R Z5786 u100 100) u124 124),Z1490,Z1490⟩,⟨(R u113 Z2537 113),Z6836,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,(R (R (R Z7539 u24 24) u88 88) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z760 15),(R Z4774 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1770,(R Z6126 u74 74),Z1770,Z1770⟩,⟨(R u113 Z2743 113),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3670,Z7766,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4008,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1075,(R Z5237 u100 100),Z1075,Z1075⟩,⟨Z2039,Z6442,Z2039,Z2039⟩,⟨(R u63 Z3025 63),(R Z7252 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4302,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u26 Z1310 26),(R Z5462 u124 124),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2342 u110 110),(R (R Z6741 u74 74) u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3259 127),Z7423,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4546 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1514,(R Z5869 u124 124),Z1514,Z1514⟩,⟨(R u113 Z2572 113),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3505,(R (R (R Z7561 u24 24) u88 88) u110 110),Z3505,Z3505⟩⟩,⟨⟨Z811,Z4832,Z811,Z811⟩,⟨Z1823,(R Z6188 u82 82),Z1823,Z1823⟩,⟨Z2792,(R (R Z7114 u74 74) u110 110),Z2792,Z2792⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3774,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z964,Z5061,Z964,Z964⟩,⟨Z1871,(R Z6280 u110 110),Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R Z7186 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z232 65),Z4142,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1127 u82 82),(R (R Z5275 u100 100) u124 124),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨(R u106 Z2119 106),Z6570,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u63 Z3140 63),(R (R Z7288 u82 82) u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4364 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1393,(R Z5713 u100 100),Z1393,Z1393⟩,⟨Z2465,Z6783,Z2465,Z2465⟩,⟨Z3319,(R (R Z7504 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4638,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨(R Z1628 u24 24),(R Z6002 u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2655,(R (R Z6957 u24 24) u88 88),Z2655,Z2655⟩,⟨Z3595,(R Z7628 u110 110),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3854,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z995 u24 24),(R Z5149 u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u102 Z1956 102),(R (R Z6364 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2907 u88 88),(R (R (R Z7210 u24 24) u82 82) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u102 Z283 102),Z4190,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1235,Z5344,Z1235,Z1235⟩,⟨Z2199,(R Z6616 u110 110),Z2199,Z2199⟩,⟨(R u126 Z3221 126),(R (R Z7315 u24 24) u88 88),(R u126 Z3221 126),(R u126 Z3221 126)⟩⟩,⟨⟨(R u79 Z551 79),Z4472,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1442 u90 90) u124 124),(R Z5764 u100 100),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨(R u113 Z2525 113),Z6810,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3378,(R (R Z7521 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z745 79),Z4712,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6080,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z7048 u74 74) u82 82),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,⟨Z3642,(R Z7698 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3886,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1048,(R Z5198 u100 100),Z1048,Z1048⟩,⟨Z2015,(R (R Z6400 u24 24) u88 88),Z2015,Z2015⟩,⟨(R u113 Z2955 113),(R Z7232 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4262,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u26 Z1297 26),(R (R Z5380 u100 100) u124 124),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨(R (R Z2268 u12 12) u42 42),Z6703,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u63 Z3247 63),(R (R Z7399 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),Z4522,(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨Z1496,Z5829,Z1496,Z1496⟩,⟨(R u49 Z2543 49),Z6848,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3460,(R (R Z7545 u24 24) u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z767 15),Z4781,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1808,(R (R Z6142 u74 74) u104 104),Z1808,Z1808⟩,⟨Z2753,(R (R (R (R Z7091 u24 24) u74 74) u88 88) u110 110),Z2753,Z2753⟩,⟨Z3686,(R Z7800 u104 104),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4026,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1083,(R Z5248 u100 100),Z1083,Z1083⟩,⟨Z2049,Z6456,Z2049,Z2049⟩,⟨(R u127 Z3061 127),(R (R Z7258 u82 82) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z378 u24 24),Z4318,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1355,(R Z5606 u124 124),Z1355,Z1355⟩,⟨Z2347,(R Z6746 u74 74),Z2347,Z2347⟩,⟨(R u127 Z3263 127),Z7466,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z669,(R Z4560 u100 100),Z669,Z669⟩,⟨(R u126 Z1535 126),(R Z5958 u74 74),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u49 Z2597 49),(R (R Z6910 u82 82) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3517,(R (R Z7566 u24 24) u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4856,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1827,(R (R Z6208 u82 82) u104 104),Z1827,Z1827⟩,⟨(R u126 (R u102 Z2796 102) 126),(R Z7127 u74 74),(R u126 (R u102 Z2796 102) 126),(R u126 (R u102 Z2796 102) 126)⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26750 ok26750)
