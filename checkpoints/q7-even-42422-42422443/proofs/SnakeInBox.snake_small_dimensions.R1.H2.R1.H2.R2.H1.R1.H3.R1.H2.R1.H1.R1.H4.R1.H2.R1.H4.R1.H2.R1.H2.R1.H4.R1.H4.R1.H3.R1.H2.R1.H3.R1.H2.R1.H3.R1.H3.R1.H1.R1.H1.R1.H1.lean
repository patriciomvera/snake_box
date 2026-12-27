import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s31007 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375425) (lf 8707628896098669903892) (lf 155653)) (node (lf 1318945) (lf 79172353818640) (lf 1062968272872112202) (lf 1318945)) (node (lf 8043708269824413548682) (lf 138546787024940) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 120958225211442) (lf 16040911055) (lf 16040911055))) (node (node (lf 1677860873) (lf 3285391) (lf 7231889378995314442276) (lf 1677860873)) (node (lf 129205167055019) (lf 1116988373152940056) (lf 129205167055019) (lf 129205167055019)) (node (lf 1089990970752647314) (lf 927847081589604404) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 9150697582724241866934) (lf 6789032397843495747592) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224988445433233416) (lf 13086588968) (lf 1044956070969933862) (lf 1224988445433233416)) (node (lf 135802102669491) (lf 1116978477548240924) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827023) (lf 1116998268757999680) (lf 1827023) (lf 1827023)) (node (lf 17249050845) (lf 8560117987306438590472) (lf 17249050845) (lf 17249050845))) (node (node (lf 1269787) (lf 981891934036115520) (lf 972885284000137272) (lf 1269787)) (node (lf 516143) (lf 119852807651368) (lf 516143) (lf 516143)) (node (lf 16577781927) (lf 860278797688422412) (lf 16577781927) (lf 16577781927)) (node (lf 3440913) (lf 9002776796880513089548) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1335443) (lf 3457353) (lf 972878684514353172) (lf 1335443)) (node (lf 352291) (lf 783712100156669976) (lf 9003056058540317540434) (lf 352291)) (node (lf 112713566560397) (lf 963882476215304236) (lf 112713566560397) (lf 112713566560397)) (node (lf 7986896947) (lf 120959433171012) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476770955) (lf 3506553) (lf 972878685588095012) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 100063074762776) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 135804116164807) (lf 6443139124) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283625) (lf 7305577260705321746440) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1319057) (lf 138551552344104) (lf 8707746001783609655338) (lf 1319057)) (node (lf 66524279136309) (lf 7084369465202851627036) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876131) (lf 113256140800078) (lf 1876131) (lf 1876131)) (node (lf 115457138689183988937637950) (lf 990907375869902856) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10477894764999764770828) (lf 117660831187030) (lf 8707809059874974351416) (lf 10477894764999764770828)) (node (lf 680003) (lf 102262098051112) (lf 680003) (lf 680003)) (node (lf 136355080093924) (lf 891817739512496148) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490077) (lf 972885281047347212) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11074084997) (lf 3490127) (lf 8707754996888236507156) (lf 11074084997)) (node (lf 125355399856260) (lf 105557411561496) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893198023) (lf 138546787516460) (lf 13893198023) (lf 13893198023)) (node (lf 66528306044981) (lf 1098987168514957382) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 81000833945388945089052676) (lf 107212047810576) (lf 9002902910864219226148) (lf 81000833945388945089052676)) (node (lf 12886327440) (lf 112156629106712) (lf 12886327440) (lf 12886327440)) (node (lf 12765696389844703002650) (lf 8043645207327418089526) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2056315) (lf 8560027915313891016712) (lf 2056315) (lf 2056315))) (node (node (lf 29139004497941) (lf 878307492130979886) (lf 9002839868166017318962) (lf 29139004497941)) (node (lf 66524279021593) (lf 1134992876326617116) (lf 66524279021593) (lf 66524279021593)) (node (lf 7852630117) (lf 119854284406874) (lf 7852630117) (lf 7852630117)) (node (lf 8658067553) (lf 6567707499954620760076) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682637) (lf 1116971880478343184) (lf 990902981849858116) (lf 121506840682637)) (node (lf 5839118407) (lf 1117005965339246632) (lf 5839118407) (lf 5839118407)) (node (lf 16846250155) (lf 891802892548751396) (lf 16846250155) (lf 16846250155)) (node (lf 3309863) (lf 8707809035685718540300) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764917767) (lf 3375457) (lf 1044956069761974292) (lf 4764917767)) (node (lf 31338833174537) (lf 113254932512792) (lf 31338833174537) (lf 31338833174537)) (node (lf 50033618231379) (lf 1116988373153349678) (lf 50033618231379) (lf 50033618231379)) (node (lf 138555110105316) (lf 127557845188703) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 3154255887) (lf 10939432984) (lf 8560054953404329705510) (lf 3154255887)) (node (lf 64325255864371) (lf 119853210615832) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956382669815962) (lf 918839883542921280) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14020102025499227619436) (lf 6789203534629336137736) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5838921751) (lf 13087014964) (lf 8560199075189475590194) (lf 5838921751)) (node (lf 102816351084699) (lf 95661001654312) (lf 102816351084699) (lf 102816351084699)) (node (lf 9003074085041038983332) (lf 909801897895477256) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3260675) (lf 972867688861040652) (lf 3260675) (lf 3260675))) (node (node (lf 778263) (lf 79168327221264) (lf 9002920943954426413126) (lf 778263)) (node (lf 180326886834184) (lf 138546787516456) (lf 180326886834184) (lf 180326886834184)) (node (lf 110016824868412175078228012) (lf 118758396649510) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3162419) (lf 7305649324896429572116) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506497) (lf 7305712375291212873748) (lf 77978150488493595035746308)) (node (lf 6509830173) (lf 837748701165731856) (lf 1098999268914397258) (lf 6509830173)) (node (lf 1679437) (lf 100063074762796) (lf 1679437) (lf 1679437)) (node (lf 62129856946281) (lf 891813887665029176) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79174032212100) (lf 3457393) (lf 8560054952304818077732) (lf 79174032212100)) (node (lf 1053944578863022218) (lf 113254932578328) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 64327135158293) (lf 105560632983604) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306077753) (lf 7748263089678137262088) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 79724190736521) (lf 100066497314856) (lf 9003074048749571244070) (lf 79724190736521)) (node (lf 135801968418983) (lf 85768349777948) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585337444088922144) (lf 7896134317226884448332) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16980484317) (lf 990899679288393736) (lf 16980484317) (lf 16980484317))) (node (node (lf 10537361555) (lf 107215269527616) (lf 9002893914660080746552) (lf 10537361555)) (node (lf 1564847) (lf 138546787024936) (lf 1564847) (lf 1564847)) (node (lf 66528037642343) (lf 909804096918732812) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178773) (lf 8560090967907697573900) (lf 3178773) (lf 3178773)))) (node (node (node (lf 872488965) (lf 3244363) (lf 9002839851673342902292) (lf 872488965)) (node (lf 1400995) (lf 918820090991050776) (lf 134155184308340) (lf 1400995)) (node (lf 15906480325) (lf 1117004865827602476) (lf 15906480325) (lf 15906480325)) (node (lf 16846332147) (lf 1098986069003329604) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 3391869) (lf 9002839860469435924516) (lf 11476885643)) (node (lf 11745419407) (lf 102260219002904) (lf 11745419407) (lf 11745419407)) (node (lf 8191327264458147414166) (lf 119854284357684) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641238713) (lf 8559955857719852957704) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570453523) (lf 105564055535660) (lf 8707809052178392956970) (lf 5570453523)) (node (lf 31339772715033) (lf 864776897878818844) (lf 31339772715033) (lf 31339772715033)) (node (lf 1892515) (lf 1117005965339394126) (lf 1892515) (lf 1892515)) (node (lf 2105535) (lf 1044953869933412360) (lf 2105535) (lf 2105535))) (node (node (lf 1279038238836817932) (lf 138549404860512) (lf 1062968271664152632) (lf 1279038238836817932)) (node (lf 1728707) (lf 105558753935400) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 1004413777510744084) (lf 7449976939) (lf 7449976939)) (node (lf 3473695) (lf 7748524300655548481548) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221601413) (lf 3277139) (lf 8560199058696801173524) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 117653515862040) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893165199) (lf 95663954493486) (lf 13893165199) (lf 13893165199)) (node (lf 112434676557187077582389300) (lf 1044946171204460618) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 86321394720907) (lf 89619862126608) (lf 8707809048879858073636) (lf 86321394720907)) (node (lf 32439284441139) (lf 113255335444504) (lf 32439284441139) (lf 32439284441139)) (node (lf 121510733439131) (lf 918834385984782390) (lf 121510733439131) (lf 121510733439131)) (node (lf 16980599027) (lf 972868788104249352) (lf 16980599027) (lf 16980599027))) (node (node (lf 83417800140907063963435012) (lf 963877534318641198) (lf 972885283597484082) (lf 83417800140907063963435012)) (node (lf 136352328261814) (lf 3490021416) (lf 136352328261814) (lf 136352328261814)) (node (lf 7852564517) (lf 138546787516512) (lf 7852564517) (lf 7852564517)) (node (lf 8658034753) (lf 7453151215494289850380) (lf 8658034753) (lf 8658034753))) (node (node (lf 14832345237) (lf 7526974222785304559632) (lf 8560235113882099269700) (lf 14832345237)) (node (lf 98531217821735768159698950) (lf 7516880936) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 68727060930667) (lf 120957285687332) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522857) (lf 1062968268711362572) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 9003056024455457079316) (lf 11208302727)) (node (lf 57728185999397) (lf 7516553240) (lf 57728185999397) (lf 57728185999397)) (node (lf 63228026183699) (lf 864791188308672564) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147479) (lf 127558113624159) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301985295) (lf 13087014936) (lf 8560118003799113007142) (lf 5301985295)) (node (lf 31339638464533) (lf 136347495825432) (lf 31339638464533) (lf 31339638464533)) (node (lf 139103053652125) (lf 927847081992372288) (lf 139103053652125) (lf 139103053652125)) (node (lf 1711438235534524524) (lf 7748434226463977652232) (lf 1711438235534524524) (lf 1711438235534524524))) (node (node (lf 14429642887) (lf 927848737836482614) (lf 120960776028210) (lf 14429642887)) (node (lf 12953542813) (lf 927837185984806952) (lf 12953542813) (lf 12953542813)) (node (lf 7047274567) (lf 122610043125768) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 9002749775282748817420) (lf 3326211) (lf 3326211))) (node (node (lf 1319067) (lf 79171280011280) (lf 1044953874094161990) (lf 1319067)) (node (lf 99740291233317385855918146) (lf 918829986595848236) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1135037413930598604) (lf 1062954526560845862) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3359031) (lf 8560027921910960783380) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 990889784488902676) (lf 1335429)) (node (lf 4362346513) (lf 79172354080784) (lf 120960776290386) (lf 4362346513)) (node (lf 59928551661581) (lf 918839882200645676) (lf 59928551661581) (lf 59928551661581)) (node (lf 1657386792662171752) (lf 1044936275599810616) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9664798854) (lf 3178869) (lf 7305712384087305895972) (lf 9664798854)) (node (lf 59926403964941) (lf 7516618776) (lf 59926403964941) (lf 59926403964941)) (node (lf 12618104422856248672278) (lf 112156629106740) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710259417144) (lf 8707493781512778776584) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 88520417976457) (lf 13086916648) (lf 7231952432688632627242) (lf 88520417976457)) (node (lf 9076653869361651925158) (lf 918820090991247388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 876647) (lf 112156629172300) (lf 876647) (lf 876647)) (node (lf 1056879) (lf 990900778800037896) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 963882483530252364) (lf 8707755016679445807160) (lf 12550627475)) (node (lf 11806492703664705568800) (lf 963870381587218472) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8121098345) (lf 1044940126306500620) (lf 8121098345) (lf 8121098345)) (node (lf 3408153) (lf 7305739392490930634764) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3391821) (lf 990899680093700116) (lf 1409392645)) (node (lf 55528894308389) (lf 85768349646872) (lf 1062977070173093992) (lf 55528894308389)) (node (lf 15906480269) (lf 136347495596076) (lf 15906480269) (lf 15906480269)) (node (lf 16577880243) (lf 122610043633734) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 3506557) (lf 8560172045895129923620) (lf 1155085)) (node (lf 131403384971431) (lf 918839882200645656) (lf 131403384971431) (lf 131403384971431)) (node (lf 16644776150) (lf 138546787385396) (lf 16644776150) (lf 16644776150)) (node (lf 141303956054201) (lf 6272631650169745866760) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14161191059) (lf 10939662380) (lf 1098999266766913578) (lf 14161191059)) (node (lf 35737953542169) (lf 918820093407363100) (lf 35737953542169) (lf 35737953542169)) (node (lf 1990851) (lf 119853210615892) (lf 1990851) (lf 1990851)) (node (lf 2023663) (lf 1062970467466182664) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230805) (lf 79168327057424) (lf 1098999267706437688) (lf 121506572230805)) (node (lf 97926681115943859833552900) (lf 1135012667535654952) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7181262891) (lf 1044940126843371540) (lf 7181262891) (lf 7181262891)) (node (lf 3195173) (lf 8707754992490189996044) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 990907376675209236) (lf 7231862348606289805445)) (node (lf 819750800901554310) (lf 136347495235608) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893214353) (lf 927837188266770478) (lf 13893214353) (lf 13893214353)) (node (lf 112434676557187076642734132) (lf 1099000918181838922) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 112710479093893) (lf 13086588952) (lf 1062968270321975332) (lf 112710479093893)) (node (lf 133603213631667) (lf 119852807913496) (lf 133603213631667) (lf 133603213631667)) (node (lf 138003407855819) (lf 981884780768084022) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846315739) (lf 9002758780282980319240) (lf 16846315739) (lf 16846315739))) (node (node (lf 85771907383428) (lf 1116988376039227438) (lf 7453376416366379712562) (lf 85771907383428)) (node (lf 11585104751532957909018) (lf 112155286667304) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15638241477) (lf 738665112055087112) (lf 15638241477) (lf 15638241477)) (node (lf 17249050873) (lf 8707529812508821061644) (lf 17249050873) (lf 17249050873))) (node (node (lf 270359) (lf 79168327188496) (lf 1098997069488488516) (lf 270359)) (node (lf 963883583311200390) (lf 117655261069352) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68726792478765) (lf 1098968476817285156) (lf 68726792478765) (lf 68726792478765)) (node (lf 3391789) (lf 8707908114877520871436) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208417415) (lf 3228003) (lf 7305658340891777351716) (lf 11208417415)) (node (lf 10920940888539839889416) (lf 819750793317302296) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 102158438020455122562727954) (lf 1116992771199516724) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130791) (lf 1099005860212703327) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706443) (lf 878301993364799516) (lf 9002893904764476096550) (lf 13892706443)) (node (lf 1499191) (lf 85765396955164) (lf 1499191) (lf 1499191)) (node (lf 1135028616763637916) (lf 105559559405632) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 139105067180253) (lf 8707664918298619166728) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 31337759285257) (lf 1135014320695902262) (lf 1044956071775240242) (lf 31337759285257)) (node (lf 12886425756) (lf 1116988373152940072) (lf 12886425756) (lf 12886425756)) (node (lf 6912794663) (lf 1044940126038065160) (lf 6912794663) (lf 6912794663)) (node (lf 3293449) (lf 9002758782482003574796) (lf 3293449) (lf 3293449))) (node (node (lf 1269903) (lf 783705505637187600) (lf 8707908146763358076998) (lf 1269903)) (node (lf 99740291233317385788735498) (lf 102258474123308) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135037413930598604) (lf 882798991828877354) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3522871) (lf 7231871355800711905300) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 7231952420594004721684) (lf 1335431)) (node (lf 12953329821) (lf 79172354179088) (lf 1044956073922723922) (lf 12953329821)) (node (lf 14832738507) (lf 105560632983596) (lf 14832738507) (lf 14832738507)) (node (lf 1990771) (lf 909834883244310596) (lf 1990771) (lf 1990771))) (node (node (lf 2885787659) (lf 3252619) (lf 8707664933691781955620) (lf 2885787659)) (node (lf 1351139264859242508) (lf 864791188308672536) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 119311441748119) (lf 113256140750900) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775554745) (lf 6272559592575707807752) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10805715085) (lf 7516520483) (lf 8707691958588081111082) (lf 10805715085)) (node (lf 1515577) (lf 85768349843484) (lf 1515577) (lf 1515577)) (node (lf 1892581) (lf 112157703012428) (lf 1892581) (lf 1892581)) (node (lf 1007711) (lf 8560199052099731406856) (lf 1007711) (lf 1007711))) (node (node (lf 8043618171440365453450) (lf 963883583041880142) (lf 8707773031077955321912) (lf 8043618171440365453450)) (node (lf 2105537) (lf 1135007169977434152) (lf 2105537) (lf 2105537)) (node (lf 108807751488355205487820840) (lf 738671709124853780) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375389) (lf 8560117989505461846028) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 7453376399873705295892) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 95660598951960) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8707854107422429315212) (lf 7516979244) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007157) (lf 1044943972181205062) (lf 2007157) (lf 2007157))) (node (node (lf 42333143965709) (lf 3408255) (lf 972886382169604132) (lf 42333143965709)) (node (lf 12953444497) (lf 105560632983576) (lf 12953444497) (lf 12953444497)) (node (lf 16644776150) (lf 837769591886659638) (lf 16644776150) (lf 16644776150)) (node (lf 9445854497302812229816) (lf 7305649318299359805448) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 14161240211) (lf 819750800632234030) (lf 7231952437086679138354) (lf 14161240211)) (node (lf 66524279119897) (lf 85769423847452) (lf 66524279119897) (lf 66524279119897)) (node (lf 7315726437) (lf 981902372954128470) (lf 7315726437) (lf 7315726437)) (node (lf 9445859000902036996286) (lf 9003074032256896827400) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88521223348365) (lf 79170474541072) (lf 972886384317087812) (lf 88521223348365)) (node (lf 1026932878448541828) (lf 1117004865827602472) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726059) (lf 1062930883168428052) (lf 15906726059) (lf 15906726059)) (node (lf 3326245) (lf 8560199054298754662412) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2617319431) (lf 3391835) (lf 120960775782420) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 100059182366744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13826097296) (lf 1135002771931168814) (lf 13826097296) (lf 13826097296)) (node (lf 1135043461982863588) (lf 1062964968028889170) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 918820095555379338) (lf 105564055535640) (lf 1098999266364260388) (lf 918820095555379338)) (node (lf 1089973376418857106) (lf 138546787287064) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675210) (lf 1135009369000935482) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 972870987127537672) (lf 2072701) (lf 2072701))) (node (node (lf 10470203524) (lf 5637570595) (lf 8560181060790966075442) (lf 10470203524)) (node (lf 16845856947) (lf 6442811432) (lf 16845856947) (lf 16845856947)) (node (lf 15906676901) (lf 882810539452432392) (lf 15906676901) (lf 15906676901)) (node (lf 3187075) (lf 6567779557548658819084) (lf 3187075) (lf 3187075))) (node (node (lf 221199) (lf 79170474672144) (lf 8707908145663846449220) (lf 221199)) (node (lf 4765294601) (lf 7516979240) (lf 4765294601) (lf 4765294601)) (node (lf 68726792233005) (lf 882810541465698342) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408175) (lf 6272631656766815633428) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1122313) (lf 3211625) (lf 8707610890496253411364) (lf 1122313)) (node (lf 32438747504683) (lf 95663149137944) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605092909203) (lf 102262098051124) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880247) (lf 5460866824533992112136) (lf 16577880247) (lf 16577880247))) (node (node (lf 7600842263877932630150) (lf 981891931620196380) (lf 9002920926362240368678) (lf 7600842263877932630150)) (node (lf 93696104730989123407855638) (lf 918820090991149084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 963875880890449984) (lf 778327) (lf 778327)) (node (lf 141304224719069) (lf 7453313342881852227592) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330428900450345598996) (lf 918841539252813888) (lf 9003074055346641010738) (lf 10330428900450345598996)) (node (lf 16913006748) (lf 105557411659816) (lf 16913006748) (lf 16913006748)) (node (lf 15638257831) (lf 1098953083654496264) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 972870987395973132) (lf 3293453) (lf 3293453))) (node (node (lf 1564823) (lf 927820693310439440) (lf 8560235117180634153034) (lf 1564823)) (node (lf 120410282221707) (lf 5637570604) (lf 120410282221707) (lf 120410282221707)) (node (lf 7584210991) (lf 882803389875388466) (lf 7584210991) (lf 7584210991)) (node (lf 3473723) (lf 9002758786880050085908) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 90119) (lf 3408193) (lf 9002776801278559600660) (lf 90119)) (node (lf 2214830105) (lf 1116971880478572560) (lf 1098997069891141706) (lf 2214830105)) (node (lf 8634004080183119200394) (lf 864791188308672556) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911023) (lf 1062947375842844722) (lf 16040911023) (lf 16040911023))) (node (node (lf 2751602697) (lf 3375473) (lf 7305676355290286866468) (lf 2751602697)) (node (lf 837765199679471754) (lf 100059182432280) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8929206034056095482002) (lf 105558753935412) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2039929) (lf 7231754255613330292744) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784716) (lf 95668450738216) (lf 1062970469479448614) (lf 1224996691971784716)) (node (lf 101717107859607) (lf 85765396987932) (lf 101717107859607) (lf 101717107859607)) (node (lf 193522637217886) (lf 1135012667535917120) (lf 193522637217886) (lf 193522637217886)) (node (lf 139104664527069) (lf 8707691939896383438856) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3959660571) (lf 105564055797824) (lf 990899682509619256) (lf 3959660571)) (node (lf 1581247) (lf 6442876968) (lf 1581247) (lf 1581247)) (node (lf 15503777959) (lf 747674510333100044) (lf 15503777959) (lf 15503777959)) (node (lf 3457297) (lf 6789203536828359393292) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597587) (lf 3539273) (lf 990893083023835156) (lf 1597587)) (node (lf 417827) (lf 85765396856856) (lf 9003074072938827055186) (lf 417827)) (node (lf 121509793849485) (lf 981896874993221676) (lf 121509793849485) (lf 121509793849485)) (node (lf 8255332435) (lf 1044942878508122180) (lf 8255332435) (lf 8255332435))) (node (node (lf 13624254603) (lf 3187075) (lf 990893084097576996) (lf 13624254603)) (node (lf 11745452199) (lf 1116992771199516696) (lf 11745452199) (lf 11745452199)) (node (lf 118211661586583) (lf 7516880948) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283609) (lf 7453151213295266594824) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1204243) (lf 95668450738220) (lf 8560181056392919564330) (lf 1204243)) (node (lf 35737953558569) (lf 7527136358968959959068) (lf 35737953558569) (lf 35737953558569)) (node (lf 1925351) (lf 963883576398102606) (lf 1925351) (lf 1925351)) (node (lf 2105595) (lf 8707809033486695284744) (lf 2105595) (lf 2105595))) (node (node (lf 10477894764999764770828) (lf 1135024766928781398) (lf 9002956965054864048184) (lf 10477894764999764770828)) (node (lf 1614019) (lf 1116994970222805032) (lf 1614019) (lf 1614019)) (node (lf 16644907238) (lf 891794096455729172) (lf 16644907238) (lf 16644907238)) (node (lf 3522845) (lf 990899679556829196) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221568645) (lf 3162451) (lf 9002902902068126203924) (lf 13221568645)) (node (lf 1368103) (lf 112155286634520) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 819750793317351470) (lf 16040714443) (lf 16040714443)) (node (lf 66528305913909) (lf 945866978798223434) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 81000834017446539126980612) (lf 878301992559493136) (lf 8560199067492894195748) (lf 81000834017446539126980612)) (node (lf 12886327440) (lf 112157702848536) (lf 12886327440) (lf 12886327440)) (node (lf 12765696389844702937114) (lf 864791190456238134) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 8389615707) (lf 8707601867903835865096) (lf 8389615707) (lf 8389615707))) (node (node (lf 46731190542357) (lf 95668451049518) (lf 7305793456577180106802) (lf 46731190542357)) (node (lf 136902151184567) (lf 1116978477548830748) (lf 136902151184567) (lf 136902151184567)) (node (lf 7315693637) (lf 1117012562409160794) (lf 7315693637) (lf 7315693637)) (node (lf 8658067521) (lf 6789068428839538032652) (lf 8658067521) (lf 8658067521))) (node (node (lf 14832378013) (lf 1134986279256260624) (lf 8560199085085080240196) (lf 14832378013)) (node (lf 6912860231) (lf 117653516222504) (lf 6912860231) (lf 6912860231)) (node (lf 15772246187) (lf 909817291058266148) (lf 15772246187) (lf 15772246187)) (node (lf 3326247) (lf 9002956940865608237068) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 1062970468271489044) (lf 4765048839)) (node (lf 57728185999399) (lf 5637505048) (lf 57728185999399) (lf 57728185999399)) (node (lf 63227757764691) (lf 1116988373153480750) (lf 63227757764691) (lf 63227757764691)) (node (lf 2023543) (lf 127558315868264) (lf 2023543) (lf 2023543))) (node (node (lf 5301739535) (lf 13086916632) (lf 7231925408891845099558) (lf 5301739535)) (node (lf 29140480991253) (lf 7516979224) (lf 29140480991253) (lf 29140480991253)) (node (lf 139103053766861) (lf 918839884616663104) (lf 139103053766861) (lf 139103053766861)) (node (lf 1711438235534573684) (lf 7231925392399170682888) (lf 1711438235534573684) (lf 1711438235534573684))) (node (node (lf 12282159251) (lf 13087146036) (lf 9002920932959310135346) (lf 12282159251)) (node (lf 138001260109995) (lf 819750793317302312) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892455) (lf 945830694914506760) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 990882087370522636) (lf 3285391) (lf 3285391))) (node (node (lf 516111) (lf 819734300642869264) (lf 972892981521170502) (lf 516111)) (node (lf 1663051) (lf 1135043453861691432) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623227781164) (lf 120957419905062) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3277107) (lf 7453223277486374420500) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1106053) (lf 3522881) (lf 7453286327881157722132) (lf 1106053)) (node (lf 2214797329) (lf 918813494458548240) (lf 8707908148962381332554) (lf 2214797329)) (node (lf 59928551710789) (lf 864793387331960876) (lf 59928551710789) (lf 59928551710789)) (node (lf 70926084186217) (lf 118760075100216) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 79174032212100) (lf 3482023) (lf 9002776810074652622884) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 5637570584) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135043605) (lf 1116998268757737524) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259515496) (lf 972854494452875272) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9731956877) (lf 107214597963816) (lf 7231925411090868355114) (lf 9731956877)) (node (lf 135801968418967) (lf 85769423519772) (lf 135801968418967) (lf 135801968418967)) (node (lf 1585337444088922144) (lf 8043708269816829296716) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9445872513900345131228) (lf 8707745983091911983112) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10537361547) (lf 1116999922857476160) (lf 972886383511781432) (lf 10537361547)) (node (lf 1581121) (lf 864791188308672552) (lf 1581121) (lf 1581121)) (node (lf 7584161895) (lf 945832893937762316) (lf 7584161895) (lf 7584161895)) (node (lf 3277077) (lf 8707664920497642422284) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3260747) (lf 7305793440084505690132) (lf 1409359877)) (node (lf 1466531) (lf 927827290380009496) (lf 1062977069904658536) (lf 1466531)) (node (lf 13758931085) (lf 113256140750892) (lf 13758931085) (lf 13758931085)) (node (lf 16443662547) (lf 909835982755938374) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624369291) (lf 3416479) (lf 7305793448880598712356) (lf 13624369291)) (node (lf 16040452263) (lf 963872580610506776) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061571222) (lf 1135026961187029044) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641107641) (lf 8707529810309797806088) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10134659219) (lf 107215269134380) (lf 1044953872215113770) (lf 10134659219)) (node (lf 66524279136297) (lf 9150449837458353291292) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990891) (lf 1135020364117311566) (lf 1990891) (lf 1990891)) (node (lf 2056439) (lf 1062968268442927112) (lf 2056439) (lf 2056439))) (node (node (lf 1279039888305586188) (lf 702640708586242064) (lf 1098997068683182136) (lf 1279039888305586188)) (node (lf 1613893) (lf 105559559241768) (lf 1613893) (lf 1613893)) (node (lf 8255283307) (lf 945837291984273428) (lf 8255283307) (lf 8255283307)) (node (lf 3490079) (lf 972886380558991372) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3293523) (lf 8707773011286746021908) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 119852807553048) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714383) (lf 1116988373152989230) (lf 16040714383) (lf 16040714383)) (node (lf 112434676557187077582258228) (lf 1062960569982378058) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 112710479093899) (lf 107212852920344) (lf 9002956954059747770404) (lf 112710479093899)) (node (lf 92487031301390908245950482) (lf 113256140750872) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 138003542139083) (lf 9150503894947532996662) (lf 138003542139083) (lf 138003542139083)) (node (lf 16980599019) (lf 990883186613731336) (lf 16980599019) (lf 16980599019))) (node (node (lf 83418980840614172431630340) (lf 981880387217866798) (lf 990899682106966066) (lf 83418980840614172431630340)) (node (lf 16644571321) (lf 100059182366760) (lf 16644571321) (lf 16644571321)) (node (lf 6778560549) (lf 1135043453861691504) (lf 6778560549) (lf 6778560549)) (node (lf 8657969249) (lf 972858892767887372) (lf 8657969249) (lf 8657969249))) (node (node (lf 14832345229) (lf 702640712344371216) (lf 120960776175684) (lf 14832345229)) (node (lf 127008023109831) (lf 136347495596072) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722712141) (lf 1044925280483532836) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162411) (lf 1044956069225103372) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 9003074038853966594068) (lf 13355786375)) (node (lf 57727112224777) (lf 136347495268376) (lf 57727112224777) (lf 57727112224777)) (node (lf 102158438020456222141603906) (lf 100061195714612) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 129757136912479) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745239183) (lf 138551552344088) (lf 8707691956389057855526) (lf 11745239183)) (node (lf 64325255864357) (lf 138546787516440) (lf 64325255864357) (lf 64325255864357)) (node (lf 138553297944780) (lf 927847082797678656) (lf 138553297944780) (lf 138553297944780)) (node (lf 139105067245805) (lf 972875385174114312) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429905047) (lf 107214598209590) (lf 1044953872751984690) (lf 14429905047)) (node (lf 16980123835) (lf 95663149137960) (lf 16980123835) (lf 16980123835)) (node (lf 7047274535) (lf 120955406376968) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 6272640659568023879692) (lf 3350935) (lf 3350935))) (node (node (lf 1319063) (lf 79172353753104) (lf 1098997069622706246) (lf 1319063)) (node (lf 99739700883462732043010058) (lf 927837185984806956) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 138554371817700) (lf 1062940778773078054) (lf 138554371817700) (lf 138554371817700)) (node (lf 3408183) (lf 8707601874500905631764) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 8560090972305744085012) (lf 1597573)) (node (lf 6509830161) (lf 1134986279256752144) (lf 1044953874899468370) (lf 6509830161)) (node (lf 1495254455082893380) (lf 105558753935404) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1657395039200723052) (lf 1098979471933562936) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9664798852) (lf 3277173) (lf 7453286336677250744356) (lf 9664798852)) (node (lf 59926403915789) (lf 136347495333912) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248573974) (lf 112157702848564) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13872528070710125199416) (lf 9002641686692668473352) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 9731940489) (lf 119859854393384) (lf 972878685990748202) (lf 9731940489)) (node (lf 9076653869361651925142) (lf 927827290380206108) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942183) (lf 8043744298613848326220) (lf 942183) (lf 942183)) (node (lf 1056863) (lf 8707754990291166740488) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 112156629106723) (lf 9002902921859335503928) (lf 14698111123)) (node (lf 1441222253865320480) (lf 100062001020968) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66528037642281) (lf 1044912086343999500) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424537) (lf 7453313345080875483148) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 8560172037099036901396) (lf 2483134469)) (node (lf 88253503491431971867082756) (lf 85769423388696) (lf 1099005867192123496) (lf 88253503491431971867082756)) (node (lf 130306960629957) (lf 138546787287084) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846315731) (lf 120959568175174) (lf 16846315731) (lf 16846315731))) (node (node (lf 24740152582155) (lf 3539325) (lf 8707745998485074772004) (lf 24740152582155)) (node (lf 131403384971407) (lf 927847081589604376) (lf 131403384971407) (lf 131403384971407)) (node (lf 1777878) (lf 136347495825460) (lf 1777878) (lf 1777878)) (node (lf 136904835801273) (lf 6567779555349635563528) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013723795) (lf 13087146028) (lf 8707908131370195288106) (lf 12013723795)) (node (lf 66524816023605) (lf 927827291588378652) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990819) (lf 7516979284) (lf 1990819) (lf 1990819)) (node (lf 2023615) (lf 1098999264485212168) (lf 2023615) (lf 2023615))) (node (node (lf 10537361549) (lf 819734300642705424) (lf 8707908139066776682552) (lf 10537361549)) (node (lf 125907840311429) (lf 112155823800360) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040960235) (lf 1044916484390510612) (lf 16040960235) (lf 16040960235)) (node (lf 3227941) (lf 9002902897670079692812) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3424599) (lf 8560235087493820203028) (lf 1105927)) (node (lf 1035927981531652258) (lf 138546786926616) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1687756) (lf 9150512897748741242926) (lf 1687756) (lf 1687756)) (node (lf 139104933028083) (lf 118761349439570) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 702640716170477700) (lf 95668450738200) (lf 1098997067341004836) (lf 702640716170477700)) (node (lf 837769598262853778) (lf 6443139096) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120410684874907) (lf 1116992771199991862) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 6789167505832317108232) (lf 16846250203) (lf 16846250203))) (node (node (lf 10470203538) (lf 1135002774548742190) (lf 7748524321546269409330) (lf 10470203538)) (node (lf 11585104751532957843482) (lf 113254932512808) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15638241445) (lf 747672311309844488) (lf 15638241445) (lf 15638241445)) (node (lf 17249050817) (lf 9002677717688710758412) (lf 17249050817) (lf 17249050817))) (node (node (lf 270351) (lf 819734300642836496) (lf 1044956072983199812) (lf 270351)) (node (lf 1035941177349128326) (lf 1117010363385823272) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 68727060930637) (lf 860280998456541222) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457325) (lf 9003056020057410568204) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355901063) (lf 3260771) (lf 972868789983297572) (lf 13355901063)) (node (lf 10920940896786378440712) (lf 837765192095219736) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 102158438020456222074355730) (lf 864793387331960884) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16712130775) (lf 1099008064269221996) (lf 16712130775) (lf 16712130775))) (node (node (lf 11745222791) (lf 878307490923020316) (lf 972886382303821862) (lf 11745222791)) (node (lf 31339772796967) (lf 819740897712603164) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553297830044) (lf 105560633147456) (lf 138553297830044) (lf 138553297830044)) (node (lf 16980599021) (lf 9002812823478508863496) (lf 16980599021) (lf 16980599021))) (node (node (lf 31338296188937) (lf 878307492936286266) (lf 1098999267303784498) (lf 31338296188937)) (node (lf 16913006778) (lf 1135002771930857512) (lf 16913006778) (lf 16913006778)) (node (lf 16040927463) (lf 1044909887320743944) (lf 16040927463) (lf 16040927463)) (node (lf 3178765) (lf 6789167508031340363788) (lf 3178765) (lf 3178765))) (node (node (lf 1564827) (lf 837748699420852240) (lf 9003056051943247773766) (lf 1564827)) (node (lf 120410416455883) (lf 105557411659820) (lf 120410416455883) (lf 120410416455883)) (node (lf 138554371768524) (lf 120957688340522) (lf 138554371768524) (lf 138554371768524)) (node (lf 3359035) (lf 7748380189865518874644) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 7305739396888977145876) (lf 1597575)) (node (lf 12953329809) (lf 1134986279256850448) (lf 1062970472432238674) (lf 12953329809)) (node (lf 15906480331) (lf 1116998268757737516) (lf 15906480331) (lf 15906480331)) (node (lf 7852679251) (lf 945863680263340100) (lf 7852679251) (lf 7852679251))) (node (node (lf 5033271307) (lf 3375481) (lf 9002812838871671652388) (lf 5033271307)) (node (lf 1433647) (lf 927841584031383576) (lf 1433647) (lf 1433647)) (node (lf 135804250415303) (lf 113257214492724) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456473) (lf 6567707497755597504520) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1187981) (lf 7516741672) (lf 9002839863767970807850) (lf 1187981)) (node (lf 35737953558581) (lf 85769423585308) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925349) (lf 1117004865827766348) (lf 1925349) (lf 1925349)) (node (lf 974959) (lf 8707773004689676255240) (lf 974959) (lf 974959))) (node (node (lf 1286173) (lf 113260637192270) (lf 9002920936257845018680) (lf 1286173)) (node (lf 565315) (lf 918836583665713192) (lf 565315) (lf 565315)) (node (lf 136355080093924) (lf 860278798225293332) (lf 136355080093924) (lf 136355080093924)) (node (lf 3391773) (lf 8707691942095406694412) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630814725) (lf 3408207) (lf 972886381095862292) (lf 4630814725)) (node (lf 11074289796) (lf 3489988632) (lf 11074289796) (lf 11074289796)) (node (lf 1695823) (lf 136347495694380) (lf 1695823) (lf 1695823)) (node (lf 68727329415221) (lf 1062958370959122502) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 42334217707533) (lf 3506559) (lf 990900780679086116) (lf 42334217707533)) (node (lf 12886327440) (lf 1116998268757737496) (lf 12886327440) (lf 12886327440)) (node (lf 2031833) (lf 7527136373262611120182) (lf 2031833) (lf 2031833)) (node (lf 9187586568371679461560) (lf 7453223270889304653832) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 14161436819) (lf 878301994572759086) (lf 972878686527619122) (lf 14161436819)) (node (lf 35737953443865) (lf 1134992876326518812) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852597349) (lf 117655261151318) (lf 7852597349) (lf 7852597349)) (node (lf 2105473) (lf 6051198665889813790732) (lf 2105473) (lf 2105473))) (node (node (lf 10805813397) (lf 981863889643962384) (lf 8707755023276515573828) (lf 10805813397)) (node (lf 125357547602052) (lf 1135019264605519912) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040943819) (lf 860278799299035172) (lf 16040943819) (lf 16040943819)) (node (lf 3162407) (lf 9002920912068589207564) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 1044953870738718740) (lf 4764803079)) (node (lf 31338833174565) (lf 102258474057752) (lf 31338833174565) (lf 31338833174565)) (node (lf 1687696) (lf 963865984212058158) (lf 1687696) (lf 1687696)) (node (lf 138555110105330) (lf 14765719647) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 918820095354028164) (lf 112161125400600) (lf 8707908128071660404772) (lf 918820095354028164)) (node (lf 8929061901273685835922) (lf 117654187327512) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 963872581281824826) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727732084845) (lf 8560054936911655288840) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1237015) (lf 117660831105076) (lf 9002902918560800620594) (lf 1237015)) (node (lf 12550758555) (lf 7516553256) (lf 12550758555) (lf 12550758555)) (node (lf 16443547845) (lf 882780300131205128) (lf 16443547845) (lf 16443547845)) (node (lf 3195139) (lf 6789140486433576091660) (lf 3195139) (lf 3195139))) (node (node (lf 778267) (lf 79171279978512) (lf 9003056050843736145988) (lf 778267)) (node (lf 7047012361) (lf 136347495694376) (lf 7047012361) (lf 7047012361)) (node (lf 110016824881924623630630956) (lf 882796792805621798) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3440943) (lf 6567779561946705330196) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1140924423) (lf 3178861) (lf 9002758795676143108132) (lf 1140924423)) (node (lf 90068884478223274941366282) (lf 963865983540641816) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1089990970954113218) (lf 1116994970222805044) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577781975) (lf 6051162634893771505672) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187857) (lf 85768349704220) (lf 8707809049979369701414) (lf 1187857)) (node (lf 93696104730989123407757334) (lf 85767544438812) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 9150548936441364922432) (lf 778319) (lf 778319)) (node (lf 17249050869) (lf 7748461248061741924360) (lf 17249050869) (lf 17249050869))) (node (node (lf 10330428896601853558792) (lf 927848738507571264) (lf 7305793459875714990136) (lf 10330428896601853558792)) (node (lf 532543) (lf 112155286732840) (lf 532543) (lf 532543)) (node (lf 16040911047) (lf 666609717040283660) (lf 16040911047) (lf 16040911047)) (node (lf 3326221) (lf 990885385905455116) (lf 3326221) (lf 3326221))) (node (node (lf 1826967) (lf 79170474770448) (lf 9002956974950468698186) (lf 1826967)) (node (lf 129207314800843) (lf 6442876972) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449731119) (lf 1004410480989077554) (lf 7449731119) (lf 7449731119)) (node (lf 3506491) (lf 6567806583544469602324) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 155659) (lf 3440961) (lf 6789203541226405904404) (lf 155659)) (node (lf 2214830097) (lf 1134986279256490000) (lf 1044956073385853002) (lf 2214830097)) (node (lf 8634058123378647646346) (lf 100061195714604) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040714415) (lf 1098983324385181746) (lf 16040714415) (lf 16040714415))) (node (node (lf 2751668233) (lf 3408241) (lf 972870989006585892) (lf 2751668233)) (node (lf 1053944579064422562) (lf 105557411659800) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327135158341) (lf 981890277923356724) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393833) (lf 7305541231908302716936) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1224996691971784712) (lf 10939170856) (lf 8707908129171172032550) (lf 1224996691971784712)) (node (lf 135802102669479) (lf 918820090991181852) (lf 135802102669479) (lf 135802102669479)) (node (lf 193520556818464) (lf 1116998268758130752) (lf 193520556818464) (lf 193520556818464)) (node (lf 16980549869) (lf 9002839845076273135624) (lf 16980549869) (lf 16980549869))) (node (node (lf 6107144219) (lf 107215269396544) (lf 8560172056890246201400) (lf 6107144219)) (node (lf 1564859) (lf 7516618792) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 882782499154460684) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490065) (lf 972875385442549772) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7158066364012550996100) (lf 3162443) (lf 8560117993903508357140) (lf 7158066364012550996100)) (node (lf 1351843) (lf 819740897712504856) (lf 127558114541672) (lf 1351843)) (node (lf 130305886871693) (lf 112156629106732) (lf 130305886871693) (lf 130305886871693)) (node (lf 7718199347) (lf 1044942872669577284) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 3219847) (lf 8560118002699601379364) (lf 11476787339)) (node (lf 11745452175) (lf 918836583665713176) (lf 11745452175) (lf 11745452175)) (node (lf 135804116066455) (lf 136347495596084) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956283577) (lf 972858892499451912) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3422724115) (lf 107214061027372) (lf 8707755008982864412714) (lf 3422724115)) (node (lf 35737953558553) (lf 864776895999770652) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990887) (lf 981897974907617358) (lf 1990887) (lf 1990887)) (node (lf 2105591) (lf 9002956938666584981512) (lf 2105591) (lf 2105591))) (node (node (lf 1279039888305635348) (lf 119853210615843) (lf 120960776077368) (lf 1279039888305635348)) (node (lf 1630403) (lf 918839882200645672) (lf 1630403) (lf 1630403)) (node (lf 16644907236) (lf 909832138022010900) (lf 16644907236) (lf 16644907236)) (node (lf 3359007) (lf 8560172032700990390284) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3195219) (lf 972888580119150612) (lf 10000375941)) (node (lf 30239724216359) (lf 113254932480024) (lf 30239724216359) (lf 30239724216359)) (node (lf 13893197967) (lf 918829986595897390) (lf 13893197967) (lf 13893197967)) (node (lf 68727329169461) (lf 118760812568650) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81000834017453136196747268) (lf 107212048072720) (lf 9002920925262728740900) (lf 81000834017453136196747268)) (node (lf 1573008) (lf 1117004865827602456) (lf 1573008) (lf 1573008)) (node (lf 121510733439179) (lf 864791191529979958) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 9002749773083725561864) (lf 8389615675) (lf 8389615675))) (node (node (lf 46732801155093) (lf 107214061338670) (lf 7453367409167124955186) (lf 46732801155093)) (node (lf 12886417590) (lf 1134992876326748188) (lf 12886417590) (lf 12886417590)) (node (lf 7315693605) (lf 1135026961187078234) (lf 7315693605) (lf 7315693605)) (node (lf 8658034801) (lf 7231790286609372577804) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537312397) (lf 702640709391581200) (lf 972892981386952772) (lf 10537312397)) (node (lf 6912925767) (lf 119852807913512) (lf 6912925767) (lf 6912925767)) (node (lf 9224444023324234301610) (lf 945846088077295652) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375401) (lf 120960775716876) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 1098999265290518548) (lf 9597689991)) (node (lf 57727112241161) (lf 117653515894808) (lf 57727112241161) (lf 57727112241161)) (node (lf 63228026200147) (lf 1135002771931398190) (lf 63228026200147) (lf 63228026200147)) (node (lf 8121147507) (lf 129756868477023) (lf 8121147507) (lf 8121147507))) (node (node (lf 3154239499) (lf 119859854393368) (lf 9002812839971183280166) (lf 3154239499)) (node (lf 64324987412517) (lf 136347495694360) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733389981) (lf 9150503900445091135552) (lf 121510733389981) (lf 121510733389981)) (node (lf 1711438235534573676) (lf 7305712368694143107080) (lf 1711438235534573676) (lf 1711438235534573676))) (node (node (lf 14429642899) (lf 138551552344116) (lf 8560235103986494619698) (lf 14429642899)) (node (lf 138001260109979) (lf 837765192095219752) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449944167) (lf 118756383121416) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 8560027917512914272268) (lf 3293443) (lf 3293443))) (node (node (lf 778255) (lf 918813493921415184) (lf 990907380030652486) (lf 778255)) (node (lf 50033081294923) (lf 95661001654316) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104127639757) (lf 1044940128051331110) (lf 139104127639757) (lf 139104127639757)) (node (lf 3309875) (lf 972867689397911572) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 7748434233061047418900) (lf 1138821)) (node (lf 4362346521) (lf 918813495263854608) (lf 9003056054142271029322) (lf 4362346521)) (node (lf 42336231399437) (lf 918836583665713196) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132323242088) (lf 122610043519032) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 79174032212100) (lf 3506545) (lf 6789203550022498926628) (lf 79174032212100)) (node (lf 24741897609229) (lf 117653515960344) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531287650685304852) (lf 1135012667535654964) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 13872528070710259515448) (lf 990868892962357256) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 9731956877) (lf 105564055535656) (lf 990889785965297706) (lf 9731956877)) (node (lf 135801968320663) (lf 837755296490618908) (lf 135801968320663) (lf 135801968320663)) (node (lf 876645) (lf 927853679867445324) (lf 876645) (lf 876645)) (node (lf 1056891) (lf 9002893888271801679880) (lf 1056891) (lf 1056891))) (node (node (lf 12550643867) (lf 1135014321366990912) (lf 990900782021263416) (lf 12550643867)) (node (lf 1441187619047669792) (lf 918834384642424872) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 8121032807) (lf 118756651819020) (lf 8121032807) (lf 8121032807)) (node (lf 3293461) (lf 9002812825677532119052) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2483101701) (lf 3293515) (lf 7453367392674450538516) (lf 2483101701)) (node (lf 1351717) (lf 85767544340504) (lf 1099005866923688040) (lf 1351717)) (node (lf 15906611405) (lf 6443139116) (lf 15906611405) (lf 15906611405)) (node (lf 16443662515) (lf 945864779774967878) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 3441021) (lf 972885282657959972) (lf 13624500363)) (node (lf 16040452239) (lf 102261024309272) (lf 16040452239) (lf 16040452239)) (node (lf 9076798002144061472918) (lf 7516979252) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956185305) (lf 9002677715489687502856) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10403094675) (lf 10939531308) (lf 1062968270724628522) (lf 10403094675)) (node (lf 66524279136281) (lf 918820091528314908) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925315) (lf 1117005965339525198) (lf 1925315) (lf 1925315)) (node (lf 2056431) (lf 1098997065461956616) (lf 2056431) (lf 2056431))) (node (node (lf 86322065875085) (lf 79167521751056) (lf 1044956072177893432) (lf 86322065875085)) (node (lf 5704884293) (lf 105560632983592) (lf 5704884293) (lf 5704884293)) (node (lf 7315742795) (lf 118757188689940) (lf 7315742795) (lf 7315742795)) (node (lf 3522847) (lf 990900779068473356) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3342675) (lf 9002920916466635718676) (lf 13221666949)) (node (lf 100617059360903) (lf 6442778648) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 1135002771930906670) (lf 131405532717255) (lf 131405532717255)) (node (lf 112434528969722038816768052) (lf 1098989372571549770) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 86321394720901) (lf 10939072536) (lf 120960775913508) (lf 86321394720901)) (node (lf 92487031319405306755432466) (lf 113257214492696) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 121510733373595) (lf 927841585239539766) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599003) (lf 8560036922513145774088) (lf 16980599003) (lf 16980599003))) (node (node (lf 83418980840616371454885892) (lf 95668451147822) (lf 8560172053591711318066) (lf 83418980840616371454885892)) (node (lf 1531963) (lf 102258474057768) (lf 1531963) (lf 1531963)) (node (lf 15906709733) (lf 630578720997998600) (lf 15906709733) (lf 15906709733)) (node (lf 8657969217) (lf 990873291277369356) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117288054694580748428) (lf 702640713149677584) (lf 1044953873959944260) (lf 8117288054694580748428)) (node (lf 118211393151111) (lf 138546787287080) (lf 118211393151111) (lf 118211393151111)) (node (lf 62129722712109) (lf 1062939679261188132) (lf 62129722712109) (lf 62129722712109)) (node (lf 3309867) (lf 1062970467734618124) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 6272640672762163413028) (lf 11208351879)) (node (lf 57728185999369) (lf 138546786959384) (lf 57728185999369) (lf 57728185999369)) (node (lf 102157552558725185994768402) (lf 100062001020980) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7986667575) (lf 134155183489119) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892722831) (lf 783715955829489692) (lf 9002839861568947552294) (lf 13892722831)) (node (lf 64325255864341) (lf 85764860084252) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510666272924) (lf 927847083871420480) (lf 121510666272924) (lf 121510666272924)) (node (lf 139105067245789) (lf 990889783683596296) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 963870385950048390) (lf 100066497658934) (lf 1062968271261499442) (lf 963870385950048390)) (node (lf 16980074653) (lf 95663954444328) (lf 16980074653) (lf 16980074653)) (node (lf 7449927751) (lf 120959097962504) (lf 7449927751) (lf 7449927751)) (node (lf 3178761) (lf 6789149493632830849036) (lf 3178761) (lf 3178761))) (node (node (lf 1319055) (lf 1116971880478507024) (lf 1062970471626932294) (lf 1319055)) (node (lf 99740291179273090748661770) (lf 95663954444332) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130307833233612) (lf 1098983323579875366) (lf 130307833233612) (lf 130307833233612)) (node (lf 3424567) (lf 9002749779680795328532) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 8707664924895688933396) (lf 1138823)) (node (lf 6510092321) (lf 963849491537641488) (lf 1062968273408983122) (lf 6510092321)) (node (lf 1495254455082844172) (lf 981890277923356716) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 1657395039200723048) (lf 891820491177246788) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1138699) (lf 3309941) (lf 990889785562644516) (lf 1138699)) (node (lf 1351139264859291684) (lf 138546787024920) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 119311441748167) (lf 1117004865827602484) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554793) (lf 6051198663690790535176) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731940489) (lf 10939531304) (lf 990893084500230186) (lf 9731940489)) (node (lf 9076653869361651826838) (lf 85767544537116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 942187) (lf 963882476886474828) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 9002902895471056437256) (lf 1007735) (lf 1007735))) (node (node (lf 14698111115) (lf 112161125564492) (lf 972888582535069752) (lf 14698111115)) (node (lf 1581241) (lf 100063074762792) (lf 1581241) (lf 1581241)) (node (lf 7584161833) (lf 1062926485121916940) (lf 7584161833) (lf 7584161833)) (node (lf 3473689) (lf 972878683977482252) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 8707745989688981749780) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 1116978477548142616) (lf 1099008066215379052) (lf 88255274378863047984037892)) (node (lf 121509793800333) (lf 117654187327532) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846315699) (lf 120959567388742) (lf 16846315699) (lf 16846315699))) (node (node (lf 42333143932939) (lf 3359103) (lf 9002893903664964468772) (lf 42333143932939)) (node (lf 131403384938639) (lf 105558753935384) (lf 131403384938639) (lf 131403384938639)) (node (lf 16644776150) (lf 138546787516468) (lf 16644776150) (lf 16644776150)) (node (lf 9445854497302812360920) (lf 6789140484234552836104) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 14161207443) (lf 95668450787374) (lf 9003056036550084984874) (lf 14161207443)) (node (lf 31339638497305) (lf 963856087936303132) (lf 31339638497305) (lf 31339638497305)) (node (lf 8929278100447367282850) (lf 138546787385428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1958111) (lf 8707908112678497615880) (lf 1958111) (lf 1958111))) (node (node (lf 121506572230797) (lf 864770297587499024) (lf 9003056044246666379320) (lf 121506572230797)) (node (lf 125358017388738) (lf 112156629106728) (lf 125358017388738) (lf 125358017388738)) (node (lf 16846266603) (lf 1044957719029415956) (lf 16846266603) (lf 16846266603)) (node (lf 3260709) (lf 972888579582279692) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006706695) (lf 3539287) (lf 8707809040083765051412) (lf 1006706695)) (node (lf 1035923583015338118) (lf 95660598984728) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13826097296) (lf 95663954755630) (lf 13826097296) (lf 13826097296)) (node (lf 139104933028069) (lf 120960372695122) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7526974222789667537028) (lf 107214061027352) (lf 1044956070835716132) (lf 7526974222789667537028)) (node (lf 1089973376620322978) (lf 7516880920) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 138003407855771) (lf 918836585008037946) (lf 138003407855771) (lf 138003407855771)) (node (lf 16846119099) (lf 7231889363602151653384) (lf 16846119099) (lf 16846119099))) (node (node (lf 10000416900) (lf 107214597963828) (lf 972886383109128242) (lf 10000416900)) (node (lf 12550824107) (lf 5637505064) (lf 12550824107) (lf 12550824107)) (node (lf 16443613413) (lf 765686709819359240) (lf 16443613413) (lf 16443613413)) (node (lf 17249018049) (lf 6125057699778824273932) (lf 17249018049) (lf 17249018049))) (node (node (lf 778273) (lf 864770297587630096) (lf 1062970471492714564) (lf 778273)) (node (lf 1035945575395639430) (lf 119853210615848) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930605) (lf 860285396503117862) (lf 68727060930605) (lf 68727060930605)) (node (lf 3522861) (lf 9003074034455920082956) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13356032135) (lf 3309923) (lf 990883188492779556) (lf 13356032135)) (node (lf 10920940896786378424328) (lf 918829986595848216) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 133605361377491) (lf 102260219002932) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130743) (lf 1099008059235991647) (lf 16712130743) (lf 16712130743))) (node (node (lf 13892706439) (lf 107212853379100) (lf 9002902911963730853926) (lf 13892706439)) (node (lf 65424633258023) (lf 837755296490520604) (lf 65424633258023) (lf 65424633258023)) (node (lf 794719) (lf 1116998268757901376) (lf 794719) (lf 794719)) (node (lf 16980599005) (lf 7231952413996934955016) (lf 16980599005) (lf 16980599005))) (node (node (lf 84626873552489231146975240) (lf 102265520914490) (lf 8707908135768241799218) (lf 84626873552489231146975240)) (node (lf 138551351525532) (lf 100059182432296) (lf 138551351525532) (lf 138551351525532)) (node (lf 16577798375) (lf 1062924286098661384) (lf 16577798375) (lf 16577798375)) (node (lf 3195149) (lf 7231889365801174908940) (lf 3195149) (lf 3195149))) (node (node (lf 1826971) (lf 864770297587728400) (lf 9003074066341757288518) (lf 1826971)) (node (lf 129206509478091) (lf 112155286732844) (lf 129206509478091) (lf 129206509478091)) (node (lf 1957999) (lf 1044928579018416170) (lf 1957999) (lf 1957999)) (node (lf 3391803) (lf 8560036929110215540756) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204363) (lf 3227975) (lf 7453313349478921994260) (lf 1204363)) (node (lf 303139) (lf 85764591550488) (lf 1098999269451268178) (lf 303139)) (node (lf 13758980237) (lf 1135012667535654956) (lf 13758980237) (lf 13758980237)) (node (lf 7852679219) (lf 118760409915460) (lf 7852679219) (lf 7852679219))) (node (node (lf 2885804043) (lf 3424633) (lf 7231952429390097743908) (lf 2885804043)) (node (lf 11142328850567594852390) (lf 100061195714584) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 119311441649815) (lf 1117005965339246644) (lf 119311441649815) (lf 119311441649815)) (node (lf 136905775456441) (lf 6789068426640514777096) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10805715081) (lf 13087146024) (lf 7305793452179133595690) (lf 10805715081)) (node (lf 31339772813353) (lf 1116978477548339228) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990885) (lf 1135019264605683788) (lf 1990885) (lf 1990885)) (node (lf 974943) (lf 9002920909869565952008) (lf 974943) (lf 974943))) (node (node (lf 15944730714125) (lf 13087014996) (lf 972892980581646392) (lf 15944730714125)) (node (lf 581699) (lf 102260219002920) (lf 581699) (lf 581699)) (node (lf 136355080093924) (lf 765693306889125908) (lf 136355080093924) (lf 136355080093924)) (node (lf 3440925) (lf 9002839847275296391180) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9463472261) (lf 3440975) (lf 990900779605344276) (lf 9463472261)) (node (lf 15302172834) (lf 100059182333976) (lf 15302172834) (lf 15302172834)) (node (lf 12322920488879339945998) (lf 138546787385388) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727597867093) (lf 1098987168514752575) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 42334217805837) (lf 3539327) (lf 8560181053094384680996) (lf 42334217805837)) (node (lf 1573038) (lf 1135012667535654936) (lf 1573038) (lf 1573038)) (node (lf 1794139) (lf 7600923349557583544374) (lf 1794139) (lf 1794139)) (node (lf 9445854497302006923448) (lf 972867688592605192) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1220629) (lf 837765199141748782) (lf 8560118010396182773810) (lf 1220629)) (node (lf 66524816023593) (lf 963856088607408156) (lf 66524816023593) (lf 66524816023593)) (node (lf 7047258181) (lf 1135024762163822678) (lf 7047258181) (lf 7047258181)) (node (lf 8658067577) (lf 6124985642184786214924) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682645) (lf 79171279847440) (lf 9002902928456405270596) (lf 121506840682645)) (node (lf 1026932878448541828) (lf 113256140750888) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943787) (lf 1004396186398179364) (lf 16040943787) (lf 16040943787)) (node (lf 3211559) (lf 990907376138338316) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3539291) (lf 1062968269248233492) (lf 2617368583)) (node (lf 22542605918217) (lf 105557411594264) (lf 22542605918217) (lf 22542605918217)) (node (lf 1671312) (lf 963865985285799982) (lf 1671312) (lf 1671312)) (node (lf 136355885498596) (lf 14967079128) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 918820095555379332) (lf 112163272884248) (lf 9003056033251550101540) (lf 918820095555379332)) (node (lf 31339638579237) (lf 117655261069336) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956933029675162) (lf 1116994970223247418) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889558125) (lf 8707628889501600137224) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 3691192343) (lf 119859854393396) (lf 7748542335944778924082) (lf 3691192343)) (node (lf 16845856939) (lf 136347495268392) (lf 16845856939) (lf 16845856939)) (node (lf 16443547813) (lf 891817738707189768) (lf 16443547813) (lf 16443547813)) (node (lf 3219847) (lf 7231862344203410636812) (lf 3219847) (lf 3219847))) (node (node (lf 188431) (lf 79172353720336) (lf 990902981984075846) (lf 188431)) (node (lf 7046995977) (lf 138546787385384) (lf 7046995977) (lf 7046995977)) (node (lf 110016382146554406048989228) (lf 945847187588923430) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3457327) (lf 6789140490831622602772) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1677795335) (lf 3244397) (lf 6567806592340562624548) (lf 1677795335)) (node (lf 90068884532266470469812234) (lf 95663954444312) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 981902380672499858) (lf 1135009369000722484) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577781943) (lf 6124949611188743929864) (lf 16577781943) (lf 16577781943))) (node (node (lf 9346855575561) (lf 89620667432988) (lf 9002956955159259398182) (lf 9346855575561)) (node (lf 101717107957927) (lf 85768349745180) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827035) (lf 981890279399964736) (lf 1827035) (lf 1827035)) (node (lf 141304224653533) (lf 972878683709046792) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10330428900450345598984) (lf 107215269298240) (lf 7453367412465659838520) (lf 10330428900450345598984)) (node (lf 516155) (lf 113254932578344) (lf 516155) (lf 516155)) (node (lf 16040911015) (lf 1004384090159480844) (lf 16040911015) (lf 16040911015)) (node (lf 3375377) (lf 8560054939110678544396) (lf 3375377) (lf 3375377))) (node (node (lf 1564815) (lf 981863889644191760) (lf 120960776224842) (lf 1564815)) (node (lf 120410416439435) (lf 7516618796) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040943823) (lf 909824987639660594) (lf 16040943823) (lf 16040943823)) (node (lf 3522875) (lf 6789167512429386874900) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286739) (lf 3473729) (lf 7231925398996240449556) (lf 286739)) (node (lf 4362346525) (lf 819734302656217104) (lf 1062970471895367754) (lf 4362346525)) (node (lf 8634058124478159274122) (lf 100062001020972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1076488969238724782) (lf 882806688410271800) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 79790579942186610048679940) (lf 3441009) (lf 990885387516067876) (lf 79790579942186610048679940)) (node (lf 1053937981793255562) (lf 112155286732824) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 46734814781461) (lf 105559559241780) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926621122665) (lf 7453115184498247565320) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1224996691971768328) (lf 13086654504) (lf 9003056034351061729318) (lf 1224996691971768328)) (node (lf 100617327796375) (lf 85767544471580) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585337444088922144) (lf 1135012667536048192) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 16980549853) (lf 972885280778911752) (lf 16980549853) (lf 16980549853))) (node (node (lf 6107389979) (lf 105564055928896) (lf 8707746009480191049784) (lf 6107389979)) (node (lf 1564855) (lf 136347495333928) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 891789698409218060) (lf 1908841) (lf 1908841)) (node (lf 3522833) (lf 990889783952031756) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1089541) (lf 3195211) (lf 8707691946493453205524) (lf 1089541)) (node (lf 1368227) (lf 864776894657298456) (lf 129757137797228) (lf 1368227)) (node (lf 14832738501) (lf 112157702848556) (lf 14832738501) (lf 14832738501)) (node (lf 16577896691) (lf 1062957271447494724) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 3375485) (lf 8707691955289546227748) (lf 13624270987)) (node (lf 16040452267) (lf 927843783054671896) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571270) (lf 138546787287092) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238745) (lf 990873291008933896) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5570207763) (lf 13086654508) (lf 9002902914162754109482) (lf 5570207763)) (node (lf 66524816023607) (lf 864776896805077020) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892547) (lf 113257214640206) (lf 1892547) (lf 1892547)) (node (lf 2105583) (lf 120960775684104) (lf 2105583) (lf 2105583))) (node (node (lf 1279039888305635340) (lf 10939662432) (lf 1044953873154637880) (lf 1279039888305635340)) (node (lf 1663171) (lf 927847081589604392) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 909808494965243924) (lf 1925227) (lf 1925227)) (node (lf 3408159) (lf 8707745985290935238668) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11074117765) (lf 3227987) (lf 990902978628632596) (lf 11074117765)) (node (lf 56628540137479) (lf 5637472280) (lf 56628540137479) (lf 56628540137479)) (node (lf 16040714439) (lf 95663149187118) (lf 16040714439) (lf 16040714439)) (node (lf 112434676557187077582389332) (lf 120959835824202) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 81000834017453136398098436) (lf 963877532305375248) (lf 990907377748951076) (lf 81000834017453136398098436)) (node (lf 1466419) (lf 1135019264605519896) (lf 1466419) (lf 1466419)) (node (lf 138003542139091) (lf 9150449851752004452406) (lf 138003542139091) (lf 138003542139091)) (node (lf 8255135803) (lf 6789149491433807593480) (lf 8255135803) (lf 8255135803))) (node (node (lf 46732801187861) (lf 963865988708352046) (lf 7748515314347014651954) (lf 46732801187861)) (node (lf 136352328261814) (lf 95660598984744) (lf 136352328261814) (lf 136352328261814)) (node (lf 7852564549) (lf 136347495825504) (lf 7852564549) (lf 7852564549)) (node (lf 8658034785) (lf 7305577262904345001996) (lf 8658034785) (lf 8658034785))) (node (node (lf 121506572181645) (lf 702640710196887568) (lf 990907379896434756) (lf 121506572181645)) (node (lf 5839052807) (lf 6443139112) (lf 5839052807) (lf 5839052807)) (node (lf 1941613) (lf 118758262431780) (lf 1941613) (lf 1941613)) (node (lf 3424553) (lf 1044953870201847820) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 8707908119275567382548) (lf 10134560903)) (node (lf 31338833158153) (lf 6442811416) (lf 31338833158153) (lf 31338833158153)) (node (lf 50033483997203) (lf 837769590141796404) (lf 50033483997203) (lf 50033483997203)) (node (lf 8121147495) (lf 127558114336872) (lf 8121147495) (lf 8121147495))) (node (node (lf 3154239495) (lf 10939531288) (lf 972878685722312742) (lf 3154239495)) (node (lf 64324987412501) (lf 138546787385368) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103053766813) (lf 9298077853035035983936) (lf 139103053766813) (lf 139103053766813)) (node (lf 1711436586065756268) (lf 7453286321284087955464) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12282159239) (lf 918841538581725238) (lf 9002956961756329164850) (lf 12282159239)) (node (lf 9224227823600260169882) (lf 918829986595848232) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986815079) (lf 118756383383560) (lf 7986815079) (lf 7986815079)) (node (lf 3318163) (lf 8707601870102859120652) (lf 3318163) (lf 3318163))) (node (node (lf 86441664369572614215221262) (lf 79170474704912) (lf 120960776192070) (lf 86441664369572614215221262)) (node (lf 58829979623499) (lf 819750793317302316) (lf 58829979623499) (lf 58829979623499)) (node (lf 139104127590605) (lf 1044926379995160614) (lf 139104127590605) (lf 139104127590605)) (node (lf 3326259) (lf 990882087907393556) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1204357) (lf 3178821) (lf 972875385979420692) (lf 1204357)) (node (lf 6509830169) (lf 79171280338960) (lf 9003074068540780544074) (lf 6509830169)) (node (lf 59928551710733) (lf 102260219002924) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242088) (lf 120959098355768) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9195012228) (lf 3539313) (lf 7231925407792333471780) (lf 9195012228)) (node (lf 59926403964965) (lf 6442876952) (lf 59926403964965) (lf 59926403964965)) (node (lf 1761367) (lf 112155823800372) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164280) (lf 8559919828922833928200) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1187983) (lf 107215269134376) (lf 9002812842170206535722) (lf 1187983)) (node (lf 7010591510958326464662) (lf 864776894657495068) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 942181) (lf 981896874993287244) (lf 942181) (lf 942181)) (node (lf 1056887) (lf 972886380290555912) (lf 1056887) (lf 1056887))) (node (node (lf 14698127515) (lf 112155823800355) (lf 8560181064089500958776) (lf 14698127515)) (node (lf 1441222253865320504) (lf 100061195714600) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 66527500754985) (lf 120955675074572) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326229) (lf 7231952416195958210572) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 972885281584218132) (lf 4630585349)) (node (lf 29140078370853) (lf 963856087935844376) (lf 1099008065946943596) (lf 29140078370853)) (node (lf 14832738445) (lf 7516880940) (lf 14832738445) (lf 14832738445)) (node (lf 16577880275) (lf 118760544133190) (lf 16577880275) (lf 16577880275))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 990899681167441956) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 102262098051096) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798001593970114710) (lf 136347495694388) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 6125057697579801018376) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12013707411) (lf 13087014956) (lf 1062970469747884074) (lf 12013707411)) (node (lf 35737953542185) (lf 918820092333621276) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925283) (lf 117654187327572) (lf 1925283) (lf 1925283)) (node (lf 2056383) (lf 1044956068956667912) (lf 2056383) (lf 2056383))) (node (node (lf 10537361557) (lf 79167790186512) (lf 1062970470687408184) (lf 10537361557)) (node (lf 6778691653) (lf 1116998268757737512) (lf 6778691653) (lf 6778691653)) (node (lf 7315742763) (lf 120956211945492) (lf 7315742763) (lf 7315742763)) (node (lf 3178789) (lf 8560181039900245147660) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3424597) (lf 972892978165727252) (lf 13221798021)) (node (lf 127005875364007) (lf 7516520472) (lf 127005875364007) (lf 127005875364007)) (node (lf 8781650092016033906830) (lf 819750796135940142) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676543674628493180980) (lf 1098989367538212938) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 112710479126669) (lf 13086556184) (lf 1044953871812460580) (lf 112710479126669)) (node (lf 102816619585683) (lf 1117005965339246616) (lf 102816619585683) (lf 102816619585683)) (node (lf 138003542139035) (lf 9150512902146787754038) (lf 138003542139035) (lf 138003542139035)) (node (lf 16980598971) (lf 8707610875103090622472) (lf 16980598971) (lf 16980598971))) (node (node (lf 85771907383428) (lf 95668451278894) (lf 9002893911361545863218) (lf 85771907383428)) (node (lf 11584834533905444192282) (lf 105557411594280) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16443580645) (lf 666607518017028104) (lf 16443580645) (lf 16443580645)) (node (lf 8657838145) (lf 8559955859918876213260) (lf 8657838145) (lf 8657838145))) (node (node (lf 270363) (lf 79167790317584) (lf 1062968272469459012) (lf 270363)) (node (lf 1035945575865442498) (lf 117654187327528) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68726792478797) (lf 1062939679261450276) (lf 68726792478797) (lf 68726792478797)) (node (lf 3326251) (lf 1098999264753647628) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 6789149506826970382372) (lf 13355835527)) (node (lf 10920940896786378440740) (lf 95661001654296) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 102158438002440724053245970) (lf 100063074762804) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130803) (lf 1062977062656868447) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222795) (lf 107212853116956) (lf 7748515307749944885286) (lf 11745222795)) (node (lf 64324987297813) (lf 783712100156768284) (lf 64324987297813) (lf 64324987297813)) (node (lf 138553297944732) (lf 9150512907644345892928) (lf 138553297944732) (lf 138553297944732)) (node (lf 16980599029) (lf 8560090965708674318344) (lf 16980599029) (lf 16980599029))) (node (node (lf 13745439023113) (lf 107214598307894) (lf 1098997068280528946) (lf 13745439023113)) (node (lf 16980123805) (lf 95665028186152) (lf 16980123805) (lf 16980123805)) (node (lf 7986798631) (lf 120955406639112) (lf 7986798631) (lf 7986798631)) (node (lf 3211529) (lf 8560036924712169029644) (lf 3211529) (lf 3211529))) (node (node (lf 1269911) (lf 783705503489703952) (lf 1098999268645961798) (lf 1269911)) (node (lf 99740291233316286277107722) (lf 100059182432300) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 138554371817676) (lf 1098969576328912934) (lf 138554371817676) (lf 138554371817676)) (node (lf 3473719) (lf 6789149498030877360148) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 9002812830075578630164) (lf 1204359)) (node (lf 10805813393) (lf 981863890047156240) (lf 1098997070428012626) (lf 10805813393)) (node (lf 13758980293) (lf 105559559241772) (lf 13758980293) (lf 13758980293)) (node (lf 1657395039200706664) (lf 891820484734795844) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1006739467) (lf 3342709) (lf 8560090981101837107236) (lf 1006739467)) (node (lf 1351139264859291660) (lf 837769590141796376) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 135804250415315) (lf 1135019264605519924) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554777) (lf 6124985639985762959368) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10805715085) (lf 13087014952) (lf 8560118005998136262698) (lf 10805715085)) (node (lf 9076653868811560468630) (lf 981870486713958428) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 106994141370981130044981282) (lf 981896875395989580) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1007727) (lf 990902977823326216) (lf 1007727) (lf 1007727))) (node (node (lf 14698373275) (lf 113262784577614) (lf 990902981044551736) (lf 14698373275)) (node (lf 1581217) (lf 1116992771199516712) (lf 1581217) (lf 1581217)) (node (lf 8121032745) (lf 1098955282677751820) (lf 8121032745) (lf 8121032745)) (node (lf 3490073) (lf 990893082486964236) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3539277) (lf 9002893894868871446548) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 2953117720) (lf 9003074085033454960744) (lf 88255274414891845003001860)) (node (lf 130305886822541) (lf 119853210615852) (lf 130305886822541) (lf 130305886822541)) (node (lf 16309182643) (lf 1044943978019749958) (lf 16309182643) (lf 16309182643))) (node (node (lf 24740957921293) (lf 3383707) (lf 7453376408669798318116) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 105559559241752) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16644776150) (lf 1135043453861691444) (lf 16644776150) (lf 16644776150)) (node (lf 9445854497302812360888) (lf 7231862342004387381256) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013756563) (lf 107214061076526) (lf 9003074050948594499626) (lf 12013756563)) (node (lf 66524279119913) (lf 85768350105628) (lf 66524279119913) (lf 66524279119913)) (node (lf 1876069) (lf 138546787516500) (lf 1876069) (lf 1876069)) (node (lf 1958079) (lf 9003056017858387312648) (lf 1958079) (lf 1958079))) (node (node (lf 14832345243) (lf 918813493921251344) (lf 9003074058645175894072) (lf 14832345243)) (node (lf 112163408068740) (lf 112157702848552) (lf 112163408068740) (lf 112163408068740)) (node (lf 15906726091) (lf 1062930883168165908) (lf 15906726091) (lf 15906726091)) (node (lf 3309861) (lf 990902978091761676) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543577607) (lf 3359067) (lf 9002956945263654748180) (lf 1543577607)) (node (lf 1035927981061849222) (lf 3490021400) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13826097296) (lf 95665028497454) (lf 13826097296) (lf 13826097296)) (node (lf 1135043461982863588) (lf 1044950569250971730) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 918813498284261508) (lf 13086654488) (lf 1062970469345230884) (lf 918813498284261508)) (node (lf 1089971177395601554) (lf 136347495596056) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407790235) (lf 102262098264122) (lf 138003407790235) (lf 138003407790235)) (node (lf 9298289549712696230074) (lf 7305676339897124077576) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85771907383428) (lf 107215269134388) (lf 990900781618610226) (lf 85771907383428)) (node (lf 12550824091) (lf 119852807585832) (lf 12550824091) (lf 12550824091)) (node (lf 15906676933) (lf 828737102455177224) (lf 15906676933) (lf 15906676933)) (node (lf 3162371) (lf 6272631652368769122316) (lf 3162371) (lf 3162371))) (node (node (lf 221207) (lf 918813493921382416) (lf 1098999268511744068) (lf 221207)) (node (lf 7047012421) (lf 1117012562409111592) (lf 7047012421) (lf 7047012421)) (node (lf 62129722466349) (lf 860288695038050342) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359023) (lf 6125057704176870785044) (lf 3359023) (lf 3359023)))) (node (node (node (lf 7305658333200028598407) (lf 3342691) (lf 8560036937906308562980) (lf 7305658333200028598407)) (node (lf 1400875) (lf 927837185984806936) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 102261024309300) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880279) (lf 1099008066416705644) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892968591) (lf 963877533110681628) (lf 8560199068592405823526) (lf 13892968591)) (node (lf 93696104730989123407855654) (lf 864776894657396764) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778331) (lf 1135012667535818816) (lf 778331) (lf 778331)) (node (lf 141304224719085) (lf 7305739390291907379208) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10330320810210796666888) (lf 918839888039215168) (lf 9003056040948131495986) (lf 10330320810210796666888)) (node (lf 16912957596) (lf 102258474123304) (lf 16912957596) (lf 16912957596)) (node (lf 15638257863) (lf 1098953083654234120) (lf 15638257863) (lf 15638257863)) (node (lf 3244301) (lf 7305676342096147333132) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 918813493921480720) (lf 990907380299087946) (lf 1237135)) (node (lf 129207314784459) (lf 113254932578348) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584211023) (lf 1098971775352168490) (lf 7584211023) (lf 7584211023)) (node (lf 3440955) (lf 8707610881700160389140) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597579) (lf 3424585) (lf 7748461254658811691028) (lf 1597579)) (node (lf 319523) (lf 85764859985944) (lf 8707908153360427843666) (lf 319523)) (node (lf 121509793849541) (lf 112155823800364) (lf 121509793849541) (lf 121509793849541)) (node (lf 7986896979) (lf 122610043617348) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033517067) (lf 3449251) (lf 7305739405685070168100) (lf 5033517067)) (node (lf 11142328850567594852366) (lf 100062001020952) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 135804250415255) (lf 1135020364117164084) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905775325369) (lf 7231790284410349322248) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187977) (lf 136347495456808) (lf 8560172049193664806954) (lf 1187977)) (node (lf 31339772813337) (lf 1134992876326256668) (lf 31339772813337) (lf 31339772813337)) (node (lf 1876163) (lf 963883575726997582) (lf 1876163) (lf 1876163)) (node (lf 909407) (lf 972892977360420872) (lf 909407) (lf 909407))) (node (node (lf 18143888187405) (lf 981902379597906006) (lf 990907379091128376) (lf 18143888187405)) (node (lf 614467) (lf 102261024309288) (lf 614467) (lf 614467)) (node (lf 15638249700) (lf 882786897200971796) (lf 15638249700) (lf 15638249700)) (node (lf 3473693) (lf 7305793435686459179020) (lf 3473693) (lf 3473693)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 8560181044298291658772) (lf 10000343173)) (node (lf 125355399856260) (lf 102258474024984) (lf 125355399856260) (lf 125355399856260)) (node (lf 12322920488879339913230) (lf 136347495825452) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727597867061) (lf 1098987173548294214) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 80999653353768227677749252) (lf 107212047581200) (lf 8707755005684329529380) (lf 80999653353768227677749252)) (node (lf 1425552) (lf 112155823800344) (lf 1425552) (lf 1425552)) (node (lf 67626072694859) (lf 864791189650931766) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854496202495295672) (lf 990882087102087176) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 15944596496403) (lf 864786796906020910) (lf 8707691962986127622194) (lf 15944596496403)) (node (lf 66524816023577) (lf 85769423945756) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047258149) (lf 1117010363386036310) (lf 7047258149) (lf 7047258149)) (node (lf 8658067569) (lf 6272559594774731063308) (lf 8658067569) (lf 8658067569))) (node (node (lf 10805813389) (lf 79172353589264) (lf 972888583340376132) (lf 10805813389)) (node (lf 1630279) (lf 113257214492712) (lf 1630279) (lf 1630279)) (node (lf 16846250187) (lf 882795693293994020) (lf 16846250187) (lf 16846250187)) (node (lf 3260711) (lf 8560235083095773691916) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4764852231) (lf 3318163) (lf 1098997066267262996) (lf 4764852231)) (node (lf 57727112241189) (lf 112155286667288) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 95665028595758) (lf 1728595) (lf 1728595)) (node (lf 138554908754148) (lf 127557845188671) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1171471) (lf 113262784528408) (lf 9003074047650059616292) (lf 1171471)) (node (lf 31339638579221) (lf 1117010363385823256) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029609626) (lf 918839882737614912) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14020102025499227619436) (lf 9002776794681489833992) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5838675991) (lf 10939531316) (lf 972888582132416562) (lf 5838675991)) (node (lf 16845856923) (lf 138546786959400) (lf 16845856923) (lf 16845856923)) (node (lf 15369543845) (lf 891787499385962504) (lf 15369543845) (lf 15369543845)) (node (lf 3252619) (lf 7305649320498383061004) (lf 3252619) (lf 3252619))) (node (node (lf 516119) (lf 1116971880478474256) (lf 8560199086184591867974) (lf 516119)) (node (lf 180326886850568) (lf 136347495825448) (lf 180326886850568) (lf 180326886850568)) (node (lf 110016824881924623630434348) (lf 118760074952742) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3506479) (lf 7231862348601457147924) (lf 3506479) (lf 3506479)))) (node (node (node (lf 22541666230281) (lf 3342701) (lf 6789167521225479897124) (lf 22541666230281)) (node (lf 102816082649227) (lf 95665028186136) (lf 102816082649227) (lf 102816082649227)) (node (lf 1089988771729391762) (lf 918839882200645684) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577650871) (lf 6272523563778688778248) (lf 16577650871) (lf 16577650871))) (node (node (lf 10035172900632860393480) (lf 1135014318951071772) (lf 1044953871946678310) (lf 10035172900632860393480)) (node (lf 101717107957911) (lf 85769423487004) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827031) (lf 105560633245760) (lf 1827031) (lf 1827031)) (node (lf 17249050861) (lf 990893082218528776) (lf 17249050861) (lf 17249050861))) (node (node (lf 10330428900450345582600) (lf 963877535526600768) (lf 7748515317645549535288) (lf 10330428900450345582600)) (node (lf 516151) (lf 5637570600) (lf 516151) (lf 516151)) (node (lf 16577781959) (lf 738667311078342668) (lf 16577781959) (lf 16577781959)) (node (lf 3408145) (lf 8707628891700623392780) (lf 3408145) (lf 3408145))) (node (node (lf 8191210140627507527822) (lf 79171280076816) (lf 1044953874362597450) (lf 8191210140627507527822)) (node (lf 8634058124478226456770) (lf 136347495333932) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943791) (lf 118759201955890) (lf 16040943791) (lf 16040943791)) (node (lf 3350935) (lf 8560054943508725055508) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p31007 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbbc94988150ece1edc9468237051a4aa488941098f96428401d821d00a604748d585370a42147c01292c5102620543b187670f161edc0849113255208dc17792c6821300ec96481231c1638341468f950212044c81080d305de122c0cd814ca593087411c928d258f0b94810812f22754b161cd929307624084242813123394b0e2d782910bb91f2e2908041047504461449112821304440e2812b0212034a029c521001608ec02990a100661f2c7ca52c180ce01940058111257f0d6c0ff52bd822a035a95dc8112567226443e405380a601a48738235230201ac1eb918a8f97019c032800b1c1638343e54111837e044406947cb8226034c0df81b303fd08d610f811d235614dc290851b0abe155c85091a904be08d411b828f08430b9495f911280a701ac8c583d72302014c16dc55f2141014e00b805300d6462c1eb91810aae46a43d7875910de1f2c3dd806921ce087c2b4839d001604748d585370a42147412f824b05e24acc88985af051e145c30e913b05b60d3413e8099013e3e548ca81130842035a959c51b0a4201ac8c5856900d2439c3d787590f76014c10f825f04920a6c14352aba5561f2a08ed2bb0aba42842ad918100760e6c10e8555235214dc290851f0a3614641eb83dd023a462c77e902100d60f4c21d8441232a102c2d692b3257a444c954823705c64afe144835522754aa6290851904be4aa295ec5ad013e0a3c1f6923f104a16543ac887b0bb94aee2ad91810aaa46a495cc3c3256b102c208919501463e5208ec55b2302153c8d385210a3e14647058e0d07ae0f748c58efd00d60f4c01f8449004a04ac08e808aa5671ebc3ac88250ab646041cd854f234e147c28c92b3232a102c1eb83dd23163bf403583d308760fb404d8f95007a4a52959c55b2302153c8d3851f0a320f5c1ee918b1dfa110403583d2a54b428414985c7006646ac10e85370a4214741cd83ab0822158495992a5251a08e489d9021025e0b641a68355222602642d7827d0f961d64407887b076219142f052b388220e6c29b851f0a3a1ebc3db87590ece209440a83b12526121481091a5233a04c424084bd098a465404d85ad07dd4a9611185370aa6153c85091ab05260b9411c463b8cfe05ac18943c38786465405680a322263e5431d92a385220a348d48559214118ee1e19195254a20543b387b710221d7c3bb80a31f2a4ad429b80952546030a1e1d2b5073614dc28c8095003e0054959880f102220543ac875f0ece2094437887d0f6e4ae48d385530a9a153c85091a92356087495085ad0bc208e41f6863b0876145c1e983c323154ae600a800d07ba3bf495bc11f01194ad601a802f256d4ace1cd85370a32025400f8015256646ac2aa854f0aba46a48d390a10b5a0f5c950918b07a610ec1f688250eb21ebc43d923f0b2a1772959c39b0a6e0ec428e801f003a4a4c2429021234a467424092b523160f6495992b79dfa4a5c7ca52b5803e147400e8481032a11fc28c8015001a382c70683d3094603c40ff81bd02ad4ace25e839b012a0f5c1ec91a71dfa4a6c2a9854d01f642848d492a10b5a030c93e83eea54b0e6c29b851d003e00740518f95006a0ec4952918b07ae469c2a791ab090a4694958d19d255f131424052a58a32007c00a92a4a55b2094955c8a3101d4aa687382a304a94a8e0518f95006a02b488982210a32007c00a92a3046a42842a991a707ae4a9e8c592a588820f4a951c0fb002a0034041808d1df94a861478293222602847ca529f803e00341db929d884e469294dc015001a023294cc03504420a342a58234a52f00540069295822a022a949c5470072122c1d852918c6a1b5416c528f8912049c0a6528d8a920bbc11c528b8cfe05ac255528984124a1e0f385070f4a22dc4305285897a13148ce83a10c36049c2385283820a22a4455877ea5031ed493fc8810f1549f641288a30ee549ee34a86a10e7122863cb886b114149e636684dc82b3154c11e415382b2003c0a940938142034a048c0930016024293bc59b0bc71a6c35687388bbf0e9c93b450d8bc614342ef52778b8602b42015275814249ce1518286825704b409581fea3331404302844e8f8708ac8cc476b8ed61f0a45ac7210c2a22d4938c8b7110549be4518824a4db0e8c1de48198eb22062419c88b1065495e1d19256a4d7228c3e5526987460eda43cc395069521263b188488ebb1d7443c47e38ec61f8a40dc75d1035499e4148899108d49962a9924ca4c70fb441687cca4c3178492fc825114621ea3dec8a50f7949762a89254a4b7154c2af855923b149561d19254a4b30e8c21592578ab60ef292ac42b0771494e112823a905b1d9c416525187460eea924d2491eba15447b2524f91461eea926c2250481492e0988156a493154c2af8fa4a48f041c922c8670f07222c3c145f382ca05a401245ef8be6146c2f7524382ce058c01252418d9a063c26e48a780ea095a0f1c1e303b21b141a986e50fe622dc453466186f60e4a32dc6610a3a196a663d241198e0ce41908a98998f4904663831f15754906199831b06622a8a157c227055e0a0a8ccc12f0c5a0b5a8bed241233210448be5241881e10348c34f0f87ae0f74787523f843a08d291ec06d00e207fa91dd23b247a00a40168f3aa47b48ec74a80331cf148ee0158031006e39ea91cc2150721) (ReplayFast.packedGroup 6 0x4722984c54d0b414c1e3a39305a5fa082443681a50f4720343d152e7842a4bca3e5c1870d8e118426041a3816e1f2c0d150afa5ce42ba285c4f50a150eee02183baa60715e42d0530189ea1d1c283868b25ff219444ec89f11394bf627a82090a0d4bee03492f9807e022297bc2a305094bd62ac924ca59f0aac15e521d8abe4b3a8ebd06523ae121c90e50fd8e4a1cac38550f19ff243f424390f0a5e713d43a785070ebe19823e7c7ff0f9d0ef602783bca5e304c424052ef8026006c04452ed802e0222975c06904ad4ba62c0857d0e710b2e11182ca88ff0ea4098847ea5cf3f9c24390c6a5cb0ea423f477190be1dc2971c03f011d49c61d2857707a51f5e113857904a5188693887d68adf038415042f58ade188417a92e18a2e092c3b58876a5bf170c0568288848308942ae8240a39b180c2ff8534a373088404c827c9f6f3edc8e683db2371205614888149f6f0f741ec91e89f473edc7d1840b1f99498e1488099081e498a96ec443080d31c693587729527331c54992dd18d20cfc63852dd864a0cb46454a93998e2a4c541832715094b6e39587230d79498e1cf85b124c64b5a8eac40d23a94b6601a92aaa5af088404f827ca557150c1d848158822150c2d7839b0442026401a827d25560ec23c6c85f102908ee42f878c808f011c11d52d58d56054c32d836f06954b4e383865aa5a3205c3c7c7ff0f1d4b3e027924ca59b3c842448f32a597148c29286d6904b160c41252c9828e0692963c54d0af221f2962c5f90702038414f52c1915222ac44243938e820dec10a8392a57317e42ea8612a56b13d43a58508a55f15142d7822101324af413d92a9a4d61eba953c87d0ea21ce2952c69d0d5e1ce2950c09f04f51f8645187e0a53f4a7c2ea85d71a394a7e61285d3187908fe112804b047d49ce29a86530bd10be61bf82f8a4730dec91c4255844e01d41558254a33b13fc2f98025031207fa8cac8b70fad383627a85090346382e43188a791561e6a452c66b086921f636586c90a6903762dd860681b3036400680dc90d3089c12a4825844e229a3e5c1d902051eee0c284c28f1717e430a476f8bf209141504767814610123afc8090eb321ac43446bf808e493221ac37f048a17e415081dd05f51086363818706a10f0e27e83850daa1ce21dcc04d07710ede31b813b05ad0b6e31385350ce21972088c53f046d0426452876e80a714dc02991a70aa615448509181043a00ec1db810905b608e2084c053234e154c850854d2352153c2a89181076e04249528f951c16383414792a124e6044488990e704ba3bf401e92c125290ede3db8767102a014c8d385512302154c2a7854d23524a947ca83c30812102c8ca91a503964ad402991a70aa246042a9854f0a9a46a49528f95076e3bf401e811501a90f0e02991a70aa246042a9854f0a9a46a49528f950736428401d91ab0a6e4a4c8108045038a4b140ab43b780a6469c2a891810736154c850803b0a9e46ac29b851f0a3646741d883d908124abc8c542db80a6469c2a891810aa6153c2a691a9254a3e5485091ab05de0b94810913b046b04bc022811d838a055a084c053234e15448c08553214200ec10e854f235615348d485370a42146c91f8237051e4a84210405380a63bf49538557235204242ab91a900a63bf41db90e700b215ac35f90a104d6087416d85210a360a3c9509113046a0a1c3d7829b0eb21eec124410980a63bf41db90e700b215ac35f90a104d6087408e82db0f9646548d585370a42147491f87af0eb21eec437824b0f160bc430e810905ae44ea1dbc0531dfa1afc850826b05b614dc95c8557235249cc91f87b30ebe21f43bb87af0eb220943e591950b5a0e7c28f929f2226027c1e186d9234a0edc7ca840f07de031425e819b25510ede0248435076d0f0e2d685e10812103c8d28f95023601241e1529fa572148428d82a3253e0a1a939c5210a360a3c950927322254ae602992a71df91afe0298efd0abe4a9a35dc6bf0e4a1aea16dc02f005a0b6c8c052af8882100a3e5c7cb00a63bf428f851b255e460420b840308820f6c8c552b1a5661eca957c05307ba3bf28cec48b090a40848d2919d02624ac23e5c0531dfa1f2c953c3dd23014a8e135923e8f97014c77e80a31f2a00a405691132546088400e8015023a46ac29b851f0a32157c2ab90a1235209ac2d7923f0f5e1d6443791a50f9646741d0861b0a2e15a495347cb8a3e147495743c383960372029c0530f960f0c8d452b18a3e147424292b0878710248d287090bdd014e3e591a90aae46041e180528f97014c3e590a10abe4ae48c0529d8a3e14641e947cb8b8e014c08e8587045a4a7c2b0478b873e16b428b41098c3618748ce813b2275014e3e590a1023a46ac029878b0212460494e87cb214204748d580530f16147c084918100860eda088c5210a360a3c08852bd843a00cc1498238a553109c27852858b5a17723c5c5210a3e0bbc1729021227600fc097802482130424204811d2356147c28d878b0f5e1d6442192a9007a00fc7ca9021081a122c8ca91a5250a1012954c10900a6147c28c83d72316022c1e9811508823e5420691948f17042420487cb214200ec10e80530a6e08dc11c92a922260a347ca8763807a4af2084c7cb214200ec1cd821d00a604748d58537021200f401f8f952042)) (q (ReplayFast.packedGroup 6 0x4dd29bbc74d0cc14dd637287170c2532762288c9ca6db1e14404528da51a4db49a7c36f269d4dce9738c8aa6e31d3c330536d963a32bc104928d26da280c9798c8b06d62ffc63d8cb3016e060c9b7d3231c16069a9b6cb1d195e08245c392f319160ae46598c4b26d716543a593410f154da6071843ca6cf1e0c0825365a68218529b1c8810c294d860c181a6a6bf069c705850aa6bb1b3426f535b8bee0f0421f53598106041a9abc80b111d4d5605e85d705314d4e0209264a6a3229c3c847978f2e2022946d28d269f322c9738caea51b4d0c65b8b8706d22ffc63d86c5195e1d049468a030106084c285886110c6219c3f988770f061b94082810705224d360ec8352a6974aac0465343963a32dc9a18c8b0e86081c33088090eb2142c6575349830a1b0c23084c0993b32749a3c595268b17dc30a5343963a32dc5c38caf0e8208249a18a030106142c5ff8867016e1e0c08353438e820ae46598bff1896228c9a0c50b267f1d64446477d90721df299ec11f01214cee2ca878aa67317ec15052eb8af24baa3e4c7c9111d4cde08287870c294cd60d39333820e4cc63c1879ea65f2124409532da5821b92995c50b26531b94993c87710c54c9699192f7a48a041296ec0cf03994b663ac850aa58f1f3c3d552b980964992957c07f016e041a923d2470a154aae032806703fd4a863b287a8a51b4a3439f8cb2a51b1b1415c8c4b196609e42ea82950dca1f5445952898206184c3c3c787111d49d60718104a4e7010492951d58e82142a706ce9509123b123fec7fd10d922f609d863705b122ee005801702ad03ce1c480f2834708140d148b9874e4b7245bc55524e522ae27a928885eb087c17a48a984123832452c32b1149141e3a3850691471cfc95c47cb89ee1f2a44fc40f23a9226620892d89127089c97b456f870215ba445c227258d22261cd92aa90d70a4c957485f8b624a823ddc4f70f75216e01b928c82230874088480d845249d2119c21d04650a7e1c0829e84fb088413e427b844209ea1f8c39f07e10bee1bf82fa8497087c1254249843e0922150c38105410fb61cf83ec85ef0dfc17b429d87020a7211bc21d046d08e610e8238859b088c166439186f60e421c7c37b071d0e361bd838c87630e6c1d8446f874211ba1e4c39d079111ae1d0846a88e70e84239446d874211b2261c4f7098510f627d843c8f3720343cd480b901a202a3fec80d0ff91fc640687f08fab20343ea47c9901a1f223c3c80d0f0d079e43581e68f4321ac3d0483590d620d2420c86b10811ffe435885a8f0b21ac3c2479790d61e5a004c7ff00111ee63ff87b88ef71ffc3bd47e78ffe1f9a3b2c85f0ec91de642f87789097217c42548819116222241fc88b107d208644588208fbb222c3ee47d391161f4a427c89f109d214e44f8852903f227c40f4877915622a242cc8ab10b120c645588308feb22ac3fa47d191561f423b4c8b70ed1215e45b885690a322dc4284839916e20e23f9c8b70fe51fa645b87e890eb22044494829913220a23bbc8990eed1eb645187ac8eaf228c3ab48439146210a390c8bd0e4121ce45c872090e322ec390451790e6145a437c8710a2d1eb643785168f5721dc28b47a990ea145a0f3c7ab03cd1e963d481e68f371eb40f347698f4a079a004c76900111d963b280088ec31d84004475b8eb600223abc7570011142610484f50a12218c455879b0306069445486c50dc6218445b87f305ce0d421a7c37d069d0d461be835086a70df41a944c189ee1302248c4f90921124e27c8492887f13ec21f43eb873e0faa1f7c39f07dd0fa61cf83e888e30e84238450389ea140a282c4f50a094c3e114930ea09f085482743bb87460eea93cc4fd24f14bae11392ea877b0e8c1de52f187524bc2023c225008d4c8e10992b4a4731d3c91c52d78b624b5a3b3c3a70ecd4a4e1cd9292a57b151495e529184564a42210c37d08410566112815887730e8c1dc525580924952990c55124a149062739240a63f012c929531d809a49a215bc389056d08f6112823c889f1404227428384520a0a143c229050d0a16114828489b313f426c43b587460ed2203c3a7080d10061d3840087ff0e9c1ff4311870e0c4218ac38706290c5e1c3831688f70ea423d4367870a0d9a12bc22704ad094e113825284b3089c12c428984520a22157c0a5055d0b4e11582d285af08ac16b44838752120a23ec3a908f90946113825087ab0e941ea44af89fe12ba256c4ff095912ae27f84aa861f0e1c1874313870e0c4a16ac22b05a90b6611582d8851708a414543d3874a0f4a1e7c3a5079d0f461d283d088070e9c2014405874e1012240c3a90901129e27f84a6895313fc25444e189fa138226ec4fd09b9136e27e84da89bf13f426f52df84524b7a98dc55d047d4a2e27f928a876f08ac1db463b870e18ea92ec04924b94c660e48152a62f05e498ac8650f27227c3c942558b0609523d3c7a703cd4c4e2a793118b3a149432c47c7913e1f1a3f6c89f0fd943c63c688949fe33fc4878530f854a0294143530da32a1f1215ac5810af21ada079c739056a07fa077c0f301de00928e2c0130a3e4932877c527003621a2827c4f50e9e141a7f9cff3091212148174ff3a09e122c8e24ff19fe23fcc24590ee9fe312242428ff0a617060c0d251c78912471a8e4c48b0912) (ReplayFast.packedGroup 6 0x319c6cd8dbb17de09e46e98285050616e40508de9052636026cdd3cd27ea375490e8dd91bbe514c1c383831bda375c6cd945f0072122c6f28c690c3a0b2c3f287e1047622440a5864d067e51429fac385070e0b54169851d001e49326f2d44d05ce37526ebcded070a0e1c1c193f5009651646ea924d05c2154c6eb9457068d377e6ef8ded0a92151ca314ddf9bca377c6dd4de58a6e08f26efd4651bca14dc2a28de91bbe1a9c32e85252611519629f853d28c736ec90e8dd88777156c1dd54618c3a1932a2fc385070e048c09282d31ba9514e1c38383068a514c1c1945b1bad517631592f0a8b7516c19183291509516e51d832516f151666f683870706012c92685531bca515c30b83470d12375aa2bc729070e1ccc1c183450d6d514e1c38383289a3754a2a8dbb28a637b41709450a8ab51346ea838707060b741728dd71bda0d1c3558ddea8a751346ea838707064c6c6cd82df28a30d146eb544f80820902a26c385070e0b5416993f50a3a18b40078d9b249a37b41778dbaa8970e1c1c4806904a14db6108936ca8934e2491f44798a4a0f4c23c84ae8c6318d431854478d8a1b92a22c6690d1510f6074843ca8871044817544183b20412a1fc20f287b05e43c988650a1550ee0cb86d509b91fc63a087f0a873060ca1bc6c506a14f0610993c0a86b084c285543382be19a42485431886217baa17ca530baa293aa16c86510ce227444086910e361832a14c5f70c254a7ea14929f187150ae104818526bd50a694f8d490bb234629a2c5932689509e2ea86e8a84b05ac25752078d864caa8e0c20f02f93e8e334868c913f3e8c44f91c10822481a900c139026a07fa8e7d2011f9210348e754238b2a0f7aa10ca6d0ba629a2a0fc5d715d550763a3938d841e4e32a0dc385031a07fa1fbc18f07ee137aa0cc04d02a9505e1a994158fea200aa09c0a1282316e41435371842a4dc2a07c7f306a54d663639358a81b18b432e45a5830a4b222d1c5a30a321692a05d1d52813491408147a58f4a040a65bc213196d501e01e80d2a6674ccc0d0528789ea057c94353f9a7f2064c169540580b2092a9fcc3b727f20b52a01c5c1051150060a093ff840606929fec20923a94fee36186e4a7d74fac0d2529185b24a4431b84dca7f318d426e483f907e219a9fbc2c908414fd609782d2a7d305ac25647f18a164c9c37147218fe21c82995c74126554b1613c92c527d20d4a9f9c3f9032a137a9f8c645028e41929a8d351034105d63c081748efb1df408253ef820a4cc40d253ed9166069a9f5c7a10ff54fa63fa87d8a69b17549a653e791661b8a9f2c04501a54f8e3e38272a7c3030c9efc77b102d4f763b287cca7b71c5c37253d9807e4aac01253d7a64e142a9eac04324d14f4e3c9880507214f462bf83d498971b3462553cf8a3614ac32e53cd8aba08f29e5d253047a003428d8286a793214c43253c78a9e197242cc85910c54f16105807f02094f0e33081a70f4220229e0c0e302054efe42888610a154ef63f18760a777188430953b98312062c01253b783fe0c1c15b47a58f061e929dac243062920ee42c883aa76720e44418612a66f16540419336a763142c98a817ea75f156c32e53a78bf203844308867232a1e0c44092c5274e040a9d6c5e110ff1dec43f53ab8cee1ce21f2c3e5087b17ec21e46318c621ce29d4c5fb053d4e9e1488612a74b170414553a3903e0f7a2b7c86711021e0c430919501c217e43c5856f04ca04129d0c1830d8a0d4a9cfc5b905094e762ad9250a7371d0c9ccc6610dca21dc40153979042219a9cac27906a54e4e0408104a7234d04309538f842602049c6c50b262a05f29c5c04924d11e063c98780a7131ee440b52478102491a9c3c6c707ca130a9c2d24306294e0e074843ea7031b54270537f841202dc991928d10ce07643c18102a6fb0f04336816109254da62fb9368a6f3011406a536d8cc24db40815375a6ae184a9b9c8570f311e9e45387a691671e8c459536f830e1b1c1a94f799ef20a4c8965359830e130a9a7c57900d221a29a1c3f309b532de082878310ce142a659c7410bb24caa657c57910d132762ab83b499171d0c3304c7b8ab208f25c3c18f09bd2c762c183d494071b0c26146179966185c65b8a0306de322c3a68caf042a19844038881058a322c659874d193a2e1a501cb1d1406322c10392f3195d312e1f984de97ff4ac42f04a03963a32cc65b836b17fe31ec0c18caf1896280c05b928d84124dba625cb87251a32cc65b8bff06d631ec65782090e96060c28588630eb2229c0d38293051a1f7c3fd888d06a61c5c15c860f1896097c14e4cb7995e4dcc6598cb7268632bc1b48bff18f617546528c4b0572280c9a6c73f26ea4c8a652c6c5114617e413c8883232a1fcc9a6829e992b0fcc41ac1970daa137a388c1430349185e41a8617269e2c7230bcb871966165464a861719164dec40388810c22175c5ff4617970e32cc2ca8c9517fe175c05e8611111a1e1430b8a03040a4d6230bcbff06d631ec5c38cb3192a175c2ca8611110a1f4414b827926f1184630b87110c2120d65c38cb30b2a325465b873f0ba6185c44688850eb220d443b8ca5163a32bc28586e5042a1b14645836918f532966598cb70ba62ffc05e8415075a32929bdc20726ed4de615c8c4aa6eb218c43388771102))) (q (q (ReplayFast.packedGroup 6 0x19326eac48f07aa0f6c7af47bd8c36049c3de8f611f0a530c11b947f0f6e1ed425e823b10ea4a3c327819b0db213c47e247bd8c36049c89388431122519c326475b824e147429b8519004e003c005875b1ed23a4c13587bd1f1a189417182370f5e210c237848f07aa0f6c7d947bd824e3da41358dd51f3a3f5413582d705b20bc417e83551ee23e042b58059051e092ca57923e8eb7049c28e8537004e003c1d090f521be3ce410e826b1baa46dc924917905ae0b6417882fd06aa442489b856b00b2026412587bd0eb52ece5d98236a49309ac09380270c4a0b8c11b87af245e210c893d4bf08dd43d628e8537004e003c87a8ec51dbe3b141498bf89dbf0a4c1718ef3224e0b64768834d06aa097c9548edea24f0ba416b82fd1e0943e604d840f0eae01ec06150f58a3a146c29b8519001e002c87a90f9081e431686294b507b6430287cc12707b643041e983d5088210ec24790c5013616b41f6882b109211bc312909b08760b641a683552116498c22090c4a1eb049c013800f001a002c1d0821d052609ac91f8dd50f5e49bc4218bb305c6449c001805900b643d41e983d50876123c237846d0a2a12f420290f92337103c1f650f5a326456c92490f4a1f3466c8b190f924930bf416b51279086493c013800f001a002c1d087570132026c92482d705b20bc41ed912707aa123c237846d0a2612f4125840521f20bf48cd512786aa449a924c00d0016458c20284bd08da123c1ea8fff87b6456a5d9c7b70476052c03e947717650f1628e851b0a6e009c00783a11ffe049c1e2923721ba48b47e98f3705264f7495e947524914f7610e8027001e0b8c17494b722ee46d417e82d9220e0d5412e8059226a51c491f5249824e0034259848f08da12f4202920d081e323a1e2c1270a6e009c30d83c52456433c7e38f29043a0a4c17794c310b611c43db87b5097a08ec43a928f0c9e066c36c84f124490f16093851b0a6e1464013800f001a002c1e290db1e6a3f4417794c10c36049c013800d001611bc238848f097a0f5420291f12416016c04d94b8878b186c093851d0a3614dc28c83a127ba4924747821d05de530c2378471091e12f41ea84051f5e3ee41e284b10d0616b4a498516a9870bbca60c84d0f1e1ee40a58085046d52e6177821d0c36049c1d087570012224442694b8a7bb049c1d094bb1d82530417382ed212e429416b82d905fa0d341aa90772112087c02c85af052202649ee91b8a98352ec30d8127297e11bc42688430f1e2244947864f03361b6427990d4a97f123c25954bd8f1e052aa5dc61b024e087414982ef10b61ebc3da884310ea52e6237864d091e1a0c25b4fffa0ce41a47f48ea91e9e186c7fa92bd0f6a21d432694bb0d06123c258905a9feb0a4c17282eb2972404c81282d905fa0d341aa8ff51ffe0974954c5af247e4aa48dc54bb8c364af43d787b5108621d4235864f097a1b642759060a9730b9416b9012a96f0b8c16b9176a84b19fca1254b58a36146422083d32967005420154b1807608e2930c09b0b5a103c93083eca95352a411b54af8f7a1ec2a56c62b098a4bc2a55c01d01ad52a63f087aea94f153c31586a70cb94f0e10393c2a94b046c06c547f825251faa51c1cb29431c1c279547f8c4a11c2a37c5550cbd51b6355865aa8b3108ca2c409d859a1f9c3d5405d843e027402e8008a8d3110422b544b8b5e17722d0c5250a3a168295dc03d28d14ac61d892bb0bb938de1c483830579388e02c8171010d3856035808a9ae30a4c91f4d59a5621772621cc431ab20e1c1c494a09abb002c28c92509ab3310c6ae8d591ae2310ca378e149abb35746b8cc43289651fc6b8946d1cce109c71b8e228d7f157c35f4e1587b63852a50c2530a3209440059250a93f1f343bc8dd89abb35746214e37a8fe310ca3783dd07b238daa39c62b25c951b6621946d28e552760e280daa9371a9c2cd54878b624b1c96b546b850a51ac1415473a8e6521c62154998a4617a2a4bc56304a552562aa86570a5617a2450c8a102f1524e43a864ca923066c279545ba8b62dd232cc52b0cb151c604c9470a91f002c00b8154a91b1c1432f4d5d87ba3572a45c2d505a6149400b8258a90f51bca438e231c6e512c1ec8d70a91302640615487a90e35746acd44b1ab13576a3783d728963572a43d46f07b60f7470a547398860e1c1c494730a32094aa42d47508dd520e01682e5022152062d787aca8ff51b4621547d801649b2a3dc523080551cea398c42a8f310ec07d8456a8ef1ebc3db8757047602d40a6547590961edaa39c387071249b40058250a8e31d943db546f870e0e242c1807504b151b61c383890fad375601b82e902e23752a35c523002a09621dcc55708520ee2a34c08b002a0352a33c683097551962a7859ea8c7026c3db87790189517e22085dea8b313143b3545780d60f52a2ac09f0b620fbaa29c55b27e9514604d80c4a89b0e742b487aca7eb109c1da53118a9e1a9c98852818aa20ed26f6c04d264137a63bb80c2886f10dc9364dd7870a0e246eb42bb87120e0c08d82ba9bcb0e141c4939e9bbf18b416a4dd9813203123bbc7770f65375e05082829bab052c94081109ba714442cc44338aae10cc1da4dbb885e03626cdc49508fd360624a857707a9319e09881549887366c6dd9455070e0e24a298c43070a) (ReplayFast.packedGroup 6 0xa8c79e856b00b209220a5c26b0a3a14dca41923f1e820a3c1f68f3e81cf147428d85370a32039c8358feb02960f6c820414b84d6186c1e983d50876123c23490150b1a0f9c3d7904b1086052c202446984d6186c094948529050f9e04d826b043a186c1d0858d0f5e1ed4937884310ea173c23583e7097a1eb4831856b1fee11a417582d705fa409a234c4690c9d173e1f584bd09e2418a2c6d23f051a40041f6c35505b1039e28e851b0a6e14641d080e707da3fb430d83db1fc20f4c1ea94b50876123c7f185ad081e05bc4c7882b105a21d442487a908d6163425e86471fce11a636c84ea87db0fb4234858fa09a100c22083db208511a61358293247e1ecc95987b70ef21ebc937821d0742026c2d6840f21f2173c23483ee87db09ac149923f0f664acc3d7821d0742186c1f685cf07b6163a2e7c5ad081e1eb42c585dc8b1f186c1358293247e1ebc421903907aa123c23584bd208e13c627584ed06da0b621f6c61b04d60a4c91f87af1086101425e846b091e0f541ed81e3896640ea073c51b0a6e146407387af03c609ac6b841e39fda3f6c30d812903c63f8c2018441078f0f6c7f041e3813616b420783db1fc20f4c1ea843b091e0fb4933846e81cf146c28c83a11086039c7f68fdb0c36088c094947f08de12f4247840507aa3f8c7f0809b00b61d5a073c8430a3614dc1d0821d04d60a4c91f87b70ef2039c80b812928fe43e425e84052099039e29b926f0a36039c17281e307b640220f1c51907a652d421d900b02df026c2d6919a81cf186c149826b247e1ed443a87b70ef20874421864f0c9a1b6434180e7201e404425884eb091e052e25e846a81cf210c1d0812928fe11bc87c84bd091e1014258904481cb147428d853707423aac74a8ead1cf20a4c30d80b5257a1ebc3db87b524d6210c3bc88750c9e1b6475380e51d3651fc25e840509e23a8c0cd809b081e0312072c2d9069a0d544ac8e98816b087428e853705ca0bac74d8e9d05ae0b6417e834d06aa3a5c74c856b0b5e4b1c4ac405d8a3a146c29b8519004e003c006800b024e1d6c30d805d016a3b0c73d80e5109a210c3c787cf1122039c1738eb305b20d341aa89591d61039e30d928f0c9e066c36c84f31d7d03961d0846f08e2123c25e83d5080a3ae475d8569013616b4207898f078e4a8205ac61b024e0e8410e82ef016a3a44072846f08e2123c25e83d5080a3a1474385690b5a145c746887524fe193c94786d9033613c2072c2ef043a213442488430f722244088885b0c9e19342c785d10a2d02d6177861b016a213442187b9112204442cb864c816b02d430d812708de11c424784bd07aa10147898f1b01363cac1e394b8816b0bbc30d812729764af43d787b70f6a210c11d887508e24a3c32784bd03361b642788f2680bb186c093851d0a3614dc28c83a10f7a02d402e821d05de09ac11b87af0f6e1ed4421823b0ef221d42378471251e193c326848f097a066c36c8683096e1014278922723fa0a4c87c405d8c36049c29b851900ba039c17380e50476212c947819b07b6225a073c51b0a32052c423882902de103c84984030882039a0b7c51907b642441e994b50876424c04d85ad07d9052e237848f07aa039e1ed909081cb225430d864d0d0603943c48843224d039644a861b0c9a1a14344868300ba193c36d86d9024e0e84947814b033606740b780e710920394279909481cb1f9411182cb01ca0b32073c46f112e123c1df8f8481cb165c1bf873d0f82039c2b580590492145c3b080e50b9e22ac68840e78f9a0bec3f587ef0fea1f741a985af0522026428b827b0ec2159407382a080bb186c09383a11b9e373484c82e70ed60b2c16687e7112a193c326873d0d8a1a0c3429127109a1e3c947814b033e06740b786e5115a22c43f681e703c6017434482fa8fcf186c093884b08de52fc868476b8c361f943f0884b112219343419126816b14dc28c87e7016a09b4132876b214e43d483c476b8c36049c28e851b0a6e14647ab876b05b13d5e28e82d68ed7099413683db07421dac3e6884b08de11c424784bd07aa10147ab476b869a25648dc82fd10d20a8c83f40b58a3214dc3f3861b024e147428d83a1016a0bb416b82d90ed621342378471091e12f41ea840507b63d5e1a6909f217e42dc17e8355081e41c4841898f0ad60a44a43476b869a0bc43e7876b1eae46e417e90a712b20d5483f51b9869a41e44ac835520d925662d782912371225e2378471091e12f41ea84ed217502d609383a112b2225444b823b0169256628c85370fce186c09383a10c9a1a0c893884d0f1e02d6947814b00fa323c4ac80b50011449e30d812708de123c1ea8f8589622eca6eac3db217d2ece1ed90b88fcf049c1d0821d05de09ac5d947bd8c36049c1d087bd0fce375413582370f5e1edc3da8843047621d42378471251e193c326848f097a066c36c868309e212dc7e24dd59baa3e1413682651eb63d5487ac2fd04ad375630d8127109a37542374f858742186c3f381270f1e1dac0a581711eb60b5c17882fd1eaa3d5e2b594048fcf0bbc17682d705b23d9c7ad82f105fa0d547aa8f57043e15ac13280590b5e4b823d5c76b0f551ef63de82e705de3d623dec61b024e0e843de826504d63d547ac8f6704ae21a411182f105460b2c7ab87e10fce16bc44887ab0b1e)) (q (ReplayFast.packedGroup 6 0x146c28e855b0aae0ecc2a8805d000a122400380551e724b347068d791d2635dc7968edf05264af43d787b70f66206493787792566015c28a85130c3e118c31180b51e3a100c220843b1e2a0f24001806100be021c0cd819f033a13cc0f386d903c5021e23380be80af4af43db87790f5e210c9378293024e02d478e8405097a52fc2394055801600340078027000a1224003805500ae3f5203dc2a310d1015e22f84890a6e3da4135851b00ae48fc3d783db1f6614641e9926f0a3a01ec28a84650c4a3e3421d851b296a3eec1f8809f1f020a241b1836109c22d5a03dcfcf04d6015c91f87af07b63ecc1ea848f1086049c23984bd00f613c47c6407b843a049c17188430fc249ac1d082cd05960d3417882891f0216bc3d685690ad63ecc7b883d504b2123c14d847310be12f42028fba80af049c1478f8105120d341aa807b1f190156005800d001e009c0028489000e049c28d83a100aa437c86c80570522422c1448287069a0d5414d82a3213641ec11186250ad6099402c82490f821efc3b887650fc602cc1668145010d015e29b90c500ae1dcc937816f0876114a02bc40f0136039406280fb03361154279843b0db2498202ac00b001a003c01380050912001c28d85370a32015402b920f08060f6c22091f480f7189417194a90599015e10e81270912009c00683a10136015c146913705120a1c1a68355054645e4884862505c601649de82cc80af026c2449235245e09ac10e8127004e002c1d0923f0f5e1edc93788430eae1de402d91f507a60f54247849b0876016c8fa809b1ce639dc03d80bf088e066c27684f3097a0a2c28a83f080ab002c006800f004e001424480070a6e146402a83db04d6009c149923f0f6e1de43d7926f001602d47288e4d240648248f083d307aa112424e8057036e0f9a02bc00b1ca23934901920923c20f4c1ea844709da13cc24d87010d9a1ce202ac26b004e14dc149923f0f664acc3db87790ee208ec3d7884307b6119c28d800d080610140938489004e052c0638149010e066c0cf819d00b2015c02a8c4309fa12f429b94b50886390471e91ef0f36079c265885509e61b6438087390cc6124c23985150c46078e2ed860b0c1221c2063c4fd02e252d422191eb1c7e47bc8c984cb09760f14063414b828a051c0438003017d039e21d816e800f049c28e851b0a6e14641d0923721ba3f4c79b829327ba001a072c09b081e030a063c6b10e71001e00580c7257a1ebc421924f043a049c013800d0742001c88380590eae026404d9135241a101425e80e505360924289857108e647cc24783d481cb003414340078016001a063c25d220e001e434829b054621ac89a40058a3a146c29b800720ce41a47f48ea91e9e3fd414992bd20c21ebc3db926f0ef202d482484050806132c25e8f4f20b6418493780b52092210c30d8db11b6a117422180fb09660f142478004816b026c20780e6800f14641d080071d563a547568e79043a0a4c30d80b51d4a4af43d787b50f661ec4937887525661d740f180c708a610ec0b7814b1d45031e29b80c7081e039475141e384be3a5c434829b054621ac74c414b8a6e52d475085690f5a17242c8864881cb14dca5a8ea10ad2133a063c50d0bba18f46e940078a3a146c29b851901ca001c0a5858f0a3614dc28c80c71fc652d41e340c7843a09ac149923f0f5e1edc3d987b10ef24acc3ae81e3208e41146d28da91086186c1d083db20720f4c1ea84470892123c24e849b08ce12fc22e812103fe159414584ed0336031c2e5858b0f590a2e25e86cd000b11cc39c800505151596275818f09e512fe823845f097e15942ed86d90b1313ac2798567831e138225fd047097e176c2b2c511099f519c2cc44bf9b4a36a436c84eb09e6133c1f3c1c303fd078e202840304d60a4c91f87af07b612f4421861b07ce11cc24783d503c50f9e1358293247e0f6c27e87b70ef20014220903b207a3684265844308ce0a2c1f3446781f611721f3c739078b12ec33984b2851702fc0cd84f30ea212ea0a5d04b08060f6c2209040800f0e8404d800720d63fac30d821d02961ebc3f083c50b6240041f6901505ca04a41668757069a016414582a31fed0f160a587b510ea1ebc93787e120c6087430d8db91b6e026c1d087ad0ace15942b4856b20820f4c21d83f1097a119c25f875700ae13ac36c83c509e240521e2c2e50596192434486870e420bea0a5c26b0b1a520c80a400782963fb430d8fe7078a20bc415926f105a1dec42483db1fc20f54247887b081e16b404d83a1000e1ea42b58fd707ce178406284698db252421f3c2911fb20a8c1434007800e088c2398fdb097a13c21e2c16f08760f4c1e3414b881e026c1358293247e1ebc3db926f0ef2039e0b794790185039628e851b0a6e14647a88f3b1ea6052c7a587af0f6a1ecc7a68875256603941ed8f4681cb493c1f383d307aa123c24e80e508823d22072c43b108649bc30d821d074216b43d680e5097a0fc4002847281cb35f422484eb09da1b642ed858908ba192410b82e528360b647a0405d8a3a146c29b8519004e003c006800b07420f1402e80e501ce3d4479d8f53043a186c0a587af1086173c7a485ad0f5a15a47a383d5091e11a42358f41097a13c47a645cf880a12f423583db091e0f547a343e784d60a3c79f82870536) (q (ReplayFast.packedGroup 6 0x4fbe01d8236a7d3227434551f19e6a47641ec91f0a7cb084c2859245a48a03fa9efc7e905f54f769058fd1081a47629dfc7590a054ef609b92aea76300cca448777247d4a3e359928ea75306149f693fa83571acc2d14111845a044475682e31de506a60d481cf035505fe01b923e82f705fc0e8817aa747075c0d24f8b85ca3e2a9cbc2ef272d4c9e9fe932720894e669fe8e0b03554e5e24586848a131d04284538983960de29c3d3870c2e31bc1968a90a70f4e1c19c832115414e1e669831f15d14d9655c83391a0943068d98f0307ba461a848c2e71fb13f868608fe105ce42429b1c7470eb54bee2ea8ce6a5c3138c38547d58faa223a966c19706cd3cde03a8868977717542eb8bba9e2b04447624f0f99121ef46564f079e523c3c7834f0d9e2a3cdc1eb8f0ca58f065c0c78376a56301cc24e83d4a55f0d5c16c52a9841e19ac0ae87470a1621943c987ed113a3ecc0bc82e70d194a8e2eb80bd1ea14a8639e863f0d194a560068015011d4a3e3558560a50f1d1c93fc20f0a15187e005861ea4c70cc45a7525986722d228dcc045237149269d1883ca48f3af485683d9217149069cb850aa26b1d1489a523586b60a223ddc20d0f75483e60085d317e948261e08492a40705140bc51fd9fa63d3c1738f88a3eb05e40eb81a0a3df072c06c51bb87b60f748dd51e18d1248ba8dcc1c5029e034e00e80d289074804241475b8eb6142a583c145160d466e3358690a26b19ac3068691224f2274443510990ce220430642b18562181a883c0a101ad43e609982d6a1eb2d6c5db85d917c1431603583d2859b187409282cca16f0494165509f841e4ec2849c20f250d41c61059246a0cf081495748b98b7622e2711c2611c45411639f94269e7b15cc79e46858a961a126bec53f1af935c60198d709b9b00dc6e64da98aaa36a2343c0350d0d052e10e814a87cb03a41f25041830e4e1a283c4f50a0d1dbe1c0876ea01f0a4480747e5805a1f921fbc4e507ed312e1038c8a9133138c625485f87362262110c22110bd216e10e885a89fb13f4920503986e60de40c68366a01f02642d7827a9fef13142024ff580961f020abc12b02ad3f8e33f93e89faf153c35393029f7715cc2ba873880f715e403d4fb38cd60be27c2c50b107e10fa06ac42f003a003c08c81c101a93dc617482ed1d893d5e042832923813d1e03983d09e8307bc0f581cc88f3005c0b284789e7b16cc2a685349e3b15ec1e9406f80de07fa76fc15503993aee24590609d573aac17282e320853aae80482ef22b53a8e751917705de404a751c2e505c641a274dc63105b13a6628080ed03fd320e1068178964b2c9474c8c8302822ad274cc14702862a12592ca27161e05145924e978b8602b427484e708093a4e2fe85349d0f175439f86129cf3038c2fb843e9cef106405584cd08091a1601d86849ce702841444e638e4e1cb43854e5d830a157a728c2090349393610991d48abf08240d343bd8abe0ef2165c61d059538fe3a3820f277e50ca71ec04924b138361748b4890f31aac43c4dd38aaa16e46d44dcd85d208da6dbc03d00d24a526dac35506ed36c62139268868f0bf41a34da98e0a17aa6d2c1c527c936860e281529afb09ac11b43e780820f9a6bbc5552919359608992fa963b088429c9480931f0cc49e98178912f00740a74895833613b242ac20527dd1f9e937816e849300fc976815480b315ac02c826504911f9629f92a28fc714fc91f47c18392055a3dfc5b90511115608f84548f7b08543ddc74f0f6b0e443afc75f209d1d7627f850128fa0f42027c55f009e1d723d8c11f08b51e3e3048e5c8f1316e42f54771a67e184a3b5c53f006608e23b2c12f05b11d866ec93df111110de0248557086d1d76213926c8eb74bfc34847218ab61ba602692508d0f10341d8468587624e24a58464da97a205a324c0ad0b86101a323c12f0c4718b416c461f802a034a305ce630c1313fc25945d1801a146c93645cf86aa0dca2e5c35506e116ae01d94490761166609781548b1f03a49d4458d8e0e13ba2b1c1c909d91456104936488cb11941c845138e964c8c286d33f0c2913c60e8850a899f046c25fc395058911be3a6838e88cb4d8c403446381f6116a1f3c069011d0f1e03492e286c704c423e423f8ab208fa145c7410dd108ee3a186c32731078e2a192b0833f01d458e414b8526216a0a4c28d1db9044608882e505ce3a52088ce9b05de3aca02bc52b0511010e0218057018e109c7994057818e10a408880c7029605242b184890c36049c021802707420874177854900ae52ec95e87af0f6e1ed442187ad047621d423784710b5216b42d5928f0c9e193427c87bb0dba19a43ff8d6510e1015e2a482ef043a049c0218027001a002c1d08057033e3cd42bc85771d9e3c4c03187610136105c78d414b82220014021804f004e0034005814b1d86015c2cf8f34833f122430d812710ea21240cf40578a920bbc244861b024e015c3d787b5108621d40cfc46f0c9a123c34184b71e55052e0888489018e010c2a0814b2976109c793414b818e0526021804f084e3afa088c0c7084e01340218ea6818f00141da40c58d9a1362059c5b90bd9015e177821d10b60444146825f1dba3b3c15182870a4621a2003c5c3080900160248043009e0134013800f001a002c1d5845f0a6e) (ReplayFast.packedGroup 6 0x3b2caa1826b04ba440273fd42509690ac62be82b09cfb154c2cf4b8d9cf63dac7588e7e84c73a3c1318e7c864f2ee45d2832717193b3e76790a7210a3b0a767d0eb210a096c76750eb9e060974875508584ce098483c4f79a14e3e6c14691189ed70a4c7b5425f9e523b2412f8ebc9d630a44aa24e7b9d6239ea7b5c25d1ed53d867bc908505223d82758c29105263ac2882d12d1f920a34868506fa0de441486d825d1e6941be8378ec304be3b3a837c26b20dd437610790dc8c27184c9bb554d8c260e32aa5c2092a93083c50e4e859d0a0f5c74751f387ba0f648f9535798261ef46164613a6ae184aaa3cb4f0f7a2d62765cecb1d7e097c79750ed84ce0974876507b84c241eaaa2cf6504ca3d52aa1d0d504ca41d2aa0d0c71fce122486c507794862ee419f8ba4a0df41e413290da9d9b40648148485203d3abe8378ec71d823abc1318eb49d8f3b1c134825b1d993b1e7638f00a0df41bc136826104ce41da837d0e920de099485250e984d60974874553f8afa0aac4344ec784be3b1a8bfd17f0916121c8d1517fa31212248bf553d808a492a2afc2090abd54ee2b995398a9a167a873cefd2142097487350e1a5ce2d3a73fce7f04ca09ac8364e7fa11209748704e7b9cfe0a3c73d4a9b864e2a6a7b5c28f1ed554de146913282933a440a48ec29ef30a3c7bc551f8a8a14e486740dd889a037290ad22f090a48525ffc29317fd545631b9514a75b16bc1488099275a030aa7ed51f29f914363a5850caa1f0824a874cbd865a32f2a72c32d29c954ce3a59532aa0f1d2c1079390a9fb541ca7e5535a40211f2a99c5d7272154c613c858eaa5f4ad42c8850caa5b164430a552b842a239e10688e6a0a3414424290309ca3061472846138e9a184a99fcfe9267e1842a94c2790539549e1ec8faeaa4b1d2c9c8552382864162a90c74d0c1e4d5c9bb53b1851a4ec2a8fd507041a081c51848b391661b9207cc44b01f10ffe2dd844307fd3ece7d981d706a1547645e94248497018c125551b8ba6511aa8cc7dd0fdd545e2d985e88dbf21dc36f551582761202a89cf0507b24622a33c06328cd022e01e808aa3eb080c0a091f4a7cb1d1c040938f03ba4f92a88cfab07b63f1aa5ec72d0e6252f2a87c1830abd4abe8c591a707ae460239ac7370e6a1cc418b81ff255e1cdc39a813328e954363a68390a48349041ef550b881a40d2a84c62d05ad1d263a3874919fd541e10a8209041e289aa82ca9300a5540e00e82d8aa031d2ca695365a6ca3222a7fc57b079d482628c9208a887479c91283db1e4d4c5e98b9442a1e715ac87954fd956e080c59354d18a9a5342904c51b0c0d20f62dd840289e30f0421f883d1072214c43084f124114afe39b873529de410495f54fb826e0d5c1694fb78cd20f047db8492a9f316f414354f7815207faa7ad22f05d64342a79ca3129e3051c54754ef8b7a0a12a76c5d50bae325aa75c14316fd1ff61048183256a1ff41a75307897612b285ed0bd03ae050c98354db8e82536a41fc3c1107e142aa74c5730b3d20fe41f9382a9cf0ccc3de53a38a4a14ac30348058282080c1c8880510121e4c3d093a2a9cb057433588a0a9c70cc430b54e186260c440b38868a9bf1d040a094d2a9b3536418b54dd83064b22a6dc20f028a50f2a6cc1ef06cd535e113822b0621535697f868ea9a7080c285886510c61e4c45393a3a74605e29f5d43903064faaa68c5730b35533e2d985ec9d27180474954cd8286141498ad31502ed40ee0b594cd284940be817903b07b23a92428c8512901533631b8316a99712ac253816907a54c5e1d483a5094d24be496892f0a6942f61078143262e4bf271fc15f1c7e3e8c244943c89831b1c0c384c0a16342f41ec90b090a319a4428889b0d2153262c8859716b5531e5838a5714c6051c50f54438be612b27a5c62b0cb91a4e82e94431e951a3e349870f0d1d3e161df8f84a98b138c26f54c38c8a051c24654c18cd6466c164875b113607443f48fb28abf157c282548d895a52342535041814a0a1a41dd2e509c10f96820883b07c952fe0c18e50a97b13840f784aea977051457d4f5782ba3d5aa5cc20f02ba4372a5bc63d0c7e2a2aa58c6e3116722cc0d247bb867e1eeaa57d4af067e0ccc52b54af94ba0ce45f9547f817a51faa54c4e7170d2286450868ca7af0d541425331a66206a29ccc1412731437698b8504a12f05ac18b4eab82824ff443288630f26229c0bb81d71ca10a2e9eb828a9d473a8c75583db0221382e7059360892305842484b39a12e2ce458d50978282050c6514b39828a2ce2583d097160e2c0a84bc14102862fe27f0c3430d6d276e107820b13b53c563a38bde9d473a8c7f0909721b9157e705855e8223044478a51358b2244d284bc2e705de425aa49c36b05b1524610b8e98a213083c884548d82ca120276fc01d03163b7aa43c15d271952060af9480a6c308249b0548589be13640c992e4a6a305049a854838f2e320aa40c3c10cd2124a7f4c74b0a053f867518fe89d573aac7f0535184064d440bc4fb783ba10fa783cfb71e0d42ae1ee83db215551fe0a081a8a8fb00ec1d85479825605b2a3bc66b065a1a42884c74b2212142aa3ac13703fd3e4e8be8f9b1f1e102c7c954719e6a3c642078e8ea8cf15c41e4544988162222a13c19703221202a02c16b0629))))) (q (q (q (ReplayFast.packedGroup 6 0x1d5415c8a790bf21b64adf8377148e175439f8153053a09dc16888af1102165430742d18cea175439f8a47151608bc36c88e111c6411437293fb0c721b0456886b7258e0f0c0ac836705a23cf47f582ed1d710a7614e87d915b20ae453c8a631b7a1d541a18675148e2b5439f85f90baa2a2c11787d5052a161c3e986b7115e18e48224dbd8fb22b6456b873d14c60ae453c8a8b15aa291c2fc85d5045e164c3ea47d985720a743a98a4714c656fc3ec83430cea054c545822f15aa0dac91e930d1b7a05649e686b6a61b0a0c142801d2b6936f66de8fd920fe447c17686ef211548f6adf8a2d06d62aa40c18a4714c62a2c11781530cea0d0c53c875311c2238ca77930d2a3215cc0ac94e11fb241fc16382ed069e422c3fc923d0fba163c56455198d6e4f34844530d8b2a291a3eccad715aa291c2c98a790bf256fc516851515a51f5614a87d50c1d0a7656a87d915b2298c54e8a8b148e0c7411795c92a321c6c2ca95c5048a0a74986826eab932a2c16495c786d62aa2a8cca47153a2a2c18e95192b8b0ae453c55198bf20914a8c829c8fb3298c56a85d5153a291c15c8a79048a17e414e87d90fa20a541178a8aab7f56fc56a55c3a23a12cc35d55c18a32149432f55bf86de2b641b48a63155256fc6528a78ab7f0dbc56c8a63057226e49a68ad2ab7b17dca9252d98e964b62a7bc283014a53daa8cd51905ed56ee1a186750d7905d619a807f041605040ba9066ab7317e428953a78e964e9c99155b7898e11ea8bfd027090e461a766d17f1d9956d6291852b05b253825dccbb90c2e0d045bd4bb9866a0ce45dc4977aa2a509246ec97912ee009246dc8dd11b60092aa8c59304e54f4e0bd820d27a551e65588cbb063e31faa3ad47903fd4f7e1168fdf229e0b8c81b4777806608e43bb80bea337148c28d859aa24308a4aa850b39fc60fdc79b4f5d870e058ca3a889b8cea0c4a3adcf5d224242cc1468fa683a31d1c2cb832b048a466c3ad889b03a24f7a2f0c5af0bc156ce43f8dd8ab6317dc3b855af89fe1404ad255ad8d4e12eaad5c11f057d459e2a685ea85171d041454127824e11c6244861b08e140368b39017090a40328b3c48b090e459a950ca4f15fe05045c24fb386420b2433586c51f66226c9504fb38fd21fcc7d95373810205da3e5c5a526e61f2aad4c673094d569e104935eab4b15dc1e7559789c64fca0cac1952b2d568e1948bbcab0b5634ac284dea7db4fb437155a182823282acfc5550bd11a2e2c8868aab3b39642438e26a7cf4f9c388559b8ab60ed2accc1b102a1499e27b84f91c32386c6c2812908e6499c1f55585874e1554ac2559783260092acace1d090a394c2628e5aab2707dc257559183e213829c0c1972701563e27b84f51a61563636886d30a69562e3dc8d70912f003444b558989f613d4690558785460fdaac2c5b70a69560e24a8e2aab034edc68b557f8a4617b2abec2212af70a6c15f4d7d85de35f21f5c4fb09ee0faaabcc4f709f2186c2355577802e4b92997c4f709f2121430d8889265e11aa1f4c4fb09ee16b41f4557584d237321f5c09b07d555ce27b84f9024e11b2a55c13100490fbe2d683eea79317dc28a4493a56a4f24249408d808201a4046523d8ca61954749511f870e19d439c4eb9845e17548534007815a001a03ac0751d71447633986b6a163003ca5550aba47a09627efcfdf05de0b948034ed5a23a447c1ed8ed49f573e847d583d71f8d3e1e7b182e51f0d3ade75b90ab21613ae62c183d29d6f3b0475b83d71d7155c604280831361500e1ae94029fbf3f7c173908eaadf18c416a462f8c6618bc39c556d8af2095a313c6290c4e1ce2ab5c55127e9069e10280b7034d15762ae865eaad31b3c1b3533981d24ce2ab3c8a710060e323dac74d042a1ed2337c6710cde14d2ab2c0e524fa05ba3cbc7972a19558e1fe844eaac31d44385555f8e8a50d44328867113a2204345871b0c29557619f9238a123424483e555b845e0a62aacc4a300e60f523b0c4110ec1555e2fc80e1266d532e28c851d29965234240801707a555562bf8738aa27544c8c955538b222e12aa8c227056d553e96f82b6a88b084430951278b2217e489394448c4317e415086212a5b1d14a964fb78bee1d142c88615110e22344298fb6aa8b067c15b4fb790823eda32cc5550cb217aa7b0cf6123b5550e2fb8612aa7b146429185eaa24f449c30a53a9840a02dc9d4552f8b6a17aa9bac7452a5d0e3e3a69375071d54de2bb859e8b3b153429185b5254a167228ac74b0a2947ae91683db23d552a60938125228d526e2b9949a8bbf110c2ef5081874a4202a02c74b0e82341a711c5950c2100ae0158e22856316f41585383838e54f23a4c7450e9140ee33f903a8cef17ec9c144798cee11e26bec02d1af935c62a28d70a76f1b34a544f378cfe50121fbc5831e6d088e36983f6810f00c4043409d8446027298ac389276d332e30282bc864f0c9c665931519c9332e191833d19954c561958cbaa25b05ac259450d8a1a4ad288cc4471e3942062bd8534a0ef41dc88c908119c9446619e834115614416149907ea203083c98a508186762b127aecf5d05260a448404f5d9eea0a3c7ae50eba1b654dc7e847c98f9209d2303c5730c0d421605584d303313d86910848720d13b2e7b091048ee31d2c3b88fe89d63) (ReplayFast.packedGroup 6 0x149c1d2859f1e0d25ce2a5923e92831cac39186b8849715c4125492b87160b12479cff323a2417c24392168ed325c4a1289a287cb12ec78340db87ca23cc8b2898d121e250400f852d0746004c1d383a9050e24ac3b48981270246644b9897d12f2036c13c83ad017a3dd23b4c90f12824ca44bd80e90bf626141f288f3041213d41c083a5075206142828861107219dc3b483c102b625fc25789890ce6262a994c98507ca23cc1049329121e2504228898912f223762fc953287cb2614994890f12820f944bd8451131225e42fc892b0bae1dc21f2d165131a4d84487894101d217ec1d39165131a4edc4c089852652008c00d801f00260f9446e92491312171c3a5892b04f24eec14f536186da25ca8ccc4e323314ca648782c2a2cb45944c485d5125545968b28984a64b084ca04850aa2cb1d048b2926da652140a8b2c3a707521b148b252418b2a18524abc4b3078a12ba487d241057224ac28f83a30a4e0e9448791c5023e167c4ab8eb6a4930e8c1d380cf09d210e24d0c36f119526463a5818502824c124b7c3a5075205740af896f284a26824b3c99106fe50944b348c78baa511a461c8c3284a231a920d15f08b524ce8e283a3074a24744998963045e3ada91ec8f1284a23da8f0d0d9212a0b848514f879f0e3f3a8ccc3a7075203124abc22f12ad45c643387832781262e9ba898aa2bf18148af516592e61b0c9c08980a2c3084c992515f874a0e9c07b844ea2bb48642439060a2af1a9c9e34997874a0e9c2fa85f7089e265a8a9c0f7233107ee31188bd026e49e20b3c3430cea0e1c189831103f6059ca9f8738a2a319d418882b529c13e8e0c182090e8e4bf4432886110c622743f988a70842069416f82e71f45452e2aa85eca16b42d48c482e9206d452639c84d10ee9451e37e86f10e71451618a857f0cfe515a89cd2490ced074633581d0a26b060c05e95a6a217165c92050e384124caa7efc75109661af202ec41700b91db67ef876c97170cc418f8b8aa12f16cc2da8738a11f057419691c0a0170ce45bc428b8c8a0a2a79ec5550c56197a776cb391466051c5484ee98ea21af2773c13b251531be271927895b32b646378325063e3222771c7310e4e1af273cd0cf0d12434a73bd1e1245537ee3aa95ba9b7b2f7c19c8b8498df2a4418d8ab895b331bc550833119892b5e383855c95a3217c01a93e0895719cc2554ab58136030a54ec29d1569031e0639268951716e47394a2da56a219440f942291c323844e78085135d23860418081146d1f5633f90968edb4f7c85a4757898a54522b1d49f12b10e762c887d4805748042629535145a1264295839c800b00ac2088005081e4514204933d1dc60f6c8a184718882114a200c3db1dc50e7673b81fe80571044002914b081e4514204914d0802401c01590e30af2167c28d855311c2423c149885b0f5e49ac421839d080a3fdc25e94a908e2451a1cec40f082200148a28015015a21a4885829b201d04262df84cb0809018e220807480570014208840f228a10240158445021e115a015c005082245348a5840f228a102454584430056442c00384cb1c6e37ec54e402b88121044002914b229a100480380310ac6450c5458099081e4514221824304ee0adc0158291021100ae031839d043e1d5c3b695ab1dc645240d5845d227203ec0154109a95213140848895823e1172084c10908b91dd6317848082133b8c01880fb112a02fc3ba8109005644e40d591488ac70014208840f228a11045454401882200142b1914c814f029c2228400955309746b84563800a104471b8dfb2296103c8a284090ac6132c4718a9d8b46178c8a44a8b8812114a471c44308a5158e2088005229610242b1400588124c74204800511c64a0480948e3881e102447183db000a103c2048a8b00ba4c748044a8ba63a402a02ed4b5088249b4005800d28f60f4a02ac44107a500162048005001e49a2002ca9d151601e420483bd027a103c20885c7016201549408aa9076a566c934805d000a4572564c55b0cbd015654e8a8b081e2aa45458409027a103c2e380b1250201541da8005881252d4934800522ca0f6c8a9405580f20ef48ae83b52b3601549344aa988124b94564849515522b44516928122c12b4694091709593457c516916895530f6c8ab8a2d22a12a76204851d07692a2e204840f11c528b6262848091c70ed49ea92690a363bb4773800d000a3fdc77448e18a9e15448a74859865a44d23f7d51d0c750d3e0c1886110c61fcc453936105220d3a3d6c51b0a56197a165c4272639091e3f0821f0c3a04943d68757048e0b2a3f5c4ff27551f7615488688fb304ac0aa4107807e52aa080c10103a6041a3eac74b29810dfe1bf815d0f351df6071877d1cf1130e285885909851c569bd8183282d0a7656a829d14c50b4638a8350853b2b4c14e89b92b7e4dfc516429d94c60ae414e8a7904f22aa41688ad706d62b64545865b296e0e5456c82d115ae2b5452385d50b260cdc8db91b50dcb54f498442d185720b4456c8a63053a29e413c95c685a30b4453142f78e7e546a168cad5072a291c2ea873f151608bcadf8a2d0db20a7413b8377057229e41688a9d063a09143ea86e527f61c543608ad1258e0d9c16383b705ee4e043f587ef0fa21f749aa9339157e0fcc56447d58bf222bc4408e8685a3)) (q (ReplayFast.packedGroup 6 0x44842fa82b90ff224c4494874b26e2201c44092408ff34b9c3e982d10f2e03ac89085f5044e08a415c811b023e08942908529130e167c5c68595221223623e9c2d10f2e0ae4973890c8f4f098483947978f2e0b423d1cfeb05be42623ccc5870c291e5e1bf845a8e7b55a41b8468b8bee5532047c20d0676023a31fc0110a4249421bfc0f70c0a4482168c94d06fe0b44979893e86ff0b4449f821512990b46491890305a224e41bf893d072a18fa168c39511a608ac11387d5128e057c1bf893d00420894114801113160c444a8866305a2254c1b788ed029e24d4491818302820ce47ee9351051a3ff2168c95105a20dfc49e86c50e7a253c34586e712451a2e16888ad113a1a2a373c73f0baa1b8231fc93505f30b2417c42d1872a24d416889530c7e25441bf893d0456089c4c589390592248c48182f98456089418e822f21190b46168836f11d90b4649a88d305a225440cd802100220ce40a0814f072a08ac112900505ca3f72168c93505a2050446942d186fe24f40c188d327fe1e643f9879d0fda24d41bf893d0306066c010801111a6053c3738319068624e40ae82c905a20be2373c22b044e262c49c8935063e0b240a090048bff1cfc463437f926a0da4476837f12960614010801106d6254c49186c311a6053ca0081410f4222c44a989350a6608ac11285210452250c32f86451ff63fb414786e686ff065c1bf43678bfe0ada167c2cf06cd1da6302883c8bd3061c3638353052e1f4c3fc458584ca09ac839452d85460af2293ca910baa2a5228fc6970d461ce2232c0a326f10e9639887270d690e8e338858486ff08ac11486d506cd069e27084db0d9a13ca06dc4bb1fc5023e3a68464803f15342f4401ba56e3aba009c01306fe007c04289068027069c00d851f0746149c00983a501b6167c04787a281b71da406d837f0a5a21743a5801f034e25e41a1948712a91da6973852c8a6308343cb8c828a5b007c4b0437f803e235a0efc80b2a19008e3a592fc803f21740ef88e90e96140c0ef88e9003e082429881a70f7a036c42e890f11aa219c44088a3134223aa00fc1df10ba23a429881a70f7a243c46a91cf117e1d2c89880230036007c00992b5272254cc43088630b8e175446d9195114e23ac22892492332237c46588e50b1e0a4472e41df8a6221740d388d1121e233c10792b510ca2184431886710da1e4c8ca88a711021d2c29681dd03ae077c0ae815f129224ec8e788a3053e4e44a9988c30ed20a442e3896723ea49241bf452d841e069ca1e8145271a217495a88650f261e9c03c820f021e046c877885d256a219c4408531003e14b4143851f002649344a28911132e1e2c9c885871719233e468890f057e047c4ce8013004605540a288ce91a321740d3874d0f7a08344b7898f028a2672460c74b287d14c6298851f0a5a149c460892e919f217428f8527122e167c2ca80851d5123161ed917a918321743a592e7121e240449285950bf218544468759256a083c46848b387ae3e4242ec01b0026023c28f85270b3e24ca3d3c1a702fa05e40a2891100fe23123d1cef50e233bdc1eb8f0088c30f641ee918e875319b48af41a78752069c48b832f12c10ea697381a686f7113c22d41a7921e069c18c801b0a3e149c00990ef0b3e023c46791c51d5d069e0d3831912f214c4011852705b20ea433a837b121e53821d4c3a9120e0c7c48543a9866a0ca44aa41499cf605221d3c3dd2245069e0d3837b86760cc448342f38cea0c520d3c0db06d20bcc47a83a9074e4e0406d831921260da417984610406069c19a81411242244c48e89010d86061439f88b2834f080c1d483a727020e94a1289690a3e004c9269093121e14b44b2895d126e0dec493895b030a057c0d388c121de241c4b185eb0baa047c76741a781c21e9c0d3446192d60ca418f890685e7008c009815121260ea41d393810a62147c1d2865f05e650943888145066a1e8c47f88f911ee191423090568f47008c00981510a62147c32f892109de4fc2388c96511de25744ad8203030a4d2442e87a30e210bce29890930a3e197c011801302a2243c00d83a30a4e0ea416b82591fe223c418f82f311de40340a1900691e314c401182d72126147c32f801302a225c447889550c8a050c80b82dd249a3fb2849c36b01b50dfe27a83a50752424c1bf923c92cf13d41d283a92126259a90bc20d2a19457e2308490929317dc2fc894922be24ea4bcc4bb12f139460a08e50a3a31d1c97e51318bf217dc46a915f11bd449e3a291269ff73f647fd82e52005443688682e52261473e10993a69167175445951bf866a0d0430b499f8e62113a4ccc5f926e920fe2fd883e92d313e427b899e92930e941d48969284a2662461c3a50752230a3b4c3a50752057c0ae876892770e941d4893b284a252236fc6df10c545c696c888ca2cb03b422748b58b2622d21e0c3c10ced44ee0c293049fe719d435c4fb5840a4faa1bdc37b0702243c49b4fa1a82a50e27bac0b7278507d60fa873893470a4c7ca498d8a964fba4c5c675062126268b8932288e713e427b84728013002441783f08b57152c2d5497992f2047c9778978930b084c922850492f7473c4bd91bf081e3e824c0d13b05ca46aa4bfc43b08b525ee205897a92fb1d049af497b88223ed22eec5ad081617724bcc51f0746) (ReplayFast.packedGroup 6 0x475a3f5cc8712862ada3b6c76d215e265c171900c8cf71fac33d8020a1a712ec88e84b28517083c14550bfaa223a2a82bd0571e5542f631790b992b64b9285bc7010b49412e05e950ea07f542c8254f499e8a3d442058f488127072c049502b8bb2507a754d183091646c2750c8f507a53a7e74f90331d520f6481f4e9f9d3e0f741eb8ea09d3f3a7c1ed902a8cfb40f481883d91d4d19e633e8679004142b62df85a4a157440493f509985c644fa84bc6990d4a1692849d0cf215a0f5c85c508f9d7a433c1ee90aca10f00740b64f9186b60dc2789c35b03fd3c2e37986ff0b493b5e34f86b10b4912967408f8f07b23e42039c07309493b568f891bb1e160f5c78943a79daa421c1d38ed6a10f0f5c1ec8edaa10719bc35b50798ab21e22836c51904ad3fc67f885eaa0af05c482e41a7834e13b2476c25711da17cc0ff50518e561c8c35b41c1838206d40ff5005809210ac8834ff18cde237a7f0c557085217b27ddc62700413ec624e83d09f0704bc01244f18e8e19a42784f77822e042c0ff46c3830a1b0c9f64f639ec63ddc4d8814713553dde0a18145138d3d8e4dc89fb0282272a0c6c217031a07327afc6f312bd3d7617482ed21a5333e6778325199d3d562dc93d6956b00cc55a4ec78e661ca435c492f925e3f52755c63105ad3a6e26b84069cbb397474d8fb1051a449274dc28f05263dda203c5bf080d135626a81f49d2723bc26f4e7b8d9a066272ecf5f217e0a448414e3fa10e3d8c14890d6894b12949e84e318bf254a270fd08f07b651da6f4c21712b935a610780851459330e1fd86d32b22113a3a7c14506621d3ca694c838a9a54da633c35511792e362d2806f22312c762a5947c81df03bc15b49a98546170a4d3c07100da07fa4d0c2e7216d267600e8154835b06b40ff4997a0a241924c3c0a903fd260e33a8fe092fb164c1a0868e91171534445952e92f315543d685ea89ff321c1b58c7680df13fc03748f589fe23d228fc4ff0a3d25d627f956e92e713fc84b497189fe45223bac4ff0ee925be27f914692db13fca3a47d989fe1f622f1c4ff0bc525ae27f94f6805713fc015496989fe3d724b3c4ff1d3518be27f862e8c4f13fc313496589fe42aa4b1c4ff2695167627f859c92c313fc88f415789fe055a4afc4ff1f7518c627f863092bb13fca0d495b89fe4802472c4ff11c9255627f931492a713fc95540f389fe03ca4a8c4ff25d1253e27f92a491bf13fc46f493f89fe49ea39cc4ff24ed04ae27f812a8b4b13fc39c41ff89fe07fa103c2072ace1692241c4ff0c5e120a384c7090eb91ec627f81ad02ad1e3e27f806f07a513fe3d884fe87db18b41f6475d885a17ba305cde90ed51826292851d0b3d13fe30484fe8a032fcc3de8bfa89ff35a43c784ff0a0224fc30583db07ba38c470f8427079e14643ae493f927e1e3c280842708a5253630d8b1c927f56bc49f494b8a4a19724a4c427018d24fe49f8e308f8304bc3e04947801621a23b0c2910ec1251614785e092870c7c661493f9ad20f6470f493d86de0b1249dc5910b2a2c02326d2930072193249cc11b057d1ec628087b0926f17dc3a593b326d124d607185f70baa4a2245ac6690e8a22d2499c325199124c693483b500164a72336c741271d12463368490925f3d441778f66925b3f541469136925717942f3866e925306fc0494927816e502a492c4e70e15248e7ad8f9d05ca3e0a490c2ef2009247636692e0922f41f41489098922b0a4486f439d86420e72489c74b0c2924462f0925f28a9243e3ac9434920313940c789009217153c32f406f80e601ba483c0b726d9240e47681cc8b8702b42e182869203085c96e44c3830a082426145298032243203bc5290af215dc03b802491ff1fbc03a8f3691fb1cc439386b6871b0514198815f29060e3247cc04d18cd23de2bc859e91eb15ecaaa41078e8e083c042910a8027004c08348f180265612477c0132b190656009819491db004c9dc466f802619ba475c013270923a60098e9291cf004c8e648e580264f62445c0131115237e00992a6916f004c45b48db8026467216dc01305b521f6009887c8be7004c9214535802617ca012c01300490086009853480230084008815491a7148446948d59eaa235483c48d9aaf6022246bcf5511ab0a4483640198a420064469c5290b3d0276092861d0139006600c8089053623461ca82bc80370e541a24019844e00641128011003507d60f981f4919f08244be41678eaa059a465c20f26d51fe62a7949a8f2f1e5c76342cf854e1fe20c8c191059d232601d89728c6718ccadb48c78d9a5312461c53f2ae922fe3a79404915b0284a0140ef80260a6c04480ee90bb083c71f483d84065332402c2091d551fe62de92be8fa71d1c85e47a5866220123ccc20327311e5e13390e88b4b081c2d2437f86724aa2187d25108710be605d85d725110b46a958983041e2362044c2d106fe1e5c4cd879913060ae446480e3125a245427d822b044e0e54044836f06d623f44af8975016e060c102837d05f21e944b6815b061d02263cb879913060e5416882b9125a24544d38019044a14842978227002226a42f585d501123b3a3ccc797134e24ac08f811b122a239c3a682d106fe1e5c4cd85f70fa60894113822926ee184c4038b8d11021e623e9c92d0f2f1f4c168879701d6))) (q (q (ReplayFast.packedGroup 6 0x3b2ca4d83550a5a262c5c5549d9e8a15342f5859f0aea3c2aa4dca53149e29345228a410baa08542fb9520a933295c5a4832917dd51d62d1943d234d509e48682d8a01751d4a13900aa1eb2eec87a5091aa1a0e443a48d469ff73fec84882e305de443a46fc67511bd45a68b4905905c6433246fc8e711bd472e29591ca9f173f547c58f66a90f0d741b948df8746237aa42c147028a28a28bdc2ff06ae07fa5bac74b0e7e34d201bc03704710a5e05e82968e67070c0db81fe8e531ccc39486b4837f06fc0d981fe865b1cc48bd432b8c2e0cac30b8b75065a28ea9fdc2d92746259a486c13312194f9e33a86b4a27b2ee452150a5947a0c6c5205091a122422a195c341065540fe9f393faa05b409485282e322792e2e19a8b8a9e933d2481f840f082240b2a2ac55512e61bac2f543a3849e0e8aa0fd41f28a9520e5bc87bd170551f6377865ea8f74f04a1244d589aa4ecaa3acbf314ae0cec5a44c459922324c54388cb1889515e41a88bca8ab2a1c19d8c7ea5bb54243168137826e04cc96e82d4a87b185c2cb9552a87316ec2024b97a37e0c7c5cb542d8b262b12a13c335065e297254cc335065e0c7454c525996ba496451b54238ea21ada75dcebb23a5507e19a832f15614de63a99378a15b4e8c31345bb8b7642b2931c6cf0ea616922dfc5bb0b7e3b5a805d263146d3de619e8f792016506e19f94e2a017402c5d75417a1d20d12a0ac1532a45502e18b8344984f25847cf4be9984a309c52f88cb17d150265fa8b51066a297a2e0c5c10b7a425aa02c32f066a2a72195c32b1505500628c9498806f00ec01b53ff9e8a007a9f3c59727ce34129fdd3e717593aee75d9232a7371c5c9cd53f18ea2420a3b8c5f90ee14fbe7a291cca18b1104a3d90c4a7db07b42275121870e44825e8c59d239920fe5e88bbf17b220fc5b74f458a46146c2cf4037806600dc7a253eb967e165457e4c29906a0dd2608c72b0e461ad2604c8cb18111eee6148a5f18221eec612519d8ea246728f3c5f92a0d472e28e85ea968748948e583d723cd24ee49d8b430b2e2bfa9f3c5950b222eba965d2cb12a14e6628c957ea5db003c9765203841e480a907d4ed241d25162a28944a68f1d349a34761806a1d82661c635273117f62fe8cc2883f131420f851b080a007428e8480a7c30d5428e851b2a060a224a8c24312a100261cf8008a7bf080c9f353d98e8a50b24c7c20d131d21763a3885ca68b1d149a24dbda37e36f22b1c2910ac516762d9859ca7af30943de8c10a7874f0c55b8c87066a2eaa9e8c32f066a2af29e1d3c306620cbc52653c3951e0cec5c153c18c6e509c45e48eba9ae23aa9ddd183231a0f6477f518ba3023bf41ec918a8fd71fac192c325151e0c6c54f4325864a0cc4636493392662b028cbc40b232d243609b81fe9213021477e4905920a242418d890ca7733bd42088f0288f30b4c23c82d4a3af083c55851c78822103478d4997a3ae250c8e38996a767256c3ba526d8e8249b29d5d4af14d6538c60d467b8cf616929d3c04529394676337919d0dd616929ccc35905a94e464d38868804b032406680249bd30de46f48372a71f131c27553858c4e4f1a9bcc6cd0b494dc619d87bc8b0b1ef4533425f84be161487f825d219d1cf639e8378a6db0514609536ba142469c1358efc8c1700cc3054ec984ce096c7644951988625429b4c1b31eed4d8647a9136a6bf29740428b4e831b06341b95351899613aa1c6c20d07194d2e61292e718214d260f780af0be5195e2aa8656a5d3155497453299dfe46b413590a287870f0c2775315949a2eac1928b92a5e729f41228a9ea5df4b9c68852e98c4e195a19ed1bf067a0cbc19b8aba867b185c1a0833d15094b761c281fe9efb0a3c1498f7ca5b3036c25c4947847a494c28c8946a59b125485c42858b820a12888d1871f1e0a4488848d79eb60524133826111ae3b3a95fcc910f7a31fa955c67f09694aa62e085a4a54f3cac13390d0a54b3a0475a82931e054a76136826721d642267b28291211149ee141908712d549de5ee92e717613ec60378fb103fd493674183a705223b52924cc7f25ce3242922c7d500ea3f8a882c0750fa93de651d8a41066629427b9cb8914a60ce45f14f5b9ef23d6c14891049eb73d6c1478f72934746a44d190a08ba30a142e88282a4871bcc2da85f082db19cc0b652418416273291ec8971b491db64ec876d13a148d60549234a40302044ef51f586aa0b542958e728c9b122c32651f1894216927afc95f0b3d1b967af86e4a39f15348c751cd8a9a17b27afcf5f261147162ea9206a3771cc439386b89dcf3b9c31d517b8e5645ea8c8d1871e060f648c84f139e2625aa8cec66f0d6946663828555231f25cc2f551478b82451a8bdc5c50cf1457e36a92cc93a7274c18f89aca10f005484351498c76067a8a3c35d05093bb631792e496732ce47768ad4a27f02dc58d49838eaa260a89bc06f07a91a06313865d0a321a02898c9a704a1449610b81cc92cb25444b250b78dea42da891d48508f5448633c85a4a23f01b412b510b94862be40a08b7a9d0b42a484682e71fb93a0e7418e8507ba549a883c34b0629440629292e4a133429c84c9026a1df0f7491550e98ea22582836d253047a002c8364f9f92a2095a741cf9f1f4a0f6c741500d860a16924a1c9970916) (ReplayFast.packedGroup 6 0x2e2c4ea90e9065d0e4e0b086bb02b246ec4a0831b05ea0e4c2498a8f0b0e2a44248933f0bae099c1308527150e41cc8748427104a491a249c08509233af476485791e8a167c2a692a705260a3c745880d1db10e4e0b086bb02b20c6c17a822f1eba4c647f2416186360bd49e687a702c22e0c51d8b851fd2219c4368881101612441c987071711058618d8e770f4e4f3417a8493149a293c466863902c226b48dc870714a5124e198831f17324b6c7718639092616843838b908b430cc418f8b990c721c1c7934493841e0cc45c590e91d490c6e029823d063622b435d431b80a608f42498e3705ea1a844a0831b17061ef45bc87551ebd0c6e02994e9047a428471b831b13021d543a8938906e60d54a4e8f5a8927014c1d4d0e711ee4daa18dc053047a428471b94e90d2a25048d5898112c20bbc31882d7025e408217ac31b05ea0cae45a8e5f0dc90bd618d832b279a16844ed87a702e718e40b98617170628eca1e8b850e8e083c93f937510ca1c6c9f441739ef218e40b982f514a2293452783210b22557c51e83a913590bd67bc83830c720ce46de8b9717b619fc79b8fe31dce18ec10782550c464ad4431886710ee220437392631ee505ce7bc817314a229345278a490b22557c89389ad057228e20b9cf79067236f45ed891f17a6083c3a5815f256a21844318867232a21dc44086e71ee60dbc5808141215601f454682b906d62dc40b98ba30bf2547c2e682791c6218543fe82f507b6124a4edc5a106564f3445645a186360cac2d093c686370c6c8d248ad80a63bf485091a707ba460492a8f9505260a348d48dd322251a869e686958d2a1a842a78e37214253a449f88ad28aa46a2456c293051e3e54456911286370cac18d87a7a79a17f63d38ec904ce09a42fe8f288f4f3af41368261219e41cc2fec54f11ed0ea615c90b286370c6c19593cd07522d245c18a3b092327440408ebd01022e143a5907105260a347958dd31db10ea618d88d906564f348848ee325b61e9c4ed8a4d135a293c0b0c21325b63b8c31c932310ca218c433885310ee22043738a531dd2195487486630ce619bc5238a3d14924df4248816109260ea4522845f077e17f452546e78dce3a1a4edd2db1dc618e44ed8331063e2e647aa8ea517231d546fd86bd13a619cc0408b9105d23af2884ce770655228e2ea861086370c6c5a48b8314762e14107874b256a219c43688811016442477192db07262e24874945b16fe0dbca0a8af087272e14451839316c20ae45bc5109970a161c30886150bae17dc5bd845116f90c6e19586391cee3b8c96d87a7221229348dc8a5321d228f4523831b14820dbc50e8153028e41628dcca4f264e4b9c50e8a4106d20ae451f8ca51471442696d8ee30c720cc418f8b991e4e3d5618f90e917162e3c1b7941515e52e665cc8baa9e4f0c7c198820f1d4a37ec15c942f172a26c45b14ea5975a2ec495a85d510c6549443b86e78e2e1b9a73bce370d2a1a842a794e90b4a1824a3e4b999bf62e4a195cb99065608d472fc053047a4dac98190e6846b46ac3728e5f2352014c11e90a1235638dca3a82ef1302408409782351f2a0a3488987891eaa0d5437f82a712cd397e3728053047a42841498f95023646e481082ef0c2e2e0c51d93e513a11b965ae94c90b46469a195cb991ef20cac11f86890c2e165c37295711d491b962d182b91e52099c1308947219d1a2645a949f1ced08fe7bc83831cbe08fc30b89d114760204796868907321b94794423f9cbe29ac5468a510b46293c2c8823e9cbf171c7bc85a30572397c5c18a3b287a2e148848b609cbf29ac11f85c71ef20ae40b98a510b22293a11fd22d05d60bb4867823f20b505ce19c81731b7a2f6c5b889b18bf25492195cb99116a0cac72f91bf1cee185c4d8859701063a962d18f289cef46fc19b8a6b0106270272fcb99116a0cac72f89d1147602047934e5f973222d42d19498951b0ce49004a6b9e5a0bac1768ebd263e3a9245ad259237e29ac19b8a5686572e642d18f79293646fca4f8617065650f45488e7707320ae472f8e610a4e42cc537870b151a17e436088b4a93f46fc2d18f79045e0cdc57485951e52433c13082b9128f251c87f549b9732168c7bc94990c2e2e0c51d8b850572083c4cc8b60a9333de41c194991ee6398c87e836f0ea616943668bd714a2293c2c8922497af0ce46de8bdb160226445eb5499a0ae294452785d51ced415e6de85d529ea4c7c82b4b9997324692763c5512a6d2e6635d8ec723765274a4c894123761e9c35d81592ac22e64a4d95711e4d526e5c189d1171228ec3a0808120e23af41498f2a97332504ab0949923761e9c35d8159173208bc8664b998d760564a7a894123761e9c162875512c250ba5c8c31f01022e645c98b910e82057c8555499928246ec3d38ec70d765274ab0832e8f4f402c3aa896129320c763d38335063a29623d3ca37063e2d2a197d1bb0d763b1ca4e81590b0e250419787a70eaa258415c87d729364a9c7648527010a3af2a4dcb8317122e1451d8b610baa44262fc91088f4f1e9c9538527067632342ea8c888f4f2e0c9738b78865f1aec0ac858723762504a7a832f0eaa258415c87d7285e08bc3d38ebca85f526c18f942ea9372e542ea8b98865f0de41b9949b066a0cbc9e885d51571526e87a80cf08a2)) (q (ReplayFast.packedGroup 6 0x32f2774c1ef03ee3ba27a6cf4d1f9e12247de4c7181323764638827aa0eb02dc58c507384ca0b0282bc32f0b492e2e31d84b486272e2c18940b98172279a2c2c58514b940ce05c8b5086cb181407b836495e7083c57942b3856641027f9c4431a013eb67828ef5090a3bea7cacfad1f960f6c7464f73961e0cfc5114f6d921a0b4a057c18b015d259666194fb12c93d869de81cc98874164914848924210d8e1b1818f18853cb68f58f2c9eab06ec0d7895289ab126424b84d4870b0e141694f4780d64462772c3d71dc923ce38b952488f711ec479468d8e8e1a32784c62f1e113c9e17e948a988711fc1b185251d2509460f78357062d05ce1218251188605cc45d4155933a05542f9812f062d0d961b281f503fd2da62fc85f716d13c368b1840d1f1906c60de81b103fd2676006899c8aeb15d44b74f09a5e2131c8f88ee69dd302bc29a495f92be4c221b2c1ff06ca509a773c62f08fd2e9e5d3820f2b793b665c98a4d17b22eac0ae85309d93063c26d437b88360dea75ec59327b104e609c9084882b20c420a497585aa4e8c4ba4eb3885a117209bc13705ad3aa6132882522a53a96206841124152a2630b8a89067e320273dc25312a21b3c1218c4304a609448988951002a005c73d4ea184ce09b486a4e8b85da39da73ccf612392414c24290329cef3c348f991bd07b6476a72fcb37016e283a718c1c921f9375e4f480b9161135667dc840b1f49336650680b7165d249e1098926919f07644674c59883213ca4c3c5d90c9d2316052898681a7003c0694523879e0f4429194b28e23316413c8cd888c3231423087109a03125c4b84c6989663a842574325a5ce0c9261ecb9317060c7c5264c239daa0e9c1478eb6965b0c745a447678ece2cb2610c6ef0a3d307639984f2981b020410992f724fd24ce4998ce088cb107423249d7983a1ef461e46e58dca2be405b89d697eb10742dd876697df1254a7f42398b5e08e25ebc4111e112f4e21880d897733aa48114bb39bae4aa47394b99a7723a02462d185118a3bd20f1c5af03c52e5e88b83dd1da52e4625d8160971707dc9a44b638f7a2ec25a9cb6317162d4c55b4b8b86720cc46804b81a3063e5c20891ae96ef1b3c1b84ac5977244f4543833715892d8e30b8c87067e2a3a5a9c33315c92cb68d7919723052c1610289bc95e7084c10489aa95331764362926c951b45fc8d040d78146035a541c98b143908e62a28d59047129ae78282ef1d39292e52582eb05c23aca525cef305ba3b1251ec00b07a9287618d834f28b52796381875c93b7174c76a49d5a9922d742ca8c3e93972d6c5af85d316a11f2e4f28c21160a308c60f8bf5181a08143e541c78236071c6dd40bb93aa02f405d89ca93ab2cb405b8a0a93a725449c849c5a3660f74781457f80ea15fa4c0c90d05ad251e302954522a5247e2ea9524922b4dfc4ef46818cb61bbc34085a480e701cc2274909a44e43341498fc4919b3e1c8f088ad851a44323fecb5916b62bb43fe8b56912f093415e480d8732451c2d247fd8e9644ea3d3c60522a603dcaa7432396b20c8c5ad44d589aa07fa3cfc1cb0c1d1b9e2148c9c8aff3cdc1e78f470afe0c52372c0bd01762712132c60504c91a865d98ebc84cb03dc15b426384ca098c13682611edd08d611a8f5a8cf3107406b43118cf20c4234ac45102421e3a344c55311ed19467b489152115192e133826120e9183e08d8dba8bfb2b0c2ea8ac684cb3e6474082651ed90c3621894a4855f072444b4151a5f6338a08bc399072e451ca3594ef055e16941868f128217011491e81510216045c09545cd858a0af408782b68b43046c8f74527a43a154447b8ece83531cfc2ea80bd03521e7c3d0888111624f6c30744938ca2143c32544918baa1cfc9d443a98bae34421c9c36b16ed0d3e5c590a4865f0a9ca7c432ba2e21842191caed27922d4a18dca9906362a141918a8286370cec1948c6885eb43b48544235a53a05220b9c1af134d05860b0832b02c20bd40b98b49046a402c18e823f8eaa37ec33a8e770d7108d60298efd046a469c1ee93f5230108d6029859f2ad615dc8c5417382c205cc52b89090f4e402c194894123761d544b08bee82e705840b9900b0f4e0c743aa8ff282e7014c11e83a882c3058418d81730c2e2e0c51d8747041e142c436880b2aba2de451d8b83041e185c2d18b85287a3ca49ba80810bf2274415c8b6082e7058411a831b02e6168c11f8a51149e164491682eb05da39e498f905a847f05842d18173063608d45358f7906722a345cb823f243a494c11e82b91e0e002c28c90b307a908fe11a81611b7a3de418d817305ea08fca7a90570bae3dcc5dc836f09c62f5a11ac161063605cc11a431b82e6058418d8e5f0c2e165c7bc85a31e5255c413382610572251c73c431b82e605843448e5e82e7058418d93cd065e168c0b9432f8b4622b218dd3cd0bfa397c0b0c2f502c21aec2c3839306362e0c51d8b850e964cfc2ea85d717122dec27484e315e22dfc5c0814322750c6e1c981610d76161c8dd894106360cbc52692e714821d544b08a3d25ce29045278fe9267e50bc1b5836f147e2874164834e865f058418d839314d61aec2c391bb12820c7c04084910eaa25844e9832f05722e541b78b6315e617e428a8b928923058418d839314d6020419891bb1282) (q (ReplayFast.packedGroup 6 0x222c0b34939858645dc03882ab1c0a01e40b085a30bc6030c445917881870b0c8bb800501850b0e03882a3221e385484d89391de62f4414682c31f192f4670a909b12723bcc03882a3221e0a6c3f287af24d608848b183dd07b6453c02e915a927301a470a909b00e20a8c88791a7228209a495b91411c2a426c01e803f1f1a405c1468e0c84a74adc70a909b007a00fc7c6901705d221aa038c07122ee4cf4129489b8cea508a161c3dd2212453a129cef307ee3ffa038c07112723e32038ccaf00e24d3c779857904a638140618409000a45e49848bd11135030e2bc80c304a632bc16180711136168a061ce15213646a48bc8293005a0a8c8d9910f0f9a49ac04c87790f5e030c0418d70858746f41ca82c2a37b385484d91a922f200b407d8e1521360a4c8de80c30ee649ac46891b385360a8c8d951bd813602648b189a9221d46a62bc95389c2b46a48de915b1c2a0f6477951bd9c2a3bcc90e914f07ba45dc8dcc5532a6d385670a935322ed3856020921d1c2a453a8d9d00f221d385608f8e1507ae456a8d6c70922e546a690e914ea34f047c25f41e99176019400581e90372254a642d2e3202d11e645e942508f10b6e2d2851f279e0b6a639cf3707ee1fba25acc7326b23212029c34b00a511eea6a92868313523423d407783e2062403b40539ef212d40294f619ec242c416c4a3d876a49a428c8a3ca0c7126c9b04cf58aa223da55dc61719ea051455d4fcf9ce6469a70fd0631f9e40c2689c4f909ee344a53dca8114f629fc7db8a7697eb387c5fa81cc9ebf15347af51a7a46a07328d2c8e70581468685c81fea32f105c98e518fa0a21c2a8c6c03328c6118a159d4030566169243fcdd910fe17828c5c9e101062d22039c1f700e5461639484bf230902e605c8c1ea30b1ca487a4c53840a02dc9994b278bee17e4629499f982e338405e8b268e532a4c1ca87290aaa1534549834b068a30441d290e906f11ca64cf918b0bde114438491850aae153428c8729023e085c8c6878f1e0d46360f781f11bd1462e8c285550a9a1bfc707834527ce0d2a707c99f1527047c0b047298aaa15341c3872915260d247075185933e047c87fc39502c1267e162839521e903d629085191fc6096400580f5133e4c5a65bc11f00823852585c3b728764fe24a6c3a112992c264ae90fe82db25840b64b038c0a0b0250fca1f15db2c2c5768b088cdb1d04581866c960f219c0ee93669607077465b4aed8e962bb45818b07010a0cd484f439186760e428c0c74b26824d127f8c5b722953c567f8874b1e293fc65ec874517b52d2e51b8b5b16962d640ae88c08b3b16747f8517f8706126c26b405785a60b5400e8056a0af500c82b5171a83e2e94521833116f509f62d7827c95072a0c7bc4f3f9e7e3d441478f3aa2d7295c5a48be517fa232c5fd4fa1866a4702625cfa1189545568aa8ce1041a2b028aac21523ad44f6656833115c5449e6708ac1066232424ccc20f1331053e02280cf029d3b6698a8ed8a1eb02440b050f38d5e168a31ec63d29aa4752231c033247d03960b780e50876118a166c2e705993eee15193ca9e433eec87991e89a0f3c840218e8c9397445c61c415182a217646834305a1ea272a158c3050561445e3de8c18950b2a14547820d190d40ae38d936281bb15ec06e4d078bae341a542c20f042a2a12054c2ff015207fa2fed02b0bf942ee86a83db2175444e694858f18c1231e463953d1d2543fea138316a173126485c4fbb8ad215c487f4bff8b463d14469854d2a764ffc337896e916f0dbc15e46a58a8a2ffc6b8460192161bb449f45c18ab61a942e08fba89af23d41ea41f58d461a5c4b988b7126a1804375851e8157110c05584d703e944363de8cb098b31ac434f844f1dae02ac62c4d5d87a235741e7497792ee18ea884c42b27153e8e37c86ed03e92f2e5bf8bc3173a2f2c5e38afb1f462f12875d11521460a3c8d750e78bae4cfa867d20929d1433615c836b273d42ce5ec92e7175942960558402999f333c99444d789ae1012806c1490eb60f747be494b8a32252a62cc4d728711b5636a8c589f0f51ec31d4c59a8763164270436185564032054c0a906c2015ca134e8399124b9c6564981921a2602158c2b10b4926064c093a3070939760a4875b07b239721d3ceb7074e0a347414e7788c23adc1758e769ab33e1c6ac90a19d4a103c8e14f87a4b63a947e84f398e561c8ca2a4f2d9efa05241ed8e5c9de346b477f83db231924be146828f125d3bae7788ec305ca3ce2350cf2d0d423e1c86746a18d420b9477583db22a9422e4a785a2a11350ec96f82890da613627c3c2e522d522b67c388ad1c7d3df68758f7d211142162ab80b29efb3df4875504797b22ed42e98bdc960b080c5824f81851e3e027e7c40b208d3aae24a8996870b0e14755483b89d615942c4849510753ece71b918e986330146188c3317f23ecc6074a9b95362aca691c4f509f213ec6914f738cea0c4a750cf730c2d333e7508f2f04d23afa49ad4952b3e1a8c34b8972867f0cfc66741e983e607a2301c73f126904b609695988747180c1d14f838e964cea74dc38326f10ace2de82b29c3f02ac74d4cbd84563e0a476c22711d9091e17382468f631d1c70f41e983d21ec204ec2e7013923c62aa88f092870eac4a1436386c6147423f433f867e) (ReplayFast.packedGroup 6 0xa3c88d40d5a8b2131429580a7090203544ad40f5a0be07e481b853f20d603d420484111ea6168483240f581ea3fb499e8ead03f240dc1ee90690aa6167c2bb820081eb03d42b380f501f64cf4756845703f240dc29f906b0a860a4c1ee93b10b560f64834900320860fbc2bb904d28be110420c8eab079d115e133826b205206ac83440f581ea41340fc9037267a3ab41ee906907de3d4c832842f08b90fbe29f906b0b5a4cf475681f9206e150c149809b035640a413384630d4a463483287af0db2066c93784ef097a0fba07ad33d1d5a14fc83581f9206e03d483483d9208615dc03184411ff2115c1e7825d083a106424a8f5312860a4c2d5456d90fa1ce229fd33d1d5a07e481b83dd07b241a4641904284030f6482140f581ea07e60fc928104024cf475644378a7e20bc93787b910f61f8c2ca928484030804835855727ea4192100c4371ea641a490e8fed052600a43f287af0f6e49bc3bc83db0402410a21bd0690d7e3fb4024811b0146401421b904d200641ac14787e50f5e49acabe456782363d4a29bc5e3129e0582288d58b105d035e01e80d68403017482680b503f3109c83240618862018207ac3dd206d01862f7811b127a0c3202fc2dd0009000e1da851d018e4f54940938b0aea000c7ca90bf09e613ac2b2845300be107c7d48e8907b63efa02fd15300c2313402f80ed042e4594a4884b3217252f202fccb1140a03842cd8984800715d4934800f001a0ed428e851b018e0ef49ea92810006017c22981f925ca3fdc8a980f504be2e220fcd1e31e3e0f6c909405f896615d400184eb09e6017c22980870996110c1e28575196212ec25781f90b4a1d549738c8c810f52f42b3844f0e56564a02fc00324d200341da851b1fee12642ba845300be01860fe8737089d017e2ba800300be112c60e405fa2ca1172001c57524d2003c1da851d018e4f54940959b27162a2ca2192e5091e49a4007938b2b364a049ea80c70aea2a2c6588c97263a0ef464e82011ada3cc475f8f111e5e3ccc7538d6b081e052c149856908a63c5c3d787b708763fcc40c877907921cec001806100be021c0ce88aa840349a400783b50a3a4e2cacd928127aa031c2ba8a8b090232c464b931d077a327485d82011c6640f48f68453081e47742688443152a05c425d8ed71de1080624c848f24d2003c1da851d090214dc98e9281193a566c1ed805b2462399c8309233081e052c1498453240a1ebc3d9843b09a6111440c92b303fe0f2410085110ada14342ed4a8b9a0e48641ed91e4931b3ef424a8fc48b37020c5c4457599620efc65a8a951ad22e220e0c54d29a2166c2ba94008117022c95d806500ce070233cc4172501028e0518678927346c48cf84852305053601c814d25a20ec2461c54d2a7a230c2cd42b3897a5452052c0a50565230e356869b239d222e5f992e717f51bfe2ca8ba88da30a9c30341f383de07cc78942c3858629022cecf0505ca3b822bccee3233911f620483bc86bb19d4986835d06aa059a1dcc9830cea25a4119434f869e52ec578434f828253aa188c72d29b10b0e5d68ba7175508ceae0862329c103be383942281cb1cc439587250016003c0b640c3a10e2312059c01d001a09fc07740958d52168a038c49525c901a612d8dcc800b385484d806921ca001412e8070800b385484d80b30f5e1edc9378779235a45e4061914f0076001404a916322e610bc7c6829301c905fe2bb81311b36125423e851d0da256942238738812b001420c9172800b030c8a78e15213646b48bc854501661edc3bc817f01f6047c08d8ef31f1a0f64149800522b602549d8945f221d05fe70a909b0186453c01d91ad22f202cc3db87790f5e49bc0bf8f8d052602d48b18233112a3bca119c3d928d2456a0bfd1ef22e5030e06191091f19030e0bf80c327aa3bca0bfc42722e5030e70a909b058602cc3d7926f00661edc3bc91ad22f202d48b1805d22b60f6c9409176816701a470a909b02fe45dc0618f8d1ae245e42a680b30af24504119910f045216e43c483111fc243348a7834f131908ce2bc91411c2a426c0618f8d1ae245e40199299051a453c11983b905d2405a2bcc17f22ee06ac8b740b382fe45dc70a909b01863e346b891790a9a01a42bc88c9229e10a422b80b304ca0afa2bcc17f22ee385484d80c31f1a35c48bc854d1c0a0a3488787890dfe1bcc7af40c382fe45dc0348e152136046c92e914f0a9623240619179051e443c0508da5202e373425f91408187046c218830d0bde030c1b7907308b105fe0bf82c3229e385484d83d707ba456c779806b234e321446191408587385484d82c31f1a0a34149910f22f210a484242c39c2a426c08d9005221e0a3c21b917882ff385484d853f1c0a1f943f1846302fe3bcc0138f8d202e07a495b4253807e492a061ca8b17a60db4a1840959f1a385484d91631e1a2ad2034c06900e34cf4779406980e2381411382ab058645dc2bc8069012a45e406184cf1f1902562a6859d261101a616191770af201c4151910f05560a6c70280691f1a094c7798161012a45e4984888b0bc5025670a909b2282099c0168545051e16bc91f87af24d6088413d9163012a10749d38e0d202d094e0348db71f1901a68a080710546443c14d89391de601a45e8825322f12f46161917725d6047c2bc9309058a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x164442c8fd124562e4c05e84b902d62bf44ae83df173d042620f847d086a043c08d82b904360e0c0848ae314fa16542eb8e23110e220c3f6919506ba168c5728fd12456229405e84b9153e28c40b5895d155a0f7e4b5827922650d7621a841f02122b8c2eb859508fa046c08f8a8f045e0d7486d921d047a3b542208d5886bb107c08482b9151e08bc21a8ae30bae11f408d811f02b243440d58ecf07ee1f5c67a835d1cb9042620f847d086a114408d811f05720e0c042870f0b8216542eb848f1e563a447118887103e0f841ef83ab238e0efc79885c3088639742f19265001a04222e0c47d083e32b41ca811b023e0ae42e0470f810a168c2478d470682165c35fc3951e01123e2ca85d71e69107e23e84350236047c15c841f0b4627542478c3b16b2299c1a08085048a51c4794844125b1123e20f82b9091e28dc5a38b5b13322d72247c41f13aa168c23e84350236047c15c86e50d7e0214a388f291e5e19ec96c441f872a123a122cc3917da299c6038595010a09143e287c7232a1fa4443841e8dcb1afc107850510ca1e4c7ab8c0917cd123e228843508fa123c3aa811b023e0ae40b086e50ae245aa380d2c11c451b9615c8a670d7f29a452a8f83111a1d647f44571810a0cd474093b92502566c869448f857228dc5ac8b5b091e1d2c93f830510c6229c8b5836f06d6287c5a68141297d123e51b8b59168e479c5ad447d88a217bc3a993992a72047c1ca90ff0e0a434a21ac451023e0ae421a85710b8e17bc2478395116e1afc23e8c7b010a08bc19a8eb48ae30ae4228847d0ae20ae42288435023e0e54228811b0572170453a8ac30d7e0dbc1b48ac7194a2a922e0c085066a3c0c95293cb0b811afe5608a75158628a42fc85950a29170604283351d020a4476945718572114421a8bb514862edc107848f17764ad443188a7116e0dac57c910b26162e6a247cbb516ce290c8f38bb688fb31145bd443597d22d42169c2d329f625d40998e9882cf059c377915084e705649e6942282d31d541c1828512d60d74a77927b02ca05a40b68558848b0ca41228272883f10d4387878a879310bca51409d902a1d847da948880b7107c9fa40038b8e102423e839f0b5a102c20786e5045a1afc3788fa500b617647be82cb1e9e4f547478d910a8a000c7cc82e904ce2e2438080c724d20ed47df800d001e14749729057092e0582001c2291b22000c7e992570e0e4b4c00695c1065e1702001c2cb1e9e364417780c724d20ed40018fbf001a003c28d851d0e02319c9728289050e415c7c4834d0546128424b8f210139016e23e840b081e1bc47d286bf0dca016c1658f4e80b710247e393f527aa514c93480c708a6146428e8e8f1fa6002c0078fbf08764b9442d848f092a1ebc7d791531032016c1e4857110d23dba378c4090b421afe23e840b23a6103c35f8fca8dcb11f420584090dca474c1de90d48dcb1b9423e840b081e1e7c7d246e588fa103c35f804f1ec911f690293190dca3ee42e390a108fa41243728fb9240a171c850840921860a4c37891f927aa3c648ff93f528a6114c93484b30a32483421d800b091e125442d91df22a61ebc02d8819079215c443490f68de3102406346e5a40a046c6dd81cb24091b4627983c5216d1afe204938a8bfb0bbc2a0861b0912049c42688430f7222444c3885a83fb10242fe9420814b07f405241f383e207ca15dc5bd0da107a615d81e88bbb150c2ee4391841a0e42352c0f7128d19ee20c84708bb701b43ee40738e6201ca078c0f12ac5166e1048b04837316e498741ad83720aec0d6410b8576042a2bac3c518d10e1e91c909086270e1c46f4155a9ae0c4a008c01102a9159e6808eec8ab30e0c406453f841202f470592b4870321848ca886d07021e6c150815b276912f62bf8fe2827304e421c4389809a492a11dc6e5143e40cc4e740c3823e379406190ff07120a9c0b08345069619d4785823a8713030c87f82bc84771ca43c440c3897614fc11d84bd05720a9c1c480c304ee08a42e387510ab224ac2d286c10d9e114416192e715fa2f6438a8b9e8ab3156411d8751097a0ae41c48dd30b7242148e6911d20a2226c2dc811f024248d49b08a1d08c1156611d84bd054e0e243798ed68a7f08ec25e82a3054e0e246e9811f0ab21bcc29f4559897a15643df800d25ea047c15185670b463aba2b3c4bd05720d2a2accdd3097a0e2415382a30476047c367853f05720d2c25e8dd307120a9c151823b023e1b3c29f85a318f63aba29fc5b90452178c76b8eaf0ab24fc211dc11f0bde114483c85b922ce1d7425e82a31d62030c15c94fd0bde171c161841b18524b9c93b823b17a912f646885b9050e005425e953d0bde1e242ab845107a6459c83c80c31ba6171c08f88691d5e39dc277cb6115e228ec5c28b830bf2080ca9244bda73e118e1b582bc8187118c061836d273d030e2318de5018612f437882a712de43a495544bd88c6085c2dc836d0f7e26747e740c388c603ac6f282170b7248d41b681ff0f7e030c24f82a71e15118e2dc85c720f2118c2f7923522ce1c241c4821701d607fc067811f05721144296912d224a04f400d8eaf05864b9c76c4463a826085c2dc82290bde50446f29041001a005421687d91205115eade8c8087df179c43e867a84031d548cc86b6820b04143c3891283f3) (ReplayFast.packedGroup 6 0x5840548153035e3ec415c836902d20dbc0959419263e4c6408d80e91e8a459c72e916b063a4eea074c0a9023e0e540b083830436054c0d7810f057205cc3ec81ff01ca01cc7d8836902d204aca0c931f02360804757900d165a118206dc7550706260c33a9151219e16941ac93fa817b1d54a498166815301cc15c80a9017a317c5b78c5114fe318c3a3820f0b2e02141a08107271a21449b183bf02b631743319306817b02a403980bd1a5a2ba46a38bdf01d2163c3ed87df0f2621047ab86770782334c1df80db1a7d03a62d1807308a602a405e8d2d1a8e2ba40748c3f04f233741b4836b127636f430b94df1a9503a65748bdf010a30fc08d811f05723a3c89c8285077e3cd4061842902e102f605485a3023e02f40748bd90b2e07f2074c0bd015201cc22984090e8e4a1c432881f0f8e03a44ea8b5b010a0d041f0847b213e4e5c13a40e9817a4a1c430883910ca22743c9820f0e8e02a42d180730236047c15c80e90b2e2efc41f8677077e1ec406d8b9481d34a1c432889d0e8e51dc4308839232a36f423d86910cca199c0748bbf170a246448d93390b1e19dc21e8641049616c43d540e9a50e219444e87470d221c6c43091950f8e0214747941d04ea0774146829e817b02a4039810f04360e0c5278ae3159a165c0e884f50e8e17ec0748aa109e22b7433f816b03fe060405e8a3304124bf41ca8380817b043c1c1821b015229a42d182b912ba2abc4b58279097644aa054c0730b46043c08d811f0572086c1c18109017a02a414b85f71f6e4d148c08887111a220c0e9820f04121f1c4209195087e0efc13781d105420a7c121835d14b2299450f867f02d640ec584435d84f20d7451280db145d0d761b48aab152e11e43ea426f8b220ae453d8a2114aa0da45398a6f08f20cdc117839d04de29c412187d4852f164414b8beb14ee021494383411d1e0a1475e429791963e0c2fc8a6111064dd48ca81d304120a7c515827906d22a9a054c0bd021216442d18073023e02a456581fd810a0d0435f40a9817a04242c8874500e6114c20485a3021e046c08f82b904360e0c7db9345110e1f1c44e829714fa316c042834128ee07f4aa88f01189e3b6c12180a90fa90a5e9a28883232a223442088871f6e03a431086770b1e0efc0fe92f301b62b6a0fec89d0f8e207c3c98591010a0d044be8e8f07c209d40bd828d272d02f608485910e8a01cc15c8b692a5a221c4468853113a21040fe8bbd149a2db4a4094770cee2f3c05e8b9283fb0ae40398b692a5a220c8ca9375041e552c51b8a39148a0da4a988a3e8213168c039811b023e0ae4593810914a23c545ed8bc116ba2dc4107927f1362143443085c7232a20e42c7867704ee0efc1ed8149243a4932084c59502122b9461d80851d1e0a140fe8e22850b0a441498edb27963b020fec0851a52318489c83bf1876221c441881f232a0f8488983ab04ee49340b8cc7b074d04262ca8b270e96244c44688830eb221048ca927f15022b3c07486770ede4d6c1df8aa301b62b7a05ec3bf01b501ce21a811b023e0ae410d838308fa107c0848171050a02f43a981fd21fe0dac03984bb052e05240428a3320962aba14bc11f21fe0e543a9811b243a05649e6925304e64934828800b22fd07f61b780bd886a02f40fe841f0bb211f40848171050a114408d811f072a0e6487f8571196902f621a847d083e04240b880bd050a047c15c821b07060a5c042836906ba2a6463282791dba0e64039435d823605c4042810906d2047c23e8f2b086a107c1428451072a0e642b88c78852f10d423e841f021205c405e828515d62a641b48aae817b0a14228811b023e0a5c5758a3303fa4ff405e88630fa2556c5484297810a083c2828863114e0a5c05e947f1d220a762ec8cb4852f2d142ec84f31e610a162ca90e68353021414e4171835205c4228836f060906a60b883690212107c21a82b903522d9454c836f16e506a6084877102e20da4084841f086a2e8454c836f17c105c6084841f08fa10d408d811f057205c40d4954b11ba2bfc527850510c6229ca3f8b84835328e45778b6f041e02f42eb85051d223f4443183dd082905c6084841f08fa10d422882b90b0e168c304817121ce2dba0b8c11f21fe1a9c1ca8755021e0ae410d838302e20d34a1391510352293c5c292a1172a0c7ca5c41a991ba14fcaa441718b0e047c15c90ff0d4e1a6c0b88305267e2bfc5278be1017a1e642774171872a043c08d821b07060dac1c9827315ea509c5d080bd0bae3e2a084c41f08fa10d4087811b023e0ae410d8383021229345ec8b6d0bae0d74142861107be22143e8848f15fa02f47e48e9103561a9c7cd8fd502e24d5414b81a905d609e41c98bdc891f0ae45b68bd906d22e7c65288b717b90a1615c841f02122f645b6828506d22e7c652836f17b90a1614282b9023610d423e841f02122f642eb8451023e4fac05e8e911efe0f747d3921d263a566c7b3892f09dd0a161c1821b0572046c087843508fa107c0848bd906ba1d542eb845100e60da49f580bd06d613cc7e640738b8625ac14294ef00e616921efc435083e04245ec85d708fa114408d82b91fa202f457e83df0b863a948ec83690ba10f7e0848435083e11f45ec85d702363f4405e8afd05722db4899827906d22e7a1aecb6d0bf2175c52685a317b6)) (q (ReplayFast.packedGroup 6 0xf5424d811b0e6e14b4763959b046a508c7bc42358632058424d85ef046a4eac0b48cce88eb043c18c847502c10e9e1d393ef1cb91cde1e8810f06320584228807508eb085c2598977284a11d40c7829687a30c6479b84b302c10a769078bfd053a324a037c06f07a11b0e10286c28e671ccc53c8c47066a2daa399c21518aa27c453c817d2646315a0bec0810416219443387930f0605f40ee82468dff02dc4678926875301bc938439195a6568459b42158dfe08545e38a47041a2f243af937686771d6482742158dfe085456a93711a65085637f821507220cec9738ad2842b08541068ad287231bfca868807110220243ac8391209e4d1c69084510752388a1c8c6ff16aa30bc3a68a63072220243ac904f18591cbe73184e908a51ca627785228dff2a740548cf319e2083c394872f19d217dc37f850c8e5f2a74678820f19e6114466f85d7256a219c4408e2317511ca60548c128e371bbc150471596ee1c2a387cf3f05220a4c7ec4221851a0882372ce850dca03d417180048dcb0b94490435183060d4236ec6952805192e382864a887f07bc21f43ef9c6e0fba368ce370da1035671b80d485a738dc16946db9c6e5242045ce37011515e671b85788daf38dc461456d9c6e15b20e0ce37038105fe71b817e8d7f38dc7aa46959c6e2312340ce370d010b6e71b82da8d2338dc83141179c6e045a346ce3717e919de71b90568cd738dc4b244d79c6e135a333ce3722f50ac671b82b08ccb38dc62c41f59c6e07d2300ce370c010d8671b83608c9f38dc7b6464d9c6e422a325ce3725d10d9671b836489ab38dc26a46419c6e257a318ce371dcd18be71b8f088c4f38dc60e41b19c6e06c22b3ce370acd188671b8c208bf738dc4e945f99c6e3bb22f1ce37284d174671b86948b8738dca1c45c19c6e24322dfce370e6516ee71b85be8b6338dc79c41bf9c6e06fa2d4ce370b75169671b8c268b2338dc8cc458f9c6e4eca2bace371e1515c671b93688ab338dc85b45379c6e44da291ce371f3d147e71b909689e338dc76b44ef9c6e269a247ce371719120e71b88ec88fb38dc7bb447b9c6e120a23cce370f1d01be71b806e887f38dc4b1443d9c6e23d221ace370a3d107e71b8972882b38dc4b843df9c6e1dd21e1ce3712d90f0671b87d8877338dc2f1402b9c6e00aa1cece3712cd0e4e71b862e870738dc313435f9c6e3a620abce3702ad0d7671b8630868338dc472433f9c6e254a191ce37129d0c3e71b88da85f738dc49f42cd9c6e1ce2095ce3702550a8671b85a483ff38dc0ff429f9c6e42f214bce3723410a1671b93a30c5d09e616e82e92026401c1eb900884df0b74174901284c30bac07a424b91c2275445a8f00848f082c9c942459c6e14da119c395069638dc1ca81730d3a1abc82b800d00220d12101c20f04062cba118d3750b2240aa100c19b04022afca428a86840305040a18c8e83fb0dfc65d41f38882148a0f3ce3723a63aec8ae862b259a48920e9ce37270907463f387ae835338dc5ff41a7855632ba0b9ce370546451c15e8397073207cc4e940bb857a02a415f40b9817602e450f41719c6e1c0c49a4169892a19ec0929051284616220b3c33f15362b3a0a6c66b0d19049625984530892111c33d8495093a126c09281a70e661cbc3838588824b3e8c2b240db892a51ca04bc48b00720e6c30e81250822036c42f864d029a1b7436d880f1026080c0ce87e110ea2684166946102ba4e8433587f70ff61fd43f681e710e60bec04b85a9048d0446262800682134a543b140e58b6e106c2f640dd8832047c94d90c481b7150432790f110bd02f674385d50e7e4cb2054c0e501520e5408f81610eaa01cc087811b0572086c1c180bd1302036c36c88b706d639ec0b480dd184204242c3869b02b242dc74d8f0b2766114c20481671d9e04448b581491eb63dac13088d4822348ec07d81111ff606a4aa08f4d04624eb20b3c3231eb630f445681708213434c0b040dd85720e54054821b01b60dac0b48755116e043c039811f02c202f473d811b07061cc48678273040203bc75790cf08a612cc06e84951e5a45ac18e94c71695037625990cf01ba07bc24e92791e5a041ea6387fc81bb12cc904872d0e6215d4257800b01ba0c3a06dc395015201cc15c80db020e433c47e410781b60e0c0548755072a047c0b08107258e04241e290d30b4a18247a286d682130e0c0548755072a041c06d811f02c20d7c2f190d2820f02a43aa811f072a0584083836902120e0c10d82b9021e01cc05e913101b6260408d83c521a615642c38f4502b2459c0b381491eb6192c61e88cd02e32bc45c293c916f9059e8b58323063a1b941224109878a0f0a083c10f0706086c0ff80db01ca02a41ca811f02c21d54039811b057205a41bb81cd08a612cc86984270832234c0ac80e980a23ba206dc0e501520e5408f81610eaa01cc15c8383215a197c3d692090a3e036c1bb86d71202114a06dc395023e0584ad680a9279a043c03980bd05720e0c3aa90ad0cbe482428f86970ab2156c6bb821b02360d7c7d8900d08c20c748b540bd8eaa0ae410d83830cea25a406d90ad2b5a02f41dc865f2b824824a70835912c1039605483950eaa01cc08782b904360e0c09587d902a60da41b781af27f607fc07280e904664542074c10f00e60e0c10d811f072a) (ReplayFast.packedGroup 6 0x5594127882f266e1ee446480708363122c6d6813102fe104401a83ab0a8213ec27b84f51a2e5654722816f105e1dec930846928a105fe14980719fea371a015c02b1c3a00d47298411265d00ae21380c71ca5004e034812d0a8202c427d807102fe004c18781b10056386c30d84891b3e070c1668e1924ce49846fc8293025e3fd46df42cd861e13dc27a84190886347468b84fd0da1070e096830f081206f422181c90da100ae1668409037a131422284ed038600aa166c4fb09260d8c24a8e191c2e05bc930882705220a4c40d8df11b7e112c7dd8dda836305fc009830f00d204b42a084fb006a1044997848b092606c429d8363059a369c6d1926107b20f5c1498d4f1b664d4c6cc453b9c5a0f6499e8d6283631254224849d036236aa249c4f709f213d468a8d3d09c634e2225c4fb09f2519a166c069091605fc009830f09660b3424c81b18362054a187c4fb09ee13d42298d2b09c63492166c4bb03aa07840f284f5021e112c166875115ce05a450d401380e201a4009812c82ff01c4034812d061e004e7108093006a10449978e55002605fc6b74013823e004a0bfc3d907ba38d40bf8e6880272364129929b0d7e004a187c4fb09ee076c0ea81e109ea0c3c2498acb1a4a13945998143034a1e743c98177010a2ef2249c12d061e1c7c27b81d503ca1c4c27a845109261394292ca17092f350499b8bd4892713d424985250286125c299808113d114ce2ea80b71431149657685d5167d125e0ed81d503c2079427a81770f221e544538783034a091c4e644938e3e1c6427a8ae3017a299a212c253092a35841ec8e2a861f04b436c84f5253d06f620784111c3101c60968069243a06f436c86450596109c9fa956b24d24f54063851d001e0c3c24987af257a3714038842489274f5427d926f02de35847218e4907b64e3c41d83f0861f017402d8e2d1cae0f6c18742cb89f6372495e87af24de05bc24941bda43a01a4096854109f60b2c0de8dc905264984249ce47082e017433c93d51c6a39a41ed8d6e837b487421393f52ad6016c93493d50a3a003c9728495037a10966e58dc107b635420dec54109f60a4c9308e49037a38aa165c12d00d2150490e82cb09f610942448e551b8a109cab5829324d24f5472b9261061e390c02e847587b638b2212cdaf129236aa165c4fb0596465c6e48e47052649820dec3db1ac104b60d4812d1c4e399473581a9084e4fd4ab5926927aa031c28e8e6f001e35d472c92e5092a0f6c71d412d835239940d4812d1c7606f472c849509650cfe24a84411a4506f60d4812d1c7601a42a38485061a392c33d8e6a825b00d4034854703520f646ba811f025a396424295791092204c1d8840908b904b60d483d91aea047c03485471cd610942458db904a64be401f812d037a0cfa212c4f709ea0c3469884c51c950fc6715805b1c690f466e18dc900b637121c9c2930fc90d8e27b84f5098a106468b429789920a5a166c3930c624bc424b84c7054106a637381a907a1093671281c187b6356a0d4c1a907e20394034854703820c342428709012639541268e351b361254292853307aa0d8c45d424d87b24cf46b741c1849a0b320d4ce5b0dce070470e8e2f085a0f5c0d48e6083831b9c70e8069049a07041f88d8d0a8e10b48c2830d090a394c6d685ef299e1bf431743f181ca0fc219ec54d0bde4e64a67856c838303941f88069049a039437382cd038214ec19e83d18e123882166c7091b1d07060e08d930a9a0f448e69399299e16d41668d8c87a310b46c741c183820f441f8c7091c8d07062458e251c4238742a6842d03821b5c34d94cf0ae90f461e8854706190f4604d8e2507a210b471043d18a9a13ec27b85ef239a533c36c85a70b6a466c1f88683064620ac703887505da124a19ec48b061903962db841b239a03943848e6881cb106c0728557296a0cf470b83db112a356a19ec3d707ba357c08f8eb31c690c6e27b84f5186d0c3e0218d62861b10341f592ad0d0d093608d824d0162171c18694310e3e13dc0ea81e50e2613d49db8d412512285a126c42508b9024e2458dae80d3024c0348e75049a3274714424da67a35e40348e7507b20f747208c831ce1024e0348e75085a39b2034c24d00d237448dc8e7100d237441878d7907ba024a187c24d00d232dc6e8424f82de497c2ee424d9c8201a46e8933d1af20f64049d21d1c5101a6126824f1c5201a41ec8e4080d301a46cb8293049a00b427d80931c9e05bcab2882f0106562a049c67b1cd901a61278e29049a01a43d7926f00f6393c20e811b07b251a4720407b88160fa2034c24d005a151408d8069247e099c18d4069861e39c408d8545051e024c6fb800b008a01ec07a8def00d20c6e25f8e12861f093c71483dd0499093e12791091b2d093e1278e710aa20c3c33c8e4e861f093427d816f105e23dc3dc8aa91bdd093e149824d09f61f943d7926f07b605bc720805d1c9d093699e8d78846b00f408a80a281270a3c6fb80931cd905a604082470f0205da057c4f519c1006608f80a9063602a439b83d1057a093c126811b0632058423a806307aa006490e868909360c6419e941f18f605a444f401980320f4415e824f049a11d41ea82170236043c2968063015e0c3c18c8161256207fc11a81af00a108d618c816108ea0f4415e824f049a))) (q (q (ReplayFast.packedGroup 6 0x191c1a6862d025e08ac01a945d27820fe40d881ed0682054c0cd856307da0db46aa890b07ba37d20d8c153000e4f043e1862d08fe05ac0d6c1bb03fd06a600386470f8606a4316812f0f8611fc33f816b08a6110c2208415095a1a8c25d41a989f613dca1d8d131a161104a12417f8c5a1f0c20c94ad0f8200fc0bf81a9024a4a2c0f941a9a84a12cc783417f88324f1c471860082e318ac6bb407d87ae002600f800900fa102420b8429000e514c90e8e471b92049c73541299c8a049c732408d9c76049c715407d800e566c004ce21000e00244f28e268013007c27d8009011a356c0b88e19025205bc6df88271036047c03e417188321152046c08d1b7e04fc094ce19037a049a046c1291c4a0f6c70b80750cf602346ed41298252386409fc41908a504a63448ddb09f605bc413881b1cfa112c2bb8e16811b14e427d8e1902de20a42d6839f043e15ac4378619025101f60468ddb089632dc70b4009803e002420484191c32049c6df93cd000d002600f800709f613dc27a845d01f605c470c81bd013605bc2d689931582049c4178dbf0ef6047c6ad802900fa0304004813f2636367a0b8c0070886387425d84350dda4d42094cad7000d049e27d816f24de21ec41787b90ef61c7c0ea81e50e2615141498d71156a4cdc94240d78e0e001a033c3eb24fa514200fc007003e35ec03387211b09024e2bb9465000d01a6312812908e5019e033933d1a99019e6c6800700ce4c441ee8d9280cf001c3838d8e80cb05c4003401f9b1e001c00f94531b09007e00f8007090e362c6c680651b261c1c9884065800e0f741eb8d4d1b0e3d1c24a8633008310d4258401f800e01046c2803900ce01946c380691b2a1c0c00f83d71b25007e2aa9517003d01a6033802b1b12001c27b84f51b1a114c69884cb0976110c21a4067885a10646ca802b1b1101966c284fb09ea01946ca802b00ce3622032c0070e0617ba00fd313003e16d417d4041a8a6001e27b8069000e010404980651af6363c213804f2ad64f546bf8d931a9a35f43d7884307b6361c93483b5001614641ea81271b1612546c64065800e024c0208065084e363a049d1090081019698e8041808238840328041000e01a40498da11b1d019602080d700ca00bc0d4806902fe0f644219579036239aa0bfc04101ae019401780690a8e07040d4880f076210241ec8e351cd600aca348e4681af0104710406788823482032c0411c420704020806902fe035c24280931ade395497c825300ce01940d640d782fe070402081a91cd635bc06b8daf008e372401d802b1c8e071423240d78352010473581c1007200ac723841d01ad05fe020817e83830104003811b1b1d06c60158e551c8e38d419f8e5a82ff001c6c7412d9036112a020c0410396183c020408b822a022a020c0071b0a4c646bd80070352365401c8069091600ac6c484f70cf6361c0e18d8b024e4cbc42285fd07b2206c6bf8d4d0896047c0468d82805701ec9569448802704c47fa400780d204b42a08013000e00d4208932f061a00ac7218e55083205fa015c013000e01a4096854108220c3427b84f909ea00ac02083631b4e39146988d111a5e13942124041806a150420883b1102e1ee4407881924d60c347238041257a0b9470088bd18ce0d344ac8df2805701a40968013000e00d42a084110762205c3dc880f10320c340a5802b1c8e01060208e5a805701a40968013000e00ac208817f2b1e13d42729589166e11442998c2c82ff13d4688402b806a150420883b1102e1ee40a5880f103213dc01580411cb610642628d0e80830cfc1b18e351b920f642258d6f07ce378a015c54108220c3427b84f51c8e34c468884e31a69001e01580070082109c20b8e4680830104003802b025a01a40bf931d1b5e01a4096802b000e0ef4020817f08be0f4417782ca82ff016c94083b527aa49a4724851d1ac2003c97283db07e212540bf4041800e00ac009812d00d201047219579109a1ee47238427263a0ef46d3814b1b850106003841700ba4a049ea80c71cae11d46b140078056004c034812d0a8213dc27c84f51c32074470d83a10c3655e4426884510921f3c40d824f08a6110470b844b1bb6010400389a51a7237c4a1285af201e145c14d9496808300ac70c8069025a074470d824f08a6110470b8443088a004cabc8e21108a206c0d884f909ea13341fe82cd09fa34bca12804103d61b4425440418896376c11284ef03fe55b429a8e2500820702166c4f51a2234d42ec8c2c849f106471041d19c4200ac70c8013038713dc27a84c51a6106c60348dbf025a004c0158e190362070c70d8e210526131418d41c39c4213dc2fe93191b3d06c614980330a8206c470d9579109a211c71087cf0ef61ee4959841902964af46cf82e505d637e470381c9072a02bc2e58df10bc225646258dd883630d8c710402b802604b420784f51a22004c034812d0056388427b84f51a62138c6998d350baa30b2038c4511a66283c99b8bc68057103c27d816f10562124abc84f50056109c688402b9caa00ac90e8dc8805713ec0b7882f0f721dec20780330526052ca288daf03360e22009c0131cb6004c0968069005601c40bfc4fb1c3a4874213931d00b6371c6d68e4503a2052a038c71f09f607540f28713006a122c6d6813102fe06c420c8e4502de) (ReplayFast.packedGroup 6 0x375c612408d810e00241d5801f0e3e13ec27a8c2b1872305c6eb89e9184a0fcc21c85c72889021e003808d010e04fc1118da8827f001c04387050b8e18e438f871909ee1c4c27a8d411a8a1b8445788811d0e30da043c08d0812066c00483ab000e13dc27c84f5010e106427284e91a7235046a28d3101ae121c057931101ca39bcace83d7092a38ea072c01f001200d42ea80671c92390c03e9582815f007c00480351cca02bc72240d780aa007c00480351b4e36e4057c5d500cd021e043808d08a200241d5871f09ee07540f2871309ea10e41f98524811b021c02a84f703aa079438984f5011a3d0406b817f1a2e063c36d81cd1582283410c80af0cc220243c2824681af023400384f709ea155438285f1248616dc5c380651a2d023600389e5010e015400384f501ae139c0728d11027e02340928ac11b5a0514648408d80aa007c00480071b46121c7178e2d2622131471c808d07ba3704a278d5e827f035c273800900fa0f6409f88951acd04fe0039311112a35ca06dc05500120eac0038db92b3a11dc73280db262238ec098c3d71cdd0396004801f000e10342088e4b088238ec1eb8e6f2622399206bc00909ee13d468b83ad1a61021e22984f509f613dc692818f00aa021c20c81cd043233ac56581e10e26035c4c78c9881af13d427d8d211596051464c408789ee13d427d8d25031e00241d58007276e114c27284db1e7a10e202ac009003e001c02a80870812103420880651c961c0c072408780aa00241d580d7010e03c698c8438810f001c0b8808681af03c402a80d7276e054a06bc4f5027a001c31c871903b607543898d1d02ca001c043862b0aba035c27a84fb1a1a03c402a813d03aa07840f28b870e5a2b04098916502d22832098c007010e18ac23f84fb09ea34344ca80f1031e035c02a80090756007c6cd84a307960f3436d8e9311e24be42a78129211d035e06b80e5839213ca043c0f100aa04f400f800709f613d4098813f1a1a06a404387030dda13840f880e5024a52f422740e583de13d44ca84fb1a1a12a41e6819500960392043c13d00aa03c409f84f50352265427d8d0d0262007c003858909e618a436980870aba04941e580210aaa03920d4c4f5000e18e438c81db03aa1c4c0628ec91a3a0596a588b2e827f015407880090756001c09f80c509b210e4314946e827f03c400f8009006a1c7c38c84f5085a138c272813f166e23ec5a08b3f02ca02f4033416580120ebc00380f100aa4e04323839b1c86392c6fe80690c4a1724722884b0f524c442c58e48827f03c4271813d000e18e438f871909f6076c0ea81e50e2613d40d287a111621b8c69584511436352499b8bdc8263001c31c871903b6075438984f909ea345409f849309ca04c209fc4f509f2001c31c871903b6075438980c51d9234f4098d4b1167903c627b84f515c234c427d8d25027a00240ea81e103ca0eb468b845102d2285a072c1291b8d0196004801f081a391a02ac06501ca05fc09e800709f613dc27a813f01e2349402a8ccd03522b2c0b28673291e054c1e98f1d031e570493c8751026210520d4c4f501e213ec02a8ccd09ee349403280e502fe34341fc813f000e06a496a81b10d4e2b2c0de8e0900fa38420dec4fb09ea568a0d8c0e500ca05fc09f80f109ea13ec27b8d251a1a0fe402a8ccd097606a627d84f500122b2c27d84f5133604f40b286731c5e4c5c1ec803f1acd059627a84fb1a52001c31c81d50e26539202ac06501ca05fc09f8055000e18ec0b292d51fc5059603280e502fe04fc0788055220903c603280e502fe04fc02a800709ee13d4221844101e20594a2e942519a1059609f813d000e18e438e81d503c21c4c27a83f3199250947f1863b09a210d418c8d1b11422b02078c44108860194072817f027e04f400483ab000e13d40b2945d09a203c41f98995036206a433982fb262e00fc78341a989ea346c003863903aa1c4c0d441b1827a001c31c81d50e2613d421a81bc82cb1104221806501ca05fc09f813d000e18e40ea871309ea06c407883f302ca12bc33981bd9a3606a6a728ac082cb0194072817f09ea265409e813f03520bc400483ab000e18e40ea81e103ca1c4c0f781eb02ca0d0493c8ac12622539468d86ab08c205a449980a9141906c603280e502fe04f427b81d503c2079427a8d1708a2285c0b48ae08353001c31c84f703aa1c4c27a84a72b5212a439581ef09ba350ca728ae0827f13dc27c84f51a4634541f98d3880cb106400481a900ca04fc2208007295a06f2032c419027e110c0d8813d038601940e041c3800e18e427b81d50e2613d468b8ac11992132ca7284351a350706003813f088252b402a8009003e104471d8e591c0601a4422881b07b2112c6ba83c71bd506f6ad492d28363001ca568419036206f433d9424837b002427d84f91a3e0eb468441b1800e52b420c8009088250940d4c4f909ea34541d68d2e82ff002400f84111cd501560bf800700120eac323862d0f8608ac2cc800b001a00fc02a86750352197c367875121d216a4221908111ce100c303841b1da906a600385550a9e39bc1ee8d7480ab18b4a0693c71296155402a8ed482ff001c00483ab02fe191c3e184f709f213d40d4943b03621104a128d38836313ec27b84f51a4906a60038009075605fc00f84110352)) (q (ReplayFast.packedGroup 6 0x25e048808b0e0e10e431686fb0dde08ac16b8b0b003a22e416d4093946a289c1998a22812318b4048809305b102460488093801e4e72048c36b0ab618b411591a50c5a0b5c1b583550ab64ef438386fb0dde08ac4b0803922423d2c184832d24f2105c05383670581022e045808d86d60b12045c62d127a034c16c408792a221a203dc8e907ea4482039c2a5050501c622383ce806f1c14329865500e201cc3778751007200dc339807b243a513c120800b00fb135c783407b80f601cc38386ef0a3e1d444b0836f00fa05841dd889f0872019c4d1934a80fb0db496f836f00e601ec377851f0ea2258401c870700fa0db46ef8ecb22d2222a03ec75112c206ec0d7948f0ce60f0c087824902c101ee03986ef06de194c32a88b700d2147c162811302c101ce37786530caa10d4038c8b700d30a6c04488e680cf0c94a3c4065801a3b7a02ac2a729dd00060008380808b000404b403d800221c201cc6fb0e3500de17d81d2805703cc2fd4009a0a21692003c90703b23dd2000c001012600aa000c0010012001c1e48e34805700040048007005600dc000802b00aa38e2015c03d0056011401c8e20807b00f403283dd1cc1019601c8e6900ab0f7401ec001007a0024020c115012100f66b38d5f1ade00e60048007085e049201bce3d1c2d00ae0228e1c800300040228e1d001200dc20e8039000200ac40e88291cca01ec722402b80020f64225802a807310c4004403780aa00da016c02d04ba48fa01bc001008a387400083d91acd0006000803d00820f6401b805500ce358403d8039104e04b46a940558212002201bc03d006e00242178e6b001210bc020803d000200e46f1844b103a20a403d8e468083011402a403d801200f4030804500c900f60228055001201c400083d70de239241f488271036112c0204001800200f4034807180e20f5c1ec8d7280e301141264069a94e001a033c04500ce389c6ad803707b63892033c3d707b235cc01b8d7480cb04c4713403d846a0022000c045000200240038e1b07ae0f6472b8d63006e3f5c01e81151cb23774225881d105201ec0518e42803f107406a40018012007c00080558012001c1e48e20808b002400fce3d000d0006000848707b2007c0048007008a0f246d74045801204549768064803f00246a781c71add0006000880f1032210c1ec844b2ae60152000c00709ee13e400f957300d211b423580010246143c30c83b107ae0f64204804500ce455c6b94067801201940458dae80cb002401e811c808b00246d68d671bfe011494b81e91979007e422881b07b2112c00f805580560f5c225800700aa56b40048db31aca379a02ac44b07b2354c01c83d71ae500e67eb8006803f211440d844b07b2001c1eb802b003e35cc7eb8d52803f00e41eb88451036112c004801f008336dc6f3401f889600246db80371bd62224204808b003d00de00386a700124c242188705280100ae0048d671b6e378200fc00708963f5c6f140098056007c27b84f500120eb468b84fb1a4a114450b81d503ca1c7c3898496805713dc27a8d31003f1c7c27d81d503ca1c4c27a8073003e01c4690401f80ca01cc271842d0832102402a8009003e001c0158da71b72049c6d68d99262236cc03e83dd1b4632dc6a7402b805613d40a194f0805700ac032807309c610b420c8409010e007c004803509f213d459e8b371682036c59f85d501ae019c2438e428057019403984e3085a10642048087000e13e427a845f00562cf459b8b4101b62cfc057931101c900ae003862b00ca01cc27184190812021c00f8009006a18e438f871903aa079438984f5006e562469a8451141e397c69993370b561b8c4578881008200ac186853d0c1901060038ad71b8500de03280070c5601cc271842d0832102402a801f006e369c6dc81270aba366201bc4fb09ea050c5658009028e007c1d78065000e18ac03984e3085a1064204871f0e3213d42288041006e02dc50d80bd143100de01b808c808315740034037898e015400483ab003e001c01b81290f5e4c4493783eb1c9201f47158447092a0102046c01f001200d400386390e3213ec0ea81e50e26370c6e38dcf2aca4c449308dcb0dc60f74941407380ca021ca50800680cb021c00483ab000e02340328073192a0fcc228843911b215542d888c727e613640f887bf0c5623a42278021027e128432c8fb30eaa0dd209fc71903b613e427a8cdb142a34ec35292c518b500862aa86f70bca10f4010407380ca0234043801f09f613d45998d27159601cc20d83f91cd617541488d2b2b12015400381430df636746d683c50ced01ce27d84f5010e2ccc565806500120eac00386390e32076c38984390e0a04fa032c4fb09ea019468684f5011a01940b28d1109ea007c0438cd915822cbc27c8d1500aa00241d580070c721c640ed871327be050c68e81a91b5a4d74382811f00e612ec24a86a71f2249320b2c4f500ca021c5608b2f00aa001c2218ff11cd64a7c3668d11028636b421a84ba80cb001c0328ff102fd0236046816509ea3094003806502fe0fec8a54165810e015427d84f516662b2cac481431b5d023604684fb09ea1144615413f9a564f7cac4408d80120eac00384f909ea023409f845b07e610e42aa8c350b62136431587050cae17ac3398755083d04fe043801f09ea) (q (ReplayFast.packedGroup 6 0xb6811802d203200bc2199026805f408c0169019005e013c7ee402f805e408c0169019084e00ec2d08f4280774094811802d2032109c9ea803305263a743f287af0f6e49bc3bc80b5203a016c063901e805f408c016956b203100b61d5802d204e00ec74e802f01aa00b4813802f0076408c2168225067a0582017d025005a0324813402da04600b43cf8f42805b00b481283dd005a409404f8073005d027e74e802d204a408c072901d01ba027a072ce9d023e00b481283d7203632dc7ee80e512fe05ba072c411006a10da016d33d1d3a0eac01681591fb9032601d80c881ab00b47ee40c987ba3a72017cfdd052600bc813409f87ae406a039c3dd07ae3a7465b901a807722542169022805f0a340288ffc805b40641ec901b0aee00b4a9c9026805b032480c902107b2406c06a854b045a00bc04f8889102e1ee40398685005a00ec7f795871ff901ce14780731ff903562bb8ecd092a01c406a409f8822027c7a14073a0320f64810901b0aee4ac403982cf0dba0ee48cd930f246a07fa039c22d2032014481383d9203640840b98fef04ba0324017839702420b0422d845d054e10ec2208409203a01cc58e80d51d9901ce80c854b045a203c40b926f0f7205bc11b80731e85032603c95ad02c1027e3cf9022813b0a6c05d403b9fba0a3c07a85490dca00ec7668bb901ca1d5c80e403b9fba4064147803b0dca0b1c58e881710221dec9598945204602747a1809f00e6407204fc423183d01ce07a8fdd203201cc7fe85af051e1524372822b013e039458e880f102249ac959827d04f625141a6829b0db20af415f8377204608641cc80c905a503963228ecd05662442039c6e506aa39cc05091f50a5601cc16c93bd0bc6003c0b1847d1251036e66194fb0e51035e06b808714d5035e75a8f711d2903566c08495002e17e435684b0819b0ce46774025a3aa1d0436f401581aa033418c836f127a085c1b680d7023e0af40b088d31e8a182450e900b02b203ac34d80150bc60094541863b19ea224c0cf83a681af033401b87510632570a06ac93d01aa179c2f280cd006e0c641b780c301ae4fc4a9d88f70b99035e00c80cd06320dbc113822b1316241206ac0cd09d200dc18c875121fa1ae41b782c508a20db450e88ff096503361b78f78819306d406680c90be611f2059c6ed0df20a82012c57102c6009200ac00b002a225c47540af815e02cc5978b311452080c95a88670f0621943c98af900fe4f140ee8fa1162102be0578b2281733a1c9609044816702a44e440afa5ce2cba028c0af01860afc15382a300c20b142dc8fe1037248d46e98709072e0e640ff80b90bde459c20d80d501660d541b488350cee127c23d933d1d5e01440ab89970eda2d545e48afb179a12445e2405182a6014206ac5b91fc2030c16280af0e1202e491a81b9072e01843df800d06ee0f040e640b98b7248d40dc839703fe030c1b587bf001a10fc15f82a725be1bcc26f83990aea127c23d836f1ba60a8c13b85c70782265c06a854d0bce3abc05c8bc5173a17a45aa40d586de030c15f82a30b7208a433786411d5e2f2a057c0c3058a16e48c281610bd60dac94d87be814f0d2c1a28675060615d46f440a390c2219c3f9878328820d4a04bc14f02320434095408f810e3f9c17690d880d302a40478ccb00d1023e0478a9280d30aec05492cf2a76043c090872d00d20d14304873505fe07bc81c872f0e79023e05180a9023606ac2298097259e0aec2b98e7d0bea54e408f8587011e14349738c1911ae2eb2047d3c31eb6551c2c289cb011e305a051c0a91995025e05482d12a7653f40d587f90236043c09085731cfa1cb43938731023e114415d872f012e37b40e481af091e4eec72e900a812f37a47a08097084e03a425940978832238a048c4990965023613288d081170a8447785c2810f0ba4130407d882216aa03dc055073a007403985c080d31aa41a540538dde014c03486fb12c201ec31686550456239c15e94e91bf501a60298655006e1bbc382807b0c5a4ef437d87c321f2377c16b83b709560d54007801709ae0904928806901164bb476594c7205d01a603494c7023e40ba034c47d1d95014e03d862d00a6377c1b5865d06925412029c07b0e0e014c01c830106160c24a06854f0ab605848a28b4280a7025c31680530cba1c14048807b0df61bbc2a7808d0c5a0b6400b92ed00f9014e04b86fb0c5a1bbc02984630e620b6400b8133010e0c541ca910680a718b4075806900a6086c1b585e2812f01ec383862d0cfe4a2c7f18039027622f4a498481106a11341a5857e80f701ec04b862d277a028c090810f0c4607fc333830b007205ac3fc8fdf097101ee382807b058a0e5431694930266005c00e800f0e0e0dac0fd87050122022c49e8097277a0e5c2e080a700e6227c0578309055203e401c40af84820dac37d87050dde3cdc3e58f5b06322b1433a82f3072e00aa04bc62d05ae025c051c121021e170204bc62d0e0a0b5c007824100f6116431682d7003a377c1b583550e0e2c2c048808b04561c1c37d86ef012e227c9a58b030df61bbc01c84350d020c9c24d8f5b22a6234204bc40507fe146c16d407b80f602346ef407b80f61954048808b0e0e10e431693bd08b6226422095151cfd01ee048808b0e0e10e437d86ef0c5a08ac04b807b08b5) (ReplayFast.packedGroup 6 0x19b4430886704f60b7c3f9878306d2091c0f68cd685074b9c699427d842a24f213dc21324fe2c1c8554279841e1432138c70d0e2e1852131c44901f1098641a8b8706e1029e05384be80d701ac26b40a784c202a406185cd021e029a130c70901520af41558ccb0bea31ec18c85c704c208e41c782c284c354ec99e8eb084a72a3c1948c6c849f166c5799240849b55041498f4c8493054c7b1802c84834bbc66f84670152282a11dc23b010a020c4dc423b93b2020452341f983f246da11bc2371dca3bba11bc3d907ba456204fc637046d01de2bb8077039a449404f407381c617dc039412d96b228dc5a4812d16bd08e611d8aff047224f45f090b3179208ec57f8bd904722774109836917422e1436286450fe108ee5c2823913ba08145e48bd90a0a219c3c18863114e051c0d18b5a847308e40548bac84734b9c5ec4237892a55dc6c0416582ca1a3a11ad295280d08ae32882931f0108a63aa911c844f2ae45948141191107461ca802c821b29a461c810d16b64dc460c8bfd025a0dbc620410d97fa043419a8b5a821b287c61c8c2f0e9e30641ca810c800b1b9400282eb03a1088e2fa861283db0764a1b410796b243840838a1f16b2082405489cf03da138c11d8b5504464cc408181d911521d2c5ad41ed820e287c5ac8b5f27fa21944278b490a122d345aa81ed08be530a112c83d03ba4582111c147169102860508676843f118413c8eb6843717dc05c42039d1a2f5c7984165a5fe141a02fc05f02ca1944170891682d338fc0b4828f05263dea0f0c2a909de120a0e0c72b03c101de0f78076822f0a8c08b4135826a0702038c57b00e108062ad8f4a83f71c8c34641f38bca0fba0b6c16d054107c6148887e83db065c36a41e983e219920f2c38b070d0786392869080ef062c03b41db8ea2463a055c5a90155075e26a829e83ab265c10a41d3870a0c2405f41d185c20bb47ed41cf85de46d2002c0f5000a0b7c37241c3a396070c35186f70cad070e0e186970b21070e32585b31b51070625191012ab106e61ca8f5a82cb248c02f81651ed106a69cd861280472f6c5ae8bdf03522c0448a8bdf03522c040dc886d004506e6405937b01522eba0d4c1b903522eba0ddc213196506e65ef81bb037106f615382890d960a820ddcb5d03762dc415c934d13bd06ee5ae8ca506d22e8a0dcc36f17c506a69738bda81b306a456080d9158e2b0c52f80a9269a26da0dac2090baa247c38b90e2836321ac138419d815e054c0ce40d98352297c1b780af01b202dc05489b681b30dbc1b583950ea62a1c52f8a43158602ec15c80d903624f340ac9273263e494c131800f055641b41ce889b285a47f20d8c0af150e290c117820102a63cea0d6c7651ec106a655891710f7a2b020cec2010059065694093d5032a566c1de931d00b20ed4934851d0016003c0ce87550966492475182d7277a114c22e816b0265067682888fd12c206740048eaf16f506761c28ea2832b4a04acd86ba82ff0bb41758fea82fb4d94a0d8a9106662ba20b8ca3506622caa0b4cfcd051a44ba0b2c2e11eb1058e3a8892b0541055e2988c16829f054c10b83c082971c541bc413f850a1202098c14b027e04c41469114826304c40a590a2826331ec098414b8e1204c209fc1310e123e5a099c12106bd04c6099813f02623e3a09fc1331eb604fc0a58e81196e22ca0a5c3dd027f0eac0998f5b1f324d4c2a99537094904ce0998131222104ce09f8f5b02b204cc1488b96827f0eac0998f5b138a154ca9b9190826749cc7ad4131a43a3d6a096c741025204b409880a9024e083c4e78133068627b42cb863d13cd04ce4708741024e273c08284b31e6e090c4f5927f0b2a4f8c4324131825202a40968741024e278c0ae94db13cd04b60948335025a02ec15c89ce825b0cd40948741010250d4402886110ce287c3f98783048e07640ee90ab05be0da4a1b8b4c8253402c88b820f256a21943c987b526da4d7c0bd412782fa50d203ec29300f901460288264824b14bc29085ec82470e5481c411d8976041208ccc990d1632b208ac153164a00b2086d4c70213054c0164105820a3bf408f90f4820b01e40b040ff8b3a3ad207cc1af035903ce0e781d703b2020407f819d02ed03a65f28bfb13c256e45fe40e5831a0de206ec70f1e7e3fac1469000805f0bbc043802e818f199c2f140bf85420d641ce405d8606173202cd38b01ba566c02e80e50866031c9119281243e4f54791931d20aa0ef48648d7d0f6e1de47e09269004e002c02c9129051a026422e80fb017e066c88c86d080b3566c1de805d01ba4a0407293d524d200340638433076a146c98e90552446487c79190c91afa1ebc927828705360a8c02c90fa81cb327406e805d018e486a06ec495147901769ea83bd018e24c41da851924d2002c1ea849509364ac402e8449088e03a4863405dab360ef49c580c7250224c421d83b50a3249a400583d5092a037424d92b1263a48ec02e8449088e03a44c680e523ed03a62ac862681cb0a4c0b7840f105e1ee421b814b20a5037686592211f863c941c9805d0f5e1f9c8fd40d5851e08e2064d4170695017e175805e813f4fb422d407384260412027d5b3289500ee21391ae805f46c4213802f27aa3c12017d56b236a109c8d5926927ea031c007851d23464b9424a83db2325))))) (q (q (q (ReplayFast.packedGroup 6 0x109c2158429005205a2072cae725ce2af2014c059085604cc15c80770052109c21480e51cc603ec39186cd280600741ef824d042903ee02c8427085203ec0074133801e0164213842b085202a48a380e501f7558425d40eb8afe05ac7c381fe80ef02a408683ab2016551c2c28595010a0f8441188211016219c90b8c17041e4ad2008c0850b09003e02c8427082e2a4c054801100d23b1c2d180770c120c8c34e800f291a1b34614400f80b22a4c008809521e64c840078ded00d2109c2fc8c430429004654980a9068a03ac008804d00b20ecc31f8a930152109c2158451069603940298653248a357418980ba81d700440268059152602a4213842b08520a14608956101c9004607d821500b24944549939d084e105c2288c110a3a146405483450cea04cc8918c43291e00440a780eb10d104ce945924528ae532a07dc285152503b603483a481830c6404dc11f172100ee0548a1c805300a402c8451015208e416192e7149a2ef41069542805300a418c80590852047c293802900b210a408f803b1e6a099c90e90da8077047c02c8429005209a4136921d1d8500a60148059015208e4228809b00760b0caa6950d0bee202419d8bbc813729343da8a408077083416140298076487402c80a901da10ac20b84290812047c07d813b20de00a479a8e911d863c6c04d80c10c163bac17e8344818314b40a44029a43a047c02c84290276114483780750052375486d402980b210a4215803b243a04ec0a58029023e41bc0768417081203ec13592372416152404d8133033603043b9926b02e63df4899877704424b5c172829b069a3c9c8ba413380b210a409d826b0856487408f906f015253f405d82a31efa04ca0a5cf6704d63f4209dc03b00b206ac214811f1e56016467a921d084e10a486b825d220501de2a880590b3e168c34e8cf521e601a405484270856105c08f86e900ee003433b85cc82670434308888f03be4d7a076c0ed00770164214803a81db016443c84270852489a02cd59b026602a49408059029630441d280c9014e0c640768239077a520c0ca813b21a248bc177931d20b903b609980a9250201640a58c11074a047c064834508a603b41de825f03d30c0c6f44195976a1ed45d2414b850a04ca02cc059097504ee11c85d316c6411a02cc1330d62566c98e8059271602a4053845301da0d14090813b199607a4892814a827736c49fa800f0a3a12cca128297090104ce08f81610966566c02c845301da0ef494083ab02660ae48a9860507c612ec1e290d324d20ed40ca94230e76002c00685190a36101409d8305082620dc419880b10ce140c5268bab17ba0834645413b823e3abc09082a304ae18eca1284d312a904ce099959b250212ec93483b511fa08a4005800d0a32146c14382590b9904ceacd805908a603b4940863b02d6509409d86370976120447e844f09a604ca001c00327b90a16054834a8507003433b427d82920f743ad426382620d6c96f4157821a16144608156849f093c13182bd01d612cc24e80f884c702a4127c4b3093a098c22d42498b02176a123c0530b9d08ee10681a8808b0b9c02240cd819a2a22117c41115a10846204917d08e246420f6c7a3214d06861168293213205d617482dd2029058e3a8816282e341ec17a414386620c7c59040939d42024c19c8170824f1b34acb40fda9e6050c0a28b1881e7046c7c94081812a56b47074025ab5a02540b0401b8ec23b4a000c22f07162a7401281d10002006c0408b15166a057c99188650f262bec03f8fa0810300941c58a9d049e08bc000801b03a2020499188670f060d3c83394c6810307441c58a9d2646219443188670f26229c3c18081278a2f0c0af9372810307640ee817701fa068200dc1530716006c54e4001804a054c1c58a9d0002006e59b8ca102820e540169405178d000611781d10e960e2c54e8025049e00041b582110036531c6199323260a219c0ec8783278a07b200dc1d1004a08bc1c58a9d049e00041b582110e9608ea000c1d102a6000458a874b07162a74123812680030744339838b153a1d5400d83430fde18ec2bf82c72646219443088670f261fcc3c1808103060d4436087170542181439980e10001020663a8141010203cc6298c0e80370e2c54e801b18ea32e40ae8c0f02ea2e7200dc1d107162a740c182490282006c6028c5300fe2e3a00dc38b153a050418f801b005909263a58bf9047702dc838422f804a27ec1178343049250144ec422f93f60e2c54e8a07063e006c1244025804a276401289e713f60744a02822f06d20dbc1ca8a13047625e4a9e91cb18f609f4a9c898284fb28244fd8a0705aa0b24846423b8baa0e5411d8eb900f2056490e90c084f70f8c49b423b8baa3c0c9398eb8804b09f45e3827d03a224f45ba838b153a082c5e68b5504762dfc2ea812704f60bb4a928717004909f60e8838b153a24f45ba827d00fe165414181271ad20c641949405077e0da487a8c6b0fde12ca141cca1185a5014451822f0f9109f66538d35280a049a123d40515f5084650f934d1675058e8dd86b91282058c87e41ed83a22d540da8bc683a307b41088ca304722ce40a9940503a108461418cf283db085450881ed19e6084413e8d370e8634cc285886d1016322a0f6cd3315aa328c13e8d370e820854508927f0102) (ReplayFast.packedGroup 6 0x19f2011c029000602a4011817d1a0a4a1c432885300aa33f40338b290fa60742033c0a9042e13f40c7810f08be07fca19816b19f1015605480231a0a4a1c432889d02fa00a400c805519f221740e84055800602a4682874900aa043c10b817d004205ac033895d08a2338c1a5813a80cf02a41b6834b11fd01560548b29044e44ea011c0290032083c00180a9256a21944318793114e008c02a8319002a0ce4033809308a205040bb815f097612f467d40558046083c3a580a904622aec84f4023841e4ad443188a70032000c054808500aa11440118067802a41dca3f809280ab083c01480a9001e047c02a8319019a15fc2fb850d0b0e0f9202ac085041e008e11880228053006410780a900aa0d2466380770112019c22880290bee40fc2864089a56a219c4408021001e047c2eb8f03230e0f7430840779a0a0dfc662406783fa339202ac0a9068a006400180a9004201540828015063e050c56c808902a62c9465f905d2a46175c271806680ab006410780030152003c08f8055002a050c56c808902a62c943a592b5260a218c0c088a728fe019c63784e30966125433e405580061d440548021001e045410b803706da046c087813100aa075c03b80370ea20db402a812b01f22674a478e3102da06f49d240898152005418f814315b226446604019815204343a5801918060c7c0ae936d287d0066054900b021a02a400c85f504f216545a740198152043410792b510c21fcc43287c700321d2c00190e9169e4d7c36686cf0b2a09d484f8c1518160b8c2104019821a083c05493ab0462306a001c0030112026c04880b90152006422891708033031c00c80a9175a175405482c2818f00640548bb08173030c044409181120244973808a812302a45f98c1702522972045cbfb0662299a044c0a906f2000c054808922aa022c04887bd02a2339c67188f3265502466708d1d0f7a346494f81a88117022400180a927ad0226090811b011202a4007811f08a20244045818d26ae16144eb81b701c9022e09e80a90122043c6f4815b0115024608d80890152008400780b90872063407d80c7001e008408d843908a2047c09880ad0c9242240488160818f4c7c0f784510242046c0548021001e047c05d834b068a03ac33a816b00de397405694870cee0a9c122851f0d621a8205cc10f015237a422881210112003c08f815b03de072405c80c7042a19140728ae304362b2a072c1450c8a00b407a80952b8211e474f40c78152340c69a8d4915ce051429840b988a202a445f87bd018e039467b81450171031e05480c715722acc2ea95b0818f536c10a40b9a87e0392045c0a902ad0226045808901523c3c2ea910d1919022e045800301524afa045c0a9150a11440458119190d022e22880a9150a1ef422b8c88811302a428040038042003c08f84090006022414e81250152022c04480a9013600645bc4089800610240548021001e022405c80c70bb2046c0798379170204c40e48111151a0852063c0b90112000c20480a90042003c08f80c702a2049608d82111f35031e05c80c70f7a3522063c0890172000c0548021001e175c237880302360de43e88b811f3604c40e482770b9e068414a40b9815202e49e880c70662294a063c0a927a22ec205cc0a9278602e404485d90516085205cc0890bb202a40618ab7157202e438b926c817302e43228a9c818702a4045d2e727850226054900b000602a40108089011646dc4eb864526ad022e08680a90115022608680a90112022e2e989d68113000c010800f023e020486040038112043418c840901520084007811f0236022c22980c3000611044ed89d6818702a4204845319960d14061864c811702240868595025902260548345050a031c075840901124a7c0548021023e19d405d808b01f60c0c83786af06e6048c18885cc824709fc33b40fb821e02a46f440eb821e02a41a282ff1bd1031e090810f01520d1411e851d018e08f428c800f0812022494f802102b20a1405483450cea048408f80eb062e1f540f785371da903ae0548345021e07a2045c0a9175629345ee823b04710226044840901520544045809a8187043c0548de9290e0172045c0a9117e140c43188310116046c2048565042e0a14010800f023e043c0ff80c312f61acc07d8ed4818710242b28217021e07fc27582850042047c1f184c50996104c06186ab010243bc79540c3815200841a280bb05fe085490a84f1054e048a045c4090152085c1428021001e489c34f86b10d66046c1a2889f00ca063405d824f0a524c7c1d18769251e022a04dc0a906f1022618c87bc8043029c04d80a9004205244bc90510186043c09091cb0112114435d84b301d604dc81c40898bde00860a480a701361d440108453024a022438286ba8113029c0fa90d28043008401dc09d011100862f285e708a2026c3a881490242043c053800f023e15e484184b30dd6194c01080eb007611820a4c10f018601a42a688f7056e02ea04dc0a7013504ee007811b01e64b7c09841338bae0caa07dc49d096501de766821480373c0c77a801b1d01003e007804d021e053a02cc06911f900a60b38ced046233ba007d21d001e0164215842908a2047c03b8029273a56b400580fb1e5a02a403a8f1d0b9903ee014800f09764e74006832f280610d2014c07700b2)) (q (ReplayFast.packedGroup 6 0x42741779188801f3abc04080691e0a003c7624069a1da05c2033d09902ea07b2032c00305890176328822b12590166955852280ab08dc8a68401228500de001845c805f044c11a4029885e0902011c35500f50086500913f02190056017802c802310bc41a400f84b63b42001c0a900460154008800f069606740118055002200a400a80a922aa003c0f288010fe61eec1a5800306da046c66a813104ee4b7c9b79580801f015400a87bd00aa0054011801101b2346490b88010fe620243ff8c91184a000c01b8021001e01641b6811b021e335402e95610d9a345c9b784c104ee117c0b4931f03a9017627382411a2e0e349fb8d15199205ac2df405980aa0054011801101b23464648874d0f4a02ba02ac0c30029004600180a90042003c02a82150236004402e80fd00ca085402a805d01fa004400780210006008c090810f023602a43a8836d02760d1433a805903fe062c0c785c30b7e227a02cc0a900220084001802300aa016410a805d01fa0db409d83450cea046c7a085591996114a02ec00f0042000c01180590242043c08d80a9005a1a4c7a48345069616ec3a8867500ba44b40ff405d81564292008c055042a0054054810d17f6299c5ac874d028a00449e94059a632008401b800302a6043c07c81c50152003c7318b81113e0db496f805d068901563de8014806f005403b87bd00ee01bc0018059006e054c01180a90042003c02a806700a61a6438383710072387c03483fe80ef01bc054800300b200dca7e801500521fac045913d0cea175c111803880df008c00a80a900de4b9c893406f8046000c02c8037015e090400a80a9033a1ef402986991922081c68b86ef0e0e0dc401c826100d3177c8af405981820162032c34b170204c474b80f280b30a1408e4023804600a697380148047114400180a9001e008c0148751152612cc1e2806500b20a8436788ff0fd6019c10b84e9021e08540eb893880cf054c02a802c80cb008c54984b3015200a4001803702a6015401687eb00a618ea02ac0fd072100a65a9811c804702a41a58451000602a4007811f00461a6443c8053012a00a47838075281500a604a88790d321d440f781eb1e0e1bbc247402380061d4422880a90042003c1a2891d0cea015401181ef03d605ac03784b301da1ad430485cd042a08cc0c4402380aa02a41a286750042000c3a8891d062e008ca8a84e900520324076837112ae094421e85d080ab02a41a286750042000c3a8891d08a20c0c03a802309d200a406482b101da0dc40c8895706c204fa014c6f50005008e0108003123a1144054800f0e2a1c2c10b80cf021e10e407c81fa803312e408240158152006460b80030042003c0118217002a046c014845109d20db4032843925be01dc09889011172101c06440298006008c087811b003202a46788c170042003c6708029029e012c02a80190152305c6788023039200a60548cff19c2175c6438ab7028a008400783ad2069008e0548019190e2adc678814519fe305c0108153004633844cf85d702363d42011c0a900322adc6788153190e05141b88c170006003c08f802300d200a433e902f078a1562014c5770042046c0ac85d106b60372011c0a900322adc678800302a6321c0a2800f023e3a7c08781210046416c0f384b3092a1c1c73c4023803202a467f85951755006600180a9001e047c00c8a5d15721d2c01180d908a22acc2fb8067011253f45138b250a1a4c142c38028811311440548021001e085c00a890109d2033c0328439224a22e420380c904c501de04b845100060084007811f042e0db496f931f1cba40340d783a880cf006401180d9012e02a455c8451156617dc3a58a5d00060084007811f02a613a41b693bf021e10e496f888d029e244c025827c80ab0db444f92df02d1008e00c80a914ba2ae42eb8fe910ce22047118a40803302a4010820f003232245f9874b00462c3c0a98b2524fe218c453811b00aa4a8c63f4055815232243a5800f023e114464085f72792161c0d280299d3e07647c2402381520064644874b24fe218442b8003023600545f9820f0042003c01192bf09d20db421c83e325be12d40b4931f1201008e0548c8902661654a414019841e000c02a8019002a043c01192b510ca1e4c10a80892405008e01080190006008c01b810f002a085c02a820f001e55843668067256a21943c981d5027a03e40ad8178803301543a58029004619d400c820f000602a403b86cd21d2054c59285f52a6614342c3809301224162049c4e301de02bc18c94d280ef083c02a92b510ca1e4c01480230cea006400180a900ee02442c685590bea14342c3942306322c94a80817b010a2bda048c0030ea202a4010800f023e1c54ad68153164a418481883dd1d4d01de00187510152008403b87150236195411e890880ef163433a875127ce161c28685f50ab1015610780a900aa33f403b8b291ca2229c431850480ef000c00a810f00ee07440a290dd0113056c2df40778042000c0118751006e0db4087811b042e015401486750032003cab086c90bc6019c0e88065132e19dc98f88ac80cf00dc73187510b1d015600180230ea200843668055006e249202ac023000607440a280290d9a43a400c820f0152003c08f8b2902a60dc4282819710c6229ca3f8ce308a2138c637952317de) (ReplayFast.packedGroup 6 0x326c6548cb50d8a061c071874123aa481c43093250522503a022c01f008a013e9a68c9e808b17dc027888d008a3a1c655404f809e007a022c5f7003e1d2c3fd888d1d0e50a463e936f052200d201ec01f00ca084c014839500060ddc58d8b13162e2c343a585f70d8e0df4578805b111a00f430a93450cc6161c30b80ef0089016e58d804f8e96243a014c36906d62c6c58b91c5163d007e0328029003e2e0c8df8a8e80532fec656805b1962007c076807118ee0da40148b83009e018a038cbfb195a016c65885d5170601e40388785111a388a03ccb83003e0c6411f825280e32fec0768cad003e016c6588ca518922e0c027839706322a3c129820b278a19d493a80df193225a430280bf0c7612ca031c1010baa1dfc3c287d1111a0a6413488a280b70e2c27f8bfb170603b41b78b19040a00a4081401f80ca0e5400f404f809e03b200fc0ed003e004c027c083170501260fb85db0629011608c81da80873d6c17480dc806b32d407c8cb11312327a019c0c70baa03f2014d07501d9009e043817f21bd009639095c280231074008401f80f2006e99e801280330bbc016401380263bd400c86e71e0500660098ef50032487475a4019804a00d474080330b8e08b400d802700263bd47828019005a035c42d87af0f6e49bc3bc80431e021e5c00f8ed310d60a6c77f83f7084e3bdc2b4894d0051007e2e3822d0036009c00f804380263bd4ab58efe8033004c77a804d1e0a00d474085c7045a006c0138545043a37b400c8f010f2e1dac3d78599003e3b84769861d0b5e21ac14d83f7289a3bda014c0291df5009e01380131dea36c477f40278a8a004c77a8027009248fc74087af0f6e49bc3bc802500863bec77f84270053016c05a8ef8804b004c77a94531dfd007e0b987968033166407f40138026000c78140139dfe4c641d5801900264f347824013803200b477a8d57003e3a040098277008a3b849f0823c803f011c00cc5c70032006e01a92a480333ad401685c71dea00647408b990036013c03e9397001d006677f8ef50032102c77c801f004a3bea00cc0190051009601284090b4100960148487038e00b200cceff00c6009477a81c7005a041424380191df5018e77a8f051f5a122c01693831dfd00d63cf8efe80373bd42458487020a3c1477d8eff004a00662308495003218cc038843480273bd47408ed3052216bc01a80131e0a009478085430b8e2e6404e900f18e21f349358779105a21eca4492c3040a11841eb877d1dfe05bc33d8ef880273a047698ef50b8e2e6477f8063005a006c00980d51d69006e0318ed31dea3a0404c82910b8e217c40a801b045e203c0c1926b201e038442a40639d023b4c2e38b991dea4a4c407926b013a403a009c63900263eb2027cef50b8e2e64740804f00c6020478281731da6035604e900f10d61f34935878d10f62c74322894480c73c042ca851108c2018c03a80e71df1013e2e38b991d0203cc9528ef501e63ad402781731da5013e01a8543009e078c06a819b028e0422079cef50a863eec76992c310f649ac807829b07ee1a24230402b8c7605ac33f802b06b218d447f836518e500ae31d816b0cfe0a84015825506ae1fba074c4bb1c1d02de08c875125c101ce43388810f06219440f80830b2a388c08083e104e2150c208803503e2028a003c13d00e602dc0038b0f25ce2c62003ce83000e4b9c9bf80f2800f03b4643874d000d02de1b58073027a000c0748b1901da31dc5c18205016e040e0c18083266903a609e81190ea203a406080a901f603943a585950412060c89a850b0a1a02ac43088670e2e24743f9888106a602247118291285503a609e821301d22c345788b1b01064ad42ca88670a261e0c44087170202388c14880a281d3084c05b850510ce1e0c080810301060764946823880e704f45fd80cf143e04cc5a4820925ce2fcc1b5810d17e24ad43a58595145a01cc0c1886510c2219caab80e90a260efc5fb87c70fe61e0c44087170f4e0d4c0808e23048606c208cd33d023204540b041198c4219543298119022104ee99e813a808b150402241439b6a0012027c291009d03fe52580fe826f18140884003828600dc088805100ca1d4c09b8003017504de1e58447026d050e2598142814f067c958849b06ca18ea028c1430386029c0888c7b01760144053814b02861b5c08880bb0006067c1148064817f0e6405f414f873205220a5c4bb0285052615581d2828b3d740438fe48287029c70740038c0a03dc0018036828318a4a3e41398332132409c413fa0fa0a447ac400380060dea010c003004100060018000807700ec0b1413d800624f2074c00301d104ee001824a826f00ec0f941338006462a098c003035904ae001859a825300ec7b940d38006034a092c0030c3d048601d9082823f000c7b1411d8006238208dc0032161046601d88e8822b000c25f4113807617ca088c00308b5043e00189b881fb000c4df40fb800627ca07cc003140903ce00189f481db000c4ff40eb8006273a072c00313a1033e00189e0819b000c4d740c9800627ba063c0031385030e00189f88183000c50040b9800626b2055c00313ed02a600189c68137000c4de4097800626ca049c0031381024600189aa8117000c4da4089800627f203dc003137501de73985bd176501be0fc90a880d3))) (q (q (ReplayFast.packedGroup 6 0x40b9800300120e541cc8397002e41b401a80dd05be0bb4015805d0cd60aa496e401780520e5c1cc839500724f340ac80bb1306005c5c54039872e0e54003800102e6000c004803501ba0b7c176802b00ba18b418393bd006700f40ff4029872a05cc001800900523b2a015c043027e019a014d27302c10006032839707320e540b98009000200ac01480330b3204a412b851912a2050415a4033800600dc0048001009a03c2014c065072e000c01b8009000200ac1ca8173005200cc01f804b009a10e49698041034e4032019c59902aa09241e0402b801601b41e0402980ca0e5c8368029223e095c00583c0805301940b980030afa252c0204009808e00ac0328029072a045c0308009294a168401990ea801302ec3cf800900ca0e641cb80290056000415582a903ae00e40d9836f0196034476492cb03c100e6014812506ee04643778059007100ae6db802a8013011c03280bb1b420aa42678399072e0024022c005000d000602286890001005e15480098b820522000c04524e604540b0806507324c7c9e68037083202ec155921d009e002400b80490001013e0229273022a2e42024c567132d00ce18c8032808b26a401b841b083a10640b440419b420e541cc8035000e0104097805e808300d418c800703a6017a01ac1b900c900ce019804706de08646d080290cb600040e58007006a22f402082df05d24252020d01105ba3f9a01ac65b0d2e57040e58007221242bc17482dd2022188c6ef80490b8100ce6d08007008e072c0479109039636840148007008e001445e899703660dbc10c8033023617bc0988241252214ac3b3403381960344014821906de011c0038da1000a072c88488bd132e00b40198113037e00d401ec2a9017500d60038da1008e0014014821906de072c88488bd132e00b401980011e6e12da019c1d10002001c16a80570c9e30c48e5806f07320bbc1ae907f214e0ab42ea8710805f3a2c74f402980220da40854011808e00a4884836906d6034c0928007099e00bc01986392b5a014401a803d017600440208c2306aa087a020c399072e0dac02082652b820f4a020c35b03820282008c239294a02c450f80eb16be1cfc361801116ad00f605d8007029e087c412819f029e18ea01ac02906d200bc01995ad099e001c06991091d5e02ec1cb8399029e0aac1c1821f0b062094053807480670da400384cf01760dac0a180d3073200140a4803184ca0442015c4cf02c100a6267804102c1008608780fd01361d2c0158091004201ec97e8863114e04ac0c292c9000d008601480c70d9a001c04d8003019a00ac04880fd021e047c0a98021012602dc06c94a5254500ae014813d018d00a6014888d0eb203f47f4809a80531b6407e80cd0066388c05c40218222051ca7386830c86066c0a980f50cb608248e88863114e219c3c194dd004200a4557836b157100a62c980b9034600a452d40218c86051c8e88865109e123422f889d00421a0c0cd815301ea196c104816526020cdc3318669006200ac04b955f270d00c625d9058805702cc2239425149100a61b58a5d0346022a010c3210299007e96d80811281001e00f800717f1007e0328007003e0084067932310c621dc0148a1f0e9604f41b48c0117e21b1417b94470b92001c5a4801f0042033c99188670f0621943c98213005600a452b8133278a040405181dd18e200c40bb402b800e033c010801f0e96084c991856f000e2d22014c007019e007c0108133044a295a010c10d000f007c0148021036a001c9bf80f8800f007c010874b0052066c032839900060dac003802b006a03ec0c1803d01560fcc0228899024e247427180c50326080409c80b12b4d00f6032836b006a03ec01080290a7e007a015c00700ca0dac00f80210e9600a49bf8399072e0e5407d808903061b1c97e84c310c20f8c3f9939526de032413b915304ca3aa4015819e800f0084014801f007a17dc9bf80e50a2a164c003403da6fe030a01ac01f00524dfc010c029033600840608065003e1bfc2af8cb503060dac63c4007800e185a014c065072e007c014803501822c6c1b78369196a31e436281bb192602ec07b803d031e13941f9934303fe04d48a9403d817600d4060801f00ca0e5458d836f196a0da463c80291952061c72688610fe6215ca1b936f14060b1c13b83e304ca3aa48a49152806b019401e803501520dbc07c4035807a019402d836f171200f4032805b06d20dbc63e801f006a013a02dc065006a00f458f836b161a007c578804f80e64ad201ec01f269a00d400f85d500ca02a41b480fb0d8a4caa01ac065003e084c06080a906de0da407c80fb0baa039438085fe8053019401480c1018602a42fb836f06d203e407d86c5017900a600f8213005200d458d8b130e9617dc07182f9015e00f4271891f163d00f600f8b1b0bee084c3a580e305f202bc0328399000600f40228b1f06ee175413d8834808b046448e403d9636007c30b918115e100d600f806506de00f4027803d006a02c422980e3003e1d2c0c7806506de0e5c00184e5039a01141f189370baa007c6068a94808b136c47c8438806b00f4032836f003e084c3018034807b01941b4836f003e31e464d8cb50e82038c36282130a164c94995829101462a4403f82388053007c1098065005200f41b7804518f2) (ReplayFast.packedGroup 4 0x4083401f828a041200ec01d003e000408a948f02a64b8c09e80650eaa0da425990d32636191c31d86392b82095c007812c803f01941ca801d000204ea00ec06503564c646d08003257202046f6933d000e168c000869b023a004c07f8203281204bc05f84390886044200ac1cf0059003604180850041002e043801480030194005931f005600740058da1072e0e5400b8755000202040038023001a007c35e8161004a19cc035402580064abc8498fab05ba0a4c8b6400d8d2e19dc052800d0781000600b8395004a1aec3aa8003003a158400581110242000405d82810f4e093c0a94025803a002c6d080170eaa000c99e90ff0d3619dc05682af087200da00ec00b072a005c3aa8ded0049002e005921d072e0e5400b8755005600740118044803b00ac99e800b072a005c3aa81610d2e0a0c9ce400ba67a002c040801702320e5c1ca87550176058434b80270cee048c00e86950c46001cae092b10051002e00b800b072e1d540ac8395000e0014011802b8002044413280ba80170e5c1ca80170eaa000c47e9051001615840228121022200dc1fa80230b89002e00b83950eaa1adc338822924e6001c929800b07aa00bc2304017802e0192014ce9f08c20b7c02a4027800200c200bc39501d1002601390a7003246da000c065000e)) (q (ReplayFast.packedGroup 3 0x3c1a3808d0221003e0048395057a000c0078cc3026e147a007c00900060254007933d045a0bf412f8020801f000c029946d0013000c31693bd0c724cf41168021001e01941cb839901b60c1c01940038006133c7078003099e000c0048015002e182403280bb0d5a1a6c1cb801100ee00c415485e2802b001c99e822d01ae021c1ee8014801300240034003822a000a004c22d010e006485a4003a67a08b400380d7010e000c016800905de01a47ce801f001a4cf403e951307ba3b3404f91b4804708b4137902c80430004096803700ca0dbc0108017000e000c08c839521fa00ec0008273267a047400e80d68043) (q (ReplayFast.packedGroup 2 0xc72001c065072a1b640868007025a383c08e933d003a035c040800d0b2a3b0499e811502c200840028007003a000a002d33d04d209ac0094003800608b400280810045000e001862d0011000e032800700064cf41ca800b003a0582004c003159204649d74003822a000c00e8e0e800700241ca8003048e) (ReplayFast.packedGroup 1 0x2000c08a8017000e383c08e933d0042007400d8335063a29b433a811904e6035a001c01700ca001c0018159072a04749e6801b1306)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31007 : (runProg 6 (evenMask 217) (s31007,get4 s31007 0) p31007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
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
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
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
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h44 h46 h76 h84 h86 h88 h90 h94 h100 h104 h106 h112 h120
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31007 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,Z7080,(R u1 Z5 1)⟩,⟨Z758,(R (R Z4823 u90 90) u120 120),(R Z7810 u44 44),Z758⟩,⟨Z1919,(R (R Z5339 u86 86) u90 90),Z1919,Z1919⟩,⟨(R u127 Z2849 127),(R Z6435 u46 46),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u36 Z159 36),Z3823,Z7192,(R u36 Z159 36)⟩,⟨Z1064,(R Z4964 u76 76),Z1064,Z1064⟩,⟨(R Z2134 u106 106),(R Z5534 u90 90),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3068,Z6719,Z3068,Z3068⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4192 u84 84) u86 86),(R Z7392 u46 46),(R (R Z376 u24 24) u40 40)⟩,⟨Z1371,(R Z5071 u84 84),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5748 u112 112),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3219 94),Z6826,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z618,Z4536,(R Z7647 u44 44),Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5230 u84 84) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2635 113),Z6038,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3394,Z6945,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3656,(R Z7113 u44 44),(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4906 u76 76),Z7841,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1957,(R Z5384 u86 86),Z1957,Z1957⟩,⟨(R u49 Z2927 49),(R Z6555 u46 46),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R Z7233 u44 44),(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),(R (R Z4988 u76 76) u120 120),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2229,(R (R (R Z5568 u90 90) u106 106) u112 112),Z2229,Z2229⟩,⟨Z3108,Z6739,Z3108,Z3108⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4252 u84 84),Z7451,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1398,Z5116,Z1398,Z1398⟩,⟨(R u113 Z2529 113),(R (R Z5819 u106 106) u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3247 63),(R Z6870 u46 46),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4680 u112 112),Z7676,(R Z692 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5255 u84 84) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6134,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3456,(R Z6996 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3686,Z7143,(R u65 Z64 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4926 u76 76) u84 84),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u104 Z2004 104),(R (R Z5416 u86 86) u120 120),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2980,Z6599,Z2980,Z2980⟩⟩,⟨⟨Z269,(R Z3996 u90 90),Z7264,Z269⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R Z5025 u76 76) u112 112),(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨(R Z2318 u46 46),Z5603,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3124,Z6761,Z3124,Z3124⟩⟩,⟨⟨Z471,Z4328,Z7577,Z471⟩,⟨Z1414,(R Z5189 u112 112),Z1414,Z1414⟩,⟨(R u49 Z2546 49),(R (R Z5863 u112 112) u120 120),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3267 63),Z6888,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z712,(R Z4749 u76 76),(R Z7744 u46 46),Z712⟩,⟨(R u36 Z1770 36),(R Z5290 u84 84),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2744 113),Z6199,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3505,Z7025,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R Z7167 u46 46),(R u1 Z103 1)⟩,⟨Z978,(R (R Z4944 u76 76) u86 86),Z978,Z978⟩,⟨Z2084,(R Z5504 u112 112),Z2084,Z2084⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6679 u44 44),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4094 u76 76) u106 106),Z7304,(R u15 Z308 15)⟩,⟨Z1292,(R (R Z5047 u76 76) u112 112),Z1292,Z1292⟩,⟨Z2347,(R Z5721 u112 112),Z2347,Z2347⟩,⟨(R Z3199 u30 30),Z6806,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4408 u90 90) u112 112),Z7609,(R u15 Z531 15)⟩,⟨Z1490,(R (R Z5208 u84 84) u90 90),Z1490,Z1490⟩,⟨Z2593,Z5999,Z2593,Z2593⟩,⟨Z3323,(R Z6912 u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4785 u86 86) u90 90),Z7775,(R u15 Z737 15)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R Z5311 u84 84) u120 120),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨Z2778,(R Z6275 u44 44),Z2778,Z2778⟩,⟨Z3553,Z7044,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3618,Z7098,(R u1 Z18 1)⟩,⟨(R u15 Z762 15),(R Z4842 u106 106),(R Z7814 u46 46),(R u15 Z762 15)⟩,⟨Z1924,(R (R Z5349 u86 86) u120 120),Z1924,Z1924⟩,⟨Z2860,Z6459,Z2860,Z2860⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3829,Z7199,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1074 u86 86),(R (R Z4971 u76 76) u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2146,(R (R Z5539 u90 90) u120 120),Z2146,Z2146⟩,⟨Z3086,Z6725,Z3086,Z3086⟩⟩,⟨⟨Z380,(R Z4202 u84 84),Z7397,Z380⟩,⟨Z1382,(R (R Z5084 u86 86) u112 112),Z1382,Z1382⟩,⟨(R (R Z2478 u40 40) u46 46),Z5790,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u94 Z3223 94),(R Z6844 u46 46),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4544 u120 120),Z7651,(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5234 u84 84) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2652,Z6071,Z2652,Z2652⟩,⟨Z3412,Z6968,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3665,Z7117,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4912 u76 76),(R (R Z7845 u44 44) u46 46),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1962 104),(R Z5388 u86 86),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u113 Z2943 113),Z6567,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3874,Z7237,(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),(R (R Z4995 u76 76) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2237,(R (R Z5578 u90 90) u120 120),Z2237,Z2237⟩,⟨Z3112,Z6745,Z3112,Z3112⟩⟩,⟨⟨(R u1 Z426 1),(R Z4270 u86 86),Z7477,(R u1 Z426 1)⟩,⟨Z1402,(R Z5145 u120 120),Z1402,Z1402⟩,⟨(R u113 Z2533 113),(R Z5833 u112 112),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3252 127),(R Z6875 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R (R Z696 u30 30) u46 46),(R Z4718 u112 112),(R Z7680 u44 44),(R (R Z696 u30 30) u46 46)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5261 u84 84) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2701 49),Z6140,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3464,Z7003,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3703,Z7149,(R u65 Z68 65)⟩,⟨Z940,(R (R Z4931 u76 76) u84 84),Z940,Z940⟩,⟨(R u104 Z2010 104),(R (R Z5427 u90 90) u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2987,Z6619,Z2987,Z2987⟩⟩,⟨⟨Z275,(R Z4034 u112 112),Z7281,Z275⟩,⟨Z1236,(R (R Z5029 u76 76) u106 106),Z1236,Z1236⟩,⟨Z2328,(R Z5621 u112 112),Z2328,Z2328⟩,⟨(R u127 Z3151 127),(R Z6774 u44 44),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z480,Z4348,(R Z7592 u44 44),Z480⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5194 u84 84) u86 86) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2550 49),(R (R Z5870 u112 112) u120 120),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3271 63),Z6893,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u94 Z716 94),Z4759,Z7756,(R u94 Z716 94)⟩,⟨Z1791,(R (R (R Z5295 u84 84) u106 106) u120 120),Z1791,Z1791⟩,⟨Z2755,(R Z6219 u46 46),Z2755,Z2755⟩,⟨Z3515,(R Z7029 u44 44),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,Z7171,(R u65 Z117 65)⟩,⟨Z985,(R (R (R Z4949 u76 76) u86 86) u120 120),Z985,Z985⟩,⟨Z2102,(R Z5510 u90 90),Z2102,Z2102⟩,⟨(R u63 Z3024 63),(R Z6691 u46 46),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4108 u76 76) u112 112),Z7340,(R u15 Z320 15)⟩,⟨Z1302,(R (R Z5054 u76 76) u120 120),Z1302,Z1302⟩,⟨Z2394,(R Z5725 u106 106),Z2394,Z2394⟩,⟨(R (R Z3203 u30 30) u46 46),Z6812,(R (R Z3203 u30 30) u46 46),(R (R Z3203 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z556 79),Z4440,(R (R Z7623 u44 44) u46 46),(R u79 Z556 79)⟩,⟨(R u94 Z1529 94),(R Z5214 u84 84),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2597 49),(R Z6012 u44 44),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,Z6916,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4795 u86 86) u112 112),(R Z7788 u44 44),(R u79 Z742 79)⟩,⟨Z1892,(R Z5318 u86 86),Z1892,Z1892⟩,⟨(R Z2800 u120 120),Z6286,(R Z2800 u120 120),(R Z2800 u120 120)⟩,⟨Z3572,Z7050,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7103 u46 46),(R u65 Z22 65)⟩,⟨(R u15 Z766 15),(R (R Z4886 u106 106) u120 120),(R (R Z7833 u44 44) u46 46),(R u15 Z766 15)⟩,⟨Z1943,(R Z5364 u86 86),Z1943,Z1943⟩,⟨(R (R Z2882 u24 24) u40 40),Z6483,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3842,Z7218,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1086,(R (R (R Z4976 u76 76) u90 90) u120 120),Z1086,Z1086⟩,⟨(R Z2212 u44 44),(R (R Z5555 u90 90) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3096 u44 44),Z6729,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z390,(R (R Z4228 u84 84) u106 106),Z7424,Z390⟩,⟨Z1389,(R Z5106 u90 90),Z1389,Z1389⟩,⟨(R u49 Z2514 49),(R (R Z5798 u106 106) u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3234 63),(R Z6852 u46 46),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4600,Z7658,(R u79 Z656 79)⟩,⟨(R Z1629 u30 30),(R Z5241 u84 84),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u36 Z2664 36),Z6090,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3433,Z6973,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,(R Z7133 u46 46),(R u1 Z40 1)⟩,⟨Z879,(R (R Z4917 u76 76) u112 112),(R Z7849 u46 46),Z879⟩,⟨(R u104 Z1966 104),(R (R Z5401 u86 86) u106 106),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u113 Z2953 113),(R Z6584 u44 44),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z247,Z3878,Z7254,Z247⟩,⟨Z1168,(R Z5003 u76 76),Z1168,Z1168⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R Z5583 u90 90) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3116,Z6749,Z3116,Z3116⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4302 u86 86) u120 120),(R Z7485 u46 46),(R u65 Z441 65)⟩,⟨Z1406,(R Z5162 u120 120),Z1406,Z1406⟩,⟨(R u113 Z2537 113),(R (R Z5843 u106 106) u112 112),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3257 127),(R Z6879 u46 46),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z704,(R (R Z4737 u76 76) u90 90),(R Z7684 u46 46),Z704⟩,⟨Z1737,(R Z5267 u84 84),Z1737,Z1737⟩,⟨(R u49 Z2719 49),Z6158,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3489,Z7007,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z87,Z3716,(R Z7159 u46 46),Z87⟩,⟨(R Z964 u84 84),(R (R Z4935 u76 76) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z2060 104),(R Z5485 u120 120),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨Z2991,Z6628,Z2991,Z2991⟩⟩,⟨⟨Z291,(R (R Z4060 u76 76) u86 86),(R Z7285 u44 44),Z291⟩,⟨Z1274,(R (R Z5037 u76 76) u106 106),Z1274,Z1274⟩,⟨Z2338,(R Z5643 u112 112),Z2338,Z2338⟩,⟨(R u127 Z3162 127),Z6778,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4362,Z7597,(R (R Z507 u76 76) u106 106)⟩,⟨(R Z1470 u30 30),(R (R Z5199 u84 84) u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2570 113),Z5963,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3291 127),Z6899,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4770 u84 84) u90 90),(R Z7762 u44 44),(R u15 Z727 15)⟩,⟨(R Z1813 u100 100),(R (R Z5300 u84 84) u120 120),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2762,Z6231,Z2762,Z2762⟩,⟨Z3528,Z7034,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3769,Z7179,(R u65 Z128 65)⟩,⟨(R Z993 u24 24),(R Z4953 u76 76),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2108,(R Z5519 u90 90),Z2108,Z2108⟩,⟨(R u127 Z3049 127),Z6707,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4140,Z7361,(R u79 Z341 79)⟩,⟨Z1341,(R (R Z5059 u84 84) u90 90),Z1341,Z1341⟩,⟨(R Z2399 u106 106),(R (R Z5734 u106 106) u112 112),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3211,Z6816,Z3211,Z3211⟩⟩,⟨⟨Z579,Z4468,(R Z7627 u46 46),Z579⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),(R Z5220 u84 84),(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u49 Z2610 49),Z6018,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3357,Z6931,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z748 79),(R Z4806 u106 106),Z7794,(R u79 Z748 79)⟩,⟨Z1897,(R (R Z5328 u86 86) u90 90),Z1897,Z1897⟩,⟨(R Z2804 u86 86),Z6311,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3579,Z7058,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,Z7108,(R u65 Z26 65)⟩,⟨(R u79 Z787 79),(R (R Z4898 u112 112) u120 120),(R Z7837 u46 46),(R u79 Z787 79)⟩,⟨(R u104 Z1952 104),(R (R Z5370 u86 86) u120 120),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2912,Z6539,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z200 1),Z3854,Z7225,(R u1 Z200 1)⟩,⟨(R (R Z1102 u24 24) u30 30),(R Z4980 u76 76),(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2219,(R (R Z5562 u90 90) u112 112),Z2219,Z2219⟩,⟨Z3101,Z6733,Z3101,Z3101⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4241 u84 84) u120 120),Z7432,(R u104 Z394 104)⟩,⟨Z1394,(R (R Z5111 u90 90) u112 112),Z1394,Z1394⟩,⟨(R u113 Z2525 113),(R (R Z5811 u112 112) u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3239 63),Z6860,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z669,Z4628,Z7665,Z669⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z5246 u84 84),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨Z2669,Z6103,Z2669,Z2669⟩,⟨Z3451,Z6979,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,Z7137,(R u1 Z44 1)⟩,⟨Z889,(R (R Z4922 u76 76) u84 84),Z889,Z889⟩,⟨Z1975,(R (R (R Z5412 u86 86) u112 112) u120 120),Z1975,Z1975⟩,⟨Z2965,Z6591,Z2965,Z2965⟩⟩,⟨⟨Z262,Z3882,(R Z7260 u44 44),Z262⟩,⟨(R u88 Z1216 88),(R (R Z5009 u76 76) u120 120),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z5591 u106 106),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3120,Z6755,Z3120,Z3120⟩⟩,⟨⟨(R u65 Z450 65),Z4318,Z7568,(R u65 Z450 65)⟩,⟨Z1410,(R (R Z5175 u106 106) u120 120),Z1410,Z1410⟩,⟨(R u49 Z2542 49),(R Z5853 u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3263 127),Z6883,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z708,(R (R Z4744 u76 76) u106 106),(R Z7736 u44 44),Z708⟩,⟨(R Z1761 u100 100),(R Z5283 u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2733 113),Z6163,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3496,Z7013,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3735,(R (R Z7163 u44 44) u46 46),(R u1 Z91 1)⟩,⟨Z969,(R (R Z4939 u76 76) u86 86),Z969,Z969⟩,⟨(R (R (R u104 Z2080 104) u112 112) u120 120),(R Z5493 u106 106),(R (R (R u104 Z2080 104) u112 112) u120 120),(R (R (R u104 Z2080 104) u112 112) u120 120)⟩,⟨(R Z3013 u90 90),Z6667,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4078 u76 76),(R Z7289 u46 46),(R Z297 u86 86)⟩,⟨(R Z1286 u90 90),(R (R Z5041 u76 76) u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2342,(R Z5692 u106 106),Z2342,Z2342⟩,⟨Z3177,(R Z6788 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R (R Z4393 u90 90) u106 106),Z7602,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R u94 Z1480 94),(R (R (R Z5204 u84 84) u86 86) u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2574 113),Z5990,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3318,Z6904,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4777 u84 84) u106 106),Z7766,(R u15 Z732 15)⟩,⟨(R u36 Z1822 36),(R (R (R Z5307 u84 84) u112 112) u120 120),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2773,Z6254,Z2773,Z2773⟩,⟨Z3538,Z7038,Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z141,Z3794,Z7186,Z141⟩,⟨Z1025,(R (R Z4959 u76 76) u106 106),Z1025,Z1025⟩,⟨Z2125,(R (R Z5529 u90 90) u120 120),Z2125,Z2125⟩,⟨(R u127 Z3057 127),Z6713,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z349,Z4172,Z7376,Z349⟩,⟨Z1364,(R Z5064 u84 84),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5740 u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3215,Z6821,Z3215,Z3215⟩⟩,⟨⟨(R Z588 u44 44),Z4520,Z7632,(R Z588 u44 44)⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),(R (R Z5224 u84 84) u90 90),(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u113 Z2624 113),Z6027,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3378,(R Z6941 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z752 79),(R Z4818 u90 90),Z7805,(R u79 Z752 79)⟩,⟨Z1906,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1906,Z1906⟩,⟨(R u63 Z2815 63),Z6411,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3594,Z7067,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3615,Z7081,(R u1 Z8 1)⟩,⟨(R u15 Z759 15),(R Z4824 u90 90),(R Z7811 u44 44),(R u15 Z759 15)⟩,⟨Z1920,(R Z5341 u86 86),Z1920,Z1920⟩,⟨(R u127 Z2850 127),Z6443,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u36 Z160 36),Z3826,Z7193,(R u36 Z160 36)⟩,⟨(R Z1070 u86 86),(R (R Z4966 u76 76) u90 90),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2135,(R (R Z5535 u90 90) u106 106),Z2135,Z2135⟩,⟨Z3071,Z6721,Z3071,Z3071⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4194 u84 84),(R Z7393 u46 46),(R (R Z377 u24 24) u40 40)⟩,⟨Z1375,(R (R Z5074 u86 86) u90 90),Z1375,Z1375⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),(R Z5749 u112 112),(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3220,Z6827,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z621 15),(R Z4538 u112 112),(R Z7648 u46 46),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z5231 u84 84) u90 90) u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2636 113),Z6039,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3395,Z6959,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3660,(R Z7114 u46 46),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4907 u76 76) u90 90),Z7842,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1959,(R Z5385 u86 86),Z1959,Z1959⟩,⟨(R u49 Z2929 49),Z6558,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3866,(R Z7234 u46 46),(R u65 Z227 65)⟩,⟨(R u88 Z1156 88),(R Z4989 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2230,(R (R (R Z5569 u90 90) u106 106) u120 120),Z2230,Z2230⟩,⟨Z3109,Z6740,Z3109,Z3109⟩⟩,⟨⟨Z406,(R Z4254 u86 86),Z7458,Z406⟩,⟨Z1399,Z5139,Z1399,Z1399⟩,⟨(R u113 Z2530 113),(R Z5824 u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3248 127),Z6872,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z693 u46 46),Z4692,Z7677,(R Z693 u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5256 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R Z2698 u84 84) u100 100) u120 120),Z6135,(R (R (R Z2698 u84 84) u100 100) u120 120),(R (R (R Z2698 u84 84) u100 100) u120 120)⟩,⟨Z3458,(R Z6997 u46 46),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3697,Z7144,(R u65 Z65 65)⟩,⟨Z917,(R (R Z4928 u76 76) u84 84),Z917,Z917⟩,⟨(R u104 Z2006 104),(R Z5418 u90 90),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2981,Z6607,Z2981,Z2981⟩⟩,⟨⟨Z270,Z4000,Z7269,Z270⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R Z5026 u76 76) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R Z2319 u46 46),(R Z5604 u112 112),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u63 Z3127 63),Z6762,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z472,(R Z4342 u106 106),Z7588,Z472⟩,⟨Z1427,(R Z5190 u120 120),Z1427,Z1427⟩,⟨(R u49 Z2547 49),(R Z5864 u112 112),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3268 63),Z6889,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4750 u76 76),Z7745,(R u94 Z713 94)⟩,⟨(R u36 Z1771 36),(R (R Z5292 u84 84) u106 106),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2745 113),Z6203,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3506,Z7026,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R Z7168 u46 46),(R u1 Z104 1)⟩,⟨Z979,(R (R (R Z4945 u76 76) u86 86) u106 106),Z979,Z979⟩,⟨Z2086,(R Z5506 u120 120),Z2086,Z2086⟩,⟨Z3018,(R Z6680 u44 44),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4096 u76 76) u106 106),Z7322,(R u15 Z309 15)⟩,⟨Z1296,(R (R (R Z5051 u76 76) u112 112) u120 120),Z1296,Z1296⟩,⟨Z2382,(R Z5722 u120 120),Z2382,Z2382⟩,⟨(R (R Z3200 u30 30) u46 46),Z6808,(R (R Z3200 u30 30) u46 46),(R (R Z3200 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4412 u90 90) u120 120),Z7611,(R u79 Z550 79)⟩,⟨Z1491,(R Z5209 u84 84),Z1491,Z1491⟩,⟨Z2594,Z6007,Z2594,Z2594⟩,⟨Z3324,(R Z6913 u46 46),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z738 15),(R Z4786 u86 86),(R Z7782 u44 44),(R u15 Z738 15)⟩,⟨Z1871,(R Z5312 u84 84),Z1871,Z1871⟩,⟨Z2779,(R Z6279 u46 46),Z2779,Z2779⟩,⟨Z3559,Z7045,Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3619,Z7099,(R u65 Z19 65)⟩,⟨(R u15 Z763 15),(R Z4869 u106 106),Z7815,(R u15 Z763 15)⟩,⟨Z1930,(R Z5352 u86 86),Z1930,Z1930⟩,⟨Z2870,(R Z6474 u44 44),Z2870,Z2870⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3830,Z7201,(R (R Z189 u76 76) u100 100)⟩,⟨Z1075,(R (R (R Z4972 u76 76) u90 90) u106 106),Z1075,Z1075⟩,⟨Z2156,(R Z5540 u90 90),Z2156,Z2156⟩,⟨(R Z3092 u44 44),(R Z6726 u44 44),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4204 u84 84),Z7413,(R u88 Z382 88)⟩,⟨Z1383,(R (R Z5085 u86 86) u120 120),Z1383,Z1383⟩,⟨(R (R Z2479 u40 40) u44 44),Z5791,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3224,Z6846,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z646 79),Z4548,(R Z7655 u44 44),(R u79 Z646 79)⟩,⟨Z1606,(R Z5236 u84 84),Z1606,Z1606⟩,⟨(R u36 Z2653 36),Z6079,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3417,Z6969,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3666,Z7128,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4913 u76 76),(R Z7846 u44 44),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1963 104),(R (R Z5393 u86 86) u112 112),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2946 113),Z6571,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3875,Z7248,(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),(R Z4996 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2238,(R Z5580 u90 90),Z2238,Z2238⟩,⟨Z3113,Z6746,Z3113,Z3113⟩⟩,⟨⟨(R u65 Z434 65),(R Z4272 u86 86),(R Z7480 u44 44),(R u65 Z434 65)⟩,⟨Z1403,Z5146,Z1403,Z1403⟩,⟨(R u113 Z2534 113),(R Z5834 u112 112),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3253 127),(R Z6876 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z697 u30 30) u46 46),(R Z4733 u76 76),(R Z7681 u44 44),(R (R Z697 u30 30) u46 46)⟩,⟨Z1712,(R (R Z5264 u84 84) u112 112),Z1712,Z1712⟩,⟨(R u49 Z2705 49),Z6147,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3465,(R Z7004 u44 44),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3704,Z7150,(R u65 Z69 65)⟩,⟨Z941,(R (R Z4932 u76 76) u84 84),Z941,Z941⟩,⟨(R u104 Z2013 104),(R Z5429 u90 90),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2988,Z6623,Z2988,Z2988⟩⟩,⟨⟨Z282,(R Z4052 u76 76),Z7282,Z282⟩,⟨Z1259,(R (R Z5032 u76 76) u112 112),Z1259,Z1259⟩,⟨Z2329,Z5623,Z2329,Z2329⟩,⟨(R u127 Z3152 127),(R Z6775 u46 46),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z483,Z4350,(R Z7593 u46 46),Z483⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5195 u84 84) u86 86),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u49 Z2551 49),(R Z5872 u120 120),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3272 63),(R Z6896 u44 44),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4761 u106 106),(R (R Z7759 u44 44) u46 46),(R u94 Z717 94)⟩,⟨Z1808,(R (R Z5296 u84 84) u106 106),Z1808,Z1808⟩,⟨Z2756,Z6223,Z2756,Z2756⟩,⟨Z3517,(R Z7031 u46 46),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7172,(R u65 Z118 65)⟩,⟨Z986,(R (R Z4950 u76 76) u86 86),Z986,Z986⟩,⟨Z2104,(R (R Z5514 u90 90) u106 106),Z2104,Z2104⟩,⟨(R u63 Z3025 63),(R Z6695 u46 46),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4120 u76 76),Z7341,(R u79 Z334 79)⟩,⟨Z1303,(R (R Z5055 u76 76) u120 120),Z1303,Z1303⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5728 u112 112),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3208,(R Z6813 u44 44),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z557 79),(R Z4444 u106 106),(R Z7624 u44 44),(R u79 Z557 79)⟩,⟨(R u94 Z1530 94),(R (R Z5215 u84 84) u106 106),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2598 49),(R Z6013 u46 46),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3328,Z6917,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4796 u86 86) u120 120),(R Z7790 u44 44),(R u79 Z743 79)⟩,⟨Z1893,(R Z5319 u86 86),Z1893,Z1893⟩,⟨(R (R Z2801 u86 86) u120 120),Z6287,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,⟨Z3574,Z7051,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7104,(R u65 Z23 65)⟩,⟨(R u15 Z767 15),(R Z4888 u106 106),(R Z7834 u44 44),(R u15 Z767 15)⟩,⟨(R (R Z1945 u40 40) u46 46),(R (R Z5366 u86 86) u106 106),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6491,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3847,Z7219,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1095,(R (R Z4977 u76 76) u90 90),Z1095,Z1095⟩,⟨(R Z2214 u44 44),(R (R Z5556 u90 90) u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3097 u44 44),Z6730,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4236 u84 84),(R Z7429 u44 44),(R u88 Z391 88)⟩,⟨Z1390,(R Z5107 u90 90),Z1390,Z1390⟩,⟨(R u49 Z2515 49),Z5802,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3235 63),Z6854,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4605 u112 112),Z7659,(R u79 Z657 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5243 u84 84) u112 112),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2665,Z6091,Z2665,Z2665⟩,⟨Z3434,Z6974,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,Z7134,(R u1 Z41 1)⟩,⟨Z885,(R (R Z4918 u76 76) u120 120),(R Z7850 u46 46),Z885⟩,⟨Z1967,(R (R Z5402 u86 86) u106 106),Z1967,Z1967⟩,⟨(R u113 Z2955 113),(R Z6586 u46 46),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z250,Z3879,Z7255,Z250⟩,⟨Z1171,(R Z5004 u76 76),Z1171,Z1171⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R Z5584 u90 90) u120 120),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3117,Z6751,Z3117,Z3117⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4304 u86 86) u120 120),Z7486,(R u65 Z446 65)⟩,⟨Z1407,(R Z5168 u112 112),Z1407,Z1407⟩,⟨(R u113 Z2538 113),(R (R (R Z5847 u106 106) u112 112) u120 120),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3259 127),(R Z6880 u46 46),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4738 u76 76),Z7685,(R u94 Z705 94)⟩,⟨Z1757,(R (R Z5278 u84 84) u106 106),Z1757,Z1757⟩,⟨(R u113 Z2727 113),Z6159,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3491,Z7008,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3719,Z7160,Z88⟩,⟨(R Z965 u84 84),(R (R Z4936 u76 76) u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R (R u104 (R Z2077 u100 100) 104) u112 112) u120 120),Z5486,(R (R (R u104 (R Z2077 u100 100) 104) u112 112) u120 120),(R (R (R u104 (R Z2077 u100 100) 104) u112 112) u120 120)⟩,⟨Z2992,(R Z6655 u44 44),Z2992,Z2992⟩⟩,⟨⟨(R Z294 u86 86),(R Z4062 u76 76),(R Z7286 u44 44),(R Z294 u86 86)⟩,⟨(R Z1282 u90 90),(R (R (R Z5038 u76 76) u106 106) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2339,(R Z5650 u120 120),Z2339,Z2339⟩,⟨(R u127 Z3164 127),Z6781,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),Z4366,Z7599,(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨(R Z1471 u30 30),(R (R Z5200 u84 84) u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2571 113),Z5967,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3294 127),Z6900,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4771 u84 84),(R Z7763 u46 46),(R u15 Z728 15)⟩,⟨(R Z1814 u100 100),(R Z5301 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2767,Z6234,Z2767,Z2767⟩,⟨Z3531,Z7035,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3771,(R Z7183 u44 44),(R u65 Z129 65)⟩,⟨(R Z995 u24 24),(R Z4954 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2109,(R Z5521 u90 90),Z2109,Z2109⟩,⟨(R u127 Z3050 127),Z6710,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4148,(R Z7365 u44 44),(R u79 Z343 79)⟩,⟨Z1343,(R Z5060 u84 84),Z1343,Z1343⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z5735 u106 106) u120 120),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u94 Z3212 94),Z6817,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨Z582,Z4472,(R Z7629 u46 46),Z582⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),(R Z5221 u84 84),(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u113 Z2621 113),Z6019,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3372,Z6934,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z749 79),(R Z4814 u90 90),Z7795,(R u79 Z749 79)⟩,⟨Z1899,(R (R Z5329 u86 86) u90 90),Z1899,Z1899⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z6335 u46 46),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,⟨Z3589,Z7062,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,Z7109,(R u65 Z27 65)⟩,⟨(R u79 Z792 79),(R Z4900 u112 112),(R Z7838 u46 46),(R u79 Z792 79)⟩,⟨(R u104 Z1953 104),(R Z5371 u86 86),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u49 Z2920 49),Z6547,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3858,Z7226,(R u1 Z201 1)⟩,⟨Z1129,(R Z4983 u76 76),Z1129,Z1129⟩,⟨Z2223,(R (R Z5563 u90 90) u120 120),Z2223,Z2223⟩,⟨Z3105,Z6735,Z3105,Z3105⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4243 u84 84) u120 120),Z7433,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1395,(R (R Z5112 u90 90) u120 120),Z1395,Z1395⟩,⟨(R u113 Z2526 113),(R Z5812 u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3241 63),Z6861,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z671,(R Z4634 u112 112),Z7666,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5249 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6106,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3452,Z6980,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,(R Z7140 u44 44),(R u1 Z45 1)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z4923 u76 76) u84 84) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z1977,(R (R Z5413 u86 86) u112 112),Z1977,Z1977⟩,⟨Z2972,Z6595,Z2972,Z2972⟩⟩,⟨⟨Z263,Z3885,(R Z7261 u46 46),Z263⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z5010 u76 76),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),Z5599,(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112),(R (R (R (R Z2294 u76 76) u100 100) u106 106) u112 112)⟩,⟨Z3121,Z6756,Z3121,Z3121⟩⟩,⟨⟨(R u65 Z452 65),Z4320,(R Z7573 u44 44),(R u65 Z452 65)⟩,⟨Z1411,(R Z5177 u106 106),Z1411,Z1411⟩,⟨(R u49 Z2543 49),(R (R Z5857 u112 112) u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3264,Z6884,Z3264,Z3264⟩⟩,⟨⟨(R u94 Z709 94),(R Z4746 u76 76),Z7739,(R u94 Z709 94)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5284 u84 84),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u113 Z2738 113),Z6170,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3498,Z7015,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R Z7164 u44 44),(R u1 Z92 1)⟩,⟨Z972,(R (R Z4940 u76 76) u86 86),Z972,Z972⟩,⟨(R (R (R u104 (R Z2081 u100 100) 104) u112 112) u120 120),(R Z5495 u112 112),(R (R (R u104 (R Z2081 u100 100) 104) u112 112) u120 120),(R (R (R u104 (R Z2081 u100 100) 104) u112 112) u120 120)⟩,⟨(R (R Z3014 u90 90) u106 106),(R (R Z6675 u44 44) u46 46),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R Z298 u86 86),(R Z4086 u76 76),Z7290,(R Z298 u86 86)⟩,⟨Z1287,(R (R Z5043 u76 76) u112 112),Z1287,Z1287⟩,⟨Z2343,(R Z5694 u112 112),Z2343,Z2343⟩,⟨Z3182,Z6790,Z3182,Z3182⟩⟩,⟨⟨Z512,(R Z4400 u90 90),Z7604,Z512⟩,⟨(R u94 Z1481 94),(R (R (R Z5205 u84 84) u86 86) u120 120),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2575 113),Z5991,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3319,Z6905,Z3319,Z3319⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4780 u84 84) u112 112),Z7767,(R u15 Z734 15)⟩,⟨(R u36 Z1828 36),(R (R Z5308 u84 84) u112 112),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2775,Z6255,Z2775,Z2775⟩,⟨Z3539,Z7040,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3810,Z7187,(R u36 Z148 36)⟩,⟨Z1046,(R Z4960 u76 76),Z1046,Z1046⟩,⟨(R Z2130 u106 106),(R Z5530 u90 90),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3061 127),Z6714,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z353,(R Z4173 u112 112),Z7386,Z353⟩,⟨Z1366,(R (R Z5066 u84 84) u106 106),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5741,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3216 94),Z6823,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z589 u44 44),Z4524,Z7643,(R Z589 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5226 u84 84) u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2632 113),Z6031,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3380,(R Z6942 u46 46),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4819 u90 90) u106 106),Z7807,(R u79 Z753 79)⟩,⟨Z1911,(R (R (R Z5336 u86 86) u90 90) u112 112),Z1911,Z1911⟩,⟨(R u63 Z2826 63),Z6412,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3595,Z7069,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3616,Z7095,(R u1 Z12 1)⟩,⟨(R u15 Z760 15),(R Z4825 u90 90),(R Z7812 u46 46),(R u15 Z760 15)⟩,⟨Z1922,(R (R Z5345 u86 86) u106 106),Z1922,Z1922⟩,⟨(R u127 Z2852 127),Z6446,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u36 Z161 36),Z3827,(R Z7197 u44 44),(R u36 Z161 36)⟩,⟨(R Z1071 u86 86),(R (R Z4968 u76 76) u90 90),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2144,(R Z5537 u90 90),Z2144,Z2144⟩,⟨Z3073,Z6722,Z3073,Z3073⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4198 u84 84) u90 90),Z7395,(R (R Z378 u24 24) u40 40)⟩,⟨Z1376,(R Z5079 u86 86),Z1376,Z1376⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),(R Z5750 u120 120),(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨(R u94 Z3221 94),Z6828,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4540 u112 112),Z7649,(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R (R Z5232 u84 84) u90 90) u120 120),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,Z6063,Z2645,Z2645⟩,⟨Z3397,(R Z6966 u44 44),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3661,Z7115,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4908 u76 76),(R (R Z7843 u44 44) u46 46),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1960,(R (R Z5386 u86 86) u112 112),Z1960,Z1960⟩,⟨(R u49 Z2932 49),Z6559,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3868,Z7235,(R u65 Z232 65)⟩,⟨(R u88 Z1158 88),(R Z4993 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2235,(R (R Z5570 u90 90) u106 106),Z2235,Z2235⟩,⟨Z3110,(R Z6743 u44 44),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z414 1),(R Z4256 u86 86),Z7459,(R u1 Z414 1)⟩,⟨Z1400,(R Z5141 u106 106),Z1400,Z1400⟩,⟨(R u113 Z2531 113),(R Z5828 u112 112),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3249 127),Z6873,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z694 u30 30) u46 46),(R Z4693 u112 112),(R (R Z7678 u44 44) u46 46),(R (R Z694 u30 30) u46 46)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5259 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2699 u84 84) u100 100) u120 120),Z6138,(R (R (R Z2699 u84 84) u100 100) u120 120),(R (R (R Z2699 u84 84) u100 100) u120 120)⟩,⟨Z3460,Z6998,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3699,(R Z7147 u44 44),(R u65 Z66 65)⟩,⟨Z922,(R (R Z4929 u76 76) u84 84),Z922,Z922⟩,⟨(R u104 Z2007 104),(R Z5422 u90 90),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2984,(R Z6611 u44 44),Z2984,Z2984⟩⟩,⟨⟨Z272,(R Z4024 u106 106),Z7271,Z272⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R Z5027 u76 76),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120)⟩,⟨Z2326,(R Z5605 u120 120),Z2326,Z2326⟩,⟨(R u63 Z3128 63),Z6763,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z475,(R Z4344 u106 106),Z7589,Z475⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5191 u120 120),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u49 Z2548 49),(R Z5865 u112 112),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3269 63),Z6891,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4751 u84 84),(R Z7754 u44 44),(R u94 Z714 94)⟩,⟨(R u36 Z1773 36),(R (R Z5293 u84 84) u106 106),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2750,Z6211,Z2750,Z2750⟩,⟨Z3508,(R (R Z7027 u44 44) u46 46),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R Z7169 u46 46),(R u65 Z115 65)⟩,⟨Z980,(R (R Z4946 u76 76) u86 86),Z980,Z980⟩,⟨Z2089,(R Z5507 u120 120),Z2089,Z2089⟩,⟨(R u63 Z3019 63),(R Z6683 u44 44),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4104 u76 76),Z7331,(R u15 Z314 15)⟩,⟨Z1297,(R (R Z5052 u76 76) u112 112),Z1297,Z1297⟩,⟨Z2383,Z5723,Z2383,Z2383⟩,⟨(R (R Z3201 u30 30) u46 46),Z6809,(R (R Z3201 u30 30) u46 46),(R (R Z3201 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4420 u90 90),Z7620,(R u79 Z551 79)⟩,⟨Z1492,(R Z5210 u84 84),Z1492,Z1492⟩,⟨(R u49 Z2595 49),(R Z6009 u44 44),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3325,Z6914,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z739 15),(R Z4790 u86 86),(R Z7783 u46 46),(R u15 Z739 15)⟩,⟨Z1873,(R (R Z5313 u86 86) u90 90),Z1873,Z1873⟩,⟨Z2787,Z6282,Z2787,Z2787⟩,⟨Z3560,(R Z7048 u44 44),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7101,(R u65 Z20 65)⟩,⟨(R u15 Z764 15),(R Z4872 u112 112),Z7816,(R u15 Z764 15)⟩,⟨Z1931,(R Z5354 u86 86),Z1931,Z1931⟩,⟨(R Z2880 u40 40),(R Z6476 u44 44),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3831,Z7215,(R (R Z190 u84 84) u100 100)⟩,⟨Z1082,(R (R Z4973 u76 76) u90 90),Z1082,Z1082⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5541 u90 90),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R Z3094 u44 44),(R Z6727 u46 46),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4210 u84 84),(R Z7419 u46 46),(R u104 Z383 104)⟩,⟨Z1387,(R Z5103 u90 90),Z1387,Z1387⟩,⟨(R u49 Z2510 49),(R Z5792 u112 112),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3232 63),Z6847,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4552,(R Z7656 u46 46),(R u79 Z647 79)⟩,⟨(R (R Z1627 u24 24) u30 30),(R Z5238 u84 84),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u36 Z2655 36),(R Z6083 u44 44),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3418,Z6970,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3668,Z7129,(R u1 Z38 1)⟩,⟨Z864,(R (R Z4914 u76 76) u106 106),(R Z7847 u44 44),Z864⟩,⟨(R u104 Z1964 104),(R (R (R Z5399 u86 86) u106 106) u112 112),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u113 Z2947 113),Z6579,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3876,(R Z7252 u44 44),(R u65 Z239 65)⟩,⟨(R u88 Z1165 88),(R (R Z4998 u76 76) u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2240,(R (R (R Z5581 u90 90) u112 112) u120 120),Z2240,Z2240⟩,⟨Z3114,Z6747,Z3114,Z3114⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4298 u86 86) u112 112),(R Z7481 u44 44),(R u65 Z437 65)⟩,⟨Z1404,(R Z5158 u106 106),Z1404,Z1404⟩,⟨(R u113 Z2535 113),(R Z5835 u120 120),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3254 127),(R Z6877 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z702,(R (R Z4734 u76 76) u84 84),(R Z7682 u46 46),Z702⟩,⟨(R u36 Z1723 36),(R (R Z5265 u84 84) u120 120),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u49 Z2706 49),(R Z6151 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3467,(R Z7005 u46 46),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3706,Z7151,(R u65 Z70 65)⟩,⟨Z960,(R (R (R Z4933 u76 76) u84 84) u112 112),Z960,Z960⟩,⟨Z2015,(R Z5430 u90 90),Z2015,Z2015⟩,⟨Z2989,Z6626,Z2989,Z2989⟩⟩,⟨⟨Z284,(R (R Z4054 u76 76) u84 84),(R (R Z7283 u44 44) u46 46),Z284⟩,⟨Z1260,(R (R Z5033 u76 76) u120 120),Z1260,Z1260⟩,⟨Z2330,(R Z5628 u112 112),Z2330,Z2330⟩,⟨(R u127 Z3153 127),Z6776,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z484,(R Z4354 u112 112),Z7594,Z484⟩,⟨Z1447,(R (R Z5196 u84 84) u86 86),Z1447,Z1447⟩,⟨(R u113 Z2568 113),Z5955,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3273 63),(R Z6897 u46 46),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z719,(R Z4764 u112 112),(R Z7760 u44 44),Z719⟩,⟨Z1809,(R (R Z5297 u84 84) u106 106),Z1809,Z1809⟩,⟨Z2757,Z6225,Z2757,Z2757⟩,⟨Z3524,(R Z7032 u46 46),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,Z7173,(R u65 Z126 65)⟩,⟨Z990,(R (R Z4951 u76 76) u86 86),Z990,Z990⟩,⟨Z2105,(R (R Z5517 u90 90) u112 112),Z2105,Z2105⟩,⟨(R u63 Z3037 63),(R Z6699 u46 46),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4130,Z7342,(R u79 Z335 79)⟩,⟨Z1304,(R (R Z5057 u84 84) u86 86),Z1304,Z1304⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z5729 u120 120),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3209,(R Z6814 u46 46),Z3209,Z3209⟩⟩,⟨⟨(R Z562 u76 76),(R Z4454 u112 112),(R Z7625 u44 44),(R Z562 u76 76)⟩,⟨(R u94 Z1536 94),(R (R Z5218 u84 84) u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2606 49),(R Z6014 u46 46),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3351,Z6920,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z744 79),(R Z4797 u86 86),(R Z7792 u46 46),(R u79 Z744 79)⟩,⟨Z1894,(R (R Z5323 u86 86) u112 112),Z1894,Z1894⟩,⟨(R (R Z2802 u86 86) u120 120),Z6290,(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩,⟨Z3575,Z7052,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,Z7105,(R u65 Z24 65)⟩,⟨(R u15 Z768 15),(R Z4890 u112 112),(R Z7835 u44 44),(R u15 Z768 15)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5368 u86 86),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6534,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z194,Z3848,(R Z7223 u46 46),Z194⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z4978 u76 76) u90 90),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2217,(R Z5557 u90 90),Z2217,Z2217⟩,⟨Z3099,Z6731,Z3099,Z3099⟩⟩,⟨⟨(R u104 Z392 104),(R (R Z4238 u84 84) u112 112),(R Z7430 u46 46),(R u104 Z392 104)⟩,⟨Z1392,(R (R Z5108 u90 90) u106 106),Z1392,Z1392⟩,⟨(R u49 Z2518 49),(R Z5803 u112 112),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),Z6855,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4606 u112 112),(R Z7662 u44 44),(R u79 Z659 79)⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R Z5244 u84 84) u120 120),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u36 Z2666 36),Z6095,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3436,(R Z6977 u44 44),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,Z7135,(R u1 Z42 1)⟩,⟨Z887,(R Z4919 u76 76),(R Z7851 u46 46),Z887⟩,⟨Z1968,(R (R Z5404 u86 86) u112 112),Z1968,Z1968⟩,⟨(R u113 Z2956 113),(R Z6587 u46 46),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z256,Z3880,Z7256,Z256⟩,⟨Z1174,(R (R Z5005 u76 76) u106 106),Z1174,Z1174⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z5585 u90 90) u120 120),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨Z3118,Z6752,Z3118,Z3118⟩⟩,⟨⟨(R u65 Z447 65),(R Z4314 u90 90),Z7487,(R u65 Z447 65)⟩,⟨Z1408,(R Z5172 u106 106),Z1408,Z1408⟩,⟨(R u113 Z2540 113),(R (R Z5849 u106 106) u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3260 127),Z6881,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z706,(R Z4740 u76 76),Z7686,Z706⟩,⟨(R (R Z1759 u100 100) u106 106),(R (R Z5281 u84 84) u112 112),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2731 113),Z6160,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3493,(R Z7011 u44 44),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3724,Z7161,(R u1 Z89 1)⟩,⟨(R Z966 u84 84),(R (R Z4937 u76 76) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R Z5490 u106 106) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112),(R (R u104 (R Z2078 u100 100) 104) u112 112)⟩,⟨Z3002,(R Z6659 u46 46),Z3002,Z3002⟩⟩,⟨⟨Z295,(R Z4064 u76 76),(R Z7287 u46 46),Z295⟩,⟨(R Z1283 u90 90),(R (R (R Z5039 u76 76) u106 106) u120 120),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2340,(R Z5676 u112 112),Z2340,Z2340⟩,⟨(R u127 Z3166 127),Z6783,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R Z4372 u90 90),(R Z7600 u44 44),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u94 Z1478 94),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2572 113),Z5971,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3297 127),Z6901,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4773 u84 84),(R Z7764 u46 46),(R u15 Z730 15)⟩,⟨(R Z1815 u100 100),(R (R Z5303 u84 84) u112 112),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2768,Z6242,Z2768,Z2768⟩,⟨Z3534,Z7036,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3773,(R Z7184 u46 46),(R u65 Z130 65)⟩,⟨(R Z996 u24 24),(R Z4957 u76 76),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2121,(R (R Z5525 u90 90) u106 106),Z2121,Z2121⟩,⟨(R u127 Z3051 127),Z6711,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4164 u106 106),Z7369,(R u79 Z344 79)⟩,⟨Z1356,(R Z5061 u84 84),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5736 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u94 Z3213 94),Z6819,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨Z586,(R Z4498 u112 112),Z7630,Z586⟩,⟨(R u94 (R Z1550 u86 86) 94),(R (R Z5222 u84 84) u90 90),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2622 113),Z6023,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3373,Z6936,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z750 79),(R Z4815 u90 90),Z7796,(R u79 Z750 79)⟩,⟨Z1900,(R (R Z5331 u86 86) u90 90),Z1900,Z1900⟩,⟨Z2806,Z6339,Z2806,Z2806⟩,⟨Z3591,Z7065,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3645,Z7110,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4904 u76 76) u84 84),(R Z7839 u46 46),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1954 104),(R Z5372 u86 86),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u49 Z2921 49),(R Z6551 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3860,Z7228,(R u1 Z206 1)⟩,⟨(R Z1151 u24 24),(R (R Z4984 u76 76) u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2224,(R Z5564 u90 90),Z2224,Z2224⟩,⟨Z3106,Z6736,Z3106,Z3106⟩⟩,⟨⟨(R u104 Z397 104),(R (R Z4244 u84 84) u120 120),Z7444,(R u104 Z397 104)⟩,⟨Z1396,(R Z5113 u90 90),Z1396,Z1396⟩,⟨(R u113 Z2527 113),(R Z5813 u112 112),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3242 63),Z6862,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z676,(R (R Z4660 u106 106) u112 112),(R Z7673 u44 44),Z676⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5251 u84 84) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2695 u84 84) u120 120),Z6111,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩,⟨Z3454,Z6981,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3683,(R Z7141 u46 46),(R u65 Z62 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R (R Z4924 u76 76) u84 84),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨(R Z2001 u40 40),(R (R Z5414 u86 86) u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2977,Z6597,Z2977,Z2977⟩⟩,⟨⟨Z267,Z3886,Z7262,Z267⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R Z5011 u76 76),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120)⟩,⟨Z2295,Z5600,Z2295,Z2295⟩,⟨Z3122,(R Z6759 u44 44),Z3122,Z3122⟩⟩,⟨⟨Z459,Z4322,Z7575,Z459⟩,⟨Z1412,(R Z5179 u112 112),Z1412,Z1412⟩,⟨(R u49 Z2544 49),(R Z5859 u112 112),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3265 63),Z6885,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z710,(R (R Z4747 u76 76) u112 112),Z7740,Z710⟩,⟨(R Z1763 u106 106),(R (R Z5288 u84 84) u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2739 113),Z6176,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3500,(R Z7023 u46 46),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3741,(R Z7165 u44 44),(R u1 Z100 1)⟩,⟨Z973,(R (R Z4941 u76 76) u86 86),Z973,Z973⟩,⟨(R (R (R u104 (R Z2082 u100 100) 104) u112 112) u120 120),(R Z5496 u120 120),(R (R (R u104 (R Z2082 u100 100) 104) u112 112) u120 120),(R (R (R u104 (R Z2082 u100 100) 104) u112 112) u120 120)⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z6676 u44 44) u46 46),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4088 u76 76),Z7291,(R Z299 u86 86)⟩,⟨Z1290,(R (R Z5044 u76 76) u120 120),Z1290,Z1290⟩,⟨Z2344,(R Z5705 u120 120),Z2344,Z2344⟩,⟨Z3188,Z6791,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z518 15),(R Z4404 u90 90),Z7606,(R u15 Z518 15)⟩,⟨(R u94 Z1482 94),(R (R Z5206 u84 84) u86 86),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2576 113),Z5994,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3320,Z6907,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4781 u84 84) u120 120),(R Z7772 u46 46),(R u15 Z735 15)⟩,⟨(R u36 Z1834 36),(R (R Z5309 u84 84) u112 112),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2776,Z6271,Z2776,Z2776⟩,⟨Z3540,Z7041,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3813,Z7189,(R u36 Z150 36)⟩,⟨Z1048,(R (R Z4962 u76 76) u112 112),Z1048,Z1048⟩,⟨(R Z2131 u106 106),(R Z5531 u90 90),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3062 127),Z6715,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z354,(R Z4174 u112 112),Z7387,Z354⟩,⟨Z1369,(R (R Z5069 u84 84) u112 112),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5744 u120 120),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3217,(R Z6824 u44 44),Z3217,Z3217⟩⟩,⟨⟨(R Z590 u44 44),(R Z4528 u106 106),Z7644,(R Z590 u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5227 u84 84) u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2633 113),Z6032,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3392,Z6943,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z754 79),(R Z4821 u90 90),(R (R Z7808 u44 44) u46 46),(R u79 Z754 79)⟩,⟨Z1912,(R (R (R Z5337 u86 86) u90 90) u120 120),Z1912,Z1912⟩,⟨(R u127 Z2846 127),Z6419,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3596,Z7070,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3617,Z7097,(R u1 Z15 1)⟩,⟨(R u15 Z761 15),(R Z4831 u106 106),(R Z7813 u46 46),(R u15 Z761 15)⟩,⟨Z1923,(R (R Z5348 u86 86) u112 112),Z1923,Z1923⟩,⟨(R Z2855 u120 120),Z6455,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z162,Z3828,(R Z7198 u46 46),Z162⟩,⟨(R Z1072 u86 86),(R (R Z4970 u76 76) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2145,(R (R Z5538 u90 90) u112 112),Z2145,Z2145⟩,⟨Z3082,Z6723,Z3082,Z3082⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4200 u84 84) u90 90),Z7396,(R (R Z379 u24 24) u40 40)⟩,⟨Z1381,(R (R Z5081 u86 86) u106 106),Z1381,Z1381⟩,⟨(R (R Z2477 u44 44) u46 46),(R Z5751 u120 120),(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨(R u94 Z3222 94),(R Z6843 u44 44),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4542 u120 120),Z7650,(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5233 u84 84) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,Z6067,Z2647,Z2647⟩,⟨Z3399,(R Z6967 u46 46),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z35,Z3663,Z7116,Z35⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4910 u76 76),(R (R Z7844 u44 44) u46 46),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1961 104),(R (R Z5387 u86 86) u120 120),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u113 Z2940 113),Z6563,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3873,Z7236,(R u65 Z233 65)⟩,⟨(R u88 Z1159 88),(R Z4994 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2236,(R (R Z5571 u90 90) u106 106),Z2236,Z2236⟩,⟨Z3111,(R Z6744 u46 46),Z3111,Z3111⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4260 u86 86) u90 90),Z7460,(R u1 Z415 1)⟩,⟨Z1401,(R Z5144 u112 112),Z1401,Z1401⟩,⟨(R u113 Z2532 113),(R (R Z5832 u112 112) u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3250 127),(R (R Z6874 u44 44) u46 46),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z695 u30 30) u46 46),(R (R Z4710 u112 112) u120 120),(R Z7679 u44 44),(R (R Z695 u30 30) u46 46)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5260 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2700,Z6139,Z2700,Z2700⟩,⟨Z3462,Z6999,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3701,(R Z7148 u46 46),(R u65 Z67 65)⟩,⟨Z937,(R (R (R Z4930 u76 76) u84 84) u106 106),Z937,Z937⟩,⟨(R u104 Z2009 104),(R (R Z5424 u90 90) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2986,(R Z6615 u46 46),Z2986,Z2986⟩⟩,⟨⟨Z273,Z4028,(R Z7279 u46 46),Z273⟩,⟨Z1235,(R Z5028 u76 76),Z1235,Z1235⟩,⟨Z2327,Z5606,Z2327,Z2327⟩,⟨(R u63 Z3140 63),Z6767,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z478,Z4346,Z7591,Z478⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5193 u84 84) u86 86),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u49 Z2549 49),(R (R Z5869 u112 112) u120 120),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3270 63),Z6892,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z715,(R Z4754 u90 90),(R Z7755 u46 46),Z715⟩,⟨(R u36 Z1774 36),(R (R (R Z5294 u84 84) u106 106) u112 112),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨Z2753,(R Z6215 u44 44),Z2753,Z2753⟩,⟨Z3510,(R Z7028 u44 44),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,Z7170,(R u65 Z116 65)⟩,⟨Z984,(R (R (R Z4948 u76 76) u86 86) u112 112),Z984,Z984⟩,⟨Z2090,(R Z5509 u90 90),Z2090,Z2090⟩,⟨(R u63 Z3023 63),(R Z6690 u46 46),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4106 u76 76) u112 112),(R Z7338 u44 44),(R u15 Z317 15)⟩,⟨Z1298,(R (R Z5053 u76 76) u112 112),Z1298,Z1298⟩,⟨Z2384,Z5724,Z2384,Z2384⟩,⟨(R (R Z3202 u30 30) u46 46),Z6810,(R (R Z3202 u30 30) u46 46),(R (R Z3202 u30 30) u46 46)⟩⟩,⟨⟨(R u79 Z555 79),Z4436,Z7622,(R u79 Z555 79)⟩,⟨Z1499,(R Z5213 u84 84),Z1499,Z1499⟩,⟨(R u49 Z2596 49),(R Z6011 u44 44),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3326,Z6915,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4792 u86 86) u106 106),(R (R Z7787 u44 44) u46 46),(R u15 Z741 15)⟩,⟨Z1879,(R Z5314 u86 86),Z1879,Z1879⟩,⟨Z2796,Z6283,Z2796,Z2796⟩,⟨Z3561,(R Z7049 u46 46),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3632,(R Z7102 u44 44),(R u65 Z21 65)⟩,⟨(R u15 Z765 15),(R (R Z4885 u106 106) u112 112),Z7817,(R u15 Z765 15)⟩,⟨Z1934,(R (R Z5356 u86 86) u106 106),Z1934,Z1934⟩,⟨(R Z2881 u24 24),(R Z6478 u46 46),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3832,Z7217,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1083,(R (R (R Z4975 u76 76) u90 90) u112 112),Z1083,Z1083⟩,⟨Z2189,(R (R Z5552 u90 90) u106 106),Z2189,Z2189⟩,⟨(R Z3095 u44 44),Z6728,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4212 u84 84),Z7422,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1388,(R Z5104 u90 90),Z1388,Z1388⟩,⟨(R u49 Z2511 49),(R Z5797 u106 106),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3233 63),(R Z6851 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4593 u106 106),Z7657,(R u79 Z648 79)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5240 u84 84) u106 106),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨Z2656,(R Z6087 u46 46),Z2656,Z2656⟩,⟨Z3420,Z6972,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R Z7132 u44 44),(R u1 Z39 1)⟩,⟨Z875,(R Z4915 u76 76),(R Z7848 u44 44),Z875⟩,⟨(R u104 Z1965 104),(R (R (R Z5400 u86 86) u106 106) u120 120),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u113 Z2952 113),(R Z6583 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z244,Z3877,(R Z7253 u46 46),Z244⟩,⟨Z1167,(R (R Z4999 u76 76) u120 120),Z1167,Z1167⟩,⟨Z2241,(R (R Z5582 u90 90) u112 112),Z2241,Z2241⟩,⟨Z3115,Z6748,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4300 u86 86) u112 112),(R Z7484 u46 46),(R u65 Z440 65)⟩,⟨Z1405,(R Z5161 u112 112),Z1405,Z1405⟩,⟨(R u113 Z2536 113),(R (R Z5839 u106 106) u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3256 127),(R Z6878 u46 46),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u94 Z703 94),(R (R Z4735 u76 76) u86 86),(R Z7683 u46 46),(R u94 Z703 94)⟩,⟨(R u36 Z1726 36),(R Z5266 u84 84),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2707 49),(R Z6155 u46 46),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3488,Z7006,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3710,(R Z7158 u44 44),(R u65 Z71 65)⟩,⟨Z961,(R (R (R Z4934 u76 76) u84 84) u120 120),Z961,Z961⟩,⟨Z2029,(R Z5439 u112 112),Z2029,Z2029⟩,⟨Z2990,Z6627,Z2990,Z2990⟩⟩,⟨⟨Z288,(R (R Z4056 u76 76) u84 84),(R Z7284 u44 44),Z288⟩,⟨Z1273,(R Z5034 u76 76),Z1273,Z1273⟩,⟨Z2331,Z5630,Z2331,Z2331⟩,⟨(R u127 Z3154 127),Z6777,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4358 u120 120),Z7596,(R (R Z506 u76 76) u90 90)⟩,⟨(R Z1468 u30 30),(R (R Z5197 u84 84) u86 86),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2569 113),Z5959,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3274 63),Z6898,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4768 u84 84) u86 86),(R Z7761 u44 44),(R u15 Z726 15)⟩,⟨(R Z1812 u100 100),(R (R Z5299 u84 84) u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2761,Z6227,Z2761,Z2761⟩,⟨Z3525,(R Z7033 u46 46),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,Z7176,(R u65 Z127 65)⟩,⟨(R Z992 u24 24),(R (R Z4952 u76 76) u90 90),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z2107,(R (R Z5518 u90 90) u120 120),Z2107,Z2107⟩,⟨(R u127 Z3045 127),Z6703,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4136 u90 90),Z7356,(R u79 Z340 79)⟩,⟨Z1308,(R Z5058 u84 84),Z1308,Z1308⟩,⟨(R (R Z2397 u106 106) u112 112),Z5730,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u94 Z3210 94),Z6815,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨Z567,(R Z4456 u112 112),(R Z7626 u44 44),Z567⟩,⟨(R u94 Z1542 94),(R (R Z5219 u84 84) u120 120),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2609 49),(R Z6015 u46 46),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3352,Z6929,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z747 79),(R Z4799 u90 90),(R Z7793 u46 46),(R u79 Z747 79)⟩,⟨Z1896,(R (R Z5327 u86 86) u90 90),Z1896,Z1896⟩,⟨(R (R Z2803 u86 86) u120 120),Z6291,(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,⟨Z3577,Z7056,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,Z7106,(R u65 Z25 65)⟩,⟨(R u79 Z786 79),(R Z4894 u112 112),(R Z7836 u44 44),(R u79 Z786 79)⟩,⟨(R u104 Z1951 104),(R (R Z5369 u86 86) u112 112),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6535,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z195 1),Z3849,Z7224,(R u1 Z195 1)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4979 u76 76),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2218,(R Z5558 u90 90),Z2218,Z2218⟩,⟨Z3100,Z6732,Z3100,Z3100⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4240 u84 84) u112 112),Z7431,(R u88 Z393 88)⟩,⟨Z1393,(R Z5110 u90 90),Z1393,Z1393⟩,⟨(R u49 Z2524 49),(R Z5807 u112 112),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3238 63),(R Z6859 u46 46),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4624 u106 106),(R Z7663 u46 46),(R u79 Z660 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R Z5245 u84 84),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u36 Z2667 36),Z6099,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3437,(R Z6978 u46 46),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3679,Z7136,(R u1 Z43 1)⟩,⟨Z888,(R (R (R Z4921 u76 76) u84 84) u86 86),Z7852,Z888⟩,⟨Z1969,(R (R Z5408 u86 86) u112 112),Z1969,Z1969⟩,⟨(R u113 Z2958 113),Z6590,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z261,Z3881,Z7257,Z261⟩,⟨Z1181,(R (R Z5008 u76 76) u112 112),Z1181,Z1181⟩,⟨(R (R (R Z2292 u76 76) u100 100) u106 106),(R Z5586 u90 90),(R (R (R Z2292 u76 76) u100 100) u106 106),(R (R (R Z2292 u76 76) u100 100) u106 106)⟩,⟨Z3119,Z6754,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z449 65),(R Z4316 u90 90),Z7488,(R u65 Z449 65)⟩,⟨Z1409,(R (R Z5174 u106 106) u112 112),Z1409,Z1409⟩,⟨Z2541,(R (R Z5851 u106 106) u120 120),Z2541,Z2541⟩,⟨(R u127 Z3261 127),Z6882,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4742 u76 76),Z7687,(R u94 Z707 94)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R Z5282 u84 84) u120 120),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u113 Z2732 113),Z6161,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3495,(R Z7012 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3733,Z7162,(R u1 Z90 1)⟩,⟨(R Z967 u84 84),(R (R (R Z4938 u76 76) u86 86) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R u104 (R Z2079 u100 100) 104) u120 120),(R (R Z5491 u106 106) u120 120),(R (R u104 (R Z2079 u100 100) 104) u120 120),(R (R u104 (R Z2079 u100 100) 104) u120 120)⟩,⟨(R Z3012 u106 106),Z6663,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4068 u76 76) u90 90),(R Z7288 u46 46),(R Z296 u86 86)⟩,⟨(R Z1285 u90 90),(R (R Z5040 u76 76) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2341,(R (R Z5690 u106 106) u120 120),Z2341,Z2341⟩,⟨Z3175,Z6784,Z3175,Z3175⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4380 u90 90),(R Z7601 u46 46),(R (R Z510 u90 90) u106 106)⟩,⟨(R u94 Z1479 94),(R (R Z5203 u84 84) u86 86),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2573 113),Z5981,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3317,Z6902,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z731 15),(R Z4775 u84 84),(R Z7765 u46 46),(R u15 Z731 15)⟩,⟨(R u36 Z1821 36),(R Z5305 u84 84),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2769,Z6246,Z2769,Z2769⟩,⟨Z3536,Z7037,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z139,Z3774,Z7185,Z139⟩,⟨Z1023,(R Z4958 u76 76),Z1023,Z1023⟩,⟨Z2122,(R (R Z5528 u90 90) u112 112),Z2122,Z2122⟩,⟨(R u127 Z3056 127),Z6712,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4168,Z7374,(R u79 Z346 79)⟩,⟨Z1363,(R Z5062 u84 84),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5737 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3214,Z6820,Z3214,Z3214⟩⟩,⟨⟨(R Z587 u44 44),Z4518,Z7631,(R Z587 u44 44)⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),(R (R Z5223 u84 84) u90 90),(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u113 Z2623 113),Z6025,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3375,Z6937,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z751 79),(R Z4817 u90 90),(R Z7804 u46 46),(R u79 Z751 79)⟩,⟨Z1905,(R (R Z5332 u86 86) u90 90),Z1905,Z1905⟩,⟨(R u63 Z2814 63),Z6347,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3593,Z7066,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3654,Z7112,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4905 u76 76) u86 86),Z7840,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1955,(R (R Z5383 u86 86) u106 106),Z1955,Z1955⟩,⟨(R u49 Z2926 49),(R Z6552 u44 44),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3861,Z7229,(R u1 Z213 1)⟩,⟨(R Z1153 u24 24),(R (R Z4987 u76 76) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2225,(R Z5565 u90 90),Z2225,Z2225⟩,⟨Z3107,Z6738,Z3107,Z3107⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4247 u84 84),Z7450,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1397,(R Z5114 u90 90),Z1397,Z1397⟩,⟨(R u113 Z2528 113),(R Z5817 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3244 63),(R Z6869 u44 44),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z682,Z4676,(R Z7674 u46 46),Z682⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5254 u84 84) u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u120 120),Z6131,(R (R (R Z2696 u84 84) u100 100) u120 120),(R (R (R Z2696 u84 84) u100 100) u120 120)⟩,⟨Z3455,Z6992,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,Z7142,(R u65 Z63 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4925 u76 76) u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2002 u40 40),(R (R Z5415 u86 86) u120 120),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2978,Z6598,Z2978,Z2978⟩⟩,⟨⟨Z268,(R Z3976 u76 76),Z7263,Z268⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R Z5022 u76 76) u106 106),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,⟨Z2312,(R Z5601 u106 106),Z2312,Z2312⟩,⟨Z3123,(R Z6760 u46 46),Z3123,Z3123⟩⟩,⟨⟨Z460,Z4326,Z7576,Z460⟩,⟨Z1413,(R (R Z5187 u112 112) u120 120),Z1413,Z1413⟩,⟨(R u49 Z2545 49),(R Z5860 u120 120),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3266 63),Z6886,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u94 Z711 94),(R (R Z4748 u76 76) u120 120),(R Z7743 u44 44),(R u94 Z711 94)⟩,⟨Z1765,(R (R Z5289 u84 84) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2743 113),Z6195,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3503,Z7024,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3756,(R Z7166 u44 44),(R u1 Z101 1)⟩,⟨Z974,(R (R Z4943 u76 76) u86 86),Z974,Z974⟩,⟨Z2083,(R (R Z5503 u112 112) u120 120),Z2083,Z2083⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6677 u44 44),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z300,(R Z4092 u76 76),Z7292,Z300⟩,⟨Z1291,(R Z5045 u76 76),Z1291,Z1291⟩,⟨Z2345,(R Z5718 u106 106),Z2345,Z2345⟩,⟨(R Z3198 u46 46),Z6792,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4406 u90 90) u112 112),(R Z7607 u44 44),(R u15 Z519 15)⟩,⟨(R u94 Z1483 94),(R (R Z5207 u84 84) u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2577 113),Z5995,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3322,Z6908,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z736 15),(R Z4782 u84 84),Z7773,(R u15 Z736 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R Z5310 u84 84) u120 120),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨Z2777,(R Z6274 u44 44),Z2777,Z2777⟩,⟨Z3542,Z7043,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z158,Z3817,Z7190,Z158⟩,⟨Z1063,(R (R Z4963 u76 76) u120 120),Z1063,Z1063⟩,⟨(R Z2133 u106 106),(R Z5533 u90 90),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3063 127),Z6716,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4188,(R Z7389 u44 44),(R Z375 u40 40)⟩,⟨Z1370,(R (R Z5070 u84 84) u120 120),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5747 u112 112) u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3218 94),(R Z6825 u46 46),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R Z591 u44 44),Z4532,Z7646,(R Z591 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5228 u84 84) u90 90) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2634 113),Z6035,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3393,Z6944,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4822 u90 90) u112 112),(R Z7809 u44 44),(R u79 Z757 79)⟩,⟨Z1918,(R (R Z5338 u86 86) u90 90),Z1918,Z1918⟩,⟨(R u127 Z2847 127),(R Z6431 u44 44),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3613,Z7079,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31007 ok31007)
