import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s21588 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878287699444989976) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 981901273039798316) (lf 1368103) (lf 1368103)) (node (lf 64327135158341) (lf 134148203995216) (lf 64327135158341) (lf 64327135158341)) (node (lf 2039929) (lf 9003002010946742485066) (lf 2039929) (lf 2039929))) (node (node (lf 86321394720907) (lf 14362894422) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416622097) (lf 8043744286519220420662) (lf 35737416622097) (lf 35737416622097)) (node (lf 8389369947) (lf 8707601870102859120652) (lf 8389369947) (lf 8389369947)) (lf 974959)) (node (node (lf 7822122132367603810436) (lf 837748699420786704) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 136352328261784) (lf 860277698176778252) (lf 136352328261784) (lf 136352328261784)) (node (lf 7852630117) (lf 8117477200926966628372) (lf 7852630117) (lf 7852630117)) (lf 3473693)) (node (node (lf 14832345237) (lf 8265105198911463276568) (lf 14832345237) (lf 14832345237)) (node (lf 5436432453) (lf 1099000915631702052) (lf 5436432453) (lf 5436432453)) (node (lf 16040911023) (lf 8707773023381373927466) (lf 16040911023) (lf 16040911023)) (lf 3473755))) (node (node (node (lf 1335443) (lf 89620667007004) (lf 1335443) (lf 1335443)) (node (lf 3825606693) (lf 131953073193006) (lf 3825606693) (lf 3825606693)) (node (lf 134705007206549) (lf 738671705165299720) (lf 134705007206549) (lf 134705007206549)) (lf 17249018041)) (node (node (lf 11745222795) (lf 1116999922186387510) (lf 11745222795) (lf 11745222795)) (node (lf 11289920813158002606098) (lf 8265105228598277226574) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 139103053766869) (lf 8117396131735627300876) (lf 139103053766869) (lf 139103053766869)) (lf 2105473)) (node (node (lf 12282159239) (lf 7822239221555506102288) (lf 12282159239) (lf 12282159239)) (node (lf 16913006778) (lf 1062972117002059788) (lf 16913006778) (lf 16913006778)) (node (lf 1892519) (lf 8707628904894762926116) (lf 1892519) (lf 1892519)) (lf 3162419)) (node (node (lf 1564833) (lf 7822347314543632957468) (lf 1564833) (lf 1564833)) (node (lf 7315628101) (lf 14965850160) (lf 7315628101) (lf 7315628101)) (node (lf 7852679219) (lf 5369282608) (lf 7852679219) (lf 7852679219)) (lf 3408241))) (node (node (node (lf 1006706695) (lf 107214597963820) (lf 1006706695) (lf 1006706695)) (node (lf 26941055131685) (lf 8265123225404600696878) (lf 26941055131685) (lf 26941055131685)) (node (lf 16711868569) (lf 909818389160312840) (lf 16711868569) (lf 16711868569)) (lf 16846119099)) (node (node (lf 9731948684) (lf 954876383787122766) (lf 9731948684) (lf 9731948684)) (node (lf 93696104730989123407757334) (lf 9150566962934502342742) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778319) (lf 990868890010124300) (lf 778319) (lf 778319)) (lf 17249018081)) (node (node (lf 12416458905) (lf 8855446040869469945872) (lf 12416458905) (lf 12416458905)) (node (lf 11806492703664705568800) (lf 945860935041040404) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15906726091) (lf 9002839860469435924516) (lf 15906726091) (lf 15906726091)) (lf 3547567)) (node (node (lf 2214797329) (lf 1008901980485435436) (lf 2214797329) (lf 2214797329)) (node (lf 130856783569038) (lf 1098983324385181746) (lf 130856783569038) (lf 130856783569038)) (node (lf 68727597867093) (lf 990893079265837112) (lf 68727597867093) (lf 68727597867093)) (lf 3375485))) (node (node (node (lf 5033517067) (lf 864786796906020910) (lf 5033517067) (lf 5033517067)) (node (lf 91277957943849737030778894) (lf 131955623329876) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 138003542139035) (lf 115454224400392) (lf 138003542139035) (lf 138003542139035)) (lf 17249050869)) (node (node (lf 14161436819) (lf 1080981571400237142) (lf 14161436819) (lf 14161436819)) (node (lf 3825655833) (lf 81370235961352) (lf 3825655833) (lf 3825655833)) (node (lf 1892581) (lf 9002758786880050085908) (lf 1892581) (lf 1892581)) (lf 3408145)) (node (node (lf 8043618171440365453450) (lf 95667712540696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630687948871) (lf 1004403882979688484) (lf 56630687948871) (lf 56630687948871)) (node (lf 1135039063399416036) (lf 1098969576328691750) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3359055)) (node (node (lf 1335331) (lf 954863182198259756) (lf 1335331) (lf 1335331)) (node (lf 102158438002440724053245970) (lf 134148203995204) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135043461982748884) (lf 120952453726276) (lf 1135043461982748884) (lf 1135043461982748884)) (lf 878297594512916496)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939990040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 1080987063388209196) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132995510293) (lf 1062964968028889170) (lf 51132995510293) (lf 51132995510293)) (node (lf 13872528070710259515448) (lf 1099008059235991632) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 79174300680324) (lf 16107724912) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288702993) (lf 7896161332227578953792) (lf 3288702993) (lf 3288702993)) (node (lf 68725987057749) (lf 6789167508031340363788) (lf 68725987057749) (lf 68725987057749)) (lf 2105595)) (node (node (lf 954848893111279748) (lf 963849490866208784) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11585104751532957909018) (lf 860288693293219852) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6778560549) (lf 9002956945263654748180) (lf 6778560549) (lf 6778560549)) (lf 3440927)) (node (node (lf 270359) (lf 9150666008041444212760) (lf 270359) (lf 270359)) (node (lf 6241738821) (lf 105014769352746) (lf 6241738821) (lf 6241738821)) (node (lf 13577380161132323242064) (lf 990889780730806320) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3375457))) (node (node (node (lf 1409359877) (lf 878301993364799516) (lf 1409359877) (lf 1409359877)) (node (lf 1333096278577676296) (lf 7600923345159537033262) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 47834326425623) (lf 945837291111350280) (lf 47834326425623) (lf 47834326425623)) (lf 8389615723)) (node (node (lf 13892968591) (lf 981891933633462330) (lf 13892968591) (lf 13892968591)) (node (lf 133602945163411) (lf 8855446074954330406990) (lf 133602945163411) (lf 133602945163411)) (node (lf 123709890928797) (lf 76971183210508) (lf 123709890928797) (lf 123709890928797)) (lf 8658067521)) (node (node (lf 1253401) (lf 8855301925681393827856) (lf 1253401) (lf 1253401)) (node (lf 16913006748) (lf 1004392886789505044) (lf 16913006748) (lf 16913006748)) (node (lf 1974503) (lf 909817289648767012) (lf 1974503) (lf 1974503)) (lf 3506487)) (node (node (lf 1564827) (lf 8043735265026314502172) (lf 1564827) (lf 1564827)) (node (lf 12249124504285802479684) (lf 6375997488) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16443662547) (lf 1098989367538040880) (lf 16443662547) (lf 16443662547)) (lf 3539313))) (node (node (node (lf 11208351879) (lf 113260637044780) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964965) (lf 136351925076026) (lf 59926403964965) (lf 59926403964965)) (node (lf 2040033) (lf 1062942977795899400) (lf 2040033) (lf 2040033)) (lf 70926889558125)) (node (node (lf 1204243) (lf 1008919579315667022) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 9150666042126304673878) (lf 135802102669479) (lf 135802102669479)) (node (lf 1827023) (lf 8707854071681992327180) (lf 1827023) (lf 1827023)) (lf 17248821441)) (node (node (lf 1946378251) (lf 7822122132363240767512) (lf 1946378251) (lf 1946378251)) (node (lf 17248559289) (lf 1062954525352886292) (lf 17248559289) (lf 17248559289)) (node (lf 16846250187) (lf 1062939679261327396) (lf 16846250187) (lf 16846250187)) (lf 3342661)) (node (node (lf 6509830161) (lf 12214255660) (lf 6509830161) (lf 6509830161)) (node (lf 62128917192783) (lf 111063492804676) (lf 62128917192783) (lf 62128917192783)) (node (lf 13724918087124272316500) (lf 8117477220718175928376) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3506557))) (node (node (node (lf 13624254603) (lf 954870335063883822) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 136353804124246) (lf 131403384938639) (lf 131403384938639)) (node (lf 8191345281055680184474) (lf 1062960569982205960) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 139104664527069)) (node (node (lf 15944596496389) (lf 1135026965952036954) (lf 15944596496389) (lf 15944596496389)) (node (lf 8120705081) (lf 12818186248) (lf 8120705081) (lf 8120705081)) (node (lf 1876131) (lf 945837291111579668) (lf 1876131) (lf 1876131)) (lf 3178773)) (node (node (lf 10478164982626875817996) (lf 116558433779736) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12027736546106338197510) (lf 909832139095752740) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 138554573168868) (lf 9002956955159259398182) (lf 138554573168868) (lf 138554573168868)) (lf 3211601)) (node (node (lf 417827) (lf 1008908577555300396) (lf 417827) (lf 417827)) (node (lf 133605092925651) (lf 122609103142986) (lf 133605092925651) (lf 133605092925651)) (node (lf 7986896983) (lf 1098993765584617540) (lf 7986896983) (lf 7986896983)) (lf 878307490117713936)))) (node (node (node (node (lf 1335429) (lf 927848735823216664) (lf 1335429) (lf 1335429)) (node (lf 1035927981061849222) (lf 100067235512366) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16443416787) (lf 1098999268176199772) (lf 16443416787) (lf 16443416787)) (lf 16712130805)) (node (node (lf 1171471) (lf 16913031292) (lf 1171471) (lf 1171471)) (node (lf 62125695672337) (lf 9298122889031309770816) (lf 62125695672337) (lf 62125695672337)) (node (lf 68725987057693) (lf 76970377740300) (lf 68725987057693) (lf 68725987057693)) (lf 2056439)) (node (node (lf 3691192343) (lf 95667175669776) (lf 3691192343) (lf 3691192343)) (node (lf 12550758555) (lf 909804096918732812) (lf 12550758555) (lf 12550758555)) (node (lf 16443613413) (lf 6789149506826970382372) (lf 16443613413) (lf 16443613413)) (lf 3178789)) (node (node (lf 221199) (lf 7600842270470639566876) (lf 221199) (lf 221199)) (node (lf 6241738765) (lf 93464864358442) (lf 6241738765) (lf 6241738765)) (node (lf 13577380161132323012656) (lf 990893079265738800) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3490145))) (node (node (node (lf 4630618117) (lf 954870333855924252) (lf 4630618117) (lf 4630618117)) (node (lf 58827831894059) (lf 8265006131814288850990) (lf 58827831894059) (lf 58827831894059)) (node (lf 16577650839) (lf 90163174998024) (lf 16577650839) (lf 16577650839)) (lf 16980599027)) (node (node (lf 44533509398541) (lf 927848738507571264) (lf 44533509398541) (lf 44533509398541)) (node (lf 1089973376418857106) (lf 8265105231896812109908) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1008927827197329564) (lf 1098955282677530636) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 8657969249)) (node (node (lf 10330320810210796666888) (lf 8265069165716397735952) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 516151) (lf 860285395295158292) (lf 516151) (lf 516151)) (node (lf 2040037) (lf 1062939679261065252) (lf 2040037) (lf 2040037)) (lf 3522875)) (node (node (lf 1826967) (lf 8265105201110486532124) (lf 1826967) (lf 1826967)) (node (lf 61028197556295) (lf 97862910771250) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315731) (lf 134148203872304) (lf 16846315731) (lf 16846315731)) (lf 3252619))) (node (node (node (lf 1677795333) (lf 119859854393388) (lf 1677795333) (lf 1677795333)) (node (lf 59926672416781) (lf 131954281152576) (lf 59926672416781) (lf 59926672416781)) (node (lf 51133398278219) (lf 5369102344) (lf 51133398278219) (lf 51133398278219)) (lf 14020102025498824900700)) (node (node (lf 5570207763) (lf 981901280086278228) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 105012756471820) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 106390194929471084095471648) (lf 6272631656766815633428) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3219847)) (node (node (lf 10537361555) (lf 819738698689380376) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 860280998322323492) (lf 581699) (lf 581699)) (node (lf 8389533805) (lf 91264028901414) (lf 8389533805) (lf 8389533805)) (lf 3260743)) (node (node (lf 12953329821) (lf 14227767340) (lf 12953329821) (lf 12953329821)) (node (lf 6510223377) (lf 14965932100) (lf 6510223377) (lf 6510223377)) (node (lf 139104933028053) (lf 9002956965054864048184) (lf 139104933028053) (lf 139104933028053)) (lf 3408255))) (node (node (node (lf 13624369291) (lf 1008913530592428078) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664227982) (lf 131956428636256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1810525) (lf 666609713886167052) (lf 1810525) (lf 1810525)) (lf 9445872513900345131228)) (node (node (lf 10182981046450943836164) (lf 1117015865977405536) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 136902151184567) (lf 14965833736) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990891) (lf 828743699860488212) (lf 1990891) (lf 1990891)) (lf 3375385)) (node (node (lf 10537361549) (lf 8265006119719660945432) (lf 10537361549) (lf 10537361549)) (node (lf 99740291233317385788735498) (lf 122606553006116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449731119) (lf 93463857463338) (lf 7449731119) (lf 7449731119)) (lf 3342675)) (node (node (lf 1466531) (lf 1008911876090232876) (lf 1466531) (lf 1466531)) (node (lf 8043744303020015894674) (lf 1062960569982378058) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130775) (lf 1098999263142838342) (lf 16712130775) (lf 16712130775)) (lf 954870333050617872)))) (node (node (node (node (lf 1597575) (lf 1008913529116033048) (lf 1597575) (lf 1597575)) (node (lf 2617548809) (lf 116559910174766) (lf 2617548809) (lf 2617548809)) (node (lf 134704470319253) (lf 1099008066416705644) (lf 134704470319253) (lf 134704470319253)) (lf 17249018101)) (node (node (lf 9731956875) (lf 981891933365026870) (lf 9731956875) (lf 9731956875)) (node (lf 62126769446929) (lf 7896161339924160348238) (lf 62126769446929) (lf 62126769446929)) (node (lf 8389369885) (lf 1062926485121531916) (lf 8389369885) (lf 8389369885)) (lf 1958111)) (node (node (lf 10268893319) (lf 116557896908816) (lf 10268893319) (lf 10268893319)) (node (lf 16980123835) (lf 990896930777956364) (lf 16980123835) (lf 16980123835)) (node (lf 7986798631) (lf 765702099828031524) (lf 7986798631) (lf 7986798631)) (lf 3424553)) (node (node (lf 86441664369572614215221262) (lf 7822239228152575868956) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 5436383245) (lf 122607894986800) (lf 5436383245) (lf 5436383245)) (node (lf 140753663541484) (lf 115454224400432) (lf 140753663541484) (lf 140753663541484)) (lf 3309923))) (node (node (node (lf 10000375941) (lf 1135014318951071772) (lf 10000375941) (lf 10000375941)) (node (lf 1053944579064422562) (lf 8043708253324154880046) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 16711950551) (lf 1062939679260966920) (lf 16711950551) (lf 16711950551)) (lf 16846315739)) (node (node (lf 82209907429036952849072140) (lf 1008913531800387648) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 30239992635415) (lf 8265123246295321624660) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 8117477196528920117260) (lf 1826911) (lf 1826911)) (lf 17249050865)) (node (node (lf 10268893333) (lf 8855391997673941401616) (lf 10268893333) (lf 10268893333)) (node (lf 1564855) (lf 909808494965243924) (lf 1564855) (lf 1564855)) (node (lf 7315742763) (lf 7453313358275015016484) (lf 7315742763) (lf 7315742763)) (lf 3440961)) (node (node (lf 2214830105) (lf 837765192095219756) (lf 2214830105) (lf 2214830105)) (node (lf 131405532717199) (lf 122607492530226) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 1098999263142838320) (lf 2007157) (lf 2007157)) (lf 3506553))) (node (node (node (lf 2885787659) (lf 138549404860460) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 131955220676686) (lf 1433647) (lf 1433647)) (node (lf 104576584825607806998102042) (lf 134148203610120) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 16980599021)) (node (node (lf 12013723795) (lf 1135023667417153620) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 12818571332) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 9002749779680795328532) (lf 843877) (lf 843877)) (lf 3482023)) (node (node (lf 12550627475) (lf 954846689523761176) (lf 12550627475) (lf 12550627475)) (node (lf 1728707) (lf 90166329212964) (lf 1728707) (lf 1728707)) (node (lf 8389500973) (lf 909818389160558630) (lf 8389500973) (lf 8389500973)) (lf 3244363)) (node (node (lf 15100813465) (lf 16107044908) (lf 15100813465) (lf 15100813465)) (node (lf 1728595) (lf 122610311200836) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863588) (lf 945866977925742660) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1335363))) (node (node (node (lf 24740957921293) (lf 12483584058) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941189365777) (lf 138555109113976) (lf 26941189365777) (lf 26941189365777)) (node (lf 53332555816989) (lf 738667307924226060) (lf 53332555816989) (lf 53332555816989)) (lf 1056863)) (node (node (lf 86321931657349) (lf 7084234350616960499728) (lf 86321931657349) (lf 86321931657349)) (node (lf 136352328261814) (lf 129749620613128) (lf 136352328261814) (lf 136352328261814)) (node (lf 1990819) (lf 945837291111743508) (lf 1990819) (lf 1990819)) (lf 3522841)) (node (node (lf 10805813389) (lf 7896161310237346398232) (lf 10805813389) (lf 10805813389)) (node (lf 981897982089117834) (lf 1062954526426628132) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194287) (lf 828755795293700138) (lf 16175194287) (lf 16175194287)) (lf 3490135)) (node (node (lf 11074289796) (lf 954876376337989676) (lf 11074289796) (lf 11074289796)) (node (lf 1744981) (lf 120952655151184) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 1098989367538090058) (lf 16577781975) (lf 16577781975)) (lf 1008913528579162128))))) (node (node (node (node (node (lf 155653) (lf 89620398571544) (lf 155653) (lf 155653)) (node (lf 3691372583) (lf 1008922871206674476) (lf 3691372583) (lf 3691372583)) (node (lf 46734814781461) (lf 134155384815696) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528440393785) (lf 9003074068540780544074) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 86321394720901) (lf 14631329882) (lf 86321394720901) (lf 86321394720901)) (node (lf 62126769446959) (lf 8043735281518988918842) (lf 62126769446959) (lf 62126769446959)) (node (lf 6241869853) (lf 9002749775282748817420) (lf 6241869853) (lf 6241869853)) (lf 974943)) (node (node (lf 954848893111279762) (lf 864770297587662864) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1531963) (lf 1004392886252634124) (lf 1531963) (lf 1531963)) (node (lf 7315693605) (lf 9002920916466635718676) (lf 7315693605) (lf 7315693605)) (lf 3490077)) (node (node (lf 14832345229) (lf 9150548914451132366872) (lf 14832345229) (lf 14832345229)) (node (lf 6241787979) (lf 105014500917286) (lf 6241787979) (lf 6241787979)) (node (lf 16040714415) (lf 1062942977796210730) (lf 16040714415) (lf 16040714415)) (lf 3490139))) (node (node (node (lf 1597587) (lf 878297595318222876) (lf 1597587) (lf 1597587)) (node (lf 3288637449) (lf 136351119769646) (lf 3288637449) (lf 3288637449)) (node (lf 1098999269653364884) (lf 747678904554258440) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2039993)) (node (node (lf 13892706443) (lf 1135014320695902262) (lf 13892706443) (lf 13892706443)) (node (lf 11289920815357025861650) (lf 9150548944137946316878) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733455517) (lf 8707691942095406694412) (lf 121510733455517) (lf 121510733455517)) (lf 8658067577)) (node (node (lf 14429642887) (lf 7600923328666862616592) (lf 14429642887) (lf 14429642887)) (node (lf 138551351525532) (lf 1098983321835044876) (lf 138551351525532) (lf 138551351525532)) (node (lf 16040911015) (lf 801730896981262372) (lf 16040911015) (lf 16040911015)) (lf 3326259)) (node (node (lf 1826977) (lf 7896134290838605381660) (lf 1826977) (lf 1826977)) (node (lf 6241689613) (lf 122609103093808) (lf 6241689613) (lf 6241689613)) (node (lf 7718199347) (lf 111056043720752) (lf 7718199347) (lf 7718199347)) (lf 3457393))) (node (node (node (lf 2617319431) (lf 107214866432044) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131661) (lf 105565330604086) (lf 26941055131661) (lf 26941055131661)) (node (lf 1843413) (lf 91264834125832) (lf 1843413) (lf 1843413)) (lf 9298289549712696230074)) (node (node (lf 87970662170764) (lf 963883583041880142) (lf 87970662170764) (lf 87970662170764)) (node (lf 101717107957927) (lf 8855446079352376918102) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843423) (lf 1062926485121794060) (lf 1843423) (lf 1843423)) (lf 17249018049)) (node (node (lf 828750302635278484) (lf 9150593946049359642640) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11806492703664705503264) (lf 945837291984273428) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 15906726059) (lf 909817289648930852) (lf 15906726059) (lf 15906726059)) (lf 3178821)) (node (node (lf 4362346521) (lf 1080959575597105196) (lf 4362346521) (lf 4362346521)) (node (lf 6510223439) (lf 101161445654584) (lf 6510223439) (lf 6510223439)) (node (lf 66528306045013) (lf 1062950674377506872) (lf 66528306045013) (lf 66528306045013)) (lf 3391869))) (node (node (node (lf 9597722763) (lf 878307492130979886) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 136353669906516) (lf 96218744414351) (lf 96218744414351)) (node (lf 138003407855819) (lf 129749620391944) (lf 138003407855819) (lf 138003407855819)) (lf 141304224653533)) (node (node (lf 7748434236364146507923) (lf 1135024766928781398) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 105014366601224) (lf 8120639543) (lf 8120639543)) (node (lf 1925349) (lf 8707628896098669903892) (lf 1925349) (lf 1925349)) (lf 3457297)) (node (node (lf 1286173) (lf 7084333434206809341976) (lf 1286173) (lf 1286173)) (node (lf 56630151012359) (lf 105014366863396) (lf 56630151012359) (lf 56630151012359)) (node (lf 131957302051044) (lf 909818389563260966) (lf 131957302051044) (lf 131957302051044)) (lf 3408207)) (node (node (lf 303139) (lf 1008906378532012076) (lf 303139) (lf 303139)) (node (lf 102158438020455122562727954) (lf 134155384815684) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2023543) (lf 129749620490308) (lf 2023543) (lf 2023543)) (lf 10939924496)))) (node (node (node (node (lf 1106053) (lf 13087473688) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 1117015860944044076) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327672045589) (lf 1062972121699680338) (lf 64327672045589) (lf 64327672045589)) (node (lf 1693419988264583224) (lf 9003002015344788996178) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 85771571798154) (lf 16643981347) (lf 85771571798154) (lf 85771571798154)) (node (lf 7583703085) (lf 9150539929242110165056) (lf 7583703085) (lf 7583703085)) (node (lf 53332555767837) (lf 8707628891700623392780) (lf 53332555767837) (lf 53332555767837)) (lf 2105591)) (node (node (lf 1237015) (lf 1080943082922672144) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957843482) (lf 105012756250636) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1941733) (lf 9003001981259928535060) (lf 1941733) (lf 1941733)) (lf 3473695)) (node (node (lf 270351) (lf 10469343260) (lf 270351) (lf 270351)) (node (lf 7315480645) (lf 860285396771553322) (lf 7315480645) (lf 7315480645)) (node (lf 13577380161132323242032) (lf 101159633616944) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3408225))) (node (node (node (lf 2483101701) (lf 878304192388087836) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 7822284274044454305838) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672278) (lf 1098959680723648520) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8389615707)) (node (node (lf 7600842263877932630150) (lf 1008908582051905594) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 837769598262853778) (lf 9150593980134220103758) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 139103322218653) (lf 945832893065232396) (lf 139103322218653) (lf 139103322218653)) (lf 8658034801)) (node (node (lf 13745439023113) (lf 9150449830861283524624) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 860280997248581652) (lf 1564735) (lf 1564735)) (node (lf 2040039) (lf 90165322580004) (lf 2040039) (lf 2040039)) (lf 3522871)) (node (node (lf 1826971) (lf 8265096193911231774748) (lf 1826971) (lf 1826971)) (node (lf 12249124504285802479628) (lf 122609640030256) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16443662515) (lf 115454224498736) (lf 16443662515) (lf 16443662515)) (lf 3178869))) (node (node (node (lf 11208417415) (lf 113262784528428) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964941) (lf 116561118134336) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843353) (lf 97859890708488) (lf 1843353) (lf 1843353)) (lf 114852675792889672658419804)) (node (node (lf 1543675923) (lf 1080977171206242382) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 9298276023513268551766) (lf 135802102669463) (lf 135802102669463)) (node (lf 12987084341976450695248) (lf 9003001976861882023948) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 9482761497348356702400)) (node (node (lf 3959660571) (lf 8264843990133075312664) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231119008) (lf 1062930883168428052) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16846250155) (lf 9003074047650059616292) (lf 16846250155) (lf 16846250155)) (lf 3162439)) (node (node (lf 6510092321) (lf 12482723884) (lf 6510092321) (lf 6510092321)) (node (lf 53331750412305) (lf 111057050353732) (lf 53331750412305) (lf 53331750412305)) (node (lf 13724936101522781798484) (lf 8707773031077955321912) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3539325))) (node (node (node (lf 11476787339) (lf 963877534318641198) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 123159932829786) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9224371956933029675162) (lf 129749620490248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980549869)) (node (node (lf 46731190542357) (lf 1080987066810892384) (lf 46731190542357) (lf 46731190542357)) (node (lf 66524816023577) (lf 105015708942344) (lf 66524816023577) (lf 66524816023577)) (node (lf 1925351) (lf 990873288056373268) (lf 1925351) (lf 1925351)) (lf 3277077)) (node (node (lf 10478164980977407000588) (lf 117657945423896) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12027736550504384708614) (lf 1004413778584485924) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1957999) (lf 9003001991155533185062) (lf 1957999) (lf 1957999)) (lf 3162451)) (node (node (lf 1351843) (lf 927847081589604396) (lf 1351843) (lf 1351843)) (node (lf 133605361361107) (lf 945866978798223434) (lf 133605361361107) (lf 133605361361107)) (node (lf 7986667575) (lf 1062970465587003460) (lf 7986667575) (lf 7986667575)) (lf 927820693310300176)))) (node (node (node (node (lf 1597573) (lf 963859940656201752) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 102266258800686) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916693) (lf 1098999263142862940) (lf 14295916693) (lf 14295916693)) (lf 2040055)) (node (node (lf 3154255887) (lf 878307492667850806) (lf 3154255887) (lf 3154255887)) (node (lf 4362477585) (lf 8265123235300205346880) (lf 4362477585) (lf 4362477585)) (node (lf 8389369941) (lf 909804095509233676) (lf 8389369941) (lf 8389369941)) (lf 2056431)) (node (node (lf 5838675991) (lf 7084333429808762830864) (lf 5838675991) (lf 5838675991)) (node (lf 16845856939) (lf 76972189941772) (lf 16845856939) (lf 16845856939)) (node (lf 15906676901) (lf 747687702660694052) (lf 15906676901) (lf 15906676901)) (lf 3260709)) (node (node (lf 778267) (lf 7822203199355556839452) (lf 778267) (lf 778267)) (node (lf 7315480589) (lf 1062954526829281322) (lf 7315480589) (lf 7315480589)) (node (lf 13577380161132188794928) (lf 1062950674377408560) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 963877533110681628) (lf 2483200005) (lf 2483200005)) (node (lf 102816082649227) (lf 9150449847353957941294) (lf 102816082649227) (lf 102816082649227)) (node (lf 1108007568553951382) (lf 828752495148040200) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 16980599019)) (node (node (lf 44533509398537) (lf 954870336271843392) (lf 44533509398537) (lf 44533509398537)) (node (lf 8929061901273685835922) (lf 8855401042256591503444) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1135030266232520860) (lf 1098955282677547020) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 8657969217)) (node (node (lf 10330428900450345598996) (lf 8855364976076177129488) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 516143) (lf 81370236354580) (lf 516143) (lf 516143)) (node (lf 2040049) (lf 1098968476816900132) (lf 2040049) (lf 2040049)) (lf 3350935)) (node (node (lf 1564815) (lf 9150548916650155622428) (lf 1564815) (lf 1564815)) (node (lf 43435743043599) (lf 122607492431922) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315699) (lf 990907372917112880) (lf 16846315699) (lf 16846315699)) (lf 3375481))) (node (node (node (lf 1677860873) (lf 123156241842220) (lf 1677860873) (lf 1677860873)) (node (lf 59926403915789) (lf 136352327729216) (lf 59926403915789) (lf 59926403915789)) (node (lf 104576584825608357357961290) (lf 115454224236552) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 139105067245805)) (node (node (lf 5570453523) (lf 1008922875703066708) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 105013293342740) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12987084341976450596896) (lf 738671705970737172) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3285391)) (node (node (lf 10537361547) (lf 837753097467297816) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 1004396186398179364) (lf 614467) (lf 614467)) (node (lf 68727060930605) (lf 91264834207782) (lf 68727060930605) (lf 68727060930605)) (lf 3293511)) (node (node (lf 15100813469) (lf 14362001452) (lf 15100813469) (lf 15100813469)) (node (lf 7583965201) (lf 115455096930372) (lf 7583965201) (lf 7583965201)) (node (lf 136905641205973) (lf 8707854095871248138296) (lf 136905641205973) (lf 136905641205973)) (lf 3441023))) (node (node (node (lf 13624500363) (lf 1080971124630487086) (lf 13624500363) (lf 13624500363)) (node (lf 8781505959233624260750) (lf 136354475212896) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332555817045) (lf 666609715228344332) (lf 53332555817045) (lf 53332555817045)) (lf 1056891)) (node (node (lf 10182981046451145187332) (lf 1135030264486920288) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 136901614297241) (lf 6375915528) (lf 136901614297241) (lf 136901614297241)) (node (lf 1925315) (lf 7748461254658811691028) (lf 1925315) (lf 1925315)) (lf 3408153)) (node (node (lf 14832345243) (lf 8855301930079440338968) (lf 14832345243) (lf 14832345243)) (node (lf 129207314800843) (lf 945860936114782244) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194347) (lf 990885382684278826) (lf 16175194347) (lf 16175194347)) (lf 3359063)) (node (node (lf 3020201989) (lf 1080969471201902636) (lf 3020201989) (lf 3020201989)) (node (lf 8929188018558074372242) (lf 1098989367538212938) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130743) (lf 945866977925791818) (lf 16712130743) (lf 16712130743)) (lf 963877532305375248)))) (node (node (node (node (lf 1204363) (lf 1080971123154092056) (lf 1204363) (lf 1204363)) (node (lf 3825606695) (lf 117659421818926) (lf 3825606695) (lf 3825606695)) (node (lf 16443482325) (lf 738667307118723080) (lf 16443482325) (lf 16443482325)) (lf 2040053)) (node (node (lf 9731956871) (lf 1008906383028650038) (lf 9731956871) (lf 9731956871)) (node (lf 1466419) (lf 8265096221399022469198) (lf 1466419) (lf 1466419)) (node (lf 123709890978005) (lf 1098955282677366796) (lf 123709890978005) (lf 123709890978005)) (lf 1958079)) (node (node (lf 12282175639) (lf 123154966773776) (lf 12282175639) (lf 12282175639)) (node (lf 16980074653) (lf 990868890211549196) (lf 16980074653) (lf 16980074653)) (node (lf 6912794663) (lf 6789167521225479897124) (lf 6912794663) (lf 6912794663)) (lf 3391789)) (node (node (lf 1319067) (lf 7822257242551085383708) (lf 1319067) (lf 1319067)) (node (lf 7315628113) (lf 12818350128) (lf 7315628113) (lf 7315628113)) (node (lf 1990771) (lf 120952453627952) (lf 1990771) (lf 1990771)) (lf 3342691))) (node (node (node (lf 11074117765) (lf 1335340) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981793255562) (lf 9298086850338686091310) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101255833) (lf 91262686642184) (lf 15101255833) (lf 15101255833)) (lf 16846315707)) (node (node (lf 82209907429036952849055752) (lf 1080971125838446656) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 65424633258023) (lf 9150566961834990714964) (lf 65424633258023) (lf 65424633258023)) (node (lf 794719) (lf 8707773006888699510796) (lf 794719) (lf 794719)) (lf 17249050849)) (node (node (lf 12416393367) (lf 8265105194513416765456) (lf 12416393367) (lf 12416393367)) (node (lf 1564847) (lf 105013293219860) (lf 1564847) (lf 1564847)) (node (lf 7181262891) (lf 828752496758816804) (lf 7181262891) (lf 7181262891)) (lf 3473729)) (node (node (lf 2214830097) (lf 927837185984806956) (lf 2214830097) (lf 2214830097)) (node (lf 130856783569098) (lf 945860937054306354) (lf 130856783569098) (lf 130856783569098)) (node (lf 66528306159701) (lf 9003001997752602951730) (lf 66528306159701) (lf 66528306159701)) (lf 3539321))) (node (node (node (lf 5033271307) (lf 11678277678) (lf 5033271307) (lf 5033271307)) (node (lf 26941189349415) (lf 136353267253326) (lf 26941189349415) (lf 26941189349415)) (node (lf 121510733439179) (lf 101160438923272) (lf 121510733439179) (lf 121510733439179)) (lf 16980599005)) (node (node (lf 14161207443) (lf 981902379597906006) (lf 14161207443) (lf 14161207443)) (node (lf 4362543159) (lf 120959097626716) (lf 4362543159) (lf 4362543159)) (node (lf 942181) (lf 747678905225494548) (lf 942181) (lf 942181)) (lf 3383707)) (node (node (lf 14698111123) (lf 1008889885857513496) (lf 14698111123) (lf 14698111123)) (node (lf 6778691653) (lf 860285396368900132) (lf 6778691653) (lf 6778691653)) (node (lf 139104396091627) (lf 91264834371622) (lf 139104396091627) (lf 139104396091627)) (lf 3375437)) (node (node (lf 12953329809) (lf 16643981356) (lf 12953329809) (lf 12953329809)) (node (lf 50033618231379) (lf 129755190755396) (lf 50033618231379) (lf 50033618231379)) (node (lf 1135043461982863572) (lf 990902974870536260) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 123156241842243))) (node (node (node (lf 1946296333) (lf 13087801408) (lf 1946296333) (lf 1946296333)) (node (lf 4362477615) (lf 7822257256844736544822) (lf 4362477615) (lf 4362477615)) (node (lf 6241869909) (lf 6789140486433576091660) (lf 6241869909) (lf 6241869909)) (lf 1007735)) (node (node (lf 117108525703317) (lf 8855121781696298680336) (lf 117108525703317) (lf 117108525703317)) (node (lf 1116998273120780440) (lf 129757338238984) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1597603) (lf 990873288056537108) (lf 1597603) (lf 1597603)) (lf 3375389)) (node (node (lf 14832378013) (lf 8265096191712208519192) (lf 14832378013) (lf 14832378013)) (node (lf 1053955576127045770) (lf 1062939679261450276) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943823) (lf 8707691958588081111082) (lf 16040943823) (lf 16040943823)) (lf 3359067)) (node (node (lf 15302172834) (lf 1008919572671741996) (lf 15302172834) (lf 15302172834)) (node (lf 51132995625029) (lf 122610311200848) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 8117513259410799607882) (lf 16577781943) (lf 16577781943)) (lf 1080953530431176720))))) (node (node (node (node (node (lf 155655) (lf 107212584615960) (lf 155655) (lf 155655)) (node (lf 6912598055) (lf 1080980466318344236) (lf 6912598055) (lf 6912598055)) (node (lf 64327135158293) (lf 990907379560972370) (lf 64327135158293) (lf 64327135158293)) (node (lf 1693423836756623476) (lf 1098993765584617552) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 702640716170477700) (lf 15033983072) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695688721) (lf 7896134310629814681664) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725718605853) (lf 747674507178983436) (lf 68725718605853) (lf 68725718605853)) (lf 909407)) (node (node (lf 954846693886673028) (lf 927820693310373904) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 32439015923739) (lf 105012756086796) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852564549) (lf 1098959680724140052) (lf 7852564549) (lf 7852564549)) (lf 3522845)) (node (node (lf 8117288054694580748428) (lf 9298122867041077215256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7315529803) (lf 860288695038050342) (lf 7315529803) (lf 7315529803)) (node (lf 8855513644349823500462) (lf 9003001993354556440618) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3539291))) (node (node (node (lf 7158066364012550996100) (lf 10940022812) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825508361) (lf 138550143057966) (lf 3825508361) (lf 3825508361)) (node (lf 1761367) (lf 81367081844744) (lf 1761367) (lf 1761367)) (lf 2056315)) (node (node (lf 11745222791) (lf 878307492936286266) (lf 11745222791) (lf 11745222791)) (node (lf 102816619585683) (lf 9298122896727891165262) (lf 102816619585683) (lf 102816619585683)) (node (lf 139103053766813) (lf 76970512121868) (lf 139103053766813) (lf 139103053766813)) (lf 8658067569)) (node (node (lf 14429905047) (lf 8043645186436697161744) (lf 14429905047) (lf 14429905047)) (node (lf 138551351525532) (lf 1098955282677751820) (lf 138551351525532) (lf 138551351525532)) (node (lf 16577781927) (lf 828752495148138532) (lf 16577781927) (lf 16577781927)) (lf 3359031)) (node (node (lf 1269911) (lf 8265069172313467502620) (lf 1269911) (lf 1269911)) (node (lf 7315431437) (lf 5369225264) (lf 7315431437) (lf 7315431437)) (node (lf 16577896691) (lf 990902974870536240) (lf 16577896691) (lf 16577896691)) (lf 3482023))) (node (node (node (lf 4764803079) (lf 105564055535660) (lf 4764803079) (lf 4764803079)) (node (lf 59926672416811) (lf 116560447045686) (lf 59926672416811) (lf 59926672416811)) (node (lf 2040021) (lf 1062940778772611080) (lf 2040021) (lf 2040021)) (lf 2072701)) (node (node (lf 10738606222) (lf 981897981551394894) (lf 10738606222) (lf 10738606222)) (node (lf 135802102669491) (lf 9150593984532266614870) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 1098955282677628940) (lf 1827035) (lf 1827035)) (lf 17248952545)) (node (node (lf 1269787) (lf 9150666003643397701648) (lf 1269787) (lf 1269787)) (node (lf 96718788228421268019740704) (lf 990896931314827284) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16040943819) (lf 1062939679261229092) (lf 16040943819) (lf 16040943819)) (lf 3260741)) (node (node (lf 6509830169) (lf 1116988373152940076) (lf 6509830169) (lf 6509830169)) (node (lf 7583965263) (lf 6375915588) (lf 7583965263) (lf 7583965263)) (node (lf 68727329300565) (lf 1098979471933341752) (lf 68727329300565) (lf 68727329300565)) (lf 3416479))) (node (node (node (lf 10403029131) (lf 927837191689322542) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971431) (lf 119861129461846) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003407855771) (lf 134148203773960) (lf 138003407855771) (lf 138003407855771)) (lf 17249050861)) (node (node (lf 1220629) (lf 1008926176385433690) (lf 1220629) (lf 1220629)) (node (lf 66524279136281) (lf 122606552645640) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990885) (lf 81368424251412) (lf 1990885) (lf 1990885)) (lf 3490065)) (node (node (lf 85837127537679366701088780) (lf 100065759117336) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736550504854511682) (lf 122606552907812) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 138554573168874) (lf 8707773021182350671910) (lf 138554573168874) (lf 138554573168874)) (lf 3457359)) (node (node (lf 319523) (lf 1080963973643681836) (lf 319523) (lf 319523)) (node (lf 102158438020456222074355730) (lf 6375997510) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147479) (lf 134148203872324) (lf 8121147479) (lf 8121147479)) (lf 13087408144)))) (node (node (node (node (lf 1138821) (lf 878301993096364056) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652258) (lf 1135030259721961516) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 64327135043605) (lf 1098993765584724050) (lf 64327135043605) (lf 64327135043605)) (node (lf 1693423836756623416) (lf 9003074078436385194076) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 85771370446980) (lf 16644333688) (lf 85771370446980) (lf 85771370446980)) (node (lf 35737416605713) (lf 8043744292016778559552) (lf 35737416605713) (lf 35737416605713)) (node (lf 8389402717) (lf 801717702841729036) (lf 8389402717) (lf 8389402717)) (lf 2105583)) (node (node (lf 1677910035) (lf 1116971880478507024) (lf 1677910035) (lf 1677910035)) (node (lf 12550824107) (lf 76972189843468) (lf 12550824107) (lf 12550824107)) (node (lf 2007269) (lf 6272640672762163413028) (lf 2007269) (lf 2007269)) (lf 3490079)) (node (node (lf 778273) (lf 95667980976156) (lf 778273) (lf 778273)) (node (lf 5033730061) (lf 105014769516586) (lf 5033730061) (lf 5033730061)) (node (lf 13577312605488510795824) (lf 909828284765110320) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3440993))) (node (node (node (lf 4630585349) (lf 878307490923020316) (lf 4630585349) (lf 4630585349)) (node (lf 32438747504683) (lf 7896071250339426730030) (lf 32438747504683) (lf 32438747504683)) (node (lf 16577650899) (lf 747687700647411720) (lf 16577650899) (lf 16577650899)) (lf 8389615675)) (node (node (lf 1187857) (lf 1008913531397734458) (lf 1187857) (lf 1187857)) (node (lf 1089973376620322978) (lf 9298167932724164952142) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 139103053717661) (lf 990868890010025996) (lf 139103053717661) (lf 139103053717661)) (lf 8658034785)) (node (node (lf 18143619751945) (lf 9298023783451228373008) (lf 18143619751945) (lf 18143619751945)) (node (lf 532543) (lf 105013292957716) (lf 532543) (lf 532543)) (node (lf 16712081637) (lf 945846087204601892) (lf 16712081637) (lf 16712081637)) (lf 3359035)) (node (node (lf 1237135) (lf 8855392004271011168284) (lf 1237135) (lf 1237135)) (node (lf 12249124504285802430476) (lf 129755190755376) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16577880275) (lf 120952453726256) (lf 16577880275) (lf 16577880275)) (lf 3277173))) (node (node (node (lf 91269532598407) (lf 116561319460908) (lf 91269532598407) (lf 91269532598407)) (node (lf 26941055082509) (lf 117660629778496) (lf 26941055082509) (lf 26941055082509)) (node (lf 2039961) (lf 101158828245000) (lf 2039961) (lf 2039961)) (lf 14020102025499227619420)) (node (node (lf 1812111379) (lf 1080977173353726030) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 8855446081551400173658) (lf 135801968320663) (lf 135801968320663)) (node (lf 12986944728738600452128) (lf 9003074034455920082956) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162371)) (node (node (lf 6107144219) (lf 783709901133545496) (lf 6107144219) (lf 6107144219)) (node (lf 1597507) (lf 1098983322371915796) (lf 1597507) (lf 1597507)) (node (lf 15772246187) (lf 765703199339659302) (lf 15772246187) (lf 15772246187)) (lf 3211591)) (node (node (lf 10805813401) (lf 12885426220) (lf 10805813401) (lf 10805813401)) (node (lf 62127843434513) (lf 122609103093828) (lf 62127843434513) (lf 62127843434513)) (node (lf 136905641320661) (lf 990893079265935416) (lf 136905641320661) (lf 136905641320661)) (lf 3359103))) (node (node (node (lf 13624270987) (lf 981891932828155950) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 136354072559706) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956933029609626) (lf 1098993765584617480) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 16980549853)) (node (node (lf 10182981046451145187346) (lf 1080987068958376032) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 8120639513) (lf 122607894986760) (lf 8120639513) (lf 8120639513)) (node (lf 1990887) (lf 1062930883168043028) (lf 1990887) (lf 1990887)) (lf 3293461)) (node (node (lf 10478164982626875768844) (lf 123155503644696) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1663051) (lf 105014366961700) (lf 1663051) (lf 1663051)) (node (lf 7584211023) (lf 828755793683021866) (lf 7584211023) (lf 7584211023)) (lf 3195219)) (node (node (lf 1368227) (lf 954868679756480556) (lf 1368227) (lf 1368227)) (node (lf 133605361377491) (lf 990902975072010314) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712130803) (lf 1098999263142838340) (lf 16712130803) (lf 16712130803)) (lf 927831143100301328)))) (node (node (node (node (lf 1138823) (lf 963877532842246168) (lf 1138823) (lf 1138823)) (node (lf 3288653861) (lf 105564793733166) (lf 3288653861) (lf 3288653861)) (node (lf 134705007206611) (lf 1099008064269221996) (lf 134705007206611) (lf 134705007206611)) (lf 16712130745)) (node (node (lf 5301739535) (lf 927848737836482614) (lf 5301739535) (lf 5301739535)) (node (lf 7583834161) (lf 9150593972437638709312) (lf 7583834161) (lf 7583834161)) (node (lf 6241820701) (lf 76971183046668) (lf 6241820701) (lf 6241820701)) (lf 2056383)) (node (node (lf 5838921751) (lf 9150368766067990708240) (lf 5838921751) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 122604942393356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443547813) (lf 747687703466000420) (lf 16443547813) (lf 16443547813)) (lf 3309861)) (node (node (lf 188431) (lf 8264925057125391384604) (lf 188431) (lf 188431)) (node (lf 6241787973) (lf 1098983323848310826) (lf 6241787973) (lf 6241787973)) (node (lf 16175194349) (lf 111055641018416) (lf 16175194349) (lf 16175194349)) (lf 3539297))) (node (node (node (lf 4630683653) (lf 981891931620196380) (lf 4630683653) (lf 4630683653)) (node (lf 129205167055019) (lf 9298023799943902789678) (lf 129205167055019) (lf 129205167055019)) (node (lf 1761493) (lf 90164517175304) (lf 1761493) (lf 1761493)) (lf 16980599003)) (node (node (lf 82208726765350394861289480) (lf 963877535526600768) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 1499191) (lf 9150548947436481200212) (lf 1499191) (lf 1499191)) (node (lf 1135028616763703452) (lf 909804095912099852) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8657838145)) (node (node (lf 10330428900450345598984) (lf 9150512881256066826256) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1581247) (lf 122605479165972) (lf 1581247) (lf 1581247)) (node (lf 136355549855972) (lf 828752495953510436) (lf 136355549855972) (lf 136355549855972)) (lf 3375425)) (node (node (lf 1826959) (lf 11677319212) (lf 1826959) (lf 1826959)) (node (lf 100949364644900102929465358) (lf 105015306485810) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16309182643) (lf 1098993765584617520) (lf 16309182643) (lf 16309182643)) (lf 3424633))) (node (node (node (lf 9739988966106397196292) (lf 123158389325868) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11068532859376786292772) (lf 116562057658446) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 104576584825608357357961242) (lf 120952453464072) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980599029)) (node (node (lf 12013707411) (lf 1008922877850550356) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 122606552866852) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821469) (lf 6789140490831622602772) (lf 17248821469) (lf 17248821469)) (lf 3293443)) (node (node (lf 12550643867) (lf 864774695634173976) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 90164181729316) (lf 680003) (lf 680003)) (node (lf 7584194605) (lf 1062940778772693030) (lf 7584194605) (lf 7584194605)) (lf 3342663)) (node (node (lf 10805780625) (lf 14630469676) (lf 10805780625) (lf 10805780625)) (node (lf 62128917192721) (lf 122609640030276) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104664461525) (lf 134148203790404) (lf 139104664461525) (lf 139104664461525)) (lf 3473791))) (node (node (node (lf 1155085) (lf 12215148598) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 138553498501216) (lf 3288719405) (lf 3288719405)) (node (lf 6510321755) (lf 8707529812508821061644) (lf 6510321755) (lf 6510321755)) (lf 1056887)) (node (node (lf 86321931657363) (lf 1117024662070427760) (lf 86321931657363) (lf 86321931657363)) (node (lf 136902151184537) (lf 122609103093768) (lf 136902151184537) (lf 136902151184537)) (node (lf 1925283) (lf 9002839851673342902292) (lf 1925283) (lf 1925283)) (lf 3424537)) (node (node (lf 88521223348365) (lf 7896134288639582126104) (lf 88521223348365) (lf 88521223348365)) (node (lf 120410416439435) (lf 1004418176631062564) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194343) (lf 1062942977795948586) (lf 16175194343) (lf 16175194343)) (lf 3408215)) (node (node (lf 6778363941) (lf 1116998268757737516) (lf 6778363941) (lf 6778363941)) (node (lf 8929206032956583854226) (lf 115455096930384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16577880279) (lf 990902974870585418) (lf 16577880279) (lf 16577880279)) (lf 981891930814890000)))) (node (node (node (node (lf 1335435) (lf 1116999920173121560) (lf 1335435) (lf 1335435)) (node (lf 3288653833) (lf 119858445107246) (lf 3288653833) (lf 3288653833)) (node (lf 14832803989) (lf 828739301008310280) (lf 14832803989) (lf 14832803989)) (lf 16712114361)) (node (node (lf 11745239183) (lf 1008913531129298998) (lf 11745239183) (lf 11745239183)) (node (lf 63225878470707) (lf 8855392031758801862734) (lf 63225878470707) (lf 63225878470707)) (node (lf 139103322218715) (lf 828739301813977100) (lf 139103322218715) (lf 139103322218715)) (lf 1827007)) (node (node (lf 12282159251) (lf 131951059927056) (lf 12282159251) (lf 12282159251)) (node (lf 16980123805) (lf 1004423672578670604) (lf 16980123805) (lf 16980123805)) (node (lf 1958119) (lf 765702101975515172) (lf 1958119) (lf 1958119)) (lf 3457325)) (node (node (lf 1319063) (lf 7822284264148849655836) (lf 1319063) (lf 1319063)) (node (lf 6241787917) (lf 6375899184) (lf 6241787917) (lf 6241787917)) (node (lf 7986913395) (lf 129749620391984) (lf 7986913395) (lf 7986913395)) (lf 3285391))) (node (node (node (lf 11074183301) (lf 1597484) (lf 11074183301) (lf 11074183301)) (node (lf 1053944578863022218) (lf 8043735274921919152174) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 2040023) (lf 828753594659684360) (lf 2040023) (lf 2040023)) (lf 16846250203)) (node (node (lf 87970662170764) (lf 1116999922857476160) (lf 87970662170764) (lf 87970662170764)) (node (lf 93696104730989123407855654) (lf 9150593983432754987092) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778331) (lf 9002920912068589207564) (lf 778331) (lf 778331)) (lf 17249050817)) (node (node (lf 10805780629) (lf 9150548910053085855760) (lf 10805780629) (lf 10805780629)) (node (lf 1581121) (lf 81370236452884) (lf 1581121) (lf 1581121)) (node (lf 16040960235) (lf 8117396144929766834212) (lf 16040960235) (lf 16040960235)) (lf 3506497)) (node (node (lf 4362346525) (lf 954858784151683116) (lf 4362346525) (lf 4362346525)) (node (lf 122059683872910) (lf 990896933328093234) (lf 122059683872910) (lf 122059683872910)) (node (lf 68727329415253) (lf 909828284765208632) (lf 68727329415253) (lf 68727329415253)) (lf 3187075))) (node (node (node (lf 2885804043) (lf 13087653934) (lf 2885804043) (lf 2885804043)) (node (lf 91277957943850287122169870) (lf 117661971955796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 138003542139083) (lf 111055641018376) (lf 138003542139083) (lf 138003542139083)) (lf 141304224719085)) (node (node (lf 12013756563) (lf 1008923975214694486) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558553) (lf 129755190755423) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 747678906567671828) (lf 942183) (lf 942183)) (lf 3326217)) (node (node (lf 14698111115) (lf 1080947480969183256) (lf 14698111115) (lf 14698111115)) (node (lf 5704818693) (lf 1004400584444756004) (lf 5704818693) (lf 5704818693)) (node (lf 139104396091621) (lf 945847186716393510) (lf 139104396091621) (lf 139104396091621)) (lf 3391821)) (node (node (lf 15100813457) (lf 16912449580) (lf 15100813457) (lf 15100813457)) (node (lf 102158438020456222141603906) (lf 129749620613188) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1117027414004498644) (lf 1062960569982206020) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 878287698908119056))) (node (node (node (lf 3020038157) (lf 13826023502) (lf 3020038157) (lf 3020038157)) (node (lf 3288719377) (lf 8265069186607118663734) (lf 3288719377) (lf 3288719377)) (node (lf 68725718605909) (lf 738667309266403340) (lf 68725718605909) (lf 68725718605909)) (lf 1007727)) (node (node (lf 117108257235077) (lf 783705503087034384) (lf 117108257235077) (lf 117108257235077)) (node (lf 136351858475160) (lf 860268902083624972) (lf 136351858475160) (lf 136351858475160)) (node (lf 8929278100447367282850) (lf 1098959680724041748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391773)) (node (node (lf 10537312397) (lf 9150539907251877609496) (lf 10537312397) (lf 10537312397)) (node (lf 1053962173196812426) (lf 1098983323445657636) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943791) (lf 990885382684442666) (lf 16040943791) (lf 16040943791)) (lf 3391835)) (node (node (lf 125355399856260) (lf 1080977167783411756) (lf 125355399856260) (lf 125355399856260)) (node (lf 64327672045651) (lf 129749620613200) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577650871) (lf 9002956974950468698186) (lf 16577650871) (lf 16577650871)) (lf 1080971122617221136))))) (node (node (node (node (node (lf 286739) (lf 878297595049787416) (lf 286739) (lf 286739)) (node (lf 56628540203047) (lf 1135023662652096556) (lf 56628540203047) (lf 56628540203047)) (node (lf 64327672045637) (lf 990907373118521426) (lf 64327672045637) (lf 64327672045637)) (node (lf 13872528070710259515448) (lf 1062970465587003472) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 702640716170477700) (lf 16107462768) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362477613) (lf 8265069192104676802624) (lf 4362477613) (lf 4362477613)) (node (lf 6510321749) (lf 765688905688498188) (lf 6510321749) (lf 6510321749)) (lf 115457138689183988937637950)) (node (node (lf 954848892909928580) (lf 954842291477250064) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 67623924949035) (lf 122604942131212) (lf 67623924949035) (lf 67623924949035)) (node (lf 7852564517) (lf 8117513229723985657876) (lf 7852564517) (lf 7852564517)) (lf 3359007)) (node (node (lf 270363) (lf 9150593950447406153752) (lf 270363) (lf 270363)) (node (lf 5436432397) (lf 91265841004582) (lf 5436432397) (lf 5436432397)) (node (lf 62129722499121) (lf 97861903990832) (lf 62129722499121) (lf 62129722499121)) (lf 3318163))) (node (node (node (lf 872488965) (lf 13087506460) (lf 872488965) (lf 872488965)) (node (lf 3825606665) (lf 7822239238048180518958) (lf 3825606665) (lf 3825606665)) (node (lf 65426781003847) (lf 81368424022024) (lf 65426781003847) (lf 65426781003847)) (lf 8389615731)) (node (node (lf 13892706439) (lf 927848738104918074) (lf 13892706439) (lf 13892706439)) (node (lf 133603213631667) (lf 8265123242996786741326) (lf 133603213631667) (lf 133603213631667)) (node (lf 139103322218709) (lf 909804095509397516) (lf 139103322218709) (lf 139103322218709)) (lf 8658067553)) (node (node (lf 7896026202252887867526) (lf 8265006115321614434320) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 16912957596) (lf 860277698713649172) (lf 16912957596) (lf 16912957596)) (node (lf 16712081639) (lf 90164517273636) (lf 16712081639) (lf 16712081639)) (lf 3424567)) (node (node (lf 1269903) (lf 7896161312436369653788) (lf 1269903) (lf 1269903)) (node (lf 7315628045) (lf 12818448432) (lf 7315628045) (lf 7315628045)) (node (lf 16846332147) (lf 1062960569982206000) (lf 16846332147) (lf 16846332147)) (lf 3506545))) (node (node (node (lf 4765048839) (lf 107215269134380) (lf 4765048839) (lf 4765048839)) (node (lf 24741897609229) (lf 136351656640566) (lf 24741897609229) (lf 24741897609229)) (node (lf 1745049) (lf 93461709930504) (lf 1745049) (lf 1745049)) (lf 68727732084845)) (node (node (lf 10738606220) (lf 1008919577168183374) (lf 10738606220) (lf 10738606220)) (node (lf 101717107859607) (lf 9298167937122211463254) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827031) (lf 8117513225325939146764) (lf 1827031) (lf 1827031)) (lf 17248952513)) (node (node (lf 1946378259) (lf 7084252369413516525592) (lf 1946378259) (lf 1946378259)) (node (lf 12953526433) (lf 990873288258060308) (lf 12953526433) (lf 12953526433)) (node (lf 16040943787) (lf 1098968476817063972) (lf 16040943787) (lf 16040943787)) (lf 3293509)) (node (node (lf 4362346513) (lf 1135002771930857516) (lf 4362346513) (lf 4362346513)) (node (lf 5436465169) (lf 14965850180) (lf 5436465169) (lf 5436465169)) (node (lf 112434676557187077582389332) (lf 1062950674377523256) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3441021))) (node (node (node (lf 11476770955) (lf 927848737299611694) (lf 11476770955) (lf 11476770955)) (node (lf 131403384971407) (lf 123159664394326) (lf 131403384971407) (lf 131403384971407)) (node (lf 9224371956933029675210) (lf 111056043720712) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249050845)) (node (node (lf 15944596496403) (lf 1080983770423492698) (lf 15944596496403) (lf 15944596496403)) (node (lf 4362543129) (lf 105014769303560) (lf 4362543129) (lf 4362543129)) (node (lf 1876163) (lf 81369229557780) (lf 1876163) (lf 1876163)) (lf 3522833)) (node (node (lf 10478164982626875818004) (lf 105563317338136) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12027664488512300269574) (lf 122606552924196) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 138554371817700) (lf 1062940778772955174) (lf 138554371817700) (lf 138554371817700)) (lf 3490127)) (node (node (lf 352291) (lf 1116992771199516716) (lf 352291) (lf 352291)) (node (lf 120410953392339) (lf 111057050402890) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147447) (lf 990907372917112900) (lf 8121147447) (lf 8121147447)) (lf 878301992559493136)))) (node (node (node (node (lf 1204357) (lf 878307490654584856) (lf 1204357) (lf 1204357)) (node (lf 1035923583015338118) (lf 1117024657037197356) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832804051) (lf 1062970465587028060) (lf 14832804051) (lf 14832804051)) (lf 1693423836756607032)) (node (node (lf 85771571798148) (lf 16643981379) (lf 85771571798148) (lf 85771571798148)) (node (lf 62126769446957) (lf 8265105220901695832128) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510321693) (lf 828739301008605196) (lf 6510321693) (lf 6510321693)) (lf 2105535)) (node (node (lf 1677910023) (lf 1134986279256424464) (lf 1677910023) (lf 1677910023)) (node (lf 16845856947) (lf 122604942295052) (lf 16845856947) (lf 16845856947)) (node (lf 1876133) (lf 747687701318516772) (lf 1876133) (lf 1876133)) (lf 3522847)) (node (node (lf 221207) (lf 7084333436405832597532) (lf 221207) (lf 221207)) (node (lf 7315628107) (lf 93464864260138) (lf 7315628107) (lf 7315628107)) (node (lf 111225898279995991998988336) (lf 101160438923312) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3473761))) (node (node (node (lf 2483134469) (lf 927848736091652124) (lf 2483134469) (lf 2483134469)) (node (lf 58827026571307) (lf 8043645202929371578414) (lf 58827026571307) (lf 58827026571307)) (node (lf 14430134423) (lf 765702099425329160) (lf 14430134423) (lf 14430134423)) (lf 8255135803)) (node (node (lf 44531361882121) (lf 1135014320964337722) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089971177395601554) (lf 8043744303011894837332) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1135030266232520916) (lf 1062926485121695756) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 8658034753)) (node (node (lf 31337759285257) (lf 7822347307946563190800) (lf 31337759285257) (lf 31337759285257)) (node (lf 516155) (lf 122605479002132) (lf 516155) (lf 516155)) (node (lf 1974501) (lf 990882084149395492) (lf 1974501) (lf 1974501)) (lf 3440955)) (node (node (lf 1564823) (lf 9150539909450900865052) (lf 1564823) (lf 1564823)) (node (lf 44535523139655) (lf 134153237332016) (lf 44535523139655) (lf 44535523139655)) (node (lf 16577880243) (lf 129749620490288) (lf 16577880243) (lf 16577880243)) (lf 3309941))) (node (node (node (lf 1677795335) (lf 119857706909740) (lf 1677795335) (lf 1677795335)) (node (lf 59926672416805) (lf 123158187999296) (lf 59926672416805) (lf 59926672416805)) (node (lf 1117015867253227672) (lf 4563795976) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 14020102025499227553884)) (node (node (lf 3422724115) (lf 1135020368882270286) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 9150593986731289870426) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450695200) (lf 6125057704176870785044) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3187075)) (node (node (lf 6107389979) (lf 10200907800) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 1098959680724262932) (lf 565315) (lf 565315)) (node (lf 1941613) (lf 828753594659766310) (lf 1941613) (lf 1941613)) (lf 3227975)) (node (node (lf 10805813393) (lf 13825065004) (lf 10805813393) (lf 10805813393)) (node (lf 7584096337) (lf 6375997508) (lf 7584096337) (lf 7584096337)) (node (lf 139104664576213) (lf 1062950674377605176) (lf 139104664576213) (lf 139104664576213)) (lf 3383707))) (node (node (node (lf 11476885643) (lf 1008901984982138926) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176664260750) (lf 138553095848026) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956382669815962) (lf 6051198665889813790732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 16980484317)) (node (node (lf 10182981044251920580612) (lf 1117015863829921888) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115288719513) (lf 6375899144) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892547) (lf 1098959680723877908) (lf 1892547) (lf 1892547)) (lf 3326229)) (node (node (lf 10537361557) (lf 136349643374616) (lf 10537361557) (lf 10537361557)) (node (lf 6107553867) (lf 90166329475108) (lf 6107553867) (lf 6107553867)) (node (lf 7584210991) (lf 93463052156970) (lf 7584210991) (lf 7584210991)) (lf 3277139)) (node (node (lf 1400995) (lf 963875879145439276) (lf 1400995) (lf 1400995)) (node (lf 8929206034056162730178) (lf 1004423676739420234) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16712130791) (lf 1099008059235991620) (lf 16712130791) (lf 16712130791)) (lf 927848735286345744)))) (node (node (node (node (lf 1204359) (lf 1008895936929988632) (lf 1204359) (lf 1204359)) (node (lf 3825524773) (lf 113261375242286) (lf 3825524773) (lf 3825524773)) (node (lf 121510330785941) (lf 1099008059235991647) (lf 121510330785941) (lf 121510330785941)) (lf 17249018101)) (node (node (lf 5301985295) (lf 963877534855512118) (lf 5301985295) (lf 5301985295)) (node (lf 7583703057) (lf 9150666030031676768320) (lf 7583703057) (lf 7583703057)) (node (lf 68725718556701) (lf 990868890009862156) (lf 68725718556701) (lf 68725718556701)) (lf 2023663)) (node (node (lf 10268893331) (lf 105562780467216) (lf 10268893331) (lf 10268893331)) (node (lf 12953542813) (lf 945832893937762316) (lf 12953542813) (lf 12953542813)) (node (lf 7449927719) (lf 8707610890496253411364) (lf 7449927719) (lf 7449927719)) (lf 3326245)) (node (node (lf 778263) (lf 136349911810076) (lf 778263) (lf 778263)) (node (lf 7315529797) (lf 105015708942384) (lf 7315529797) (lf 7315529797)) (node (lf 17248952557) (lf 5369266224) (lf 17248952557) (lf 17248952557)) (lf 3162467))) (node (node (node (lf 4630814725) (lf 1008895937198424092) (lf 4630814725) (lf 4630814725)) (node (lf 837765199679471754) (lf 7822347324439237607470) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1843415) (lf 90165322481672) (lf 1843415) (lf 1843415)) (lf 16980598971)) (node (node (lf 82209907356971112272592904) (lf 981891934036115520) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 31339772796967) (lf 9298122900026426048596) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135030266232471708) (lf 7748542315054057996300) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 17249050873)) (node (node (lf 101715094462613) (lf 7896161305839299887120) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564859) (lf 909832138022010900) (lf 1564859) (lf 1564859)) (node (lf 1925227) (lf 828752496087728164) (lf 1925227) (lf 1925227)) (lf 3408193)) (node (node (lf 8191210140627507527822) (lf 819750793317302316) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 100949364644900102929432590) (lf 97862910869554) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9224480056519836713138) (lf 1062970465587003440) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3449251))) (node (node (node (lf 1138699) (lf 131952334995500) (lf 1138699) (lf 1138699)) (node (lf 11068532859376786243596) (lf 123159127523406) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 104576584825608357357895706) (lf 129749620228104) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 139105067180253)) (node (node (lf 14161191059) (lf 1080980471888609364) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 105015306608690) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564941984) (lf 8707601874500905631764) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3326211)) (node (node (lf 14698127515) (lf 927825091356885016) (lf 14698127515) (lf 14698127515)) (node (lf 1663171) (lf 105014366699556) (lf 1663171) (lf 1663171)) (node (lf 68726792429613) (lf 1098969576328527910) (lf 68726792429613) (lf 68726792429613)) (lf 3162443)) (node (node (lf 12953329817) (lf 15033172012) (lf 12953329817) (lf 12953329817)) (node (lf 12396716473473078771728) (lf 120952655151172) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 9298276040563618513108) (lf 111056043720772) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3506559))) (node (node (node (lf 24740957888523) (lf 13087719478) (lf 24740957888523) (lf 24740957888523)) (node (lf 35737416622125) (lf 136355548954736) (lf 35737416622125) (lf 35737416622125)) (node (lf 68725987057755) (lf 6272631652368769122316) (lf 68725987057755) (lf 68725987057755)) (lf 1056879)) (node (node (lf 117108257235091) (lf 684626311150501904) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565532897432) (lf 6375997448) (lf 105565532897432) (lf 105565532897432)) (node (lf 1990851) (lf 909808493555908628) (lf 1990851) (lf 1990851)) (lf 3490073)) (node (node (lf 10805813397) (lf 8265069170114444247064) (lf 10805813397) (lf 10805813397)) (node (lf 1053962173398212802) (lf 990896932388569124) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194319) (lf 1098971775351783466) (lf 16175194319) (lf 16175194319)) (lf 3424599)) (node (node (lf 10773348923200854310916) (lf 1135012667535654956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8929206034056095482002) (lf 122609640030288) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 1062960569982255178) (lf 16577880247) (lf 16577880247)) (lf 1008895936393117712)))) (node (node (node (node (lf 1597579) (lf 1135014318682636312) (lf 1597579) (lf 1597579)) (node (lf 3825524745) (lf 123156980039726) (lf 3825524745) (lf 3825524745)) (node (lf 16443416725) (lf 1062926485121237000) (lf 16443416725) (lf 16443416725)) (lf 2105593)) (node (node (lf 13892722831) (lf 1080971125167358006) (lf 13892722831) (lf 13892722831)) (node (lf 11289920815357227327522) (lf 8043744299713359953998) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 123709890977949) (lf 7453313345080875483148) (lf 123709890977949) (lf 123709890977949)) (lf 9445859000902036996286)) (node (node (lf 14429642899) (lf 136349106503696) (lf 14429642899) (lf 14429642899)) (node (lf 12886425756) (lf 1062926485121916940) (lf 12886425756) (lf 12886425756)) (node (lf 2023655) (lf 8117333094534983532580) (lf 2023655) (lf 2023655)) (lf 3359023)) (node (node (lf 1319055) (lf 8265006121918684200988) (lf 1319055) (lf 1319055)) (node (lf 7315529741) (lf 14965833776) (lf 7315529741) (lf 7315529741)) (node (lf 7852679251) (lf 134148203774000) (lf 7852679251) (lf 7852679251)) (lf 3375473))) (node (node (node (lf 90169886736517) (lf 100066497314860) (lf 90169886736517) (lf 90169886736517)) (node (lf 8633913991695749628042) (lf 8265096203806836424750) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761433) (lf 91264028819464) (lf 1761433) (lf 1761433)) (lf 16846250171)) (node (node (lf 87970662170764) (lf 1135014321366990912) (lf 87970662170764) (lf 87970662170764)) (node (lf 93696104730989123407855638) (lf 8265123247394833252438) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778327) (lf 945832893065330700) (lf 778327) (lf 778327)) (lf 17249018097)) (node (node (lf 12416393365) (lf 9298122862643030704144) (lf 12416393365) (lf 12416393365)) (node (lf 11806208975238511067168) (lf 122605479264276) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16846266603) (lf 8707691955289546227748) (lf 16846266603) (lf 16846266603)) (lf 3522881)) (node (node (lf 6509830173) (lf 963865983540641836) (lf 6509830173) (lf 6509830173)) (node (lf 1071978770998050958) (lf 1062954527366152242) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 68727597867109) (lf 945857082321043512) (lf 68727597867109) (lf 68727597867109)) (lf 3219847))) (node (node (node (lf 5033287691) (lf 878301994572759086) (lf 5033287691) (lf 5033287691)) (node (lf 91277957943850287122137102) (lf 123159530176596) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 121510733373595) (lf 5369266184) (lf 121510733373595) (lf 121510733373595)) (lf 141304224719069)) (node (node (lf 14161240211) (lf 1008923977362178134) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 122604941836296) (lf 66524816023607) (lf 66524816023607)) (node (lf 106994141370981130044981282) (lf 7748380189865518874644) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3375377)) (node (node (lf 14698373275) (lf 1116976278525018136) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565910645915652) (lf 860288694903832612) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1135039063399416036) (lf 1062940778772856870) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3457357)) (node (node (lf 15101075617) (lf 864791188308672556) (lf 15101075617) (lf 15101075617)) (node (lf 102157552558725185994768402) (lf 129757338239044) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135041812513980628) (lf 1098989367538040900) (lf 1135041812513980628) (lf 1135041812513980628)) (lf 89619861700624))) (node (node (node (lf 3020136461) (lf 14228676692) (lf 3020136461) (lf 3020136461)) (node (lf 7583703087) (lf 8265096208204882935862) (lf 7583703087) (lf 7583703087)) (node (lf 51133398294557) (lf 738667310071709708) (lf 51133398294557) (lf 51133398294557)) (lf 1007711)) (node (node (lf 702645114753925252) (lf 9664036880) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1116998273120780440) (lf 666609717040283660) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1876069) (lf 7748542319452104507412) (lf 1876069) (lf 1876069)) (lf 3440925)) (node (node (lf 121506572181645) (lf 8043744270026546003992) (lf 121506572181645) (lf 121506572181645)) (node (lf 8634058124478159274122) (lf 1098968476817285156) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 8117477213021594533930) (lf 16040911055) (lf 16040911055)) (lf 3440987)) (node (node (lf 125355399856260) (lf 1135020364117164076) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132995624981) (lf 129757338239056) (lf 51132995624981) (lf 51132995624981)) (node (lf 9150697582724241866934) (lf 8707854105766852788298) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 1135014318145765392))))))
set_option maxRecDepth 524288 in
private def p21588 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x44c267878d0f6e1bd409989db1e06343c1618d231d7a349a786c96f1e1606044ed86f914c63c0c2498d2e8df30394221843514e629a425d86a7038a044c09986f90e821e5424684ce9e1703944b78997020606e4221843514e629a425d86a70922044c2678f0982663c1e3c68f058f6e1bd25acc22d1a311ca677e833503ae0d2c77e8f0105de276c09f8a4706623c0c5ac8cd3088e10fc2ed8a6314d21ca46994f0384ea0a245118e77123d3bd61988447089610fc5318a7314d21a9c77a8ec484df082c108852304dd3bf67808a5313b60a1c77e83011a493bf652989db050e3bf453c4f01911a042277fcef31dfb111c2258a6314e6122475a4efb806a0d7a77cc0f11def3a3c1af47198f6e1c62394c4050bd60454160842b0e521de63c987789deb17ac08a878d05821c9e3db87269ddb03a47764ef3852609ec48f8a231de30274777c1d501893bb62068eeb8b923ba61af8ee78e8e1eba670c0cf1ac1337666e8ce09dcb10740814ee380a6247a770c6ed0f5d3b7e0ae8e1e84d31a7c13481b69dbb0294050802486bf0d3c1af4edb8026139c70a4ed989de00641074d5d867217cc08d82d299bf12ec35a84ce92530a24145892887e70d641f94cdd99ba337c2068d5c99bb10142008cdc9daf122c75a4ed5867602747134ed3880a379a3bac6ad097e3b3c1ed877b0efa1f3c3e287890eea133c0c4842a9da31ab42458ec5037e1e540b387058e821c1275ac1cb1d693b3e0a7862f07b61152766c1d50285134e25d84d29d9715d42b984fc9d930ce408d82ce8c0b12ec35684cf0c0a3b1e3c687b58f6e1ed2762c4bb037e122c2674ec385da0ba44074ec18a4214d275fc38b074a32f275ec34f006a039c1af82a1018e1d0a75dcd0b1bda100c7054d698d161a443384d61869e00d40778e8f06bd0fce2da83f299c333846b484031ac13ae66cf8cef080636d21f9c0e107e53ade45e82e710393ad625d86b5099e39641a14eb386ae153427e4eb189de00641084eaf898e130c2274ead898a131c1f74eab8a4a148c34f42a183d20a82754c1cd0285394635c8e509d4f0d641f94cb3996632f41d78cc49d4b37546ef83af1bc93a8e0f6852104193a862a68073047909c619d827083ff07ac28a81fe9d3f16042be84fc9d3b1b241a547a194ee29b43d08a78871f3a741c78cad071633221c7ce9d071e0e24657438f871e3a7665d8cb90742329a74dc39d07320e1c6ed4e999d323a6c52182eb148d3a6e16e82e514a53a664b7896505be259a74bc391071a37aa3a3c7870e8d1bb63c386ec883f187420f813f0206176c74ac31d06013a4e3368e918836176a747c7490ddf1ccc37747a18d4a18ac2a884810c9e163c3e187c50f413a362b785530b1d3a2e35483409d1312ec35883d509a11ba606386e88e4339e435b869e8c43077473a46158c2a188434f40c78f7a1c82060c0c7033e03020fec1eb007a07f2743c09f017d3a1674285070a0637ba742cd450a02351a689c223043a344a6a8cd2704323542741c0e107ed0afe19882be9cab0cb472a4e818a1e39fe01d8e1486f301a41bc411f898e047c0128151036d1c7e3e7871e9cfb06840d980be99b7334c10c8cda9cf71e2c37ec7c50df91d5e3ab87609cf318cc31884fc9cef076c73ac09d0189023e6958d5304323142045c08b001a023a107c1ed041d39ce034837a9ce336bc1c58da29bef0cd436182f10695378e6fb8de31cd2375a6fbcdf7071a0e2c6614df79bee0e9465a4e6f84323522633cc5f18d60e2c6334e6d866a0d2a735c14d08ad39a61c9838b1951399e2b7827f0b213996034837c9cc718e41f5846a9cc339846f183a3198539861d083a71951397e6608e07074a378272ec50b0a82158a72dc4bb039639542688e598e7a1e463c987909caf076c0624e5583960d12184c62f029e0c22729c3370c7e39462b9869e9c9f131419b86410d3d393604e81db0179392e20680cf01e1392628d804706d5391e2bc85989c8b18dc34f4e4383060232720c6b90ce138fe33785649c7b078c017825303ed1b4e36987ad0b9538ee2fe812505a538e62cb85950d3d38de2d98641056138d620280d101e138ce28381f69c6306fc0cc84cf0e0e1f3c3c44e2f81e21c4c375c79d0dd538b608985e51c5704d430686f78dee1e4c3dc4e298aee1662713c57904e1389619881110bce0b04711c60d1c431c943e787b29c3f18d423541098a1e07ea081c109001e040a60dcc1b049e093460f4c1b9836094461c4e1d80ce021230fc6130c3e1a7a70cc3571c31386e29082c70096084270cc54d00e60dea0fcc1eb03f1385e19d826e877f13241df47538f0e1d4a3abc7cf0f3d1d2e3de87568d9f1b3c3a5475f8f4a1d7a3b7c38f1b351d36369876e8da31b443a6426b867609aa70ac1eb03fd384e06b8413020d1b8e0e284bb07a2014c26880bb0ad31e3c091c7a50dc5047e08f8123004915962b484e30ac93726090811d0049045e08c8117004935d631a815708d51b6e2ac807d07551b66285859886870cb41a145e18ade0f3c35884bd0126072426887890f1e1b6c36c877b0dc61e8c22b80b90726163a2edc5e109ca176a6a5cc8b190e094c6ba4c8b849e09341208c8a849731e4698824b1a31320e6a58d3304a2320a6decdbd1b820e346e44dbd87220e8c6de4e118072041a707c1cb0681) (ReplayFast.packedGroup 6 0x1bd45398443086e298c53480eb022604ca37ac6a9037a0b9c1a0873d0f22124466f4009801229e471986f49c971e5c3c446f5932e1bd473681df03b6075c539891f12de1244029896f132e313c62a8e9318b214147728eed184938ce0e88e6c9c63110c2498a628dab1b543864e258a1614d2707c1d71cd935460cc879a99a701ec2a886a503761b9e05c858f0dce1ea25acc57707812d560c88168948f141477547318a163b0237ace6d03b6247c073c28913b5002653c800900a3294c77f8300801329e400480e700a1140653c80e7821208044ed8501062e0d1c618808f01ce247c02980af12de31e42258447030629cc53184891a5d039e52489db018a39dc04c8a23046e2d62028c0e709fe07ec4cb8a790b8a01442218a73092234bc6938e930de91be669386f58a0a34ca095c4911ce5039e4cb800914f2039c09f843f08960bbc2238a6914e6291c2ed8a63022a17ac35381bf092239cc3c6877708560f642e28eb9080a03a62008ce481cf265c1a382d912de3c2c084888f111617145aa8cd3186203a407580e70256014c0218a63123e110c5398d27018a1a9c248835f01221d0c49481490d99171678189da8aaf15e4136450184ea0a2c1448a2314ee3b5448f434b86161cc43ca404f84560c2a004c2d9069613fc0fd8a790012276c7818051088e013a028ca790bb6298c2e28d32809f0bf44b789db02c60d1c16c80510df23b8a004c34705b2265c37a8997111e222c4b78f0b03723b8c07480eb01ce298c221843514e629a435384911ce6044c3c6878b1e0a1ddc38d87ad026a1404027867b0c5610ac1f1877113b600242ab8f0300ee095a689cf050269140632685010c9d09a619d8268925312ec71845e188ea1782137c1ed04dd1dd62f287748faf344c6a844cf8d5a133a3eac6a51d191f4e1968e5a8fa30b9471247cf9cc2397a3e2c28712511f0e25e8ece8f7f0e4c74b47bd8c6639423dbcec31d6d1ec61968e8a8f4b1b1c2cc4793897a39aa3c3c0331c651e0e1c28e6889a300d47254345865a0d1212ec33304b90dc61a9837086cb12ec268435186a20d921b5c35106d50b0619882c084bf0ccc12f42bd86620af2130c33304c107de0f181f6854707a4151429f83d20a7a3a0c32d1c1d0d061968340867f0cb419f43e186aa0f821b3c35106cd0da61a8836887bb0d541ee43e586aa0f921efc35507bd115e25e8456876b13041da4453897a114a384c7410e111cfe3a0873e8e631d04398472b8e821caa373c7410dcd06663c981988e071e4c38147678f261d9a399c7930f051b963c986e480131ccc00447178e661c5a36ec7330db91c8e39987228dab1e1c36a47a38f4a1e8a3b2c7a50ec91c763d2871c8eef1edc3bb47ad8f8a1f0a3bec7c50ef91d763e2875c8e371f1438d47978f9e1e5a36bc7cf0dad1dee3e7877a8ee71f3c3b947618f9e1d82396c7cf0e591c963e787248f3b1e743d647598f621d623b4c7bf0ed1137e3de84de8d9b1ef4366476b8f7a1daa343c7d50d0d1f363e886868f371f5c34347998fa61a1a3cbc7cd0d0d137e3cb84de8e1f1e6c26f470d8f32137a0ccc70d03311c2e38581988e131c3c0cc47078e12066236bc7070331002636b80088dab1b5400446cd8d9a0022185c32f0615116625e845888ab12f422a442b897e10aa1dbc4c1076d0f8e1aa83e29ce712ec26744cb8976132a266c4bb099939962628ede99bf072c66f4e1f898a387a731c1df1d3939560f78eb29c9307247444e3d8d6a39521bcc35706f138ee2da8e829c6f0d5c7324e278a0638f270dc1f11c6d0c261978308821307ac0844d7586ae39ca6aec3511c9135062628e629a7b0cec7134d2d894a35d2691c03d03f109b619d826c84e70cec13941fb83d607ea11bc1ef046d08ee0f7823a847307bc11c4467898a119a1bfc35706fd0dde1ab8376877b13241de43bb89920eea1e0c4c907810b4619c82d085ab0ce416a42d786720b5a1f7c35907dd0c5619b8314842307b4108420d83da0832109c1ed042508f60f7823c855707c415542af83e20aba1fbc35907ed0fc61ac83f0841707b41054433898e10ca167c339059d0b4e19c82d2856707c415942ad83e20ab2158c1f1056108fe0f7823e86f70d5c1bd437d86ae0df21fac35907e911be262846e88d713142354469898a11a2236c4c508d9135e26184d685e70bcc6ae4cd98a2639fa66ac3591d5922360f78ea089f713ec7584729867238ea2f4c1ed1c350a7653c85e9062e276c14e82fd1e061ca42ed8a630b7a34ca394cd0f0586348c2d085a31a661044696429d9492166c44682ef148e0ab414e8f031a4517a653c89970bd225bc37ac2ef1dea291a2f4c99714f2189c0dc86f5088610d45398a6909761a9c24885e90226133c3c6878b0f6e1f143bb87c30856167c32646f58252265c53c85db14c6040c07585bd19b10d2e53c8f011dfa0cd4394896f1e1a1bd466a8d3d132e07441a54d3d81d203ac531844314e6124469e8e931a823bac69a46f594f23c0477e87291e1a25bc17e83471dc61bd44cb89db00a2176c53189db1e0630c469980530816247c69786e983060302028c3f9056a3c0c6878c310586014469180cf05421ba407846f58dea03ac5314ee3999e308477185211cee3c3e0628ebd8092083a37ac1b9056a0fe4221843514e629a425d86a70922)) (q (ReplayFast.packedGroup 6 0x1e243b0807f0ab20cfc1d6816902da0eac328867d0c5218ac3138191028e052420685c90f561d2c26f86cd06e20d8c1db46f3816a29cc3798e508eff09246a646f3809e02d453983c314b6114e2bb8e32867f1a9c246855904af396c1b240e78a42083a05ac04f0d8a114c73086f314a6114c02786c5132e06f412b891f01ce01ec3bf81d912de0cfc74380530e7a1b9438180b48eff265c12b891f1d0e112c4b780531cc51bce229804f0d8a0c744cb8e87089631c2229c04f0d8a1bcc529877f08a6112c4b7477f8de60ca205acb5501691bce53c804f0d8a077c26b84710886112c21b86f314c625bc5348317093e044c4ed8a4914da156431683db0f861dfc3bd87770f8210ac33a864e8de7265c02786c503be135c238844b088610dc4b78a6314d206e408980eb0de6247c03d805302da04c673581308de706e473481330de61bf40b6807501811e8628981fa8d97055c23646a98ada0ed2350c1a7017d16260a68485017718ac22b404f81761a3434486a114ee1e8453983cf009e3a0c33386bd0b12294c4cb81cb1d660c6c1a1847513b61cec53685550f46055c2c7846d0ada15bc4468a5b144602a470b404f94ee29cc1e7868d0d4229e43658551091a37341b28e49030e06fc48f8997062e276c524828b0c5a1aa43278a230f82027470b872d009d37363c5878f0f5a1e8c327867d1d06163a3d0c0bb0d4229dc35d86c914f2294c2a882950f42247c0e383d306861cdc39d87ad0f46163c33e8e310c9d1e8653b80bb0d421a3435d86c91d863bac53b8a53052a29e43d0844b088625bc1808a6305ce124c6e647a194ee127c3d0856d1d613bae53b80bb0d1a0f147584ee38e661f22761ca53052a29e42a889970932095439b873b0f5a1e8c327867d0b1e0f4c1e2891f1d63296c719c09f07811f560e4856d0f3f38cc2c746a98c5a1f542b7822d0f3e1c7c39686a904b93a260af864108d933b607581668b270c2c1158e168b1b164c33b858c84ab06f422a40bb94ee02ec53986b1079e095453c8e830b12265c18e8a5303961c6e38e86e18e7a1e442694589837e123c1b28eb30f16294c37e8eb084ab0f3c3588551091a132c3c5878f0f5a1e8c327867d0b1102ee53b8e8304aa02ec73089968177095c48f81bb00f60f4c05d86e102461bf439d845514a60c645248e871d59115635983428177112c05d805312dd095e2258e8708aa25ba12aca771d0629e4352855104aa110c2258e3114c625bc21b845314d2294c18b8565149218b432787c90e661f0c536849f1b6d095653b8a790aa21a9474189970932112c4b781b904aa247c03d83d300a602ec37086e50f5a1e9c327867d0b1d09564cb844b12de29dc74181dd0886135c7728a6301d629dc53c85510aca33b2028c6e50e7900260048051063a294c4ed82871cc229cc0e586b506861cec3d187370e361cf4372831b1492095453b8e89123e01f41e880b904ae024c2a78ec29d13073c52989db050e3a2212ac3cf0aaa095c12a858f00fa08ac116856b123e288c76fc09d1c2d398625581d309ad1c7635a834280a3265c7308a73091e265c7308a730012014438e891e9d9f39ec0b4471d81ce06fc1e8807b1d66294c18c89db1492052c0b487010dfa048c38e878b0172095c72480930a9e29dc761ce4714453ade0a681689d3b027428040519d3a01440ea8e611d1229ca759c6b506861b8e72c836480a3265c7308a73091e00244cb8e6114e625bc028891f01ce014c0df83d100f61b8c05d86b50dc2294c37e831902d2052c5244eb18632276c524807f1d5b052c0b440519cc229cc4cb848f00a23a746978dad1d023a866cd8399192d3a764ed8275050e288c73b8a529d1701a4046405192de002433780511d16076c529830105ce34946c98d8f1d020e7c74bc39719213a360b48e7b06c93a2e0048e6114e619bc0288e89818a030404f8e8114b60f0c69540519d0629dc7238051144539862258e608f531cfc3d44e61932e3984743c443092a298a741c28b13b539ae37e86f29cd30b641738e6d14a5398e4b7899709ae110c53180eb08aa247c0dc849d14da01ec0a681690dfe1c047828123016a06540984e61801231c64b7899708aa110c0818a6301d6247c4cb807b13b6022c1448c70867f0b9c149833e88ab06e40ee84d7088610dc24e8a6314d229b40758113029a0f6c0b386ff0df61ddc3bd842b0cf61152719c5bd09a51aa60c8830a8b7b1e443d345018af2385a12fc57104bd0a763a6874480a309d44ed40098012294c53c805112de112c539848d0d5101460048a531cc216f2004c0091c6616f2004ca7900a2042416c85bd0012140414e4e5f8f5a1f3272dc64f1a271eb43c545bd932e16f453981bf14f2124435380090c4e39cc4ed878b0f5a156432746f58226344a2dec6f5089625bc2de85c5866a398a2dec997001229e409483010886176c0818a630b7a03ac2e28cee801329e40048a531cbe396a354ca790d52072c77983430e7a1e4466f4e5f9cbe00245298e6188a629cc53c86a903860b9c1a0873d0f22123466f445394f21aa40e182e706821cf439987391e0a074c7188443086e298c5348113026a014c48f84d70306127c7438a6d14b618ac1ed836f08a5397e00486f594a6265c53c86f51cb73bfc4b74e5187a2247a37ac1bd0d520b9c1a087391e0a) (q (ReplayFast.packedGroup 6 0xa8c387c7230e1d280639f834485f70aac5ad8b6314020bec5af47af883a3a0a17dcb01066e0cd417d8f41164d0bee58082fb019e2d443d78b6916fa16845414b69866e0cd45b44b51866e0cd43768b5116fa2da6190866d0cd62ddc1d08b7896a30cdc19a84d102c60c7a541c505006a0cdc19a85cb0c8a0c940b18ef894233ba42e542fb9422100c2008b2705f62df2508cb73066e0cd45088b7703060c7a508c409164e00e40be8e1294032c045ab8b6d14020e5c5bc4a0196b62e0c15b833906763d745a8825b14210aae02f8b8505562c0234ec4b5088612ca155cf49066e0ce419d833505563b8c156801b09e216ac11f8b5106422dcc5b18b2708061a5419b869d0d1e0cec19a831f030634b45bb84230ce23d645b48451150628f41168a009eff04bc6b04b97970608545824ae9801e121600d808683332e5c5c1405f9706086410a8ae88087167c20280d106aa2e0c0f2832b0e221c54389876b0dda1e741f083e31c6a03bc2e485cb0bca044c3158485029a06e4351860d1c5a1ee4021873303321b3402f84569efb2e6c10a8b82972f085410b8b968dcf15443734f5d866e0cec2a18f5c9ef7093c1248b8895cf2ba41208ae697072e0c19c833b1d453de60be808c9eb7143430d85a91eb53dde0c081068ea71d4c3864f7591fe3dce4da828113993dc60c18e129edf13ac2b34f6d89d6157a7b5c6f702653da62a08d749ecf144433485d69ecb116c1f74f63801604127b0c40d19c13d7e2d480d708323a9a79ac337066a3cd27aec067047d3d6e33685d68bc3053c31785e09283130404b8198926725041e189329eb3150471b4f57802a021a7aac03902fe3a2a7a9c70103ed3d4622d8e369e9f19bc0c183249e9b16a42eb4f4b8d461f427a4c337067203842da82b29e8f15042af4f45866e0cec79d4f43866e0cec4cb4ee181de3b842e44f4182fa0c7a17dc339066a04fc30e82fa9e7f16a479ec50d0bb938460bf8e109e77019c11b436b808a0daa79cc64502c60c8a5c2c33706720ab415584e5001e38525c1cb8506720cec19a8a431706284279ac66b06412e165c286231e693cde16d8a4a970b0cd45c28f37089a3cd279bc2db05c2259a79ac339066a002417c82e317092e0e13d8b829e670cbc31687968e4b1c9439a40518d66071c14c80509e6307bc0f6826c8b670f6c1b7847b1bf516be2d985ae8c9f18b432745e1850a1782797c07b037605a2796c6c51e57077426b4eeb8392025477584d29a271a9c6894f298132026c0124eb383be3aca638c47506de0f0c6fa45eb83920f2c63842c18bd604541604f27862e15f2792c49102d13c8e08985e508553c86284835e8e57134c78e872b0f293c7e033808c9e1b06fc0a684791d9f3b3c7394a4985ca3c321a5c14b037e2924316834a9e3b0b9408885e705813c6e78d8c8f049e31ea78dc25304a2349278ccca3049a34fa302c5c10c0906260c4842a9e2f04942194f158c56095a789c1c502693c462f286089e1b044478640df871e1efc6ed83a51bfd036e06f80db036d3c3635687cb838a1f2a4a1c00b002a023249acf0d12860f0c49a4f0d87a20f1c5554f0b866e05540db4f07893e135a781c0a716b13c062c180a907813b9e77385c69dff091c5ab4efd80ce150c11d40c3847601ac03380c28e3b072c38e4ef5851201e463c42098ad202e207ec0a5041209c207bc0f701fa0092385c70b01713bce2a5823c9ddb18ac3274e1b8d22386c1694eeb876a1d943c74ee381aa0aaa689ce731a26193212bc6a704ad11a61ac835708d13b0e38181669d671b2426b4eb18d121a3423681a7077d3a1e78287069d0704fc0814e7183221932735c1a708d9276e0e989da9cd3344c7394e63834e0312730c1cb1d65396e7388d969ca303ac0b24e318efa1e2a6e6c34302d21c0c39e4c71812a02e2380c70106bd2d563b9878909a5047e041811e82a305440a980248e17048c38547638efa1d8a53ccc9719220e246494a77871a3672539c5f50d3d29b61b78571076916be2d7869e94d329a41d183911b2929a66cd838d1b49298e366871103ed296e36b8a538f121332524c4910d4e0d92511c14b0c5a0c2a4edc6c509ad265e2a1823892df072c35a84d2923f03e407a8024911f060c726488b8d7639823e5c4d31e0e04d23a5c48f00fe3a322bec26b04e215f411e47058dfa1e2c26647018e2e1d22379c1ad028519ce317836f08ad18a66e482d48c4f190423743b782360b4a1d6c039010d01461a1805101710d8e04d80c483e715443528499029a18ac1b7864f1dc6115a0c8c7050f95051e0ee80b5813e0312004c6f3028e02d45398009132e0c7452989db009f1ad40e582870e350026379804f028e1ae400480b514e606fc247819114a61ad4759836504421e5439f8740832302d4539848f037e1bcc02781470d72002418c89db149201fc0a581690df61c0437e872d02461e2c1b28673061608ac120822d144615e470b8091013a02e448f4149829e115a0a3c0b514e6051c5298a79091a3ad414389da828f29e43798147016a29cc0a489db091a3c0c6d64149862e292431689db03a202d453981830292247c0e4833e829329244ed8e4d0186288c04c8275045a08dc6b841479116223c05a8a7314f21bcc4cb804f0d8e00244ed81f503e61a9c0df849106ca1e2c3d6875d0dfa) (ReplayFast.packedGroup 6 0xa2449c4c2f848a30ba63bc251048a31da392c6af03861c9268ecd49048a34727dec1c316613ece7d98f931f770a2448e4fb982be055c1934fb59f6a24727dbca5104ee28827dac27914413ece1458f929f4b17a40db4fa38d5a07142694f5780163d5a7c9cf9313b13e7e1e18f869f273e947c9868d1f0a3eba7c9cf931f4a3d3c7bb809d0a623e8c7778f9e9f630a544e64fa59f4a0d1c7bd8faf852e23fa7d6c17d01153eae0b88084890b00e42424fa982221f2a13fc27f13693dee27184e11ef53e9e16382109f4b3d3c2988f771de20c0278ec06502e20232392cf1d0e4a0d027d1cf8305da34fc2c38d3a9f430c4411e4f939f262762598c34116621ce27c3c1c31f0d3e7e14a89549f3b0a544ef4f9b8302040a7ccc06704d53e5e78484d29f273a047c94f95852e24327c9c29504fe0a5c4e689b51c9a23fa7c8c31d01153e3e0e58f869f1b07440454f8b82fa040a05ec1ad01793dee73b8f7a9f13337c72c87409f0f1ad437087409f0b076c7364f83852a27d27c0ce6d02f2022a725c62f1c953df64da828511fd3dee05a8584890b05f424280fe96ab2d544e94f77936a0a0c4e64f6f8306022a7aec5e70c193d4e06886cc9e9f0a5c14a89029e933b1c2694f39813a09aa79bc09d1e6b073c0624e039bde380c1c68ccc9e4b044c3e542a38b42033c151472389c613843914f23839e02f25cbc0cf172d3c5e14989f28f671ecc304472384ca083c00a823a86ab0d543914a27805e289a569c6a315a53c5623b8f149dd70f2c7754f0d837e3c92709c51d1c2520560df8814841307241044a83866e2a0a4a0c333128129b604b8a6c8ce7053c33944cf8976133a783c6ad0fa13ba63638e6c9dc7074c78347418d6a1d02696c4c51a59211613d827510893a4e0f881ef06420ca40aa83149d0700f47bb4e498a3a147c34f42bf8bce0afa722c06700c6385a71dc15708d538be34b86930b6e3b2a716c1a5033a0612709c53d0a1613f26e6c1cf013606da66ac5af05613056264809f036d205623c8e729027204c40a84fc982312ec25f8ac488ff0f6c23f8d06980b153403984a506f92f062bd84fc84130a1404983d5041239223e9c6b50fa52efe2d585d6977b019c11e4bbb8d1a1a4c33842f58d860bd22c9c145034e164a5dac1bf02cd2ebe0de8eac973f1ab47884b978b420a825aac6ad038a2d5479147998f323c425cac6ad1e192e4e79b8a44971705f41d64b858e860d7a5bec23d1c2d2de601c817d01fd2dde27884e50acd2dce033823a96db0e045fd4b5b82fe130c262841d09612c2615783148e47034c2d18722882b10545844b418a8608f21f8c41707e11bc609f8b40826b1bc409a4b4d849a2e7a2dec5bd0b1d1e663da879896933b1c30644278b96058c2134b458b42172a5a0c41d1d5d2cee1768e2c8da7060c25844b38da61d12214c4e11edd0dfe26284c900e615341bf44278c8a12ca1d9c429084e0ecc1d88d50966f19dc1b24b318f6a1832595c5151cfd144e26384c50a252c8e1b285918b7a164258cc4f10acd0fc626384c507e12c262d48cd487e3035c1f8451386b238ea0fec51303f92bf626284c915cf15041bb4ad78986131433784ae94f31a9c3284a6994d229e217ac1d705ea39b2569c4bb091217042678ec70c112a0e35c8e448d43066c35042fb8a420bea53dc2471891289e7178e2693c319bc38a47878c6a119a38ac5430acd1c462a185628ddb17e427e45d18a820dea2e4c54d06f914e60a0813b036d14662578157096d145e0ab846e85f70b0c10842b785860aba155c5fd1e2d066601c810701e3006c046404385f6066417d8b9705f6289c4f083f90556010c15b832b01e22ef41ca8bb481e33cd47a28509006e2e0c19d80f1172a2ebc120825b1369137e1a08a830c1103c60678f4517061684078821915ce07da195c337066a3d3a15bca7b166e0e0459d40439e8a0b642848037069e0fe45c181e5065617440218b3115a62cac5a48b4d049214e42d081f70e221c4c26f879d0a32145c2e585c90c8e19243cb87b30c19010e2e88f4505b2142401b83f900860adc5ca8b7318290ade2848037056e3d4c7a28b6d17250ade7a28509006e2e0c15b8f7b03ed0ade06787110e2a1c4c06386ed0f3a13445a282b68087142401b8b8303ca2b5c5c58bbf178209243c3804317760e842078bbc8ba30cdc19c83350642174417c4a279efa0bea4f0c2fb1efa0bec5c189e115fa289c10b8b08944f289c204840d16322c8c580c66d1601289e5c183390676289c5224b2d8c3a3a4a4f0c9e1165a102420383fb169a2ddc5a04b2d93c22cb4201840d16b630446028b778a1a16a430d85dc96b710345c1821516b62eba596cb83042a2cb2511c1bd1b9927864f08f45144503c619b83350e2a1c4c376879d01e23ce42e54a2386760cd45258a1913a209dc5c442b78b420a8415185cb0b920adc15d8a230c9218343da872e968b168406787110e2a1c4c06386ed0f3a0a8415184d101de172c2e482b705760c140dc84990d4605a430687b50dfd29ee2a0850b0ace19bc5a28b3a93c32e0c19d89e1144f080c50c49e1866e0ce419d8a7b144e08b44f04b7384923d4a5b6c24117592d463358b5096d3142401b81f696b70cdc19a81830cda0c8a5a2c39516892d462888b278a82159a580c61d0bb52a0e39f87ba8e47)))) (q (q (ReplayFast.packedGroup 6 0x3b424e7c80f05ca224a4e4cf730bca2d224a2c28b04c1243e0c385790a391ece73d89448f330a2c7df4261a00a14cc130466998860a061118d1484c30a0422382608c1f38847ae44598cd2159a130c26108960a02130c2610c1e273413d89b484c3002414081d70d1a39b4130831d1fba0c5c80289d105de0b642bb860f0ad611644ee84891c4511664fd89e3141a27a426085e70d461eca130c281200a27440eb868d1cda183c2bb856b13160bbc16c89d7136a273c4e484bb0d5a3b140df8333012e080c2f3878d0f122b4c393871f0f2e400c15e8261060e272a140c94f00121164221845905020b6417585c513990a0622c82810f321ba480247998c1e3dd422c8281200a1e64374c6e91e591e66140831d0c1e243c3cc82809c471a8c4da89cf1396272419984c10c5a179c72f864c8f331a8c18e8fdd062e183c2b58e2f065e18b471184bf0f31388e3078459086e388a2c2c4ed09e21612140c45908860a024f6c4c10ce618bc7fb495783723ec41a042819316255c7ef89ed08b2401414081b91fa23cb4238849d139a1abc1a089d50e7a0534761428183723f443078281139a1abc1a087390e7a3c143818133031e12540b349ed92ae0ca2140c9ed137a0a044834fb18e721cf478287031f6938be480827d1371255e4ab844308b1388e484827d137d255e22c860f200a262c7e885c505b206e47e98f2d08e210dc060807502d61bfc78281330226274a22ccff31f6211644ae895f12b625542bb895707863f3a22cc0091c46275a184c36f029e18bc184845907b20a6c7174fc39cfe0302711cfb11fe627344ec8fc30aee183c71149eb878627aa090c2d305a204841074fb1929e3ec40045001835a03127d8cfb113ad0fa61f482aa9f6340047d8868d200f0bf47c24fb19fe63ec480389d88f3317943cc50078aee3f627ffc6930d2e0a9c7ff82d6824b113c2ba85730d2e049416b89c305553ec634690011f0a1ab40ed82d90c1e061c34b90050ae615d47d889d3024a0aac4e18f0f05ad40167f989d8a0070c644ee50018c1e3f4a1aac1e906a93ffe0d283149faf03ac7eb4fdd9fba277207fc03901fd3ff629e85609ff7151c5b94ec79d8e182a7dacfb502653fe631687c10c993fde3be87cc9feb0514237451d8a3a14d27f9c60f19113fc629e8562978315fc5e049f39f8627ca7f7c6a30b8218227f6c013003e02327f5c3eb1c753f3e7ef8f8e938707c41ac85b509f92156429885509f9183e4e185790c1e3bc43e249c38af2183c3e2862113853ec62f281c51692134a7c3c1c51ee63f3c3c649c38af2183c2c189c312ba27f450483c31f0d3c260e280eb1e123b127c3c9f305ce3e1a4e1c60f1f6119d60f781ed1e71183e73b89c28c17183c33a860a9f5f179430649c38af23ebc4e14f959f2a283a519ca331469352613a8fea9a3b352468e4a6d8d4e29b23d8c62d0b821932055c0ab036d1b8e24686e30f6129b624684ca922b0a2413a891493ef01ac11d49c7938e09d41438a34938f271c13d89f68ec719cc3b18a6c9a93093c6a44a33946617045154feb850e28aa6c1cfeb001135266c182411a913fae2e08a189fd3002c00a81cf01193f9e13a828714613f9617587b09cd339a43274963850e09d44b14fe3850e09d45194fe18d4e1f2a7efc9cd05d6253a7eec5c113a13f6e13d89c09c4709ec7114fd98786273a0c3c52f030d29e6351848d038a29e2711c9bb07862702624c2411891322e35185c11c45194603f80eb0ca131de6458c769afb096c6be46cb894a1b2a7ebcf6b0c1119462ac8499032305ac0c886509ee71ab426947b39e661eca524c00914922722489cf090999240e7b98903050e09d44894903920609ec47e4f7385123dca5dac12505ad1c163828bb492230a2413a891094f339a453c4fd591ee09f44a64fd391fe09f44da490f921e09f44e34f999f3215f27e8c98b01d627427e7c7b51eb939ee1458f949a3739ec7394c89851609fa4a2c289128931ee68d8c7b0482322268dc24d0486346a7e6c27514413f2e16f8f5c9f93039421142bf82220afa0c3c50b030d3f0e1768f869f7711b4233815b1d4d1cae35681c50e553a362478e8c9ef712742364f779f6e3d3e7bb89d89d0f179c172860c9c47124c3284a07891a281a640c09f1ddd1c8e74381328ad3049416a40b78ad202da160ce230581061e6408187049e090410a82230e453116143828b14a11c8e62487231889061e0c38f4f03b63dea0c3cfb113b105ae0b5818702d93ed60c781669efb110c2ed4f4f93863c5e1458fae93873eec4ec490b9f6a3df4485827d13851f163e28f4f1e2e242a7d9ca59123a0f2c5384f93848a346a69ac183065132067d98f931902143c60d82271a6923ee17688fa9a6b3c6c69f4c819f661a346408e6d1f0a3e32640cfb31f26143c2988c810f8a3edc04e80c503aa34d41458fc29a6b34fc69a83971a753f1e01c8f1c9f870a1c4b9c2ed12e530b602582108437089c10d8c2c99030a1c1458a9698ef31dc6404fab8ab23c526a2c0651f5531f66a2825118f93ed61458fb498ff35241288c7e9f673e4c7e18fb29f8b12447c44fc38a62138c2708fc30b0a027c06281db1f6f0a2c7db4fc3813a39dc06281d506013e9e0af83148c3b18741804d2180963e9a640cd21048632027e0c28b1f753e660508f989f7f) (ReplayFast.packedGroup 6 0x142674c54906ed16f60e585bc81e71a4c344859881db03cc00180ec99cb142c275853f0c2a14d2591c6b1037e2c8a671c40d0e011dd62398774849731dc125441782fe105a668c6351ef50afe17282be941b18e450646cb8c6a1b2a2b4c5fd0ad10ece26083b28fab0f343ea497d85ce0ba44be4cc39bc632266448397073e0e146534c7f8b060d5c63f874a96d30e541c18d948497092c5b48d4b048e326265dc54506ed3226644838707323772644ccaf070232ea63fc01d1d3d31b669587011b2d31ae285856281e30e2465a40e981e203a475c4c69873a0e8c6cb4c6598ca33bc2038ce498cb102c2048d9e930f0ba44c34c619f76174400d8ea71cc9148e291820c8b17162c40644cd8d6213324abc0eb12ad2da612582491a95244e0df80eb12251ea66b38e6f18d5162e3d4858a93f3281450183c913f11c065b48509006e1c0262bc0d10a0a10046b04c4999e233d42008cf298730ba417189de9857089461d4c2981a2100c6b04c2798ce0e041cb8c68983f0e046b24b9f813a3c3a37cc02d148d1b5637c85070a12367a0f2c1e5081a100c6e841e59b8a10146df4047808e079403086d492c325846138c29080230aa4b0c961081a100c636496198ca101463044178072105c4b040f19d7210142068d98801f003c0784b958b3e172a598cc57186209246234a7b9a9e313410c8d2494f336bc1248d7080cb0194046457b8af638dc4a34a3d983e29ec61c469b84ca1a6a51dc035081a291a50ac5b5142928e663f824f1986093463f4a379a56094c64a4a3598ee0982450c385072e3652432cd6f0492349a430c8a110c11e7e358879e90c3219443049cf80220074046479f879e15543cf481d8dc220724a5cd07080233ea406c6b306891b8640682eb139d0af62f382bc81d303a467445bd8dc238f2266c5bd09991c6e0e586b50e35162e359858a88ab1acc2c587a908a9228643281c3037a252a40ec8a1103928ce3568f49173d28c625086708f7f072451844898b821224689438f871e037c3df83a707463772518c07b1d1928b61b78cb49457125c676412b8d4604aa512c5510c9d27b623d89ec944307247b94a1b8f5a192a371c1cb0d6a1b8a05bc0b706c9272635689c8942b03841fa49e98336135a0b5c70302d5267e008801d010d20364e782df1019228645e82dd114126562488e68932314442af498f882211aa4b0c0d70201251e04f83bc928b1abc598490f8d5e3ef2432c1cb037e07144a340bd833a02f2431c19d200121864b881b9133d1d2e2a2837a80c7019403181b68187030c71741259f22159a061c125089625140614737989230e2061c12501863bc47e682608d37151c11d4651843a345c1228d0c8187061c09280c11cfe09840ea85790ae6030c349869b0d321a5c6408e3904ea287c13082751a3a0f0c50b460b80de06da1b6c275145904961308125121e0c2613a89608487066c73141918a8a35d20b6c8b9078622c2092c26104ea27a40048e2f03221a347c281db0ae6243c1308187024a3cb40618471165a090c18e83190c1612743378fc318ee01d47f6898d1432216c0dc8577030e03ac0b686fb142e2874509872d0ef60c22121ce2f03220494796890f0ae615d42bb8261030e1a4c221856703b6030c7e18c77030612d42b383271f723f0c18a8c771386338a0c8c009032238bc48782430ca226341b68a1e8ca3285412181870ca20bac2bb86931f123e7c23a88651322219c51c8a0d1d95194650a857705d63e247cf8487146d0db62558f2c8487098450a824306da287c305c4a71e590db635782eb03720d0439e870306da3cb4238849d12ae03ac51e807f1d6d0db617586af1c4228fa121c2eb091e3e220c8c90f04c23f8c48789c70ae6061c2b381910aee38bc48782610d1a1a8c1b6824303860bac7f287390e6e1ed43d6860b08861a4c4ca886f10e215647658a0d14821204776460b921e360c3054243945228c44c781dd1e5a156477180c306ee28bc1b78d810486060c65d436d8322243c130836d0ca207142bb8261030e1a4c43088631452263c76583c30ab2283478a8a2e86db0db4328c2eb091a3e221b6ca330ab229e20c8c90f04c2064450f89c70886352435185c10ca106464878577032228ec51a82eb1f3d064635681b90aee09840c38693092239cc3c587950eba1eb439f874b1fca28bc430886314523b2c1e1855900fe0eac0c88d1b06da0fac7fa4191946a28cc51580eb092e0642489c48b122524a625d8e4b10290cfe1e1833e824b098413a812488f311e40a689288e9712443568b9504a23bb2092c90f143e049418e890f131a243c644874b024927a64878c8914411d2e35681c504c20c645108577142e284c0a583c30e950fa6668824519ad04964878a1f1c5e1a347c282fd121e322471783e91442076c1308187024a28940e285750aee15cc349885b10ba285c4c684fd141a28741e18faa824b15d4787812487d31a347178f851912243c51082fd0d1a3e1416c8a1f144a06e44f48a190d5a061c248885b10ba39cc765878d0f6a0fa47d78a1a9c5f243c7174d1b8922346c7864e2f922209824f4c6ad13d1388e2a382389913243c6444e2181d612544ab4d159ed6183263ac24f049a31d2671cd7508dd310e78d8f189693093c1208ce293d33c240c789e8941b128c7f549e981d6)) (q (ReplayFast.packedGroup 6 0x12545998b0d02fa26c2099c51d097a12ec25f8131157e237400083570232111c2228981158a04cc0cd819f1a822f041e0413385da12fc25d832b016a014c49d41318896112422180011d66147408c8b25097a12fc09886c50d7604cc0b281d315822b245658373092615442af8c0e83a712fc2e08985053a2a42099c683031a12fc55a8a8909b225e2098c44b0892110c0008eb30d06063433c84bf1e5604c455a8a8912f224dc175860d06561eec0598a008263000426b81d31e56112c2248b25097e0594099893d1366125409841339d6612fc4b584bf02660bac526451d80021a0c260818d097e12ec5508eb3150a0d44551844b12ea1366175894486a312fc25d84c108922a8214ec2eb02650a362008bd682cb10342058bd682671a0c0c681970cf23452000c133164a12fc25d8587000a0004229853306a20a7424d844712762b144c0828d02c90a7625f84bb156224dc55a844b053a25e21a8c533000a114c25f84bb14ce11c425f844b093a127c28e81310b82261414ec05302cb0bb41954131832606340cb84bf1366260c075807b02ca014c0984005898212fc25d8aa1169e112424e8a991546170455240018b0e116c0008bd3072e39746044001964a161c780811908ba04cc25e84b9097e167c14e80010eaa1d4436e874d16f60f941fc8401080a000c00280c915b22bbc5998b9d00aa04a41a8852b1c921354227435195de14d41a88623170e087c5e143518a6a083c2268f62853b2f142e18af28003130425f835106ce13640008045053a2bba2e1c02d0b77141414e4587826612f425f8a648a3b24fc2e0893c826704cc22fc4bd097610dc53543d780e20df2195c683031a065c33c8e2a840f1a5c2194133886e10d4592820708b604cc206840116860cac1cc8b16865705fc21f8ee48267081c1cb839902662b441958adc826704641ab81330976234c103839708be116c25c83d709fe30221ebc3570266081c5928399072e11741eb8b1f0a3a060c25b451d88b634b4282829d087e00b401a8ee515c10f5e5928b7b0ed61eac2cf81190976234c1eb8505097238e42af86450cc6171c72486011c49117e59281190266081c22e845b06ae130425c84bb06f635d400e839707322c7c5688b1707ae100471c855f0942127454d4207886e081a118c01100420402103c45b040e08c4103845b02660d5c21e8119164a130425e84bf17a62f142cf8aef008a0d9c3a8874d07ca034c5d881f107ae10cc0d6851d078108c609983570232130425d8d75118e2aa41e9893107ae02f421942078b0e11740998119164a10fc21e86d308be117422d83570cf212fc25d82ab1e022d640d684330bea17e472a84fd03c207c447787db102e21bc44d83150b8616ec3e88b8f178a22ac1038d5d04621d4a369c11915b20d5c26084b9097635d44638b0d07ae1b4a2c3c45b086e10d42c346d3873e38e45ee4587887a130425d8a9b0cf22af421f897b05563c0453f8a3f04061f42099c5490a8215142c3845b06e604cc21b84c1097610d454d41338da60e7c2388437087a2c9426084b9032606340cb867909762aac2e08aad1a5a269421f897701d6394437f8f050f6a04cc74382eb14fa2a1c19c85fd0d7a1a7a376c6b90b311b4e5928c0917ba141414e802d15f1161e2a08587086a2f745928437097a12ec55c84b10732103458f817f1695161e21b8397073e2c3421a86d286e3150427e4061898212f4030853b06e113fe2b185670aee1ae431a869f07af17d4376411989c62c9426084bb09fe2fcc2858bdd073e0e145868bcb00d23d446ba8e3717a6117c08c876d0ed230342c383d6973b02cc5ce4c0d815a3dba5f9c4ff0a162f741cd8bd697c300e47454b7f872e303a5a7c4c1097e12ec2218aa0853f168414f44ff89fe2c9214ec401053913fe27f840708020e5c1cc838116fd13fe27f8399072a0e5c1c08b4f16fe0a761af829d16f52dfe271850b181e2c7c5f88f5118112dee25e84bf0b3e0f725a7c0370a16143c5bd41198b3e2b6427484e7097a12fc1f283dd019203441fc8b33007205fc01280870202046409e8c148b0f161c5ce4b259cf62d3c25e84bf17c200d41cc8395072e0e045928c13182e2fcc2a08f51181a034420183df0e9a1d141af850919b22dfa746c04506cd39ee73d8be09d1705f47454e7b87320e541c08b2518263d545f94e6f87aa0f3452b4e69867217cc34f4e658382014c59d45c980e61722731c52d0a4e13f272fc6c50aee135c36cc19f0781061e0c386d89c9713cc27385669c5f0c4c7794dc58af234f46e2826c855b16bc1564ddd9122377443f4e219f4a34f26f1c0150142084469e4ddd8b8200222d8c5b10b5a1a7a6e8c5f50d3e16c42194dc5814208f24f0c5790b8a130c36383350a5214bc75985990cde27841368e17014a0844164869f1b7f14fc2b34d838a4208426c0c54f1c8d35c62d385a50d3d17be28a85de868718dc18a428d80a6111c4c041c7838e0a341a1425f812e097a2f6c5ef0bda13f26b3c56d079a163a6b2c1dd0d9239b26a5c2991019345e3618f848a6314ac2984d0d8d623432298c5311cf1344e35b86709a1b07241ea84d29a0f19bc0c24cf58d8e15dc04f86d90b322c9c1df427383da09ca679c11b028533c66cb8dad0812339a677cc651b3636e42068cea99db13847b64051879a) (q (ReplayFast.packedGroup 6 0x130425d84bf154210f425f84bb098200145508207134a14740008683031a065c33c8aab02ba2a6c11885b90b5610fc4bb829d1fad057600284c1097612fc21a8aa082b705740ad4231897e12ec2608aa1086a10f42ee4207898212ec00284bd154e08c42528aad094611c428e84bf154200042dc86830cfe19e421e843f0bae2aac5df897709e2169c2d485171aea081c32587c70f6a182414ec2d905ca1ca453e4207873e081a118c001000a130425e84bb154e08c40ab851d1192231c2c3829d09d619ac4c88e630bb10a76099837108d9081e1cb8b0c82331afc35c85d6800b000400286190232081c20d85870a2219742ec42078002001430c8119040e1ae42bf42078002001430c82070cbe3a42103c207000a000475885870a2219747a34207897a12ec5358207000a1aec3008f7d0001081e0028207097a12fc25d8abf0d822b02103c437000a000425e84bb0c322b3a08cc0050d1a1a2c00085b90b5616a4103829d0d821b2408c868b0d0612f40c68679097e2a3456084df097e12f454682d909b20b7c1db8a80853b12ec10384bd000a1a2c34680010b5212fc08c8abe840f0014344868d000216a4103846b034e0f02103c0050002197c30c8e90823304641e040058002081c20d858b000a12ec52f4207897a162c25d82070646001421a8ab8840f0a741918207034e0ee42318691085a11aa103c2070d260f02103c5870972000419182070a56162c00284bb06e20dd446942078b5211ac0d281a9040e35c21bac32307ce11ac0d2820707810c8e2c58005000212fc25d88df11ba2ac41918ac70b9e17545e083c1097612fc2c58005156200041918ac7097a2afc1ba8635034e263a191c58b06ea0c8c25d84bf15860f4c49d8645097a2afc000894706e626442c3432386ea00142c584bb097e2ac425e8abf00020c8c4d888df11ba1434506815707da191429385d887db04cc27e837308d90c8e3228163064e12ec25f80010b1612f455f86450aee058c191850d06ea237446f8e891c9e0dcc2f685d886eb00042c58005097612fc55884bd157e1284251837513622b1c23885b90cfe064c33c864d0f921c0c797845312750c8e25f84bb097a2afc25c85a51ae2393c19a832286eb162c25f84bb000a2ac425e8abf09422b1c000847111ba237c2dc867f0cf22b0c2a883d30c9624ec3e3809f0f6a0fb41b98375182217342e985ed17823d1c27f43758d0619e425f84bb0c0e0dd416c8f85151d162e000858b083610dc2c58471000a00042dc86830cfe12f433c84bf155e127455b85c31566154432587c7089611243da8979156a0bb430445c3800215dc28684bf000a10dc25e8aaf0b16127425c85c70b4e16a42d28d71035211bc22485c309fd171e28684490bad170e0008b190bad162e21b8f2b000a162c25f8443126d162e00284bf07a6110c72f8ab289b312f425f8a8d05d625fa22fc2df0f8e1ed47f742318b4e16a471d40058462001430083f90bb60002118c0010cda19ac2c34005800a08c425f84bb14cd08c60028231000110be7388f2e8463112c25e84bf08922b044c18ee3136612540758231093a135c5a3819b1ebe387a118c4bf1366260c2dc867f0326063433c84971595001622f8437085e1364231842d09b210bc23183bb06e60d5c2fc85f1036612e40008d71013e0fe425d843f0a3a175c27e8d2d0fee205c41b8231133e001228ec50d0001118e0d981ad09721a7c21984630775136634b842f035a10cc00085a906b20ee404f84370aee12ec28e84d8885f10f42c5845f0a560fe400083bd078210bc27484f90bb910be000842f040e16a422d83710b0d10be31a8001034a10bc336846a8b170fe4000843d0bb5161e2c3858a89ff12e42c384ff0d3e11742c5cb7f17ad13fe56c839715b90fb61df83ed0a3a15dc7fe84fe892f125c7388a2a8b0f0e541cd8bdc8aff14342eb452b8afe0f021b8c3570a220dc228ec0010a220fb427fcbf107022f721bac685031a0ba41ba43ed870a0e5c5e5415b82b600921bac2950b150016075807b15fd000625e84bb000a000453541d387760ef434b8119835a10ca000c00103a604641dd83bd0d26069c237411983a600041dd800103a6251c1ac8005023212ec2bb837507da13665e088eb07a61fda1bac4bf09762b0c25f84bb128e0f4c49d432b8c6a11ba14ec3bb077a1a4c735428d82be189a0e9c0050976130452b4005886e12f425f800514c9059635d81d2800b0004002816517960e545f6416587020e0c5eb40058896110c21b8001164a001424e828d02ca000408c8bcb070a0eec5ee85771ff90a365928005000212fc1dd89470aee24dc1e98ab283a712744f48cd082cb0e542008399070210345f68b111672105c5f541338c7218f427e41318aee0efa000c131086e04c40008119164a12e40b2839507360e745868ad917ba15047ac81d300d217447ac854115b20d5c25c84bb17a60ff40998be108450596000813106ae04645928bd7072e0e646078b1b0a823d646ba828d086a0592146cf590a82000456d8131023212e460381d3885a118c71c856282cb2b6c25c84bb080204ce46984fe826300041ab8119164a12f425f84bb0a3a04c455f88dd06e60dd40998ab102ca074c1468b4717ae301c1cb839901ae303c58d8039004a3c0c2b141d3897612fc5588395073a) (ReplayFast.packedGroup 6 0x8f40b082110a02067c0da81ad1cda0b2413443a986ae0d643c3436586de220a08ac1150af214aa08ac89b11621fa41ab8359078e0454452828d116e0dbc3df86e506ae32d20b2c9db010d045608a88b90fd2226c45883c706ca059445f436586ca045445c87e9113622c4295801f00260d5c31689db105a021c0dd807b09321d5c65c86fb06de1cb42c98469116d0d9608a88b90fd2226c458852b075222fc477836487531fa41e3816486cb11c4197889b11620254260835706b218b41b2882d02961d5c37d872d0ef61b5c339810b116e164c2378691086622d4089880e86cb18b423886c5113622c41e38095093e12a445b88b306de19cc3c0877b0ebe1d943e083b50cee36041d441158fd2226c45883c709ee139c1ab835903921b7c23886db116e0a3445283ab022a22fc353862d06ca1e2c37e87ad0c0a0ec434088bd0eae20b425188b30bae1704325838b1ba91d5e03d8eac8d0314cc29546058dbe11c43f4889b11620f1c0e48115117e1a9c1b2878906b20d5c36d88b7051a229429584c11e661d5c2f8c3590bce179444982ab116904561ac83570db622dc14688a5065e131436f84710fd2072444d88b1078e14ac04a84c106761ae46968635105a1a7c0a58115117a1ab40028846822b39a42f88893116a045452d43ab8dbe11c43f481c9113622c41e38095075619dc1da876114a50eae3f4889b11620f1c36f8471012a07243ad87670756153c36d88b70a560d943c4878b0ec21bf41da86810c0a22fc3c9c6b91c8d18161ac8357051a22942388ead105a128c45985330c0a22f23b3c89b11621fa404a83c703921b7c238875b0db622dc1ab835900ea01ec41686cb0946145c45f88b30c4a1a9c1b2878b0f5a0ea42a78cc287530d5c1ac83a90c961d762008df28eb71d6c3af87610f1e2cdc1da46db913622c41b786df08e21fa40e483c70a5602543b383650f121e2c3b0877b0eba0ed433988470db619f445288bf0f260c6c41647678d5a1d5e29988bc8dbf1fa4295801f0026022444d88b1078e0d5c36f88b708ea0dbc65c86e580fa211a36fc35706b20a340ab846908ce229441681a70c6a140445f822b06951aa60be84228a5722ec3f4852b0522211a0b2c7e9003e004c1ab888b02ca20b404388b700f628b2295c7d5113622c445d856d0fd20f341ab88d30dbe23bc35487a70b1e154445f8d950dca12ac29546e58fd2007c009882d010e01ec64846a9879a0254372876701721aa403d836f11ba20b236fc3cd012a1b7c3ab80b911df0704407c44b101d237645b849f893e055a3abc3cd012a0e341d286a90eae359a36fc56d0dbe1b943b087a70d520e2c2c748d38d5622ae22488bc8fab1fa444d88b111760f341ab88b90d621f542a78e5a9137160c1ab80a9077d21be2028cfa906f15dc1dd415782ae11a240bc49308f623a23edc357071d1efe00f801301111ece17885f305a606746fb476f83ae1b1c3b4c2ef1cd9198e33186570d3d1d560ed8df687eb16c41fa47538cb210a2247c2ef1d9100160a5848f00fe00123a8cde51a0a100c702474d88ea123c24389a884af12440df82568e53152c189823e8e1314f429f869e8dcf1b9c7bb46ff82220b9478940ab80c602aa373c7c5018617d2149c9cd052623fa369c7b31f291b263458e6c8d8324ac143890c8d0b14f42a18ede8d070e5c1c28d428cff38bc1a4869e8cf329c41e8891c8c7b34ec1278dce8bdf19b42f746278d160b5a303c5430c0d18661e38a868c17027c04c837a8c0f2d0411c806b04e117d604e82708263027c09845ed8a42174a2eac2e31485174e08d8c2c8b9f3bdc07645cd8bfa2ed222ec54908ba0df22e3c45d19d1170e1088ea30092385a2d3c45b07e9169619b83351e8116462638a7288af1a94373418b86de18bc0a7867308ae1e040c587650769162e2cf80d11dc10cc619881110e11161e5c18ae3043a2d5a028c09500a1160623a836f08af0d9471884568a570e2c3b7427984f2024c05c451d87a21efa27fcced1c49137e3528a2489b31b1c7c244b9813a3ce470b81b70b0230b211bc23700d6182a252c2170432313224dcc2b1a9d125e142856f0d6234341ea859083cb0794624447d9b3e326c1cc8db088c70c0416a429d853a330a21cc39d073632ba1f6c54106f90f9e27a84e90acd079e1cb81e687730ba44b9437593120b9c54b437189d6138c29a435189de139c29a432389ea13a42af429d89e6139c2af427383de09ca12dc5f305a507f60fe8bdb04b63d145858337111a0e4c5e4425b83fa2f6c5cd8b8d04b6091414e41fd97363d0c5c68323048207f45b1432397363d0c12d829c83fb0cdc0d081a9066a07f4190831f19b2341a14ec33b1369096e5c1825b1719079e3e78399072a332202cc1e700b21b32118c3cf13f5081e5ec84c9040e13145b6837917dd081e58e8bfb07322f620cbc0391ef1064e6868e591a95063623e87c282bb0cec2c0869e800b06fc76740018982000400284bd02ba12fc21b8a9e80030574221823102ba00040c6888b0bb50636103815d000a00040c686bb0c6a135c0cd846b0b52161c21b8c60831b057400280010b7219fc2608193031a19e425f819684630574002843906a1081e0ae8005000216e433f84c10326063433c84bf0936127c24e8197886e112c55289a31532125c4ba415d800a))))) (q (q (q (ReplayFast.packedGroup 6 0xaac3ca889f066210fc40d40b984121bec44d8605065e00241488257097a18bc14c868111aa21c42a887f90d0e1f3423d8093050a0f4c09187a30efa163c0a487c30726237c05c843f0382206214cc14f0c5e12f444d8605065e0024148835708ea0f3c26587950f220a643cd856b0ade0efc43487e101221dd40e485f110d60cc421f8806853317942f385f10bc212a212bc8e510da125c3fa42098c0a0a4414c811504ae15b41e2818b11a2239443687f5090e0a140e48eeb0412133403a87828533181414885810316234447288e70fea121c1e184cb03960a64775878f099a048c2f5428f8c0a0a440f986fb0cfa1cb408a85810316234447288e7106a0a3c76b472d8c0a095c2b6818b11ca20d4002885084af23b447388730786095a33ec1f30df619f4396856d0ae221ca396c6050522062c46888e511ce21b4243831d10f60a0c75a457d86b217942f3857c8cfb04540f986fb0c0a16040c588e511ce072c33e879f10a119f64738115051f0a3c428418b8cfa11d41e1818a8cfb0cbc00482910d0227b446a45818cfa15b447688e703960f0c0a785808df7181419780090522230446488cd118a12ec3ba83cf08e618bc34c84cb0bce1e343c8879b0f6a15bc4338fcb02291b2606187a48a330d5c1ac846f0a32119a2f5c3930bd516ce2068cb702fe33fa2a9c43b020112862008cc488ef0d5c1ac85b285230024223843506a2110c2a984f309de0a4427384f71026071423b84a111b61ab43648471095a39cc419878d029a1ed40e286ad02c2230c1e185810cf60bb430646c98942236c1ab816118e2230a2a9c6c90523111c14844fb8ade2c8a23cc3570aa50a46148880a87631ab440a429182261bec23b84a109f6209c14888830fca110c44286ad076211e2250c4a107510a4637d882703720a44221888508ee272416c87b709471af47c2429189460d5c1e882910fc91bee23b880b0df61cb444588850eae0f443f24757911622141ab8291928e0a42396c477095a128c08983590d5a07145198f970b723f2237dc31d0f6d11de23b889086570d642f2832a8d5331ec35446a79ada34941248d9288a30d642f285e708a111de22386a710f61edc004880b03863f9439e879108ee128e221888488ef337c23b8fc51106128c41346a7907a139c00986a71c2a007c279833d022a08ec27380130ace023412546db85da0022354cd6d1a4a091c64746a789ce004c70a801f09e60cf408a823b09ee17643548e4b0d4d1aa61ac81830d51128e25181568d9310d446f468186b217942f38680853b0d5c14e46a58d8a166234cc359112a0aac46144a986b212a2195c5e7065517c61ac885f055621aa1dac3590bca179c1da457d91b60aac44c456194361e2a2afc31d10f5154e04f83be8aa315b42b788c9113621c2295c1610abd13ee1968333022a21720d5c1ab0d3d114643b82ab11010b462f982d087cb12fc25e83e4805f078c017805b14c50ec604a83b110fa226c42e43b18126025c1a5c7e503e621f2195c8a30556238a148c3c310f9095e23a876283e70d5c4a3416d86ae0d64195416186ae20da08ac89b022a0a440b083b1116220b445f84c102da22ec2b686a503e6229431684990aa2137c1e287c104ae3ccc45c85f1115507ce0b0811505220ec445f816d1176226c458882d06ae0d6414681f3116d05b6148811502c20ec44168621117206fc74e822b117e0d5c1ac816d0696229414688b71f56211a0b6c291022a0ec4310889b02d90ec67f68e4c82c30a4408a809d0046139c00f84f300260d5c1ac887b1c2a0ec418c823d1dbe11440b083a9094211bc33681071e3a092c51a80e91099058618c801f09e608f476f8699013a15f435e8f8503b60cec01184ef02c234840db44518632007c279823d1d3a139c2b143ab893a0ea2148c11510f6027400f8f2709f6223c0ab831d09ee139c00f84f306b21d542ec8317047a3a7476f852b0186108c6ee8450822b045436d83ab0d92209c3f28889113621f41e684e709e60c74448883d0ac20a442a98dae8dbf021412546c9856a209c279831709f637121d5c6db022a0eac273801f09e6004c36f872d104e1b240c18317047a385437d87568eb70b24108475790820bbc40246c983a2139c2798ee90ac2139c0098e1509ee008c00f84f303060c5c11e82b10496210436488048e5b1b7c35e831d100220a40eb87688dbf1b7c18e88268df7159c12546df89ce004c70a87e5003e13cc1ac8827112220f443b81d10556220402986df00120bc47748183062e1584444823d0aa628f236fc05303821a8c59d46db8db61b7a364c1d705de046c36482d28dcb0bbc08d8e1a8dbf20f43f28163003e004c042807909ce13cc1ab8289192632442b3838b19311b6e08a83ab02c6007c009808509ce007c2798013063219bc11e8e150d4f092c41e4681913a0aac46f467786ae330a31bc36f118112a63f382ab0fe50eae08a84a90755181630288f10d6223d2302c6ab0d5a23b2295c4e709e60d5c295459386ae233c4748c7111e514ae0be8561071d12a618e84a888a30d5c1ac8cef1b5236e46da845111a112a6273801f09e6004c04485670fb50eae08a801f0026021c1d543b590520aac41943b1803e13cc349863716f90eae3ed84e709e6392c1d485630d7a196418c80230032007c27984ef1b8a) (ReplayFast.packedGroup 6 0xdbc41a807f10a105a62558fec820f0d440b084ab105e059c14884f70cee3d9c425807f80fe048a06fc3511e5a01f40b382910046007c009835713b6021c0b580df0cd6041c0ec840110dd01f60b38019052211c423d849502ae0ea4454831b1069011e0b38291008e11c403e83a902ad011e00c835706b2074c14688ad008e0d641ab828d003234b441581bf02da051400486ad09961e2c37e835906ae0a34415884300fe05a2023c00900320d641ab81d3051a22b43568167052213dc27385d70a3222bc31285c1008e37920e9c35102c2074a0eccded071a332a0e9c36510f90706472836f119106f61ab83591bfa0e0470241a5871a3792091c3590245055e0de849302ae20e20c6cdbd1941062e6f58dff0702381a0b5c35706b237ec6f3838d198d053e18d84b08177112c080407d890e11ec47240198032059a023c48d07020e2c2b08a6c8033076427b84e7052201f42eb83030012008c00c801f09e60d34277835706b2170424981a5056602ec0b58115047e084c0a7804682d7062c34086a303161ec422f889c829f0a4405d807d096e076400485c109ee139c2eb83570306392c7018ebf1bbe0e4c65840bb801201f40b581d9034a209c24f8303004613dc15984930b82139c14885d70032007c279834d09de0d5c1ac80bb031a045411f8213029e011e7008e0b1bda37c46dd8d851ad6168c069835b06ba146c29d8046829f139c27983570306159c66140bb89261704351862d06ae0d642f285e70afa225c0a780bb1d4a074c34c418d89261704351833d0f621f1c3da8fef05be1b8444c843b031a225a0d2c209034a0d6415581d909260024351862d02d60cbc12b849f106612fc0e087970ad60d5c1dd882f0ae2208c310844b0fba39944004257834a0d6415581d9092600242e086a3052201f40118519089e046c372887b03161ec446f87c70f6a3c4416c8e1a841306941ac82ab03b200240b5829100460d5c1da849f0a2e1a040c5887b0dca113a05dc357041202ec3bd87c11bf20e5c325420989ce13cc1b7838b07021a642958e08834b076424980090b8213dc273829100fa175c2798357034a38046f6838b0ace38320d2c3590556076400484f709ce0a4403e85d7096a06940c1829c834b05840d28882838317043518ff8834b124c2e086a3031a230c339877b0f821ec20c6c4930c5a0d5c1ac83db031a37a46fe877b07161f04325418b8c5a072c244415788e2055c40b416b838218b403e81630522069425a81bd09ee139c2eb8009003e004c0b588d10316095c13b808704123cb438188d70f92137a13bc357053a32e40b0863684af01d403d829d1e5a1fc20c5c1c100121a8c0a5829111aa06fc4ca8d1b0a9e01d40c5416b8d460d5c1ac85c11c02382c6f6864d071a100c0b587c8838301f40b18291034a12d40de832f00120cac474862f04ae23cc35683b112521e242b5877b0ce6233c23c81c084af0a4446c88e902c6008c00983590896040440f80eb08fe071e21b88e2837b126424a88d8834b06940b1801f00260d5c1ac8257037a1a442378467038e0234350425786ae0d6434484d508cd06f60de8469038e058c00f8013011a0302104c0090d4601f41488baf10f635946ee82d90c9a1f1c3da84510c11076603e8890838f058c27b84e7052201f42eb8009003e004c1ab8087053a05840e387f10ffe1fbc2e08cb31d4a0e341cc8df8838f01f414e816100f611c40a584f709ce0a4403e85d700120d5c661854f1e5e1c0c3e481c711b21a8c32741c786ae330c2a783591916233c1e38cb3197e100465441bd834a066c26b801f0026058c12180870352131427b84e7052201f42eb84610d3e3774061847c834b058c03e8291096e146423486910c4a07040d2835908660a440de844e8383007c0098163010e062c2a7814b00fa002414881c111aa23cc3fc84950d46170421741c182961ab40df851d132a1ffa0c5c29100fa058c25b87da80fb01f41ac8d2d1fda062c03e86a102d906f60d38eee831701f41ac8d2d104e01f41d5800903161ab4442418b80fa05b40a283ab110a14743f24167852221fa0a4c35706b2376c6fd84031a0101f6441807d0d760a4400f801306ae222c0a484d71e56067c0ec8087077a059c418882f0fba11ec1b783c71be9059e75982910906059c3f888c100f60f1c660416790f6120c00484f709ce13cc27781670316204c23b881083171abc175895682cf21ec0de80090d5e053c1ac82ab087620741a0873d0e061ccc0b3867301d620420a4c07d11160d5c7f680b8824732a42508cbe817319bc661407d80120a4405c812311a2239442886ad000a121c41a81490fea0f440e4807d09a621b43ca81150e7e071a0a4c303003e13cc11e8453063a3a74462887b10da0f0c13b8e60824702e400481490d5a062c43d831d107a0014413407d87a20724510807d0f1e048c13c418b88ea337c3c4877b0ce60584004829111821dd434c82df1f11052605c829102920024357829111aa11ec18184f709ce007c27984ef02c22324339818b0f0a15c439f887110aa08f40e38e9d0ff1052646a847b060613dc273801f09e613bc1ab811510f608fc438816111920dbc18e8855096208b46bf40b9851e0024148835904121bec44d80b911ae23b447388730ffa1dd425d814f01260f440e488e11442)) (q (ReplayFast.packedGroup 6 0x173400f82f302163b2408d8160803f20ec04887e304fa13e40f8802103d607b40f7880900a6312c6188c47187607d40a4822d045e08141aa801f07ee314a00ec56f08a900463f1809104fa00440918824802302443f1827d0fb2058c0f881eb003a07840f681ef0022021441d81071dea01e405d866b03ea321c6428c8d193608bc10182050b421c3c14f4341874e3672195c6c70d121ae4749432383e207b441f8ec910050c1e28685de847705440c2407380e6153411d4303814e0092178c1c909110b9618a81b704c63af216fc4191e7d06262a5828e8267179423983db0312133a009c0130265056e009815a823f004c08f41518026054216ec0130a610aee00986288573004c70942b380263ca2152c013123d03de00980f6853b004c765429980261c8214bc0131cf10a460098dc8822f004c08b402580260092147c01309f90a161428c82851b09341278cae850b09341278ccc835706a40d5416183e207b417c81611d2505ae356816a84f3085425241598c6a28c2080c1590201017e02f858684ef1b1c7234273908a024212bc0671c5d00060008b3c847f00045d4421380022f3a104c00115ed07ce0008bf883cb00045db41d980022e420e9c00116dd071e0008b12838300045fe41bf80022f9a0dec00117e906960008c00832700045f2417f802609640488edc82db0a2c7e640b7839202da0b5c2e51f0d05a62bd8e3282cf0bac487412b837204aa0b2c2dd0e49058634882d682bf01fc6878d25043e30c20a7ca791a55048e18d81230293024443c822d1075048e0f581ed03de34646a68219188d04561e88148821707c40f6848e820f07ac00e81ef00221b7a05cc30705720aec6a8409190b607b40f7855710b602e433a80910216041c3fd83cb1195042e42d81ed0cea07ac0478887052e1f8a048c85b0cea02440f581ed11d61fdc14b808f020f024442d80b90216041c3fb410b8122216c05c83d5079a231a083c3c90fd902e6054858304e502460f781ed10b609ac798819f01221a342b585570cea13e40f584e918fe041c4cf84d70172129c191824b10ae20843ef826110b201ec0dd83d308ad02e642d867503da07bc2ab8f310d1a09ac0cf84f909d231fc08384d7133e02442b581eb01721274191824b1912215c41087df04c2334c42c40b989d2216c33a81ed03de155c798868d04d6067c27c8c7f020e135c4cf80b90969041e346888b09ae0c8c0c18cc2803f057c00f4101854a0c5206fc17f00d20eb203eca5f07aa2462023c04716d236941c08d9a808f368c6d683891b2d008e009863b0c7e398a00fc1f103de190418a4019992636541d28da6802720f4023810700a6045400c844501be040403e86b1020e04a4085801f09ee008c273801306b2220443f81050696044c78481e50792209c2ef81230abd04563118018808f053c08a8ed910f6041c03e810101be011c1e483d50695053e083807d038a042c080801f024638f40c983c90e72037c37a814e82af14141af410b85160402023c101003e00643588fa90f96042c089889705e2011a0a7c8c303e61fca091c01f0245052624387d282471ad42de401f803e041e405844d0031040644485330031007e00f82d90032345c173887a81bf10f400c40bb80f208b4643401f85b2006400f801305ce0b8476d811510f63b643618e6d033a07442998047010a242c3f3882910823bd403fc4a5093501f644284490031011e2f982d480330064004829109ee008c273801306ae0d640b38351008e058403e85d7017601fc146849f115e229c2e08ea5070206f422584030202340a03fc16706a2011c27b84e7052201f42eb8157017601fc004835706b212d40e981070732048c6fe80df1979048e1ab8359080216ca083c35706b237646ef85c111d20f6c0e3407f803e004c1ab8e9b00fe3cb44ed8381010e32b205dc29102ce01f40ab84f709ce175c1a8804702c20064004835706b2041c14684af0b2601fc2e083811bd901f61a8804702c20064148835706b201f405d8107051a053a083c8ad0786229a05dc07d008e059c14884f706ae0d6408380bb0732048c6448cb71ece100465e412391163fb205dc10706a21ae41ab80bb1b2a030c2cc40bb86ae041c1ac8dd9111601f40b3829109ee008c0098f671bbe101405d8cf6820f011c44583ab00fa0d440b08167052213dc011801306ae0d641c0838702d232246528cab1ece0ebc65888c5080a0f6c6398553118501f603e804706a2007c00983571d36041c4458f2d010e32e41c08cac820f011c1ab8e9b00fa0d440b0801902460f0c4538107070232b418d8fec820f0ea41a8804702c2048c1e188c50032229c03e81670522008c009835706b237ec0a483db020e230a091c35102c20ea403e816700320a440118013115a239446481c108ee052446f8107887e0c6c08040df880605fc681407f86ae0d646ed8dfb08023802023c04702ce0a4427b84e701be177403f40df86ae0d643ae8dd680ff0d5c6fc404782ce0064004829109ee008c273801306ae0d64023807f051a0eac24f85d7115e17046f28e05080602ec682407f808e0d440b0816700120a4427b84e700fe175c06f85c1020e007c00981231e5a0592091c359096a05fc3a84107834a048a06fc8e906de233a03fc04702ce0a4427b80df095605a433b81071ece) (q (ReplayFast.packedGroup 6 0x40419041b586520c7c157855b090206d2266c6b90651001650f8a13000a2632265c00b1a8a012a264c22d0bba13842ff420b8096082a187c691061e0b5a263c737049e30ba244c65b091113162bc825901220cec261c55b0d72157432c835189020162137c2870512249a032c33b013a3ce40ed8e4d04de0d44005817100c912e6144828b11f512ae14382891259068612c809102e2020c0d041a3834600ac4468173071d081635b820481ff003c07f44a984b2024419d805904e212042928210894f0a1c1448916894b10fc2ff44a181ca084223dc05901ca120410844099a7634dc1d78d38848b091420584091bde093c6a34245848a11ec706449f88120eb224dc3ad081a3aea24cc53f092f18ec14744958b2217e414742f192462494638892683930724178867b15a5124e1268422891f3cdc19444898cce0162241c31102e20c92157c31f065219941578342890317ec2fb828e84670964048833b04660c4408b802a87d32d241f4447f8a92016223ecdc7049e34da146c28d18f9094663a8c6f04a2335a23dc40d081637aa23cc60704d911de2a1828e824f006c09344738cde0ca2236cd3b048235e2234c3cf1235119602c8315036217fa1abc33b1c2e0d5c230c31100de2d0222fc3110055116632c866500b1115e342856683430cec08b82a0827b06840d980c4827304e409e802a86cb0dfc1b2856688ab01c42e8406580ca1a82228c5250eb505461088151052200aa03ec07d14c110f628884588877161415c442f80c60222213c0d50049108651c8a371b5d056e0ad846a883319640db44158026119a1fbc68b0d2e16621fac69508d9091612782451a3d09266978d73049236da1f8cc431e36364a160c5e705810f8e14382751451053e68e814e855f06c415741ab88ca06aa1f0c01308d90f6e4888fd280470cdc011805887ab07844a143cd9922365c1c38d9485c7396c08ec8a11b4e0e046ce40e3823a038a160c20305c60b021e4c19f0de50efe19c811b00550ef60e781a28543075404e802a8097012c024802a845f03842da82b68067103401981570e8a1e743a180c7019e16841de822f1e960a821dec50919c108c61e28230876b141477d43b3881a13447478156820b006c08243b1884238421d6c3ad076234242038cf887630fec1fe8cfc875b252c68543ab81522d621d4c6ad1d0e1bdc37f42e580de00aa0c4c3350f6608140d88188804f009c172410b804e042a156c027055902ae01380aa86ff009c384436f804e0fd21b2c0270cc50d76013867e86b3009c30f4357804e14e211bc027046d0d4601384b882bb009c0ae42f3804e374214cc02719a909a60138e2080c7009c031424d804e16c2116c0271ae1081e0138ce4840b009c73441e1804e37320dbc0271c9106d60138a828363009c2d741a3804e3c2a06dc02701b505860138268825b009c3de40e5804e3aaa05fc0270c2902be013829880f3009c71c405b804e394a02cc0270d3d00ae0db8027804e0eaa010c59f0041009e0138225021200ac02c860116ca186c5c0822d14750166015860102122b941ac861b17022d9411684010df100ae084805916522d945b88399005501660848ae5004e0b640b082070362130c26381a301ca04bc0a18205089e2e042078b6518ae2dd2015c3a91605009e084802b16ca0bcc311835d021200ac58182f302c2081c1b7802706ca14145808b80804f04240158ae505e60d745818b67008a0dbc594834f004e2b540b08207036a068c26483f90836103c5c08b750a0a08b40ab80d1185228ec3a187490e8a0164096876b0dde1e745a9807907c638d45ca837f029a18ac3518b6b16e202fc02d83b3015e1fac366402b85e60eac0f083510c460dbc284834f0056078c0b0820706ae01141b283f90836103c79087010e861d24129824d0dde2cbc1d683b1181601dc7a943ad82c2081c20784c509922b9c5d18bab00b63d4a1b2ceaf02520e641b28b3e86a30d741d58223160d078617981e10c460dbc59a41e187560d740848161040e078458783510836103c5f18bd50a0e034426484c515ce2f341a98bc7008a2d34017435186ba04241a881e182c2081c26184c5075a0fe420d840f161e2f7c5f18e8517aa389c0f080d10e26289c3ce8426875b058410384c3098a12bc258831d075a2c3c1298bde8763302c71a8c18875b058426189cd1f12275a1d5caf106ba2b7c1c683a515ea2bf457d43a982c22d6c103436f82c21bc4103436582c2081c6148bf7082a144c601834d17710d760b08207036a068c0628f6e86b7139429a435982c2081c5ba83f116510d5e1118ba085e704245b082f315d90d562828f7e86a3058456b8206869b14147b0420582c20814103434b83021eba102c41b04090bce1118b98853f00d42e7422f8a0e2d12116c59f0b422dd42898b5c840b06c40d1861b02863aba0fac623060105860b081f507120e0c5e8416195fa05820facbcd072a2fa20f0c59f0b422f542898bb282c31314264837902c20e6c1d38b1482c32c841ce8bfe8293127479541239e1e3fa4107410b866a1b1c2d8410785b2136474c40bb82f23872042c12f0b1501e6068840307c1008628480370802284200fc48d090229aa008c1ef03da13d427481eb012200443f1827d1076007c43a82031a9a343c12485671aa9007e00881f103da) (ReplayFast.packedGroup 6 0x39145c58f6f0b2e142c008815d0a0206b40b3837f051e03dc0a84167800a00440b680230a16165c2ca8f6f067639145c585330a52057428083ab1ed2069c1f08199036a178c0b3828905e105762a18257051e164407b844e826704cc0ae418993b6022a0b6c0051221042e085815185e6113a085c335021608b421141438212010a099c2570aad02fe19a81891dd237dc05f84cb1b0504962a081248047008c0028fc081670f240a185ed04e1009e0d685e904e1008e0598133021202cc002801112060cec2bc80270a4e1afc296811718ee184c1ac816d004638bc2e98263039a0b9208bc579067639145c5862302a20f242738500804f0014481857906760424059818b027604fc0a0802718ee14bc2cc803f0d72045c131823303460c9208bc005021231dc4818011022d009e0c580b3028204ec00289030af20cec294823509960bec0134235800a240c2bc85990d7202cc297818b027600442ab811785f2045c190402781e6166435c8329064205c4013418b800a240c08480b3031608d2037c06f1f41066600282890d81062e2bc8e4517160f2469e85210ba63aa404540b38166188c12040b3848a062c002810904ca0a3413680b308863acc3cc8f9b165a094420682848167062c08480051836099451c80b303323c04145893284db062c084800504ca1b4c25c8c4284cb091413b8198849f08f46e285211bc5091600287c50a660c04120c18b021208d660d822718850666002890b0a66001448586c91205062e0c58623033107462808557014a360a0ccc199031600140e886c31cda3f040c4c19f0d86004429685270af2140469e81890176002c6c141d18316001429987c48333062c31181988317062c0e8800504ee3f020e8c0050186242c3d2818b8602001406189031c8a2e2c0da87c51d02135c2cc83ab0d8a1ae413784ab0116060c70c848d0ab2062a0dac289000a0a1c47c4199800a242c48186c71f0102fe19d80bf04ae09b20b6c33b04e209b41ac80a11c5d054619d84e104d9045e11a830d09020b5a07fc317011503de1168492815707447744005800a0302048c1cf06490196037823c800b03dc03281d501fe0cd417a82ef01860244002809d04e2391429085e91b060544005808c800b03fc19a80f70692019417a800501560a9427f40ab80ca03dc07f82f5000a0dc45b98e8105de3a8c08b84c6800b019477880f700ca03fc17782f506920cd40b6850b0a52001418e80aa800b019422580ff05ea066418c8275000906660b6806504863bf428580f701fe0bbc193800f8ace003c278853f161105b603280ff02670bd436441178446194207fc06503aa03dc07f8fb70c460cec06183710dce3b7c5de85210bd2095c188830d004d03fe03285331de203fc285827300ca03dc16c8fe3022e060c0b889db1fce14a464084470d5a10fc7b48d49049e0f842f2860d0f721eec3c887790e7e04cc3a08275145d045e07f8efd0b2a142c139800f036903fe03281d501ee03fc19d809d1d3a09a43c9848281ff14cc06186ed018609cc03281d501ee3a041948081030605f4041811701fe0fa42238d490bb6091207fcb731e760c3427582f90b323c3c313406581ee05b40cc809d061e03fc18c82411f321d54148826500c90a4619d8edf04ae02fa0ccc675013a0cec0e7808102e2020c0cc802b1e4e0a4417b430f82da03dc19486230483030c722809d0676030c17e82711dbe0b241ae4151839e05c404181e102a105b6120816c854b1064712410181ce00941878100848314cc120850b01ee0a940c1817113b60c0418e8cf508520f9c7b483e104ea287c50b8c7114390a9612085950b2e3bf428580f7054a0cd417e8243139e14a419f83270cb2134219fc499092e0b1418a4337843a337215dccdd093635f2152c30101ed090607b80ff0f4a188c06140ff81ee0c0431180f781ee39dc07b8d1709b2128c27f8e8106e22dcc1208227098d03de07b809d067609cc07f81cf010205c404181991daa311207fc0ff0a1603dc1528edf1d3a3fc2152c0f701fe1a14285856301fe095c07b86850a1602742bc8597128612a207fcc4501fe03da0ccc5210096054207fc4cd1c8d03de13980ff1dde026c04c83c9054a03dc0cc424f850e0db2011c527004602bc19240ff81fe258c7db82731d020cdc040818302e23cb47f3824f0b2e16542858efd0a6614a47198fe307c617441f082bb138e19642ad833f027a016219fcfb71e5a3f9c1398481020e11b215dc1c5057619ec19f42bb82ce09d46388a2e849f3edc19b80830102258c1398e810a6614a406181230b3238cc34583e3057613f408380730c7a102423e824f075d0cde7db8273001e13e42ca850b1dfa06d6121831f066e06d227cc96309f213f674084d689f33edc7fd84cd0b3113de1598eee81ff05f407f44f387923bba277c4970641139e12b80670d360d62270c25706b1137e5b9814e89af131c120812f07d10ebe1d78dca892f0cdc02c805b092d13462ad84d088cb1264080846489a3120403c445f88be08da252c3811971047e040811e8473152c11c43138c823e9a120c3131af6090469f4313849e3e4a046c0630119024613a8090824f005409340ab8ace13c4252837e811305c403180ab00160222002c009143e1ab40024239862608e2267c24d1d4d11b61e1846c855f)))) (q (q (ReplayFast.packedGroup 6 0x2c00b84f6804b01e419c80c3023607540608063048614a41b1852f089602d400780910d2e1a4c2b982610e960b5c4e1846f03e20a741548447004a12c4023409180f20ce4061811b03aa030403183630ede3b5407b83f70b320b5c35c832b06720c8419480910106040207bc2430a52030c0ea852f018201e43b783391daa02d42cb8efd01ee09cc19f8117064103de7b4876f01ee011a03cc0791d02030203cc07900be030c0ea80b5001e0304431806302621e94130808f04c21d2c08e40798262030c22581d5016a03047b48ed51dfa017c43180630486165c2ca850b0a66003c0858079032e142c085805f088e10fc2648125049a2ddc237831d0cde011c4eb89b513a21d3415d41318a660be205ec5790a4500f674081f9017a00f203fc07f04f2088c1108c3c807b00f476640e38096083a061c0e30a66030c00780c110c604c42b982610aee16546ba82e282631ae419c85990a52045c0f681f1139e3a5416740e381c6030c098857901823fec43185750d2e076c0b6836305ae07c4297829d1ffe0aa4012832682cb14bc14740258102020c01240e38182090c29980c30672003c297852902621b1c7c281db19ea1e9438a810b018a0f9c02c833f0bfa0b141938083030605f41598f2d01c60f640c489d700122d544a74131891e04c41fb852910c60304061833904860f54299820f08c504c606081311a6a3cb2098c52f0652030c2cb83390ace0dfc2fe85330a8204c40da800f0182020404182691c86011c4e38165040625544f889f513de07144e442038dc63f6a0b2c16513d627c20b2c27b02ca09b44e041b58a16115a0c4cfd913ad05967c48fda820f0ca41de8320818714cc08380c30a5e059479686c5086e1a9409e8365024a061e3378b7682cb003c0b28533020e09144aa89df13ea27c4783821d0751041e08385330489041e299810702ca003c4aa89df05fe27d4007852f0a523f0c692818713e207743108f0f14f5061e1d482191e0d05960078257067a14cc17f816503121ae40c38fc30186166413d852908a603041218863027a3da41ea82111daa27144db894d13761abc3e882150811062619e853305fe003c12b852f0a523f0c0608a7b031206d20b2c165067a0ca2098c131164e38a20b2c6e90406003c12b816484071124222800f04ae080c4eb425785ce0b6c4a8420384ae3e220b2c1651f1e3e2400781cf016a09b20b2c00f12b6282c4f181650402080c76a89c0850f08b479e428585d2002213ac63500b109b61e1848d13fd085e5c1826d043e085c571426f987227d416d89e684db2e0c575821916bd09a67ef89f505ce257a132c201041a03965c180e480b713ac27885ff00b5095e2438a0684a7378474d8cac84a306a41fa4247873a0e0c1ca8ca6848b1b1c803424180120bb41748966846b326c69982471aed07466478d8b0732363a033cc951b2e0e8c6d6400f8a66019c060824103a233d47b4800f030608d2007c067018207441208e771dfa090c2cb8f850b2a142c1f38429064e0cfc00741d18482030403385950b2e142c0e8824310c604f477782a11dfa091404183e7085210fc15984650641074612080c100ce142c12280810106073c0c1810b0ace0f9c38a854106c6009415781d0849f1f5c627424586520906033855b0182114c6ba866f046b001402341d1800a0bfc0838d911b1e0e0c6c641b59286360a0d8c0051922349c1238d6e834700143bf8d0e81230c340488236810b00a40424123983e357a039cc2718c5019e229800500ce03041fb8bad1b5e3674171839500d235d43a58db7025a1e9469a406780e614a406080671d3a048a0cec00514f106661508f0e80cf01cc06080670d361e9429485990d720ca40c4cf37024501ce0608e81031201cc1cb80fe80e701cc0c480c11d0200141cb8d2680e7062476a8073072e0e1462e82191ab106260608e81029e3b5403981888317356c1c58d6283130014171416d83b63c3a07fc00501fd059e4c3897082bb00145828bad04a62d5a0a8c00905d2175207fc0ff1b3904ce0028b30824b147c2ff40b39e8602ca08bc55b0aba0a5c1a8410b8cb236fa07fc00510c903de0c18472817f001435340b3800a2e2477f8b0480470f341cc8381192500160028fc101ee02fc011876f03a205b2011c0f7017e0cd401185970a1602cc0b685010aae02942288d8306fe13142b340b381ee02fc05980230b2e0014736819f0a020c24299891502120bb463d40f7804602fc2858335021603fc230834704d201ac07b8b40821703fc0118543017e0cd42ca85970a1600140088ee9033a067c69e8521051e06c4085848105a5042e05f80ff0046142c2a180f7049d03fe01180bf0a16265c07bc3190e2902fe00284a68177142c2b340b3804616542cb850b000a05b47228b8b017602cc09280bf01ee075c3b78ee906ae02946c180ff08f103de7b78eb30b2e02ec19d85950a1600440ae8f8d0a02155c77481a7035a02941f08d8308a2131419f807906fe042c32140bb8a3e148409940b3800a008c28585970b2a05b40a880f71c8a2e2c00880b30a02155c0d383c9014a360c262833f064102ce00280230a16165c2ca816d02a203dc08b8e45171600442a18b41051e125c2fb82f904ae0f2405984a9001602ea0a8cf6f031103de002816d067614a429980230b2a) (q (ReplayFast.packedGroup 6 0xb8a083c447001e0b0400440f3803e262c4ec89b509f6275a078ca511d6a29c206dc1830552041c34786950ce102ce28284b281270ad413c4025801e39d47bb401f8462036c5044017802e1074223800b090a03c200bc01700161ae418781590b3238a465d82e2802f110c222844700160fdc07985290a5e0c0401286c700b215cc00f809302c60c3c05984231386005a059cf6f0621024e00f800b088a111c18086c71c520fdc01281ab0116002c661401f8022002c2978445088e0c0436380f307ee009402c829d05fa0fac50685b7054e0c9a00bc01f002d0226059823680e30e546ce405b849e1f5c61a8215187d0136045803902e9002e311800a807f101c1fd8db4807b29541428918804b0cd41b6400b84da002c335851116ee1762005c59500161ae400886590aba156c12b82f9066a009422c81250b5a0bf41a3831d011619bc3d0813b027e00fc03882510079005604980971209002e2ca85970a52142c008800b06520c8417c81550e2a0cfa005c011009a14a40a0800b027e10fc22385950b2e1e84094833505de00540b18317055a11e41ed835d0112083a00ac59700b60c9a005c5950b2e142c00582ef059213ba005c59504223a8c178801500162d02044c6d500be093c66d829f01d233bc206824d1eca3dbc1be405b80b602ea026c22106020d1c19a82fd0b2e02ec1bf82c5059602ec28587150a8208cc2ab83350b2a0eec044832b0f4200440268f6f07b6008a119c32701160c4c34e803c844316542cb80bb04022e0c2a1837f05920bc200bc3391b71002e17e82110016005c052823306b5013601f8e2d030a013411d401f803e0d4a103c26b040d057e0af810b8442042a00fc01f08ea29ba0adc445060101c6235815b08ce01c4781837a84eb36cc2008db882bb0cd413a40b381660572133c54704cd07be0f7847681730cbc05c43399b3633ac1018d8885f727744c5849113ad00860108d2a84cf099c4fb425186a20bec1f6412189da17dc09040c389da094406142c586720b141bf437d9b520e1c64d43758d763caa1b7c28314310c0e6998d5704323162010cdb11b2e00846d542bb857624e41e38a9c85030c0c1408337843a085461b40e981d20cdc4b0426b82fe09aa1b6c33905ed0d966cc8d9f07fa366a129c4d504a50d8e1b18ea11b590d8e6348c91072a32521aecc25189e312c1018c5886b705fc70b406d80da1742181cc370e02317a051c0a306050b0652e8a1914c20b045224357826e00aa082c1570a0a3b9a006c00d02090b0635582c086a7007c53a43518a820f5a0f3c1e70cf10d262a48d7482eb05d42174341802a2d02195c18100790b9603582e4864b27dc22f432381aa0a62188c117061f062c2cc4309853a16620fdc52f03f601fa17dc06d00550bce17982fb07460e946e942fb99460e84650404d834e0132179cdc31b820e9c64e42d185a20b4a113c97d12d20bb454542218442089c61b42858796297a071c0e501c5086e14289cc814f0f0405380e682bf34ac6288091844a363a03fc15f012201fc10d42f18a42170a170cd2f044a315216dc50d0a690b5e0e1880c85a70b4c4b382db12c90b4e17382e114850b3e02580e6845b022c60e40af8c2e1844057822d060d0ac636d894e851302744fb40d981b20ac20f3c3d308d103c63e781e701e1048e09183d10786248a091c619124d03c621c8deb073e32b201ec03d024603c414442bb878a0f4c497401389aa004c25a42b5879e0f1452b40f1874603c20d1c1a31aa90abe0078f77031617d2154c17902e200aa152c0351df1036e1e189fc81b3036406d4101801e1592009c01300b101e603c83ad08160402130c29514c106366de818d04c20e2464f429193ae29244a741ab85220dda031c1ab00c50a864e682e7129d0a5e148837c8493092464883411b35092612483a107463262124cdb7074a325a00cc249003109d635e82748523151423f428b851633ba146c18b1dbe3dda145c45b01d10a2665483911bad09ee7d98e6f08d109e653883c314b109be6cb8d2b1b62338c673426d86e231aa130cdbd1939095e19c83508493092453b8c9884930e2c124425388ba0162124c3931921085e01b8216848f0ee41ba424589da0d6a0ccc19918d5085e0188c78841f365c6c38db10406339a0d0c005049102162028084810302040d042078b2a10ea101c0350765052635d814883f300dc79041f18cea00420dac55d0ab6003c008828e81cb0804072402f86a600ba0ccc53d040d062e00282608047008c1e68da3071a32520c4c6c71c1d05b652782e712d9059e1d08dac82631b345c24123807a37d4660838d1bc100f6123803c82030ffc24f8de880e704c40808123043a01ca098cc670f5208740c54117822e326474b8c94822f045c6cb83a51b5d045e1cf83991b39037606e8d8e8217316c1118d3a82031a0c1c28223042a310207bc16705ce0bb454a40dd9b260e5c6c540db81ba00aa061c24d082901e675d849b1da60eb2031c0db06dd00f61298e9b0949009624a8058801f030c0ea8025007a085c007852100f233cc0318fc70d41018e2e981d50331003e01280c3007a085c26c85330252003c048826f056a0c8c0ea80c11dde0f24431836300c600e421382ce812301fc6928c33043a3442012c0c3004a14840ea8b9f1ddd01e60f680c31b06) (ReplayFast.packedGroup 6 0x71c01681d3006e06f401d8183071606fc7a884f115d204ca01dc38b037e116c0b48378806f00dc0d48b7a805b069c0a081c7006207040d28209005a00ec2dd81bc8077060c01d84bd09760e2c06381bf00d2116c7a8808706f201742a2800f013e3b7c5208acd047e395c1418a92834f00c40e081f30742084a0a0c031028207020a6c0d71d0505061d28212806306940a08213038e00c42dd81bd071a06fc05dc54118d602ec29486b9036a16540d34149838e07cc1d18212828b04c41044141847e33640e98223041104c626084bf1d1903a6169825b048102660e78098818b03a42ed40b9857a1a8c3074097814e07ea027c0b90262051404b8a5f009e0f3c0a2404f826205142aa800f017209840a2801f0262025c0a0804f101a1cec3d1858c809f0b9c027897a812f1acc0078261067a007c22480c1044e01d4062888b06ea052421b809708e209545118739029a1ed455d8faf155d03160ee80998182003c2b28099018905160078a608283072c0e1897a826302e44de8621001e2814359801f12b2050439e87911406003c50283cf12dd047e08f8f22817302e450c404b809606ca05cce771495025e22481dd012e051c4d04097812e39d44c94097801e26b42b6801f129226740e189af0d5e0bac196809705060b5c39c873d0e6a1c9c3da871f04be097405c89991f5e04c205cc22b012e130408885e7057e25043cb829b017205143128315133504c64d382010ad20b644ce82d70e761e8c0988e6681d303a435c8202818708dc717405192322984525805114a900661248c050031017e02f80c281cb017c072423780be0b92079c05f01e508ce02f84c28463017c129420b80be0c8a101c05f050d038e02f80e283fb017c16740af80be02ba0fbc05f099d036602f80d88027017c00941e980be0a5a08fc05f023d075e02f82a88393017c22c41b780be122209cc05f027106ce02f84a08097017c02541af80be0a620d3c05f0499068e02f8c14833f017c0db412d80be04b2015c05f0055066602f847a8143017c1ac405980be1b1c69e80a100b1050e3118d168267103c2d340d581aa0ec2053c5771e02029a098c00f135a26bc00f894905da1aac4ce81410e721ed47d789a7026210dc4d54131801e0f3c4d640999d02003c0988289013a099c04c87290243017c090413180be04cc0a78005013e027404c819f034e003c16781430262086469883851a51050e00281a28263017c1a4837b0e9604861ac837080bf048402f814303fa0e645d3405f9a46017a090cb8304020cec19a8198817b07b414e8579024202f2059c34f008a04c2020c5a1005202cc0d78a3b0c92191c0208742818f00ec78f405d80760de40348147010d0106101834d0372031c151814b172e033c0f48035069e072418581b30082017436641c98e5e1ed474341b386621eec74340b38166055a0d4c5030ee21dac38b87ab03ee15645ca40638352018a0cdc1b3041505060e18140809b169402641898d8a38a209dc00f0461004e00984b681730c1405c40af8a1a02ba031c19b00c5047e0e7811e80b7111c007844b04661b1c71481c90312042412385990ae6041c3b78ea3000a08dc17a81d7066a176c01e813b027e016c1818325081a336c0994247846609da0e4c18905b208dc4ee800f11fe0bd4004844b13ae072422389d0846f0c7418c82371316272c0a5800f11fe0bd4004844b13ae08ee356851c846f08cc007810906320c7436385991c8e388c045824a8467036c0c440c39cba142c2a0800f0b2a0044005825703f6030c2e482f0818706dc2858011051e16540fd825701863c0475142318a161c42110c0db0423188c136420f863e0c9c19a845883ab075423c40c38c72030c126845508d508362a0843c841701ac02c40f781ee0f3c1234159801e05620f0c5050b950566222826c824f00244eb815913a5039609382e480e71a4434580e500e5048e49a82e9024507566c1834105e106be20683b483573dbc337810083330abc48141978d7a1ae43e2417581b615920b8cec71f4501be5de806f030900fe1b2803f04e90166717826700b105664a781c502b227640b883cf139105c630082b082b318041588159001e23fc4a786ad00a63c920acc00f07a223fa04dce2f1a25005e0078016811f026c047415580a60bb47f04141852a0b9c1a2413d85a20902092c0471ed20d8a083c4df0841036e007800a810308343a9826480e70b241064043803e003c4ae8a0913e6283a00fc01f008601cc0be8e7c808701cc00f808100ea020c0218073035e06cc19a801f020e036a021c1ff0085041e03a8cd90085020673e8073818201cc00f817d09e501ce00f80c1001e11341b8813b0552182c040817103c2039c0c181991d0204fc21f844701d20494177810700e633ba092c2af008d03ce0b7835681d3091479e409b866e19a2046ca4b06de2982012c00f0519007e226801f03aa031406083c90132065a00fc0c103aa04ec09e801f0076023200fc1d5018a027c1218e75027a04fc0608447001e050400f82ef041609141b8844b087e3cf409280250316026c07483ef02ba13fc6ba8072813727e41404025848a3cf407989f904dd007e0a081d5018a027c04d8e75001e0094073844b003e023a079c2451e7a31940794141800a0754062809f0132003c1b8826d06f6))) (q (ReplayFast.packedGroup 6 0xc0288005004a016c00a801b12be23dc4a9895b029608ea00dc0050086009447f801b05da014c01380030d8e062c06d8598804f01ec60e401b8006014400440158006016c4f0801b002a00147ea401b8b8a036c0c4401580061714363810913c2077c02d8005004e23f448080150296110c00288fd066606e416c81630316241c08180eb0076006c08980e703fa3a8c03989090092018c15540278372000c2e282d913c2058c0c5800504fa014c4dd89b9012a0cbc0a580270222044c4db89bf0bfa0c9c096820f02ba06dc1bb838e804f009c09a400380b2010c14a8003000a00b422489f0805b01640608003079e3a04311815e80070164007805d005a000c1e780590087003c012c00513b1000e02c805d000a010c030818b00b2003c7bb806500be03f402e802d038a001400f826904b20abc0128263015a09cc14a89c913de047c4c580c11d0210d40af8003009d019602c801f001e00144aa829512b9017e02c800f00ba00b41578201000a017c030872b1f3901860028f8280bf00144f2816b141d017602c800f0c423dda02cc00505250146299805100b2160c0a1890a80b3188c02886c30db239b2028c62302121b0c7c285c5021614cc13d404b80b2155a00dc01b1842085461140418836005a01fc0db012d006e111821d199d0036006803f0cda1954330850d0c36067c29a801b0b3100fe335800c80030004020403b80021c8a018c0010e1500ae0008706804f000436b401b8316006600c8daf00e236da00cc0191b2e0e6c6cd4019872e059a006c02700a2006c18e805d001a009c01d8011003200ac3e289030316065c2ae855b01520294036818d03f6195c0cc402b83a2006600681ad003200ec026400d803200ec7d6805f00360c7402e831d007600340e887c50a02240a006c31b004e150c00d8019063a01945a0888d02720a8400684ad0319006e01380191a460c7402f801b063605f40bb816f0cca19640e4820b006200ac2188139007e2d0430382cd01c900fe3548e1701c604f2018c31b003600640138665041605f402f8d23063a06b401f86a901d203d4018403f80d62d02018c1ad0636006c00c80270cca082c32c816f030205dc02f8005063a03a407c80fb02fe038c7648b9302a211040fb803e8037009c02f80050032348c01d8011063a191418d817d02ee06040b780610056012c08d801b0d5200c40d88241042e180415c859b020a101c170401b800a006a025c6930d1a348c025807e80c300640b7817702fa1a4c346869700be009c691803b00220c740d6826700c21aa416a82d301ea03e4051820680c30584071405f804e014601d800a804f0064691831d02fa009c18d817703022eec028824b00be03cc07a80f9026e05fc044405f85ee0c0410286b701860b1c04340518032009c18e805101f6056a028c02705b200ec18e89cd11fe0a4c03089d0804f009c18e805d003205f40c082f2804f00640c0831b02fa348c002824b003722345344019863a0c6c02f81090032009c0288d6900361ae435b8371048a01bc0bc8bbd010101be12583f100ea01ba00dc02700a22eec00c810900be0c6c18e8671010638b412583f100fa030c04d81cd003606bc074408380be006401380510ce218cc3188d6902120c6c01d8011063a05e45de82dd010302fc04982410792036203ece2d04960fc40618075839a0902028c0270212017c00c831d02f6060c0b983f100a214cc120815107920efa028c03b1116079c21040278212006403f850b0cca19bc02f8005063600ec008831d111601442ca802701060202028cec1088a33bc52f8a4b00fa1c6a013c5950465006618e81f5088e042402f8005004e014433780190495014601381cd0212017c18d803b030a054c005824b1c5e026c0378e4106e1009e02f81090636009c79d803b0016060c0d080ff072a053a013c1830076002c5dd805f063a009c0eb80a9000a002c5dd86ed00ea33bc0284093817e09041db8150810f1a4411c819b04e1017e18e805f00760a4a041c23303a9017e01d831d1116273447f89d70e3a1cf43c8805e80c3222c08a89d680bf222c4eb89cd07a225ba02ec2a1089a086a01dc0c10076017479a8083001e017c1598061010e05f4064809303fe34aa049cce71b2e058c28482a5030633c2043cd970192058c043817d19cd021e6d88505081a0a92030c31d1e6a001404e800f1e9d017e44584f509d207ac0f88d750ac6060c3658107109e214c638884880bb073c05a403b9116073c00780b5012500c60028234805b0014504829513e1000e16c8003037203ac01689130916063c382402d800a275a001c0050006007c47f4003800a253a000c193000201740168213037a000c271851103820e2c0df83a11ea207ca001c02d000206f420885a90426017410481310c361d3c7a68759000607041c581bf074201a40f9845b00623d92001c02d0c363d9c32e8653033e017c0f781bf00c20762000c21300060fec2018001010e00ea000c00100ba00b40f280d503e5000e00187430d9e0512001c4bd097e021c1ef83dd0006136c1af40878eda1b440a2405d838e084c01683a5038205241c6820d037d00ee2d180d307c900c6216865f03d100b60a081a5038e069c0168031037a084c2068001006f00e47b840318802084a016c213034e069401881c10282) (q (ReplayFast.packedGroup 5 0x4fc04840098c360b7a003cd9700020fe40028ce719e210347ad8db08003001c0008ce71a46057a003c00119ce00142098007027e040c0068174800f04fc00280d706962de4124400182123144003812f1b1e188c0028d97011e00246d8800b011e00146288daf000208bc6c340098a4207b420885a90afe0b6c2868119036a0c22003c00518a200a400a86eb000e03bc0678d87011e08bc0af4007800a002462880291b62005c3a486dd0e861b3c28787471b2e07ac002834d1b42361c02280e10b6a015400382b71d02354c0338d5d081e10941f94007800a36c46cb834d1b0e16d46288da1008a14141a780150dd61e7401483d9174a363c1aa821f01da001c06680cb1aa606ec290828f0a6e006c0f08a470e1a1a8c30086031d82025c0108367012a01ec018402187b21094215836107e6110c3b984470f12134c4bb401b808a13742ce836b06d210ac04a87770055005600a87451a5607e46cb40158e8a314401480151b62005e0ab8d96802b0014004c4110b5217bc0124005800a00246d8841b004d002600485b9000a005c00a8ce6802f10746d68c511a5608946c786231b2e0e840478daf0017036c39840098b72005400d4005800a005c6734005805a023c6d580051b6200b40af85e91b2e100400580391a56008438086450442002404c804c8017030408b800b02bd00b600b801b9a46339a00bc015000b001420f8ce7002e145473f801a800b31446c7815f043e186c6a980050b563cf2002c5151d8202f4002402780322d4402340259656019a00dcb2d06c5005e6d080150c3614346cb8dab0806034462880351a56078c28480b31ac20a94636812902c601dc0478c951d82003c06d8f5701ce09dc30e40159b2e36ac20180d118a200d46d885050b3e042469581e3002a138c2858da118da1be4059819d043200cc02b823d061a361a00acdb11b5631446cb8505002a006c0848d2b05b2167c20180d100421be46b0821900a6023c0198ec11b0e02e400780170586248200dcd971b56100c0688c5106aa363a00ac6010c4602146c7400988423c7c0a740058a4207b405780c48007002478b8009000a09fc73b80028013001400a89d9001e000c00489e107b50026001805b000a253c00180510012003c00288ff001e0f6c02982ed0036000c3638317001e02c418780db0459006e0018319000a2774001805b00a2001409386a300a60bb400286c7062e262c02d805103160a444eb82fb0bfa04ac0b881550096393c3c687890b7e0654086810f0402275438c877b016e16240178228802b001400a898b004a000c363818b015600340ba8598802b010c0b1808b0086) (ReplayFast.packedGroup 4 0x3000a002c0068007001e1114009814710c6000412181a303b6002407b830101b9003e00280130016001c0a38e330d2e218c000800d023a045c0b4845b0866090c0d181db001211c4227862301ba03c41e7816c800f0014005800d1ede045a002c005024a0062002c005001e03040008007023a35d40c883490241001600a8e3f030e004400285410356008a00ac001023a045c6ba80df06f213c400a827b08861274183828b05750056000811d0b8e045c0c880a11aea13c4271837900d2037c1fb859904621b1c09180dd008200f408c828a8027000400f8011088e112c005800d023a045c00a85290a5e38a4009828f0d720dcc25740158002112c00f81e68027007c00684e509da004422385771c520fdc35c81830025003601f8e3e80170064023803f1cb900261fb8533012e2d640538e29035a1b1c23182fe800f001c0078210800f04040038319003e19bc1ba831b10c219ac0ac800b0276003c2a78e5d1d12090c1a18a1500f2002412c808d14c2007452540078202001c25181008017030400f81591f15002603c8423009d001e006831e800b14a40b24001800a00046cb8007001636b420380091b61002e0038005006e002c00280bb0045002e002800107f2001c0a6800718a200146958117082e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21588 : (runProg 6 (evenMask 217) (s21588,get4 s21588 0) p21588).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h38 h84 h86 h88 h90 h94 h100 h102 h104 h108 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21588 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4052,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,(R Z5398 u86 86),Z917,Z917⟩,⟨Z2144,(R Z6651 u104 104),Z2144,Z2144⟩,⟨Z3071,Z7814,Z3071,Z3071⟩⟩,⟨⟨Z275,(R (R Z4400 u26 26) u90 90),Z275,Z275⟩,⟨Z1190,Z5638,Z1190,Z1190⟩,⟨(R u38 Z2356 38),Z6915,(R u38 Z2356 38),(R u38 Z2356 38)⟩,(R u63 Z3241 63)⟩,⟨⟨Z507,(R Z4787 u86 86),Z507,Z507⟩,⟨(R (R Z1446 u84 84) u90 90),Z6034,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u49 Z2546 49),Z7148,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3455⟩,⟨⟨(R u94 Z716 94),Z5043,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u38 Z1925 38),Z6232,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u127 Z2850 127),Z7466,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4126 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z981 20),(R (R Z5428 u26 26) u90 90),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z2181,(R Z6731 u68 68),Z2181,Z2181⟩,(R u116 Z3115 116)⟩,⟨⟨(R u79 Z340 79),Z4464,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1259 u26 26),Z5824,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2380,Z6978,Z2380,Z2380⟩,Z3264⟩,⟨⟨(R u79 Z555 79),Z4831,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u94 (R (R Z1548 u86 86) u90 90) 94),Z6096,(R u94 (R (R Z1548 u86 86) u90 90) 94),(R u94 (R (R Z1548 u86 86) u90 90) 94)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7200,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3553⟩,⟨⟨(R u79 Z745 79),Z5165,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1941 38),(R (R Z6368 u88 88) u99 99),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u49 Z2921 49),(R (R (R Z7532 u88 88) u99 99) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4264 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1077,Z5499,Z1077,Z1077⟩,⟨(R u108 Z2278 108),(R Z6771 u68 68),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4624,(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1366,Z5855,Z1366,Z1366⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7018 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u108 Z610 108),Z4898,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R Z1629 u30 30),Z6146,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2732 113),Z7237,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3620⟩,⟨⟨(R u15 Z763 15),(R Z5323 u86 86),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2028 u99 99) u104 104),Z6446,(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨Z2977,(R Z7648 u98 98),Z2977,Z2977⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4326,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1155,(R (R Z5569 u26 26) u90 90),Z1155,Z1155⟩,⟨Z2331,(R (R Z6842 u68 68) u98 98),Z2331,Z2331⟩,(R u94 Z3216 94)⟩,⟨⟨(R u65 Z452 65),Z4684,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u20 Z1402 20),(R Z5959 u68 68),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u113 Z2525 113),Z7067,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3393⟩,⟨⟨Z669,(R (R Z4952 u26 26) u90 90),Z669,Z669⟩,⟨Z1782,Z6188,Z1782,Z1782⟩,⟨(R Z2801 u86 86),(R Z7361 u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3680⟩,⟨⟨Z811,(R Z5345 u86 86),Z811,Z811⟩,⟨Z2107,(R Z6567 u98 98),Z2107,Z2107⟩,⟨(R Z3017 u90 90),(R (R Z7750 u98 98) u104 104),(R Z3017 u90 90),(R Z3017 u90 90)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4066 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z960,(R Z5412 u86 86),Z960,Z960⟩,⟨Z2154,Z6667,Z2154,Z2154⟩,⟨(R Z3094 u44 44),(R Z7832 u104 104),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4412 u26 26) u90 90),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u20 Z1194 20),Z5732,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2360,Z6934,Z2360,Z2360⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z511 u90 90),(R Z4793 u86 86),(R Z511 u90 90),(R Z511 u90 90)⟩,⟨(R Z1470 u30 30),Z6054,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2551 49),Z7162,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3463⟩,⟨⟨(R u15 Z727 15),Z5054,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1929 38),(R Z6294 u88 88),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z2880 u52 52),(R Z7497 u88 88),(R Z2880 u52 52),(R Z2880 u52 52)⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4140,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u20 Z994 20) u52 52),Z5456,(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨Z2204,(R Z6742 u68 68),Z2204,Z2204⟩,(R u63 Z3126 63)⟩,⟨⟨(R u79 Z346 79),Z4496,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1277,Z5832,Z1277,Z1277⟩,⟨Z2387,(R (R Z6994 u98 98) u104 104),Z2387,Z2387⟩,(R u63 Z3268 63)⟩,⟨⟨Z565,Z4856,Z565,Z565⟩,⟨(R u94 (R (R Z1552 u86 86) u90 90) 94),Z6104,(R u94 (R (R Z1552 u86 86) u90 90) 94),(R u94 (R (R Z1552 u86 86) u90 90) 94)⟩,⟨(R u116 (R u100 Z2679 100) 116),(R Z7207 u88 88),(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,Z3578⟩,⟨⟨(R u79 Z749 79),Z5173,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1945 38),(R (R Z6375 u88 88) u104 104),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u113 Z2946 113),(R Z7545 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4282 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1083,(R (R Z5530 u26 26) u90 90),Z1083,Z1083⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z6791 u68 68),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3188⟩,⟨⟨Z406,Z4636,Z406,Z406⟩,⟨Z1376,Z5860,Z1376,Z1376⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7032,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z620 15),Z4914,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u94 Z1645 94),Z6162,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2743 113),(R Z7276 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3641⟩,⟨⟨(R u15 Z767 15),(R (R (R Z5327 u26 26) u86 86) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2038,(R Z6538 u98 98),Z2038,Z2038⟩,⟨(R Z2989 u26 26),Z7663,(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4344,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1174,(R (R Z5575 u26 26) u90 90),Z1174,Z1174⟩,⟨Z2343,(R Z6861 u68 68),Z2343,Z2343⟩,Z3220⟩,⟨⟨Z470,Z4708,Z470,Z470⟩,⟨(R u20 Z1412 20),(R (R Z5974 u68 68) u88 88),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R u113 Z2529 113),(R Z7089 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3412⟩,⟨⟨(R Z695 u30 30),(R (R Z4972 u26 26) u90 90),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R Z1788 u36 36),Z6202,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7387,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,Z3690⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5359 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2112,(R Z6604 u104 104),Z2112,Z2112⟩,⟨(R u63 Z3030 63),(R Z7758 u98 98),(R u63 Z3030 63),(R u63 Z3030 63)⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R (R Z5418 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 Z2165 108),Z6698,(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u116 Z3099 116)⟩,⟨⟨Z300,(R (R Z4420 u26 26) u90 90),Z300,Z300⟩,⟨Z1198,Z5742,Z1198,Z1198⟩,⟨Z2364,(R (R Z6949 u88 88) u98 98),Z2364,Z2364⟩,(R u127 Z3253 127)⟩,⟨⟨(R u15 Z518 15),(R (R Z4799 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u94 Z1481 94),Z6071,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2572 113),Z7176,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3488⟩,⟨⟨(R u15 Z732 15),Z5094,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1933 38),(R Z6323 u104 104),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2884 u52 52),(R Z7508 u88 88),(R Z2884 u52 52),(R Z2884 u52 52)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4164,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1038,Z5460,Z1038,Z1038⟩,⟨(R u108 Z2225 108),(R (R Z6750 u68 68) u88 88),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3151 127)⟩,⟨⟨Z369,Z4524,Z369,Z369⟩,⟨(R Z1286 u90 90),Z5839,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2396 u102 102),(R Z7000 u98 98),(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z587 u44 44),Z4879,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6118,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u116 (R u100 Z2687 100) 116),(R Z7213 u88 88),(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,Z3596⟩,⟨⟨(R u79 Z753 79),Z5179,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1989,(R Z6411 u98 98),Z1989,Z1989⟩,⟨(R u113 Z2955 113),(R (R Z7551 u88 88) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3854⟩⟩,⟨⟨⟨(R u20 Z155 20),(R Z4296 u86 86),(R u20 Z155 20),(R u20 Z155 20)⟩,⟨Z1092,(R (R Z5539 u26 26) u90 90),Z1092,Z1092⟩,⟨Z2300,(R (R (R Z6799 u68 68) u88 88) u104 104),Z2300,Z2300⟩,(R Z3203 u30 30)⟩,⟨⟨(R u1 Z415 1),Z4656,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,Z5879,Z1389,Z1389⟩,⟨Z2478,Z7038,Z2478,Z2478⟩,Z3320⟩,⟨⟨(R u79 Z645 79),(R Z4939 u86 86),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6174,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2767 38),(R (R Z7310 u88 88) u98 98),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3647⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5333 u26 26) u86 86) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u38 Z2045 38),(R (R Z6544 u98 98) u104 104),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3003,Z7677,Z3003,Z3003⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4356,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1180 u88 88),(R (R Z5581 u26 26) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2348,(R Z6887 u88 88),Z2348,Z2348⟩,Z3224⟩,⟨⟨(R Z484 u26 26),Z4716,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1427,(R (R Z5992 u68 68) u98 98),Z1427,Z1427⟩,⟨(R u113 Z2534 113),(R Z7108 u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3432⟩,⟨⟨(R u94 Z705 94),Z5008,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨Z1897,(R Z6208 u104 104),Z1897,Z1897⟩,⟨(R u63 Z2826 63),(R (R Z7404 u88 88) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3706⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5369 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2131,Z6623,Z2131,Z2131⟩,⟨(R u127 Z3050 127),(R Z7793 u99 99),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4108,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z973 20),(R (R Z5424 u26 26) u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2172,Z6712,Z2172,Z2172⟩,(R u108 Z3109 108)⟩,⟨⟨(R u79 Z328 79),Z4452,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1202,Z5817,Z1202,Z1202⟩,⟨(R u38 Z2368 38),(R Z6957 u88 88),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z543 79),(R (R Z4819 u26 26) u90 90),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u94 Z1530 94),Z6086,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u49 Z2609 49),(R Z7188 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3510⟩,⟨⟨(R u15 Z741 15),Z5120,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1937 38),(R Z6356 u88 88),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7525 u88 88) u98 98),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4188,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1071 u86 86),Z5483,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u108 Z2274 108),(R Z6762 u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u127 Z3162 127)⟩,⟨⟨Z377,Z4540,Z377,Z377⟩,⟨Z1355,Z5843,Z1355,Z1355⟩,⟨Z2401,Z7012,Z2401,Z2401⟩,(R u127 Z3292 127)⟩,⟨⟨(R u108 Z595 108),Z4886,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6139,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2707 49),Z7230,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3616⟩,⟨⟨(R u15 Z759 15),(R Z5315 u86 86),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2019,(R Z6424 u104 104),Z2019,Z2019⟩,⟨Z2965,(R Z7563 u88 88),Z2965,Z2965⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4310 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1129,(R (R Z5563 u26 26) u90 90),Z1129,Z1129⟩,⟨Z2321,(R (R Z6805 u68 68) u88 88),Z2321,Z2321⟩,(R u94 Z3212 94)⟩,⟨⟨(R u65 Z446 65),Z4672,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R Z5915 u98 98),Z1394,Z1394⟩,⟨(R u49 Z2509 49),Z7052,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3335⟩,⟨⟨(R u79 Z656 79),(R Z4945 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6179 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u38 Z2773 38),(R Z7354 u98 98),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3665⟩,⟨⟨(R u79 Z791 79),(R (R (R Z5337 u26 26) u86 86) u90 90),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2083,(R Z6556 u98 98),Z2083,Z2083⟩,⟨(R Z3013 u90 90),(R Z7742 u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩,(R (R Z3919 u26 26) u90 90)⟩⟩,⟨⟨⟨Z261,(R (R Z4374 u26 26) u90 90),Z261,Z261⟩,⟨Z1185,(R (R Z5586 u26 26) u90 90),Z1185,Z1185⟩,⟨Z2352,(R Z6903 u88 88),Z2352,Z2352⟩,(R u63 Z3235 63)⟩,⟨⟨Z496,Z4740,Z496,Z496⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6023 u68 68),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u113 Z2538 113),(R Z7131 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3439⟩,⟨⟨(R u94 Z711 94),Z5036,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R Z1919 u102 102),Z6226,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2841 127),(R Z7427 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3722⟩,⟨⟨(R (R (R Z911 u84 84) u86 86) u90 90),(R Z5390 u86 86),(R (R (R Z911 u84 84) u86 86) u90 90),(R (R (R Z911 u84 84) u86 86) u90 90)⟩,⟨Z2136,(R Z6639 u104 104),Z2136,Z2136⟩,⟨(R u127 Z3061 127),(R Z7802 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4058 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z922 20),(R Z5399 u86 86),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z2145,(R Z6652 u104 104),Z2145,Z2145⟩,⟨Z3075,Z7817,Z3075,Z3075⟩⟩,⟨⟨Z284,(R (R Z4404 u26 26) u90 90),Z284,Z284⟩,⟨Z1191,Z5688,Z1191,Z1191⟩,⟨(R u38 Z2357 38),Z6916,(R u38 Z2357 38),(R u38 Z2357 38)⟩,(R u63 Z3242 63)⟩,⟨⟨(R Z508 u90 90),(R Z4788 u86 86),(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1447,Z6036,Z1447,Z1447⟩,⟨(R u49 Z2548 49),Z7151,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3456⟩,⟨⟨(R u94 Z717 94),Z5045,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u38 Z1926 38),(R Z6238 u88 88),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2852 127),(R Z7472 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4132,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z982 20),(R (R Z5429 u26 26) u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2187 u98 98),(R Z6732 u68 68),(R Z2187 u98 98),(R Z2187 u98 98)⟩,(R u116 (R u108 Z3117 108) 116)⟩,⟨⟨(R u79 Z341 79),Z4468,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1260 u26 26),Z5826,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2381,Z6980,Z2381,Z2381⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z556 79),Z4851,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z6098,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u113 Z2633 113),(R Z7202 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3561⟩,⟨⟨(R u79 Z746 79),Z5166,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1942 38),(R Z6372 u88 88),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2932 49),(R (R Z7539 u88 88) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4268 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1079,(R (R Z5510 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u108 (R u100 Z2279 100) 108),(R (R Z6772 u68 68) u104 104),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3175⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4628,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1369,Z5857,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7020 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z612 u68 68),Z4899,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R Z1630 u30 30),Z6147,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u113 Z2733 113),(R Z7249 u98 98),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3632⟩,⟨⟨(R u15 Z764 15),(R Z5324 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u38 Z2032 38),(R Z6455 u98 98),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2979,(R Z7650 u98 98),Z2979,Z2979⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4328,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,(R (R Z5570 u26 26) u90 90),Z1167,Z1167⟩,⟨Z2338,(R (R Z6846 u68 68) u98 98),Z2338,Z2338⟩,Z3217⟩,⟨⟨Z455,Z4692,Z455,Z455⟩,⟨(R u20 Z1403 20),(R Z5962 u68 68),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2526 113),Z7080,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3395⟩,⟨⟨Z671,Z4955,Z671,Z671⟩,⟨Z1784,(R Z6194 u98 98),Z1784,Z1784⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z7370 u104 104),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,Z3682⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5348 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2108,(R Z6568 u98 98),Z2108,Z2108⟩,⟨Z3018,(R (R Z7752 u98 98) u104 104),Z3018,Z3018⟩,(R (R Z3994 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4068 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z5413 u86 86),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2155,Z6668,Z2155,Z2155⟩,⟨(R (R Z3095 u44 44) u52 52),Z7839,(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4413 u26 26) u90 90),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u20 Z1195 20),Z5736,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2361,Z6944,Z2361,Z2361⟩,(R u127 Z3249 127)⟩,⟨⟨Z512,(R Z4796 u86 86),Z512,Z512⟩,⟨(R Z1471 u30 30),(R Z6062 u98 98),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u116 (R u113 Z2568 113) 116),Z7169,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3464⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5074 u26 26) u86 86) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1930 38),Z6298,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2881 u52 52),(R (R Z7502 u88 88) u98 98),(R Z2881 u52 52),(R Z2881 u52 52)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4144,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1023,Z5457,Z1023,Z1023⟩,⟨(R Z2212 u44 44),(R Z6747 u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3127 63)⟩,⟨⟨Z349,Z4498,Z349,Z349⟩,⟨(R Z1282 u90 90),Z5833,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2390,(R Z6995 u98 98),Z2390,Z2390⟩,(R u63 Z3269 63)⟩,⟨⟨Z567,Z4857,Z567,Z567⟩,⟨Z1553,Z6110,Z1553,Z1553⟩,⟨(R u116 (R u100 Z2681 100) 116),(R (R Z7208 u88 88) u104 104),(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,Z3579⟩,⟨⟨(R u79 Z750 79),Z5174,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1948 38),(R Z6380 u88 88),(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u113 Z2947 113),(R (R Z7546 u88 88) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4284 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1086,(R (R Z5535 u26 26) u90 90),Z1086,Z1086⟩,⟨(R u108 (R u100 Z2286 100) 108),(R (R Z6793 u68 68) u88 88),(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,Z3198⟩,⟨⟨(R u1 Z408 1),Z4638,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1377,Z5862,Z1377,Z1377⟩,⟨(R Z2475 u44 44),Z7033,(R Z2475 u44 44),(R Z2475 u44 44)⟩,Z3316⟩,⟨⟨(R u15 Z621 15),Z4917,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1657 u88 88),Z6163,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2744 113),Z7292,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3642⟩,⟨⟨(R u15 Z768 15),(R (R (R Z5328 u26 26) u86 86) u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2039,(R Z6539 u98 98),Z2039,Z2039⟩,⟨(R Z2990 u26 26),Z7665,(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4348,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1176 u88 88),(R (R Z5577 u26 26) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2344,(R (R Z6867 u68 68) u104 104),Z2344,Z2344⟩,(R u94 Z3221 94)⟩,⟨⟨Z472,Z4710,Z472,Z472⟩,⟨Z1413,(R Z5982 u68 68),Z1413,Z1413⟩,⟨(R u113 Z2530 113),(R Z7091 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3417⟩,⟨⟨(R Z696 u30 30),(R (R Z4973 u26 26) u90 90),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1789 u36 36),Z6204,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2806,Z7394,Z2806,Z2806⟩,Z3697⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5365 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2115,Z6607,Z2115,Z2115⟩,⟨(R u63 Z3037 63),(R Z7764 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4098,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R (R Z5419 u26 26) u90 90),Z969,Z969⟩,⟨(R u108 Z2166 108),Z6699,(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u116 (R u108 Z3105 108) 116)⟩,⟨⟨(R u15 Z308 15),Z4428,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u20 Z1199 20),Z5743,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u38 Z2365 38),(R Z6951 u88 88),(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u15 Z519 15),Z4802,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u94 Z1482 94),(R Z6075 u104 104),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2574 113),(R Z7178 u98 98),(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3493⟩,⟨⟨(R u15 Z734 15),Z5095,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1934 38),Z6342,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2885 u52 52),(R Z7510 u88 88),(R Z2885 u52 52),(R Z2885 u52 52)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4168,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1063,Z5462,Z1063,Z1063⟩,⟨(R Z2241 u99 99),(R Z6752 u68 68),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u127 Z3152 127)⟩,⟨⟨Z372,Z4528,Z372,Z372⟩,⟨Z1287,Z5840,Z1287,Z1287⟩,⟨(R Z2398 u102 102),(R Z7008 u99 99),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z588 u44 44),Z4880,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6131 u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R u100 Z2690 100) 116),(R Z7214 u88 88),(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,Z3613⟩,⟨⟨(R u79 Z754 79),Z5181,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1990,(R Z6412 u98 98),Z1990,Z1990⟩,⟨(R u113 Z2956 113),(R Z7553 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4298 u86 86),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1095,(R (R Z5540 u26 26) u90 90),Z1095,Z1095⟩,⟨Z2316,(R (R Z6800 u68 68) u88 88),Z2316,Z2316⟩,Z3208⟩,⟨⟨(R u1 Z426 1),Z4658,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,Z5883,Z1390,Z1390⟩,⟨(R Z2479 u44 44),(R Z7039 u88 88),(R Z2479 u44 44),(R Z2479 u44 44)⟩,Z3324⟩,⟨⟨(R u79 Z646 79),(R Z4940 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6176,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2768,(R (R Z7313 u88 88) u104 104),Z2768,Z2768⟩,Z3649⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5334 u26 26) u86 86) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u38 Z2046 38),(R Z6547 u98 98),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z3005,Z7683,Z3005,Z3005⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4360,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1181,(R (R Z5582 u26 26) u90 90),Z1181,Z1181⟩,⟨Z2349,(R Z6891 u98 98),Z2349,Z2349⟩,(R u63 Z3232 63)⟩,⟨⟨(R Z485 u26 26),Z4720,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1430,(R (R Z5995 u68 68) u99 99),Z1430,Z1430⟩,⟨(R u113 Z2535 113),Z7112,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3433⟩,⟨⟨(R u94 Z707 94),Z5009,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨Z1911,Z6210,Z1911,Z1911⟩,⟨(R u127 Z2834 127),(R Z7407 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3716⟩,⟨⟨(R u20 Z876 20),(R Z5370 u86 86),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z2133,Z6627,Z2133,Z2133⟩,⟨(R u127 Z3051 127),(R Z7797 u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4112,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z975 20),(R (R Z5425 u26 26) u90 90),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨(R u108 Z2174 108),(R Z6714 u68 68),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u116 (R u108 Z3111 108) 116)⟩,⟨⟨(R u79 Z331 79),Z4454,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1235,Z5819,Z1235,Z1235⟩,⟨Z2375,(R Z6958 u88 88),Z2375,Z2375⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z544 79),(R (R Z4822 u26 26) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u94 Z1536 94),Z6087,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2610 49),Z7190,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3528⟩,⟨⟨(R u79 Z742 79),Z5131,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1938 38),(R (R Z6362 u88 88) u98 98),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨Z2912,(R (R Z7527 u88 88) u98 98),Z2912,Z2912⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4258 u26 26) u86 86) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u86 86),Z5487,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2275 108),(R (R Z6765 u68 68) u88 88),(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u127 Z3163 127)⟩,⟨⟨Z379,Z4544,Z379,Z379⟩,⟨Z1356,Z5845,Z1356,Z1356⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7014,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u108 Z601 108),Z4890,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6142 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2719 49),(R Z7231 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3617⟩,⟨⟨(R u15 Z760 15),(R Z5319 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6426,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z2968,Z7629,Z2968,Z2968⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4314 u26 26) u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1130,(R (R Z5564 u26 26) u90 90),Z1130,Z1130⟩,⟨Z2326,(R (R Z6822 u68 68) u104 104),Z2326,Z2326⟩,(R u94 Z3213 94)⟩,⟨⟨(R u65 Z447 65),Z4676,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1399 20),Z5939,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u49 Z2511 49),(R Z7054 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3341⟩,⟨⟨(R u79 Z657 79),(R Z4948 u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u38 Z1729 38),Z6182,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2781,(R (R Z7355 u98 98) u104 104),Z2781,Z2781⟩,Z3671⟩,⟨⟨(R u79 Z792 79),(R (R (R Z5338 u26 26) u86 86) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2084,(R Z6562 u98 98),Z2084,Z2084⟩,⟨(R Z3014 u90 90),(R Z7744 u98 98),(R Z3014 u90 90),(R Z3014 u90 90)⟩,Z3959⟩⟩,⟨⟨⟨(R u38 Z262 38),(R (R Z4380 u26 26) u90 90),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u20 Z1187 20),Z5591,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u38 Z2353 38),Z6905,(R u38 Z2353 38),(R u38 Z2353 38)⟩,(R u63 Z3237 63)⟩,⟨⟨Z498,Z4748,Z498,Z498⟩,⟨(R Z1443 u90 90),(R Z6024 u68 68),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2539 113),(R Z7133 u98 98),(R u113 Z2539 113),(R u113 Z2539 113)⟩,Z3451⟩,⟨⟨(R u94 Z713 94),Z5038,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1920 u102 102),Z6227,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2846 127),Z7432,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3733⟩,⟨⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z5393 u86 86),(R (R (R Z912 u84 84) u86 86) u90 90),(R (R (R Z912 u84 84) u86 86) u90 90)⟩,⟨Z2141,(R Z6640 u104 104),Z2141,Z2141⟩,⟨(R u127 Z3062 127),Z7804,(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4060 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u20 Z924 20),(R Z5400 u86 86),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z2146,Z6658,Z2146,Z2146⟩,⟨(R (R Z3092 u44 44) u52 52),(R Z7822 u104 104),(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4408 u26 26) u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1192,Z5726,Z1192,Z1192⟩,⟨Z2358,(R Z6918 u88 88),Z2358,Z2358⟩,(R u63 Z3244 63)⟩,⟨⟨(R Z509 u90 90),(R Z4791 u86 86),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1464,(R Z6046 u88 88),Z1464,Z1464⟩,⟨(R u49 Z2549 49),(R Z7157 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3458⟩,⟨⟨Z719,Z5046,Z719,Z719⟩,⟨(R u38 Z1927 38),Z6246,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z2855,Z7485,Z2855,Z2855⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4134 u26 26) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z984 20),(R (R Z5430 u26 26) u90 90),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2189,(R (R Z6734 u68 68) u88 88),Z2189,Z2189⟩,Z3124⟩,⟨⟨(R u79 Z343 79),Z4472,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1273,Z5827,Z1273,Z1273⟩,⟨Z2384,(R (R Z6992 u98 98) u99 99),Z2384,Z2384⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z557 79),Z4854,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z6099,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u113 Z2635 113),(R Z7203 u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3572⟩,⟨⟨(R u79 Z747 79),Z5168,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1943 38),(R (R Z6373 u88 88) u104 104),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2940 113),(R Z7542 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4270 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1080,(R (R Z5514 u26 26) u90 90),Z1080,Z1080⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z6777 u68 68),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3177⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z4632,(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1371,Z5858,Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7021 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3298 127)⟩,⟨⟨Z618,Z4901,Z618,Z618⟩,⟨Z1631,Z6154,Z1631,Z1631⟩,⟨(R u113 Z2738 113),(R Z7255 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3637⟩,⟨⟨(R u15 Z765 15),(R Z5325 u86 86),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u38 Z2033 38),(R (R Z6535 u98 98) u99 99),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2982,(R Z7651 u98 98),Z2982,Z2982⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4338,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1168,(R (R Z5572 u26 26) u90 90),Z1168,Z1168⟩,⟨Z2340,(R (R Z6847 u68 68) u98 98),Z2340,Z2340⟩,(R u94 Z3218 94)⟩,⟨⟨Z459,Z4696,Z459,Z459⟩,⟨Z1404,(R Z5964 u68 68),Z1404,Z1404⟩,⟨(R u113 Z2527 113),(R (R Z7085 u88 88) u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3397⟩,⟨⟨Z693,(R (R Z4966 u26 26) u90 90),Z693,Z693⟩,⟨(R Z1786 u36 36),(R Z6196 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2803 u86 86) u102 102),Z7375,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,Z3684⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5349 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2109,(R (R Z6575 u99 99) u104 104),Z2109,Z2109⟩,⟨(R u63 Z3024 63),(R (R Z7753 u98 98) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R (R Z3996 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4072,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z965 u84 84),(R Z5414 u86 86),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2156,Z6671,Z2156,Z2156⟩,⟨(R (R Z3096 u44 44) u52 52),Z7851,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R (R Z4414 u26 26) u90 90),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1196,Z5738,Z1196,Z1196⟩,⟨(R u38 Z2362 38),(R Z6946 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R u127 Z3250 127)⟩,⟨⟨(R u15 Z513 15),(R Z4797 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u94 Z1478 94),(R Z6063 u98 98),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u116 (R u113 Z2569 113) 116),Z7173,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3465⟩,⟨⟨(R u15 Z730 15),(R (R Z5088 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1931 38),(R Z6310 u98 98),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2882 u52 52),(R Z7504 u88 88),(R Z2882 u52 52),(R Z2882 u52 52)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4148,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1025,Z5458,Z1025,Z1025⟩,⟨(R u108 Z2218 108),(R Z6748 u68 68),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u63 Z3128 63)⟩,⟨⟨Z353,Z4500,Z353,Z353⟩,⟨(R Z1283 u90 90),Z5834,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2393,(R Z6997 u98 98),Z2393,Z2393⟩,(R u63 Z3270 63)⟩,⟨⟨Z576,Z4858,Z576,Z576⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6114 u88 88),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 Z2684 116),(R Z7209 u88 88),(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3589⟩,⟨⟨(R u79 Z751 79),Z5175,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1950 38),(R Z6394 u88 88),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u113 Z2952 113),(R (R Z7548 u88 88) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3847⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),(R Z4288 u86 86),(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨Z1088,(R (R Z5536 u26 26) u90 90),Z1088,Z1088⟩,⟨(R u108 (R u100 Z2288 100) 108),(R (R Z6794 u68 68) u88 88),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,(R Z3200 u30 30)⟩,⟨⟨(R u1 Z411 1),Z4640,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1387,Z5863,Z1387,Z1387⟩,⟨(R Z2476 u44 44),Z7036,(R Z2476 u44 44),(R Z2476 u44 44)⟩,Z3317⟩,⟨⟨(R u15 Z622 15),(R Z4937 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1659,Z6166,Z1659,Z1659⟩,⟨(R u113 Z2745 113),(R Z7293 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3644⟩,⟨⟨(R u79 Z785 79),(R (R (R Z5329 u26 26) u86 86) u90 90),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2040,(R Z6540 u98 98),Z2040,Z2040⟩,⟨Z2994,(R Z7669 u104 104),Z2994,Z2994⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4352,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1177 u88 88),(R (R Z5579 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2345,(R Z6873 u68 68),Z2345,Z2345⟩,(R u94 Z3222 94)⟩,⟨⟨(R Z482 u26 26),Z4712,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u20 Z1414 20),(R Z5984 u68 68),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u113 Z2531 113),(R Z7093 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3418⟩,⟨⟨(R Z697 u30 30),(R (R Z4975 u26 26) u90 90),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1871,(R Z6206 u104 104),Z1871,Z1871⟩,⟨(R u63 Z2814 63),(R Z7399 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3699⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5366 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2121,Z6615,Z2121,Z2121⟩,⟨(R u127 Z3045 127),(R Z7765 u98 98),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4100,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u20 Z971 20),(R (R Z5420 u26 26) u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2168,Z6710,Z2168,Z2168⟩,(R u116 Z3106 116)⟩,⟨⟨(R u15 Z309 15),Z4440,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u20 Z1200 20),Z5748,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u38 Z2366 38),(R (R Z6952 u88 88) u104 104),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u15 Z531 15),Z4811,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1499,(R Z6076 u104 104),Z1499,Z1499⟩,⟨(R u113 Z2576 113),(R Z7181 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3495⟩,⟨⟨(R u15 Z735 15),Z5098,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1935 38),Z6346,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u116 Z2886 116),(R (R Z7523 u88 88) u98 98),(R u116 Z2886 116),(R u116 Z2886 116)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4172,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1064,Z5463,Z1064,Z1064⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R Z6754 u68 68) u98 98),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,(R u127 Z3153 127)⟩,⟨⟨Z374,Z4532,Z374,Z374⟩,⟨Z1341,Z5841,Z1341,Z1341⟩,⟨(R Z2399 u102 102),(R Z7009 u104 104),(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z590 u44 44),Z4881,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6132 u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u116 (R Z2695 u84 84) 116),(R Z7228 u98 98),(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,Z3614⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5313 u26 26) u86 86) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2001,(R Z6422 u104 104),Z2001,Z2001⟩,⟨(R u113 Z2958 113),(R Z7556 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3860⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4300 u86 86),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z1098 u30 30),(R (R Z5559 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2318,(R (R Z6802 u68 68) u88 88),Z2318,Z2318⟩,(R u94 Z3210 94)⟩,⟨⟨(R u65 Z440 65),Z4660,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,Z5886,Z1392,Z1392⟩,⟨(R u108 Z2492 108),Z7041,(R u108 Z2492 108),(R u108 Z2492 108)⟩,Z3325⟩,⟨⟨(R u79 Z647 79),(R Z4941 u86 86),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6177 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u38 Z2769 38),(R Z7318 u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3651⟩,⟨⟨(R u79 Z789 79),(R (R (R Z5335 u26 26) u86 86) u90 90),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2050,(R Z6548 u98 98),Z2050,Z2050⟩,⟨Z3008,(R (R Z7740 u98 98) u99 99),Z3008,Z3008⟩,Z3884⟩⟩,⟨⟨⟨Z247,(R (R Z4370 u26 26) u90 90),Z247,Z247⟩,⟨(R u20 Z1183 20),(R (R Z5583 u26 26) u90 90),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u38 Z2350 38),Z6899,(R u38 Z2350 38),(R u38 Z2350 38)⟩,(R u63 Z3233 63)⟩,⟨⟨Z486,Z4724,Z486,Z486⟩,⟨Z1439,(R Z6000 u68 68),Z1439,Z1439⟩,⟨(R u113 Z2536 113),Z7117,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3434⟩,⟨⟨Z708,Z5030,Z708,Z708⟩,⟨Z1912,Z6212,Z1912,Z1912⟩,⟨(R u127 Z2837 127),(R Z7409 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3718⟩,⟨⟨(R u20 Z877 20),(R Z5371 u86 86),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z2134,(R Z6631 u104 104),Z2134,Z2134⟩,⟨(R u127 Z3056 127),(R Z7799 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4116,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z976 20),(R (R Z5426 u26 26) u90 90),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u108 Z2175 108),(R Z6719 u68 68),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u108 Z3113 108)⟩,⟨⟨(R u79 Z334 79),Z4456,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1248,Z5820,Z1248,Z1248⟩,⟨Z2377,(R Z6972 u98 98),Z2377,Z2377⟩,(R u127 Z3262 127)⟩,⟨⟨(R u79 Z550 79),(R (R Z4823 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u94 Z1542 94),Z6088,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z7195 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3531⟩,⟨⟨(R u79 Z743 79),Z5141,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1939 38),(R (R Z6363 u88 88) u98 98),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2914 49),(R (R Z7529 u88 88) u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4260 u26 26) u86 86) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1074 u86 86),Z5489,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z6767 u68 68),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,(R u127 Z3164 127)⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4548,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1363,Z5848,Z1363,Z1363⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7015,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u108 Z604 108),Z4892,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1606,(R Z6143 u104 104),Z1606,Z1606⟩,⟨(R u113 Z2727 113),Z7234,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3618⟩,⟨⟨(R u15 Z761 15),(R Z5320 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2025 u99 99) u104 104),Z6434,(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨Z2971,(R Z7644 u98 98),Z2971,Z2971⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4316 u26 26) u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1153,(R (R Z5566 u26 26) u90 90),Z1153,Z1153⟩,⟨Z2329,(R (R Z6840 u68 68) u98 98),Z2329,Z2329⟩,Z3214⟩,⟨⟨(R u65 Z449 65),Z4678,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1400,Z5947,Z1400,Z1400⟩,⟨(R u49 Z2515 49),(R Z7058 u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3359⟩,⟨⟨(R u79 Z659 79),(R Z4949 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1730 38),Z6184,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨Z2790,(R Z7356 u98 98),Z2790,Z2790⟩,Z3672⟩,⟨⟨(R u79 Z793 79),(R (R (R Z5339 u26 26) u86 86) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2104,(R Z6563 u98 98),Z2104,Z2104⟩,⟨(R Z3015 u90 90),(R Z7746 u98 98),(R Z3015 u90 90),(R Z3015 u90 90)⟩,Z3980⟩⟩,⟨⟨⟨(R u38 Z263 38),(R (R Z4392 u26 26) u90 90),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u20 Z1188 20),Z5628,(R u20 Z1188 20),(R u20 Z1188 20)⟩,⟨Z2354,(R Z6907 u98 98),Z2354,Z2354⟩,(R u63 Z3238 63)⟩,⟨⟨Z500,(R Z4784 u86 86),Z500,Z500⟩,⟨(R (R Z1444 u84 84) u90 90),Z6030,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u113 Z2540 113),(R Z7136 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3452⟩,⟨⟨(R u94 Z714 94),Z5040,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1922 u102 102),Z6230,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2847 127),(R Z7449 u98 98),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3735⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5394 u86 86),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2142,(R Z6647 u104 104),Z2142,Z2142⟩,⟨(R u127 Z3063 127),Z7807,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4064,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,(R Z5402 u86 86),Z935,Z935⟩,⟨Z2153,Z6659,Z2153,Z2153⟩,⟨(R Z3093 u52 52),(R Z7828 u104 104),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4410 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u20 Z1193 20),Z5728,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u38 Z2359 38),(R Z6932 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,(R u63 Z3247 63)⟩,⟨⟨(R Z510 u90 90),(R Z4792 u86 86),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1465,(R Z6048 u88 88),Z1465,Z1465⟩,⟨(R u49 Z2550 49),Z7159,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3460⟩,⟨⟨(R u15 Z726 15),Z5052,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1928 38),(R Z6255 u98 98),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2875,(R (R Z7494 u88 88) u104 104),Z2875,Z2875⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4136 u26 26) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z987 20),Z5436,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z2203,(R (R Z6738 u68 68) u98 98),Z2203,Z2203⟩,(R u63 Z3125 63)⟩,⟨⟨(R u79 Z344 79),Z4484,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1274,Z5828,Z1274,Z1274⟩,⟨Z2386,(R Z6993 u98 98),Z2386,Z2386⟩,(R u63 Z3267 63)⟩,⟨⟨Z562,Z4855,Z562,Z562⟩,⟨(R u94 (R (R Z1551 u86 86) u90 90) 94),Z6102,(R u94 (R (R Z1551 u86 86) u90 90) 94),(R u94 (R (R Z1551 u86 86) u90 90) 94)⟩,⟨(R u116 Z2678 116),(R (R Z7205 u88 88) u98 98),(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3575⟩,⟨⟨(R u79 Z748 79),Z5172,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1944 38),(R (R Z6374 u88 88) u104 104),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2943 113),(R Z7544 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4272 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1082,(R (R Z5519 u26 26) u90 90),Z1082,Z1082⟩,⟨(R u108 (R u100 Z2283 100) 108),(R (R Z6779 u68 68) u88 88),(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,Z3182⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),Z4634,(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1375,Z5859,Z1375,Z1375⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7023,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z619 15),Z4910,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u94 Z1644 94),Z6155,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u113 Z2739 113),(R Z7256 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3639⟩,⟨⟨(R u15 Z766 15),(R Z5326 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z2034 38),(R (R Z6536 u98 98) u99 99),(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2986,(R Z7658 u99 99),Z2986,Z2986⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4340,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1171,(R (R Z5573 u26 26) u90 90),Z1171,Z1171⟩,⟨Z2342,(R (R Z6856 u68 68) u104 104),Z2342,Z2342⟩,(R u94 Z3219 94)⟩,⟨⟨Z460,Z4700,Z460,Z460⟩,⟨(R u20 Z1411 20),(R Z5970 u68 68),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u113 Z2528 113),(R (R Z7088 u88 88) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3399⟩,⟨⟨(R Z694 u30 30),(R (R Z4968 u26 26) u90 90),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R Z1787 u36 36),(R Z6200 u99 99),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7381 u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,Z3686⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5350 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2110,(R Z6603 u104 104),Z2110,Z2110⟩,⟨(R u63 Z3025 63),(R Z7755 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4080,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z5415 u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z2163 108),Z6695,(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R (R Z3097 u44 44) u52 52)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4415 u26 26) u90 90),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1197,Z5739,Z1197,Z1197⟩,⟨(R u38 Z2363 38),(R Z6947 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u15 Z517 15),(R Z4798 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u94 Z1480 94),(R Z6064 u98 98),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z7174 u88 88),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3467⟩,⟨⟨(R u15 Z731 15),Z5091,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1932 38),(R Z6311 u98 98),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2883,(R (R Z7505 u88 88) u104 104),Z2883,Z2883⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4160,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1027,Z5459,Z1027,Z1027⟩,⟨(R u108 Z2219 108),(R Z6749 u68 68),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u63 Z3140 63)⟩,⟨⟨Z366,Z4512,Z366,Z366⟩,⟨(R Z1285 u90 90),Z5838,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2395 u102 102),(R Z6999 u98 98),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u63 Z3271 63)⟩,⟨⟨Z579,Z4876,Z579,Z579⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6116 u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u116 (R u100 Z2685 100) 116),(R Z7211 u88 88),(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,Z3593⟩,⟨⟨(R u79 Z752 79),Z5176,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1978,(R Z6398 u88 88),Z1978,Z1978⟩,⟨(R u113 Z2953 113),(R (R Z7550 u88 88) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3848⟩⟩,⟨⟨⟨(R u20 Z149 20),(R Z4294 u86 86),(R u20 Z149 20),(R u20 Z149 20)⟩,⟨Z1089,(R (R Z5538 u26 26) u90 90),Z1089,Z1089⟩,⟨(R u108 Z2291 108),(R (R (R Z6796 u68 68) u88 88) u98 98),(R u108 Z2291 108),(R u108 Z2291 108)⟩,(R Z3201 u30 30)⟩,⟨⟨(R u1 Z414 1),Z4648,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z5864,Z1388,Z1388⟩,⟨(R Z2477 u44 44),Z7037,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3318⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4938 u26 26) u86 86) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6167,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2753,(R Z7308 u88 88),Z2753,Z2753⟩,Z3645⟩,⟨⟨(R u79 Z786 79),(R (R (R Z5332 u26 26) u86 86) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z2044 38),(R (R Z6543 u98 98) u104 104),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2997,(R Z7671 u104 104),Z2997,Z2997⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4354,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1179 u88 88),(R (R Z5580 u26 26) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2347,Z6884,Z2347,Z2347⟩,(R u94 Z3223 94)⟩,⟨⟨(R Z483 u26 26),Z4714,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1426,(R (R Z5991 u68 68) u98 98),Z1426,Z1426⟩,⟨(R u113 Z2532 113),(R Z7094 u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3420⟩,⟨⟨(R u94 Z703 94),(R (R Z4977 u26 26) u90 90),(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u38 Z1873 38),(R Z6207 u104 104),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2815 63),(R (R Z7401 u88 88) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3703⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5367 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2130,Z6616,Z2130,Z2130⟩,⟨(R u127 Z3049 127),(R Z7768 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4106,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z972 20),(R (R Z5423 u26 26) u90 90),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z2169,Z6711,Z2169,Z2169⟩,(R u116 Z3108 116)⟩,⟨⟨(R u15 Z320 15),Z4448,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u20 Z1201 20),Z5750,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2367,(R Z6955 u88 88),Z2367,Z2367⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z539 79),(R (R Z4815 u26 26) u90 90),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u94 Z1529 94),Z6079,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u49 Z2607 49),Z7186,(R u49 Z2607 49),(R u49 Z2607 49)⟩,Z3496⟩,⟨⟨(R u15 Z737 15),(R (R Z5113 u26 26) u90 90),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1936 38),(R Z6354 u88 88),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u116 Z2896 116),(R (R (R Z7524 u88 88) u98 98) u104 104),(R u116 Z2896 116),(R u116 Z2896 116)⟩,Z3765⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4174,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1070 u86 86),Z5481,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u108 (R u100 Z2273 100) 108),(R (R Z6757 u68 68) u104 104),(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,(R u127 Z3154 127)⟩,⟨⟨Z375,Z4536,Z375,Z375⟩,⟨Z1343,Z5842,Z1343,Z1343⟩,⟨(R Z2400 u102 102),Z7010,(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3291 127)⟩,⟨⟨Z594,Z4883,Z594,Z594⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6138,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2700,(R Z7229 u99 99),Z2700,Z2700⟩,Z3615⟩,⟨⟨(R u79 Z757 79),(R Z5314 u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2002,(R Z6423 u104 104),Z2002,Z2002⟩,⟨Z2961,(R Z7562 u88 88),Z2961,Z2961⟩,Z3861⟩⟩,⟨⟨⟨Z194,(R Z4302 u86 86),Z194,Z194⟩,⟨(R Z1102 u30 30),(R (R Z5562 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2319,(R (R Z6804 u68 68) u88 88),Z2319,Z2319⟩,Z3211⟩,⟨⟨(R u65 Z441 65),Z4664,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,Z5903,Z1393,Z1393⟩,⟨(R Z2504 u104 104),Z7051,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3327⟩,⟨⟨(R u79 Z648 79),(R Z4944 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6178 u88 88),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2771,(R Z7319 u88 88),Z2771,Z2771⟩,Z3661⟩,⟨⟨(R u79 Z790 79),(R (R (R Z5336 u26 26) u86 86) u90 90),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z2055 u36 36),(R Z6555 u98 98),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3012,(R (R Z7741 u98 98) u104 104),Z3012,Z3012⟩,Z3885⟩⟩,⟨⟨⟨Z255,(R (R Z4372 u26 26) u90 90),Z255,Z255⟩,⟨Z1184,(R (R Z5584 u26 26) u90 90),Z1184,Z1184⟩,⟨Z2351,Z6902,Z2351,Z2351⟩,(R u63 Z3234 63)⟩,⟨⟨Z489,(R Z4735 u86 86),Z489,Z489⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z6003 u68 68) u104 104),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u113 Z2537 113),(R Z7129 u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3437⟩,⟨⟨(R u94 Z709 94),Z5032,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R Z1918 u102 102),Z6218,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2840 127),(R Z7410 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3719⟩,⟨⟨(R Z889 u26 26),(R Z5372 u86 86),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z2135,(R Z6632 u104 104),Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R Z7801 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4120,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z978 20),(R (R Z5427 u26 26) u90 90),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R u108 Z2178 108),(R Z6729 u68 68),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u116 (R u108 Z3114 108) 116)⟩,⟨⟨(R u79 Z335 79),Z4460,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1257 u26 26),Z5823,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2378,Z6974,Z2378,Z2378⟩,(R u127 Z3263 127)⟩,⟨⟨(R u79 Z551 79),(R (R Z4824 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u94 (R (R Z1547 u86 86) u90 90) 94),Z6095,(R u94 (R (R Z1547 u86 86) u90 90) 94),(R u94 (R (R Z1547 u86 86) u90 90) 94)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7198,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3536⟩,⟨⟨(R u79 Z744 79),Z5144,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1940 38),(R (R Z6364 u88 88) u98 98),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2920 49),(R (R Z7530 u88 88) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3826⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4262 u86 86),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z1075,Z5490,Z1075,Z1075⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z6769 u68 68) u98 98),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,(R u127 Z3165 127)⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4552,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1364,Z5853,Z1364,Z1364⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7016 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u108 Z607 108),Z4893,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1627 u30 30),(R Z6144 u104 104),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u113 Z2731 113),Z7236,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3619⟩,⟨⟨(R u15 Z762 15),(R Z5321 u86 86),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2027 u104 104),Z6442,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2976,(R Z7646 u98 98),Z2976,Z2976⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4320,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1154,(R (R Z5568 u26 26) u90 90),Z1154,Z1154⟩,⟨Z2330,(R (R (R Z6841 u68 68) u98 98) u104 104),Z2330,Z2330⟩,Z3215⟩,⟨⟨(R u65 Z450 65),Z4680,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R Z5956 u68 68),Z1401,Z1401⟩,⟨(R u49 Z2524 49),Z7062,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3392⟩,⟨⟨(R u79 Z660 79),(R Z4950 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1736 u36 36),Z6186,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2800 u102 102),(R Z7360 u98 98),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3675⟩,⟨⟨(R u79 Z794 79),(R Z5341 u86 86),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2105,(R Z6564 u98 98),Z2105,Z2105⟩,⟨(R Z3016 u90 90),(R Z7747 u98 98),(R Z3016 u90 90),(R Z3016 u90 90)⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z4396 u26 26) u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u20 Z1189 20),Z5634,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨Z2355,(R Z6910 u104 104),Z2355,Z2355⟩,(R u63 Z3239 63)⟩,⟨⟨(R Z506 u90 90),(R (R (R Z4785 u26 26) u86 86) u90 90),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨(R Z1445 u84 84),Z6031,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2541,Z7146,Z2541,Z2541⟩,Z3454⟩,⟨⟨Z715,Z5042,Z715,Z715⟩,⟨Z1923,Z6231,Z1923,Z1923⟩,⟨(R u127 Z2849 127),Z7464,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3737⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5396 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2143,(R Z6648 u104 104),Z2143,Z2143⟩,⟨Z3068,Z7813,Z3068,Z3068⟩,Z4048⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21588 ok21588)
