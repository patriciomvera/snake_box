import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s31512 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539313) (lf 7748542319452104507412) (lf 57349)) (node (lf 100617059360903) (lf 123155771523096) (lf 100617059360903) (lf 100617059360903)) (node (lf 119310502125705) (lf 102262634922028) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175194319) (lf 1062954525352886292) (lf 16175194319) (lf 16175194319))) (node (node (lf 1138699) (lf 837759151358033948) (lf 6789167522324991524902) (lf 1138699)) (node (lf 8929061901273753084066) (lf 123158993141784) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 6107619411) (lf 1135006070466347060) (lf 6107619411) (lf 6107619411)) (node (lf 13872528070710259286072) (lf 1004411580500721714) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 3556974613) (lf 102265520652346) (lf 9002956961756329164850) (lf 3556974613)) (node (lf 7010591510958326464662) (lf 963856087936139292) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16846119067) (lf 138553498501184) (lf 16846119067) (lf 16846119067)) (node (lf 8657969217) (lf 1098997064119607384) (lf 8657969217) (lf 8657969217))) (node (node (lf 778273) (lf 1135026965952036954) (lf 778273) (lf 778273)) (node (lf 33538661785629) (lf 109955995140136) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876133) (lf 9298239994716249522262) (lf 1876133) (lf 1876133)) (node (lf 3424567) (lf 9002902895471056437256) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3359103) (lf 747687703466000420) (lf 1335435)) (node (lf 58827026571307) (lf 95660598984728) (lf 58827026571307) (lf 58827026571307)) (node (lf 129207314800843) (lf 963882476215304236) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974509) (lf 1004411579561197604) (lf 1974509) (lf 1974509))) (node (node (lf 13758603409) (lf 95668450738216) (lf 8707709970787567370278) (lf 13758603409)) (node (lf 33538930286613) (lf 1135026961187029016) (lf 33538930286613) (lf 33538930286613)) (node (lf 729109) (lf 900822184887844922) (lf 729109) (lf 729109)) (node (lf 2072701) (lf 1004418177973239864) (lf 2072701) (lf 2072701))) (node (node (lf 14429642887) (lf 113262784528448) (lf 1098979471933440056) (lf 14429642887)) (node (lf 35737953542185) (lf 9298077833243826683932) (lf 35737953542185) (lf 35737953542185)) (node (lf 123159933714588) (lf 963880279473832008) (lf 123159933714588) (lf 123159933714588)) (node (lf 3293449) (lf 6125057697579801018376) (lf 3293449) (lf 3293449))) (node (node (lf 1564827) (lf 702640711002193936) (lf 1564827) (lf 1564827)) (node (lf 532543) (lf 1080976068271767592) (lf 532543) (lf 532543)) (node (lf 16175112393) (lf 129755190755423) (lf 16175112393) (lf 16175112393)) (node (lf 3195205) (lf 6789140490831622602772) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1351813) (lf 1135014318145765392) (lf 8707664933691781955620) (lf 1351813)) (node (lf 1351112876580225060) (lf 918833285130780696) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 1941709) (lf 1135026961187029036) (lf 1941709) (lf 1941709)) (node (lf 9224480056519836713138) (lf 860288695038050342) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 13892722831) (lf 117658683621420) (lf 6936804527508742930474) (lf 13892722831)) (node (lf 134702322573461) (lf 810733698323677212) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571270) (lf 1008923976758116410) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549869) (lf 945864779774967878) (lf 16980549869) (lf 16980549869))) (node (node (lf 10537361555) (lf 109962102505544) (lf 1098981670956695612) (lf 10537361555)) (node (lf 1531963) (lf 1134992876326813724) (lf 1531963) (lf 1531963)) (node (lf 1153045214564909216) (lf 963882478497087564) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3522845) (lf 8707610875103090622472) (lf 3522845) (lf 3522845))) (node (node (lf 15100813457) (lf 810727102059282448) (lf 15100813457) (lf 15100813457)) (node (lf 827469) (lf 138553498501160) (lf 827469) (lf 827469)) (node (lf 16846250187) (lf 945860934235734024) (lf 16846250187) (lf 16846250187)) (node (lf 3211601) (lf 8707610881700160389140) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1122313) (lf 117660831105048) (lf 891802891542118436) (lf 1122313)) (node (lf 16174669969) (lf 112155286831128) (lf 16174669969) (lf 16174669969)) (node (lf 44535523156041) (lf 819754092523339828) (lf 44535523156041) (lf 44535523156041)) (node (lf 8121147507) (lf 860290894329774122) (lf 8121147507) (lf 8121147507))) (node (node (lf 1319057) (lf 1080959579020197934) (lf 1098971775352045610) (lf 1319057)) (node (lf 1499191) (lf 9297969746852769595420) (lf 1499191) (lf 1499191)) (node (lf 123159866687688) (lf 1080976068271767616) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105591) (lf 1099000918181838922) (lf 2105591) (lf 2105591))) (node (node (lf 1279055281669775380) (lf 981897979403911246) (lf 1098989367538090058) (lf 1279055281669775380)) (node (lf 9224227824150619963546) (lf 837768490630152232) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 981897976518230094) (lf 1892515) (lf 1892515)) (node (lf 3506473) (lf 7453313342881852227592) (lf 3506473) (lf 3506473))) (node (node (lf 88255274414894044227608610) (lf 8043744265628499492880) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8486466157489772093634) (lf 963869282075574316) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 110016824868412175078228012) (lf 860288693830090772) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3539291) (lf 828743700665794580) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 155659) (lf 3424633) (lf 1062930883168305172) (lf 155659)) (node (lf 1035927981061849222) (lf 98959536488472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663051) (lf 113254932676652) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 1099000914557960212) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269899) (lf 927848736091652124) (lf 9002776811174164250662) (lf 1269899)) (node (lf 1482805) (lf 963883575726948376) (lf 1482805) (lf 1482805)) (node (lf 1089990970954113218) (lf 900819985864589366) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615675) (lf 945860937054306354) (lf 8389615675) (lf 8389615675))) (node (node (lf 85771907383428) (lf 927848738104918074) (lf 846777890384609336) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 85769960554524) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 7600977402648716738632) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304157569248) (lf 1099008066416705644) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 778267) (lf 15033983096) (lf 778267) (lf 778267)) (node (lf 95507501207548606221221916) (lf 119852807749672) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1892455) (lf 1135030266030424154) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 945830694042075144) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 6567806592340562624548) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 4295327768) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634004080183119200394) (lf 1135019264605519916) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679219) (lf 1004418176631062564) (lf 7852679219) (lf 7852679219))) (node (node (lf 112159850840196) (lf 119859854393384) (lf 909818389563260966) (lf 112159850840196)) (node (lf 64325255864341) (lf 131949449314328) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 123157785083962) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658419772) (lf 1099000916973879352) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 48929945329673) (lf 15033720896) (lf 8707836081472738623544) (lf 48929945329673)) (node (lf 66524279119913) (lf 927827293198991388) (lf 66524279119913) (lf 66524279119913)) (node (lf 138553499156636) (lf 981894677983346760) (lf 138553499156636) (lf 138553499156636)) (node (lf 3440913) (lf 6936714436824497684488) (lf 3440913) (lf 3440913))) (node (node (lf 1826967) (lf 9297861653864642740240) (lf 1826967) (lf 1826967)) (node (lf 1564859) (lf 123159127375912) (lf 1564859) (lf 1564859)) (node (lf 15436906696) (lf 860277697908342792) (lf 15436906696) (lf 15436906696)) (node (lf 3162439) (lf 738671708118220820) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764803079) (lf 10939105304) (lf 7453313358275015016484) (lf 4764803079)) (node (lf 61026049810471) (lf 1135006070465789976) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028197556295) (lf 131949449314348) (lf 61028197556295) (lf 61028197556295)) (node (lf 68727597867061) (lf 105014501179430) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13892706439) (lf 10939727916) (lf 7969822195638356869162) (lf 13892706439)) (node (lf 101716973625493) (lf 900805692213264412) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1135030263882940474) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1056891) (lf 1062958370959122502) (lf 1056891) (lf 1056891))) (node (node (lf 12550627475) (lf 927853686511222860) (lf 9002983988851651575868) (lf 12550627475)) (node (lf 103916399648939) (lf 102258474057768) (lf 103916399648939) (lf 103916399648939)) (node (lf 876647) (lf 981896877006602316) (lf 876647) (lf 876647)) (node (lf 3522847) (lf 6936741458422261956616) (lf 3522847) (lf 3522847))) (node (node (lf 319523) (lf 9297996761853464100880) (lf 319523) (lf 319523)) (node (lf 47834058006599) (lf 837765192095219756) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941613) (lf 1062954524547579912) (lf 1941613) (lf 1941613)) (node (lf 3342675) (lf 765693305882492948) (lf 3342675) (lf 3342675)))) (node (node (node (lf 40134926016521) (lf 15033983000) (lf 8707773020082839044132) (lf 40134926016521)) (node (lf 1966224) (lf 15032909848) (lf 1966224) (lf 1966224)) (node (lf 44535523123217) (lf 900818889574252596) (lf 44535523123217) (lf 44535523123217)) (node (lf 7986667575) (lf 1004418177033715754) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 123158390014004) (lf 828760193340211250) (lf 10403094675)) (node (lf 93696104730989123407855638) (lf 819740902141902876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866687688) (lf 981897974504865856) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056431) (lf 972892981051457618) (lf 2056431) (lf 2056431))) (node (node (lf 10805813397) (lf 113260637388878) (lf 1062968266563715152) (lf 10805813397)) (node (lf 35738222026781) (lf 1080962874132037672) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990851) (lf 1135030265225117774) (lf 1990851) (lf 1990851)) (node (lf 3375405) (lf 8707691939896383438856) (lf 3375405) (lf 3375405))) (node (node (lf 125356406513826) (lf 1008926172962832400) (lf 125356406513826) (lf 125356406513826)) (node (lf 8486466157489704943750) (lf 1135006070465789996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9298240007368016167116) (lf 891794096455729172) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3309923) (lf 9002839851673342902292) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 9002956945263654748180) (lf 1204357)) (node (lf 31338833174537) (lf 112155286634520) (lf 31338833174537) (lf 31338833174537)) (node (lf 12175256455500821782538) (lf 131948912050220) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1657386792662171728) (lf 860285396368900132) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 13624270987) (lf 123156242333724) (lf 7453313359374526644262) (lf 13624270987)) (node (lf 64325255864371) (lf 1135020364117164056) (lf 64325255864371) (lf 64325255864371)) (node (lf 8929206034056095482002) (lf 7527172402059630149686) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599003) (lf 1004421476105519154) (lf 16980599003) (lf 16980599003))) (node (node (lf 98966516703364) (lf 123158390063162) (lf 891813886658396216) (lf 98966516703364)) (node (lf 31339772813337) (lf 8043681221830785957916) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980336845) (lf 918844283200045128) (lf 16980336845) (lf 16980336845)) (node (lf 3252619) (lf 6936642379230459625480) (lf 3252619) (lf 3252619))) (node (node (lf 86441664369572614215221262) (lf 1135039060579942512) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 139100906021045) (lf 138546787123240) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892551) (lf 1135039062526099568) (lf 1892551) (lf 1892551)) (node (lf 3375425) (lf 8707809033486695284744) (lf 3375425) (lf 3375425)))) (node (node (node (lf 73733) (lf 878287698908119056) (lf 765702101975515172) (lf 73733)) (node (lf 1053944579064422562) (lf 117653515894808) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 5436448843) (lf 981902372551442476) (lf 5436448843) (lf 5436448843)) (node (lf 16846332147) (lf 1062954526426628132) (lf 16846332147) (lf 16846332147))) (node (node (lf 1171471) (lf 98966985670700) (lf 8707809049979369701414) (lf 1171471)) (node (lf 64324987297813) (lf 918820090991149084) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415315) (lf 7527172404258653405242) (lf 135804250415315) (lf 135804250415315)) (node (lf 14020102025498824900668) (lf 1004418178241675324) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 84628054252200188107210772) (lf 13087211584) (lf 7969885255928744820796) (lf 84628054252200188107210772)) (node (lf 66524816023577) (lf 8855401011470265925660) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 1135030264822464584) (lf 778319) (lf 778319)) (node (lf 3375385) (lf 7748371176069194350600) (lf 3375385) (lf 3375385))) (node (node (lf 2214830105) (lf 79172890591248) (lf 2214830105) (lf 2214830105)) (node (lf 11806492703664705601592) (lf 117655797940264) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742795) (lf 860280996443275272) (lf 7315742795) (lf 7315742795)) (node (lf 3162443) (lf 9002749779680795328532) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11208302727) (lf 102265520603160) (lf 8707691955289546227748) (lf 11208302727)) (node (lf 11745452175) (lf 918834384642424856) (lf 11745452175) (lf 11745452175)) (node (lf 113813078204559) (lf 6862999539014284247086) (lf 113813078204559) (lf 113813078204559)) (node (lf 139104664461493) (lf 1004421475300212774) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1224996691971784712) (lf 837765199141748782) (lf 846770193803214890) (lf 1224996691971784712)) (node (lf 134702859460773) (lf 981870486713892892) (lf 134702859460773) (lf 134702859460773)) (node (lf 66526426882121) (lf 981894675969933376) (lf 66526426882121) (lf 66526426882121)) (node (lf 1007735) (lf 1004418179181199434) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 123158993854540) (lf 972886377069412422) (lf 14698373275)) (node (lf 138001394393259) (lf 113254932512808) (lf 138001394393259) (lf 138001394393259)) (node (lf 1892581) (lf 1135030265090900044) (lf 1892581) (lf 1892581)) (node (lf 3260709) (lf 7969759126551875895304) (lf 3260709) (lf 3260709))) (node (node (lf 1368227) (lf 8043681215233716191248) (lf 1368227) (lf 1368227)) (node (lf 12027736550504451858438) (lf 123156979630124) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 68727060930605) (lf 738671709124853780) (lf 68727060930605) (lf 68727060930605)) (node (lf 3408215) (lf 6936777493816350752788) (lf 3408215) (lf 3408215)))) (node (node (node (lf 79791760605864921497911300) (lf 89620666974236) (lf 1062939679261327396) (lf 79791760605864921497911300)) (node (lf 92487031301390908245950482) (lf 918844280247222296) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843418129) (lf 927840487338524724) (lf 62127843418129) (lf 62127843418129)) (node (lf 16577781943) (lf 1062942977796333610) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 918841538581725238) (lf 846774591849726002) (lf 14161207443)) (node (lf 135802102669491) (lf 7896044218846057807900) (lf 135802102669491) (lf 135802102669491)) (node (lf 12765696389844703002650) (lf 981902372551442496) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1958111) (lf 1062964968028889170) (lf 1958111) (lf 1958111))) (node (node (lf 12684894365) (lf 981902379597906006) (lf 9002984000946279481426) (lf 12684894365)) (node (lf 68723570860077) (lf 123157516566568) (lf 68723570860077) (lf 68723570860077)) (node (lf 7852630117) (lf 1008926177660452950) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 846751502105542664) (lf 3457327) (lf 3457327))) (node (node (lf 1368103) (lf 123154966970384) (lf 1368103) (lf 1368103)) (node (lf 4899528713) (lf 123157516566572) (lf 4899528713) (lf 4899528713)) (node (lf 1135037413930598604) (lf 1004413777510744084) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3244397) (lf 7748479269057321205780) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 6272640672762163413028) (lf 1204359)) (node (lf 1333096278779002888) (lf 15032713240) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 120410416455883) (lf 927851479636181036) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175194349) (lf 860290893927120932) (lf 16175194349) (lf 16175194349))) (node (node (lf 13758505099) (lf 107212853674012) (lf 9002839861568947552294) (lf 13758505099)) (node (lf 29140480991253) (lf 117655797940248) (lf 29140480991253) (lf 29140480991253)) (node (lf 958547) (lf 1008919578443104310) (lf 958547) (lf 958547)) (node (lf 16846250203) (lf 1098983324385181746) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 1135014320964337722) (lf 7969903268128231079992) (lf 5838921751)) (node (lf 66524816023607) (lf 7896125283639350624284) (lf 66524816023607) (lf 66524816023607)) (node (lf 15101173917) (lf 927851482454802504) (lf 15101173917) (lf 15101173917)) (node (lf 3318163) (lf 7748299118475156291592) (lf 3318163) (lf 3318163))) (node (node (lf 1564833) (lf 918813493921251344) (lf 1564833) (lf 1564833)) (node (lf 1135011022429913244) (lf 123158724673576) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16577781959) (lf 105015709261880) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 9003074032256896827400) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122437) (lf 123156242235408) (lf 6789203550022498926628) (lf 1122437)) (node (lf 33538124898341) (lf 8053424152) (lf 33538124898341) (lf 33538124898341)) (node (lf 1495254455284244554) (lf 1135024762163740716) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 16577880243) (lf 1099000915631702052) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301985295) (lf 13086752812) (lf 9003074048749571244070) (lf 5301985295)) (node (lf 134702591025331) (lf 1080949679992406044) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804250415255) (lf 918836586618650682) (lf 135804250415255) (lf 135804250415255)) (node (lf 16980598973) (lf 1062952873400983612) (lf 16980598973) (lf 16980598973))) (node (node (lf 1269787) (lf 927851487487967304) (lf 7969903270327254335548) (lf 1269787)) (node (lf 12416630964) (lf 1080987066341130268) (lf 12416630964) (lf 12416630964)) (node (lf 1827023) (lf 927853681478058060) (lf 1827023) (lf 1827023)) (node (lf 3375389) (lf 6272640657369000624136) (lf 3375389) (lf 3375389))) (node (node (lf 4362346521) (lf 900799095143497744) (lf 4362346521) (lf 4362346521)) (node (lf 1630403) (lf 119854821228584) (lf 1630403) (lf 1630403)) (node (lf 15906726091) (lf 860290892048072712) (lf 15906726091) (lf 15906726091)) (node (lf 3490125) (lf 6936723450620822208532) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208417415) (lf 112161125400600) (lf 846766895268331556) (lf 11208417415)) (node (lf 96218744414351) (lf 102258876825624) (lf 96218744414351) (lf 96218744414351)) (node (lf 999912930287337614) (lf 7527172397661583638574) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 134706416615604) (lf 1098969576328912934) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1225023081257508872) (lf 918841538044854318) (lf 8707755008982864412714) (lf 1225023081257508872)) (node (lf 9002857885867424759972) (lf 1134992876326191132) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973286937) (lf 927853678659469376) (lf 5973286937) (lf 5973286937)) (node (lf 974943) (lf 1062960575552520266) (lf 974943) (lf 974943))) (node (node (lf 1279039888305635348) (lf 112161125761100) (lf 9003074066341757288518) (lf 1279039888305635348)) (node (lf 138001260044443) (lf 131948911886376) (lf 138001260044443) (lf 138001260044443)) (node (lf 1876131) (lf 1008923978100293710) (lf 1876131) (lf 1876131)) (node (lf 3211559) (lf 801715505831755784) (lf 3211559) (lf 3211559))) (node (node (lf 29140078370853) (lf 8043708236831480463376) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023060679) (lf 98960341893164) (lf 127008023060679) (lf 127008023060679)) (node (lf 110016824881924623630630988) (lf 860280997248581652) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3359067) (lf 9002812830075578630164) (lf 3359067) (lf 3359067)))) (node (node (node (lf 900799099506311300) (lf 783715955829489692) (lf 8707836070477622345764) (lf 900799099506311300)) (node (lf 100617462112403) (lf 109959216431128) (lf 100617462112403) (lf 100617462112403)) (node (lf 101553901283135817486237712) (lf 1008926175378751540) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13872528070710259515480) (lf 860288695843356722) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1220629) (lf 123157517459510) (lf 9002920932959310135346) (lf 1220629)) (node (lf 100617327796375) (lf 9297996768450533867548) (lf 100617327796375) (lf 100617327796375)) (node (lf 16846119123) (lf 1135024762163740736) (lf 16846119123) (lf 16846119123)) (node (lf 8658067569) (lf 1099000918718709842) (lf 8658067569) (lf 8658067569))) (node (node (lf 1548445) (lf 1135024766928781398) (lf 1548445) (lf 1548445)) (node (lf 68723839311925) (lf 918836583665713192) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852564517) (lf 1080987070233444438) (lf 7852564517) (lf 7852564517)) (node (lf 3277107) (lf 9002857859474782650376) (lf 3277107) (lf 3277107))) (node (node (lf 56628540203047) (lf 85766202163224) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352521) (lf 918836583665713196) (lf 5973352521) (lf 5973352521)) (node (lf 7584210991) (lf 1004418175557320724) (lf 7584210991) (lf 7584210991)) (node (lf 3408241) (lf 891794095449096212) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 90117) (lf 3252619) (lf 9002920916466635718676) (lf 90117)) (node (lf 819750800901554310) (lf 85769960259608) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512009) (lf 1135009369000722476) (lf 13490512009) (lf 13490512009)) (node (lf 16175194287) (lf 1062930883168428052) (lf 16175194287) (lf 16175194287))) (node (node (lf 2885902347) (lf 89620667170844) (lf 6936741474914936373286) (lf 2885902347)) (node (lf 8929043885775664726162) (lf 1080976068271767576) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12470512453668972421138) (lf 837769590544482358) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 13872528070710125068344) (lf 1004413779524010034) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 3557007381) (lf 107214866481210) (lf 9002983983354093436978) (lf 3557007381)) (node (lf 9076653869361651925158) (lf 981870486714056732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 131949449314368) (lf 138003407855819) (lf 138003407855819)) (node (lf 17249050865) (lf 1099000919121363032) (lf 17249050865) (lf 17249050865))) (node (node (lf 221207) (lf 131956429054064) (lf 221207) (lf 221207)) (node (lf 68723570810925) (lf 112155286831144) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443613413) (lf 1135024762164019286) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 909801896888844296) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597579) (lf 3383707) (lf 7969741127546529169444) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 98959536521240) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410416439435) (lf 981896874993221676) (lf 120410416439435) (lf 120410416439435)) (node (lf 17248952557) (lf 105014366961700) (lf 17248952557) (lf 17248952557))) (node (node (lf 13758603397) (lf 102265520603176) (lf 9002857875967457067046) (lf 13758603397)) (node (lf 64325524332597) (lf 131956428636184) (lf 64325524332597) (lf 64325524332597)) (node (lf 958485) (lf 918836583665762362) (lf 958485) (lf 958485)) (node (lf 68727732019261) (lf 972882535221231672) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429905047) (lf 117660831105088) (lf 7969939296925250109496) (lf 14429905047)) (node (lf 35737953542169) (lf 7896134290838605381660) (lf 35737953542169) (lf 35737953542169)) (node (lf 138553499271324) (lf 9298122893429356281928) (lf 138553499271324) (lf 138553499271324)) (node (lf 3326217) (lf 6272631650169745866760) (lf 3326217) (lf 3326217))) (node (node (lf 1826971) (lf 7526974222785304559632) (lf 1826971) (lf 1826971)) (node (lf 516155) (lf 112158239719464) (lf 516155) (lf 516155)) (node (lf 131956832239816) (lf 134153237332063) (lf 131956832239816) (lf 131956832239816)) (node (lf 3227973) (lf 6936714443421567451156) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11074183301) (lf 89620666875928) (lf 9002812838871671652388) (lf 11074183301)) (node (lf 1351139265865949220) (lf 123157382332440) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 1695823) (lf 131956428636204) (lf 1695823) (lf 1695823)) (node (lf 2007157) (lf 860290894061338662) (lf 2007157) (lf 2007157))) (node (node (lf 11745222795) (lf 119857706909740) (lf 7453313361573549899818) (lf 11745222795)) (node (lf 103916265447589) (lf 819740897712635932) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 9298122885732774887482) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549821) (lf 1004418178912763974) (lf 16980549821) (lf 16980549821))) (node (node (lf 10537361547) (lf 109964249989192) (lf 7969939299124273365052) (lf 10537361547)) (node (lf 33539064487979) (lf 95660598984744) (lf 33539064487979) (lf 33539064487979)) (node (lf 843877) (lf 9298122895628379537484) (lf 843877) (lf 843877)) (node (lf 3359007) (lf 9002758780282980319240) (lf 3359007) (lf 3359007))) (node (node (lf 123156108116112) (lf 810727105817378832) (lf 123156108116112) (lf 123156108116112)) (node (lf 630789) (lf 131949449314344) (lf 630789) (lf 630789)) (node (lf 16846250155) (lf 945830694914506760) (lf 16846250155) (lf 16846250155)) (node (lf 3244369) (lf 9002758786880050085908) (lf 3244369) (lf 3244369)))) (node (node (node (lf 22541666164743) (lf 119857706909720) (lf 8707755005684329529380) (lf 22541666164743)) (node (lf 1425552) (lf 113254932676632) (lf 1425552) (lf 1425552)) (node (lf 62127843434573) (lf 918833285130879028) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121147495) (lf 909832139498405930) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422724115) (lf 107214061633582) (lf 9002956957358282653738) (lf 3422724115)) (node (lf 31339772796967) (lf 6863008536317934354460) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159866687688) (lf 112158239719488) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105583) (lf 118760074313808) (lf 2105583) (lf 2105583))) (node (node (lf 10537361557) (lf 981897981551394894) (lf 9002956974950468698186) (lf 10537361557)) (node (lf 9224227823600260169882) (lf 98960341893160) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 9298140911126400680014) (lf 1990891) (lf 1990891)) (node (lf 3162411) (lf 828737103596027912) (lf 3162411) (lf 3162411))) (node (node (lf 88255274378863047984037892) (lf 1008923973939544080) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7896134315035445444742) (lf 123157382332460) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 110016824881924623227781164) (lf 1004403881905946644) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3318163) (lf 7748461254658811691028) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 9518673074317735018500) (lf 3449251) (lf 1098959680724140052) (lf 9518673074317735018500)) (node (lf 8486322024707295297670) (lf 100059182333976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 117653516058668) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040714415) (lf 860278799299035172) (lf 16040714415) (lf 16040714415))) (node (node (lf 1400971) (lf 963877533110681628) (lf 8707664934791293583398) (lf 1400971)) (node (lf 33538930286643) (lf 981897974504865816) (lf 33538930286643) (lf 33538930286643)) (node (lf 981902380672499858) (lf 123157516648502) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255135803) (lf 1004418177570586674) (lf 8255135803) (lf 8255135803))) (node (node (lf 98966516703378) (lf 963872585778118714) (lf 7969840217733447778360) (lf 98966516703378)) (node (lf 1515577) (lf 1134992876326354972) (lf 1515577) (lf 1515577)) (node (lf 15101288653) (lf 7896125307828606435400) (lf 15101288653) (lf 15101288653)) (node (lf 3162371) (lf 6051198663690790535176) (lf 3162371) (lf 3162371))) (node (node (lf 188431) (lf 138553498820732) (lf 188431) (lf 188431)) (node (lf 95509714830349899919687724) (lf 15032909864) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 6912794663) (lf 1080983765390327898) (lf 6912794663) (lf 6912794663)) (node (lf 3178813) (lf 972852292208951304) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1089541) (lf 3506559) (lf 6789167521225479897124) (lf 1089541)) (node (lf 102816082649227) (lf 109955994976280) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634058123378647646346) (lf 123159127375916) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8255332403) (lf 972882533879054372) (lf 8255332403) (lf 8255332403))) (node (node (lf 112160656195722) (lf 15033720872) (lf 8707773021182350671910) (lf 112160656195722)) (node (lf 33538661720085) (lf 1135039055815114776) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151126) (lf 1080966172667019322) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020102025499227619388) (lf 1004411581171810364) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 48932092846101) (lf 15033983040) (lf 9002983986652628320312) (lf 48932092846101)) (node (lf 66524279119897) (lf 9298086840443081441308) (lf 66524279119897) (lf 66524279119897)) (node (lf 1826911) (lf 9298140907827865796680) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 7305649318299359805448) (lf 3457297) (lf 3457297))) (node (node (lf 1564815) (lf 79167790317584) (lf 1564815) (lf 1564815)) (node (lf 1564855) (lf 113257751363624) (lf 1564855) (lf 1564855)) (node (lf 16108011720) (lf 738665112055087112) (lf 16108011720) (lf 16108011720)) (node (lf 3211591) (lf 7748371182666264117268) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4765048839) (lf 13086588952) (lf 828752496758816804) (lf 4765048839)) (node (lf 11142328850567594852366) (lf 837769590141796376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100949364644900102929465358) (lf 1135039055815114796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121131061) (lf 945860936248999974) (lf 8121131061) (lf 8121131061))) (node (node (lf 13892968591) (lf 13087211564) (lf 8707691958588081111082) (lf 13892968591)) (node (lf 134702591025317) (lf 918820090991181852) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 9298239979323086733370) (lf 1777753) (lf 1777753)) (node (lf 1056887) (lf 1098987168514957382) (lf 1056887) (lf 1056887))) (node (node (lf 14698111123) (lf 963882483530252364) (lf 9003074060844199149628) (lf 14698111123)) (node (lf 103916399648923) (lf 4295327784) (lf 103916399648923) (lf 103916399648923)) (node (lf 942183) (lf 9298140910026889052236) (lf 942183) (lf 942183)) (node (lf 3178789) (lf 7305676339897124077576) (lf 3178789) (lf 3178789))) (node (node (lf 352291) (lf 123154966511632) (lf 352291) (lf 352291)) (node (lf 12027736550504854519879) (lf 95661806960684) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 68727060930667) (lf 1062924286098661384) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391829) (lf 8707628896098669903892) (lf 3391829) (lf 3391829)))) (node (node (node (lf 40134926082057) (lf 13087211544) (lf 9002920925262728740900) (lf 40134926082057)) (node (lf 1466419) (lf 131948912050200) (lf 1466419) (lf 1466419)) (node (lf 62127843434513) (lf 9298059832039456702516) (lf 62127843434513) (lf 62127843434513)) (node (lf 16577880279) (lf 972882534281707562) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 837769597188259894) (lf 7969822200036403380274) (lf 12013707411)) (node (lf 93696104730989123407757334) (lf 837755296893321244) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15034163400) (lf 123159127375936) (lf 15034163400) (lf 15034163400)) (node (lf 2056383) (lf 972892974609006674) (lf 2056383) (lf 2056383))) (node (node (lf 10805813397) (lf 113262784872526) (lf 1098997064119550032) (lf 10805813397)) (node (lf 68723839311931) (lf 98964099989544) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990819) (lf 1080977168320561230) (lf 1990819) (lf 1990819)) (node (lf 3457325) (lf 9002839845076273135624) (lf 3457325) (lf 3457325))) (node (node (lf 125355399856260) (lf 8855419019271705673744) (lf 125355399856260) (lf 125355399856260)) (node (lf 1646665) (lf 837769590141796396) (lf 1646665) (lf 1646665)) (node (lf 1135039063399416036) (lf 1004411578487455764) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3342691) (lf 7305757411287486660628) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 8707836061681529323540) (lf 1335429)) (node (lf 31338833158153) (lf 113254932480024) (lf 31338833158153) (lf 31338833158153)) (node (lf 12175328513094859710474) (lf 8053588012) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 13577380161132323242064) (lf 1004400584444756004) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 11476885643) (lf 123158389817372) (lf 828753596270444582) (lf 11476885643)) (node (lf 33538661834789) (lf 981902372551442456) (lf 33538661834789) (lf 33538661834789)) (node (lf 729171) (lf 7600959378354602573878) (lf 729171) (lf 729171)) (node (lf 16980598971) (lf 1062954527366152242) (lf 16980598971) (lf 16980598971))) (node (node (lf 1237015) (lf 102265521111098) (lf 7969885253729721565240) (lf 1237015)) (node (lf 66524279136309) (lf 1008916278163341340) (lf 66524279136309) (lf 66524279136309)) (node (lf 14698520733) (lf 9298077857433082495048) (lf 14698520733) (lf 14698520733)) (node (lf 3260675) (lf 7305577260705321746440) (lf 3260675) (lf 3260675))) (node (node (lf 1319067) (lf 138549404860536) (lf 1319067) (lf 1319067)) (node (lf 139100906021021) (lf 918844280247222312) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892519) (lf 138553498501240) (lf 1892519) (lf 1892519)) (node (lf 3408193) (lf 9002956938666584981512) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 89619861864464) (lf 7969759141945038684196) (lf 2483200005)) (node (lf 1053937981793255562) (lf 119852807585816) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928820162635) (lf 123159664312364) (lf 59928820162635) (lf 59928820162635)) (node (lf 16443662547) (lf 1062939679261450276) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154255887) (lf 100066497314860) (lf 9002956955159259398182) (lf 3154255887)) (node (lf 103916265447603) (lf 927827290380107804) (lf 103916265447603) (lf 103916265447603)) (node (lf 119311441748119) (lf 1008916280176607290) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980599029) (lf 972882535489667132) (lf 16980599029) (lf 16980599029))) (node (node (lf 84628054252196339615170568) (lf 138549404860480) (lf 8707755018878469062716) (lf 84628054252196339615170568)) (node (lf 66524279021593) (lf 963856090218020892) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843423) (lf 1135017065582624840) (lf 1843423) (lf 1843423)) (node (lf 3408153) (lf 7969732104954111623176) (lf 3408153) (lf 3408153))) (node (node (lf 2214830097) (lf 810727101253910544) (lf 2214830097) (lf 2214830097)) (node (lf 96718788228421268288241696) (lf 1135024762163740712) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 1004400582565707784) (lf 7315742763) (lf 7315742763)) (node (lf 3195211) (lf 6272640663966070390804) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13355786375) (lf 107214866432024) (lf 9002839860469435924516) (lf 13355786375)) (node (lf 16040452267) (lf 927841584031383576) (lf 16040452267) (lf 16040452267)) (node (lf 131405532717199) (lf 810743598491795502) (lf 131405532717199) (lf 131405532717199)) (node (lf 138554908754148) (lf 1062954526560845862) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1225023080250851336) (lf 95668450885678) (lf 7969840210036866383914) (lf 1225023080250851336)) (node (lf 134702859460757) (lf 123155771654172) (lf 134702859460757) (lf 134702859460757)) (node (lf 48934106505241) (lf 123158724673600) (lf 48934106505241) (lf 48934106505241)) (node (lf 1007727) (lf 972888583004946506) (lf 1007727) (lf 1007727))) (node (node (lf 8043618171440365453450) (lf 123158994116684) (lf 1062958370958999622) (lf 8043618171440365453450)) (node (lf 138001394393243) (lf 117653515894824) (lf 138001394393243) (lf 138001394393243)) (node (lf 1925349) (lf 9298239989218691383372) (lf 1925349) (lf 1925349)) (node (lf 3309861) (lf 8707628889501600137224) (lf 3309861) (lf 3309861))) (node (node (lf 1400995) (lf 1008916277358034960) (lf 1400995) (lf 1400995)) (node (lf 118211393167559) (lf 95665565057068) (lf 118211393167559) (lf 118211393167559)) (node (lf 62129722466349) (lf 1004392886789505044) (lf 62129722466349) (lf 62129722466349)) (node (lf 3424599) (lf 801722102901522452) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760605869319544422404) (lf 107212853018652) (lf 1098968476817162276) (lf 79791760605869319544422404)) (node (lf 92487031319405306755432466) (lf 927851479636181016) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62127843385361) (lf 8043744285419708792884) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577650871) (lf 1098983323848310826) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 927848737836482614) (lf 8707709977384637136946) (lf 12013756563)) (node (lf 101717107859607) (lf 1008908581581832220) (lf 101717107859607) (lf 101717107859607)) (node (lf 12765696389844702937114) (lf 123159664312384) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1958079) (lf 1062972121699680338) (lf 1958079) (lf 1958079))) (node (node (lf 12684861589) (lf 123159664943190) (lf 9003074076237361938520) (lf 12684861589)) (node (lf 68723570860061) (lf 1080963973643681832) (lf 68723570860061) (lf 68723570860061)) (node (lf 893029) (lf 8855419057754612645974) (lf 893029) (lf 893029)) (node (lf 3506479) (lf 7748479262460251439112) (lf 3506479) (lf 3506479))) (node (node (lf 30239724216359) (lf 85764591550488) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852103) (lf 1080963973643681836) (lf 48933703852103) (lf 48933703852103)) (node (lf 1135039063399366860) (lf 105013293219860) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3309933) (lf 7969840197942238478356) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 6567788577942053109796) (lf 1335431)) (node (lf 1400875) (lf 131948911853592) (lf 1400875) (lf 1400875)) (node (lf 129206509478091) (lf 123158724673580) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175194349) (lf 1004406082002976804) (lf 16175194349) (lf 16175194349))) (node (node (lf 13758603403) (lf 1134996726765027356) (lf 7453331373773036159014) (lf 13758603403)) (node (lf 64324987412517) (lf 1135024762163740696) (lf 64324987412517) (lf 64324987412517)) (node (lf 679957) (lf 927841586850152502) (lf 679957) (lf 679957)) (node (lf 16846250171) (lf 1099000916571226162) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159251) (lf 109964249595968) (lf 8707773031077955321912) (lf 12282159251)) (node (lf 31339772715033) (lf 1008918477186629660) (lf 31339772715033) (lf 31339772715033)) (node (lf 16980385949) (lf 9298086864632337252424) (lf 16980385949) (lf 16980385949)) (node (lf 3350935) (lf 7969660047360073564168) (lf 3350935) (lf 3350935))) (node (node (lf 1826977) (lf 123154966183952) (lf 1826977) (lf 1826977)) (node (lf 138551150198940) (lf 109959216431144) (lf 138551150198940) (lf 138551150198940)) (node (lf 16577781927) (lf 105015977697340) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 6125057704176870785044) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000343173) (lf 123158389719056) (lf 6936777502612443775012) (lf 10000343173)) (node (lf 59926403964965) (lf 138546786959384) (lf 59926403964965) (lf 59926403964965)) (node (lf 15906480331) (lf 123159932780588) (lf 15906480331) (lf 15906480331)) (node (lf 16846315731) (lf 860280998456541222) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956875) (lf 112161125400620) (lf 6789203553321033809962) (lf 9731956875)) (node (lf 103915996995733) (lf 85769960357916) (lf 103915996995733) (lf 103915996995733)) (node (lf 135804116164807) (lf 9298077849736501100602) (lf 135804116164807) (lf 135804116164807)) (node (lf 17249050869) (lf 1098983325056270396) (lf 17249050869) (lf 17249050869))) (node (node (lf 3959660571) (lf 981894680869027912) (lf 8707773033276978577468) (lf 3959660571)) (node (lf 12416630964) (lf 123155772276764) (lf 12416630964) (lf 12416630964)) (node (lf 17248821465) (lf 9298086866831360507980) (lf 17248821465) (lf 17248821465)) (node (lf 3391773) (lf 6936723444023752441864) (lf 3391773) (lf 3391773))) (node (node (lf 4362346513) (lf 981863889644126224) (lf 4362346513) (lf 4362346513)) (node (lf 1663171) (lf 1135026961187029032) (lf 1663171) (lf 1663171)) (node (lf 15906726059) (lf 891787499385962504) (lf 15906726059) (lf 15906726059)) (node (lf 3359055) (lf 747678907372978196) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355901063) (lf 112163272884248) (lf 7969840206738331500580) (lf 13355901063)) (node (lf 131403384971431) (lf 918836583665713176) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978770998050958) (lf 1008916279371300910) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135041812513980596) (lf 1099000915765919782) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1187983) (lf 981880387217866798) (lf 8707773023381373927466) (lf 1187983)) (node (lf 9002839869819446395028) (lf 810733699129049116) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8120901657) (lf 963882476215304256) (lf 8120901657) (lf 8120901657)) (node (lf 909407) (lf 1062960569982378058) (lf 909407) (lf 909407))) (node (node (lf 10478020867438799962132) (lf 112163273244748) (lf 945866977925791818) (lf 10478020867438799962132)) (node (lf 7010609527555859234970) (lf 8053424168) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 963883578008715342) (lf 1925351) (lf 1925351)) (node (lf 3326247) (lf 8707664918298619166728) (lf 3326247) (lf 3326247))) (node (node (lf 24741763391493) (lf 1008919575892967440) (lf 24741763391493) (lf 24741763391493)) (node (lf 118210990497927) (lf 900818886352863276) (lf 118210990497927) (lf 118210990497927)) (node (lf 110016824881924623630630956) (lf 1004396185324437524) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3391835) (lf 6936804515414115024916) (lf 3391835) (lf 3391835)))) (node (node (node (lf 109960357789828) (lf 878297595318222876) (lf 9002983975657512042532) (lf 109960357789828)) (node (lf 133602945179827) (lf 927853678659469336) (lf 133602945179827) (lf 133602945179827)) (node (lf 12396716465226540220432) (lf 981883682867068980) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 13872528070710259515448) (lf 1004403883919212594) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3556941843) (lf 123158390030390) (lf 972875381953134642) (lf 3556941843)) (node (lf 135801968418983) (lf 900805692213428252) (lf 135801968418983) (lf 135801968418983)) (node (lf 14698569883) (lf 1135026961187029056) (lf 14698569883) (lf 14698569883)) (node (lf 8658067521) (lf 1062968272133914712) (lf 8658067521) (lf 8658067521))) (node (node (lf 270363) (lf 123159933378650) (lf 270363) (lf 270363)) (node (lf 35738221912093) (lf 1080966172666970152) (lf 35738221912093) (lf 35738221912093)) (node (lf 827429) (lf 123159664590934) (lf 827429) (lf 827429)) (node (lf 3309875) (lf 891787498379329544) (lf 3309875) (lf 3309875))) (node (node (lf 88858040197222780681601030) (lf 918820090991050776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436416009) (lf 981886979388424236) (lf 5436416009) (lf 5436416009)) (node (lf 7449731119) (lf 972882532805312532) (lf 7449731119) (lf 7449731119)) (node (lf 3441009) (lf 7748524305053594992660) (lf 3441009) (lf 3441009)))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 945837291111841812) (lf 155653)) (node (lf 1035927981531652258) (lf 1134992876326060056) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14564270217) (lf 109955995140140) (lf 14564270217) (lf 14564270217)) (node (lf 16040943823) (lf 1098983322371915796) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 107212853215260) (lf 765703201487142950) (lf 5033517067)) (node (lf 8929061900174174208146) (lf 112158239719448) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 133605361377491) (lf 837769594302578742) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056315) (lf 105015306485810) (lf 2056315) (lf 2056315))) (node (node (lf 99516339626117) (lf 918836589504331834) (lf 9003074055346641010738) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 123155771818012) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 1135039055815114816) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249050849) (lf 1099008064269221996) (lf 17249050849) (lf 17249050849))) (node (node (lf 221199) (lf 131956429316208) (lf 221199) (lf 221199)) (node (lf 68723570810909) (lf 113254932676648) (lf 68723570810909) (lf 68723570810909)) (node (lf 15906676901) (lf 1080987070501879898) (lf 15906676901) (lf 15906676901)) (node (lf 3391803) (lf 8707773004689676255240) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1335443) (lf 3408255) (lf 8707610890496253411364) (lf 1335443)) (node (lf 90068884532267570048622626) (lf 100059182366744) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8634058124478226456770) (lf 123158993141804) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 2105585) (lf 945860936114782244) (lf 2105585) (lf 2105585))) (node (node (lf 85771571773572) (lf 10939269160) (lf 891803991053746214) (lf 85771571773572)) (node (lf 31339638464533) (lf 15033368600) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531287650886631444) (lf 927843783054721082) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 68727329366077) (lf 1004421476508172344) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 963870385950048390) (lf 119857706909760) (lf 8707809059874974351416) (lf 963870385950048390)) (node (lf 66524816023605) (lf 8043708243428550230044) (lf 66524816023605) (lf 66524816023605)) (node (lf 1135030266031079580) (lf 1008926176720928840) (lf 1135030266031079580) (lf 1135030266031079580)) (node (lf 3375377) (lf 6567779555349635563528) (lf 3375377) (lf 3375377))) (node (node (lf 1237135) (lf 7895909104260166680592) (lf 1237135) (lf 1237135)) (node (lf 516151) (lf 1135019264605519912) (lf 516151) (lf 516151)) (node (lf 16108011748) (lf 860268901815189512) (lf 16108011748) (lf 16108011748)) (node (lf 3293509) (lf 7305649324896429572116) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 107212852920344) (lf 6936804524210208047140) (lf 1105927)) (node (lf 1433647) (lf 1080962874132037656) (lf 1433647) (lf 1433647)) (node (lf 44535523139655) (lf 15033368620) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727597867123) (lf 891817740720455718) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892706443) (lf 15033720876) (lf 828755795293700138) (lf 13892706443)) (node (lf 103916265447573) (lf 837755296490553372) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 1080987068354396218) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980484285) (lf 972886377539240006) (lf 16980484285) (lf 16980484285))) (node (node (lf 12550643867) (lf 1135017068199903304) (lf 9002956967253887303740) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 98959536521256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 876645) (lf 1008926176989364300) (lf 876645) (lf 876645)) (node (lf 3408159) (lf 6567806576947399835656) (lf 3408159) (lf 3408159))) (node (node (lf 1335331) (lf 837748699823554576) (lf 1335331) (lf 1335331)) (node (lf 1459221259950292996) (lf 1135039055815114792) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 15772246187) (lf 972852292678778888) (lf 15772246187) (lf 15772246187)) (node (lf 3293521) (lf 6789167512429386874900) (lf 3293521) (lf 3293521)))) (node (node (node (lf 22541666230281) (lf 119859854393368) (lf 9002902910864219226148) (lf 22541666230281)) (node (lf 1966254) (lf 117653516058648) (lf 1966254) (lf 1966254)) (node (lf 44535523155985) (lf 98964100087860) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121147479) (lf 105014769614890) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570453523) (lf 1135002774548742190) (lf 8707836073776157229098) (lf 5570453523)) (node (lf 30239992635415) (lf 7527091322972686172188) (lf 30239992635415) (lf 30239992635415)) (node (lf 15034163414) (lf 1135019264605519936) (lf 15034163414) (lf 15034163414)) (node (lf 2105535) (lf 122610042732624) (lf 2105535) (lf 2105535))) (node (node (lf 12684861595) (lf 123159128072270) (lf 1062964968028782672) (lf 12684861595)) (node (lf 1548349) (lf 900818886352863272) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 1080987069696573518) (lf 1925315) (lf 1925315)) (node (lf 3244331) (lf 7748461248061741924360) (lf 3244331) (lf 3244331))) (node (node (lf 88255274414891845003001860) (lf 963849493148254224) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486430125394151096454) (lf 1080962874132037676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 139104396091627) (lf 860290892853379092) (lf 139104396091627) (lf 139104396091627)) (node (lf 3514795) (lf 7969822183543728963604) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1106053) (lf 3506553) (lf 7969939277134040809492) (lf 1106053)) (node (lf 31338833174565) (lf 4295295000) (lf 31338833174565) (lf 31338833174565)) (node (lf 43435877294091) (lf 119852807749676) (lf 43435877294091) (lf 43435877294091)) (node (lf 1974385) (lf 1004393987374891044) (lf 1974385) (lf 1974385))) (node (node (lf 1663115) (lf 981874339434151964) (lf 9002812839971183280166) (lf 1663115)) (node (lf 31339638579237) (lf 123159127375896) (lf 31339638579237) (lf 31339638579237)) (node (lf 1089988771729391762) (lf 100063611715638) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599027) (lf 972882534818578482) (lf 16980599027) (lf 16980599027))) (node (node (lf 98966046916740) (lf 981886984287633466) (lf 8707709980683172020280) (lf 98966046916740)) (node (lf 35737953558581) (lf 7527172387765978988572) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980386011) (lf 8043699260418551283784) (lf 16980386011) (lf 16980386011)) (node (lf 3187075) (lf 6272559592575707807752) (lf 3187075) (lf 3187075))) (node (node (lf 778263) (lf 138553499082876) (lf 778263) (lf 778263)) (node (lf 95509714816837451367415836) (lf 131948912050216) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1958119) (lf 9298239996915272777818) (lf 1958119) (lf 1958119)) (node (lf 3277117) (lf 1062924286098538504) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 6936741473815424745508) (lf 1409359877)) (node (lf 129205167055019) (lf 112155286667288) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 113257751363628) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7718199347) (lf 972867685841567780) (lf 7718199347) (lf 7718199347))) (node (node (lf 112160656146564) (lf 138549404860456) (lf 1062940778772955174) (lf 112160656146564)) (node (lf 64325524299813) (lf 85764860084252) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038939215052822) (lf 102262634971194) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020102025499227553852) (lf 105015977574460) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 48932092846089) (lf 131952334995520) (lf 9003074058645175894072) (lf 48932092846089)) (node (lf 35737953443865) (lf 8043744272225569259548) (lf 35737953443865) (lf 35737953443865)) (node (lf 778331) (lf 1080987069293920328) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 7453223270889304653832) (lf 3490065) (lf 3490065))) (node (node (lf 1826959) (lf 918813493921382416) (lf 1826959) (lf 1826959)) (node (lf 1564847) (lf 1135020364117164072) (lf 1564847) (lf 1564847)) (node (lf 16107995336) (lf 1004392885984198664) (lf 16107995336) (lf 16107995336)) (node (lf 3227975) (lf 7969732111551181389844) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9597689991) (lf 100066497314840) (lf 7748461263454904713252) (lf 9597689991)) (node (lf 11142328850567594819598) (lf 100059853537304) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 100949364644900102929432590) (lf 138546787581996) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389566517) (lf 1004418176765280294) (lf 8389566517) (lf 8389566517))) (node (node (lf 7600842263877932630150) (lf 138549404860460) (lf 7305757423382114566186) (lf 7600842263877932630150)) (node (lf 134702591025301) (lf 927827290380140572) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120901719) (lf 1135009369001230394) (lf 8120901719) (lf 8120901719)) (node (lf 1056879) (lf 1099000917913403462) (lf 1056879) (lf 1056879))) (node (node (lf 12550627467) (lf 981896879892283468) (lf 909835981749305414) (lf 12550627467)) (node (lf 138001394393267) (lf 109955994976296) (lf 138001394393267) (lf 138001394393267)) (node (lf 942187) (lf 1080987069562355788) (lf 942187) (lf 942187)) (node (lf 3195173) (lf 765686708812726280) (lf 3195173) (lf 3195173))) (node (node (lf 417827) (lf 1134986279256588304) (lf 417827) (lf 417827)) (node (lf 12027664488512367419398) (lf 900815587817930796) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 68727060930661) (lf 1098953083654496264) (lf 68727060930661) (lf 68727060930661)) (node (lf 3424597) (lf 9002776801278559600660) (lf 3424597) (lf 3424597)))) (node (node (node (lf 79790579942186610048679940) (lf 138549404860440) (lf 945846087204864036) (lf 79790579942186610048679940)) (node (lf 92484965266054652776169490) (lf 8053587992) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62127843418185) (lf 918833288083767348) (lf 62127843418185) (lf 62127843418185)) (node (lf 16577880247) (lf 972870984376451114) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 100066497396790) (lf 8707691962986127622194) (lf 14161191059)) (node (lf 101717107957927) (lf 7379535384781250838556) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 113257751363648) (lf 1794139) (lf 1794139)) (node (lf 2023663) (lf 1004421478253002834) (lf 2023663) (lf 2023663))) (node (node (lf 12684894365) (lf 1135020366734786638) (lf 1099008059235991632) (lf 12684894365)) (node (lf 33539064504349) (lf 100059853537320) (lf 33539064504349) (lf 33539064504349)) (node (lf 8929278100447367282850) (lf 9298239990318203011150) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 7305757404690416893960) (lf 3359023) (lf 3359023))) (node (node (lf 1026919682161262724) (lf 981863891657768976) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5436416071) (lf 100059853537324) (lf 5436416071) (lf 5436416071)) (node (lf 1080994218402152652) (lf 909832138022010900) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3178861) (lf 7453331363877431509012) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 9002983966861419020308) (lf 1597573)) (node (lf 1333096278779019300) (lf 117653515862040) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 12175328519691929477130) (lf 138546787123244) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 1657395039200723024) (lf 860288694903832612) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 13624500363) (lf 1080953531236483100) (lf 7969822193439333613606) (lf 13624500363)) (node (lf 33538661834773) (lf 123159664312344) (lf 33538661834773) (lf 33538661834773)) (node (lf 7852466259) (lf 1008918478931460150) (lf 7852466259) (lf 7852466259)) (node (lf 16846315739) (lf 1062947375842844722) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 107214866939962) (lf 8707755016679445807160) (lf 3691192343)) (node (lf 35737953558569) (lf 9298059818845317169180) (lf 35737953558569) (lf 35737953558569)) (node (lf 16980336797) (lf 7896134315027861192776) (lf 16980336797) (lf 16980336797)) (node (lf 3285391) (lf 7453151213295266594824) (lf 3285391) (lf 3285391))) (node (node (lf 1319063) (lf 138551552344184) (lf 1319063) (lf 1319063)) (node (lf 139100905971869) (lf 927851479636181032) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040911047) (lf 105013293342740) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 8707836055084459556872) (lf 3440961) (lf 3440961)))) (node (node (node (lf 172037) (lf 107212047908880) (lf 8707628904894762926116) (lf 172037)) (node (lf 1053944578863022218) (lf 15032746008) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7315497035) (lf 1080981565829988396) (lf 7315497035) (lf 7315497035)) (node (lf 16443662515) (lf 1098983323445657636) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301739535) (lf 102265520603180) (lf 8707836071577133973542) (lf 5301739535)) (node (lf 101716973740197) (lf 963856087935942684) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 9298059835337991585850) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067245757) (lf 1004421476776607804) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 84628054252200188107210760) (lf 138551552344128) (lf 909830484191166524) (lf 84628054252200188107210760)) (node (lf 12416630964) (lf 9298122869240100470812) (lf 12416630964) (lf 12416630964)) (node (lf 1827035) (lf 8043708269816829296716) (lf 1827035) (lf 1827035)) (node (lf 3424537) (lf 8707601867903835865096) (lf 3424537) (lf 3424537))) (node (node (lf 4362346525) (lf 837748699420786704) (lf 4362346525) (lf 4362346525)) (node (lf 11806492703664705601568) (lf 123159932780584) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 860288693024784392) (lf 7181262891) (lf 7181262891)) (node (lf 3244363) (lf 6567788569145960087572) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11208351879) (lf 10939269144) (lf 7305757420083579682852) (lf 11208351879)) (node (lf 11745419407) (lf 123157516566552) (lf 11745419407) (lf 11745419407)) (node (lf 131405532684431) (lf 819750793988456494) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135041812513980596) (lf 1062940778773078054) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1225023081257508878) (lf 107214061174830) (lf 8707709972986590625834) (lf 1225023081257508878)) (node (lf 134702322458773) (lf 1080949679992438812) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526426882073) (lf 109959216431168) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007711) (lf 972888576562495562) (lf 1007711) (lf 1007711))) (node (node (lf 1286173) (lf 1080976071694614604) (lf 1098987168514834502) (lf 1286173)) (node (lf 102816351084699) (lf 119852807585832) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990885) (lf 1135019264605880396) (lf 1990885) (lf 1990885)) (node (lf 3326245) (lf 9002776794681489833992) (lf 3326245) (lf 3326245))) (node (node (lf 1466531) (lf 8043699229632225706000) (lf 1466531) (lf 1466531)) (node (lf 127007486189767) (lf 819754091852234796) (lf 127007486189767) (lf 127007486189767)) (node (lf 68726792429613) (lf 860278798225293332) (lf 68726792429613) (lf 68726792429613)) (node (lf 3490135) (lf 7748434233061047418900) (lf 3490135) (lf 3490135)))) (node (node (node (lf 79174032212100) (lf 85764860043292) (lf 8707809048879858073636) (lf 79174032212100)) (node (lf 92487031319406406267060242) (lf 981894675969933336) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 12396716465226540220488) (lf 1008923976355463220) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1112522164304265398) (lf 1098971775352168490) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 14161240211) (lf 981884785264377910) (lf 9002857882564526833714) (lf 14161240211)) (node (lf 135802102669479) (lf 8855274910680699322396) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825607806998102042) (lf 1080981565829988416) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445859000902036996286) (lf 1098993765584617535) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286293) (lf 123159665205334) (lf 1286293) (lf 1286293)) (node (lf 35738221977645) (lf 100063611633704) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315693605) (lf 981902374564741206) (lf 7315693605) (lf 7315693605)) (node (lf 3162419) (lf 7969840191345168711688) (lf 3162419) (lf 3162419))) (node (node (lf 25841275035655) (lf 85764859985944) (lf 25841275035655) (lf 25841275035655)) (node (lf 44535120453641) (lf 102258876825644) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 945860935041040404) (lf 1957999) (lf 1957999)) (node (lf 3285391) (lf 8707709960891962720276) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597575) (lf 3473789) (lf 6789149506826970382372) (lf 1597575)) (node (lf 32438747504683) (lf 8053391384) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813212455051) (lf 109959216431148) (lf 113813212455051) (lf 113813212455051)) (node (lf 1974511) (lf 891817740586237988) (lf 1974511) (lf 1974511))) (node (node (lf 10537279621) (lf 1135014318951071772) (lf 846767994779959334) (lf 10537279621)) (node (lf 64324987412501) (lf 123159932780568) (lf 64324987412501) (lf 64324987412501)) (node (lf 7852417045) (lf 1008926175512969270) (lf 7852417045) (lf 7852417045)) (node (lf 16846119099) (lf 1004406083345154104) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 112163272884288) (lf 972878680488017976) (lf 14429642899)) (node (lf 66524279136297) (lf 8855355975473992138780) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980222109) (lf 8043744296414825070664) (lf 16980222109) (lf 16980222109)) (node (lf 3178761) (lf 8707529810309797806088) (lf 3178761) (lf 3178761))) (node (node (lf 1269911) (lf 702640709660016656) (lf 1269911) (lf 1269911)) (node (lf 138551150149788) (lf 963882476215304232) (lf 138551150149788) (lf 138551150149788)) (node (lf 15503777959) (lf 115461539487826) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 6272631656766815633428) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 107212048367632) (lf 801730898994544676) (lf 11074084997)) (node (lf 59927477723179) (lf 95661806960664) (lf 59927477723179) (lf 59927477723179)) (node (lf 1679563) (lf 1080983764853276716) (lf 1679563) (lf 1679563)) (node (lf 16846315699) (lf 860285396503117862) (lf 16846315699) (lf 16846315699))) (node (node (lf 9731956871) (lf 112163272884268) (lf 801734197529428010) (lf 9731956871)) (node (lf 134702859460787) (lf 1134992876326158364) (lf 134702859460787) (lf 134702859460787)) (node (lf 118211661586583) (lf 9298086856935755857978) (lf 118211661586583) (lf 118211661586583)) (node (lf 141304224653501) (lf 1098981670956818492) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6107144219) (lf 123158725419080) (lf 972880879511273532) (lf 6107144219)) (node (lf 1515702) (lf 1135030261869674524) (lf 1515702) (lf 1515702)) (node (lf 15101272225) (lf 8043744298613848326220) (lf 15101272225) (lf 15101272225)) (node (lf 3440925) (lf 747672310303211528) (lf 3440925) (lf 3440925))) (node (node (lf 10805813393) (lf 123154966347792) (lf 10805813393) (lf 10805813393)) (node (lf 1728707) (lf 131956428636200) (lf 1728707) (lf 1728707)) (node (lf 16040943819) (lf 909801897895477256) (lf 16040943819) (lf 16040943819)) (node (lf 3490127) (lf 7748380189865518874644) (lf 3490127) (lf 3490127)))) (node (node (node (lf 13356032135) (lf 113262784528408) (lf 8707709969688055742500) (lf 13356032135)) (node (lf 131403384971407) (lf 1135009369000722456) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071978770998018190) (lf 1008926174976098350) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 138554908639412) (lf 860285396771553322) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10805715081) (lf 123156980588590) (lf 972870983906623530) (lf 10805715081)) (node (lf 9002857884217955877012) (lf 7527082315773431414812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426767385) (lf 981896874993221696) (lf 66526426767385) (lf 66526426767385)) (node (lf 115457138689183988937637950) (lf 1098989372571549770) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1279055281669775386) (lf 1135019269370642508) (lf 972888576092667978) (lf 1279055281669775386)) (node (lf 9224227824150620029098) (lf 138546786959400) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 9298122896727891165262) (lf 1990887) (lf 1990887)) (node (lf 3375401) (lf 9002812823478508863496) (lf 3375401) (lf 3375401))) (node (node (lf 55528357437477) (lf 927820696129224720) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023109831) (lf 918833285130780716) (lf 127008023109831) (lf 127008023109831)) (node (lf 110016382146554406048989228) (lf 860285395295158292) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3440987) (lf 7305739396888977145876) (lf 3440987) (lf 3440987)))) (node (node (node (lf 109960827576454) (lf 819744752848519196) (lf 9003074047650059616292) (lf 109960827576454)) (node (lf 133603213615283) (lf 963882476215304216) (lf 133603213615283) (lf 133603213615283)) (node (lf 12396716465226405969936) (lf 123157382889524) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 113643749955258445950812216) (lf 860290894866645042) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 29139004497941) (lf 1135007172595253302) (lf 1062947375842721842) (lf 29139004497941)) (node (lf 135801968418967) (lf 918820090991345692) (lf 135801968418967) (lf 135801968418967)) (node (lf 16846119115) (lf 131956428636224) (lf 16846119115) (lf 16846119115)) (node (lf 8658034801) (lf 1062968266563772504) (lf 8658034801) (lf 8658034801))) (node (node (lf 270359) (lf 123159933640794) (lf 270359) (lf 270359)) (node (lf 68723839311917) (lf 102262634922024) (lf 68723839311917) (lf 68723839311917)) (node (lf 1941733) (lf 1135030265761988694) (lf 1941733) (lf 1941733)) (node (lf 3326259) (lf 7969885227341442498568) (lf 3326259) (lf 3326259))) (node (node (lf 88859811084653856798556166) (lf 927827290380009496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973286921) (lf 123157785034796) (lf 5973286921) (lf 5973286921)) (node (lf 16175194347) (lf 972858889748545556) (lf 16175194347) (lf 16175194347)) (node (lf 3457393) (lf 9002902902068126203924) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 90119) (lf 3408249) (lf 972858889278717972) (lf 90119)) (node (lf 1035923583015338118) (lf 2953117720) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 118760746303624) (lf 112155286831148) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040943791) (lf 1098959680724262932) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171595) (lf 927831143905607708) (lf 8707628905994274553894) (lf 1171595)) (node (lf 8929061901273685835922) (lf 1135019264605519896) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605092909203) (lf 9297996782744185028662) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615707) (lf 122607492530226) (lf 8389615707) (lf 8389615707))) (node (node (lf 810733704834072708) (lf 918841538850160698) (lf 7453331383668640809016) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 1080949679992602652) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407790235) (lf 138546787582016) (lf 138003407790235) (lf 138003407790235)) (node (lf 17248952545) (lf 1099008059235991647) (lf 17248952545) (lf 17248952545))) (node (node (lf 516123) (lf 15033720952) (lf 516123) (lf 516123)) (node (lf 68723570745373) (lf 117653516058664) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443547813) (lf 123159933026394) (lf 16443547813) (lf 16443547813)) (node (lf 3473723) (lf 9002920909869565952008) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3441023) (lf 9002758795676143108132) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 102258474057752) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 112158239719468) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1990771) (lf 945846088077295652) (lf 1990771) (lf 1990771))) (node (node (lf 918820095555354756) (lf 112161125400616) (lf 8707755006783841157158) (lf 918820095555354756)) (node (lf 64325255864357) (lf 138553498501144) (lf 64325255864357) (lf 64325255864357)) (node (lf 1761367) (lf 963872580610555962) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227619436) (lf 1062954527768805432) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 31337759285257) (lf 119859854393408) (lf 9002956965054864048184) (lf 31337759285257)) (node (lf 31339638497305) (lf 1008919576698273820) (lf 31339638497305) (lf 31339638497305)) (node (lf 138553096503452) (lf 8855419050058031251528) (lf 138553096503452) (lf 138553096503452)) (node (lf 3408145) (lf 6789140484234552836104) (lf 3408145) (lf 3408145))) (node (node (lf 1564823) (lf 1008892088101863440) (lf 1564823) (lf 1564823)) (node (lf 516143) (lf 963883575726948392) (lf 516143) (lf 516143)) (node (lf 131956832239816) (lf 1004384089891045384) (lf 131956832239816) (lf 131956832239816)) (node (lf 3342661) (lf 7453223277486374420500) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617319431) (lf 10939072536) (lf 7305739405685070168100) (lf 2617319431)) (node (lf 25841409253391) (lf 98964099989528) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028331806795) (lf 138553498501164) (lf 61028331806795) (lf 61028331806795)) (node (lf 8389599349) (lf 909832139229970470) (lf 8389599349) (lf 8389599349))) (node (node (lf 11745222791) (lf 15033983020) (lf 7748461266753439596586) (lf 11745222791)) (node (lf 134702859493557) (lf 85766202294300) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061472918) (lf 123157785542714) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345131196) (lf 1004421477447696454) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698127515) (lf 1135017070347386952) (lf 8707836083671761879100) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 100059182366760) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942181) (lf 8855419052257054507084) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 6789167505832317108232) (lf 3490079) (lf 3490079))) (node (node (lf 303139) (lf 1008908580776525840) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 138546787581992) (lf 1630279) (lf 1630279)) (node (lf 9224444023324234301610) (lf 1004421473286946824) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227987) (lf 6936741465019331723284) (lf 3227987) (lf 3227987)))) (node (node (node (lf 40133852274697) (lf 15033720856) (lf 909817290051633188) (lf 40133852274697)) (node (lf 16107552912) (lf 119852807749656) (lf 16107552912) (lf 16107552912)) (node (lf 62127843434569) (lf 1135006070465888308) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 945860936517435434) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 1135014320159031342) (lf 6936804531906789441586) (lf 10134659219)) (node (lf 65424633258023) (lf 7896026204447548293148) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564376776) (lf 963883575726948416) (lf 14564376776) (lf 14564376776)) (node (lf 2056439) (lf 129755190755408) (lf 2056439) (lf 2056439))) (node (node (lf 1286299) (lf 123159128334414) (lf 1098993765584617552) (lf 1286299)) (node (lf 35738222026797) (lf 123157382332456) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925283) (lf 123159127720014) (lf 1925283) (lf 1925283)) (node (lf 3260715) (lf 7969822176946659196936) (lf 3260715) (lf 3260715))) (node (node (lf 88255274414894044026257412) (lf 9298122862643030704144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466154191170060422) (lf 98964099989548) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091621) (lf 1004406080929234964) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162467) (lf 8707691946493453205524) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1138821) (lf 3539321) (lf 8707809040083765051412) (lf 1138821)) (node (lf 22542605918217) (lf 109955994943512) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328519692063703115) (lf 15032909868) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1657395039200723052) (lf 860280998322323492) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 11476787339) (lf 981891931620196380) (lf 6936804525309719674918) (lf 11476787339)) (node (lf 31339638579221) (lf 113257751363608) (lf 31339638579221) (lf 31339638579221)) (node (lf 1089990970752647314) (lf 1135007169977516086) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599019) (lf 972875382422962226) (lf 16980599019) (lf 16980599019))) (node (node (lf 810733704834072708) (lf 123157785894970) (lf 9002857885863061717048) (lf 810733704834072708)) (node (lf 31339772813353) (lf 7600959364060951412764) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101288605) (lf 1008918480139419720) (lf 15101288605) (lf 15101288605)) (node (lf 3219847) (lf 6789068426640514777096) (lf 3219847) (lf 3219847))) (node (node (lf 778255) (lf 131954482544752) (lf 778255) (lf 778255)) (node (lf 103916399665309) (lf 8053588008) (lf 103916399665309) (lf 103916399665309)) (node (lf 2023655) (lf 131956428701808) (lf 2023655) (lf 2023655)) (node (lf 3350935) (lf 1098953083654373384) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 734172510832263184) (lf 7453250307880231714852) (lf 2483101701)) (node (lf 837765199679471754) (lf 113254932512792) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1679437) (lf 1135020364117164076) (lf 1679437) (lf 1679437)) (node (lf 16577896691) (lf 1004421475165995044) (lf 16577896691) (lf 16577896691))) (node (node (lf 112160656195716) (lf 95668450738220) (lf 1098969576328790054) (lf 112160656195716)) (node (lf 64325524299797) (lf 85766202261532) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441748167) (lf 1135009369000771642) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020088513050675347516) (lf 945860937725395004) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 84628054144109948558278664) (lf 131954482479168) (lf 891816085681651772) (lf 84628054144109948558278664)) (node (lf 66524816023593) (lf 1008923974744850460) (lf 66524816023593) (lf 66524816023593)) (node (lf 778327) (lf 123158725066824) (lf 778327) (lf 778327)) (node (lf 3522833) (lf 738665111048454152) (lf 3522833) (lf 3522833))) (node (node (lf 8191210140627507527822) (lf 123154966315024) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11806208975238779568160) (lf 123159664312360) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925227) (lf 860278797419986952) (lf 1925227) (lf 1925227)) (node (lf 3293511) (lf 8707601874500905631764) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10134560903) (lf 107214597963800) (lf 7969822192339821985828) (lf 10134560903)) (node (lf 11745452199) (lf 900819985864507416) (lf 11745452199) (lf 11745452199)) (node (lf 131405532717255) (lf 6715425586424339398702) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104664576181) (lf 972868785353195558) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1187857) (lf 810743601377476654) (lf 7453331375972059414570) (lf 1187857)) (node (lf 103915996881045) (lf 963856087935975452) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401625) (lf 927851479636181056) (lf 5973401625) (lf 5973401625)) (node (lf 1056863) (lf 945866978798223434) (lf 1056863) (lf 1056863))) (node (node (lf 14698111115) (lf 981896882039767116) (lf 8707773038774536716358) (lf 14698111115)) (node (lf 103916399583387) (lf 112155286667304) (lf 103916399583387) (lf 103916399583387)) (node (lf 13060808272824844976162) (lf 123158993502284) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 3227941) (lf 7748398197666958622728) (lf 3227941) (lf 3227941))) (node (node (lf 1351843) (lf 7527172381168909221904) (lf 1351843) (lf 1351843)) (node (lf 12027736546106405347334) (lf 918829986595848236) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 68727060930637) (lf 860277698713649172) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359063) (lf 6789203541226405904404) (lf 3359063) (lf 3359063)))) (node (node (node (lf 79791760533807327459983364) (lf 138551552344088) (lf 972867685371740196) (lf 79791760533807327459983364)) (node (lf 92487031319406406334308386) (lf 138546787123224) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 44535388905489) (lf 9298077846437966217268) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577781975) (lf 1062954526829281322) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 107214598045750) (lf 9002839868166017318962) (lf 12013723795)) (node (lf 101717107957911) (lf 7527109337371195686940) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765696389844703002698) (lf 1135020364117164096) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 2023647) (lf 1062964973599031378) (lf 2023647) (lf 2023647))) (node (node (lf 1319069) (lf 1135020368882270286) (lf 8707836095766389784658) (lf 1319069)) (node (lf 33539064438813) (lf 900819985864507432) (lf 33539064438813) (lf 33539064438813)) (node (lf 1876069) (lf 1135020364117508174) (lf 1876069) (lf 1876069)) (node (lf 3408175) (lf 7453331357280361742344) (lf 3408175) (lf 3408175))) (node (node (lf 1026919682161262724) (lf 9298140877041540218896) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973286983) (lf 918834384642424876) (lf 5973286983) (lf 5973286983)) (node (lf 1135039063399416012) (lf 909808494965243924) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3195245) (lf 846758099175309332) (lf 3195245) (lf 3195245))))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 9003074038853966594068) (lf 1138823)) (node (lf 1333096278779019272) (lf 119852807553048) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 12175328519692063694858) (lf 918844280247222316) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1657395039200706640) (lf 1004403882979688484) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 10537279627) (lf 1080971123422527516) (lf 8707691956389057855526) (lf 10537279627)) (node (lf 64325524299827) (lf 1080981565829988376) (lf 64325524299827) (lf 64325524299827)) (node (lf 5973368853) (lf 8043708257722201391158) (lf 5973368853) (lf 5973368853)) (node (lf 16846315707) (lf 1062972119552196658) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 1135009371618508858) (lf 909828285167910968) (lf 5838675991)) (node (lf 35737953558553) (lf 7600977378459460927516) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980385997) (lf 1008919579651063880) (lf 16980385997) (lf 16980385997)) (node (lf 3293443) (lf 666607517010395144) (lf 3293443) (lf 3293443))) (node (node (lf 1319055) (lf 79167790186512) (lf 1319055) (lf 1319055)) (node (lf 103916332548252) (lf 981894675969933352) (lf 103916332548252) (lf 103916332548252)) (node (lf 16040911015) (lf 105015306608690) (lf 16040911015) (lf 16040911015)) (node (lf 3473729) (lf 9002983960264349253640) (lf 3473729) (lf 3473729)))) (node (node (node (lf 303109) (lf 918823943845543952) (lf 9002776810074652622884) (lf 303109)) (node (lf 8633913991695749628042) (lf 131948911886360) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7315529805) (lf 117655797940268) (lf 7315529805) (lf 7315529805)) (node (lf 16577880275) (lf 1098968476817285156) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154239499) (lf 10939269164) (lf 9002983976757023670310) (lf 3154239499)) (node (lf 101716973740181) (lf 123155771621404) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 8855355991966666555450) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067180221) (lf 1062954528037240892) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 84628054252200188107194376) (lf 918844286085726280) (lf 7748542341442337062972) (lf 84628054252200188107194376)) (node (lf 12416630964) (lf 981870488727535644) (lf 12416630964) (lf 12416630964)) (node (lf 1827031) (lf 1008919579919499340) (lf 1827031) (lf 1827031)) (node (lf 3490073) (lf 9002749773083725561864) (lf 3490073) (lf 3490073))) (node (node (lf 2214797329) (lf 79169132527632) (lf 2214797329) (lf 2214797329)) (node (lf 11806492703664705568800) (lf 1080983764853276712) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040960235) (lf 1004403881100640264) (lf 16040960235) (lf 16040960235)) (node (lf 3293515) (lf 6789149498030877360148) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13355835527) (lf 13086752792) (lf 7453331372673524531236) (lf 13355835527)) (node (lf 16040452263) (lf 100063611633688) (lf 16040452263) (lf 16040452263)) (node (lf 1071978770998051014) (lf 9297996778346138517550) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 138554908754100) (lf 1098983323579875366) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 10035389081661512728584) (lf 918829992434565166) (lf 891806190077001770) (lf 10035389081661512728584)) (node (lf 6936804533563976614036) (lf 85769960390684) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120901705) (lf 1135017065582231616) (lf 8120901705) (lf 8120901705)) (node (lf 974959) (lf 1004421477716131914) (lf 974959) (lf 974959))) (node (node (lf 10478020867438799962132) (lf 1080976073842098252) (lf 9002956972751445442630) (lf 10478020867438799962132)) (node (lf 138001260109979) (lf 15032746024) (lf 138001260109979) (lf 138001260109979)) (node (lf 1876163) (lf 8043744299713359953998) (lf 1876163) (lf 1876163)) (node (lf 3162407) (lf 6936777487219280986120) (lf 3162407) (lf 3162407))) (node (node (lf 1351717) (lf 1008918476381323280) (lf 1351717) (lf 1351717)) (node (lf 113812943986823) (lf 837768490630152236) (lf 113812943986823) (lf 113812943986823)) (node (lf 68726792233005) (lf 1004393986301149204) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539287) (lf 7969795161945964691476) (lf 3539287) (lf 3539287)))) (node (node (node (lf 900799099506311300) (lf 89620667007004) (lf 9002956954059747770404) (lf 900799099506311300)) (node (lf 102816619602099) (lf 123158724673560) (lf 102816619602099) (lf 102816619602099)) (node (lf 12396576851988690042896) (lf 963869284357554228) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 66528305946681) (lf 1099000916034355242) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161436819) (lf 981891933365026870) (lf 909824986633027634) (lf 14161436819)) (node (lf 135802102669463) (lf 837755300651417628) (lf 135802102669463) (lf 135802102669463)) (node (lf 14698569931) (lf 117655797940288) (lf 14698569931) (lf 14698569931)) (node (lf 8658067577) (lf 1098993765584724050) (lf 8658067577) (lf 8658067577))) (node (node (lf 12684861589) (lf 117660831383638) (lf 12684861589) (lf 12684861589)) (node (lf 35738221977629) (lf 102258876825640) (lf 35738221977629) (lf 35738221977629)) (node (lf 958565) (lf 9298140915524447191126) (lf 958565) (lf 958565)) (node (lf 3227955) (lf 8707709954294892953608) (lf 3227955) (lf 3227955))) (node (node (lf 56628003282983) (lf 837755296490422296) (lf 56628003282983) (lf 56628003282983)) (node (lf 48933166964745) (lf 900822184887795756) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584211023) (lf 945837291984273428) (lf 7584211023) (lf 7584211023)) (node (lf 3375473) (lf 9002857866071852417044) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1204363) (lf 3539325) (lf 6936723459416915230756) (lf 1204363)) (node (lf 25841543503883) (lf 138546786926616) (lf 25841543503883) (lf 25841543503883)) (node (lf 129207314784459) (lf 1135017065582231596) (lf 129207314784459) (lf 129207314784459)) (node (lf 17248952557) (lf 891802892548751396) (lf 17248952557) (lf 17248952557))) (node (node (lf 13758505093) (lf 10939105320) (lf 7969840207837843128358) (lf 13758505093)) (node (lf 33538930286629) (lf 119854821228568) (lf 33538930286629) (lf 33538930286629)) (node (lf 958553) (lf 123157517107254) (lf 958553) (lf 958553)) (node (lf 9298289549712696230074) (lf 945860937456959544) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12282159239) (lf 113260637044800) (lf 1062950674377605176) (lf 12282159239)) (node (lf 66524279136281) (lf 918820093944234012) (lf 66524279136281) (lf 66524279136281)) (node (lf 138553499271372) (lf 1008923977697640520) (lf 138553499271372) (lf 138553499271372)) (node (lf 3211529) (lf 9002677715489687502856) (lf 3211529) (lf 3211529))) (node (node (lf 1269903) (lf 6862891436130552741904) (lf 1269903) (lf 1269903)) (node (lf 1564735) (lf 123158993141800) (lf 1564735) (lf 1564735)) (node (lf 16175128777) (lf 118760074371160) (lf 16175128777) (lf 16175128777)) (node (lf 3178821) (lf 6567779561946705330196) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1220741) (lf 1134996725959720976) (lf 7969795170742057713700) (lf 1220741)) (node (lf 59927477723173) (lf 98960341893144) (lf 59927477723173) (lf 59927477723173)) (node (lf 15906480331) (lf 119854821228588) (lf 15906480331) (lf 15906480331)) (node (lf 16309182643) (lf 1004400584578973734) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745239183) (lf 113260637044780) (lf 9002812842170206535722) (lf 11745239183)) (node (lf 99517816152213) (lf 783712100156801052) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116066455) (lf 8043744288718243676218) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249050813) (lf 1099000917242314812) (lf 17249050813) (lf 17249050813))) (node (node (lf 6107389979) (lf 123158725681224) (lf 1062952873400860732) (lf 6107389979)) (node (lf 1515700) (lf 9298239962830412316700) (lf 1515700) (lf 1515700)) (node (lf 17248821409) (lf 1008923977966075980) (lf 17248821409) (lf 17248821409)) (node (lf 3490077) (lf 7969741112153366380552) (lf 3490077) (lf 3490077))) (node (node (lf 15100813469) (lf 1134986279256424464) (lf 15100813469) (lf 15100813469)) (node (lf 630857) (lf 15033368616) (lf 630857) (lf 630857)) (node (lf 16040943787) (lf 122604673957896) (lf 16040943787) (lf 16040943787)) (node (lf 3178833) (lf 7969741118750436147220) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7305658333200028598407) (lf 117658683621400) (lf 9002857874867945439268) (lf 7305658333200028598407)) (node (lf 8781505959233624260750) (lf 109955995140120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8781650092016033906830) (lf 6863008549512073887796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 1004400584847409194) (lf 2023543) (lf 2023543))) (node (node (lf 1187977) (lf 123158389964846) (lf 1062942977796210730) (lf 1187977)) (node (lf 9002857885867424645268) (lf 810733702887145500) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509769) (lf 123158993141824) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105595) (lf 1098989367538212938) (lf 2105595) (lf 2105595))) (node (node (lf 1279055281468424212) (lf 963883583041880142) (lf 1062960569982255178) (lf 1279055281468424212)) (node (lf 9224227824150620029082) (lf 900815587817930792) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 1008926177123582030) (lf 1892547) (lf 1892547)) (node (lf 3424553) (lf 6936804508817045258248) (lf 3424553) (lf 3424553))) (node (node (lf 88253503491431971867082756) (lf 9298086833846011674640) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393151111) (lf 927840484519739436) (lf 118211393151111) (lf 118211393151111)) (node (lf 110016824881924623630434348) (lf 1004400583371014164) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3490139) (lf 7453313349478921994260) (lf 3490139) (lf 3490139)))) (node (node (node (lf 109960827576452) (lf 878301993364799516) (lf 6567806593440074252326) (lf 109960827576452)) (node (lf 6863008549520194945170) (lf 981896874993221656) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728595) (lf 1080962874669400116) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466033208) (lf 1004406082942500914) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1946361877) (lf 1135014320695902262) (lf 1098976173398556722) (lf 1946361877)) (node (lf 135801968320663) (lf 927827290380304412) (lf 135801968320663) (lf 135801968320663)) (node (lf 14698504347) (lf 15033368640) (lf 14698504347) (lf 14698504347)) (node (lf 8658034753) (lf 1098997069152944216) (lf 8658034753) (lf 8658034753))) (node (node (lf 270351) (lf 119859854639194) (lf 270351) (lf 270351)) (node (lf 68723839311901) (lf 1135009369000722472) (lf 68723839311901) (lf 68723839311901)) (node (lf 2007269) (lf 1080981566367072342) (lf 2007269) (lf 2007269)) (node (lf 3359031) (lf 8707754990291166740488) (lf 3359031) (lf 3359031))) (node (node (lf 88859811120682653817520134) (lf 963856087935844376) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564270279) (lf 1080966172666970156) (lf 14564270279) (lf 14564270279)) (node (lf 16175194343) (lf 1004421474092253204) (lf 16175194343) (lf 16175194343)) (node (lf 3482023) (lf 909808493958610964) (lf 3482023) (lf 3482023)))))))
set_option maxRecDepth 524288 in
private def p31512 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2934506831914152936198831f16d90c76199831d065e2932925c5930b49492601d807496eb1dd43cf448d8c7e123252bcb7514ad48be9178b0915ee0d9c56b52478a6e19bc1ec84c6a1673f0c24d90b2a48b3fdc24d9144891b03dc2465243877617142b6522fa45e304c1b48c00a48300fc8cf523f954a2efc03289f086bf0ea41af4b75a47e0cb418b8b74a47f2e3c18d8c8c94af295c50e831514d948f6076848ea477005400e8074a47314dc29984e4a46f0a1c014822b029a0d8291ac051041148ce29a8537091148c62cd85970de909c60e68270a45f0dbc1bd8caca45b30dc2408c3ea4570ef4076848ca4531a4c1af522799c62c7c1b48cb8a36b1c0c8da5225877a1232527ca4f062a297a390c7e30e4101ee01d807aa4470ee41ff859107c948860e885930409487e059824c86c30ea41b0521d87521a4c1b0521b8b8a025411a45418e0e150290cc4dd1a3d134e26a84d31a5d485e7a38fc50252432290ac6f90d55484e0e58085045101060e780408f4b1f8c3d241ef8c4a187437a4041808207ba908c6c3062119762ce865ca41f040c0ad445b8a66030422d520d8ffe1ff430a520b8bf20e9c059824aa4131bec1d941ed839e0b540f65207886e15cc1e25205810a089a3bac8110ee9480e90185d10ba63542901cc250b9e311a0f6c04303d9480607b849085d30e94174406f80620f1403791ff8e321e828fec031078947ee1dc805701960fa2103c1d100ba095c10351f985da19728fbc08d084d47d60a38143084d47ce29b85f3005205040d751f18f221db6411876c8e77206439d40af8d1e1a342b640ab8156003c05751ef83a2081a8f6c08d085119760e8865ca3d71704214842500421a542b651e9841e41c27c1cf8d086a3e0a8f3c57f0b4947960c280d4a3c704f427951938a72032c8c951cf811a10aa8e6c57d0b7217b28e4c58103d701040f551bd874a07cc2fc824d03160baa8ddc03f232e00a28dbc3a90d3646d62fe86f4a36314d41d4869d0de91fb62a787ed0bc1466e2c5804b07a1448e10781e30fe301c438fc74d0e33204c38f470d8ade160482781c7006e1c3438c91e303cd1c662b78581209e15f4894857f225600dc3868719221646f47518ea5047646c48cd91cd219242541078f67007247243d8c0df00e91c660e38711855a08fc0f3470d8afa44a48dd857f22561d4c38c87a50e22442c8f290eb0c52478c3a5870d0f621dd42c0857d2252413c01b81c70ade15642ab85550aa60f148e791b5093246dc8919119091e16c427684150012021413990c9068208d2388c74f0e221fc42c0904f0afe44ac2be91290ade1a9411f91e70bc246dc2d89118a3cf15fc895857d225210d48db9118a3cb15fc89584a31fca0aec01f8173239e043a8f1c5810afe413c895828905620ab414d8fe5221643ac8f0c0eb23c146f62c0904f006e071c2bf912b0afa44a42b785590aa6078c0f2823b236246f28cdc5590aa608ec8d8919b2191478601f91df82e6041a8eec6930de9476e8e1874ea3b31f3c4118730a36f128c24c8fe5224603b48db51d78f521e7a8dbc5570aaa12648db47ed8fda20443f351cd8ab2154c11d91cca3ab16c42ee51d38072037c05451d1838e0ab411c81e6a39f128c7f2849901da448a8e6c2352191472e052816302d206ba8e4c04f009a00348df834f035d471e1e285e1238b1e8c8e1c8030fe1470606f80a4a37f05b406e80a4a37b08fc14d90c9046a442c1a490eaa36b0fac8da51bb886e44728dcc67302460c128dad1b5094612647f291232372444c1f6911ca373008c2aa801f091e053c2468551002e003c7518ea507ca12f406281af02d604228dbd12309ee123a8dac57f225546ce3d888110f3d46c611d808b219146be00b800f00f146b60ba81088c3f187c30c86f4a35719cc09184c4a353045c33291a7826a469634091a38e6e1f9440651a1880a01f20f4c3a5022a199c17586810efe208c40241118b0207a2085c1110022042a8cfc08b014901fe0e781d31e4501f603f800d00f9178e29985408bbf164c1798059041115162f185450bbd4676045919b849e08ca8ccc107003e465c07080a4a32f03a407381aea32b12fc33a51938c16116a8c2c1d5058246123adc53908b51c6e38d875a8f5f1f8c3d7518d849e099a3b1d18d0ec5464640887b08f531c343d4502f8b6616c481747ab90221d8a3bcc2c5067d1c3e38787b28e2b1c543bc470f8e1e1eaa8c7c7b1231b20443f6475990261d623dbc7190f6d07ae0e781ea8eaf20443ab4777839e16040f547658eee200c3b2518b839e07ba8c4c1cf0b0207ba395c7ff0e5517ce08e8121005117be2f985530bdd461e08f811b005110e62eb84388cbb017410446578a6a106422d43b587420ed2188c65d0aaa195a186c30d06220cac1898a4c86230c34646831114d90c36192830d0646295a8c2c0eb0c6a0a0a8bfc143028e10aa8bec2ed0671078e0e381e2a1cf45f48bf90e6a1d343a48c2828b053e40f28c2d0f1051a41628bfd17f20be0a3487a517da2fa0a8c145829f2085460e4a784811295460637286df028a0d7a8bfc291054e40ea873d0e722fb45f414b82ad207145f6829829321dd439e82290e70536443a8bdc4671a6d276e237846113b545e623684631a2d43a6874904b052644228bbc05500b206ba8bac03f021d) (ReplayFast.packedGroup 6 0x1ee48f98519087231b2965c6210bdd4b2680484a322d947ce8f98c81258f02ac962c51718f94b0e2bf8658a58303fc0ac51f395be47cc63252bf876a057495ec73f0f3147ce4e181b3250a1e6439f872d06fe47928dfc5cf237d050e04e91f2828305040a18028a577045409a52b9835e0be412f521d828a487295bc66b0de9112e2fd844aa56b1a5c1af86398c721bd2959c5fb04954ac634d8360a37f02cc2fc91bea50b0dfc94252af86f62f9a905c6ed04bd086e10d920aa55b04ec3448346a55716ec11852a98df64a9e1da86ad254b1fd43c952a38eaa1e9a950c68b081613ca94fd25902694a768c38306a5371a74284529981fe04c294bc0b325254a5601f80a6a5270ed4948d26d01a91d1639d8744a51f1ab43a0c741103d4a3609f868b068d4a2e2c9805123dd47968f2815ca513164c8f75287822e04d2942c6fb07694a0e2858c7b027a1a1c278815b093a1aaa940c1b1148d49fe930812ea4fb01a406b527b8d0e13ca93cc1b9148d49de8ed85e0a4eb1b4c30752738a3231f2366c4192325185e07f815a8c23185c3668610a4e31c041da4c7798ee291a937c5f5049549b6396879896d748145b5926b8a3631f2934c57f0b51499e04680ac90031e6c40052618e761cca5b5cadf148e06c45b5836518ca4984932c7990e7e498e0d880ff02c1498619683ae98ef06c40e085e30996137c2868c7718f603fc08b813d0902056c39e87390fa61f6425586d109e1496639b8798a4ab04f43439251890213c291bc5fb049948d62c99234a43f16442d4472f81ae1cbc30a52098d0e13c2902c179073913be20584eea3d706fc2f15189808646228f1c11702614746026804f035d472e2be85a4832306443f451bf81aa184c397c72f100146d6300845ca35300e4052919d802e01d28ccc57d2495448e1e984c694af02d406b482d83aa48da415c03f233120a601f91ca904f074492c4825805e448a411c4d5235107a618f81e8903314b492a4817875a4942409c68f236920461d3921e863b0c7452b480b87424822401c5b524091ffe29691e28fcb15e48e847e3807246fa3efc3bb23d51e760e9919c84db073413641df838e077a1dbc3a1076d092e1d3824a844b072c1124229839608a2113c1cb044d0bae1d282ea83ff07240ff41fd839207f20fdc1c903f509361d3824c83cb071c0f241e1838e0782111c1cb0445079e0e381e684eb073413a4273839a09ca137c1cd04dd0ece1d083b287630e841d843af87420eba279c52d09e5112e298844a89df14b427747178f3a1c5a3cdc79d0f351cbe3ce872e83231f940c8473f8fca1cfa3dcc7e50f711ef63f287bc8f1f1f943ef472d8fca1cb239bc7e50e6d1d563c787548e471e3c391477d8f1e1df2005c7e300151f163f187c48ffb1ffc3fe47718ffe1dc23b5c7ff0ed51f3640587cc8fa7202c3e947f59032205a3edc8190fb51f2e40c87ca8f0b20643c2474990461d22389c8230e251f6641187d88f9f208c3e747bb90461eea3c1c8230f051dfe411877e8f1b1fd43c647c390061f0a3dac8030f691f0640987c08a9f20442a7470b90221c2a36ec8290db9208641686dc8fd7209436e47e990561b723f3c8270db91d2641086dc8a9f1f9c2a747478fd6153a3a1c7e90a9d06463a381908e2f1d240c847138e860642005c71700151c46389800a8e171c2c0054571838e15c4388434587460d121a3c3a3068d13d629684f489e314b427844ab8a5e12aa256c52f09591136298844ca2f711b48bd4c8983a63222929c3a924a515062998540a46b074491a524383a6490a914c3a9245148f61de923ca3f316748fc52138b6a484a8fac3bb23e947de1dd91f6a40318fc90051cf8776473a088c1cf022147b61dd91ec84bf0eb412f445f8a72117a117c1d3045d08ce0e982328463074c118442d877610b2213c3bb084d10961dd842488b314e422c44578a72115a22ec53908b90c0e1d58302860f0eac183430987560c22244c3bd09110d8e1d4836286bb0ea41ae435b87520d6a104c1d1041108160e8820484170744105423583a608d213fc1d504fd0a0e0ea828289230ef4248448b877a122a101c1d104050f9e1dc83e6899314dc26444c78a6e131a262c53709890c061d58300860b0eac182428783aa0a1a140c1d505010a160ea8284846f074c11b43e987720fa21f2c3b907c90f861dc83e087c70ee41f14429877610a2215c3bb0855123e1de848e898314dc26044c38a6e130a32bc6010cad142629a8508a2ff0eec8bf468d87721a322c2c58503d548ce1de9232a437074c90d41ed8b0e07b28d5c537235546e61d591b88bbf07442ef525f8afe195292ec05523dd496e0bb810a8e6b202c39a52598b260822103c59d040d1d163a28190a16f3efc7e184a1216d42ce2bf85a50aba19523afc80b0ebd1f563f287d48f03202c3c0500d86fa2f9a7decfbd21653226128808f04651a3602e859d07d1031e0ea86930d1a0a1a061c0c7018600a25b7c49f0932128c8064a4f9912293c507831716dd293e1968a4e9913297c644831b170112361de848c9f7f127c2518fbe9f7b12642518fbca4af06d41b4813b02b51d063ce8740a4ab04fc345848109e1494e349835ca4a308b41ae524f899a2eba926c5930b512db626d84cd152929362ff85fd0ad9282e0a080289013202c404431d863a)) (q (ReplayFast.packedGroup 6 0x292e18583a906224c3c16b4a478686292a38dc71b0f4d0af698382bd23923894993932d1c6a0b04523532d857a4c1c8e484991c494cae31085eca64f4c1c1d483ab24c24c9a994c4371c454c9e5238e24a64b1d5c0fe4a478936373a15ec57b057a291a74fc011003e02a26f9c5b30bb9378600b80a89b83004400f80a69b4b0dfc5bb42bda6364c1c6e08df5264e0ea41d5863505020af46f2857f019e07b432986c11c0208fc06f8da5008e20941fd8df29b8307b46f0820d019e00dc98382a503ca1d4c39093230936037c6e04de1a63637849838e4b09363a7a6f0d3071bea3784992932789323812992c3a9075618d415c82809b634c0c0f6820f075a037c1328db10c4208ec6e45323808e049c036531b81d64c6a990c5550aba16a298fc5550ac617c298ec3a9075a08c298dc03f235936be21f8daea3b7476c2ee47d78e2e1f5c96e470f8e1e104a98cc1e525460f123d7c7af0e8537561d483ab075a08c46ea822ea62f160c32985630bd14c5608b80f52627468c09853098c664bfe2c186c10ca53a9e27b84889c93158c32a4e478f4a47f2722c3391d4d08de1d483ad0b8a025411b4e0b8faa1fa20f6ce0b03d9390e2da84129c77276c68b846513a5382e1d583ad244137562ad8017041536be2dc91ce948f0eb413141ed9c8637548e48e0b03da0a2471d8e490af600dc0f387530f4a291c6d78e491c8637542188e47007e05d49334daf885e392471d8e431baa472470581ed051215ec01b81e70ea61e94523c3c507d60fb41fd8e45148e36ba72bc4f7239d390e72184a31cad394e02983e6882b02142da84149c87390c725c3ab0679390e07c91c903da126c7258e43260e0b5a721c6c3261138ee8e48e0b07524bfc9818e431c7608ec72993118d8a4c3e0bc839aa61b05e41d486c3073531561b98bf4947b0eac1d68c55063e28f2985c6330ca54c262bf86530c66126c725530787520eac07b863f050d1d962dc85e8800b1884132400380060014114876504e54bfe8e48e0b047e08e497f530581be098a981c3a9075a4be2980c0430eed4bfe7298e3b25570ea41d692aaa5fb05cc1cb52fb8c664b0a915c17522e9462e31986c10cb5390602483d09c7b12bc9154c4f895e0ffc13fc59107cd07b66278e3d04fe07b2627ce411c160eac8c581ed87560eb40f68c4f0752317c5ea821d1c764be6045822e9c834a0472b9189094637520f6c3ab066a07b472092f9062a0c6c51f52f994120c5c5b152f787560cd20f6c27f1c7a0eac0f68e0b23170a348c541ed84fe38f41d581ed1cae0a448c541ed84fe38f41d581ed1baa0a3c8c5c3351c8109fe1d483ab050209fc93085550c6a00446ea918b1cae0ac470552dd89aa4b7297ac77f0f214bce95181e28c7318f431c46ad8d121ab2978cfe122420ac482552ef83660572976c1c10a81112e05c844aa5d700bc1098579054e01cc38fc71f03c94ba68d28130817702ec05e8028a5cf49b41db52e582761a241a252e38ce20c22970c1c10bc54b7e334811905d54ab61c3821d25594b7608b866509554b6e135864305b94b662e889f498f70dcc63d5219a30e00a413c8304a377022c0e991baa4073da40948fe689a7134c9018c429b230c7c08a866705d5134e9018d910bae3532268c4d3154a29dc2688a9489a7134c90c8d7aa5af311460d84dd14694b5609184c881eb199433e40f181ea03c40d752d39476173c51b4aab8ba62aaa968c1b906f21bec19183b293e327c42328d66a54f1bec34392a6a59f0ea40a281aea59b05141b052bb80ce4aea962c60b01961172640c11919014a361b3821d25194ad61a383b50f0a1e4a957c08b0b7608ca90ec39324394a7e0a29228a52718d432c520f8f220eda644c13d241d16b60cf8c8906c116ae2d585510b5947960d9872d0e7e4792947c039014949e60338134a4e7170c11a526b8d0e1ab263ecc7d02b54986075827ea01b048c2634c818cd20ba20abd26102ad31fe3a0815c98fb1cfc3c44c7b82761a24947815c98ef1d043554c6d807e0292634c13d09e13196313854e8e8b045c3a24a0b8a7211740d783d71415291e029807a887310e45238c6918c9291e21c8a4718cb49ac6404be7818218041e9845c948f31f421c8a4718da319437d8be70bae143c63d868724f131c694f83b698d340346324c5387524ad256fc03b23a200a2523d27308711ffe8a484a31fe51ce68e880748873319456f92af15be31946298a47252631fc63e850d18f604f428b8c6d0e0606d421c8c77257e057463486c90e7211843ec8c710ffe1804204845aa527291c6298c6515be10e49628c6d08da31f463492af25254b1e39a8795076d4b169628a46a52f16641f34c53a58e291a5b5c1ab0eb5291e6408adf18ca06d494287990e7e0dfc0b080ff148d270e7bb90a1041e417221cc9c324d610e44e180a118da31945f38b6b19020df46295279a4f24a9a8f9c15106bd270e4e18adf087247cc6368be718fa1c14632837b18ee0efc63452938e0a31da941c5530ac61962940c587008147ce96289c395be32044e18c6d19022dac5f3838718a7175c965913e93872b7c9408adf18fa2f9c1c38c65250a1bec3cc87930f1e1cfc3fa9282887347cc93584388f7308ec8684439990231944e181bb17ce0df437d9293016a31c494b8c53232631f420483b50f32) (ReplayFast.packedGroup 6 0x4cf631a8652a677022c11a533586320c5c55253298c5209c2993c2b1053a384a98ed1f71dad195631a8654a62305cc92045878b0e0b44020530d81ea4c263e78804a5ab0b1c19f4e7fa5aa384c1558e7ea5ab0a6414a8e1a9d6f14dc29c8eb6a57f05cc63652b38072037c03c52ab81d648aa949c08b04654a0e2dd879ca4b34964146829f1cfd496674e82931cf548ce028922980721ec2906c2ed05014806191813124b20eca8eec0e50c5a321a8d6c01f001e0422412c0471049462e144810a9e0b11147424eef8eea09ba76ec2c502153aee31682e304e1399e0bb85330a6a399a708c5330a6a384275bce0d0d1a3882757c5330a6e138a728c5370a7239443468ec69d5b18d407582c10509091e2bd82469d2719e440487e69d1310f48fb4e858096162c1e74e7d8666208a73cc1790d8d39ce12280cf04c539be04a85c50859399e36185229cc7005c0524e618a6e14d470e410d81d6043272ec0b92565392e72583b69caf1c041d84e4ba41a1e5a71ac0ed0921388e29b85351c45389631992329c4703b42454e1d877a4802708c6c502ee148a707c2b103c938062dc84249beb014c1f14ded866237961db8ddd8f2a20243404dd98d3a05441b04dcf86fe0dcc52c4db1872248a26d2c70323b9321607892249907012c0fe4c5f8b2618aa628c59107c92fee2dd85ec97af19bc2b64bc98b8a10aa5b0c24f23dd1d6628f81470a511d1e0a385088d470a6c7e9462b85da08222edc6e70dc2151e32886c689eb19cc96a4247806e079a114c0e5052609cc0f0c24703cd000e001854703c21d2c3d587750451000e13780030e2a1d440ef439f85824a4a1c5c03f021e0e2600f80ac867307940ff87590e990b9e31982e589ee48f2114c26f04da15340048228857b0ea498842498af218a40f28271048f1dd43a5408381060af40bc930d1c960ea416d8396844706d495f40838f160af4041822326063982111cde509463aec24d8eaf0c66088c75b80370af639f414c8a3d0e9e470c11d85b3048e1a8499642478bc210dc75642239bca088c24d84a31d5e317c75d422387560cf416b4191886a16c42f040838f160af401b857b06720a2416e8a3d0e9e470c0418ddd0322314424d8e890c6615fc5eb8652832308e45e44083806e15ec1448a3d0e9e470c3a8878d0e961dd43d587551906020c11c8b6081072d841a18083044a088c2a6800904e5020e1a192131bda064470085b3010608a4004826c83231b04351408383da07e417382e5048e09241a18d9503920e7c2d982290e8e020c31583890bb60e2c1c68701036a06421c4c1ed03e60d0c64284f507111a8e2c1843f0b7217c227ac6fb03da07e417382490686484c6f68d9503920ea41cf85b30d4608a43a387e9010618b43c78df509ea13dc5fd4c8587523692641c0370af60a2451e874b0eea1eac0718c5104720d0c13682730a9a08940f681f307522d22628c49b006e15ec1448a3d0e9e470c6289303093615ec73386330afe194c35086c11cde320c2f084371cc9320e2d785b1191a398a628c23f260639bc9848e66947b0eb40f281e71b62098a19cc3ab147a314419c8e7898a337742518e99055615ec01b81ed041a07943a791c3179208e41888bd78d421b0474985b30bc210dc7424bc9a606397251ec293147a2d8424d84a3190615ec01b83a918a22f2411f85b1086a079c3a791c30bc22f5c1b58bd899074aac7398e6718bf160c8c54bc99e0a3bbc737863317924c72628cc51046e4c749418edc98a339cc7338e630c6632345e4c5530cb12d869818dd8947b0a4c0f683a907560eb451e4a478f36203a51ec34318a22d8462f478b857a28f4523878b25ee38525b0c1f316c11e2e3c58dcf1c2a0b3471a803f23591e2e1448e191c2203e416e8bc902aa1e2c2508e2a8f171e2c9818e0f047a38c43608c848f171e2c3508c832659323621e8e56990f09cc3be8746990b160c3298c838c66126c712478b81c6320c71892ab0b061b0470786530686189c1c682730eea1e2a641d329190616bc2d99326990715cc01a91c709360fac6418e2497932f2470c4c8389ce12bc71183ed1c39318637f8c038cfa2fae407879b076d2f5637f83b6979307b41d483ab075a4c0c707834317aa2fac5e481f316912f5611e8bd50d8238c25eac3a917aa2be41be8aea97ab0ea41bd8387195d292e1bf8c02948f0af451e8e15266a0b141638dcf094638d21ccc2d3073128f65238a3d07524c3a523ca3d1c2207b417183a9075638649818e0f0686320c643837d17d528f651e8e1103da0b8c18583a90756291c70c8a4b05ae3214646836902ea2ba2525c28b03da0b8c1d483ab18be31841b38bd4948f291c712933505120e5499d82d314954cee18582db267300fc99bc0ed02114cd61d48179072d291e24c86c31c6928f670883a9147a0a241458291051e386471a8dcf02e61b0c1cc4a3d9c2207b41718a47066228f41d583a919064c0c5f6821d1c1d291e525803f1c2207b41718a471c6a46b624c8e2501da46b2523c175148e0c441698e1915c60d0c707931d2667154c998c5630ca52b8e1d483ab1906321c1bf8ae2948f0ea41d586c31c324c0c5238e0ea65f1444996c57f0ca5292e70881ed05c60c2c1d483ab1b9e126c2518e251c6a18cc52586c31c320b5c62f86590686154c993d31d1c1d))) (q (q (ReplayFast.packedGroup 6 0x6c45824cfd99fa33ac2318cdea8ef15f4a1654758ae64e0a9bdc37926f551ae37986e90de21b8ca3554738112021c0d7547180ae0f92a37c5bf046551b604981aea8d748c4105546982c602b2a33c19d0609519600680170159518e26c8d2ea833048ca0c8308a8c300fc056801f0211517e0cf8362a89f0c7ca27545d8c8619faa24c6e90dda1214a24545b8662515aa2cc33128b137766ee8730a8b3136ca2147cb89021f2aa2bc37b278b03fc9e254558cca045c974545388c6102c8af544f8dee513aa0fc4db283d51462e885d318dd513e0d884db01fe191ca20544d900a50a2a25c1b125314e061c7827d2701512613e8640a753045433393a8a88f215c18f88ee99130ddc644480b836a202a6eec13d0e25202e37f837f1bba202aa22c53125421a2ca1853c583624f141d9544381fe06e41bf880b278b1e543cc87350e7e4f12a20c1150cce4c4aa1fc323087147ce13e91f2a87b0c14181811f23dd4d961ae936506bd50eea1d83088d071a0c62251dd839a4772a1dc19d06c550e60a2838f04ee0d7aa1bc1d103aa0c0aa1ac5bf25254f169e28130a8671ba437183950d8d1f2e26d92dd094a1f2c3e852558a5e495434394318fb61faaa17c58d0b4931f69728373027631f2a16c58d0b454d0e3049342a8572b541bf8c4aa8531bdc323867ca01f124c8075427802a008c0565425a32e0422a11c385158d5086a108c1d09b228e2a10c4db09ae28aaa0fc1010c964c4aa0ec03f0211506e1de83b9098150660ea83bd0c7e15b2425c849109615b2463c8c5118e15b2a0bc16701594e1e18c9386a82b46ac19e503f853a40fa365d3f51446040c4fa468389b628d233fc6830d9619faa09c36b0d12504632386aa819b03340d7540f83e63ef29f5c4c727d61302699c08f046531ae699864b18d55036284819d09911d06355874102b5502e3268438a813306c61584611849501ea038331064a288aa03ca2906562f62a02c37f15a5500e37b86470d614ffe1c380ff27fd50062409166a6274c4c33e53ff8bae057c3a086b0a7fb137c2a053fb84ee46e29fcc1230611046608c84aaa7ef03fc3239314a7eb03fc0808ac0a7e71a8c8398fa9053a40f20abc11702ad4fc6806833ca7df120425553ed89be40329f5c11d091d4f8626e811727c14fa613b8db0a7cf09dc6d893e5833a0c229f1c11505d1055e07e8156a7c30f249efc66509594f763fa8806a4d7045409841578362055c098471f90164a94935406d8e3e01b29e5d3cb1f194f6e1aa81aea7b3199c18f8680a7af03cc0d753d582a2052424751a3826a468c33e53d382460c1a9e8c03703c94f3e4048678a79b135c32386828a8f00dc2a353cb87e2454a641c58b19054f260ca84c6a2233d8c1f89110a78f435c1f88f4c83d313740f453a7a74e31127dacfb505363f0a9d5c0f327554bce0da837f101531fe3ed87928a8f4bcc9b0417d827a31fc935416186920b6a0afc15f02f6058209bc6e90dc6151a099c13702fa04ca9e2c18302b54f0e1a4839aa73310c49cc53c1866629aa9dfc05904114e8604493a0a77b174467253bba7760fe41fe8f2ea7773ccc1fd906ea75b3cd41fd90709b1f4eb46c753b982a20d8a9dbc05d23dd4e7602c939ca76b17442e98ba4a34b199c8d292baa767011c9c14d918dfe06e46c853b183724ebe6ee83b2a5eb4bd479753ad89b62a8a25bc05b096e0f9a9d5c34b05094ea639a878110120ba4098829d0cf9398e0068e62a72b4e5479353a789aa30ca9d2c29d20354e8e006939aa7430594052539f886a47f2083c03f020d4e761798208a73702240b280aca73347b483453979e6e0fc483252f587e241826c8cd9125ea0eca9cac3f1208d0bae402880f0efe1e6c175817d07654e4e1a7823497bb2fa42e78bdca723173c60a538f879212b29c6c1790155041e0b981072717007c052538981e212429c3c6670d014e0e0189382a70b100c0298c50a70701c48ffd1ff23f94e060a2835ea6ff10f48f6537d90121fea9bdc649064a443a9bccb4b16ba0dac5a45377811602a21c5c17507154dd6326864b18994dce5ac8ba10bae2f125bbcb9106e22dda9b8c05307c94dbe5c88387155d4db62d891c6a6d7038c994536996ba2ab41bf8b4aa6cf1d24402867ca6cb024c11953458aaa1544176862b00320a1a114c62d045132167128c84a62b135498a51c78ae6471a991c2112645092614d8248a57706dc95d4b6d96da4d126d2c3a91b4906462b98190a54304fc95053618af64d82972c37325c94bde16692f6a50b06d494248178d36205a401c1cb100500f601e8776a6c703048da5361806e0f129afd35f26c2245c1b4889aa6c30dac1bf8880a6bf2404499837311054d7627b842a821f010c0bb82cf021d100620e80c508b101ee029840100f54036339900ca6b715fc202924ca6b316342c786f4a6af18d415c865896c3164c5b042e98cce0ba29aacd2513d211a46af5353854a0aa479b53518dda1ba43208a4c87c7016c1f14f7d87f60fb47be49db80ae06ba4ebc9db13ae11a469b534f99d611a4669534d837a02f40d746a38d460a6415890fe8d471a8c805534b8c720a129a4c539018206ba9a3c1b9026121860e883b90b3a02ba42fc85f10c215b26bdc52f1af54d1655284cf1af54d0e302856ca683174437c8612a67f02d423585f70899) (ReplayFast.packedGroup 6 0x7aca8e951f2a42158c2b38675230e282aa90c515239d547e38188130dea1a448e7551d82ea020aa8dc4bd00b60f9aa8cc37f0445545e9ac85a2aa2b192c21c864d178d544e0e8825ea417482c184551183760ed2a87d2e701a94ad60dd92baa4e315742d147738aa2156c2f5476f87c20f9c02b875a80f3014c03c44258b8210921a3c59f0b4202ba0c2c367043a1c042fc8347049605fc0c292b4868f1dbc3b687850f220d1c0bd92708897397422587bd0ee554362be855b0b49527e57f8ca506e633baa45c36b167d51dea4f948aa7c734c4669837f16254c8e0169322a67305d499c43618d260d829e9c31f27c547ce34e91f2a7031a5c9c053b78ce64f4a94fc59d276d321e1c9929e839b073464352b9875a4ae28dfc471237d186637486e30b1a1864a3b86c6aa170cb46035509836a4aeaa3bc6510b51186630c9476a74f4e9c51a54dfa9be542ca848ce2aa170cbc1998a60aa130cb45425507930e219c26a8972a4cf10f4933496588c62592a82c5bd084952fe60394bf1595540e2519008a83350648d5550187a640328bdcb6f0942124c8084d65a00e128c8b54d4da47a145499b4461a2f635348bd84611ac904de2028136a63315ec01b9318a9ff037c09b54fd811a10fc05654fb865e2a92a7cc0ff29ef102ca7ac4812001200640094b4a13f427c7ba820f20b5423e8478f5f041e4112507cb8117360cc450754b3a96652d2a79c27724a553c65a58a0706622d6aa56cfc1094642e28f4d4ad20a247a479a54ada95a47a41068f40a95b3da41079096a3d3084c108902497ef42b48f48f8c95e72bcc5fb4801900252b2a77cb8b156e0dec5ab54eda96649c2a75cbc3171a0cc450d54b3900252ca721c0851c853c6e78d8f1f09423e5a78dc4a3093e3c6a84cc213041e4262849c211204d1bc6849833c826f04dc37986e90de21bb40f754df94222e8c1988b82a8673fa424c8fe2a7af091c9519360a6db0b7c849c2ed05b942467c18431086e3e127c9c4312155165e2cb91ee9923165c12b91ee826f50bc8e481368b2b128c24d9126826f154c328857d04ca182c9bf80e11922036c09b8391267650cc2aa856f29be0fac35080cf0dda3e4c20394eb0b2a4f5c16293d3063a1c348488f611e4e3d1c7b48f630b6210c411d8037238d42461449091093e414a848d4d7005e424c84b9091210210dc9b654eb8de61bc400b801900b651940d794978a22054a7c9c57d01c2036c32894330de61bc47c9803f28493e4e2be80e11922036ca6f8651026e155406786ed1f26525c78c856f07d653aca72d4e51f5612647d854eb851253a6a6b8fbca103425c11d90809f271554328813707224f5c2724f199f263c6424c8f1e9f27128c24d8f92a9cf3c147d354e58946126c83b54d7841e535a9ebc6ed29b60b6c9e993d6a9c710dca3a438980220e228d9d1b30825538624080ff2009535610794d4a92f143424494db292d42567b3904f041e4252a6fc6ed0b561ba437986f103dd53161b494c4a2f345e468754dd927a25442368982a9b35374a6f94d91e5d537e108821320415376849904b041e3d8aa6dc33d05664fe2a6cc20d1e79503e2be85ec9923095c1324c599922503c62c54d7808e1fc2a6ac04729a9096e12d946ea9ab15d43f854d39f5a049c82747f1805e1fc40f254d18926127c7c954cf8472451aa66c049008e429aa4bd23d292e532231fc63f292d532e2ba81e4a9930b5c36182da97ef2fdc58254c79e8e08ec79350a58092011c85254a186d22442a3cca7109b63442576caed15f630141b78ca0a7975284a3c53c78dd21b8c36381370c9e4d0a654d3c7279608ec97a4bf799520dbc6074aed95da0dec1b48bf695db2b241b38aeca98b04ec11154c381fe4c521b0c39106c153060dc8331296952fe1b4837b17f14aee37f92bb076d52f61b78ca2a97703c424554b98cca4ebaa52d4a515aa0d9c57a5335802600840565179a2f234b264fc1b910cd295699a8c9f06622952a5bc57b2765518ea318a7709ae2a92a5ac701076d511e2bd854694a30c641988a50909f213c19894468493038c12454b38e02184aa58cf4907f64342a57c1b125814df69be860ea9471ff43074af3a9462bcc1b38ad2a95b1c0430754ab82523f6aa54c7010c1e529e4009270a94b0dec1b48bfea9470dec1b48bfc9903026404f9186944f0dec1b48a2695d32ba46408b32a94306e40da8a00a93f527c1b5837f15e5527e664836916794f5e9eb8286993f4cd464f4ccd999a0dac1bf8af6999b2d041b48ccc939b267c4e652d18c924b4495dca470cfd271626e92ba9343012c0ff499f933e26841b989c4933f0dac1bf899ea89b1d24a26549d8556402a2dbc5b70bd1526e36887f50d4d1296080864d094952660b681c2a92f03dc2475495a2aa0fc47c7546784ee519c1af53c9a792178a9a7d34f1395518e26d9462a927004c01080a6a923139c976545d901a5172a06c6e90dda5032427d4470632213a9ebc6f30de203bc9eb548f8e020ecaa46c6ff0765522e5828ca906e63402a44c36b15d916562ca83e8a90f030422c47cb8c961f2aa42c463164d4ebe37f93aea90702f402f53b18dfe4ec28a8c05928d53df67be8f8b07e24542a40c57f285951fe05e811f00bd32ae6828b0706e632aaa3eca3f13f20e14537547b9ffe10d4804547994d2)) (q (ReplayFast.packedGroup 6 0x358c2088dcd2a2e180437a4dcd893236726decd63082217cc08484c901d616446de4dab810230ee25184991bed1eb66e584230102000430f8dab09fa13dc1dd84a3093237dc6ce8e751de210dc4a88175007e14a40538dcd019e30ec38187ac9b9b03041e9810b29fe11726e5c0810c3e47b46d5c5311b5536f6320856c9b57142c28884191ad335a43238d669ac7004c012810898770eec20885f3099216442d147ad8c0214ac9ac86f50cd612d42b693631071187e3d684210c3e2f5e26580810a6206240c0818d1ace191c6b48515164e2a3407f92c10e7a1cd4098833119d51fde2988d370a1a1ece69d86471a711eb62dc80810fee1eb4040861f0a42128c0ba8e028f5b02043fb855b0f661eb23fbc5310a5a106c6af85170f8735843238d628f67183400087b309be168a3d9c52d1a8a174c61d47ad8b721704298852d0c3e36146af841b0a3e14843818e788c3f137ca91460f849e4a7a15fc7c30f59014e0298ece821b0afc08644178a6214b404285b5082d11de298852d0a5e35c41e98d5e88eb1c1497044118cd62f5a207c3e126e237142578dc287971f043d9424b803204220c7c52d0a261464692407b801e01d2029d3391bdd0006040807b0aa600042be858108ea1e7c8c880531b9610dc1e584991b7a32346e140538f421f043cf91910eae14c424c818f086e014c23b41fd82ea31b20c7c5530db614c4296818f0d9e3734719953d1c0e183c208840f0fee001c04285490eda39c4125879d1caa083c0fe44758ade11d401891fd0932481c71944759b9636ac01b920680a711d40678e1e8003020403d800100a601142c08de90a6214bc25184991ba21e7c3d483cd0c3e3b026e8c43726c2374499c8e268003000492485811c5a128c6e84e2d9bd210dc000953d1c3f18341344de98002373424c8e3326c21e7c3d4857d1bd249242518e029bd314c4297804500a60f347644001819e1554298852f093e128c24c8de9086e396423b87bf0f821ea43d0920700020f342c08e1f1ba2389c71e8e2c9bd3033c2b785311bd238cca1283c49c6710c42a9857d1c0f3b6c6468ef09bd300dc6e6c57d0b0238ca6d1c0df2341342e0288b6080f70fac2ac85570aaa154429583fb07f20fb403d8dc51d8a367c9c2805309323baca8d84a31bfa48f401d80ed09f600a406281af02d64cda03dc5550aa201ec6dd84991b8612bc1f38019244901ee03d861f09323b0230fc4a3267237a203dc5511ca612bc24c84a300f637da06ec4991de1020606e80811c0e10dc2188f071dbe16e464694fc8b13021c046875a879714c429685b1081d03760408e0701ba128478040dd8102381c01a8dcd01ba4d849038e370b0a3c1a06ec3cb1b9a14c4297879f0f520ffc20280dc8797020470380351b9a14c42c48f01079615bc1e287a10f82553423a45898102128470343cb8102381c6e6849b1dee368c298852d0a5e187c3cf87a10f521f0423a860d1a160f2c76584af1a3e142c68e43cb8a6214bc1e585890b4d342e296852b1a1a343c27c853b2a2d187e0408e071b9a126c77b80351b46481c78384410a5a14ac2978d0d1a1e342c27c853b0962187ca8b4dcd8102381c1f583fb07f20fb46e68f011d96164472984af29fb126c77b454786624c4a06ecdcd1d9601241e640818a6214bc8e48e370af603746e683fb01023b2c02483cd0f521e7c2a391fc9cb314c4aa440818a8e0204aa78f008a8f10c4a7e8ede8103472471b80dd1b9a151c72c805d077207441fd85310a5a4d843cf9191007e55440148081011a104476f555181da124c77b554fa39238dc06e8dcd0a8e396494f805d07f60ffc911919329fa54f4aa6c60d0b5553f621b8f071ceb00fc0ba94fc81bb39d406e803b239238dc29893610f3e1e843d487c108ee033c03a85310a5e011402983cd1d9555269b09425aa6e11da06ec03b1b4614ac217843708623c1c76f81750b7202348f680a701820374a12553d8a6254f273ac3f907da3c0403d8eca8a8f0fec107857b2a92033c73a954d0a8d39d61fd954d26320a2473a554d885e3af60ba80aa9ceb041c75e82391cea552e0ba9240aa9315ec1fd820f008e535c777d383051210bc1c541df8c5a09c2001c20d05c6077c001874b0a9a3bba71dce3b1a1d469626e91a49cfb06dc0328e7ca7b313749ec4bc9812a2f22aa3c05d2a8d45de00980210151082e8bb820aaa8f16741f255458cde131a939c35124e5548e2ad9522aa8718e41404c6b98d6502e323940aaa8318ec31b86f4aa7f19ac37a863b099154f69b0953708e954ee1618110939f29c44e78065172554e623e95378f861e8aa9ac6310c5e1bd2a99c1b3070e0572a98c69306c554be34386a6aa5b06ec1be83b4a4fb06ec234927ca46f06ec1b383b4a3b335f41b58cc09d4b02e491b4ea39d4a3a8c0d744ab81fe133c09891d9095554ae1db818b0f2a1cd493c472f8b764cea06bc1bb01ad11ae2fb846b0e5d54a633284d50d01549e1e991232a4b069422e55218376019406bd2e701ad547e08b86650dfe0edc3ca87350fa620249a392dd093a19f29efc11709aa4f7a93cc1b724f1185636b8614aa3b00842154a0b94160304300875b26c6028404e95210eee14e4300951d2a3d54862cc95212a47154c2d44a0b81824d8c1dc86010eb614e40de83d307aa16840508097013a) (ReplayFast.packedGroup 6 0x14ac32384d71b12367c3819540824314b401d85310c82357a048c52d007634942988d5f077a00040488dab08b90246296897b0a62357c2978d7101ba00040d280c12a8a131c4f486ed0cd611bc22b856d0836351201dc52d0a62357c23b92c518ba03742978d71201a32740008081007635140488d8508e227a4060845d0dda131c8a88bb503e6127c727409188ee14c42968d5f0a5e35c430091b508ae0694048842b1b0e448c2e085b90c8e192c3708d8918f21b1c1ca8520807714b42988d5f08ee4b1462e852f1ae2403464e897b077a100409781a50be6048422e946b080e00ec5da81f31f7d04beaa291230dda19ac22b841b0ad90376298852d0a5e0374097814f1ae2357c8c983cd095e115ca43860104cd0f3606e812f0a6214b40a78d5f23260f343ad80c104c50f36296812f029e03742978d710a62357c4d384770c0200041e649a788ae116437684e3834a13220a7c0dd1776053c27183ff08ae1164374819f0a11138e5dd80dd134e115c06e8bbb134e521c1de812f000218042718511128a12149a18983107211c44a849458a5e25146bc49a787fe053a4a2c52f290e278c28884711a7d138e5dd812f0002020429784e3127335f43238d7a89c70ef42429343130e191c4c5414f977604bc06e80010a5e053c27183bd134e25146be898b127125165dd80dd025e053c27189a70c020ef400089450a223454a6e8938928b03745dd812f029e138c4d386010a5e12bc68f8d7908da25124d3c52f0eb6115c06084af13c635f468f846f128b144469f44e3829e2eec09780dd0002138c4a283b9134e1d6c5b5819f1316271e3488508934f2eec320c0011b55138e2978d7d1a3e1a4428885091a7e067c236875b0c0235e20a7c12f09c603746398a9f000204bc5dd84cb128a0ee40a7875b16d6030449e890f107211bc433895114e6144c448414f81ba2eec6398945096a0ee454f812f000206043748747029e24f45898cb3268619045d28a76829f00040978bbb01ba31cc54f8945077212d43748747138e1a84294850907be132c23989a7029e243c4488a7310cd053e0a5814f0772027c01449c78c021ba40c08983198a2ce49a18c7d1545269e37481811072269c4e39343133631f63208ba581fe2e92639c00101ba04bc5dd83bd09c612bc2428457290e18049a1893d107211cc4c14bd788ae521c30089e308e635e25ddc12f17ad29ce07f8a72953f054494d4a73831206040c6837302b60fec93f49598a5a34745da4939890a4d0a097c12f09960204296852f127235d454986471aee146c59680ff1a420cc46784939825e0204297850d0a1624e46e646958a6214bc63941598e0e168a097c9590102132c06e84df0d2a145c296850b0a321eb43e1845b14e614b40c48181031a2a7c59b89ed01fe019c09787330e7605624acc00109be2562539c0810a5a191c5508d1d17751f0e298852d0f85256630e942c8fef36ac3ad469589be037400080810d2a1c1449c87f70a1a14c4296852b129e34d44a684570eb612d41ee81ab128302bc37a47f78a6214b4a1686010fee34d249cc0dd0102014e24c84310946014a34ac69501ba132c00080810a6214b40c089391282143c5398d39150a25644ad8b1f1aaa03fca058b6b0dda1ba49a19449090a190465c8ba584d631f25b5c4570eb612bc1ee819f1bda1422539c647150e34745d249419a92191c6a54939877e1a5604084df0a62324c29687ad18d6037429d850f1bd22dac29880811926037449c894100021a546f48a7308ae1a641ee856c992734643238d1a94e703742958de908ae12d437a4939877a0ee449c8945a81a115a34ac5310a56121433586950c821bd413d8de9192634645398d1b289e2c3a4a0c9450c8e25026f6c6950d3215b26f4c0010a561ba437986012a2d3746300875a9b97348419983311701370e2978cf30db206043678dec9a470cc4690c6d90302063436792e89a3b01ac691461f818211721e6c52d1a4a14c46af8d8508e627a406085a7285a374206ec0810a5a14bc30f80dd079a35c428b8d7709c3191c6ba43cd8a6214bc28584191ab1037630f808101ba13841e683ff1a3a4d8c27284cb0a5e14342878df71a42191c5d98a9b00ca348e1998dca9a4306240c0818d0a5e2ccc54c8bb101fe0564032927e9a3b14c42978d590a1a31ce6ad86471ab90f3606e84e109ee10141ff83eb0a6214bc6398dc31d8200c402483cd0f521e7c90391cd1de131ce24c808089c3037430f80810a6214b42978d3d1aae35d4323864b1aee31cc2708d7308e2278409bc0c1026e0ffc22e44e18c3e03741ff852f0a5a14c46ab92c526c6098a06ec61f0a6214b429784e11a2a037469e8d571a3a11b42378d7326c6278268ac5310a5e34fc6ac8d1f08da11bc6bc936313c5037630f80810a6214bc2868de901ba0efc68a40dd8c3e138427b8001010214346f484211a4218042f4843701b93486297845d018237dc2378d230c8e34826fbc9e70c8e27926f4c52f1b9b350c3238d4089c3187c6f484e109fe13dc30f80810a5614f46f784510b2212dc6e681ae9bdf16441f04de9aa46473a6e8c59108b9372e36c8181031a1b3c8d34d2b8dda113c26447ad9a56191c694461f8f5a187c21e91ce9b571804a1647ad8c3e13dc27e8dcb0f5a137c29d850f07760004040852b1b56)))) (q (q (q (ReplayFast.packedGroup 6 0x15fc000418f9dfa124c27b8ef0829f00042c180dd886e02062188eda80a7180430491e7000100ee4a88955126e4b8423988368003020400080dd0076063c029821b0bc6065c0a783cd0eb611641e98daa876737b437a875b0cd610842b6414f831e037410d803b0a1a47ac9708053010214c4242900d08b60ecc6778d6f1656053c54843b38a6206240c086cf0c8e33b45948a8f19360dfc18b83b2890b122c040800101ba00ec0c7821b079a178c0cc81950326143497080530a6214ac1dc84bd08b611bc64992470b4e37b42848485097612522d3c9690c8e25b225ec50d0a1614c43d94495949a1bd2245c18f01ba086c01d850d0a164b84040853108b61ecc2388494843700ec0c7850b04361c1438380810a621ecc24a848b0b9e174c617448b8a6202040c7870504361c1c24a848b19de35bc5d686db03020cbc400448b8a6202040c78705043600ec28587b30e0e1254287848a892b35b43238d6a89171b6c29881810c8e173c6768b2906fe52a222dc9df0c8e277210dc0dd00a6086c207c6e30dc2549a10dc00101ba00ec02986e12836086c0ac818e843715742b083dd0c81014e0c7803b01ba000404085310a5e086c02986e30e0e1c146ad8d831afe142c6a084710b9e279422d84f70eca3bc424a8efc80a7063c06e803b0a1647ac040840f079a014c23bc189030214bc66d8b1914fa0dfc94292bd0c2d103e0c7803b0a1a086c2978d828437063c01d80dd010214c4297840f0c8e086c2f1850d032e35741e6875a84370204323840f031e00ec06e85310a5e1c1c3828d5d0a16350c10d83cd08b5103e0c7803b01ba020429786e325c2142c2868dcd0d2a180410dc6471bee11c46c0418f843614bc0c7840f07a62a546bd821b031e103c1e984db1b85103e10d808101ba00ec1e6818f0a5e115c22c86ed0c02069489189451271086e01d80dd0102086c1e6c49f093213dc775421b8a6202046b4803b010214c428880531a6d063e06e8531031e345c2d385910a62063c68b80dd0102086c6b385311a2e135c24c8eea843711fc1fc83fb081d063e01d80dd0002020436d81810d9e11dc1de84bd090a0f3449e93430c8212ec1ee8ded0ada10848c9875b18b606ac06089d3091634b42388d0f031e144466993e3295254442e487910b8e1db410d448b8a56204c2454641a686115c22e8421034a55142b643cd81ba0f342d3c3f907da3b121e6c3cd097b00ec06e852f1a3e12f420c86410b22169a320c52f17ad12f629786411a3d11de01d852f08ee347c25e84190c8334542c880dd0b4f394c270c3f907f6371225ec03b000212f4284819f0fed12f601d852f08ee25cc4ba80010dd237b42c88456891734bc3238d3088ef03741e6812e8123067c22885088077024429680dd007614bc6b885311abe04bc23b83cd87ba00042d4412f898613040d286ed08b9048618f91a4812314b42978091025e04846bb412f812200ec06e8001010204bc1dc87c307a60f741e685a30a8218040ca81bf0eb61314293841b083a1b9c2088c3b002636f21d9d2ef257a0eca243d51d0ad910066a4846f13d9024606e803b0002020428d870525c2178c28b8195012246ac09784c50cde10041e985a8880314c42968ce9164a2a2c64b8d6101fe0c5c1b0c4db1a4102460cb81930076037404085310a5a06240c086cf0a5e355c6788b2d13c234f454984711ae64b04300873b0eb61e4c5e48b6f02160d846189237197d00ee06e852d0a5e00ec04884011aee146c382848b25c2004400f8517014d1006297852d0122048627080808123037401d8091010204bc1e987c30a5a14c404880810002037401d8121025e0f4c4b084bb077a14ac38280af0bc6145c0cc8d350dea5414029412f8a6214b40978195032e06fc26386ed08ba33a46b08a8b164a053e07f84db1a4504be2f186e10dc61c1426395250f8504862ae81210bc61b8424483d927d50486298852d0a5e06540cb92471aae0f54304845c812300ec1e680dd010214b4090814f025e47ac293852d0242020406e803b079a053c09791eb080214b4090808101ba00ec1e6814f012204bc2f181990002121c298852d1a6a11bc4ec4487877a14b429586012a82117424483bf09760f744a68940880314b46948b1114ea136c07f8dca8123100469380911a19100620089eb08da2752200c46f08e6351a0a7c52b25c2070437186e50e0a03c43e185270916123c22d845d0ac612f48bf81ae824300ec1e680dd000214ac09092e125da070437280f124e2123a097c7070e0a053c3d641218076037420085e30332145c1e68001010214b429587ad0f86048423984870c0204ba243c3bd2a8211743ad8489091e0f7420d80250ad9100601d8517079a0004040852b0dc61b9429f87070f8603c422e848b07ba168a1e6c0dd010214b40cb85e30e0e1c143d687c30182053e0908473025f362c3238d8c824327b432389ee812311c44e8403b81ba000404085310a5a14bc6b88d5f0076349404883df07ba12ec090814f0356030406289e908e636141e68011091e14b409743cd8a5a25ec2978d71077a14ac014848701ee03b42b688131b12148c0bc864d18f21ddc16e414f8a5a00ec692814f077e35120a7c5310a5a357c090875b0a5e35c404883dd007634944bd83bd01ba0004040841b0ada169c097cd870a5a) (ReplayFast.packedGroup 6 0x36746cb80e509061f243be827104e60b8c1b98d99058e366a1efc31910150ece1ef814b0102142c300821b0b6e000403b86530c660c4401d86430daa06240c086cf0a5e0ecca2c849506ca0dcc8f98ca68767000432183b287bf052c040850b00ee00ec29783de810301dc0a5803b0a5a14bc040842f0a3210041b640818a5a00ec2978d3d0002086c329862f0c62158c295844f0c021bd40d584bd1b5e0202227c52d0a5e34f40008d73262e173c21891cf1db50ece36a818903021b3c2978a65152e0dfc2e783b30e811006678945915250f7e66d8d4328b229f21b6c52d0a5e2cb42858b18829700ec0a5800106da4bfc1ef84410a510f7e2b185830a5a14bc6b885130be10db6000857f0002052c01d852f1afa14b46b886430daa06240c086cf0ca618cc1b68d3f0832144c54f8b2f19820dcc24a8a9486db00040a58653085e14a4296852f007635c400086330c621d1c0a58d7d097a122c3008d790b9e13940c7414b8a5a14bc01d8d71000214ac34885150a220db40a5875b08ae06ac06080912a6a3704912414b8a5e14b46b885111a7e053c28a8b2f00021b041ef869112e625d49a193c70c6631d42848103029648ac227436d800215fc296852f007635c400083df09fe144469f8515165e1b043488401089e0e7c1af8cc108a631d41b684371d71114e296852f1ae21084348897312ea000432784530ad91006296852f007635c428a8401165d114e29584bd26b1113e21b8e02880303fc54a43df8d8600021eec1510d3a0d7a1e6c6ab103e1e6c1da43b389363bc203bc03b1af600ec000852d0a5e35d4285850f1a8214342978b331532190c3678d8327fe30da029c37f092900ee000852d0a5600ec0cb81ab0182014c03b83b30bc6137c69489ed080211cc28b8d8b0c0212121d9c52d1b0d01de029852d00ee0ecc26d8a9c876714b401d805300ee0ecc69283d3018227a400086430db214b40c0818d0d9e2a741ee8c9d063e0f321eec64309ea18fc8dc830b079b468c0328bb48767014c03b84d70a5a256454e407780ee00ec0cb85e30996137c02980c107660fec1f6807d1b750ece00086430db214b40c0818d0d9e29d44e8845b234601945cb40778076065c2f181ab000214ac22a84b52a6a1bd4359932c80a700ec0d580010a56014ca9a80770a1a4cb2097c3b7148e19ea03bc053007601dc09783b308ae10841dd866f035614ac00095350182086c329856d0a2a524a1d9c6e709760242097c0c10356069429586f507660ee41ee83d3000204bc2bf8dec876713242818456825f254449e846f107101de029803b0a2206ac24540538dda00ec0d2845509920004319932f0dda00ec0d284550992000431983bd098e114c30080c100a6137ca4040538c0a182400080530c02053c9a1898308e220e2029c951089d00ee00086430db21b540c086cf0076132c1ef805300ee04bc1e683d308b246d41dd8419084225445408d4f076618cc227c57f0ad90ece27a8c95063e510433e80ff100e2c6c3fa85151aa2134c353412f825e01dc029803b09d600041e98459236a11741d985590ad6260c32c847129fe20e21d9c3b309ee34aa1d9c4230776000425985f30d8210dc227412f885e01dc0298001079a0f4c22c91b508ba4c5c06e8423077610bc27b8d2b0be6134c22740dd8ab215ac32940778076000429584df07660374097845d095e01dc24584bd886e3682227cef1093600fc70140818eb610dc0a786010b6e020206ec03b00020ecc06e84df00a6143c28584cb0c861b6436a818903020634367844f0eb6116430084af153e12f432085a71a3a2ac2320ca8714b627ec5418373242a4f7433c444f80760ecc06e80530a16137c28784cb0db204bc22e844f0c822a1c4fd8a61101629441d5848a8c83000436c86d5031206040c686cf0b4e2c845778afd06620dac9d845a78c8603fc989833119ca12541b98ca2897b344c5868a7119620dcc24acc770c2d0ece286805281bb014c286803b00a6143c06e84df0766113c097845c889f12d422791b0876700ec029850f0002142c26f852b025e117425783b300ef160c32995351b3a126c03b43b380020c441d9848b800214ac242d53526590ece0008d9d1b42126c21b8d95244e0b4c6cd40dd8002142c26f84cb0eb611642868601095e4c5c54f80dd150a344458f8d5514e632e2029c0530eb6116430083d329020002029c0530076000429683bb079a137c1e9897b0766117222dc33119a1105e28d932c87bf18241ee845c879b04bc22e83dd24d20002029c03b0002190c36c852d0d9e18cc0299320825f0004300948080ef18cc31a86270a5a14bc1d581ed1b3a365c6ca80e509064bdc3e48d990efa0c3475d40538996137c1e98a9d1b0e4b148da84f518ba361464e831f0cfa20143b6877f237a2ed201dc0010a5a14bc01d80770dda181430580530c4e18d4319812f098a0f4c22781950bc6349454e84d91daa3bac74780e509061f1c3da8417252639b2029c6ed28364fac1e983df0002014c1d9c57f268501de000845d07a60f7493440538a5a004c49d897b09c24b8403b403b800214ac029875b0076063c97f95350c660f3201dc053043610dc22e83df07ba0f4c3ad842108320eec000852b09ee00ec2b683b3079b18bc0d384c48077004c01d8951126e4bb403b84e08437)) (q (ReplayFast.packedGroup 6 0x3acc0878e2b006e128c6fd84991dd203b49838e8d0efa18a42b981ed039216cc11d81e70e961eac3ba854f03f24ca4004822703ee0eac5a341f983da069c0d5819903420b8c75182c5245506460878e2b006e128c6fd84991dd203b49838e8d0efa18a432185730b9207b40e486eb07521b941d683650d4a08fc2b886c70e961d3c3ba91c303223b4c11b8e6b0b660d0c2d1854f03f2315a087c4991dd24c1c74684a31bf603b432185c903da069c37581ab0dca06640d0810f0d8e3acc981922b02ea39ac16483431d460b8c571477d85360a5c3be8e2a8f5b10dc771477d821e3aca3b9d1c91c551d9624c84f71dd11d0629b92b68db718e414346d984aa47ba0bfc4bf07d103661a5828681a7034c0bf80d88c2b1bf43ca879710121ff430a86808dab0e9408a87168d9f2a8c540846315191a560ce835e8cf31bec320c13d044518163368307061209ec19f45e184221a022dbc7732395169ea51881c811f08bc047946c8b4718a41a1826e8a8f13e4244452b8b2a50ca281cc59172507a60f981e889c718fc27a44e18aba15542d244bd90b62164014449589024b72245c13303724b1a0efc67309cd039607281de890b06e4a8f44838ace15642f8447788ee30a41b58bf888ef0df41b38cba88b70cbc9e0445595520cb4681445388a635042678a8488a7133426d8a7c8847156c2a985a4831311140c4441d8abe155c2d244198ac215642d243df8aca155c2f443cd8ab6154c2d143b383a6544a1b6d1ab0cb90d8613c83008437086c809849b22dd086e250900e831f06e40dd899a831b16cc2f0407b802e01ea0c4c43123664d820c0c62102b3037c134414f8b7604be2be86210bd502060408fd909323f52040c4a30936440203bc1bf0a81014e93a86a88077377409840018a62020400080770a5e1b3c0c081890a621b54321803b02b2143c286812f0996014c58789fd16523474559405380ee0564287850d0436000429886d90076132c0a7933d00a62a445478a6310160f7c18591b914a5014e00080770a1a1b3c0c68181031214c436a86d90c8600ec287814f0ca60c440c78053092a0d948f9949e831f35bc6778331031d086e000852f0d9e06040c485310daa00ec10d412f89be04ba0acc1590a62020601d852d19d22a2c0408d6082b300042bf8360829f01dc01d80010c861b54298818903021b3c28581590aa600ec9bf814e86c301dc287850d0076000436a853103120604367852f06c20db410dcce716463574321821a86db000431786330c62158c01d84c5033a4dfc284436180ee143432980008437014c544415999b234ec0298a7a825f339c6ae8a8900a62c8a048c0910bc501de01d80010a62086c097807706c20ffc5468531164e14c46b3852f1ab2190c36c8181031a1b3c07f818f09b60c2c0ac8dfd19320e7c8dc436180ee086c90f418f81fe136c9894077807614c40978b270002190c36c8181031a1b3c0c784cb1ace2a3407f8076831f00ec298812f0a5e35648068c99151a05642988a8d164e03fc1b08d6682b30c6c5d4412f8a6200ec2968d5f0a26145410d80010ca6158c318863323da1d1a03bc54719d500ee10d803b00ee0004048c6bb0ca5020619880010c861b640c086cf025d01de04880770101052e35592a529190206297852d1aea33c4549845309b6000432186d903021b3c6014077807601dc38380010c6615542ae86e30dc202041e985a280ef024400086330ad615a401d86e50dc61b84296852f1ae202041e98d25029601dc262819d032a069408e8a9d0eb610740ac852b09b23bac6e28adf06d9056603084e080ef0244296803b0dc21b8c00086330a5e35c403b808082970244296803b0dc21b8c00086330a5e35c404083d31a4a351423686251b0904162ae85550b45024601d80010d761b7c37186330122106436a81810d9e14bc082814b0a5235f43218158829700ec29d814a82b30c44679938123b20f32048c45701221d6a0a5c1050076000435d85550ac61b8c0c486cf0a5e1c1c285850f0bd2052c22b845d018205640c78cf52a322cc20c7c0010c861b540c086cf0a5e063c58c8cdb06fe0ed49529214831f173c0c7415993ce36042388d428297142c01d80010d761c1c08286330dc61b7c048875b0ac615542f4850f031e14bc21b84771a85041601d80010c6615ac2b485550aba1b8c36f86e101020f4c048875b084610640a584c50be6056400086bb0a5218cc1889463020a3bac1b6c49b1bf9052e29d80768103138c22e407787a613aa01dc081029601dc01d852d0a5e0db428683b288a714b429783b399e20cc4549436d8102052c01d852d0a5e0db42868cf086db1b6403b86cf0002190c01d814b01020db433e880f0f3606041db436d8a5a14bc26d850d1525020629780810076052c2968d770a1e2cd403b80010c861b640c0818d0d9e2a6c26d80ff26260cc467c4081800201dc10d86530c5e18cc3188627267a0c44144814b0076190c36c86d50a5a1b3c29780810a16143c1d9836d08a618042db8b310b9e11c43538ef11d2a269440d80e525c2202424184cb13fe19f43e4831f0efa077a229c50f0db214ac367852f0dea46c41d5819915e22c0457385e328260c64265844f9036100640494288767000410d86530c5e18cc3188627267a0c44144852d0a5614bc1d986f503da) (ReplayFast.packedGroup 6 0x17e44d2c96708be237a25ec3b925da12f249cc4cd127126864c484db10d1266e130883a932f21a426e8988927b15a42ab85650abe24f44bb4973892645124b4c8930a3a254a4a0c8990a32256a49ec4db10bd24e6267886a897b48ec203401d804e00740118015108a146425e4935836a04f40ad4931804e0054084492f83461bd248ec2d3123924ae2bd93d0924f05141ad45e992da17a2491ca9f0a4d24862d884350bb91a5613b830306021b9c34a491d804e00548ef491b83724aea481c573273d23be2bd81e291ab17e42fb88d908be252245cc50f014d01ce8ff8072910b162c4d04857877a2dbc41ad015093645c23fcc6e70d8d1fae47f84f512f105ee0bd892a8f0b0ee41dd948682f724f40bd8935004e00541dc83bb077a145c382850d123a249c3c2891b25c2137ca43851b10ae0424491892129f222123c2c17b126a145c1f587f88e2f0eec1de89c6892b132c8bd417b92561c5c442851902f61c5c442850f124e1a8448e8495125e173c3c2892f0df2089c46a83b90776521c8df88348f0b0f7c497891d0776514c49044958e2e221448e850f124e06fc35085690aae0eec1de896d1242102c3fc93fd124624c432984810c8e458a0bdc717110a143c49381bf02f61e1448e87eb12da2484205927b0ff21f749fe87d310ae248c24a89308fd71c5c4428785123a143c49386a107720eec1de892f07be173ca298921134e521c4918835090211c48b2478590ae06dc05088348e2f24e411388d5074e25cc49889410dee266c495871711de1fac3c292ad117123be296850b124d1c5e4cb8939077a0eec4818a9f124e04f449886f71282089c46a83a7133614b441089690e2e23bc92a892291df0ee41de84f511de045442b493987760ef434489389337089c46a83b9077617d42fd8457124125a611388d507720eec05980b912d220d24b9c155284d25b61dc83bb126d25a6a438920844f25a41138935133625cc4b6892f08be24842ab856507720eec45c839b0bd61744899913b088a44fa4cdc97312d2089c49a896d125e1be444283bb077a2a7c49388b90ba205f44cbc1b110ad25ce1138969126a22141c388b892db098449e4969844e221422f8921127a009c00a83bb077a24ac28b8705123a1434493840b0ff24b8426f88570212248c07f94f48ff324741df891a844f24f4130893d1172089c49a892f08be24842ab85650bd60eec1de87f9153e249c050891d0ba20eeca2947f9917224d449786f90bee240c1b880a1123a118c9a087f90fea1ab2113c93d0776145449388b908be2484130892f044e028448e85d328a5089e2ab8565014217b20fcc22703f111ae37e80b508d5219617a820890a7219454f885292c30ee41de8115022e256647d84f512e9255627a88f08d5b1744356494d93121bf44c2487f90fe13d4445494588ca259a4a0c3b9077a199c33288ef09ea248a49ec93d00460054054493d925614640118015014924ee39680d288bf182c22f493992061a1c54f892688bf0ee41dd80cb08bd24de300845682c3058416f485b96962d745ad937b168921667ed84a3221d20de199832f14dd202e8909073053e4502400c801055a07e2400c8011f620a5c7cf4801852a0abc82147ffaa6e11e23fec50b091d1fde13b833e8fcb402c24d91668f930dac35640cda8e603323e3c32b16c51f0e1ec87b58ce650623d9d0151f5a0a6c7eb47ad85f24f6a3c6ccab0f1a2bd41bf8cca8f1b0da4a45477d886e10c483447518aa6392208ec11d0a6e03c43a885e28ee70b9c3b3c0f723551d9621a91168ec718cc24747518dc213123a7c7ff0942127c7fb46eb8dd6404c24f90168dd7128425191728dcb08cc11785c306bd196e2328cea8c3f11945d445a7a23a10dc89445a38cba097a2c3c0c11ba115c682c82131ee10e6638685a4871b169c353436d86da0e344d5806b132d0e360348067140d0db65a689b900ca28aa173c67327f10b8e27b863e85970f4c30f42c986da1a3215ec5c109fa10aa136c0950b8a08ca11bd541091d089e14d82ad05623f420fcc1f905320aac87a41f99fee0a4c7ec41ab851254520d3d26d01a506463b19212821f08fc5f44003821e3bec2c282270006020c16981f8800708dc71581911d1a3acc149810f1df6089c2c180370af607b40d381ab033206841d68083255e39ac1a182390452000c7748ea30c660b3432d42379c5606447468eb30526089c01b857b021e3bec0f681a7035606640d083ad0d42020c9578a3d1cd61d441a182390f1a08a4001838d1dd23a8c0aa80ed059a45d2113ceff1c56043c77d8227057a3aca113c10f1df60eb49578e6b03223a3401b82390fca0d0c3a587ab24263b4c3b28dae83f30ea497e4191a60e3ba40c884991dfd06469838ee907523ab40fc410f8752043c77f81911d1a4c1c7568ee903f3126c6fd4191821e3bfc9818e6b03f21d9c38a81911c56089c1449280844f161c759834303da069c0d5819903424a0416a82cb1bf63a8c07182e304d906460fc87ab0e964c0c7358573006e08ec0c881e683f31dcc0eb808302ea4c0c735823b0ae600dc0c881e70e9e470c0eb8083021e3bfc0fc87ad031907e611d86a103f23acc1a1822924263ba41738ed283f30ea41cc419183ae020c0878eff034e06ac0cc81a1051a4bdc751410f821e4c0c735410f8322))) (q (q (ReplayFast.packedGroup 6 0x17ec43d82611062211473e88728e8f0ee41de84f5089210bc2b485570166194c29484e5127205d442b46a78dba029c113887f0a1e25622f4c3bb0bd249ec3ec881522c210dc35345e9885e155c2b2840b086a10c447985e922d91b761de85f9014e191c224842f0ad2155c05986530a4e05e40ba924506d605ea345c6f70fc1112605385f90dee24e41dc83bd08921a2c28786dd129e191c3a384f51296199440c93cf0fb91d1e36e85f90892089c053893911e2199c37b801d063e50a440387f50f091b7622485190d1702cc1a085f9014e191c0bd836b0ad2155c32983bd1262207a224c449044e224a224c9530a2617e405386470d161a242b485570166194c1d183b912b225f447d852d027e1b7493d8747130a25b44b387e90892111c8aa47e98dee1a241d187490fc320543c2d41302f51d1e4ac86f7127226e43f3880928520c7c43446dd8c8e1bdc34485690aae15942af87d9102a1aac1b888c68d170ee41de84f512e2029c2fc86f70d1215a42ab80b30ca60e8c1dd864712ea25644be881909021e3c8b191570fd211244dc896712da26122fcc0b307720ef42fc84f512f2029c3458981103212043ee87d325ba21ba345c0b3044e2274287898c8bf302cc113889d131a143c4c080a707461a2c47f85f912de1d1c4ae81bf127e24e495087dd0fa603544bc86dd13224ff41df89468dbb0e8c37e86dc8e8f02cc113889d0a3226322fcc52d127e24e41dc83bb077a117c4b688e7132217e437e87e90faa03544d389788d170eec1de86850d161d1c4c04227816620f4113898c8bf317ec2fc871792de25b44c84227814e02cc38b883d0fc21e1411347e18d16142c4c04227814e0e8c0598717107a24fc1dc83bb077a089c4b7845f12da142c4738991134e25c44c085f9119625e236ac78f1031089e05380b30e2e20f449f813b0a16260436a88e70fc2089a36ac53102760e8c1dc83bd0bf602e441087e90f1e20644bc84f511fe21bc0d886d4907b0dcc05381550ad2155c05986530682009c00a83bd0c8e042440fc39b24891c5e059881f0d121c5c4ae481f8166029c38b895d0dee0dcc32386ab102a207c3c1879b250a089c46c92ad11791c5e0aa895e8167029c05987170272237c41e817a91bf02cc28a850d112523564a2883a919750c440c48b9837252d244cc6ff06624f1241ec6ff0fc30da411147858dfe05ea395c3b9077617d42fb845711111c4e37e83b9077a23543f486650cce25544a546dd8bee5112059c0b30233008c00a851b0a2e02b2059c97d023202cc4a9817b014e1bfc2b485570aca157c4b68967254220f43f085fb0f36237c463923713350466053842f027e0d044b4851d02f61bfc4cb822281672614059897d129a0e8c05383b9077a14b4345895913721fa43c7811911f613d44ba84810db90466296894d1372029c4ac87490e6224e408c8869063e0454a2546dd98d20466217896881ab120408c40b38f0a254c4c2871312ce117c4a683a3014e25f4296868b12b2237c4dc883b0dba02cc238872b01aa06dc434486b87720ef4332866711ed1e164a9878512ce1c4e4a6871312fa20f61d180a712b25112389c5f71309029e0538988897b126480540a78ad2155c25e895b0a2e142c329897f014e1c4c4bb40a7814e12f44ad8519113225b44b58939004e0054435810901fe215c3bf84df128620f424c83ed201520f61dc84991ff91c4e05384bd12b6146444c896d12d61204389877f01fe21aa3bfc3b907760ef48009005088a3fea389c4bd12b6146449844bd814e25b44b585690aae0eec1de84bd25da0efc4a184df12ee1c4c287851b12fe194c205848122c61d16251817520011c4e05384bd25da0efc4a184df12ee21ac4b6896b004e00541dd83bd1132042407f87130a1a53dc4bf4713877e250c4358899036212f421783bb077a26542938a9f122a0dcc09d80a712da25ac13088e301720e9c976853109be21ac4bb87450c2d12f6053896d12d620f4232842f004600541dd83bd097a456c20588b912fd12f60538569004e155c00a83bf0932126c4a184bd09be25dc240897f0a1a143c32983df8212402a053c023002a1c4c1ef89950a36029c1ef89950a1a25fc382871312b6263c1dc83bb077a521c970896b08c6102c8ad83bf0902250c26f897687bf1c4c4ad898f0ad2155c1dc83bb077a1a842e7865307be1dfca43896b08c645b424c91648eff15a42ab86a10ca61c4c1ef895b131e173c0118015107a029c238817525911c4e21785171282265446583870a2e2654285897f13a610bc4a0898f119617440be81b110d50ba641d89a50a5a271c3bf871313ba0ba409f826b190e24424eec893138e20ec09e89a50e2527660d881b7106124fe1dc83bd0cca24fa4eac327066610e24acc3b9077a1994333895893a71be437b898e92e314bc2968970934b02d405989a490a70eec1de885292bf10bca1348a9866622a2479c3b9077a23cc27a895e8fd70ee41de8117022a1faa49fc6670fd521fe1dc83bd0cca199c43f493d92720ee41de9315288223de4b884f511ed24e649f8939127926861bf8678927f15a42ab83bd127e05d44d0851b0ca6125249fc4cb07720ef4261819528361b8401180150bc624fc8e08406932f5284449493f932e24fa4e8c49f0926449a4e3c3a1074e089c46f49b98bee) (ReplayFast.packedGroup 6 0x21e40da84bd0b92112428b88e5254e142c46d4513897a144c241852d8a322372289c51b11b912f613185130892073c25e905d115e159c050905911ae174c2eb843311c2239482b8a0b26fd144e99a88790a26113447245138892234c37d867911b608a4a6288d0897b098c0e88449115e144c11d90a101be12f47bb451384c611240e981d12106037c7a484bd841e2282224c8af11a60d9c1be837511a2239422488ce892b1be4356445fa146417c1078f7884530544114444d8a2e2372224c1d503a60e4492944478c0e097a20ec6ff01ad100635886c90d5d0f261e487bb0f9e113436b938e87df005404e81408263199c08a87350f02202409893d30cfa03e496d43df8af60feca6b43c386be0d6c2e19292878354a498493de877b093c13243bb948a174452443b982ea023494a43a596de125441a439f9efa0ff41fc83ef1ef50ba61bc8b2085ab00c48e3422983aa074c34e836282f713ac80641198e02392a06ad04f225208ec86440b3886e54e490340a7a98e3da2039c66901a9009e36085f0804707c434a401582f6009c08c883b134a01cc0db80150046254c288897d016624443498961014e25644e389390dfe0cc4a0f88e9003a224ca1c88fb05d2483a00ec52d00390466013802312a601cc05389390ad2155c2b2855f0142224c0bd86ff28b6231a039c02710d100ee0188072804f046400a401d81fe00ea00ac229073e227416a801d0ad2155c3298027002a21bc08480ff097a1dfa1cfc229131a008c28c895c845308a40538647003a15a42ab8653109e0cf48904229873e0ee41de84f504510e7e1dc83bd09ea029c323801d0ad2155c32980b3077624444ba8a9f280225f216ac2d5003a15a42ab8653016624e41dd83bd073e459c8b5849b097a0e944848a9f02ea148a1d2c3b907760ef44d384e4873f0b541ef80a685ab008c05383b907760ef411489a7073e14644a44229803a008c05980a7004e00541dd83bd0452191c48c895d12f221bc54f851913020424a70889c845300742b485570ca6008c0138015077a459c24d84bd02120b5428c9182803b15a42ab8653014e08a400e840107860e9424d83c10a161074222839f088e1bf437b8716888f02cc05383b90776111c4b18853290e2764454893c888f15a42ab80a70aca157c24089791116217ca2c817a883b126c0138015077210721e0c01d01660eec1de83c0883b04247fe43a5803a02cc1dd83bd0782029c1d283b9080215a42ab8653077a455c1148445003a0f0c1cf841c8787008c05983bb077a0f0a20ec3bd004e00540849011006a029c37b83b922ae0fb42228ef5004602cc2b2850b088e1a1c20e84f10fb22054a9792070f3e1ea48c88e851c863ef43ce90e2888f223c07f8852883b1bdc00083b9077604f43438889108a21fc445845725ba17d470543a5877210042b485570ca60ef48ab8229088a007405980a70776246444e8a9f130204f41d24401803a029c323889d077a0eec0598919153e260409e84a30932009c00a83a502121dfa1d2c89d00020ee41dd839f12de25e422f948708b2239c42080b1074e06cc43787eb0fad00760aa80a705aa007428c83a507bf191c4c643a582aa0b5400e8519045215a42ab865312720ee41dd83bd074a45c48ab844509ca269c4b343a582aa0b5400e8519045215a42ab865309360e941ef848108010e961dc844502ea3ff200ec229000215a42ab86530046029c49c83b907760ef44ae851f129e1bdc3238687083a12044a584f5134e23c44a4801d074a199c18f844726cd10760008023014e0ee41dd83bd22ae3bd4222894912da269c4ab894b003a1c4c3ea92dc85ab008c05983bb077a0b52200c96707720eec1de89a712e90f7e011894f0a3225f21e1c923120d0f062f48522873f0ee41dd83bd094e269c479896f1112513c42e42d58a262a7c48342298ad2155c32983bb073e08a41de82d4873f0f0c114c027002a0eec1de82290932128c0849000845315a42ab8653004e00541dd83bd07be458a011c0b3014e15a40138557002a0eec1de82290046194c1cf83c1153e143c48c8647086210041efc49b0212400a1e0c5690aae008c329842f07760ef429383c107860b5616a916287870eec1de84990e890f062188228873f008c21780b307760ef44888a9f0a3d008e20e822912da10bc05983bb077a17e44888a9f0a42487446a80230aca098411942d5893605d4801422987be02cc2b4855707760ef48ad844907820f0c24d91611ffe1964329839f05aa247436090f720ce44d48af823f045111261dd83bd0932456a1efc0b3014e15a40138557002a0eec1de84490d162a7c286850f0ca62464323916709360f7a345c41d12da10bc05385690aae1a2c32986a70c8e0ef429381750fc91a9e4c0840b12dd1a2e22485f98a36257a224c0b3077a0eec22485e9953e2442227c667063219f2224c41d12da25f4205896688030eec1de91630862459a1d1c44f2805089e09e837b044502ce05385f9044e02cc0bd89590dee24e4a0988fb10360c6420040b3814e02cc2fc8449044e257c28785690aae194c1d186470dee1a24332866710d604fc2f443a382f61bdc49c9413103620244279428844f1a9c36e83b9077a13d42fc80a70dee1a2411383a30e8e143c445852f0d161d242fa83b90776115c3958889112e)) (q (ReplayFast.packedGroup 6 0x74c7d9908920fe038c2d4833d07d60b849948e470ef51d1e0e781d103a647a411d8747041e084c840474783a2074c7a3820d1e7100161d9824500091d160e881d50d551cae03a836510a2210c42a8391045206d443692a710c51c4e1d9824503aa07442b081d3060250f40ce86e706c6244c19988508dbb0c04a1e819d0dce0d8a357c3b3039e07440e981f3062a1aba358c3b3039e07440e988ed10aa07cc18d86afa1024072355c2e7067906860d0892e892b0dc424a468b8df61f2233cc365100119a64eb8e3a8c7702d493e4617806e23ba0bfc59902fd151e31d854681b303cc06c436182360d82303c39129e517c604592728187005412283b301850c4e18993a888c311848bc45658362185a289c331276113ce37d941289071bdc9e6440b8c663212204c31f138906160da8c8882b70c5c6c8413f8dfe4e1a09dc6e7061104be0bc80758766006c0098185081210640ad821d025e04ec3458074825f04fc097851b115510260ea81d3025e494c09f851b121d06160ad813f025e146c0ea81d324a60614487415b827e056c097418586ce24a20adc51b118904fe09f812f0a2e4cd209fc8c5027e07540e9812f24a60ecc10e890e827f23140ea81d3025e494c09f89010c0e1abc0e981d5025e494c09d88a2827f22441b786af115604ee0e98712825f19e4334815b0766091409d812f027e175c2898904827f04ec2f881d5039e00840e8813f0906417487990a102ea45dc8e98ff5019e3ddc14c83df227d04fe33c812f02761464487412f827617c40ad83b30ace074c10e813f025e435209fc3b3048a098c0ad85f10766087433485d701be02842b2868b114d04ee33c85f10cd2056c1d98021002604ec440821d014a037c2b2868b10e104ee33c85f10cd2056c1d9813f1202087409d92ad0f121e1c3c1873f0ee22054a998495106624b40c286b0827f04fc33c866902b60ecc94287910f064ab499a850b121d061600992670b0d04fe0ad86690be219e435583b3110622344408687043a4a3409f81850f121e1c3c188950f1e1dc43c884f31cba102c2048587110d1aae33c86690d56249448686fb29891aae33c85f10cd2056c1d98687027a1aac480821d255a1e243c387830e7e1e3c3b888152a6613cc24a8833081224b42c386b19cba247a355c13d0be219a437d82228cf317c433481d503a608a41ad86b1028a1aac36e88f50cf221f236ec1d503a60d6c0a2815b07661aac33486fb02720d7434285f1039e0744111872b10e207cc36e472ba55206e442146af8042004c05246ab83a61ac447685f102b6073c0e886ab0d5e0ecc0f988a48d5707540e9835b028a110499a45f18cd2056c0ea81d306fa0e1c2f88927110519a60ad81d503a624cc334836706f6245c493889a8cd319a441f815b0766074c45686ab03e623f43588917043a1c4e34580df1e911aae0ad81cf0ace07440e9901f210608ec09790a08cd339cc1d9440b8df65444942882e82b7102c334871302aa4d7c46688b7116a231437d9285036a1a2409d87990f26142c39f878f0fea1aac0ad88c3093a13c2389c40b10ee14644624487993e24a2205c713090e10241d982450e2e099445d88c30b0e102c45f4717876609141314713916e19a446688b50df65314462850f10ed121e46287130cd222dc4668877116a0dac0ea81d10766227c38b81f311660b9c46080150ad600942ac85670ac21464287848f090e230c24091368e2f00542b585590ace07442b0909b0a32143c2434713919a19a40aa935f03aa073c45b88b50df64a1434487990f221e4c39f87830fea4b9492b86ab01f20a7432182dd116115a62b484288cd323340ea81d306b6051443b866906fe22da334c1d503a60d6c0a282290cd222da36ed0830476407a358c1d503a2074c1ae835b0dce4f92357d083203e08ec850407580ea073c0e98f491e5208ec3108f768d5b0874451468b839e07440e99083041e40b22f6c56b0ab2159c2b0884a8acb0ecc0e98371043a3d222abc2112045134e17384e4889b07540e882e72a0d1126067826887670ecc2ab88aa876711241d982610aae20e40e881d308920ecc301825f033e155c0ea88c51252134c226898b2a62243c4c386ff246d134e22483b303a2180c0e9825f0162155c49481bb0f321cb4433806501a112f6a988396889b1beca9643b38aca12f422683b2897b155c4a885571306155c22484bd12c90ece2b28567089209a405f83b30dd21b8c2ac85ed0aae15848f386c701be134c0e781d117ed19f606f94d88bd302d406b456584d2155c2ac85670aca19f42f589830892155c2f488c50aae17444c545e98d5a1a2c05085e88d5b08a4353c0a107351a2e0e781d120ba428410780df1eed19f628885658892155c05085e91252155c4c185570e0225ec32088908aaf11242ab8565083119a643b8679118517a61b285e90c0e22dc441836f1201181e303887706d222d2303c36706f622022fcc2e709cd17c645b893306e224022f4c1d503a60d6c1ae819f0dd20eca2b4c50b08591596010801304c2146405245578aae11222afc5590ac216a22abd17704c21062296c32d2a4112f6065860b0765112622484bd089b05e499a4449897a144c226844904520e6a289c0a104c5112647288db11a61124296867910f112f625e85590ace4cac46e88d30a26) (q (ReplayFast.packedGroup 6 0xc1431a8289053e497c71282890a6e1b0c4168eb51d563ac425486af02150a3e1478e250a6e14e441c85210d1a48d432a8dff1bf237ac6d384a9025a285232ac28f1072148491a830b1c4a14dc1528e2f1c523adc3ec84a9142914866eb82a51c190a3e18582890a4220b431386c3051e0a9414686551bbd0a3e1858521105a189c36182891ba60a3c32a8e128c4f189c71c82a91ba5189e15282a71c11148618586ef035207c418381c9051214cc29a8839052220d43f5883d054e0a7c74d8ecd1d7e03ac930858b0af605dc70882830692148c2908f090c4e39dc350842f0b6608ec3f6483d9072388c71484991c7120d618586ef035207c41838839106a20ee299853716d91b1622086c5259520e618591851cce4964709828b1c3520d678182a71c5d0aee15d91e090671dd407248318c4216da417d1c91ba520b6416882f1bc60a7c6f3482f854a0aac74e482d9c2e374c1508e1a90430a9c709429185220a3471c481f8b220fa21face2f054a37fa1f9c3f31b8e0fd477243f79c3a3b0a1f9c3f707e636fa40cc6212395205629b85391bdd201e254919a9003101475747bb8a6a14dc3da8e1d0f7637e23f5c5370a720ffc6f747e98a6e14d47418e1d1da11f8629b85351d2e387477947878f0e2c523eecb6d1c5d1f66094812b1b6d1f5e2228ed68f933a0c74384451d011cae0dc872a8f773be41588e288f6b1ed47048dd30536377a3dad3271d360a6471c47af978219245df4789801a3782195c32b25a11e1ea448afa8f0b373c4fb836b13f11dfe01c87388ef7286426d8bbe8ee31ed43b4d29f20191d760b6919e8cab15fc32a4749887a4e323a3c12f108d1d161588fce8e57045c900471f8b9e52ca0c6c18d231e105238ac12f113d1c4e02d89da827750e413b822902751c4617a86748dbb417c14e903a8d63032401446af8a362eba2f9c201241509661b181af04b249722f6c6fb0bae0df438f45d5827a482463f92f28adb4a7c8c995468ac31ebc1e743199f2a0fec8b442eb8ac2164c2c8805f005104fe37f813f0632199c1754559811251a2243d37f153d005600a8dec882300542084143802a050a0a0c015028111ee00a929c868f00541a3444d802a320221dc0152685100600a93508177005405d430f802a4862165c015237509ce00a8a4c8483005441640af802a02ba114c015230d087e00a85f2805300540144215802a15b20fbc37f25e607d6952840083b710ec70041cf83aa073c0e881db204e0a6484641db83aa073c0e882b1274907360ea81cf03a23ed47cd41c5806e091c0c2d2a3240d04be1d9824504c60714002856b0ab2159c2b0812f0636212a097c005004a07340ed81c500ea0d941d985590ac222dc097818510ee53fc0da83af0f2a1e443c0876d25be3a9446088bf059616a20edc075071e0e441148877119a230c4d088b6839b0714002807506ca22c418788b7025e0e5c43b8229036a230c031c3af00c61e620e2c00503a2075445982e7118217b44648005066613540978877116e06c4a8f418580ea04bc1cd407f8dc24b82031c73f0309009600281d103aa0ecc0f988b305ce2304122856110920094a1e88c90cbe135403a800511920d9428988b6804b00140e881d5076607cc45982e71182212403a8365048a0c2c1328263116e23240ed81b92971004e012877a801715cc0374005800a0cfc1d9824500ea00840098265025e18841cb839d015a01fc28b86b10d5e23e2002c07506ca0ecc12281d5039e1564010856103a6004c144800b04ca098c306812f019e018c16282c7039a07cc0568005048210bc81890291f3a40dc3b480e30eda4ca42d48e5d0ef60fac012c7c508f100161d9821d039a07d40f981f700ea018c16382c5061609141328263025e002c1b281d50042074400980ad000a071417381db042a121c01282291202242ca5c8912804b15ac01281cf092213945b7907a842b01d41b2851710da226c49988991325076e26592ed0899071603a88eb072223f2002c3b3048a098c06f821f00ea0b1c162800505121a841cd822903b607540e781c5208241f47d780e326521c5479a802d0e21076e1d9821d044201d416282890ad6075401281cf0baa08542518f9f23ba076c7d5421580ea0b1c144856b03aa00940e7904323ba41dc0edc7450921073603a8063058e0b1418583b3048a098c0678265025e1834005828903aa073c01081d103a6004c10a9019203640847cd90270eba087407186290eda09cc75280ad0ef610bc3e2847a80c7002c00283b3039e07440e98063203a406410e87130d621abc196884c80c70ecc097800500ea07cc0318391045201fc358887d11fa268447a407f876609140ea81d10ac2074c36e4063876607cc122812f0016001403a836503aa00842b080130736018ca1e865f039a02b428b844d00fe087442889010a26244a03fc1cf03a640ac108807e839b0ecc122930480c70ecc0e781d30d6223ac426821d065a40aa005c3b3048a098c0ee8005051201d4010801301be1d1c16282c7025e02b4005806303a608ec78684a31ea9018e1d981d503a2074c7ad8f991e823d4c78e862903ee088410e80e30399002e03a82c7058a07740ed8289076607540e281d1041e1d2410e821f04761cac85c908b1f82018c31480e304e6002c3bd4749885e07542ac81d10ac2) (ReplayFast.packedGroup 6 0xfb47b64881863e29a243fc38714dd21f61fd911e90f744241fd8f5e897f016c25f48799e8e0fec86246e581161b9243bc0750e060d1c36348658b362192439c12d024e404a438cf5f2956442a214c08d085202b42ad91f5041521be0449416841707c40f681af0452082a436c209028208a40d7486baa4608d2434c573086e219e3ff91fc909f219c4278afa90cf0df41bd8b1490c705bc0b381ae8a8700c4023854290af022c42b8c6c90bf20fc7d444878116171490d848708591bc6378833e90bb4dbc1bd837d1579150e03893830e3a150c99242bf857e11e242bc08b092e05a402c82ca804f160c0134855a21e0ac47ed482f905e4502429d12f07e23dc2428d057088a4152427c38719ad213629a946485530aa482f484b81d600a2424c0e101b606ba423c18309e120ae00a882a908b1954014483d907a26f2421c6b70a9521060778124907f0a941549072907b306c2348c2a907715e40198e0e907315d42bc9016906b0264014482f85623fba416c82903dd20ae2e0842c9053141c2164821802a076a40ac7b305620a64881481385320a948754801829a052401447ed935e11a45d444bf897e4a5a3f5c54d28c91b760fc86dd1f45030e061825e8fd3093c13647e180b201540d747dd86aa06ba3ecc46318551f5e0b181ae8f93136c94c47bb866619fa12cc2590f6b1ed409681291f411ed6793812b1e150966a698f3281c7038c12c471381c61c4a39cc0e30e711dfe071877e8f5b038caa140cd81c6033211bc0e3046d1bd607187ac811f038c04746db81c61b6a377c0e329751abe071953e8d1b038c9a5465581c651ca31cc0e32a81189e07195348417038c105454d81c64d322a5c0e326b107be07181ee8a73038c6d2453781c618e229ac0e3259d0b2e07182ca81e3038c078453381c64ae2290c0e318a512a607191d0892f038c41443f781c6204a1f9c0e324610f9607191b6864f038c8cb430581c620aa138c0e30de906be07181ae83fb1bdca084063836a0ddc03141db81c655049c441a981c61c4c1f241a38cb236c4329419b8a92104a071c0e307e60c1429c8327270a066c6f88deb08620fb422281a326c21e7c3d491911e0a390c6eb8d0b1bb5068e071882e83370c1401c80df03fa1ec2071c49b094614e41829385092e00d41f9819b240e1e7c3d4832701c638947618ed11e0a39349ad84a10951038e1938035092e0fcc0cd92070f3e128c1fb8ee11df2038c0d1419b8946076c25183f7092e0c140d48ef91cc23a6c071879f26c200f471c40e381c60fcc2518539060a4e147668445092e066c3d4877523223c140038e5b0a4209c20d4c4a307ee14e41829385092e0fcc7128ec3088a14d43cf87a92322001c0d485331d15001e2a6854b000d14d62bf8e2509460fdc24b936103d638a2299c0e30a720c149c28ec3092e0fcc0cd87a90eea3c141388e4d0a430b8491a43f787e610dc21881db864e14847128ed0835346443d48539060a4e1424b83f30a6e14d41358e1d0fc23b0c0ed87e907ee3c140d48d0b1c990fde1f985370a6a1fa472187c9088a0fda003c413000e0f3a0d4c1a91cd1148629a85391e12076c77044a99e063894776449787e60c1429b853907d60fb41fc8df524723b1a1f9c83b1dca0fcc41d8eaf1dc90fd64f88d4e815300e406f919d01510fce2028304864f14d429c8e88860b48e441d83f31dca0c146e391c91c5e066c20383c71ca2083c193931887e73b9418288151d8e14cc29c832707e610f476b84451a2d0fce29a853923ee1f5c68443278a6a14e4217843126390c161f5881507e63b1a149c4070b2216920fec01703f90a469258308851f164420341ad8aba19620d4ce611cbd066e0cd81a92a7648e40d681a905120a3c92d87ba851f124c14982891d220a3c9558dfe851f06b478182b11c5d06b60d492d5033506a60d4857f033606b440082930a6614dc9ab8b6d1d2106b60d48293051206b46d98635258506b60d4829103360a4c2bf81ad26ae384a0d6c1a9035a0a3c10784cb0afe066c14982890a6e14e49ab92c31c7e4c843468406851f0c140d6c1a90afe066c149935724723a420d4c29105260a240d48e391d363afc15592ab1c1106a624c8291035238a477c82ad1d6106a623f8e251c461eea0d1ce611d35066e14785350a6e0a4c73d8e1d1d420c9c6f181a3035a06a40cd8496864f0a3c14986551cf50a4e1448327052648e408885330a6e1f72193c26b05120c9c1fa81111cfd0fd6193829d051e06b40d4819b03460fd47548e251d42125e91c84971d450fd6193953b01f209ac254432784d60a3c19383f51bc654ec254d2d50f690fd60bb918a864f48e441d8eb4860b14cc29b924f177d0a3e147829185120442147c29124720a3c1fa429185220c2c14481a90dde20e49558304851f0a44712828f061606a429b86ef0a720c9c35786270a420a7c41c8e671d620c1c254868d1d5514861488e25064e0a3c3578627054a14dc29c85210d1a37e42548dea8d5f14e4108820d1c5236b425493851c410c9e1478321064e14dc53246279c5212a475b428f851e0a4631382910cab03ac144922a85230a444108e9a851f48e4185828903521bbc14783050c6a195407c882d0d86497a32ac30b0dde06a41478305051219549558dd28cab14dc29c830b0dde06a414783070d1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31441f08045276e1fc4527864b22590c9606791c90492237405983390396548c9b194cd064a548c2bd8753114e083c1ef8b8127060dd4217843123da44ea453d087047242823a9d2d5067e0a2416283df29590c96a66802f00c247a45cd807117021c8c38c87a70e9a15ec8fe892b085e10c419291ed22350ce605981cb11ba098412495230c1a033c2258239067207c4945929f251207b47bb93631efe003402c805501c206bc9cd842f26c21e843e08479088a4dfc7c2433991ba02cc225823901be3ddc32283388d6b519421e85868673092446e91c9089608e47bb83390b2216a42bf8f991b92548c7b491e9054e2e6c98c8677085e141c7ca43398af600dc8e48f7f0672191696a833f1f320b142518f1c86733d042c5804b1ed247a45278b9b17020b8419283388897037c7a942bb83e207b42a6844a816700dc0e582490c1a033c059423187c21d4c19f833d056608c2137d4c7276e293a0e5c8dd04c209242af91c90c1a037c06d80e105761e2c797903120e2072c2d9823d0ae641643228593249a4884944857f05c2003400b811f0fc241cc2a688bb085e47f43cf87a30eea470c2ec86a107360e741a0834b051240f4314826e8c8b15cc06f91c91e5e1894a9180cf2042011c35a90730c8a1644453842f00164e0ca6c833f0ea60b1483781291f51229e8e486250d6a41cca918507093e41ba322d0210c1a033c9b190610b16191235ad3210afe16a42a586b50ca519167979021008e15cc322842f23fa4e0c3cf94d90a9e0cfc31482b3207919162b991ed20ce10d44818d110f3e1e8c2a791c30c8a176215dc8dd01c2036c06f826104920aec86f8f8d047244fc4538045008e4a2485648a78af63e34773855f2392033c4538593249a4884944857f05c2003400b811f22da153445d842f26c24e0c3cf821303b21dd488f833f05da0b1487e936b2011229e2bd8f8d264242b45fb94d717360a2432592c322d90aee46e91c901be0984124855f019e23dc11d82bb0b224a7c2d490850afe535410790e10c962e6a15dc23b047e434473285752392037c47b80e10c4a187406d8261019e4d8c86b80490576084c10790c5210a177c2c9922105ea1954424854d04e2112e1a986b707350aee5ca8b5f270610d4225424984920aec8e488dd01be23cc2c88261253e0fec45393ad06323d4c11c87531eed229e1fc83fb0b22098494f91c9114e4eec791823d0ea63ca2453c59104c24a7c11d823f1ea21d4ca5842498576472446e80df11e61644130929f04924eb486f831904721d4c89f42498b2216a42bf8261253e472447a88f700620924818823d0ea64162283c591096e21240b280e10caa189430e88b528ca161c1f3842b096a141c1384753896e0cf40ef88a6849308ec11f90e1210a52c4107833d067e0b8415982c5217a09247e442bba392237406f88f30b22098494f85a90afe0aec1fd80a711be0fe41fd85910b5215fc130929f2642472447c8753277523e611d8f551ea2128c24c8f0d1c7a3d3a15dc8f3057621f446fc75306310aeea6c80cf11ea12dc47b82bb20961d4e18e8721a76e139a15dc23b047e21e4870908529620a9c49587530e424c8c7e482bb11bd23de7a6823b1e5d23d69dd823b1e9a0ff486e48f399520fec1f68f7f1e5608ec7a548ddaa460984949437186de23745758371161523c61d58215112614dca1e48ef8ce61392476c44510d123ae2d0859f03a6189430e8b6105ea005c462822e8ee30eac339877111d3170c13848e7a9f629a245bcf8d042641c245acc51274606a21a8c08f07560d441a788b686b30eac0918673035e0d64138423185ce551c806408f875608c404785c3116923965048a0d064a2872471c1230ce609dc18448e18b1e19d246fc301063923761b3837d15f1236e3c28a0488ef11dc651837119c90dbe1bd838706de32ba42fc7030d8d0e0e313853705b90e061ba838107062c2a0c4c0850b6a062241fc85f107e0a9c80548d9a35a4afa46bc3fb1e31024e049939291ab0d2414085632675234e449830881fb03f421c48d18b8e0852467c8c5073521b60de839a9087210c2db454d837a059404e854d10d9210e42191ca919b164c3f0886c91971bf434045778aee15ec2b9907c8ab300fc2ac4127824e4022464c277073520864108270918f15ec9c1487d90fa3da23b3c767237123161d48271102b0f9440a48c38b8e104218cc31907fa0fe47c648bf8dce22fa445c88b011d23067f084a32241050e04b814286a3170c1a848bf8b8e224a45ec69d27711d4601c93a10efd160e2c187510bd522ee32a80ac916f06bc45ac2f704e122ce38983e886a30d4411844bf8c724892228c4bf08a206ba44ec71307cd080e3f08202869b1b9c1a683088d6f1ae444e45e78bce1adc458c89304e1038e13b80e2915f015410448ada0a640e414e8fa09153027443648a7860e0c24159833e914b0fcc10448a185ea09c240ac697042919be3a0866f04291ece3d98815207e41ea440c237074921ce645888119fd04ae4398f1d02563e5244fc0f12449227635f827082e305c429ec53d0385226e2eb8aaa912f4b147374895869e05941cd48938ce219b410a45c18b8209c2448c4db2851223e1168214911b09c41b185370ce9222e1a781ae911312e409248878d6e1af413848838c7a1a7a429c85307f6) (ReplayFast.packedGroup 6 0x101c06d82610c4a03843ce8b6124424be437a83590ac60034022801900b21f8417088eb0a6a02b41a7815109221ab406784e5283a145c32981f90fe2084c42c46ad9ebe3d5c7b9840b88160a344194507a0ae141c82a41cb843e1ab2012c1cb086e009235ac08d02f24cd415e81ef0c4a18742cf9363080e109c316802b109206a428684b909c918b6046843d09fe109a2ecc005115516d6424856f84520cf2012c0b3004a033c30681cb07d616d22a7c139109106a6416839a805702343164025839610dc8e4854f0ade072c05983eb0c1a033c0d480df1e4608f4794802507fe3ccca9c84a1005605cc785402ba40e00ac9334025a392037c791823d1e5216cc04688290f1616842cf83eb26c6101c2ec856703aa0ecc012842d043a22f445145d9a6c6189430e80df011a183441581ef105a1764316c6b5109212e4316482d811a0274050816523da21242b184b90d5b08a447045d98ae6033c2ec839a835347242a788290f1615bc05985a10b3e0fac81780df0c3a189479181a9047a0ffc79492ed1e661ab44168025115520b606f88c50dce171c10a86270c725342356d1c901be3c8c41683b3004a1ab2416c78b0b0e008430e85a10b3e20b40f78347261d20b637382490b8e0594208839b07d20064a4b94648043038400b8021012e19541cd817f068e07ba414c0df1e411f16a9c93608d6b06740a48151290600a404f91f68c5b21241b182fd111915be0e584370a9e072c06f80b30c5a15ba2ecc6a10bb21fcc3e2847c8c5b02cc1f5860d019e16d62b988288adf098413685872526170c2b192f926060fac8e4860d019e3c8479681ef057e3cac1ff82491e66124c9ea8f30857f3c1422282be8a9f072c21b854e8abf033c414454f839602cc281c3eb0c1a4d841f580cf2a710926070824888171e7c9b041cb81660fac8e480cf0396037c47b840b206208f482c8503085e10d4833808d02f202b401f8fa90a9e0ffc250906e8a9f02349b1842709ee126c8364503a042011c2b991fd28ea1e7ca6c877525aa0cf419f907305c20a2415982c5207a4dac7d4440b847608fc84290d129aa083c023828928ea10bc1c592111f920ac487041cb84c202cc1f591c9019e4c0c94992f9286a09b42e180df039640847979067008e036c31280e103de10d448194750f3e53643ba833d067e0bc417082e706a20a24372903d01ca05440ed906c839702cc130826d2526037c2e1856326060fac06781cb1f0600bc0f7823129aa083c144840b008e01c41ff87230f4e240c8ae849f25864582205d0a500e21c7439187a90eae1e9c192890322990c962c583d1110a129c17088e0846310d485441cb847e098413685872526170c97c930307d6033c0e583250462083c023947484634c0c13092f92526170c1368587047e0c9484e8231069e07bc022817f10910c967b8834f01c207bc124c8490e2605fa0e5c23f0aea098494985c30b5e4be498183eb019e101c0e590a50462083ca3a4231847e0984a1a91c9019e4274a3a80db0c4a0384a6c83510679072e0e38f711e7a3dec9b0834f0692036c07081ef0b161e7c4248f590a9e12e4314862d1f1e102c7c441a99e563cbc7918f21064a3cb2059c2610492548c8e4860d019e072c059878b03524a2c9269221253e4a242b79363008a005c02c82311e6a418c42488f310ce140c222905120d20bd44164503a70609bc0374231839610dc46e8261035249342b79221016609242af860d019e08c417a882904c24a2402a8059002e4a2c2c991c90f163c8c30e884903de08f415d8f288463072c21b81a911ba098494f9363249a15bc94591c901660924a91860d019e20a4118426f86660cb466a42319e56531c9bf8f2d088a333c5ca832f1a3106a68e480b30f16072c124952304de037c07085b50b2216a42b786b50a060f840d48231116a4172479c42f273122d619e833f05ce09dc0b38aec8a07037c79a80e10c3a183406784430b12161c28188668d6b47a450790508b6b02cc8e4826f204a237481a81cb0492548c9b190630b6a4dfc83445b58862141e2da832484df02cc0e588dd049209ba281c42f085613fc27e845103dd0ce61ce839b056622f2137c60d019e10dc2b98339105216442d4857f01be47243c582612a463c8c11e8f2902f21ad413782310b0e499c21e8c8d007e141c8d585028463164411846b587ce1ad41f043398ae610dc06f860d019e4d8c19c8829aa7247f23d0d02b047a4112387d019047a407a19cc4372a4647247958f231e4216cc192937f1e590c9604284450e1e3c12059c1cb11ba0984124855f2a46183406780b306720c940f88593249a488494f928903da15bc2bf9363001a011400b805900aa187442487a105ea07bc41482bb0313062411c90d921b610c43ffc4450ffe4d820c4d0d52266062489d47a184c24a7c06787a1116a084c46fd0cb0472443245acb9b170223cc3f847a1a6c61834067939b085e4d849c187a104261f0488a8479088a4dfc88d4325867202cc0e58325116a16442d4857f11ba092406788df114e083c1ef8b9b170223ce1ba864b2295237e0678752916b0c94059833901c2072c1248061239247a42c885a90afe15bca9180cf116a161c46f83ab276e0f9c44e8045270610bc8bf946491bf2e6c5279097225a192c1ef48b5973616442d4857f0ade)) (q (ReplayFast.packedGroup 6 0x161c312861d085e0ffc2d0859f028e24ac0108289001a027401f839707d2086c25d88c483973e4c8564147838e10c40ff41258b0e001c00986250c3a10bc13080b307fe002c2d0859f03a64be446282490ab20514a3283e90976086a009c0b3000e100c00583eb019e004c0f680091b91004e059800707fe4bb42ec80130b0e04940a3809f0132033c05983eb0016001c8e4840301f600240e58045069d072e059800707fe167c1f480290ee60cf418e9080828f027c04c80cf01660fac005800701c2189430e80db04c216842cf81d325264be42b188c5049205240a88355005201141ed81db11c20b842bd936100124e0c3cf908b216207644194125819e472405983eb0016001c201801301f6161c012812529be00243a99096824b0024453402181c2167c9cd88b30c4a18742d0859f2736092442488c50042087a07dcbf7296e42b2012c6250c3a0984059800707fe4bb4201800b0b42167c8e481d325f22314124814528ca0fa45cf8771067a47a2009c0b3000e100c00585031f1900262bd820f2765001e00580b307d6472430680cf26c6037c06d826101c200948388e311e6a418c02480fb24424a2400687e1000e18b48344007802611141708e3108f21efc3d4877523220f3c0038e430a9240d420992f90dea00241a08275208103ee00591c9004a38c48389363016616842cf8125085e10c4834808d0fbe47b421381ef0ac6159c07d803f1f5e13dc24d9074824b4724012800b019e183405983eb20e2418c81282bf20d210f400580df2392009479a80b3080e0984067860d07d641c48319025057e41a41369035011a38c4312861d26c616842cf87df23da109c0f785630ace00ac07d800d0022051c8f484ff109212e417b8124828f150c10e8b7881f702b40e58147109100960708261004a10bc07d81f1251207b4006886f0fc107fe86d823922750776a6790e4838f437c11c913e831320ec80440fb8016062405983eb019e07748e480df04c2009407d826d0b42167c21793630fbe071c1ef828903fe0e2c04141ff81660fac0058189299a00bc06781dd041e01c4012842f26c6472406f80fb23da158c130826d0b42167c3ef81c707be0a2496187190e9a1c743ab87a903de0c9486c915904721ad41c5883b1fe9077606791c901660fac00580df04c2009407d826d085e07b435a88a6838f533401781c722a62fdc8568ee721be15ec03881ef04421c720c4c261019e472405983eb0016037c01280fb04da10bc6e4844b04721ad47bb40fba12200bca6680fb1f26083c038871d0f521d5c0c48f05110a0b841ef830d05120cdc88d41898862453a07dd091299a00bc21781c722a62fdc8af90ad0af6162c03894d70e3a0a243d4838b079e402420680fb0e15039622284790796390a012c0e10c4a187413080db01be4d8c00580b30b42167c1f580cf004a07440f89221251207b4170800d008a005c0c48429105607bc17a82fb0ce6224c20f81db01ca3da47ad840b1f210626070802503e207b413092890fc2016400c8017008a48840e886250c3a036c06f800b016616842cf83eb0c1a033c0ee81ff117e07bc46282bb068e00540a980a108ee062489f41ff85c207c40f686250c3a0fac97c835911d61bd40a881db01cb15ec9b093830f3e0764109877521da039489241dd9f1a3dfc3ff8f84804b002c0ff94cd04c2033c30680b307d6037c8e4802503ba09b41a741ff819e183405983eb0016037c8e4802503ba0984136844b1e823dfc11c858b00964d847bb879f0eae07fa110c7570f52012c2c58c83064a088463241ff9e8219148f48f6903fe0b8418e434f8af64e0c8f4820f0ea6229a0eec34f005e53340ee80710e461e9c9b041dd83ba083c85390ab088a219a1a7cf411efe0afc7c24025a2a62fdc8568f8d0af6012c9c1400b804a002c145c261253d07e6818823d20b1002e01282612512016400681f103da21240058013885e21ba005c0250016098494480b303f2038402a800d26c60744009843d0851004e130928900b207c40f688490c4a187402a8019002e167c910928b03a216841f591c90c1a033c45f81a1118a0d1c00a82bb02a6028423b878b20b1002e012808b04b602cc33681f903e207b42d083eb2392183406780df01b6098431280e10f3a2d84248840724424be413683590ac6011400c87e101420b8447586f5069e05440ed86ad0f16004c00584e5283a145c16b885d0ca6275429540139e563cb47938f251e621114145801301c91e2e794885110d11ab679790e9207a41b42b987f123f907e69b1802503e207b40e8823b047e07e4217866d04c24a24006805900aa1fac07084292736434421990ce8cdb10bc248c0db04c203845b092f900b221320fcc02503f20984944805500b2006400b8045001a488417080b30b3e4a2c11f823b26c607c40f681d10b420fac8e4860d019e1ab430e862501c221243c58429105607bc17a82fb112619b4339841f092220a411d936129c61e7c0ec82130eea42ec07290c6905308eca638f4508163d3a3f8cb7501c91e2e0e880cf117e068415d8f49219a23b486746ad84c24a2402a8059002e01142cf9221251608fc2ba823b03e207b40e883eb2392033c47b90d12706084c30e86251092431417a82bb034107e6012808b04b608fc2ba81f103da02cc2d083eb01be) (ReplayFast.packedGroup 6 0xeac06f859f0c42008413081db03c210b6070830c83c30c948e494d923d210dc6038c27145a121461041478a0609840028147027f145c341813e828f0014281826101be00840a381e10996137c09f41e184c248848e492ed000a0c943419094828f001419282612442167c2d083eb0c4a1874310860d019e076c0a383ff23924d8c0028325085e1c54130860d019e53648f484e909ca0afc28c850b0ae611f41cd87c103c21fbc10a8df323aa09f416d91ad046610b48614147880e447484a91291ece051c3bb8443001a0fa2281c2612442037c2d086210042001424844e983da36d41078e14892304a40f58479a9b210dc8f443e5a5da07049fe83e487e74fec35343e5800a2d6c5a584cb140e05061988140864b0c94609832d14710c961978333145105065a58b5b140e12145a940138282004a094cbcf180e309c5f7812914590aee5a58a07062e2d1a121c213041a3cfa09fcc0f17a22d5c5f88c4503e604fa047c1ed07e5008619f83e50576008418580050e2a53fc19e83ab011e145c121867303de0d1c275424389961c0c27483470649023e01094ff000a1c5419e824307560e441f282bb011e19cc35b408f89ce1c0c19e83ab09960c2c002871504c216841a383ff04e24d8c19281c10a1a023c8fb88be864b4f2c19243e398262b5c0318c3e87c30f8c1f043e585764bb49e580210e060c2c0028261067e0cf4a7f82b3075610cc0ed86b9064b09c432f8477181d0aee0108395067d07862ad85630cea0f92010c02104c2078415d839d07360ea419292ed0e0e142c19e84e70ce6536c94f84f50c3a4a2400c823688a3307c5158c0528862b22192c2bb06490f8694f92e307c10c9600282c388f2303a15dc0a103c30c9419e83ab067e037c010826103c20b0c0e0870709ce19cca6d830d0bfe0aea161c02101be0c9427581e1867a0b8419f82b305860b1414492d504c20014976843309a20784130858726c609b419c91cf28ca156c1f34325867e0acc16182c505124b5419e80df00420c94248867329b609840de83ab0b260c32192c26125da10cc26892ed05c2001419281e1a81241bc8b58f8b200e43ec2bc936b005e0782192c1bd0756001438a82610182161c9b1929f064a059422883ca893728a40358b4a892352442744479988e28d4622945915a511de9d78c4488671da41734351945a301c2898c2683b7001426592ed274d00ae51480ff158d008619f862101be16842cf802107fe00aa0d4c01503dd00ae312861d000a1c54130833d0756038406d83510056005c08f948305ea1534467402b81b60eac9b186250c3a001438a8261251210cc37388bf005606a2010c26101be101c94f859f0b42189430e82c705660b140028715067a0eac17381db001a02f41eb80e100420d44050833908971bbc1d241db800a0cf41d58261253e1c541f480c10b0e038421988930842076c1d2443381c2001438a88c507960e6a137c26f14be0cbc53c4429824a0cf2101c1f103da0384424844d0405109e8f780171055107e28c84e4881b0e0456d837d15c1102e1b3837b15dd0f2e04b809d06110e2e13b835a86ab0b741a7c48d07490c261d58229005206bc079830885af0cf414382d6864b00349cd871286432f1c50f8b9117660cc4242430da3de00349cd87e0857f189c32942bb873646c4293424993aa0924190832914d909261248438851705ec3fe84f484eb1464275424986660cbc51f42438756188c30d85e50bcd0016310800484430ea40d7421d9ef2128c7884007800e3cd2036c02f00d9086e453902483ff1c3c11d823f2105001e0038f5282b74304822823b2219051e1fd8868825307cc0ad4125860e1fdc18440fb82f613a2072c0e51e4608f479440e5847608fc7a440b388660392038c327283900960b2834b0735004e400839a801715442ae8652800f08e47bb40058166001c1ff92ed0bb2001400580b3000e472400983ff20f24bb45b6808d1c6216842cf83d3105607bc339831d067a4142002c00b0166001c8e4801307fe4bb403880050166001c00591c900260ffc976907916da009405980070806002c8e4801304c24a7c1ff92ed20e21874312906900e247a42188e310b42167c1ed812501f6417419e88bf0f8623141fb8476824b026404f80290ee60cf207dc00b00260d94121876b0f2e47240038261253e409405984031e6a0ffc976907120d201c410884310b0e41e47188021013a00fc7d7812927960ebc5304025800e002c8e4801320e241a4218858704c24a7c05980e10c4a187406d83ff20f238c42d0859f01164be401288c5013e09240a8814900520f6c0ed849320e901c63bd9078802702cc00384030016033c038828b002501c61d581ed1b923b9c1ef8289061a3912009c071019e02cc1f5800b000e0ffc97680fb07a615ec0928261002609b4217814729ae0a245b6838b0dd648440ee4147a5da2db485a41258166001c20180fb07a60ffc976800b16da3e5207dc071085e004c04680b3000e0ffc00585a10b3e1f7c21381ef049214142ac821a80e3033c05983eb0016001c20191c90c1a01c43e280fa80e31f147c640138016004c0388ed908623b9a038c00b0166001c20180132122072c10783ff25da22ac092800b0166001c20180132122072c107802f07d6033c02380710e321d3400580b3000e))) (q (q (ReplayFast.packedGroup 6 0x2ce01192ed099600841b28005064a08440598129028e055c03581b909160edc07c87950e6a1d7c40481350432085c08981d703e20f949fa84770cfe1a04321865f08520b7a094c023000a0c94059821125da132c01085190a1e04a40dc83b70f2a1e6439a88090f1e07cc60f8c4d188201ac33f8681091604d4368849d108d07ce0dc83b70f2a202439a836b03e601ac09a811304160ea40a288488417120c60041f389223072094ca2b077e28b2059c00504224bb4265802104c20ffc26f93630166055c1a883e503722faca9440b384221464287820b03720edc3ca879910121e3c12692bb2a52191c61c4023800a303c310802106ca00140f98023064a04a405984bd15e60786321817b8d26217a094c0231416188401083650a2a07cc0028261016628d40dc8bd1183631140f0806b0dfe07a495d8bf10c86217c28e817b084a502461293851f05008e0108005084e001419281f300420d94002871504c2084451a81b9076e1e543af880917a2306c0948c47188a01ac9ec837906d6085c5f88be317fa0c2401141f38c4200841b280050e2a0c940f9834710be190c34184bd946a246c62241f3897a167c2d086250c3a0084002871503e6311c19e836b0ce623145fe44bd800a0c940f0447d822e11f20efcbd3186e30b456b81df187d1246323867e849b31346168c27187e48b434384ee83e700141928261188a2f4451a81e10dfe06e45f383b718561e442fd80b90eda09340f881f3276e2fc2242c809090511f63ea873725ba1204606850f158e11e60d887c888ef48bc07f848315b1109ea028c4687df0dac5fe4351959e0dfc61c4309812e02740b385b484231bfc37d8c4c84170e845188a21147228bc51d8a330a5e199437f85fb0d0e51320f0c1db04c200146228bd1146a30cc0f086ff037219941db87950f221f4c404876d27be17841e38ea526c630aa101ca2713e907866228a3518661bfc0dc811718e1077e05c81170039055e51d837f13e9051e60f837f159104fe1bc837715b104a61d581ed03e62fc2010c0050042082c010830b000a2d2c5ad84510f221db410187830f2a202437f8a07067a54a409f83ab16a61a04091867305ce1b44092826b1692153c1a2402ba7ae3ca2010c0df0056008413080050c1a0c94310910d22123d7c43d80310ae610dc90387a3238637cc8ea90c104da441a05ec0bd0426084480f40bd9e52083479d402b8056037c185802104c2001405e81f1253e4d8c4298146817b00ac059833d0756037c01091c9213e077c0f7833d07560cfc27584e703820b9c091827904ee1954424850102ce054a059c00509964bb496b402b82ae00ac002871504c24d8c2d0859f03e207b491082f503de109c00a834711d6177c31083eb00420cfc0598261251200343bb80bd0032005c0f881ed2442189430e80050e2a0afc11b936d0992042427281bd0a32156446640b38042001430680cf25da078489e9131228e434c05991388057472406f85a102ae4d8c010812906a20cf4a3f80db01c20cfc265861d0c42001438a830905ee212431688bf059600ac216430981b603842cf85a1000a1c540f783cb068e00542938099013e0c22015c30b05ee0bc442482dd07de190c015442d9e223ee41078fa2805710b433f880f0f3600ac228c6ff076110b651c80ff15ad0f966098a3915ae510c62643518042037c0ab909f000a4bb40f043018dce230a0f0c33d201a4e9a0abd1c907fe098494f80df0042427c97680050d05051e60e8c05179a306437f8ea523e20ec2094c1ed1b72083c70c4021800a051c0948b451696008450381b906460ebc3ca87910eda080c5ad86ff027e0c4c0ab81e08407001413083511685055e37f832303720ebc3ca88092a5104fe00284cb25da2d5a094c0df0c3a051c01080050e2a09841928129027e0c0410180a102720e741cb85170a724f2c32f867303b62f8c23b8c0b1452055c5634301800a1c54226811107ca181418093ab109104fe094814704c20014050813f07390fce25e839c87cb07b42748211041a36a20a3c021000a051c105ca07000a2d6c5a586ff04c22d0c19883b10f2a1e44404876d2a522d4c1058b4d27b22d1c9db835183e24a7c752936316a1082e00283e516ad07865a993b7168d051e0028325028d064610983fb25e9051e06f8129028e00840c881e125da145c1f984e683c3001496b84eb03c21c34926419184c2488406f8129085e051ca9186210042001430681e10996082c28b8519073611441a0887d013e4724949926729b20fec43c8f610ae606446f9420b8042051c06f8261244213ac0f0c00525da4b5c8e49094825318840108261000a037c09483ab03c2164c21641e1800a0984010862101be04a48e493b729b247a40ed843706a2309c3328c208253488409484910b0211e20a3c02101be051c0f0842f0b3e001438a861d04c218942d088f10b5e0eac1f58621064a11f494f9289080e003400b80bd0416145c47783f68417001438a844d04c223c41d583f309ca070428c820b11160e6c1a992670b8d11f631080050c1a47248f485730bba0c363f987a523fa4d8479341e18b3e001438a861d0042098431285a1028e23c41d580df0c4207841fb865f0ce6076c1a880e103d60c3423c41e1828e0eac2cf802104c207849db93fb10da0c320f0c005028e) (ReplayFast.packedGroup 6 0x147b380410c4a187431091290be208fc138910b0cbe041c22883290872019428989c086530ca42898b6288a33f9400182b1102644ac29b92c286533f9408084388207152426d877b01ea0444002843903b248fc79340f581ea07a408181d70d060102189ca231472281c0f490b314761924353410381ea07a45ab83290d0603d60818a43022203d44ea831306531c3492590948627040c26d8438820703d4081831313aa0ca45544313820603d40ec8d8f0081040e2a4811101ea0764020831304d211440858fa102062802228c0a108b641442e98a8080831c34020904e8627136c189437581b60c12189c0f503b20c4c07a81d92312042c67f837502e64112189c1110f6903d62a48b670ef6098c3868041209e000c5df8a19177a2e2c2c186fd06ea11440dc910b0f2a20241898b7101ea2ebc33993b7077a095c8648887047644a207ac72b056203d22c1cbbd16ce1ebc5e0912b0ba2160c894425384a651ba35ad0c5223e08ec82546ada06608f482d4557944601944d942438486155a353cf6b0987426482944c1a356197426084c30b364efa2f8d04f225208ec11f90c90be2442a318c63103dd155e2ab8f328d033c9c7af823f1ed119e642a90448ceb288c5a2806b17b519be07782848cdb4ed49b9444f889e2f922ccc599195a0dcc6834427884e09961d6826384ca098a32dc0050b55191609f8be900422f64a218ac08c5b037c03e46238902175230dc5172659141e8168507203d1816156949c8bff20bc82c45fb894641ca213c0df084d17ae13b88c50dce224c116945f088d179e32d89ca8bcb199453e45e18846024a2ecc5d9099a133c53645d999ee136c53245c189b628522ded06d093241ca2dbc103020227ea174c2e918c62b741bf8c6e84cb0014132434b85de0d2c0d745b581de09021c2c6790db90ba61748ce5070a2bf2174c37705d116666668b088b0f2f248c9441b87aa106c10a456980ea05cc6b1442780f6109c947416d884615f442186bd0bd505960b68165035d11de24084768acf1bb445f426189c61392077c0ef04c1153e11d93d685030054138422181e603bc11082808857153421544bd897a4d822a6c5bd0b81152612488e50a87150c198943e8a871f1c5c7452f870e0dec63345058b6e108c28b940e8a071b4c95444f1879a503a0a3c147180913be1d588b089d30e44384445baa1a503a15dca2d2a162d3a00ec01d05751156a75845b08a90c6e270932c803b00745f6831b1451132616f88c905b512f68eb8e84896b0dfc65044ab88761172137c26f141d0d7e13b835f09371b9c092448ba61646aa241c2ad27ad11f66ea885688f706e423d4477836211da227d45117b904fe1c0813e877316648ca41cf8dfe113a04ac5c50129073621e83b882ff073c0e6405b80b605fa047c1f1011d0e3637c838c88f71334a8f4477822e12aa214c4db11310c3ea1b830e884f05bc0b3877e884b338c3238ce485570aac1568fe8882304cc609435186a2302a192c32529e10f961f284370ec90f9688d8431223d080e002871704050f8e24984a11fc5025604a8568878720fc978432ba282128c7f7431786560c5a164c05d24460b221d0c85317310d66197832d151d0cae473832d066633fa18bcb8b177e0cc450c414b8dee052a18ad43708f50c2652a88728517443421b910884c303cc0d7424da886354210cc21f0989082e1b48cb4840709cc46841f381e208da0f4d407147250fc60941db84e609c20abc66f04e102ce5f480b317b105065158c1d183e30141958bda827f04fca118c14821b427482c820f1ee102e62138c0e8087010c08640738b420852011c6a51f1d00860ab8a28803b0cb418a8a24800b0074002802316960084503807316ba1c0c05c8aad06d20ddc5a48b450c0e4fa4a7f8193033e0d645ad81db028102e6011800500e62d7428d8b5680e70074002802316960984010836506f20dfc1b58b45155a2d240a28277078500760118005168e09845a183a71696008450381b9062e04540f492ed099607cc5ae850d0a362d54556836906ee007407f8b49168a02e49a394ff16a21cc429c93630f9e12d40398b5283e74bb4265800500462d2c18b81b900421c541bf86fb06d62ab41db8b490a1e1e541d4814516aa1f4c0398b53013a025c10f884883d3008c0028b5683c306d41db41df8c4e4b0a099cad706fe3132094c369149502ce1bf8ac0804700841b280050e2a188401192ed099602cc51481df0a1a146c6068ac7064a304c09e80ff0252301424d81330e661ceca57412989960d1c094945d10bd077e130800501662f2c514802325da189430e8021182a0c9460986f703be2b1c0d8837317ea07846029321093607a44118bed181619cc09191b1024a149c94f928900320a2a0f0c1b10dee137c9fb8c0a83bf001460992ed0996146460386470cfe203409483bf180904a626f847d181502ce01192ed09961874310802106ca001438a80b30a1a146c19281df2a46139c09481b903c201ac0f986ff25760edc24586430f2a1e6442f87350f1e1a1409a818301fe12742788ad083e70d9491783e3087214e42ed841083c30d9460e8aed03c24aea094c3650406078409441df800a1c5401083650c424bb4265851b0a1a0e84130834707fe137c42f93630c8604a40dc92bb03bd04a64fa95091471)) (q (ReplayFast.packedGroup 6 0x5b666685988127024c00186210a09040e5ac8b5d0b9e2d3a049c103012616ac002836d064a50847b3416189920b6c0b0827d06022382081c00301261c5419284070b22098c132816d239206a413485a5073207049708475017e15fc37182c90626097c32e805d0206025c454410382061564182853305b1040e16f82e90516008409f844f02050ba651682e910e10c4e049871502da09a416486df0b2216942bf8263017e000c0e0832507321384211826501160ef499d8313013a059c8c0853504521c4c2da4313a392024c192946505960b7c189810310e204fc22742c984ca000c28c844a835316441318265000a1c1c30e85a10a8247ac0cb80ab1cc6145c21e850b23260fa415f80e70776097c32e82c90ece06a21ddc00504ca467c008888087034b841344093812605b6132800307760e04310816c877747242d59321000a1c1c30e91eb0bc64e34731819704c6145c902839b11b24cb4264816107c50e060018263239209941c0800525c2036c23a86e3240a05e41cd840701ce16442d2857f099205842d143818006098c12283b32392099413487490e0e18742d0859f02f24e348c98e630a2e0e741cd840711b20afc462881f02c20c02049c0930006098c05f81c1000a099403a842309c24b8437086e30e0a47241c08175013a025c0b3932d119a0b7c2638315046a460407782828703024c00180050b56472497086e30dbe1b84211826500ea112c1c48407070216442a4831d0b4a519c2bf933b05be0b64263803f0ced0e0600182650126112c13180050b56472428292e10e0a138421184070b2216941cc857f0a4e518416f838128c20e24045824f046a0f7414193b7069d0e06228863d02b60e041dd444b8006098c05f81c1000a4b8438286e109c201d404c809f0a164cb4073844b023a123c10c40938006024c03b82688127024c00184bb8a2e02aa049c83104ca039c132809310ba124c3a7409380060994249826904c61c1c30e84bb022215240558e630a1613a40498b6103b913a6274815b0c7a51f41bd840c89d31a048cf824f0022130c11b8b6e8977099432484938afe194c270862f0c610f8e413825e8653080413141858b222272001c18503b2000a0c2c621000501063108268800701042d5818500060104002836d064a3d9a020d1c900820614001828907d60c9482785a727ad0a3e96282628193117406492888487027c41a418580061a0a07ac54b0429031e9e182408127090c84a4003812616ac07a80930b560a3c04980c700820c5c00140d58c160612001c4230006413c89485f101aa0e6411f933b0a9613a48854093a392024c14080c70c420c5c06a41dd8652077411f823b21a50ca63569078830b032c12f409384c6180c0c28005018e000c02082892a46124c137831d06520e7c9db83e32932164412f80931139124e31085a709250ca6137831d073e1a541f1832889273d9c827909526320fec88e43e3a76e06948fd8671060d06162cf85a10c3a18940208289018e061400287170006101c131831d276e17ac8fd825f2436464c1f48e6302de059c38943b9a56208520c2cf67209e425401783eb0c4244a488e81852995031e8e480c68353187431280050e2e08dc25d81a885a7001438b85630cd6231411a40c7818e2db2140c24f04c5031e06386250502099430e857f000a1c5ca3182bf068e07bc33982d30cba101a169c0c704ca001438b94630c3a1894140857f057e0d1c0f786730c4e1dec310804123d2098c18e83b9014e124c16983e2877319cc0458251080e0f8c1dc849687c7101c25d83e28c7b040c90b823b0f690a06a3180c70c3a1894132863d008216842cf8b6d048214dc30e862504ca001438b831d0ece46ac3398281091d1a669db831c8c7b099406380050e2e0104312861d28c62db42d0859f0d32055c10a863d04830b6c12082d88d33031c30e862504ca01042b186bd04e20fdc34c85230da605e416f46d3a47a274235ed46316da101c25d89d08d2300449c5424b801a092a181c893060519de18e826904c6080417c80e110890a3e14791ca8c9708f411f902a8c93472416f4583893e12847f445139506174454344c784c609a406d825e892707fc10787a088d70994073d41d235a03a4073884918d9114646f9050872b4ef4670424182e600fc46c810901b60384193412d80ca06dc23540c78b56031c07ac5810525031e063831b018e15fc2d285910b1e13841328b6d27d61a4435d854a818f07643bd80c715462a940968aa70ba203d433b8f99042641f2096c0c703b2138402083171546274407a85d3150204b416d85110c7d04b6288923c818f07640638d8f0482174407a812d093e3e62120c4db1b25031e12084e10b56031c2034259a77e131a063c04105be00fc02082df05b203ac6a680c6848307642118041072a0e4418b82410206096411d933b242d0906132826901c2036c03840c780820b645b683db2356031c120826286534cec12f41d9a3961644095c4070b55040e095920281eb127c896404181ea001402081e902063d9c0ec8a3500ca26f20ecc04116ad040e34180418a92076408180f51486001402086250c3a1884894823f2216041c22841d98a920ca408181110ef6290c0ec8a430c96124c82992fb20990ca60818aa4855b0ab488441038a92040c001811101ea) (q (ReplayFast.packedGroup 6 0x2674325866d8a2e2b2a335cad713ea2b4c37192e129fe137c2868ac127ea2b3c3e58ad08c9727d456983c1159a2b5c2828ad5158e17f605a81b708c64a44a604505800a02ac569850b15a2145c4fa8ad709b62b643238687158e2b64002899d036e180c2fe86e9066231840a5866706ca0dac0598ac3158a09dc9b243c18c922b4c4fa860115aa2b3c2fa8ad70dfa199426a864b133a030455683332a5214141e0880d078e1f5422c92dd087a12045658ad10b9e143456c464b8dfa39f4556464987a61b8c37684df2791191656a80051339039e0ba80e6846708cc1384253a4e6094a31ec27105e21eb214bc2c5052d185617a8204872b0e542eb8614820719b4081429da53e0a72318c0a101cd08ce2e182328c5f04cc68383871611187ea748f188c2b174c6824513800a226c00285128c1350ac60844b38966227a302cc55182917fe27092c28bf31b4433d43e985ce4b8c1f445f18d7e1c222f3c52b1f7a0834a7244e389c646e22eed40b26ea2fa22a8d0e1047641ca0d6c5510359175612b88a08b83118c682440da90a2ce209fc3f11ff102ce09f80b284ff09fc1cf40b3881a02ca2dac4c90739168e12283b2826704cc1be837b1681165e13288ba86cf30943ec8c42831f063c1b381b713951536312854c8a5f30a45658c070baa308a1b3c18f14d1062e1b3837d16fd03460c580d0881b14bc20645878c06165a249c00b2616124a2a1c1bb25ce034223dc81f080d06a60d480650969107e20f92f4881727542a143d7866211ea12ec5bf04b90f2e0ea884a81c70eac0714131863e04c2180c1bd07950abe3768300818b0f5c062425384a609c2155c379221d0aa620594be850f3a7c055921d050d0a8e2c380d4854318fc244848f05ce0954078425d84ba34ca14fc2ab053e0a841548fa285430a8c1508fb0855719e41559053055e3e82156c2ad10160a8c1539058855b202c156904a853f0a9414f82a71fed16667b584991ec914d629a8bb1099e287229ac4cd0b8112d64e6899f13920da44d443d587aa182422b443b88761d6a256c4d50cca045c98684ac818b031422e4219a35a4cdc10c449b832e178a1f0c5151b5d0d7613b849b06b90a7617383e0852b0a547f79141053a43c21b9c48907490d5e24f8972852f0adc1ee4035806200d4785416b82d6092a14ac2951fa60abc87f4295852a0a5c80541a185de0bc41ab81a1035d082e3c3820b096a0d041b987868983130438840c5818a1ac2299cf8f041e42ba284c66718c105ae0b587d68a0b1bf49be88ca89d3331c67f8369167513662fc833c89af152c8e54357835e0d5c33744d38c2a22e2105c20b19ad0a46449829089730cf424bd1ab16d90a0e269833c8443088414143598bfe181483982af1f510c361ac8ced06660c320b8c1710bb9124e00a85088817102ca5e8afc817302e42498d01070e2c12249c37d06f62cf2228c0af0d8d113e2c89268889708ec7e443b98a420ee220fc3ed07f63caa1f1c65518d903961f180e513f10f8e1bd887e8733301c5168acb185251646134147909e051a0b0cb8317262e8c50884df08f62e72001c6210005050626c84d71509020e7f784371fe9000e8e48141085e001405580830006152418e83ab0a364e340ba849305bd050604180030126537c2a4831d07564edc1b084e70a3250748e4861d02c1020e8e48141000a3a7c05580030e0e1874287851b02ea020c18982370a5505060a08263087a464a0a0d1c9000614641f1810b0106001473180932446132c383861d03be0e6428b839d028221f443d9395047e19120a0cc6b0282443c829823f22590e66001809309be146408580830e0e142c1cc852a87c70994001851901ce1874383850b0a2e0c4c16d863f0a55058626f85a10b3e1c1c28b831302c20b7a16bc3ed1e250b4e912852a8593311c6808367199103961be8a04800f039400342bfa26a10d489f427d87da3e02120c5b30775031e98188e92675000e06384eb0005080e3f68b9882e347141e2415790821f72063c0c701261a6427240d985922e7a063d1c901260ffc2d0859f000a1c5c13e80c7068e1884063861d0126139431280050e2e09940ab81ef09721d049db86c302e203643a4820281b3098c1328251045a06bc0b280d904820e5a063c09309ca0994312861d057e098c13286210c4a1874063825f034a1abc002938d087a05e416940c784ca48140bc80c682c3001438b841f240a10f41cd816111890b4e002871704060054291427d8126139431085a10b3e18941f583e3000a1c5c30693b705a60b5c35083470d8e09f43218b5b16964ad44d542d7a76e0b4c13286210c4a187430682bf05ae113c42d42d784ca0afc13180050e2e0b7c16c80eb0a6e0a1c10a869b045a4b3422542d384c6099431080930c4a1874002871702b6022c12882d3042a08b42e181ef097212c424b84510d8e077c16b80111d3e14748cf44518ca614aa13ed1e929b210dc13e444b84ca1834329844b16ae113e8f494d9086e09f4a0586a68897194c07382de82b71144325815a87c7132c04943bb8aea476c0f342b19ed60ac478743998c721222189c62726590c361ac8a62860b452424c914285d3179c66f4259a01a0962164c61f135d0a2e00287170752231437382030a6e0d7213ed1e90a8a15cc18641a98f0a236c537836914b9) (ReplayFast.packedGroup 6 0x12147d8434186820ffc1e74341a0163ff41a084271e3e021480b8437087e15cc1129447047612047e6841d0fd23f0a242d447044b083c10982248893021480b8437087e109c78f804923923ec40048403044b3f0c1128fe887c30fc4641871b23f90f3e1a185aa810b1614213900b087e3ec478f84491fd2084c04283cf26321b1414f43cf868610bc21885ef20060f840554085a0163c7c1e780cf01090f3e0678fb108923fa478f900b087e0d0c04983ff1ffa01241e784028893112478f40858686021427844498686402c21f857b044a3f0c22d8047041e10bc2249382890308ec2428fcc8687402c1a084271e3e00c43109017087e481c3d38755086e15cc1a181e308ba12021a1c4271e3e0d0c7f4821306810d0e2138f1f044a3f0c1078341a3923ec2112c4271e3e098c12782251f9a1834310900b202e16cc8e48fb1005e11741e44225844a0d042138f1f1c0a093c12b8fcd094a00ec1a18ff708ce405ca9d8fb1005e127480544678b262062112c2252332405a112c2630b92109c78f8245049e3f342d991c91f6200bc41c823b044a1eac3a5846703cd127611d85b30bbe38141a0826304ae0954252803b068610dc24e44a585da317c9a280190db61894925449d8aea38147fb8165072e0e6c14486a124ee079a24dc54d08451216017828104c63f0c122820f19061d5c3a5846703c9120678f8fc30006083c23bd31908cf0a2419f445d84760a047e6443f87f6066e2138f1e810b0fec21f9003085e16147d8936100121e7c7e192830ada3f347fe80850335116628d80aa88af10dc805441d9fd200dc2bd83c50f3e1d5c0eb820d288e4c64442823b05120a7c14682e11f9a235401d43cf885e10c48e69002833746443d48049088a066c1e740ed81da48aa209c26904c6180c12f440f89da18fa204c25104c50bae61289bd08ca30aa12ec45704ba11620a4c0db10920524175412d8a6e04b20e2c263038a08ac13b86ed0dd250ea0c5c18b26f1100e10988c687d31b9c370808f0c290f7e37f832f1bc90f66332847687a71b0498f92fe86eb0b7c98d82d8856b0fd4174832f01b1071600f800f0456030a083c2b502210206176833c8077020406791c92086071484690ff084e3d741fd857b008e083c01d8eef07bd02060e2908d084e3d748e49043041e00ec87f8e9907f6020498c94470512041c87a823f0082441203cc0df080601e2040d0ff0862073487c403b9fb200ec7ae80df09424684881403b86ea43e40e2908d008e4724821820f1fb243fc1fd8081007610dc27b8daf22090dd60e2908d008e4724821820f1fb243fc1fd8431007715ec01d8101263101f6201807c80a3014495941c5838a48cc7ae41c584c6093c85f91c92086164c40c910504760dd42d583eb07a643fc14481c486eb098c2c98819220a4724821802f049e42fc2d9823b0c1a0f2487f410782e60dd408343d3867e152487743c98ae610dc1fd817087831f8441343a78afe03d4996438d893a3e3a1b9c6e10ff103d635d86b30c4e03d2110d3eb06e5068678c94e5041e3ef20ccc067135904d625981ae825b068411041198c920e32071c13d24a103460ba8070800327d456980d1133a2ab40328ac7065a06e40008acf022e038c09a87350f2a0edc37f8ad681c700042678ace81a32b1c0008acf000a2b543808aad065a22e43ca88092a522b5a000cad701a22b54383800081a3038c563400181a22b2426f92e1133a06dc000838d159a178c563819503321bfc19883b70f2a202409684651596142c08c865f098a1a4411b412d816a14b45564119958e0cc409640e380020344564838d159a137c071811915950e3626f83d3081e126c22e4119866206e408c85fd15b211d44ce40e381c62b0c3338ac7066222e43ca8809025b145c4488ad881c72b1c19888b90f261fd43cc87bd0f1e1e543e681b901a22b2426f93ed2a02048c8d583c707b20f6c566847f267e267497081c10dbe1c1456c81191596142c568863f09b61294279920907d22b04562813901c504662fb84630e3d035e7c784a31e2d034626e80d7158e1bfc19880d102322b62068c0d115aa11b433640d183720edc3cc872d0f2a1cd4002899d00ce034493c4119958e1bfc0dc8331076e12143ca40d78232035c4ce411989ba001456a8ac70662134a06bcac7016f06dc03384dd0dfe0cc4a9580d6800317d40968ac915ae000405b8ad5000a1804301899d159a2afc05a89f500ce06dc52b87290e4a1cd43e9876d08124f844088ac3159e07c49db830b083a2b1a05bcad7000217d44fa8ac703720cc408c400195ae04b456486f30dc617d443a800107822b4c56686010c162b5455f847308da1bf41d3899d15960704970851709ce142c2658ad915a2191c3438e93071a198c33386610b961734561874302461edc9a4813907922034402878f0eda49ec7218413016e49ba1e4cad7025a2b4c3718ac907822b343008ad508da2b2c239899d0a2e2b6432392e1099612044fa43c188d2119c3224187816a295c1e48724825b1b8c2fa89f515a60f04566853115ae141456a86fd09b6192c56c8647025a267497084df159e061c568850b1596118c2e786130ff62024240c7bb1559061e332868709024b743e887d30fb61f9c0c39208825b27d456983c1159a2b5c2828ad5025a2ab2325cad30cd6))))) (q (q (q (ReplayFast.packedGroup 6 0xc7c0908b1d1196203c3cd88b915f9048658f81210dfe2bf2090cb1f000a04844d140b5963610ec4d18119162e02d457e8b1f13f60cc437f8543087627ec4d18065156110ee58d89fb000a2c7426f8475164210ec57e418788d2061a21dc1b9163e0cc4a5a87951012191c26d87bb1561014e37c8053101212cc33d881d0dae528a029c6f90ff6206c029433393f60ccc558403d807a024a047c08f273910ae5c28bab14260f5c5d3441d9f5a128c83d4141828251e2206c271002a10aa152c2a508750bf6045928e85f7103458d421b85720cfa0ffc1ff043508be128822e83ab15fc0ea42878996125a139c0190a59075631a81d504d209cc38186b302de4d5c32c8271050e0bf413c82fb0b6e1414001804d007200a2143c16f02ce1474381841d000600e49bb82868c27001438b82728c17037c04946058a3a474a2ffc5bb067904b609683848bfb15fc27882148bf300e403c41e3805e083c0f143b9809e01341dc413589f604d22fbd523264201d4996857f2586186407a45f585fe0bdc00145ef825e036c04e8097063a08a42db45eb83be0c422eac1bb2a1d17361ff8083080a000a2e4c6f918f510762a5854c8537137c97041df8bfe1c0c0ef42998692172201dc8ad0536021414c803a85370a6c3a241b3800206d40d989b684cb099420e41d384ca074a24dc2650935034613280d081eb099407a43a784ca0e9a2e5c2650c610f0613283c084a7099412945c984ca18f2096c26502590d2e132834a80e3099403845bb84ca17520b5c26502d50c4e13283128b6f099443144bf84ca12fa2cdc2650cdd061613281848857099421540ef84ca03ba0a1c26502851616132889e82cb09940b241f384ca07ca1c1c2650705158613286b68aa309943a8454f84ca20822a6c2651149152e13287e08a6f0994424453584ca1ce2298c2650efd0476132811c819b0994066423784ca08da296c2650db5148613286ee8a270994346450584ca1952279c2650c7113c61328626898309949a444a984ca152a0f7c26503dd11de132853681e30994078446184ca12a21fbc26507ed0c9e132832684e3099413841af84ca06ba09ac2650269116e413800288a34c84996443b854e02121b8c371000204a60948604885b1b9c40a41bd8c0614842d0859f111e06f220dc461000a19a2201c1b124d50ff60da8a6087a3193c328821485bb055407f85b7148109b620d843a84cf127c250808484bb472416e40c9a58a09b412e40838c024b14064407d81063c4491980831e2200f47dc807d1fd6162c02583fd1f46099c3cf87a907a2129c7f78f051fda100c0418da31e21100e7f988071fe201047fa8fef086e123420193d70e9e0a2497d440380823fd411d84511f8d099e01b804104ce3fd203ec0831e22100c03e43fd81063c441f5862c84cf481c7f7408381061302119c0610125020e041840304d1020e0418ff307fa075c018806100823fd42b9860d0c3a18947f78093086e481c3d191c309ae3f1c119842d08ed020e0eb803100c201047fa857301063fbc1fd92070f46470c133860d0c3a189422d8213085a3f6c1198fc709af08ec6f9423384ca2d84127801707d208ca22dc6250c3a020c0208ff52632511c144823b1f8e022c0ef8085035621dc0bd886a83bf09940ef43e18a72031a133c0411fea020c7f783fb0062481c3cf87ab08b6511c11d8fc70ae6100c133918d048a3ee41f08feb09a70ffc2d5445b83ae018420180411fea10b41338245049e16ac7e3842307fe08ec40192c526fe3fb2041c0410105100e0208ff5001210dc7f74009819e196c06f8f1107d647247d180091f7200140208ff50b26116c1ff8feb0092100c7ed83bd0102479c7e383850a9d116e2c9800523ce1d3a020c04108830014220845a898347247d144b386ce1aa20f0c70103c108f611e823f04723f2a11ecfaf047a3e72035c9cf00d201ac4cc44a5800a286a24ec4371ee112167ba8f970d4a3e52240c54707490b5e0da8bd4827f0b5c1fd813e85af0b5c78b445d87a2115e2538ea688a3486c13683dd112d112e1fd91fc889311142d88560887f189427041c7838e41c21a0d00908963ea2016c3411f5200b4797441d812e058c114884887c704f4a5743ab875619cc1fb43678d9217e2175c367000a0baa165c42f0a26001496940e784ca039a062c5731241006e00d80c483db0994165405580aa1b620edc0050e2e07c40f6870303b50ee60b482650fad0ea630185ea864314d419041578752055a150c3ab054108666b18218875b166c26041718ae605c20dec0750771050e0de8142818b0034062422b84ca0f8a0ecc5910edd039603a84508043039401041d381a253920a4c26901be05240ec414f817a423a0a4c72f029e098c1d6869302921c1426b414984c608ac06f83ad0b76074c2be940f0b4a027c0a441d38b76074c272821f013e503a1e7c55122d90d0e50a8a17143e27cc3118a0c868300bc0198f16844b34bc37f8cd28337066c38086fb1aa5066e67086f919c902168e48fb10336405404290170686109c78f83fd044a0d04a23845d1f8609a406780088683021422b9016833710748058085202e10fc0cd92070f3e1ea41a09003068647247d8823b1f9a0f3c1ff8ffd1e0a11247e180cf2319066e018819a883b021480b900b086e10fc2138f1f2392) (ReplayFast.packedGroup 6 0x159208dc11b00cd014e0cc8053145906660db8a870c8e2a12029ca85036e2a1c0cc8a830ba22984a6f837d00a506de5168199150629843808a810a36019c1bd850d0c8229fa08dc10b023505ee643800503aa05ea0ccca81142200144cc8a6103762a14a6f86ff036e29fc0cc8a2d038e132c26f85e507bd071e38391eb044e019a0ccca6129be06dc002899903762a145ea819904c506de002899903762a145ea87930fea1e544048a2d0a1e019c1bd850d150e07f4323836683331e6439687950ebe2844002899914e201ac31d821714f607c4151404980924baa0c3c01f0116030a0c0c1c703f208fc3dc41778af215d48b641718b9e172205ec03905fa4c441dc80bc82d746ac23d40738b3e01ca0b4c5830079058e30e85fc82370b7403e4105800a0ad495d83f4814f00143a4402b8c423da400280031ec604147a384370c3a183434891c91e4e029c01b8241051200ac8ba82b0820b398c5b04017802e00343f180df27421182076cc11000a26da075c25d067d02f603a92410116058c0b483cb00521b94128832680af38f42ae8177189e015c0b54033895e0ffc627801926424892015c2890bd5001e0eb80bd0426001c015828d00663d5a015c4671eee075c08d82850c1a00aa003c21303ae02f41858f79054e119c10e859300aa075c7bb80eb0c1a0014015847d000d00ae7b88437006e075c015824110a6183c7a440eb9eee08740eb80eb07d6046c24e802a81d7075c1e6810501d61e7400340eb9eee3de40eb80ed05b203ac24c8f73048e1d2c8c882e5091e3dbc2768435082a1e747a440ed9ef212640768f72806715fc31a865908ce0b0403e80330512164c2bf80750c6a08542d78f7723ce18347b884370776046e140800682270354a3840c589d6518c01e40798216009a02cc10b0d9607a4013403d84663d9c06f82690c3a189430682331ece00f4827803700b244a42b985a701be447401c807922260fb490387a32386135c864808b26ee0bf40648519018a08fc88587e30aa1031690387a3238618341198f6701be1c5c3868171018a306c2d791190b3e4cec92184870c6e231202cc23303023d9a01dc0e700b2177c0d281950b26074408d92890412180c09182ff0076160431281ef0a9e02bc189852a8077164c0cc81770996016408d820905f2048c2ef800501ce00ec0ce811316c2188404182d324d20b6c171836d144626cc5f08bdb17be06dc0c342e382b605e41f942d38b26016408d820905fe07bc3128123032a177c944860301ce009c0d281d10b420d1c2a783130b29066608d80050bbe06540ce85310125046e2c980e700b2177c10491e709c2048c08d82d282ef0ffc25b403b8b26016410482f925120a242ef82570bd605dc088803a82ef0a2402c928904ae17ac2c9820905f2177c8c4810b02ee439a01ac037006901ae4e7806b0332284213ec27d292908ee04b822902c908e627a84e4825b0a24096829e845f3e1c2228f8083c708ec120418d8c5e10420c5c85d26d105261ea89370b4900c60c58b7726f1009e7f091c91f42078c7f381811e1e0634306802700623f6c11c81491f89078e21b822f1e1e0fec0c6860d03c647247d041e38ae63c3c8fe87a70eaa00c47ed823f0906078c0428fb7050b15fc925422f831a18340ac418d850a06347f391c9004d06360c68fc5050a10dc8e48fa1006e08bc78783fb0792511c2d7820f0f3a3eda117c18d1f8a47247d08037086e0a1401c80791fba0fb417193d70f460a2411791c30a8a1a841884285831a3f1404582851fce47247d0823f1fb600c4787803901be1f8c9d08534850b06040c68fc52506000c0a4418da3923e840c6823b04723f9c7ed818100623c3a0c6d1c91f4200dc0138fe7086e16cc1208171050a0632013cfa103023c3c1fd8027288e083c2338fb6804f10bc2188fdf0b723234013852a850b0fac1f6844f1fb900c61d383151f8a0dd40eb80310d8a3f9c171823b0f4e1d54123828503190c561a2837503ae00c41408fb7041e0e9c18a8fe70afa2fec217872f26320d2401d43a787f63f8218ac1d705c61e9c3aa828506290d162bd803100c2183431080031fce3f841fd9207086e1e8c8e184d706890dd601880610666183400286210006189430e87171fce164c7f085fd07f610dc2d7817104760d161408fc4866715fc270942f084610641d3432983de138218acfa10c2e4c6411d822f1f890b8e2b983c5050b10dc7f0418d9f4208ec0428579007614ac0c682e31fbd0636326852b081e0632117c29f00760a241a4933b011623542b1822f050a4eac2cd8011023614dc3ae42b1862a0a9415843159e4e4d4c785427d87f609f2186c837143e0cc45c84183861a10aa092c30b0c4a152430e8121062605e48e48374822f045c9f741218a360c5a05bc167013a025c1148536816b003400b83290629019e58f80b5016e00144d189fb036e019c58c84d51562019494387350f2a2f5457e40b780ce2c6458f84cd163a02d458f806716321994465880f0f362bf405a88b913f502d61998b1e80cf2c6c58f8afd0dfe04845728673024602d458689fb09ba06e419883b70f2a1e4439a875f0f0610ec00287071346019c05b927908d2060c58b860104e21a14558821703e20b9c092826b15de0aa41a2443b816a16aa090c0b513f62c7c3338b0d09ba)) (q (ReplayFast.packedGroup 6 0xcf417391fb022a104c40f800d233d05be3558b6c82834b5403a81050236033496a807501ba0f4428b859127e22db208dc0cd25860c443198517050e0cea066d2d500b6014c03384db01fe338c066811b06ee10e2066cce300ce0b3403e837b184d002e2bf85a9001618b42bf85a90b2203741cf80cd239216342c792d502de05cc0a0851728c505cea91804103ba14e42d5416f982e145c60d40cd80b616ac21780050155016e19f82c700b617da054c3ab0915016e06e857f00b60564149405b8b3e00140d582c700ea010406e857f02c6158c0d6851507ee02a43c48e9f02ce05bc3b183ad080e07548fb805b02e616dc12880cc83ab0a8c13141ad8afe167c16380752662058a0d5c2c700ea1474082c57f00164ccc0b185a481bb0ccc0d5859f02261c5c06e856302c503760828da301ba15fc32985170502000c1428282820b06ac08981ad23ce0c6c2c78104835b06ac30e86250626044c38b859f02c6188434785c7087a03720d5c2ab08a1041638b8269068e07ba06ec0dd0b56037493481ad0b26041415c84d8820b03749348593056103761ff828f020a0ccc0d5857f01ba044c1e980ab0d661aec254871703aa05d48e4861d02c6077c2e394c905020a0a082d1f7020a044c05541058666167c08987170a2a04120d5c1130e2e0ccc2cf8459020905ee33f92bb101a296453386d514c9038e03c867f2576203455787d50f1e038a093c1271f19044e0028332820b4ccc0b140f5a7ae4c6411f810c8057024c19980f50c3a189427880051ec6132c3218313055600ac2e68417031e041417440f58666187401586250a3a0c4a028c11301ea00141f580510156145c21e856d055d044e07a859300aa16dc07dc125007503d60bd83eb0356187431080052a460cfc07a933b022603ec15ac51b097503ee07d833c81eb0e4407a41ab856205ee30e82b5035618841f58003073e16440bd8373067a029c339876e82f705ec089c591000a098c0898412856b06ac1f59523000a1c5c0b18591073d06ae1f58005235e06aa158cda300050abe275839e827f128c09f42ab8d8617da14ac0ff00f90a461338d64851b09c42ff83e8821705d408541638c4a058a145c513241a007c939841281e7067c0c9832701e609720edc57f03b6492a142c3330afe4d5c00140398b6e4a3a00bc039002e1ec213fc4f903dd05ce157856711c1052e8f28798820309a45c684a5177a01e422a82850a362f140a58b69067e0c44080802702e64dea0a5c28b16e62ef4142851b178a115425281b902962deca1c869d0a322edc13f8ba082972ef403c82850a362f1432384a508aa06e4344836b02950a2e5de8079050a146c5e28647094a136c22a81b90a110a16252807909b61bfc22a8ab928ae2d6213fc5ed16b103763ac80dd0a3d09b613b825c84b72f6421c89b30bba4ad20eed33b03b9091e1ab830484833c2c2518f3684670014535846314c50586a6f816081670dc41c580b2829b2db401e4063946e018c61a8c4907ae304208ac26d0955018e51b8c43182206e4031851b189604541b2837906d62f945ff8c490662136c3238c610cce2fcc13b88e3077a249a08ac0630a36312c37d81b9076a1e544048c490662136c24840638002018c6258c110c124a143cc873f24c60002031cc49000203fc26d806317e60c7c11987350f2a0b5c608406398861c14624811500c62f94000814d18225294214414d8d264fa49f3860704e2053412d4233863e100a08ac0010ce62fcc6248115063e304416b87950e6a11e2031cc430002304419180630a1a30f2113d17d05020fcc1cb826906a618942dd8336842b0afc21b8431227507fe55a83d7155d038e5068b8901c62e1a08bc6cd04c5038e07186d1022d07f6045825281cb05e40724107852a041c1ac41f988460a420e3c1ff041e4c62061c603018502d605a830e83571814947417b8e060f8207ac17b000a02ac29c85db0d26217c38180050e2e10f425480f504c608b41454117899e045a0ccc6df085904a61b78128830f037c8d4400f801e061a0bdc39302f505560d883fc8037006400d4137899612e206ec0dd092503d62bf80f481fb0fac13f4079977e01e45d1815501fa09a203ccb8f03322f1c0fc8b8f02aa066450e81b917862f1c03c813683332e3c5df851b1576071c5c78bbf0a362aec0da815517861c041da87990e7e2efc28d8abb143a143407f8935177104de2e7850329d901e60aa8bc3177e01e45cd847308da26c45d180fd8a2e02840db407981fa066455d8a1d01fe04dc03c419986ca2e3c0aa8bc30e022efc28d8a1d178e06e41da87930fea06641c78b5b092a2df20ccca1d0872152419f810124b6009a07ecb8f177e04dc21c80fd0a36152419f8bc7062206ac15540fd88722e3c55d8377021603f403e413782aa2f0c5df8199036e07f45d1847108c626c45d5813708e907f628b8bbe83332efc0cc8519174506665c78bbf143a06e428d8199178d05565df81551576146c5e3851917462e3c00289b1037606665ad85d706fa4a9c2878bb880f3152419f807882ab055400280ab03322efa0fcc37d16b5071e1bd8b5a833306642858bb88333066428b8bc683332aec50e8199171d06de5e38b8f15764a143cc873f143a2f1c5c78abb06fe498a0ccc13d033103f650e80fd15750666942837f257a) (ReplayFast.packedGroup 6 0x1de48e4802d0c4a18740268621000a102414081730aee008c1f58065078a10bc9c64065a392005c3bc93f3005a1e9c3aa804b03ca0504030c4a30a65012e839803189463ea2017d07122da2fdc0c44023802e01343bc82910c3a005c0028625081205cc14084d8802f008c00e91c90c420014026861d0c4a005c0c082ad005e018405e82fd05be04ac5b3402f805e000a00bc017005f007491991c90c420a0404986b501ba00ba011c01d2392188402680230d6a00be1e7812508d607e2011c0230502005e00b80028047188400e91c903020014011811b0006045411f8b61209604947314023803a47240268621030202f46d18290803b0074002804d056a014438180050c42303c5ab89bd005e306c2cf85a110ee31140728365065e52340a58000803b098c8e4802303d20c2c0268125003a11ac26440238c4a0134301860d00622d2c0768c0f0096008c032812a8047188460a836516961834076800500ca46a4011404b96961834076804d0c060014025800123ca1d8403280d3042e1c9c0f8873b001e057c94780e280cb01945144031800a00c40348b57137a311c37d80a500ca28d2034c04d000a012c055800103660ebc3cc873f23ca057409e850b1375012e0028519271a3af419540318c4a001438b836500962d5c0c580310a3205145a781bd077e2d32025c365000a1c5c10880910162012c05c800106e20dfc34d8697137e01cc0348c1e81730184312804d2392180c00287170a32143c8f58e9f1d7a059c11b84cb06da0d6412d859f037a0684460816f04b9012e002804b01710246108862106ca18940268603000a04cc0958c470122008c2fc92c48267000409982d706fe1e6449d89be8257001428c81750a1e47ac74f82371b463e241c68f16816307bc1b28625000a018405889bd137e0dfc1b58001136a04ac966822d0b5902c603086250baa01a403280b101720084095c0050a3216dc8f58e9f0f1217d444440b986ca189400287170172075460d81670379029660789bd034e0ec2048cc0f137a17a4615405da8f6128c8b0404b80d226f2024c3f1009100f626d803c806713940a6401f8946126480240198ac205942914011884e00cc85b8011003e488441382570032012c37086e70bfd012e2c983a504b2012c21f9224803f0bd4806848103de04aa008c2131e36010437583a500ba167494f91f90cba21949ce8091040e015409f80050c4a07bc27c82370022058c3a7823f00b5004600f8011000a4db40b280a4827f16749ce865d253e0e9402a813f09c20cfc9b685f10a7e06bc27d82a0827f167402a8207273a0174432865d074a09c427c833f26da15840b283810a45012e1d284f304e213e411040338392083c0f8804b07d600cc3168f1a8067368c0d08033027e09f2025c21b0392010401b820f03e2089c0ac8da30b56068427083ff009505660ac8f1a844f083c30e8625044e109c78d4227808200dc10781f11b46068427980330097089c2518f1d1e2610dc903858b009612f43cf84450f52117478a4227806e3e047cc858b009610dc90384bd0f3e08bc3d4845c8437072410782911b46035a0e4c1f129ca084c6d1824103920fac10d85fb0281086e6d180350082089c903879f0f5200cc10d42279f5e128c83e421b8436089c25194e71f49089e8328f0520d5086e113821b20c9089e2518fa5043713dc2c58e41094e12242a38637065107261098da304820104a728035039241f4019939720ca4c8483992070b161e7c3d48f051c82115c83541c98426368c01a8241008e01042bb94e50392128c7d780330b563e9410d9321083e3ea42c580f7240e3e7c3cf86290f52112472084571f4d086e30e8625097e08dc258827e8427099c20e420d841a3d0a0fcc4a30681064603081912221078e211935c83bf0bbc2db41dba94e18420eac2c906fa0fba0ddd30104b906b61c8833e826b04d424741ab809a15da0d1c239067902f606f80bc82f70104aa5818080473e340118f7082e711dc159834905160a620b7c2ed04e618aa0b1c165044d0416026810482833c5c7d4820f1f7504de13b833c823715c48844115916e447a082d0731f1e084c89040e389463e3a066c00500c62cfc1bd8d0481530b2c029409184ce1eca03dd0930985016e2ab8b44809f1714223404d8666002c06e80398126001403d9229009e013401c402f837626f2005c02f00164b5403a805b012200142cf81630ac6186c055409181ba00bc96a80750afe138419f833d057207e40ca8090805f4724017857f000a50bc21184e12496086c96a8075067a07e40ce8005098e068c99d402f8afe0374185804100b64b5400580cd067e0ae4134859f00ea058c08d842f0c1a0a24213833d04c602a440b80e3228e416c7ba802f03c6434c127811481c74f2c32194770a22038c274867f257605ec40689cb19e61cdc0329286819b04142bf935701ba0cfc19e864f019a04dc80682e70ce621840ed413796da143424440cd820a037409b80cd085e11d408dc05b0155041696a807502090336066857f0282164c925833d05ea046c30192d500ea15fc0b78287261602bc0f7416f8a2e1c1c189411b82360cf415c80cd25aa01d406e843316da145c082414182360ae406681412666145c0b74115884e158c2ad82b900164b5403a805b01ba15fc002840704c6))) (q (q (ReplayFast.packedGroup 6 0x33e426a80ff28a9002653781b11a0e009402891c900820c2c217850b19f6305407f84db027a52bc2e5873d00121cd4098836f047a00bc6478cf90502238a025c0510e02012c02b850b15420084320405780a2012c38080250a4e531402c8a5c80a30cfc012404b804a012c02883690a4e015c02cc13707b9015e00e82a902da118c65e811907ae330a028c025036a0c2c932948e80970094185850b03c21e6439f926306f60f8c620404783ea395a012c02501ce038406d80df0126037400284e1008d012699d85bf018d00960128316807b018c066838706fa2c1a018c4cb003a001417d8cfd049a1b3a012d1c90cb6036c0188005088200f428b80990142172c026802500b20ef42a4839d02b5009604f8517006207440e082db05be03bc01480250a9500f602680df0126001426f80db038200f42708584807b037c04984df07fe00740028263258a0124a6f845508c6060a018c03d0096070401883eb01b611040d5805700ba0134028405d81b615a40364057a76e161424685630aaa15ac181405181be033c0e98f191f7a0a94a6b404b806200f49db80df0096047c39080fd04dd012e9db830709ce01fa01ec31d0063013401880db007900c601880a1009a196c0e084df01b6142c03885210a5500f60e080d102d100c632d8441009a0fac0188005084600f41f28c8d0093039c295404782d214ac07881348087007406f80cf03a6235c30f403d80f2014c0b0803c806300c40bc81c1000a182c27085ab09be036c2c2804d08d6179a018c04d006217bc124831d05be0d84a0e403181be053c00285ab088247a4026860b0aee0ffc26f83eb09c200c40e08043047e036c2c281d28087007421b86a501be120c793901d208e112c16a879f0b6616c43d4902b20923a142218094806f007400285c119c900c602680311ed6083479b4031a13201ea003c031000e3ca402681bb022100c60038f290086013410e400780823dc47bb8437000e3d7c0058f7909460192003c031000e0a9c98c849f0932128c4298f751ee6015c03e4031809a3de200fc031003e001400b80ab0a2210f428b805104c6464c41e934f16264d541bd813d044a088a018c005003e02ac28885170d22398c2d0818700620ffc01b833d08b500de2728703000a1c5c27a81230756098411b858711a500c600f8187000a1c5c1a380ab087a398c049833d04c607bc8c9867308f5007e0bc86210a2a146c28e8263009a21dc00f9523239e464a017c4cf23c500768e4801d0092002c83980e70061007600280b1012200dc01785d30092037c0708041001605dc067801d0a0a02342ef9091104a08c200ec047009200dc0178435085e002c0208005015a00fc00e4047809200dc0178435085e002c020800502ea025c00ec05d03c60072017c0490082002c8b6802f02ea540a017c049006e10bc0eb8263048a012c19e80490082037c7c690ad008e2fdc99a80e100160b840fd87570e9600bc8d680bc8097012401b80e1085e519499a800b008245b4185803b104e141405e9502806f0124020800b02ee00dc05c83c50f4e1d5404e804b02161de414480a503cd012e02480b9013a04bc020800b02ee00dc1e287a70eaa075c03481e7009201041858061009502960eb804103020a040eb804101be03d45fb40698092038406d800b0512041c3518335069601a41cb409d8092038406d8041001605dc06780a526324e0c9d98289008a042c08386a302fe0cd4176834b05e20c041cb406d807e0c9c13281088093039c0368049017e024419294df0ba6110406b406d80da037c0498049017e145c04f840b063a026447780b480db20c402480bf0122001406b806d017e0c9405080bf0092035c04885d1061a06dc02480bf065a341a036c103065a01b41ca82ba80db174c9c84049a39202fc06f80cf009a024c3a380db01a6027409085ef015220c47c6907122da06ac024806d22a601142c883ff02860f9a04ec0df01c60274a6c40e38122281c4f98a0d14320dec0da81db0ba617440298517143d027600283bd01c2036c3a380df012602fc0488041020a04540d583250ba602740298099013e039426980e281cb01142518029064e0d0204ec0df29b20a0404e40e3819e064403740a98242028405440d781be049a05fc04d017e4482069c2890786496c15640bf8946039c01340bd807e0994114859681730014058c3eb0b55029606f80a5016201e45ab8b4d140e2d2c26d83d71f16137c5a940b181623dc402091c91f1a08fc79740b1812202c42e980411f1902c614493191e5e0b4416780d6814b037c2a4833f1ec5027647b8f8c81230274002806302021154220804b8096029419f91c903020b1c04840a583d61ad2025c263049e012c0f5867c8097098c12780bf000a109c19f833d2392013421185a50b2251fc070933b009607b413b80ea813b0014031810108aa1604030c0df0afa15542a9804d01221e7499d94d917ee0cfc19e88e304ee012c08683dd04ba08fc71a85bc8097037ca6c877902820184025409183021ad41e7877903f101a604e823a80cb039c03e402d981e31146238bd50f2a202432381cf17e1008e11a8412803f106c00b401d803e1f9200bc01d000a472400b817b009a1884964804b009a08fc1954017884e007400b80230c421de48e48341009a128c1e74023802e) (ReplayFast.packedGroup 6 0x1c0c014804304e2098c43291930196013a017c0210c02006c91480928043188400c85cc800b1684002803d07060cda00cc0dd0b42167c0738021067e00bc272801909620974022c63f006b00540f7402f867e008406e80e709be123412e80198046008430e802f0032098a017c70709be146402c84be8033187419e833f056600842d0859f09ca0a0c258812303de005412a801880430cfc06e8da301ce3c6430e833d01ce47240178625070600142d780dd04ba007c2bb828907fe16842cf83eb1b460c2c00b84f504724db4178827704e2126c00a85c30292008401a877d00de10dc0e5403587d606840b04021806a18342178519004201744e18507038e0eea017c01f01ba0ffc2d0859f0566008c017807104c60cf411c851907360194146804480e31c1c0d1406fa9ae083c232842a804300841a1406d8b761532011c17900490006000802280d70004aa5405b8002016a034c0010a790016002807280cf00142064065800a0662031c00108250186000818e80bb00040d4405980021a4202bc00104550156000820280a7000406c4051800201aa025c0011cc5011e00084b4808b00141d44043800a13ba020c005118900f60028892806f001409d40318002073200ac005002900be0028400805300140574025800202aa00ec00104d1004e00081c2801f001401440098ade00162d18262800300240028000801305e4000400580ea009405b833c8003009406f8005005e0cfc19e91c9001201d400585ab00021134131853701e6090c100947f07fe11ac0084001800a108c012800b067e036c070800923920cf4a32800f26760004a7f8047098d00060028423004a0cfc19e800901c2036c0059465001e4cec1318041239200bc000830b003a037c1b8801300fa1bc406a89c305d6128421b803103b9004e012833f067a002407080db00165194007837104c600142d580750002010418580df007e02f42cb808d0246464c10a803108f5003e13b825d0ab207b41ad4009804a0cf419f82b30012003c0098262801f009419f833d0012098c06d80e129fe0b1c16282b300021afc35c85110b7607cc14183a48013009419f800929fe0cf40028263006e14dc17982f7098e003c35f8252806f0024012833f29fe0cf401b82f50ac100de012833f29fe00142f084c680130004292839b00020014384802500120cf2017c00502020004012830b14322adca7780ff171607843cc873f02bd000632d81130002145c0e0946501b601c401291c9005e00dca7f833e806f11d400284e10846137c06d8025008200dc470837305e20bdc13181ad2676482a01bc50d01b6070423a84df0a4201048e481ab0e0a15840968042805f00944328c910ac21bc2010c0790642191c04280ff03fd0006012830b000a00041b2865b00a20acc19e802104c60e6c00980670336055401784df024646ac29b847f027205442978223072a33940be8cdc805f00140cd8053004a0c2c22993c5006d004e12283b301b6027c2268537002622542f940218002196c0e08005085e138401084df07fe149c01280db04c616141cd8339258a121c54f4021804a000402882c7085e0b148e48041000a004408186ea80130ce40a8808b04a60bdc29b4001800a00bc01e865b005e0fac004800106fe0082017c02f00ea0704012830b0172011432d80210012000404c8051036a4bcc3cc873f013e05740af813901f2002c19e825d0ade09e405d81ae808b02e421791c9008206ac06f80070abe0072017c025005e0014022878d0202472406f81c10082007400580471386117c21b84250336019ca628cb6808f009400585930de201540684045804a014419e827707ba149a017c02f01720082017c0b9004a010418580df019e196c004800100a24bcc1bf828923921e64003873f02be03e401785cf03ee4174321857929ae1bc4850402fa4c6014a010c02f0cb6000400486f9008200846718053073200dc2e8838709b6137c8a34021804a014406f80750a16026404f802109be0a6c10f84070dc2002c1ed8219098a097407b824280430084023824b00890086012830b070e00840c6835107b23032022c041239206ac02280df019e001c03e80ff00dd011e012809f013201d4121811301e615bc29b4037804a0c2c671815500a61094a618cda805f196c000800900a2173c01781190182037c21781c128ca009402891c90512010406785270bb200dc094800720ba451c29d8215035613fc27e94d70982023c85040379bb20f7413b8156805f173c00e84630df200941198c0903620e1c0b8817d194a33a414b82948003002437c801d005e000403384630b9e2bfc5848119160219944fc84d5004a0c2c2938647074612b41b883c701923762000cb0913f21be4012830b0a162c0c000864709b61744a97881b101219fa017c009005e4b640178a030012009418586470042011a017c009004a0144185801d005e019c23180670b9e06e4a5a87930fea1a2c3ca87810a4e00dc5948af702320f74135827715d100de0dc84db0c8e1be4a5a8c6129361e4a017c1b9004a0c2c28580010ba20df495380470c8e2cda004c0df038201d40048b0b140a2d0401783d701b62cd426f811d080e0f6c121402f9682281400e806708c62cac08c83d716690026012830b009629bc68381b10dfa002401b8cef0232)) (q (ReplayFast.packedGroup 5 0x14140d781530a0207ba003c00d0006039c00f8087001e548c990801700160cfc19e825d04ee0bc40f7869f0a16001c2878028801f13ac00440078c42001c02882bd04290036011800904ea000c01582b304c6007c1cd800d033e0694204825506c60d3419e400d8006189419e800d0bbe0bdc0fe8062801b000c004801f0c3a18940068069035d0036025839b04c622541a9806d04bd0026001800d0046009c0068009001e029c2b6400f8006003400480170016472404180550ef20042006c01b000600242ef80170016472400f8621005e004c016825d070a00349dd8319001e043a017c01b0012005c00f87070bc647ac0c9804b05020034059882680370024001800b003e098c301801b0e0e47ac02c8025028e142c11b82468037000c2ef8013003600b604080028037000c005825d0035004e0ba801300ad006e00191c90016042c1c2801116c9002600180090046006c013c70723d6142c76e80030016187402c82370749006e0048017004e006c02a4027804e00ae19f8002804f000c8e4800b00120b14008401b84c6029c8c9400f87f60fe4242400d87f6001a004c003067e0cf4005800d038a09dc12e803f00d600241ae400d8006002c19f833d001a007c013825d003600fc0ba806b032606740cf808901d2054c061800f0b2e195c14e805e804f548c00582f1056e07bc441834f09f246aa00dc00b067e0cf48e482e704ba13440ba801328ee061484f83a0801b005c001800b003e1c1c2f191eb03260654a91833d067e0d7c30e800d05ce097499c80310036082c123400d80160bc40f788830a1613e401482468007009c006826323921884001824f04aa0134073812501f600ac0b2936d053e056c02d400d801a009c0df81670059003618e801f001900b61e08002804f00d40168059012611ac00f802f0066009c161403580962d840014033803e4724235804b005a18840ad845b009a16d2013c2630c06009c38384df009a12fc2ca402f84c600b4015804b08d6472400f86210006093c02688270b6a13240ad829f0ce900b623591c9003e0c742a4804d09910036062800d006500ae0158f6b0b32128c99c802680530aa4023846f041500868e486f0803707641cf400d8c42167c01c84cb080a137c00180210076006c457820504120034030824f0eee00b40ad81650095006e1ff85a10b3e006a010c03909be0ffc2d0859f0612006e27186730069001601080e7005e002c19f91c9067a5404002817906a900160178021067a472400d80050a46045c29440058c0216242d0859f01ce01dc3838541032e374421e80670a4e008c2108004803716842cf86010036) (q (ReplayFast.packedGroup 3 0x184c13c82f10c420064003859f000a18940f78015046e5054025847a80130004001833d0c420064003859f0b42001400f861d0c4a012c1cd847b0ce60102003c17900060cf419f80070146026c0ba800b0042097401b862504c60bc413c80490185001e001800b0002001400b91c90c42001c0ba801900ee004402940078056000c011800b0002167c2d080050c420e24a328019067a507423d825d235619cc022400180020094003800d0012039c001800b067a00840ef84d88003001c00680032a46039c005800f01360cfc19e802104da0002007c00900d2001c00680e70006002c19f833d04ba0bbc13b827905e2) (ReplayFast.packedGroup 1 0x74213800700060004002862100320cf4004803f266e092c0b5400980021684001833f067a002c004825d04f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31512 : (runProg 6 (evenMask 217) (s31512,get4 s31512 0) p31512).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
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
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h34 h42 h48 h70 h76 h84 h86 h88 h96 h104 h106 h110 h116 h124
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u98 := (R u34 Z1712 34)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s31512 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3832,Z7146,(R u1 Z3 1)⟩,⟨Z960,(R (R Z4917 u48 48) u76 76),Z960,Z960⟩,⟨Z1853,(R (R Z5361 u86 86) u124 124),Z1853,Z1853⟩,⟨(R u127 Z2840 127),Z6162,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z194,Z4142,Z7295,Z194⟩,⟨Z1283,(R (R Z5025 u48 48) u76 76),Z1283,Z1283⟩,⟨(R u42 Z2084 42),(R Z5586 u124 124),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z3096 u52 52),Z6416,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4470 u96 96),Z7622,(R u42 Z475 42)⟩,⟨Z1388,(R Z5142 u96 96),Z1388,Z1388⟩,⟨(R u110 Z2331 110),(R (R Z5749 u48 48) u96 96),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u63 Z3273 63),Z6687,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4708,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1517,(R (R Z5258 u84 84) u96 96),Z1517,Z1517⟩,⟨(R u116 (R u113 Z2571 113) 116),Z5861,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3575,Z6855,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R Z7181 u104 104),(R u65 Z29 65)⟩,⟨Z1027,(R (R Z4937 u76 76) u86 86),Z1027,Z1027⟩,⟨Z1911,(R Z5384 u86 86),Z1911,Z1911⟩,⟨(R u116 (R u88 Z2898 88) 116),Z6200,(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u70 Z288 70),(R Z4194 u84 84),Z7351,(R u70 Z288 70)⟩,⟨Z1300,(R Z5050 u76 76),Z1300,Z1300⟩,⟨(R u42 (R u34 Z2151 34) 42),(R Z5653 u96 96),(R u42 (R u34 Z2151 34) 42),(R u42 (R u34 Z2151 34) 42)⟩,⟨Z3177,Z6472,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z556 79),(R Z4524 u96 96),(R Z7672 u104 104),(R u79 Z556 79)⟩,⟨Z1405,Z5164,Z1405,Z1405⟩,⟨(R u110 (R Z2396 u106 106) 110),(R Z5777 u124 124),(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,⟨Z3357,Z6748,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z749 79),(R Z4757 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5282 u84 84),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u116 Z2685 116),Z5947,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3633,Z7041,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4048,Z7225,(R u70 (R u65 Z67 65) 70)⟩,⟨(R (R Z1097 u6 6) u24 24),(R Z4970 u76 76),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨(R u110 (R u70 Z1970 70) 110),(R Z5411 u86 86),(R u110 (R u70 Z1970 70) 110),(R u110 (R u70 Z1970 70) 110)⟩,⟨Z2961,Z6246,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z335 79),(R Z4290 u86 86),Z7423,(R u79 Z335 79)⟩,⟨Z1324,(R Z5074 u86 86),Z1324,Z1324⟩,⟨Z2236,(R Z5694 u48 48),Z2236,Z2236⟩,⟨(R u110 Z3220 110),Z6579,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4582 u124 124),(R Z7717 u104 104),(R u79 Z645 79)⟩,⟨Z1447,(R Z5192 u124 124),Z1447,Z1447⟩,⟨(R Z2505 u104 104),(R Z5805 u124 124),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3458,Z6777,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z793 79),(R Z4815 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u42 (R u34 Z1729 34) 42),(R (R Z5309 u48 48) u84 84),(R u42 (R u34 Z1729 34) 42),(R u42 (R u34 Z1729 34) 42)⟩,⟨(R u113 Z2743 113),Z6006,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3690,Z7066,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z141,(R Z4100 u76 76),(R Z7258 u104 104),Z141⟩,⟨(R u88 Z1218 88),(R (R Z5003 u76 76) u96 96),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2031,(R Z5510 u96 96),Z2031,Z2031⟩,⟨(R u63 Z3019 63),Z6306,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4358,(R Z7473 u104 104),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1341,Z5114,Z1341,Z1341⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z5722 u96 96),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3249 127),Z6628,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z697 u6 6) u46 46),Z4630,(R Z7802 u104 104),(R (R Z697 u6 6) u46 46)⟩,⟨Z1497,(R Z5223 u84 84),Z1497,Z1497⟩,⟨(R u113 Z2533 113),(R Z5830 u124 124),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3514,Z6821,Z3514,Z3514⟩⟩,⟨⟨Z886,Z4889,Z886,Z886⟩,⟨Z1812,(R Z5334 u86 86),Z1812,Z1812⟩,⟨Z2778,Z6122,Z2778,Z2778⟩,⟨Z3741,(R Z7111 u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3860,(R Z7156 u104 104),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),(R (R Z4923 u76 76) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1871,(R (R Z5365 u86 86) u96 96),Z1871,Z1871⟩,⟨(R u127 Z2849 127),Z6168,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4160,Z7306,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1288,(R Z5030 u76 76),Z1288,Z1288⟩,⟨(R Z2130 u106 106),(R Z5598 u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3128 63),Z6426,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4484,(R Z7636 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1393,(R (R Z5146 u96 96) u124 124),Z1393,Z1393⟩,⟨Z2347,Z5753,Z2347,Z2347⟩,⟨(R (R Z3316 u96 96) u124 124),Z6712,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4716 u48 48) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1521,(R (R Z5263 u84 84) u96 96),Z1521,Z1521⟩,⟨Z2594,(R Z5865 u48 48),Z2594,Z2594⟩,⟨Z3595,(R Z6863 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,Z7189,(R u65 Z34 65)⟩,⟨Z1048,(R (R (R Z4941 u76 76) u86 86) u96 96),Z1048,Z1048⟩,⟨Z1920,(R Z5389 u86 86),Z1920,Z1920⟩,⟨(R u49 Z2921 49),Z6212,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R Z4236 u84 84),(R Z7370 u104 104),(R (R u70 Z296 70) u86 86)⟩,⟨Z1304,(R (R Z5054 u76 76) u124 124),Z1304,Z1304⟩,⟨Z2191,(R (R Z5659 u48 48) u96 96),Z2191,Z2191⟩,⟨Z3199,Z6492,Z3199,Z3199⟩⟩,⟨⟨Z580,(R (R Z4538 u48 48) u96 96),Z7680,Z580⟩,⟨Z1409,(R Z5170 u124 124),Z1409,Z1409⟩,⟨(R u110 (R Z2400 u106 106) 110),(R Z5781 u124 124),(R u110 (R Z2400 u106 106) 110),(R u110 (R Z2400 u106 106) 110)⟩,⟨Z3394,Z6753,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z753 79),Z4767,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5288 u48 48) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R u116 (R Z2697 u84 84) 116) u124 124),Z5962,(R (R u116 (R Z2697 u84 84) 116) u124 124),(R (R u116 (R Z2697 u84 84) 116) u124 124)⟩,⟨Z3642,(R Z7046 u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4058 u76 76) u86 86),Z7230,(R u1 Z92 1)⟩,⟨Z1142,(R Z4978 u76 76),Z1142,Z1142⟩,⟨Z1989,(R (R Z5415 u86 86) u124 124),Z1989,Z1989⟩,⟨Z2978,(R Z6266 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4306 u86 86) u124 124),Z7429,(R u79 Z344 79)⟩,⟨Z1328,(R Z5078 u86 86),Z1328,Z1328⟩,⟨Z2241,(R Z5704 u48 48),Z2241,Z2241⟩,⟨(R u63 Z3232 63),Z6595,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4592,Z7726,(R u79 Z656 79)⟩,⟨Z1478,(R (R Z5196 u84 84) u86 86),Z1478,Z1478⟩,⟨(R u49 Z2514 49),(R Z5809 u124 124),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3467,Z6782,Z3467,Z3467⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4848,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1770,(R Z5315 u86 86),Z1770,Z1770⟩,⟨Z2753,Z6022,Z2753,Z2753⟩,⟨Z3706,(R Z7075 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4108 u48 48) u76 76),Z7270,Z160⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R (R Z5008 u48 48) u76 76) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2037,(R Z5549 u124 124),Z2037,Z2037⟩,⟨(R u63 Z3037 63),Z6328,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4408 u48 48),(R Z7571 u104 104),(R u65 Z437 65)⟩,⟨Z1364,(R Z5125 u124 124),Z1364,Z1364⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z5727 u96 96),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3254 127),Z6654,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4642 u124 124),(R Z7825 u104 104),(R u70 Z708 70)⟩,⟨Z1503,(R Z5232 u84 84),Z1503,Z1503⟩,⟨(R u113 Z2537 113),(R Z5834 u48 48),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3527,Z6827,Z3527,Z3527⟩⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R Z4894 u48 48),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1817,(R Z5339 u86 86),Z1817,Z1817⟩,⟨Z2800,Z6135,Z2800,Z2800⟩,⟨Z3773,Z7117,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,Z7162,(R u65 Z21 65)⟩,⟨Z978,(R (R Z4928 u76 76) u84 84),Z978,Z978⟩,⟨(R Z1893 u33 33),(R (R Z5370 u86 86) u96 96),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R (R Z2882 u24 24) u52 52),Z6182,(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4174 u48 48),Z7335,(R u65 Z233 65)⟩,⟨Z1292,(R Z5035 u76 76),Z1292,Z1292⟩,⟨Z2135,Z5608,Z2135,Z2135⟩,⟨(R u127 Z3153 127),Z6432,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4500 u48 48),(R Z7653 u104 104),(R (R Z511 u76 76) u106 106)⟩,⟨Z1397,Z5152,Z1397,Z1397⟩,⟨(R u110 Z2382 110),(R Z5759 u124 124),(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3322,Z6737,Z3322,Z3322⟩⟩,⟨⟨(R u15 Z741 15),Z4728,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1533,(R (R Z5267 u84 84) u96 96),Z1533,Z1533⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z5870 u48 48),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3614,Z6872,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3980,(R Z7195 u104 104),(R u34 (R u1 Z39 1) 34)⟩,⟨(R Z1071 u86 86),(R (R Z4946 u76 76) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u34 Z1925 34),(R Z5403 u86 86),(R u34 Z1925 34),(R u34 Z1925 34)⟩,⟨(R u113 Z2943 113),Z6226,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z300,(R Z4258 u86 86),Z7386,Z300⟩,⟨Z1308,(R Z5064 u84 84),Z1308,Z1308⟩,⟨Z2218,Z5663,Z2218,Z2218⟩,⟨(R Z3203 u46 46),Z6512,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨Z588,(R (R Z4548 u96 96) u124 124),Z7700,Z588⟩,⟨Z1413,Z5180,Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5785 u48 48),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3432,Z6758,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4782 u84 84) u124 124),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1628 u24 24),(R (R Z5301 u84 84) u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2706 49),Z5970,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3661,Z7052,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4074 u76 76),Z7236,(R u65 Z117 65)⟩,⟨(R u88 Z1158 88),(R Z4982 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2016,Z5419,Z2016,Z2016⟩,⟨Z3009,Z6276,Z3009,Z3009⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),Z4322,(R Z7437 u104 104),(R (R Z374 u6 6) u24 24)⟩,⟨Z1332,(R Z5083 u86 86),Z1332,Z1332⟩,⟨Z2250,(R Z5712 u96 96),Z2250,Z2250⟩,⟨(R u63 Z3237 63),Z6608,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4606 u48 48),(R Z7777 u104 104),(R u79 Z660 79)⟩,⟨Z1482,(R (R Z5200 u84 84) u86 86),Z1482,Z1482⟩,⟨(R u113 Z2525 113),(R Z5813 u48 48),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3493,Z6788,Z3493,Z3493⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4863,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1789 u33 33),(R (R Z5323 u48 48) u86 86),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2768,Z6103,Z2768,Z2768⟩,⟨Z3718,Z7096,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z164,(R Z4122 u84 84),(R Z7276 u104 104),Z164⟩,⟨Z1259,(R Z5012 u76 76),Z1259,Z1259⟩,⟨Z2046,(R Z5564 u124 124),Z2046,Z2046⟩,⟨(R u127 Z3062 127),Z6343,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4436,(R Z7581 u104 104),(R u65 Z447 65)⟩,⟨Z1371,Z5132,Z1371,Z1371⟩,⟨(R Z2318 u46 46),(R Z5738 u96 96),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3260 127),Z6667,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u110 Z713 110),Z4676,Z7836,(R u110 Z713 110)⟩,⟨Z1509,(R (R Z5243 u48 48) u84 84),Z1509,Z1509⟩,⟨(R u49 Z2546 49),(R Z5853 u48 48),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3540,(R Z6832 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z917,(R (R Z4899 u48 48) u124 124),Z917,Z917⟩,⟨(R u34 Z1822 34),(R (R Z5348 u48 48) u86 86),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R Z2804 u86 86),Z6140,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3813,Z7122,Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,Z7173,(R u65 Z25 65)⟩,⟨(R (R Z996 u24 24) u52 52),(R (R (R Z4933 u48 48) u76 76) u84 84),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z1899,(R Z5374 u86 86),Z1899,Z1899⟩,⟨(R u116 Z2886 116),Z6190,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u70 Z277 70),(R Z4184 u124 124),Z7342,(R u70 Z277 70)⟩,⟨Z1296,(R (R Z5045 u76 76) u124 124),Z1296,Z1296⟩,⟨(R u42 (R u34 Z2144 34) 42),(R Z5628 u48 48),(R u42 (R u34 Z2144 34) 42),(R u42 (R u34 Z2144 34) 42)⟩,⟨(R u127 Z3164 127),Z6446,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4512,Z7662,(R u15 Z531 15)⟩,⟨Z1401,Z5159,Z1401,Z1401⟩,⟨(R u110 Z2389 110),(R Z5766 u124 124),(R u110 Z2389 110),(R u110 Z2389 110)⟩,⟨Z3326,Z6742,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z745 79),(R Z4742 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1549 u96 96),(R (R Z5273 u48 48) u84 84),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2634 113),Z5907,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3618,Z6883,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4034 u48 48),Z7215,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1081,(R (R (R Z4950 u76 76) u86 86) u124 124),Z1081,Z1081⟩,⟨(R (R Z1948 u6 6) u46 46),(R Z5407 u86 86),(R (R Z1948 u6 6) u46 46),(R (R Z1948 u6 6) u46 46)⟩,⟨(R u113 Z2953 113),Z6232,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4272 u86 86) u96 96),Z7397,(R u15 Z320 15)⟩,⟨Z1318,(R Z5070 u84 84),Z1318,Z1318⟩,⟨Z2225,(R Z5678 u124 124),Z2225,Z2225⟩,⟨(R u110 Z3213 110),Z6527,(R u110 Z3213 110),(R u110 Z3213 110)⟩⟩,⟨⟨Z618,Z4560,Z7707,Z618⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z5187 u48 48),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5794 u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3451,Z6764,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z764 15),(R Z4789 u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5305 u84 84) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2732 113),Z5986,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3677,Z7057,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4086 u76 76),(R Z7241 u104 104),(R u65 Z128 65)⟩,⟨Z1167,(R (R Z4991 u76 76) u96 96),Z1167,Z1167⟩,⟨(R Z2025 u104 104),Z5464,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z3015 u106 106) u124 124),Z6291,(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z379 u6 6) u24 24),Z4336,Z7459,(R (R Z379 u6 6) u24 24)⟩,⟨Z1336,(R Z5087 u86 86),Z1336,Z1336⟩,⟨(R u42 Z2257 42),(R Z5717 u96 96),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u63 Z3242 63),Z6622,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R (R Z693 u6 6) u46 46),(R Z4614 u124 124),Z7796,(R (R Z693 u6 6) u46 46)⟩,⟨Z1493,(R (R Z5205 u84 84) u86 86),Z1493,Z1493⟩,⟨(R u113 Z2529 113),(R Z5824 u48 48),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3500,(R Z6811 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z875,Z4878,Z875,Z875⟩,⟨Z1799,(R (R Z5329 u86 86) u96 96),Z1799,Z1799⟩,⟨Z2774,Z6110,Z2774,Z2774⟩,⟨Z3733,Z7106,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4130,Z7285,(R Z190 u84 84)⟩,⟨Z1264,(R (R Z5019 u76 76) u124 124),Z1264,Z1264⟩,⟨Z2053,(R Z5577 u48 48),Z2053,Z2053⟩,⟨(R Z3092 u52 52),Z6402,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z459,(R Z4454 u48 48),Z7611,Z459⟩,⟨Z1381,Z5137,Z1381,Z1381⟩,⟨(R u110 Z2327 110),(R Z5742 u96 96),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u63 Z3266 63),Z6672,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u110 (R u70 Z717 70) 110),Z4692,(R u110 (R u70 Z717 70) 110),(R u110 (R u70 Z717 70) 110)⟩,⟨Z1513,(R Z5249 u84 84),Z1513,Z1513⟩,⟨(R u49 Z2550 49),(R Z5857 u48 48),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3559,Z6838,Z3559,Z3559⟩⟩,⟨⟨Z935,(R (R Z4910 u76 76) u96 96),Z935,Z935⟩,⟨(R u34 Z1829 34),(R Z5354 u86 86),(R u34 Z1829 34),(R u34 Z1829 34)⟩,⟨(R u63 Z2815 63),Z6148,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3827,(R Z7138 u104 104),Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,Z7151,(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R (R Z4919 u76 76) u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u116 Z1854 116),(R Z5362 u86 86),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u127 Z2841 127),Z6163,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4146 u96 96),Z7296,(R u1 Z211 1)⟩,⟨Z1285,(R Z5026 u76 76),Z1285,Z1285⟩,⟨(R Z2109 u33 33),(R Z5587 u96 96),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R Z3097 u52 52),Z6420,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u42 Z478 42),(R Z4472 u96 96),Z7626,(R u42 Z478 42)⟩,⟨Z1389,(R Z5143 u96 96),Z1389,Z1389⟩,⟨Z2338,(R (R Z5750 u96 96) u124 124),Z2338,Z2338⟩,⟨(R u127 Z3292 127),Z6688,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4710 u48 48),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1518,(R (R Z5259 u84 84) u96 96),Z1518,Z1518⟩,⟨(R u113 Z2572 113),(R Z5862 u124 124),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3589,(R Z6856 u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,Z7183,(R u65 Z30 65)⟩,⟨Z1044,(R (R Z4938 u76 76) u86 86),Z1044,Z1044⟩,⟨Z1912,(R Z5385 u86 86),Z1912,Z1912⟩,⟨(R u88 Z2900 88),(R Z6206 u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u70 Z291 70),(R Z4206 u84 84),Z7352,(R u70 Z291 70)⟩,⟨Z1301,(R (R Z5051 u48 48) u76 76),Z1301,Z1301⟩,⟨(R u42 (R u34 Z2156 34) 42),(R Z5654 u96 96),(R u42 (R u34 Z2156 34) 42),(R u42 (R u34 Z2156 34) 42)⟩,⟨Z3186,Z6474,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z557 79),(R Z4532 u96 96),Z7673,(R u79 Z557 79)⟩,⟨Z1406,Z5166,Z1406,Z1406⟩,⟨(R u110 (R Z2397 u106 106) 110),Z5778,(R u110 (R Z2397 u106 106) 110),(R u110 (R Z2397 u106 106) 110)⟩,⟨Z3359,Z6749,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z750 79),Z4759,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5283 u84 84) u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R u116 Z2694 116) u124 124),Z5951,(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩,⟨Z3635,Z7042,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4050 u76 76),Z7226,(R u65 Z69 65)⟩,⟨(R (R Z1102 u6 6) u24 24),(R (R Z4975 u48 48) u76 76),(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨Z1977,(R (R Z5412 u48 48) u86 86),Z1977,Z1977⟩,⟨Z2965,Z6250,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z340 79),(R Z4294 u86 86),Z7426,(R u79 Z340 79)⟩,⟨Z1325,(R Z5075 u86 86),Z1325,Z1325⟩,⟨Z2237,Z5697,Z2237,Z2237⟩,⟨(R u110 Z3222 110),Z6580,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4584 u124 124),Z7718,(R u79 Z646 79)⟩,⟨Z1452,(R (R Z5193 u84 84) u86 86),Z1452,Z1452⟩,⟨(R u49 Z2509 49),Z5806,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3460,Z6778,Z3460,Z3460⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z4824 u124 124),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u42 (R u34 Z1730 34) 42),(R (R Z5310 u84 84) u124 124),(R u42 (R u34 Z1730 34) 42),(R u42 (R u34 Z1730 34) 42)⟩,⟨(R u113 Z2744 113),Z6007,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3691,Z7067,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z149,(R Z4102 u76 76),Z7263,Z149⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5004 u76 76) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2033,(R Z5533 u96 96),Z2033,Z2033⟩,⟨(R u63 Z3023 63),Z6318,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4364 u124 124),Z7478,(R u1 Z414 1)⟩,⟨Z1343,Z5115,Z1343,Z1343⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z5723 u96 96) u124 124),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3250 127),(R Z6634 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u70 Z702 70),Z4632,Z7807,(R u70 Z702 70)⟩,⟨Z1499,(R (R Z5224 u84 84) u96 96),Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z5831,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3517,(R Z6822 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z887,(R Z4890 u48 48),Z887,Z887⟩,⟨Z1813,(R (R Z5336 u48 48) u86 86),Z1813,Z1813⟩,⟨Z2779,Z6124,Z2779,Z2779⟩,⟨Z3756,Z7112,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3861,(R Z7157 u104 104),(R (R u1 Z18 1) u33 33)⟩,⟨Z969,(R (R Z4924 u76 76) u84 84),Z969,Z969⟩,⟨Z1873,(R (R Z5367 u86 86) u96 96),Z1873,Z1873⟩,⟨(R u127 Z2852 127),Z6170,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4168,Z7330,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1289,(R Z5031 u76 76),Z1289,Z1289⟩,⟨(R Z2131 u106 106),(R (R Z5604 u48 48) u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3140 63),Z6428,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4490,Z7638,(R (R Z508 u76 76) u106 106)⟩,⟨Z1394,(R Z5147 u96 96),Z1394,Z1394⟩,⟨(R u110 Z2376 110),Z5755,(R u110 Z2376 110),(R u110 Z2376 110)⟩,⟨Z3317,Z6731,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z735 15),(R Z4718 u48 48),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1522,(R (R (R Z5264 u48 48) u84 84) u96 96),Z1522,Z1522⟩,⟨(R u49 Z2610 49),(R Z5866 u124 124),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3598,(R Z6864 u104 104),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z35,Z3885,Z7190,Z35⟩,⟨Z1063,(R (R Z4942 u76 76) u86 86),Z1063,Z1063⟩,⟨Z1922,(R (R Z5393 u48 48) u86 86),Z1922,Z1922⟩,⟨(R u49 Z2930 49),Z6214,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R (R Z4238 u48 48) u84 84),Z7375,(R (R u70 Z297 70) u86 86)⟩,⟨Z1305,(R Z5055 u76 76),Z1305,Z1305⟩,⟨Z2212,(R Z5660 u96 96),Z2212,Z2212⟩,⟨(R Z3200 u46 46),Z6500,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨Z581,(R (R Z4540 u48 48) u96 96),Z7681,Z581⟩,⟨Z1410,Z5171,Z1410,Z1410⟩,⟨Z2401,Z5782,Z2401,Z2401⟩,⟨Z3395,Z6755,Z3395,Z3395⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4768 u84 84) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5290 u84 84) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u124 124),Z5963,(R (R u116 (R Z2698 u84 84) 116) u124 124),(R (R u116 (R Z2698 u84 84) 116) u124 124)⟩,⟨Z3644,Z7047,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4060 u76 76) u86 86),(R Z7231 u104 104),(R u1 Z104 1)⟩,⟨(R Z1153 u24 24),(R Z4979 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2001,(R Z5416 u86 86),Z2001,Z2001⟩,⟨(R u42 Z2981 42),Z6270,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4308 u86 86) u124 124),Z7432,(R u79 Z346 79)⟩,⟨Z1329,(R Z5079 u86 86),Z1329,Z1329⟩,⟨Z2242,Z5706,Z2242,Z2242⟩,⟨(R u63 Z3233 63),Z6599,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4600,Z7732,(R u79 Z657 79)⟩,⟨Z1479,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1479,Z1479⟩,⟨(R u49 Z2515 49),Z5810,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3488,Z6784,Z3488,Z3488⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4855 u48 48) u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1786 u33 33),(R (R Z5316 u86 86) u96 96),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2755,Z6023,Z2755,Z2755⟩,⟨Z3708,Z7080,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4116 u76 76) u124 124),Z7271,Z161⟩,⟨Z1235,(R (R Z5009 u76 76) u96 96),Z1235,Z1235⟩,⟨Z2040,Z5550,Z2040,Z2040⟩,⟨(R u127 Z3056 127),Z6330,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4422,Z7573,(R u65 Z440 65)⟩,⟨Z1366,(R Z5127 u96 96),Z1366,Z1366⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R Z5728 u48 48) u96 96),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3256 127),Z6655,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u110 Z710 110),(R Z4644 u124 124),(R Z7826 u104 104),(R u110 Z710 110)⟩,⟨Z1504,(R (R Z5233 u84 84) u124 124),Z1504,Z1504⟩,⟨(R u113 Z2538 113),(R Z5835 u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3531,Z6828,Z3531,Z3531⟩⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z4895,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1818,(R Z5340 u86 86),Z1818,Z1818⟩,⟨(R Z2801 u86 86),Z6136,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3774,Z7119,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,Z7165,(R u65 Z22 65)⟩,⟨Z984,(R (R Z4929 u76 76) u84 84),Z984,Z984⟩,⟨(R Z1894 u33 33),(R (R (R Z5371 u86 86) u96 96) u124 124),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R Z2883 u24 24),Z6184,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4176 u48 48),(R Z7336 u104 104),(R u65 Z237 65)⟩,⟨Z1293,(R Z5042 u76 76),Z1293,Z1293⟩,⟨(R u42 (R u34 Z2138 34) 42),Z5609,(R u42 (R u34 Z2138 34) 42),(R u42 (R u34 Z2138 34) 42)⟩,⟨(R u127 Z3154 127),Z6442,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z512,(R Z4506 u124 124),Z7655,Z512⟩,⟨Z1398,(R Z5153 u48 48),Z1398,Z1398⟩,⟨(R u110 Z2383 110),Z5760,(R u110 Z2383 110),(R u110 Z2383 110)⟩,⟨Z3323,Z6739,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z742 79),(R Z4730 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1536,(R Z5268 u84 84),Z1536,Z1536⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z5871 u48 48) u124 124),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3615,Z6873,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4006 u96 96),Z7197,(R u1 Z43 1)⟩,⟨(R Z1072 u86 86),(R (R Z4947 u76 76) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1927,(R (R Z5404 u48 48) u86 86),Z1927,Z1927⟩,⟨(R u113 Z2946 113),Z6227,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4262 u86 86),Z7387,(R u15 Z308 15)⟩,⟨Z1315,(R Z5065 u84 84),Z1315,Z1315⟩,⟨Z2219,(R Z5668 u48 48),Z2219,Z2219⟩,⟨(R u110 Z3209 110),Z6514,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨Z589,(R Z4550 u96 96),Z7703,Z589⟩,⟨Z1414,(R Z5181 u124 124),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5788 u124 124),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3433,Z6759,Z3433,Z3433⟩⟩,⟨⟨(R u15 Z760 15),(R Z4785 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1629,(R Z5302 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2707 49),Z5980,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3663,Z7053,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4076 u76 76),Z7237,(R u65 Z118 65)⟩,⟨(R u88 Z1159 88),(R Z4983 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2019,(R Z5429 u124 124),Z2019,Z2019⟩,⟨(R (R Z3012 u106 106) u124 124),Z6286,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z376 u6 6) u24 24),(R Z4326 u96 96),Z7439,(R (R Z376 u6 6) u24 24)⟩,⟨Z1333,(R (R Z5084 u48 48) u86 86),Z1333,Z1333⟩,⟨Z2251,(R (R Z5713 u48 48) u96 96),Z2251,Z2251⟩,⟨(R u63 Z3238 63),Z6610,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z669,(R Z4608 u48 48),(R Z7780 u104 104),Z669⟩,⟨Z1483,(R (R Z5202 u84 84) u86 86),Z1483,Z1483⟩,⟨(R u113 Z2526 113),Z5815,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3495,Z6791,Z3495,Z3495⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4864 u48 48),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1796,(R (R Z5325 u86 86) u124 124),Z1796,Z1796⟩,⟨Z2769,Z6104,Z2769,Z2769⟩,⟨Z3719,(R Z7100 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z165,(R Z4124 u84 84),(R Z7277 u104 104),Z165⟩,⟨Z1260,(R Z5013 u76 76),Z1260,Z1260⟩,⟨Z2049,Z5572,Z2049,Z2049⟩,⟨(R u127 Z3063 127),Z6346,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4440,Z7586,(R u65 Z449 65)⟩,⟨Z1375,(R Z5134 u48 48),Z1375,Z1375⟩,⟨(R Z2319 u46 46),(R (R Z5739 u48 48) u96 96),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3261 127),Z6668,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u70 Z714 70),(R Z4678 u48 48),Z7848,(R u70 Z714 70)⟩,⟨Z1510,(R Z5244 u84 84),Z1510,Z1510⟩,⟨(R u49 (R u34 Z2547 34) 49),Z5854,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3542,Z6833,Z3542,Z3542⟩⟩,⟨⟨Z922,(R (R Z4904 u76 76) u84 84),Z922,Z922⟩,⟨Z1823,(R Z5349 u86 86),Z1823,Z1823⟩,⟨(R Z2805 u86 86),(R Z6142 u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3816,Z7123,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,Z7175,(R u65 Z26 65)⟩,⟨Z1023,(R (R Z4934 u76 76) u84 84),Z1023,Z1023⟩,⟨Z1900,(R (R Z5378 u48 48) u86 86),Z1900,Z1900⟩,⟨(R u88 Z2889 88),Z6192,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u70 Z282 70),Z4186,Z7345,(R u70 Z282 70)⟩,⟨Z1297,(R Z5046 u76 76),Z1297,Z1297⟩,⟨(R u42 (R u34 Z2145 34) 42),(R Z5630 u124 124),(R u42 (R u34 Z2145 34) 42),(R u42 (R u34 Z2145 34) 42)⟩,⟨(R u127 Z3165 127),Z6448,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4516 u96 96),Z7665,(R u79 Z550 79)⟩,⟨Z1402,(R Z5161 u48 48),Z1402,Z1402⟩,⟨(R u110 Z2390 110),Z5767,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨Z3328,Z6743,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4747 u48 48) u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5275 u84 84) u124 124),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2635 113),Z5911,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3619,Z7037,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4036 u48 48),Z7216,(R u65 Z63 65)⟩,⟨Z1083,(R (R Z4951 u76 76) u86 86),Z1083,Z1083⟩,⟨(R u110 Z1958 110),(R (R Z5408 u48 48) u86 86),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨(R u113 Z2955 113),Z6234,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4278 u86 86),Z7411,(R u79 Z328 79)⟩,⟨Z1320,(R (R Z5071 u84 84) u124 124),Z1320,Z1320⟩,⟨Z2229,Z5679,Z2229,Z2229⟩,⟨(R u110 Z3215 110),Z6530,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u15 Z621 15),Z4570,Z7710,(R u15 Z621 15)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5188 u48 48) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u110 Z2492 110),Z5795,(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨Z3452,Z6768,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z766 15),(R Z4794 u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5306 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2733 113),Z5995,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3680,(R Z7061 u104 104),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4088 u76 76),Z7243,(R u65 Z129 65)⟩,⟨Z1168,(R Z4993 u76 76),Z1168,Z1168⟩,⟨(R Z2027 u104 104),(R Z5469 u48 48),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3016 u106 106),Z6292,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),Z4350,Z7466,(R u88 (R u70 Z382 70) 88)⟩,⟨Z1338,(R Z5104 u96 96),Z1338,Z1338⟩,⟨(R u42 Z2258 42),(R Z5719 u96 96),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u63 Z3244 63),Z6623,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4616 u124 124),(R Z7797 u104 104),(R Z694 u46 46)⟩,⟨Z1494,(R (R (R Z5206 u84 84) u86 86) u124 124),Z1494,Z1494⟩,⟨(R u113 Z2530 113),(R Z5826 u124 124),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3506,Z6816,Z3506,Z3506⟩⟩,⟨⟨Z876,(R Z4879 u48 48),Z876,Z876⟩,⟨Z1800,(R Z5330 u86 86),Z1800,Z1800⟩,⟨Z2775,Z6112,Z2775,Z2775⟩,⟨Z3735,Z7107,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4132,Z7286,(R (R Z191 u76 76) u84 84)⟩,⟨Z1265,(R Z5021 u76 76),Z1265,Z1265⟩,⟨(R Z2054 u48 48),(R Z5579 u124 124),(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R Z3093 u52 52),Z6404,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R u42 Z469 42),(R Z4456 u48 48),(R Z7613 u104 104),(R u42 Z469 42)⟩,⟨Z1382,(R Z5138 u96 96),Z1382,Z1382⟩,⟨(R u110 Z2328 110),(R Z5746 u96 96),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u63 Z3268 63),Z6682,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4694 u48 48),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1514,(R Z5255 u84 84),Z1514,Z1514⟩,⟨(R u49 (R u34 Z2551 34) 49),(R (R Z5858 u48 48) u124 124),(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨Z3560,(R Z6849 u104 104),Z3560,Z3560⟩⟩,⟨⟨Z938,(R Z4912 u76 76),Z938,Z938⟩,⟨(R u34 Z1831 34),(R Z5358 u86 86),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u63 Z2826 63),Z6150,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3828,Z7139,Z3828,Z3828⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R Z7152 u104 104),(R u1 Z5 1)⟩,⟨(R Z965 u84 84),(R Z4920 u76 76),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u116 Z1864 116),(R (R Z5363 u86 86) u96 96),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u127 Z2846 127),Z6166,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4148 u96 96),(R Z7300 u104 104),(R u1 Z213 1)⟩,⟨Z1286,(R (R Z5027 u76 76) u124 124),Z1286,Z1286⟩,⟨Z2121,(R Z5596 u124 124),Z2121,Z2121⟩,⟨Z3124,(R Z6422 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z502,Z4478,Z7632,Z502⟩,⟨Z1390,(R (R Z5144 u48 48) u96 96),Z1390,Z1390⟩,⟨Z2339,(R Z5751 u96 96),Z2339,Z2339⟩,⟨(R u127 Z3293 127),Z6710,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4712 u48 48),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1519,(R (R Z5260 u84 84) u96 96),Z1519,Z1519⟩,⟨(R u113 Z2574 113),(R Z5863 u48 48),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3591,Z6861,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,Z7186,(R u65 Z31 65)⟩,⟨Z1045,(R (R Z4939 u76 76) u86 86),Z1045,Z1045⟩,⟨Z1918,(R (R Z5386 u48 48) u86 86),Z1918,Z1918⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6210,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R (R Z4210 u84 84) u96 96),(R Z7363 u104 104),(R (R u70 Z294 70) u86 86)⟩,⟨Z1302,(R (R (R Z5052 u48 48) u76 76) u124 124),Z1302,Z1302⟩,⟨(R (R u42 Z2159 42) u46 46),(R Z5655 u96 96),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨Z3195,Z6476,Z3195,Z3195⟩⟩,⟨⟨(R Z562 u76 76),(R Z4534 u96 96),Z7676,(R Z562 u76 76)⟩,⟨Z1407,Z5167,Z1407,Z1407⟩,⟨(R u110 Z2398 110),(R Z5779 u48 48),(R u110 Z2398 110),(R u110 Z2398 110)⟩,⟨Z3392,Z6751,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z751 79),Z4762,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5284 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),Z5958,(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩,⟨Z3639,Z7044,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,(R Z4052 u76 76),Z7227,Z88⟩,⟨Z1129,(R Z4976 u76 76),Z1129,Z1129⟩,⟨Z1978,(R (R (R Z5413 u48 48) u86 86) u124 124),Z1978,Z1978⟩,⟨Z2966,Z6258,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4298 u48 48) u86 86),(R Z7427 u104 104),(R u79 Z341 79)⟩,⟨Z1326,(R Z5076 u86 86),Z1326,Z1326⟩,⟨Z2238,(R Z5702 u48 48),Z2238,Z2238⟩,⟨(R u110 Z3223 110),Z6583,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u79 Z647 79),Z4586,Z7722,(R u79 Z647 79)⟩,⟨Z1470,(R (R Z5194 u84 84) u86 86),Z1470,Z1470⟩,⟨(R u49 Z2510 49),(R Z5807 u48 48),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3462,Z6780,Z3462,Z3462⟩⟩,⟨⟨Z811,(R Z4838 u96 96),Z811,Z811⟩,⟨(R u34 (R Z1735 u33 33) 34),(R Z5311 u84 84),(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u113 Z2745 113),Z6011,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3694,Z7070,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z158,(R Z4104 u76 76),Z7264,Z158⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5006 u76 76) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z2034,(R (R Z5540 u96 96) u124 124),Z2034,Z2034⟩,⟨(R u63 Z3024 63),(R Z6322 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4366,Z7481,(R u1 Z426 1)⟩,⟨Z1355,Z5118,Z1355,Z1355⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z5724 u96 96),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3252 127),(R Z6636 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u70 Z705 70),(R Z4634 u48 48),(R Z7821 u104 104),(R u70 Z705 70)⟩,⟨Z1500,(R Z5225 u84 84),Z1500,Z1500⟩,⟨(R u113 Z2535 113),(R Z5832 u48 48),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3521,Z6823,Z3521,Z3521⟩⟩,⟨⟨Z888,(R Z4892 u124 124),Z888,Z888⟩,⟨Z1814,(R Z5337 u86 86),Z1814,Z1814⟩,⟨Z2781,Z6126,Z2781,Z2781⟩,⟨Z3763,Z7113,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3863,Z7158,(R u65 Z19 65)⟩,⟨Z972,(R (R (R Z4926 u76 76) u84 84) u96 96),Z972,Z972⟩,⟨Z1875,(R (R Z5368 u86 86) u96 96),Z1875,Z1875⟩,⟨Z2859,Z6172,Z2859,Z2859⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4170,Z7331,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1290,(R (R Z5032 u48 48) u76 76),Z1290,Z1290⟩,⟨(R Z2133 u106 106),(R (R Z5606 u96 96) u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3151 127),Z6430,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4494,Z7641,(R (R Z509 u76 76) u106 106)⟩,⟨Z1395,Z5148,Z1395,Z1395⟩,⟨(R u110 Z2377 110),Z5756,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3318,Z6733,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z737 15),(R Z4720 u48 48),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1525,(R (R Z5265 u84 84) u96 96),Z1525,Z1525⟩,⟨(R u116 (R u113 Z2621 113) 116),Z5867,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3602,(R Z6867 u104 104),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,Z7191,(R u1 Z37 1)⟩,⟨Z1064,(R (R Z4943 u76 76) u86 86),Z1064,Z1064⟩,⟨Z1923,(R (R Z5395 u86 86) u124 124),Z1923,Z1923⟩,⟨(R u49 Z2932 49),Z6215,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R Z4250 u84 84),(R Z7381 u104 104),(R (R u70 Z298 70) u86 86)⟩,⟨Z1306,(R (R Z5057 u84 84) u86 86),Z1306,Z1306⟩,⟨Z2214,(R (R Z5661 u96 96) u124 124),Z2214,Z2214⟩,⟨(R Z3201 u46 46),(R Z6506 u104 104),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z585,(R Z4542 u96 96),Z7687,Z585⟩,⟨Z1411,Z5178,Z1411,Z1411⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5783 u48 48),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,Z6756,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z755 79),(R Z4775 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5291 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u124 124),Z5964,(R (R u116 (R Z2699 u84 84) 116) u124 124),(R (R u116 (R Z2699 u84 84) 116) u124 124)⟩,⟨Z3645,Z7048,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4070 u76 76),Z7232,(R u65 Z115 65)⟩,⟨(R Z1154 u24 24),(R (R Z4980 u76 76) u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2002,(R (R Z5417 u86 86) u124 124),Z2002,Z2002⟩,⟨(R u42 Z2984 42),Z6272,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨Z349,(R Z4310 u86 86),Z7435,Z349⟩,⟨Z1330,(R Z5080 u86 86),Z1330,Z1330⟩,⟨(R u42 Z2245 42),(R Z5707 u124 124),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3234 63),Z6600,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4602,(R Z7769 u104 104),(R u79 Z658 79)⟩,⟨Z1480,(R (R Z5198 u84 84) u86 86),Z1480,Z1480⟩,⟨(R u49 Z2518 49),(R Z5811 u48 48),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3489,(R Z6786 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4858 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1787 u33 33),(R Z5317 u86 86),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2764,Z6027,Z2764,Z2764⟩,⟨Z3710,Z7081,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z162,(R Z4118 u76 76),(R Z7272 u104 104),Z162⟩,⟨Z1256,(R (R (R Z5010 u76 76) u96 96) u124 124),Z1256,Z1256⟩,⟨Z2042,(R Z5557 u124 124),Z2042,Z2042⟩,⟨(R u127 Z3057 127),Z6331,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4426 u96 96),Z7576,(R u65 Z441 65)⟩,⟨Z1369,Z5128,Z1369,Z1369⟩,⟨Z2295,(R (R Z5730 u96 96) u124 124),Z2295,Z2295⟩,⟨(R u127 Z3257 127),Z6656,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u70 Z711 70),Z4646,(R Z7832 u104 104),(R u70 Z711 70)⟩,⟨Z1506,(R (R Z5236 u84 84) u96 96),Z1506,Z1506⟩,⟨(R u113 Z2540 113),Z5836,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3536,Z6830,Z3536,Z3536⟩⟩,⟨⟨(R Z914 u84 84),(R Z4896 u124 124),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u34 Z1819 34),(R (R Z5341 u86 86) u96 96),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨(R Z2802 u86 86),Z6138,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3810,Z7120,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,Z7166,(R u65 Z23 65)⟩,⟨(R (R Z992 u24 24) u52 52),(R (R Z4931 u76 76) u84 84),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨(R Z1896 u33 33),(R (R Z5372 u86 86) u96 96),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R (R Z2884 u24 24) u52 52),Z6186,(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z239 65),Z4178,Z7338,(R u65 Z239 65)⟩,⟨Z1294,(R (R Z5043 u48 48) u76 76),Z1294,Z1294⟩,⟨(R u42 Z2139 42),(R Z5621 u48 48),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3162 127),Z6443,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4508 u124 124),Z7658,(R u15 Z518 15)⟩,⟨Z1399,Z5156,Z1399,Z1399⟩,⟨(R u110 Z2384 110),Z5762,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3324,Z6740,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z743 79),(R Z4732 u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1545,(R Z5269 u84 84),Z1545,Z1545⟩,⟨(R u113 Z2632 113),Z5883,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3616,Z6876,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),(R Z4008 u96 96),Z7200,(R u34 (R u1 Z44 1) 34)⟩,⟨(R Z1074 u86 86),(R (R (R Z4948 u48 48) u76 76) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u34 Z1930 34),(R Z5405 u86 86),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u113 Z2947 113),Z6230,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4266 u86 86),Z7390,(R u15 Z309 15)⟩,⟨Z1316,(R Z5067 u84 84),Z1316,Z1316⟩,⟨Z2223,Z5671,Z2223,Z2223⟩,⟨Z3210,Z6516,Z3210,Z3210⟩⟩,⟨⟨Z590,(R Z4552 u96 96),(R Z7705 u104 104),Z590⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z5182,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5791,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3434,Z6762,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z761 15),(R Z4787 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1630 u24 24),(R (R Z5303 u48 48) u84 84),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),Z5982,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3665,Z7055,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4078 u76 76) u96 96),Z7239,(R u65 Z126 65)⟩,⟨(R u88 Z1161 88),(R (R Z4987 u48 48) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2022,(R Z5432 u96 96),Z2022,Z2022⟩,⟨(R Z3013 u124 124),Z6287,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R Z4328 u96 96),Z7442,(R (R Z377 u6 6) u24 24)⟩,⟨Z1334,(R Z5085 u86 86),Z1334,Z1334⟩,⟨Z2252,(R (R Z5715 u96 96) u124 124),Z2252,Z2252⟩,⟨(R u63 Z3239 63),Z6611,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z671,Z4610,(R Z7781 u104 104),Z671⟩,⟨Z1490,(R (R Z5203 u84 84) u86 86),Z1490,Z1490⟩,⟨(R u113 Z2527 113),(R Z5816 u124 124),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3496,Z6792,Z3496,Z3496⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4871,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1797,(R Z5327 u86 86),Z1797,Z1797⟩,⟨Z2771,Z6106,Z2771,Z2771⟩,⟨Z3722,Z7101,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4125 u86 86),Z7281,(R (R Z188 u76 76) u84 84)⟩,⟨Z1261,(R Z5016 u76 76),Z1261,Z1261⟩,⟨(R Z2051 u48 48),(R Z5573 u48 48),(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R Z3068 u124 124),Z6347,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u65 Z450 65),Z4450,Z7587,(R u65 Z450 65)⟩,⟨Z1376,Z5135,Z1376,Z1376⟩,⟨Z2321,(R Z5740 u96 96),Z2321,Z2321⟩,⟨(R u127 Z3263 127),Z6669,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u110 (R u70 Z715 70) 110),(R Z4680 u48 48),(R u110 (R u70 Z715 70) 110),(R u110 (R u70 Z715 70) 110)⟩,⟨Z1511,(R (R Z5245 u84 84) u124 124),Z1511,Z1511⟩,⟨(R u49 Z2548 49),(R Z5855 u124 124),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3553,Z6834,Z3553,Z3553⟩⟩,⟨⟨Z923,(R (R Z4905 u76 76) u86 86),Z923,Z923⟩,⟨Z1825,(R (R Z5352 u86 86) u96 96),Z1825,Z1825⟩,⟨Z2806,Z6146,Z2806,Z2806⟩,⟨Z3823,Z7126,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3877,Z7176,(R u65 Z27 65)⟩,⟨Z1025,(R (R (R Z4935 u76 76) u84 84) u124 124),Z1025,Z1025⟩,⟨Z1901,(R (R Z5380 u86 86) u124 124),Z1901,Z1901⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6198,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u70 Z284 70),Z4188,(R Z7346 u104 104),(R u70 Z284 70)⟩,⟨Z1298,(R (R Z5047 u48 48) u76 76),Z1298,Z1298⟩,⟨(R u42 Z2146 42),(R Z5643 u48 48),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3166 127),Z6452,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4520 u96 96),(R Z7668 u104 104),(R u79 Z551 79)⟩,⟨Z1403,Z5162,Z1403,Z1403⟩,⟨(R u110 Z2394 110),Z5774,(R u110 Z2394 110),(R u110 Z2394 110)⟩,⟨Z3351,Z6746,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z747 79),(R Z4752 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5279 u84 84),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u113 Z2636 113),Z5931,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3620,Z7038,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4044 u124 124),(R Z7220 u104 104),(R u65 Z64 65)⟩,⟨Z1085,(R (R Z4955 u76 76) u96 96),Z1085,Z1085⟩,⟨(R u110 (R u70 Z1959 70) 110),(R Z5409 u86 86),(R u110 (R u70 Z1959 70) 110),(R u110 (R u70 Z1959 70) 110)⟩,⟨(R u113 Z2956 113),Z6242,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4280 u86 86),(R Z7416 u104 104),(R u79 Z331 79)⟩,⟨Z1321,(R Z5072 u84 84),Z1321,Z1321⟩,⟨Z2230,Z5686,Z2230,Z2230⟩,⟨Z3218,Z6531,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z622 15),(R Z4574 u48 48),(R Z7713 u104 104),(R u15 Z622 15)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R Z5189 u48 48),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u110 Z2493 110),Z5802,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3454,(R Z6772 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4795 u48 48) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5307 u48 48) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2738 113),Z5999,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3686,Z7062,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4092 u76 76),Z7246,(R u65 Z130 65)⟩,⟨Z1171,(R Z5001 u76 76),Z1171,Z1171⟩,⟨(R Z2028 u104 104),(R Z5499 u48 48),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z3017 u106 106) u124 124),Z6298,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4354 u48 48),(R Z7469 u104 104),(R u70 Z390 70)⟩,⟨Z1339,Z5106,Z1339,Z1339⟩,⟨Z2262,(R Z5720 u96 96),Z2262,Z2262⟩,⟨(R u63 Z3247 63),Z6626,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z695 u6 6) u46 46),Z4620,(R Z7798 u104 104),(R (R Z695 u6 6) u46 46)⟩,⟨Z1495,(R (R Z5207 u84 84) u86 86),Z1495,Z1495⟩,⟨(R u113 Z2531 113),Z5827,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3508,Z6817,Z3508,Z3508⟩⟩,⟨⟨Z877,(R Z4881 u124 124),Z877,Z877⟩,⟨Z1808,(R Z5331 u86 86),Z1808,Z1808⟩,⟨Z2776,Z6118,Z2776,Z2776⟩,⟨Z3737,Z7109,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4138,Z7292,(R (R Z192 u76 76) u84 84)⟩,⟨Z1268,(R Z5023 u76 76),Z1268,Z1268⟩,⟨(R Z2056 u48 48),(R (R Z5582 u48 48) u124 124),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3094,Z6406,Z3094,Z3094⟩⟩,⟨⟨Z471,Z4466,(R Z7616 u104 104),Z471⟩,⟨Z1383,(R Z5139 u96 96),Z1383,Z1383⟩,⟨(R u110 Z2329 110),(R (R Z5747 u48 48) u96 96),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u63 Z3269 63),Z6683,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4696 u48 48),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1515,(R (R Z5256 u84 84) u124 124),Z1515,Z1515⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z5859 u48 48),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3561,Z6851,Z3561,Z3561⟩⟩,⟨⟨Z940,(R Z4913 u76 76),Z940,Z940⟩,⟨(R u34 Z1833 34),(R (R Z5359 u48 48) u86 86),(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u127 Z2834 127),Z6151,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3829,Z7144,Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3859,(R Z7153 u104 104),(R u1 Z8 1)⟩,⟨(R Z966 u84 84),(R (R (R Z4921 u76 76) u84 84) u86 86),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1866 u98 98) u104 104),(R (R Z5364 u86 86) u96 96),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u127 Z2847 127),Z6167,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4158,Z7305,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1287,(R Z5028 u76 76),Z1287,Z1287⟩,⟨Z2125,Z5597,Z2125,Z2125⟩,⟨(R u63 Z3127 63),(R Z6424 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4480,Z7635,(R Z506 u76 76)⟩,⟨Z1392,(R Z5145 u96 96),Z1392,Z1392⟩,⟨Z2341,(R (R Z5752 u96 96) u124 124),Z2341,Z2341⟩,⟨(R u127 Z3298 127),Z6711,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4714 u48 48) u124 124),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1520,(R (R Z5262 u84 84) u96 96),Z1520,Z1520⟩,⟨(R u113 Z2576 113),(R (R Z5864 u48 48) u124 124),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3594,Z6862,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,Z7187,(R u65 Z32 65)⟩,⟨Z1046,(R (R Z4940 u76 76) u86 86),Z1046,Z1046⟩,⟨Z1919,(R (R Z5388 u86 86) u124 124),Z1919,Z1919⟩,⟨Z2912,Z6211,Z2912,Z2912⟩⟩,⟨⟨(R u70 Z295 70),(R Z4218 u84 84),Z7368,(R u70 Z295 70)⟩,⟨Z1303,(R (R Z5053 u48 48) u76 76),Z1303,Z1303⟩,⟨Z2189,(R Z5657 u96 96),Z2189,Z2189⟩,⟨(R Z3198 u46 46),Z6486,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z579,(R Z4536 u96 96),Z7677,Z579⟩,⟨Z1408,(R Z5168 u48 48),Z1408,Z1408⟩,⟨(R u110 (R Z2399 u106 106) 110),Z5780,(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,⟨Z3393,Z6752,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z752 79),(R Z4764 u48 48),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5286 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u116 (R Z2696 u84 84) 116),Z5960,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,⟨Z3641,Z7045,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4054 u76 76) u84 84),Z7229,(R u1 Z91 1)⟩,⟨Z1141,(R (R Z4977 u76 76) u124 124),Z1141,Z1141⟩,⟨Z1980,(R (R Z5414 u48 48) u86 86),Z1980,Z1980⟩,⟨(R u42 Z2977 42),Z6262,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4300 u48 48) u86 86),Z7428,(R u79 Z343 79)⟩,⟨Z1327,(R (R Z5077 u86 86) u96 96),Z1327,Z1327⟩,⟨Z2240,(R (R Z5703 u48 48) u124 124),Z2240,Z2240⟩,⟨Z3225,Z6584,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z648 79),Z4588,Z7725,(R u79 Z648 79)⟩,⟨Z1471,(R (R Z5195 u84 84) u86 86),Z1471,Z1471⟩,⟨(R u49 Z2511 49),Z5808,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3465,Z6781,Z3465,Z3465⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4845 u48 48),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1765,(R (R Z5312 u84 84) u124 124),Z1765,Z1765⟩,⟨Z2750,Z6012,Z2750,Z2750⟩,⟨Z3701,Z7071,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4106 u48 48) u76 76),(R Z7265 u104 104),Z159⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5007 u76 76) u96 96),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2036,(R Z5541 u96 96),Z2036,Z2036⟩,⟨(R u63 Z3025 63),Z6326,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4368,Z7567,(R u65 Z434 65)⟩,⟨Z1356,Z5121,Z1356,Z1356⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z5726 u96 96),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3253 127),(R Z6646 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u110 (R u70 Z706 70) 110),(R Z4636 u48 48),(R Z7822 u104 104),(R u110 (R u70 Z706 70) 110)⟩,⟨Z1502,(R (R Z5231 u48 48) u84 84),Z1502,Z1502⟩,⟨(R u113 Z2536 113),(R (R Z5833 u48 48) u124 124),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3522,Z6824,Z3522,Z3522⟩⟩,⟨⟨Z889,Z4893,Z889,Z889⟩,⟨Z1815,(R (R Z5338 u86 86) u124 124),Z1815,Z1815⟩,⟨Z2790,Z6128,Z2790,Z2790⟩,⟨Z3765,Z7116,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3864,Z7161,(R u65 Z20 65)⟩,⟨Z973,(R (R Z4927 u76 76) u84 84),Z973,Z973⟩,⟨(R Z1892 u33 33),(R (R (R Z5369 u48 48) u86 86) u96 96),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R Z2881 u24 24) u52 52),Z6174,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z232 65),Z4172,Z7332,(R u65 Z232 65)⟩,⟨Z1291,(R (R Z5034 u76 76) u124 124),Z1291,Z1291⟩,⟨(R Z2134 u106 106),(R Z5607 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3152 127),Z6431,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4498 u48 48),Z7642,(R Z510 u106 106)⟩,⟨Z1396,Z5149,Z1396,Z1396⟩,⟨(R u110 Z2378 110),(R Z5757 u48 48),(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3320,Z6736,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z739 15),(R Z4724 u124 124),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1532,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1532,Z1532⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z5869 u48 48) u124 124),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3613,(R Z6868 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3978,Z7194,(R u1 Z38 1)⟩,⟨(R Z1070 u86 86),(R (R Z4944 u76 76) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1924,(R Z5396 u86 86),Z1924,Z1924⟩,⟨(R u113 Z2940 113),Z6216,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R Z4254 u86 86),(R Z7382 u104 104),(R (R u70 Z299 70) u86 86)⟩,⟨Z1307,(R (R Z5062 u84 84) u96 96),Z1307,Z1307⟩,⟨Z2217,(R Z5662 u96 96),Z2217,Z2217⟩,⟨(R Z3202 u46 46),Z6510,(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨Z587,(R Z4544 u96 96),(R Z7698 u104 104),Z587⟩,⟨Z1412,(R Z5179 u48 48),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5784 u48 48) u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3399,(R Z6757 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4780 u48 48) u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1627 u24 24),(R (R Z5299 u48 48) u84 84),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2700,Z5966,Z2700,Z2700⟩,⟨Z3649,Z7051,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4072 u76 76),Z7233,(R u65 Z116 65)⟩,⟨(R u88 Z1156 88),(R Z4981 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2015,Z5418,Z2015,Z2015⟩,⟨Z2998,Z6275,Z2998,Z2998⟩⟩,⟨⟨Z353,Z4314,Z7436,Z353⟩,⟨Z1331,(R Z5082 u86 86),Z1331,Z1331⟩,⟨(R u42 Z2246 42),(R Z5709 u96 96),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3235 63),Z6607,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4604,Z7774,(R u79 Z659 79)⟩,⟨Z1481,(R (R Z5199 u84 84) u86 86),Z1481,Z1481⟩,⟨(R u49 (R Z2524 u33 33) 49),(R (R Z5812 u48 48) u124 124),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨Z3491,Z6787,Z3491,Z3491⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4859,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1788 u33 33),(R Z5318 u86 86),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2767,Z6102,Z2767,Z2767⟩,⟨Z3716,Z7095,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z163,(R Z4120 u76 76),(R Z7273 u104 104),Z163⟩,⟨Z1257,(R (R Z5011 u76 76) u96 96),Z1257,Z1257⟩,⟨Z2043,Z5558,Z2043,Z2043⟩,⟨(R u127 Z3061 127),Z6342,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4428 u96 96),Z7577,(R u65 Z446 65)⟩,⟨Z1370,Z5129,Z1370,Z1370⟩,⟨(R Z2316 u46 46),(R Z5731 u96 96),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3258 127),Z6666,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u110 (R u70 Z712 70) 110),Z4648,Z7835,(R u110 (R u70 Z712 70) 110)⟩,⟨Z1508,(R Z5237 u84 84),Z1508,Z1508⟩,⟨Z2541,(R Z5837 u124 124),Z2541,Z2541⟩,⟨Z3538,Z6831,Z3538,Z3538⟩⟩,⟨⟨(R Z915 u86 86),Z4897,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u34 Z1820 34),(R Z5343 u86 86),(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R Z2803 u86 86),Z6139,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3811,(R Z7121 u104 104),Z3811,Z3811⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,Z7172,(R u65 Z24 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R (R Z4932 u76 76) u84 84),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨(R Z1897 u33 33),(R Z5373 u86 86),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R (R Z2885 u24 24) u52 52),Z6188,(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u70 Z275 70),Z4180,Z7341,(R u70 Z275 70)⟩,⟨Z1295,(R Z5044 u76 76),Z1295,Z1295⟩,⟨(R u42 Z2140 42),Z5627,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u127 Z3163 127),Z6444,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4510,(R Z7660 u104 104),(R u15 Z519 15)⟩,⟨Z1400,Z5157,Z1400,Z1400⟩,⟨(R u110 Z2388 110),(R Z5764 u48 48),(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3325,(R Z6741 u104 104),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4735 u76 76) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5272 u84 84),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2633 113),Z5903,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3617,Z6877,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z4014,Z7201,(R u34 (R u1 Z45 1) 34)⟩,⟨Z1075,(R (R Z4949 u76 76) u86 86),Z1075,Z1075⟩,⟨(R u34 Z1936 34),(R (R Z5406 u86 86) u124 124),(R u34 Z1936 34),(R u34 Z1936 34)⟩,⟨(R u113 Z2952 113),Z6231,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4270 u86 86) u96 96),Z7391,(R u15 Z314 15)⟩,⟨Z1317,(R (R Z5069 u48 48) u84 84),Z1317,Z1317⟩,⟨Z2224,Z5677,Z2224,Z2224⟩,⟨Z3212,Z6526,Z3212,Z3212⟩⟩,⟨⟨Z591,Z4554,Z7706,Z591⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R Z5185 u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5792 u48 48),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3437,Z6763,Z3437,Z3437⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4788 u86 86) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1631 u24 24),(R Z5304 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2727 113),Z5984,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3668,Z7056,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4080 u76 76) u96 96),Z7240,(R u65 Z127 65)⟩,⟨(R u88 Z1162 88),(R (R Z4989 u76 76) u124 124),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2024 u104 104),Z5453,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z3014 u106 106) u124 124),Z6290,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R Z378 u24 24),Z4334,(R Z7454 u104 104),(R Z378 u24 24)⟩,⟨Z1335,(R (R Z5086 u86 86) u124 124),Z1335,Z1335⟩,⟨(R u42 Z2256 42),(R Z5716 u96 96),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u63 Z3241 63),Z6612,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z692 u6 6),Z4612,Z7786,(R Z692 u6 6)⟩,⟨Z1492,(R (R (R Z5204 u48 48) u84 84) u86 86),Z1492,Z1492⟩,⟨(R u113 Z2528 113),Z5823,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3498,Z6807,Z3498,Z3498⟩⟩,⟨⟨Z864,(R Z4872 u48 48),Z864,Z864⟩,⟨Z1798,(R Z5328 u86 86),Z1798,Z1798⟩,⟨Z2773,Z6108,Z2773,Z2773⟩,⟨Z3724,Z7102,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4126 u86 86),Z7282,(R Z189 u76 76)⟩,⟨Z1262,(R (R Z5017 u48 48) u76 76),Z1262,Z1262⟩,⟨(R Z2052 u48 48),(R Z5575 u124 124),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3087,Z6348,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z452 65),Z4452,(R Z7605 u104 104),(R u65 Z452 65)⟩,⟨Z1377,(R Z5136 u124 124),Z1377,Z1377⟩,⟨(R u110 Z2326 110),(R (R Z5741 u96 96) u124 124),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u63 Z3265 63),Z6671,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u110 Z716 110),(R Z4688 u124 124),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1512,(R (R Z5247 u84 84) u96 96),Z1512,Z1512⟩,⟨(R u49 (R u34 Z2549 34) 49),Z5856,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨Z3557,Z6837,Z3557,Z3557⟩⟩,⟨⟨Z924,(R Z4909 u76 76),Z924,Z924⟩,⟨Z1827,(R Z5353 u86 86),Z1827,Z1827⟩,⟨(R u63 Z2814 63),Z6147,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3826,Z7127,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3879,Z7177,(R u65 Z28 65)⟩,⟨Z1026,(R (R Z4936 u76 76) u84 84),Z1026,Z1026⟩,⟨Z1905,(R Z5381 u86 86),Z1905,Z1905⟩,⟨(R u116 Z2896 116),Z6199,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u70 Z286 70),(R (R Z4190 u84 84) u86 86),Z7348,(R u70 Z286 70)⟩,⟨Z1299,(R (R Z5049 u76 76) u124 124),Z1299,Z1299⟩,⟨(R u42 (R u34 Z2150 34) 42),(R (R Z5648 u48 48) u124 124),(R u42 (R u34 Z2150 34) 42),(R u42 (R u34 Z2150 34) 42)⟩,⟨Z3175,Z6470,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z555 79),(R Z4522 u96 96),(R Z7671 u104 104),(R u79 Z555 79)⟩,⟨Z1404,(R Z5163 u124 124),Z1404,Z1404⟩,⟨(R u110 (R Z2395 u106 106) 110),(R Z5775 u48 48),(R u110 (R Z2395 u106 106) 110),(R u110 (R Z2395 u106 106) 110)⟩,⟨Z3352,Z6747,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z748 79),Z4756,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1553,(R (R Z5281 u48 48) u84 84),Z1553,Z1553⟩,⟨(R u116 Z2679 116),Z5935,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3632,Z7040,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4046,Z7222,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1094,(R (R Z4968 u76 76) u96 96),Z1094,Z1094⟩,⟨(R u70 Z1960 70),(R (R Z5410 u86 86) u124 124),(R u70 Z1960 70),(R u70 Z1960 70)⟩,⟨(R u113 Z2958 113),Z6244,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4282 u86 86),Z7422,(R u79 Z334 79)⟩,⟨Z1322,(R Z5073 u86 86),Z1322,Z1322⟩,⟨Z2235,Z5693,Z2235,Z2235⟩,⟨(R u110 Z3219 110),Z6532,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4576 u48 48),(R Z7716 u104 104),(R u15 Z634 15)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),Z5191,(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u110 Z2496 110),(R Z5803 u48 48),(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨Z3456,Z6774,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z788 79),(R Z4798 u86 86),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u42 (R u34 Z1723 34) 42),(R (R (R Z5308 u48 48) u84 84) u124 124),(R u42 (R u34 Z1723 34) 42),(R u42 (R u34 Z1723 34) 42)⟩,⟨(R u113 Z2739 113),(R Z6004 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3689,Z7063,Z3689,Z3689⟩⟩⟩,⟨⟨⟨Z139,(R Z4098 u76 76),Z7247,Z139⟩,⟨Z1181,(R (R Z5002 u76 76) u96 96),Z1181,Z1181⟩,⟨Z2029,Z5509,Z2029,Z2029⟩,⟨Z3018,Z6300,Z3018,Z3018⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z4356 u48 48),(R Z7472 u104 104),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1340,(R Z5113 u124 124),Z1340,Z1340⟩,⟨Z2273,(R (R Z5721 u48 48) u96 96),Z2273,Z2273⟩,⟨(R u127 Z3248 127),Z6627,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z696 u6 6) u46 46),Z4628,(R Z7801 u104 104),(R (R Z696 u6 6) u46 46)⟩,⟨Z1496,(R Z5212 u84 84),Z1496,Z1496⟩,⟨(R u113 Z2532 113),(R Z5828 u48 48),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3510,Z6818,Z3510,Z3510⟩⟩,⟨⟨Z885,Z4882,Z885,Z885⟩,⟨Z1809,(R Z5332 u86 86),Z1809,Z1809⟩,⟨Z2777,Z6120,Z2777,Z2777⟩,⟨Z3739,Z7110,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4140,Z7294,(R (R Z193 u76 76) u84 84)⟩,⟨Z1282,(R Z5024 u76 76),Z1282,Z1282⟩,⟨Z2083,(R Z5584 u124 124),Z2083,Z2083⟩,⟨(R Z3095 u52 52),Z6408,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R u42 Z472 42),Z4468,(R Z7617 u104 104),(R u42 Z472 42)⟩,⟨Z1387,(R Z5140 u96 96),Z1387,Z1387⟩,⟨(R u110 Z2330 110),(R (R (R Z5748 u48 48) u96 96) u124 124),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u63 Z3271 63),Z6686,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4704 u124 124),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1516,(R Z5257 u84 84),Z1516,Z1516⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z5860 u124 124),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3572,Z6854,Z3572,Z3572⟩⟩,⟨⟨Z941,(R Z4915 u76 76),Z941,Z941⟩,⟨(R u116 Z1852 116),(R Z5360 u86 86),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u127 Z2837 127),Z6152,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3830,(R Z7145 u104 104),Z3830,Z3830⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31512 ok31512)
