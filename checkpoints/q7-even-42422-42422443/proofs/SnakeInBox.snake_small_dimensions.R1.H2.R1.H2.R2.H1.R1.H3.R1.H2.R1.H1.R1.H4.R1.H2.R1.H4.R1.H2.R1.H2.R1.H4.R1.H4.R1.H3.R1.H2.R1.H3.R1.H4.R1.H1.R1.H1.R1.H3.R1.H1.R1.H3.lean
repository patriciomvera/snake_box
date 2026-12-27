import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s13550 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 134155183489116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12416639129) (lf 16846119099) (lf 138551552344160)) (node (lf 1224996691971784712) (lf 63227757764691) (lf 3375385) (lf 981870486714220572)) (node (lf 1286173) (lf 778331) (lf 3375473) (lf 11140849702)) (node (lf 1368229) (lf 16913375460) (lf 1597486) (lf 6789203550022498926628))) (node (node (lf 2483101701) (lf 1126003273486385306) (lf 139104127525053) (lf 12482723856)) (node (lf 86321931657363) (lf 135254360342678) (lf 3162411) (lf 136351656640566)) (node (lf 121508719730829) (lf 1892515) (lf 3359103) (lf 15838576648)) (node (lf 32439284424723) (lf 2007157) (lf 14631067738) (lf 11006705700))) (node (node (lf 1188963496369373188) (lf 1548449) (lf 2105583) (lf 10200924184)) (node (lf 10268893331) (lf 138003407790235) (lf 3227975) (lf 14362001492)) (node (lf 1319055) (lf 7047274567) (lf 119859854393360) (lf 115458116829196)) (node (lf 7852154901) (lf 8121147507) (lf 119859854393390) (lf 9002857882564526833714))) (node (node (lf 42332338626571) (lf 12175328511995280900106) (lf 3195139) (lf 1134990677303492632)) (node (lf 12416393365) (lf 53332555767885) (lf 3408225) (lf 16912449648)) (node (lf 303139) (lf 15906726091) (lf 10469269532) (lf 801722104512135188)) (node (lf 93696104730989123407855638) (lf 13872528070710125199416) (lf 13087146060) (lf 115461338054716)))) (node (node (node (node (lf 1335429) (lf 1098999263142838342) (lf 1335429) (lf 1335429)) (lf 16711622809) (lf 114852675792889672121417788) (lf 702645106632753168)) (node (lf 14161191059) (lf 64327672045651) (lf 3391773) (lf 12482723886)) (node (lf 85837127537679366701088780) (lf 12987084341976450695200) (lf 3539313) (lf 778310)) (node (lf 1400875) (lf 1958119) (lf 13087719478) (lf 9002812838871671652388))) (node (node (lf 11074183301) (lf 8389107771) (lf 9445872513899808129212) (lf 14630469648)) (node (lf 85772108734610) (lf 2039961) (lf 3359023) (lf 117660227125306)) (node (lf 8117414157133615939724) (lf 1990851) (lf 3473791) (lf 9002677717688710758412)) (node (lf 1089973376620322978) (lf 8121131093) (lf 1597536) (lf 6789203551122010554406))) (node (node (lf 5033517067) (lf 140750106329248) (lf 140754267586798) (lf 10201235480)) (node (lf 12282159239) (lf 1126020867820175514) (lf 3244363) (lf 16643981396)) (node (lf 87971266216078) (lf 16577781927) (lf 702645109250031640) (lf 134149814779916)) (node (lf 3825508373) (lf 7986667575) (lf 107214598144054) (lf 1062947375842639922))) (node (node (lf 9887797112474035109892) (lf 59929625469003) (lf 3383707) (lf 10469605404)) (node (lf 1946378259) (lf 53332555702301) (lf 3514795) (lf 963870383332311094)) (node (lf 1368227) (lf 16846250187) (lf 878301993364799516) (lf 828743702276407316)) (node (lf 1107986675685277862) (lf 1153058410315284664) (lf 13087146068) (lf 134153036005436)))) (node (node (node (lf 1597575) (lf 67623924883483) (lf 141304224719085) (lf 981868287690473488)) (node (lf 14161240211) (lf 1531287651155091538) (lf 3490079) (lf 786478)) (node (lf 85837127663781805736230924) (lf 1892581) (lf 3449251) (lf 15838576735)) (node (lf 102266058326154) (lf 16846332147) (lf 13087752250) (lf 828752498369429540))) (node (node (lf 4764803079) (lf 16980091067) (lf 1056863) (lf 16912449552)) (node (lf 1237015) (lf 50033349713947) (lf 3359031) (lf 138550948364346)) (node (lf 221207) (lf 7852597349) (lf 107212852920336) (lf 9002749775282748817420)) (node (lf 3825623077) (lf 139104933028069) (lf 16644595832) (lf 6936804531906789441586))) (node (node (lf 13624254603) (lf 680003) (lf 8658034801) (lf 136349643374616)) (node (lf 31337759285257) (lf 53332555817037) (lf 3359063) (lf 138552827412566)) (node (lf 6509830173) (lf 1621357445551800420) (lf 10201096216) (lf 90169885884436)) (node (lf 7852236837) (lf 16577781975) (lf 107214598438966) (lf 12348604472))) (node (node (lf 10470137994) (lf 1495254456089550860) (lf 3293449) (lf 10469769244)) (node (lf 3959644179) (lf 68725718556701) (lf 3228003) (lf 119853210615884)) (node (lf 1315106069256880132) (lf 68727060930667) (lf 981891931620196380) (lf 111060607123476)) (node (lf 1515577) (lf 8255332411) (lf 117660831187030) (lf 13556842570)))) (node (node (node (lf 1335443) (lf 138001394393267) (lf 141304224522429) (lf 85767544340496)) (node (lf 1946361877) (lf 12618104422856248573974) (lf 3326245) (lf 12214435894)) (node (lf 88521223348365) (lf 1876131) (lf 3375485) (lf 801722100888010760)) (node (lf 11142328850567594852366) (lf 16577880243) (lf 1335380) (lf 9002857874867945439268))) (node (node (lf 91269532598407) (lf 516155) (lf 909407) (lf 85772107743256)) (node (lf 5838675991) (lf 138003542139083) (lf 3350935) (lf 786508)) (node (lf 778255) (lf 16443613413) (lf 107214597963792) (lf 8117396131735627300876)) (node (lf 4094058517) (lf 136355885498596) (lf 107214597963822) (lf 828760194950823986))) (node (node (lf 13624500363) (lf 1468229558381068294) (lf 2105597) (lf 9150404799263056248856)) (node (lf 10268893333) (lf 68725718605909) (lf 3359067) (lf 917600)) (node (lf 10805813401) (lf 7315742763) (lf 837753098071392280) (lf 6789203541226405904404)) (node (lf 1499191) (lf 66528306077753) (lf 13086916684) (lf 129754720993336))) (node (node (lf 3154255887) (lf 16040681615) (lf 3293453) (lf 819740899725983772)) (node (lf 12550643867) (lf 14832844956) (lf 3211625) (lf 778248)) (node (lf 56628540203047) (lf 138554371817700) (lf 1135014318951071772) (lf 129752305074196)) (node (lf 8120639513) (lf 16980599003) (lf 119859854573658) (lf 14093713490))))) (node (node (node (node (node (lf 1106053) (lf 15838576744) (lf 1106053) (lf 1106053)) (lf 136901614297241) (lf 2072701) (lf 136352529055856)) (node (lf 10134659219) (lf 47834460741651) (lf 3424537) (lf 85768350105628)) (node (lf 33537050976269) (lf 778327) (lf 3457393) (lf 11409285162)) (node (lf 1515687) (lf 1957999) (lf 12214255651) (lf 6936777502612443775012))) (node (node (lf 2483134469) (lf 1126002723126591642) (lf 9445872513900345131228) (lf 622608)) (node (lf 86321931657349) (lf 2040023) (lf 3195179) (lf 138550679928886)) (node (lf 6936696433977169445004) (lf 1990891) (lf 3383707) (lf 1098999263142838280)) (node (lf 63225878437907) (lf 8389566579) (lf 14631329882) (lf 129753378816036))) (node (node (lf 2885787659) (lf 2105533) (lf 2056439) (lf 100065759117336)) (node (lf 12282175639) (lf 1126020867820241098) (lf 3293511) (lf 14630469716)) (node (lf 1269911) (lf 7047274535) (lf 13087014928) (lf 120955675049996)) (node (lf 4094107685) (lf 8121147479) (lf 13087014958) (lf 134152364916786))) (node (node (lf 15944059559941) (lf 12175328519691862294538) (lf 3219847) (lf 10469359644)) (node (lf 12416458905) (lf 68725987057749) (lf 3440993) (lf 138555109113976)) (node (lf 319523) (lf 15906726059) (lf 10940022812) (lf 9002812830075578630164)) (node (lf 100617327796375) (lf 16712130805) (lf 138551552344140) (lf 120958896275516)))) (node (node (node (node (lf 1597573) (lf 1098999263142936668) (lf 1597573) (lf 1597573)) (lf 16711622809) (lf 139105067245789) (lf 10200743952)) (node (lf 12013723795) (lf 51132995624981) (lf 3522845) (lf 622638)) (node (lf 85837127663781805736280084) (lf 12987084341976450695200) (lf 3252619) (lf 13556768842)) (node (lf 32438747488267) (lf 1657395039200723052) (lf 12482723875) (lf 6936804524210208047140))) (node (node (lf 90169886736517) (lf 68723570860061) (lf 9335178535360133824700) (lf 786448)) (node (lf 83572884127876) (lf 16644751512) (lf 3457327) (lf 12483035194)) (node (lf 270363) (lf 1990819) (lf 3506559) (lf 6567779557548658819084)) (node (lf 1089971177395601554) (lf 8389566565) (lf 1335408) (lf 6936777503711955402790))) (node (node (lf 9597722763) (lf 1597507) (lf 8658067577) (lf 119856968712216)) (node (lf 14429905047) (lf 1126020317460381850) (lf 3391821) (lf 16912449620)) (node (lf 1318945) (lf 135255904018598) (lf 878287699444989976) (lf 6567779561946705330196)) (node (lf 7852204069) (lf 16712130775) (lf 107214598209590) (lf 103366441533496))) (node (node (lf 85771370446980) (lf 51132458688525) (lf 3178761) (lf 10469670940)) (node (lf 1946378251) (lf 68725987057693) (lf 3539297) (lf 1116992771199991862)) (node (lf 1400995) (lf 16846250155) (lf 107212853313564) (lf 9002839851673342902292)) (node (lf 1107986675685277846) (lf 2056315) (lf 136352529055828) (lf 13556596806)))) (node (node (node (lf 1204363) (lf 94905178124558541550665754) (lf 141304224719069) (lf 83569326358544)) (node (lf 14161436819) (lf 12544308438262509879316) (lf 3522847) (lf 917550)) (node (lf 86322065875085) (lf 1925349) (lf 3506553) (lf 16375513183)) (node (lf 128655344099490) (lf 16443662547) (lf 622627) (lf 9002839860469435924516))) (node (node (lf 4765048839) (lf 139100906021021) (lf 1007735) (lf 963870381587218448)) (node (lf 1677910035) (lf 104576584825608357357961242) (lf 3424567) (lf 688204)) (node (lf 221199) (lf 7047258149) (lf 1335312) (lf 6789203536828359393292)) (node (lf 3825623061) (lf 1135043461982863588) (lf 16912449571) (lf 101167015591986))) (node (node (lf 11476787339) (lf 1663171) (lf 8658034785) (lf 138548666662936)) (node (lf 10330428900450345598996) (lf 68725987057755) (lf 3408215) (lf 14630518874)) (node (lf 2214797329) (lf 1621361843598311524) (lf 13087473688) (lf 8707601874500905631764)) (node (lf 7852236821) (lf 16577650871) (lf 1135014320695902262) (lf 111063023042616))) (node (node (lf 85771370446980) (lf 1958091) (lf 3326217) (lf 10469900316)) (node (lf 6107389979) (lf 68725718491165) (lf 3309923) (lf 119853210615892)) (node (lf 125355399856260) (lf 68727060930637) (lf 107212853477404) (lf 115458653700116)) (node (lf 3825655833) (lf 8255135803) (lf 117660831318102) (lf 129755928952906)))) (node (node (node (lf 1597587) (lf 846779546229620890) (lf 139104664527069) (lf 85768349646864)) (node (lf 46731190542357) (lf 16577650899) (lf 3162407) (lf 12214501430)) (node (lf 103914386137229) (lf 1925351) (lf 3391869) (lf 12348489736)) (node (lf 11142328850567594819598) (lf 16846315731) (lf 1597524) (lf 111061680865316))) (node (node (lf 13745036271623) (lf 516151) (lf 115457138689183988937637950) (lf 702645107840745496)) (node (lf 3691175955) (lf 121510733373595) (lf 3547567) (lf 917580)) (node (lf 86441664369572614215221262) (lf 15906676901) (lf 13086851088) (lf 9002839847275296391180)) (node (lf 7852236851) (lf 138554908754148) (lf 13086851118) (lf 8707691962986127622194))) (node (node (lf 7453250302387237781643) (lf 12027736550504384708614) (lf 2105593) (lf 837753101091291160)) (node (lf 12416393367) (lf 51133398294557) (lf 3391835) (lf 16643981408)) (node (lf 1319069) (lf 7181262891) (lf 107212585041944) (lf 6936777493816350752788)) (node (lf 31339772698647) (lf 13872528070710259515496) (lf 117660831105100) (lf 134152767569976))) (node (node (lf 1171595) (lf 15973564558) (lf 3326221) (lf 85767544733724)) (node (lf 14698127515) (lf 138553297944732) (lf 3178861) (lf 9396019212)) (node (lf 10847144912192639614982) (lf 15906717924) (lf 376867) (lf 134150351650836)) (node (lf 1515703) (lf 16980598971) (lf 1135026965952036954) (lf 134154512400466))))) (node (node (node (node (node (lf 1138821) (lf 16375513192) (lf 1138821) (lf 1138821)) (lf 1515673) (lf 68727732019293) (lf 138551552344176)) (node (lf 10403094675) (lf 1089988771729391762) (lf 3490073) (lf 981870487116922908)) (node (lf 51131384569877) (lf 1585337444088922204) (lf 3482023) (lf 12348809272)) (node (lf 1515685) (lf 7584210991) (lf 12215148598) (lf 97867541135396))) (node (node (lf 10000375941) (lf 1548349) (lf 9445872513900345131196) (lf 688144)) (node (lf 702645114753925252) (lf 1761433) (lf 3244331) (lf 12482871354)) (node (lf 8117288054694580748428) (lf 1925315) (lf 3408255) (lf 81373255860236)) (node (lf 102816619585683) (lf 68727597867093) (lf 786467) (lf 134151425392676))) (node (node (lf 5033271307) (lf 1515681) (lf 2056431) (lf 102264782405656)) (node (lf 14429659287) (lf 990912328639266970) (lf 3342663) (lf 786516)) (node (lf 1269903) (lf 6912794663) (lf 13087146000) (lf 9396092940)) (node (lf 4094107669) (lf 8121147447) (lf 13087146030) (lf 909824986230341682))) (node (node (lf 42332338626565) (lf 15772377291) (lf 3293443) (lf 100066027552796)) (node (lf 828750302635278484) (lf 53332555767837) (lf 3473761) (lf 963870381587464246)) (node (lf 352291) (lf 16040943819) (lf 10469531676) (lf 6936804515414115024916)) (node (lf 135801968418983) (lf 17249018101) (lf 119859854393428) (lf 12617318460)))) (node (node (node (lf 1138823) (lf 1531963) (lf 139105067245757) (lf 819738698689216528)) (node (lf 14161207443) (lf 64327135158293) (lf 3359007) (lf 688174)) (node (lf 85837127663781805736280076) (lf 1585337444088922144) (lf 3375481) (lf 14764728412)) (node (lf 58827831894059) (lf 1657395039200723048) (lf 12483584058) (lf 101166076067876))) (node (node (lf 1543577607) (lf 8389107741) (lf 9445872510601273245884) (lf 917520)) (node (lf 85771907383428) (lf 51133398278219) (lf 3506479) (lf 12483166266)) (node (lf 270359) (lf 8929278100447367282850) (lf 107212852977692) (lf 6789140486433576091660)) (node (lf 1089973376418857106) (lf 8389566549) (lf 1597552) (lf 6789203553321033809962))) (node (node (lf 10403029131) (lf 581699) (lf 8658067569) (lf 10201333784)) (node (lf 7896026202252887867526) (lf 1810525) (lf 3391829) (lf 14362083414)) (node (lf 2214830105) (lf 66528037642343) (lf 10200834072) (lf 6789140490831622602772)) (node (lf 7852204053) (lf 16712130743) (lf 981891933365026870) (lf 8117414170323392626744))) (node (node (lf 85771370446980) (lf 59928551710733) (lf 3211529) (lf 117658213859356)) (node (lf 3959660571) (lf 68725718556749) (lf 3162467) (lf 119852807913548)) (node (lf 1466531) (lf 15772246187) (lf 107212853379100) (lf 103364025614356)) (node (lf 1107986675685179542) (lf 8389615707) (lf 138551552344148) (lf 115462277578826)))) (node (node (node (lf 1335435) (lf 103916399648939) (lf 141304224719037) (lf 1134990677302771728)) (node (lf 1220629) (lf 1531287651155091476) (lf 3178789) (lf 16643981358)) (node (lf 103914386186389) (lf 1990885) (lf 3187075) (lf 9395339272)) (node (lf 128654337392778) (lf 16443662515) (lf 622659) (lf 103365099356196))) (node (node (lf 11208351879) (lf 16980091037) (lf 974959) (lf 6443139088)) (node (lf 1677910023) (lf 104576584825608357357895706) (lf 3359035) (lf 14362001484)) (node (lf 188431) (lf 7852630117) (lf 1597456) (lf 801717704183922700)) (node (lf 7852204083) (lf 1135043461982863588) (lf 16912769148) (lf 828760192669122610))) (node (node (lf 13624270987) (lf 1728707) (lf 8657969249) (lf 7896026202248525037592)) (node (lf 10330428900450345598984) (lf 53332555816989) (lf 3424599) (lf 14630649946)) (node (lf 6509830169) (lf 1925227) (lf 107212584632344) (lf 9002749779680795328532)) (node (lf 7852040213) (lf 9150697582724241866934) (lf 107214866874426) (lf 120958627840056))) (node (node (lf 10470137988) (lf 1663119) (lf 3178765) (lf 136349911810076)) (node (lf 10537361555) (lf 139103053766813) (lf 3342691) (lf 1117010363386036310)) (node (lf 1368103) (lf 13429788191944845590604) (lf 107212853608476) (lf 120956211920916)) (node (lf 8120639543) (lf 16980599027) (lf 1135024766928781398) (lf 134153975529546)))) (node (node (node (lf 7158066364012550996100) (lf 1126003273486450858) (lf 139104664527037) (lf 376848)) (node (lf 5704458261) (lf 14430134423) (lf 3227943) (lf 12214599734)) (node (lf 121506572181645) (lf 1990887) (lf 3416479) (lf 13556596744)) (node (lf 1466419) (lf 16846315699) (lf 14362632278) (lf 115459727441956))) (node (node (lf 13745036271621) (lf 516143) (lf 2105595) (lf 6715317487938654404632)) (node (lf 5838659603) (lf 138003407855819) (lf 3162439) (lf 16643981388)) (node (lf 1319067) (lf 16443547813) (lf 13086916624) (lf 103363488743436)) (node (lf 3422855189) (lf 138555110105316) (lf 13086916654) (lf 9002839868166017318962))) (node (node (lf 1155085) (lf 12175328519691929477186) (lf 3162371) (lf 9150548914451132366872)) (node (lf 101715631349909) (lf 51133398229021) (lf 3318163) (lf 16912449632)) (node (lf 1319065) (lf 16040960235) (lf 107212585173016) (lf 97866467393556)) (node (lf 30239992635415) (lf 13872528070710259515448) (lf 119859854393420) (lf 9003002001051137835064))) (node (node (lf 1171591) (lf 1728595) (lf 3457297) (lf 981870486714155036)) (node (lf 14698373275) (lf 16913244316) (lf 3244397) (lf 9932890132)) (node (lf 12282290311) (lf 16913375466) (lf 1335342) (lf 8117513229723985657876)) (node (lf 12416639129) (lf 16846315739) (lf 13087146080) (lf 14764802140))))) (node (node (node (node (node (lf 1204357) (lf 134156257230956) (lf 1204357) (lf 1204357)) (lf 2039993) (lf 114852675792889672658288700) (lf 1135043458626453624)) (node (lf 12013707411) (lf 1089990970752647314) (lf 3375389) (lf 12214255662)) (node (lf 51131384569869) (lf 1585320401457348640) (lf 3506545) (lf 12617244732)) (node (lf 12349391012) (lf 1958123) (lf 12214362166) (lf 8117369123332002562084))) (node (node (lf 11074117765) (lf 4094124061) (lf 9445872513900345000124) (lf 14362001424)) (node (lf 702645114753925252) (lf 16711868569) (lf 3309867) (lf 12482936890)) (node (lf 8117414157133615939732) (lf 1925283) (lf 3441023) (lf 8117234002149041668108)) (node (lf 837769598262853778) (lf 8389599349) (lf 1335392) (lf 9003001990056021557284))) (node (node (lf 2885902347) (lf 2105529) (lf 2023663) (lf 10201169944)) (node (lf 12282159251) (lf 1126020867820241050) (lf 3162443) (lf 917588)) (node (lf 1237135) (lf 16040911015) (lf 702645107102547992) (lf 129751768203276)) (node (lf 7852236857) (lf 7986896951) (lf 138551552344110) (lf 990889780730970162))) (node (node (lf 42333143965709) (lf 1053962173196812426) (lf 3482023) (lf 102265050841116)) (node (lf 1269787) (lf 68725987057741) (lf 3490145) (lf 963870382258569270)) (node (lf 1351843) (lf 16040943787) (lf 107212853067804) (lf 101165002326036)) (node (lf 828762948696850582) (lf 16712114361) (lf 13087014996) (lf 129754989428796)))) (node (node (node (lf 1204359) (lf 67623924949035) (lf 139105067180221) (lf 837753097467133968)) (node (lf 12013756563) (lf 64327672045589) (lf 3440927) (lf 14362001454)) (node (lf 85837127663780156267462668) (lf 106994141370981130044981282) (lf 3424633) (lf 852063)) (node (lf 10994736881380117200906) (lf 16577896691) (lf 12482797626) (lf 8117396144929766834212))) (node (node (lf 2617319431) (lf 12685107357) (lf 1056887) (lf 16643981328)) (node (lf 85772108734596) (lf 67626072694859) (lf 3424565) (lf 136351925076026)) (node (lf 778273) (lf 7315726437) (lf 1335363) (lf 90169349013516)) (node (lf 4094107699) (lf 139104933028083) (lf 16644333688) (lf 9002839863767970807850))) (node (node (lf 11476770955) (lf 614467) (lf 8658067553) (lf 10201464856)) (node (lf 1253401) (lf 53332555817045) (lf 3424597) (lf 14362214486)) (node (lf 2214830097) (lf 66528037642341) (lf 10939990040) (lf 6936714443421567451156)) (node (lf 4093943829) (lf 16577880279) (lf 107214598307894) (lf 9002857885863061717048))) (node (node (lf 9463480452) (lf 59929625468941) (lf 3227913) (lf 119857237147676)) (node (lf 6107144219) (lf 51132995575837) (lf 3195235) (lf 6443139148)) (node (lf 1351717) (lf 1941613) (lf 963877533110681628) (lf 9002857866071852417044)) (node (lf 1107986125593821334) (lf 8389615675) (lf 981902379597906006) (lf 120959835799626)))) (node (node (node (lf 1597579) (lf 103916399648923) (lf 141304224653501) (lf 10469212176)) (node (lf 1946329107) (lf 12618104422856248672278) (lf 3195173) (lf 16912449582)) (node (lf 121506572230805) (lf 1876163) (lf 3219847) (lf 990868890009567240)) (node (lf 1053944578863022218) (lf 16577880275) (lf 1597516) (lf 8117414159328276348964))) (node (node (lf 11208417415) (lf 138551150198940) (lf 974943) (lf 119853210615824)) (node (lf 3691192343) (lf 121510733439179) (lf 3506491) (lf 14630469708)) (node (lf 778263) (lf 7315693605) (lf 13086605328) (lf 101164465455116)) (node (lf 4094058533) (lf 138555110105330) (lf 16912449603) (lf 8117396152626348228658))) (node (node (lf 13624369291) (lf 1468229559387742274) (lf 17249050873) (lf 8043600154838469885976)) (node (lf 101715094462613) (lf 51133398294605) (lf 3490135) (lf 138553095848026)) (node (lf 6509830161) (lf 7315742795) (lf 837753097467224088) (lf 91269397528596)) (node (lf 11363716797751540088852) (lf 2039929) (lf 1135014320964337722) (lf 12348883000))) (node (node (lf 1171471) (lf 1958031) (lf 3244301) (lf 138548935098396)) (node (lf 10537361547) (lf 16913244378) (lf 3178857) (lf 119854284406874)) (node (lf 30239724199943) (lf 138554371817700) (lf 1116982328255512604) (lf 9932963860)) (node (lf 66524279136281) (lf 16980599019) (lf 119859854442586) (lf 120960372670546)))) (node (node (node (lf 872488965) (lf 1126003273486450842) (lf 139104664395965) (lf 12214255632)) (node (lf 5704491029) (lf 16577650839) (lf 3309863) (lf 12214730806)) (node (lf 121508719730837) (lf 1892547) (lf 3539325) (lf 14764703752)) (node (lf 3959873587) (lf 16309182643) (lf 14362894422) (lf 120957285662756))) (node (node (lf 1188959098322862084) (lf 1548473) (lf 2105591) (lf 702645112269930520)) (node (lf 5838921751) (lf 138003407855771) (lf 3211591) (lf 16912449612)) (node (lf 1319063) (lf 134156258156708) (lf 117660831105040) (lf 111060070252556)) (node (lf 7852154917) (lf 2023543) (lf 117660831105070) (lf 103366038880306))) (node (node (lf 15944059559947) (lf 12175256454401242972170) (lf 3187075) (lf 981868289167409176)) (node (lf 10805780629) (lf 68725718605853) (lf 3375457) (lf 16643981424)) (node (lf 1335331) (lf 16846266603) (lf 1116982327987077144) (lf 801722102230433812)) (node (lf 65424633258023) (lf 13872496543863466164280) (lf 13087014988) (lf 111063291478076))) (node (node (lf 1224996691971784716) (lf 50033618231379) (lf 3522833) (lf 85768350040092)) (node (lf 8043618171440365453450) (lf 794719) (lf 3342701) (lf 11006631972)) (node (lf 1035927981061849222) (lf 138554371817700) (lf 548910) (lf 6789167521225479897124)) (node (lf 16711622839) (lf 16846250203) (lf 136352529055840) (lf 129757136912476))))))
set_option maxRecDepth 524288 in
private def p13550 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8e41f784ec87330e741cc440987de1022454c15501a6120c271830c914f03f420082c69117113c44548a585d60432248c4990921228e06582a091430f0c1ee40f581ea048a048c73f04c61fba046c091011a052206ac45302aa035244fc04f113b0d8c0ca4879846621e241fc0f9107d226e1ca83b8913303bc16d847c89bb019c0a784dd112f206c03f44f185fe02e4278830c912b00bc0b1489381320534085489182a21372412c19f1049223e17181551115223604381a691172194284c509080d222612a825305890c2e175830a910f03c41094839831e00bc00084a6812f025c41c48858a122192441c31306460ee2440c33b103d21fe26a84e290fb136c27040f781ea03dc00e487b81f604a243cc0f9106d21de0ab830c88cf03cc1f9846689ff10fc221842888f711ec27f4875879e11221ccc399089121ce0ad87fe90e300a440f486f88c6125a436c079070a11fa435c44f10c9217e05180a10039146e28d838a81ab0c3442f80d490d3051c0724867818e07b2426c401059520e6074810a8a570f2405f82988a3f0094036448789b2121a245c48b0a3d0ad607982b48a53030c0f6452781f60b22292c4e70959148e1c080808a43043428ec3f710c9146e285830c8a2b03bc1f6827f05651446432850b89ce141a284c50b09c11416431881b010113c623284de89d304ec279447f80fe0e2c23f850889bb113c17588648977024c1cf81ac890b0bfc242446785a2119a096c3c3025900fe010803e8613114c18444b986022132131c26d09e1064e0b4819284af08f441c4199847a06620c7c165031d093e127826282f7093412b416382c605ea0cdc23d03350986127826084b3093412c425b849a096a15ac3010569123625d848c88ff12ec23f413b89d204ea24cc4b9093111ee25c847a88e712e4239400189ba000223cc4dd08f1140e28285028957141425544cf8a22133a257c511095d135628884d48a17147428d44db8a3a136a266c51d0999132e28e84ca89db148c27644658a46119226cc52309b112d629184b48963148c25844c98a16132223bc50b08ed124e28a849288bb145422e443b8a5210ea27ac525087513ce295843a89df149c21d44ed8a4210ea187c4ef061d124e276830e892313d4187448f89e60c3a09dc49102751236249813a8913123c09d4465891a04ea000c46500011186230800088bb1174000430b82a20bfc18584e10a3a1224076810b0a360fbc20384df0a4612d40e082138472084a159c30105650a5e181829685330c0c14c425f849e097a12ec24f04b9219617f8308860b0bfc182430785fe0c1a42cc16b10b1218e0ab88329053094c41448258472209240cc2f5103106460b58190832b05ac0ca43bd82da0ef20bfc16902fd065e0b58196834f05b40d341ab82da06aa0d4c16d035106b60b681ac84cf094c133428784aa0a1a28bc16d0a2d047e08f80a890c3034c42fc4e309071444241485d822a052226bc4e909ad12ce28884b290b700d40a4485980a6065242bc0c303d50a1612a828490ab03b408547f7851a1fda3fcc28d0ff104b62298303109a09fc26c84db0a46147426f84d3061204b414b485388a621461728847109f0544275810b091712ec245484d81e60fcc13f82b2843b0fec10e479d8f3a1d44145879e861b0bfc186484b8186079a424c4e30a1f1444287484785fe05441728308850b0e7c04982848937009424d4845827a050c072434986920d1c224484382b20392420c25501120a1241fc3fb043d20f622c824890770954142447189ba11c241cc079033520de1fd82208fff03e4094417382ce0cf40b9474782ca010c0c7473f8e861d1c134873e89e309ac3ff44a982ce009c0b944a5883e0eda23ec09f02150f1e22c84288313055c22a82ff070a08f403c820d09be13942918505091a12a4290847d0a0620d40cd807f01020e2c1c68189068600bc021801f06b20cbc0c784a7094a1374285846509e21274000830f02f602ec1e3813b0876039c1f58220906b0e1411e8079033120ce17f8455061520c635c83730db9078611d81e0905f148c25443f789c20fd628e848880eb0fdc1fa832c80e301c40028074905b04cc03f482b87f20bd4214482980a2099a273c4e909cd20961f980f30425145e1cf8093035500fe0b0803f09a3125c236c51708d912062688523090113f628584fc89f70f4c06581ea890b054409d8309091a148c26f40af890a13a428940a9815e001c054449b809e01aa042c08501060522216c353104a126a215c42b087a10b2261c49f097b137426144a189f6128222fc45f0979209e25e88258a2a13da3abc515094113e60c0875688c7118c27c44bf88c612fa263c375098e13ee28a84fa9047145424d48218a16129240fc16702e5207604480ac903713941c0c50508f90df61c0831306f9031e06480c7003920661fc881581f60b1a234c0790101119e1c28455060201e40ab830b09be1394234846709b211f428182b500fe09b41c543bd810e06aa1dbc3bd062a0eda3e9c7d504d61f4a409c7d304da1f620b8c141028a04a20b0c16102e120464098811102a1e640d887c09027204c0e381af03861e2240bc43d01f2087a40ac1b503961e0a408c8111027204c0dd81d10f01204e3c981b70f7920463c587b1037e1f3a407c035006e0522406c0250159) (ReplayFast.packedGroup 6 0xcbc3d043d3875e0ec4196436d88b22362186c157061907be1e981ee856f0adc049430f88f2236a141c15d107d0946018834104a2007c197816500860d64187848f097e0004141825a85730da415c826680b301641b6819492a30e4414342bb8576045c17c487f90fe23724a7c1bf03a207543ad4489891206f40e787c089131dbc0db876288db02dc244846c821b03b4115810c928b116c4a24941928213ea4a6c31306460eea42ec085015602b406c885c899b08ec05b848c852b219414a84cd09c1252e188831d077504c611481309293116c4a4494381f6149c17a8127128604a2285c38508aa142c43b40cd819a0522490c7c3037a1dea1bbc325062e0dda44cc3cd03d521be07b81228c1b0d641ba447b88f622ba286c60d033e183a258c33301c621bc451413183ea067c1e283ef026214344904131896212d4098488b85d60544445448785b6226424384b889a7136c269494983fe24224a3c0fd07fe0a14200821e928b08240ae8248909b0fe416543ff81fa21321fec3fd07fe0cb21adc2ff0ddd0126180804906b6093a4a1c051004a01ba1abc05100dd097e180825e84bb0c041ab825c82f70c0c0bd425f808a097a078c45f04b5011e3ab8047031e03c422e417d801e05f40d3487f898a12640714299925221fc14c4937875e0ec41c3492b879a1122303c3cb07d117ae407817e87370e640d44397872e17b41d48606872f0eb41d385ea87230e6c1cb8448871f0e441c78448924f0cf41dd4509889e0b8c1d683ef0a120c12483c0b9125521de22a8876907f030c072412d859e04b2236c1f708d9008e19b80228a4f0fe4293412b87a604aa3a0c233107d1bce2f985f904fe17a216ec2dd05d21bca146c28d0e81144622a851107150e7e19983371005024e1cf80928fe70b54376479b83ee24da373c3c30dcd1cfe229892683c3114c3cd89068263078409882128a43055c2904263874a0b8c44540918e7e0244131826f0fe5148603382e90a41250625d84c6806700cc0b1485b8eca1ec40de878a806f00dc42d817e8127024c14344d189a20102319c3c30c6510261758408927f0e540d54037806e2402374c3c3078a1ba249ec1b90f7924ee3e7876503821ec2373c3c50dcd2406222844112010136026804b0291085e0478217034d24061a4817e87130f0c1c44073804a2404039493985ce2192452c2d501de121228ec2eb0a3a229249ac1f91269034e05b83c501a524de05b83c5015d042e178810a909303b4113847c8a330554475440782d205b40f4436786ce240a1efc84907bd0e2645583ef04561464203438787120e1a394c3a9013e019c3944935813a0ea4057458984aa167c2638588922b153c2a9832c8b6316bc2d8832c8b53169c2d4832c90c3055404d8861108d10be1f980f305650f8648a8649013e18e21efc3e1085e0f7a474c45307520b84474493385c20b8c35f488582aa02dc499448b87da03bc085c4070916042a204c885081123a647483048867055447583a50866223a293c2f50a4d02be05783dc861b114c186493390c20c1a0f7c0cb03dd0a5e05f8296922b026448a484f909e2192498c1ff07d124be11881ac925b113c171886488db02dc0f0446188da1182495c3c3053124a622a830c819b021406649238d960b9c359481390261cda095c0cb03d904460478922821f043c095811090a7027c429430b889e0c2a493c3a711d20c32450c3a7114124961e288ea9247085c0d644b382aa0f1405b8453061a138c069c4830966143c0f080d303820f72490c44b074e0f7248fc3c5016e13a248ec45302aa0c3248dc09d01a524660908070922f1b2c1d386c8922b0274335479b90920c32397c79b04da1cba488c3ad07521b8a278c15509e123ae22588ea914b0544452488f889e223a185c229061524360a8890c912f055c44b451585b61452184c2ff06110326064891091cf030c4734913810a02b20f0c3c503c104960a1813f024924460be81ec921f0e640d6490d85aa21923bec27f05b61df21c3c3870659225e03c889710c5242e02b82bb04cd24260ad8248920f114c45040e38042038a482c11b0151240e02781949177059419788ba9203004c05248f38672107447948ff878a13b228dc4550a35008e011816087b70f6c28784ee91fb00cc1a2825891f702e40aa844f10c2219247cc08711ef0e540d648f5867a12a2479c395077523c622a88630a17142c1c648ef867621c2476c40101fa0882475c2ff05c60e9418488e990920f72473c20103d9065e0d68323032d23961fc82c286c70d8c1bd40e38666058206dc0e301b60522471c2f701f60bf2470c2f705fa237e07d82ca91bb0d04018825891b70d643a348d987f6109246bc3431129228e1a08352898f0f4c4514261808a0d5c13684c704c123561f384a491a70f9c1db48bf862622fa468c1a70352001c18a881e919f001c009806c919b004c003806e919700bc02048c9866e00840b0435186820d4223cc4a708f222ba463c3931075231625e848e891312cc244431b86220c6c1bd48c381722284057c0af01a523060188040917f0c8c1da48bd8006003c05548bb86b2124a268c4d102c122e61b0882882f70d040bd48b789fa0dd245ac395035122ce19d84a8916300a40b948af808601a212dc3410062096a044c089015522b61c2838a9157)) (q (ReplayFast.packedGroup 6 0x184154800b06520c5c192831f1229005e20d837e80230a8c030400b83e2002c008831f02fe0b52005c06103e20ca418b83cd08b60fa41dd8061079a07c422d83e9054604b4067832900360c5c00b800b04a609544af80a700d606b440f8899028604fc4268249083a107c04886810f3a07242b585dd0efa176a131c38504c50bce222842685ab0c5c005897484c705d40cd412d84aa094c1ff81f100c2116c09682af04c60b542b682fb05e614d409980790b12171c227848485f7018422d8329062e0f341dd83e885e707c4096806108b60abc131856d06520c5c192831f12c6172c05b85a904aa094c1ff82f30bf6229422a860485e725a42d142b1879a07b2157c22f1211098e0f8812d00c2116c19483170776098c1e683e884c707cc194801b035607c409683170776033c00580a70ba615a41d6809b0ec606c440f8754825b018422d8017064a0fec1188249027a0654110407782ba07f403b40e782ba01de22c823104910186030859680db0f1409640618b360184471825304aa039c2ea83ff0bf20c0416b85ff0bfa098c37984c70ba208ec1e2830509be13ac03682af056213b41c1827b054a151403b855d02ae1332036c59b01ce095412980610baa0ffc13186f30bf20b5c263806d0652006c3f782f703561d02131c0e70bfa17fc2cd825504a601842ea83ff0bf20b5c47183a9060a138c267829080db039c12a825300c217541ff85f90aea166c16b801700160be4036854500ce1d0a073c06104a609541a280e705f20ffc2c840e781ce018400b832512c21642073c59b11c60ca418b83b306ee039c1d28373100d039e1a2806104a609542eb83ff05ed01862cd859701ce0ca418b80610766238c1d282ed1002165c03082fd01ce238c1d28329062e0ecc129826306ee0b0e40387f504da1d22131c12104521fa2128c1530f3504b60fb851881cf018407385790bda04b417b8396825b018407385791112238c300845305fe0b3409685ef0472171c18284df09da0e14302412d84a609541f583f311be17ea073c25100c2040409682fb04c60ca418b83b311c60b0c128822b11c6112c1f780ed0bce0544204851d06de017407342c3874a2002128c061025a09442f1426384c60bcc17785ec84c7178c17885d884970c0c1c4412d80c20b0c1f5806102020c5c00b8325001601b41bf80e780c2040417e88e304a625ac4a9809102a2178c115826280c304b44ad82cd109a039c12a88190472238c26d85730a62114c0ab886509d6159c03082ff04aa13c4266895c80c3136c12a812d103214c42b3857302ae238c229895b059a2194272838109be15ac17f852d109a039c11c824b0a960a942b78465010201fc016806100ca02f4230c4610081136e096895b059a238c26d84f50bbe114c0a8884709c20fd442444f589b6005c096800b04aa2064036884d01ce238c194801b062e0ee405687290a86089c42944db825a213407388e30bce176429e8453044e14821a2c317002e0c94005825306f6241a13fc27f052d0ad626f8304825b17fc11c88e304aa09442ec85df0bc20d142ee853b025a0bfc16783f310c617242ed425191c6095412885e90bfa17e42e28545025a0bfc079807902ae17cc18684c709d6174426682a50ab909462ff823911c6094418083f30a2214fc2f385c312e6150c21d84f505ae01e41c0850309b60e2c15a84b904da17c403f82a502a6156a288c0f307e60c042ff823911c6094c168830509d6139c28884f307060e1413d85bd0a6e01dc09681570b7216fc26682a50aa914461e183c50b72119c29c42518472238c12982550bca17dc2e085cd0a820b8417f830500f2142c1c28157112e137c2728511105e13b41c0826d03320fc404087eb04a21fb22e6c25507860f142e645c9898e137c47f85c891c70ca418b8325063e16c2161c25304aa0b2c47182c2904f209c4514975903e061a4b5c2530122177a2b3c0790acd241e03780908bdf09541e185ee90ab08bc4b5453f84aa0f0c1e2853e8b1301e42e145818456215229cc2550a7112160a8886509d60bfc2c0823d00f2121426680b90b1117d646e89068bdf0f142fa45b984aa16e426385be8b9b17bc26385cc92e70e142e1497184622512247c0ef091d25be033889692db0f340f4496b81f2086a4b4c44f114916ee08d806a868b0e142dd4033868a00ca4b3c3e912cb110c21245f58ba6131c2fa4963847608f42dc4961832a21e2426c25304aa21322b8c15700fd14561758151089e145443e886485ab15c416a85788b9f253c244453f8b9e131c2f845398a72131c29f460388a60c122ffc9610bfe1154301496188a2114c2fe495f82b608d441e42d585aa18024aec569098e15ba16ac2d50bf51e1e3d38787036a1e3a4adc25304aa23922b8c57105be0bac2fb45718ae60b4c2b8410b813e0eb4085495982ae02044abc38109ca21da4aac143027e049a1cbc95506520c5c1d983971001255644489550bee0b5c2ef495591120b8416785dc911303ec444495384a602442ec4681862e0c9412986810bb11e8e1b985108e5f1cbc3d148d986720dea3c4c78903a212223c4c7890eaa06ec3a547898372074c3c442bd88920af44a8468186f6024225fc6ab02621a72247c15105aa213a23cc2d105d20b84340435f86ba0d7c224439387260a1a1cfc39f0f46) (q (ReplayFast.packedGroup 6 0xc2c3524511827e048a26dc15512350cb609d832c873b0e7426d42c588b20b12284c453108d11b611d846c808f05940234253845e094a243c227090d08a611485088a0b073c0e8876a8a0303b4449428b85161fea18fc407063d13d6047814889d320043fb8288811b02344a842838506112226dc2190351134e16c86c488f30fe422443d1888a10a216cc9331245031e16c86d280b7050c02d80c685b703f437886ef05b619fa07ec47901f90d2e1e8834a896f1cf413687de8967054c30d421381da084a254c09d013e18ea24bc4e70c0512461c8883a855b116c156448b871e0ee418883d486930d242f540a7805220740534489888608640f541c18f261e040e0874c890b115c495428390ea0f441414417878a07d439f400b80160daa011c3d90045103e1c8808d107510261e2865486d30da42244401881e105c22443ff82b2048a1fec0d901be05221f6c837035a079a0c8c04f04aa0642053c0a705f104b63ef87e30eda04b43f043e5828a050409343b5888610f41f440178672005a1d5c7cf03aa1d921d1c38f05050e660e6879880df0134037438781ee05221bcc08700390d461cc81aa857f0afc224432b868a0b22194c05704cd0c9e0a088688643173c1c3874e8633004c05542d382260522144c7750ee60a243bd42c587f608c421342ad879a24c214bc3ef0456222a12dc15b01f208bc091421f840a257a10dc49708c60d42107c903062612a20f0c31d0771077e32781dd0d3d067e36582d30d8505a617182cf0dad057e0aa81f903c104b6156828b0dd903f607e82e50fe503f633e82cf0cf502b6191831506f502961e482968047209c12d401981fa1004476821f00b2145c1ff40158e5a1cec0df87328013005405283e50276090c11f8019055e08d409680a502da059c0118009058a07040ea878080470c64193837907ca02941f680150afa05b40b3815f02d216142c6852f0b6a067c0c683a307561e0439987a90f7605e42488022803304ec11f8015014a0f9400c8231015a1632096c16d0f7a16140cf858c803304ec11b820d003102b60b681670b0a067c05687bd0f02042e0ea875881df11341b988ac815f11d44574015802a0cac18c83270642086c2d840a5802a0cac0b68319064e05a419081f1014a25b42d840a5814a07cc2c240a5802a02940ef854e814b0cac18c8327064216c200cc533027608942d5858d025a08bc11885630b6a053c077844d0215005600a81f103ea07e40b681690b0a212c2a74015827608fc00c40098276005400485ba803300641d4859880330f94299816d02ce1ef43c981bd0ed605b400c8169001202bc052884b027608942d585850ac611440cf814f0b1a04b410782310b6902be1eb813b02da05a411a83290b6a07bc42581e70a9e16741da844b0162054c05743ed82da059c0b587ad0efe06fc3d74329827608d4117832887cb0c6419583e507710fae22a838c87cb059c0b48207030d0f4e03c837e878f0ba44b743bb89ce21da085c3ed02161662096c58d025a16821dac32b06320c9c19083c3079216c410d8584865316d41948584876703f420088a7050a087a1cbc8b904ce0da4214438982b2211409143878f3207043c1407d80fa00721bfc1570a090dde462825886d7111c22083e8868f0b9c3d142d585aa006a005c00b07a50d1600583fc865b002c43740f7801603da18fc00b10cd0bee005893685bf002c1c342dd8016217a03ac00b00e9031e00580c6803b002c00e428380160cb213fc2250f1108760fe828284270544427420f85be122a069c1f501a5082e17782dc806f0d1c01b41e980fa00e20eec1f9096504ee0b6816b041608742c6820b0276257c0ad89430afa08f41958319064e0c84103820503f614cc2d585a10b6224542c28079070a0c0417d401188aa0042056c019001202b209dc20f0275076e0a888328277158c13f85330b4e05440b6816b041608742c680ed02d216ac0f485850276067c3d5413b83d21614105845908aa15f41c2807905fe05b40b5821d0b1a08f41958319064e0c840ee813b016e076c48a82050f6104ee22a82ff08ca04ec26f8501096e218c1c58213059a0dbc1f58428841f05b40b5820b043a083a13fc20b0afa14cc2b185a70b5620d41c28455095a20bc273850110c624341c582cd0b420dbc1fc83c6843705b40b4831e8417082c0f48584841709fc195816d0032059c18c816b001220441da845b128a242412480a5027a086c105885b03e6153a13fc205040e0c6419583b502da00640b3816b001209fc3c480a510aa082a13fc5b5040a081c18c832b076a05b40b5827f10aa0ca62d781310b1909fe0b6801902ce0024052827f074e253c2bb855f01321d3a0f4c16d02d207ec0f481e7087e04fc124432582b621ea18fc1ff12d90c5e0ae883c841f16341138562841716d4114858c83bf059c0b4820a83bb083c0ee81df09d108e611c82fb87e603cc0a98451123d0b5626984b88417082c0c342c582da059c3ac81bf0e9909fe0b6816709121e62096c0fd0259095610f821b06d6240a129c0f910aa08841ce843d035607ec484422387c60f94224412d82da05ac2008222814f0b2c16283f905f90186104895e8023055c436400b86520c5c192831f0b52018400882a90b5a1154005859f0b36154c05c809d1151006e1e4827e8017) (ReplayFast.packedGroup 6 0x137c41784eb05ce02ec33b844f0aca158433183850342142a173c67105ce19ca09ac4e5026a148a05dc6170ce2100c0aa85650ac219cc22a887709be1394275882f0702140c22e8663061e0e1445682570a1620d419788d701760d6424e837f116d117633886170cd621dc2718483071b02dc0f984da8707122c1db430f88d2198a12cc2a70cd9068605d88ac82c719c40d081630c2d068630b86750ce60e34154863882c709640a9866300f219cc1c185650ac20bfc48e851b0a16137c272834d105e0e0441a82570ae202041bf804306b2007c0178069061e11d4411845d008e058c0d0846c84b3198c03c867104b215742b842598c72198c03c86730706111c0ab82a50cda0c3428584e309be13941a684d5105e0e0412b808102ea00bc00f804111ce11ac332845f04b214aa1c6c15508aa0e0c2b2856110ee146c26f84e509d620bc1c08503071a198c05dc32f02aa0bfc11e807904ae20d42b88081005e0d0c1ac801f00860d4c27b882308ba011c44a80bb09190196032867286ff19cc173863900cb03bc33b806505c219aa173c1dd06fe198c173861686ff08140fd863903ba1992173c91d09ca0e040aa8079010200ec33284df105e138c26a83850a16066c1a6817502c604ac24f866d097a17d2032c45305fe1594067815d0c2e055c43284df09ca20bc28182050ce620f43318231047a01e444b8835115a0e14333837f00ca066c4788343005e0a94020866d08d60f0c45d83f109d903be30b82e7089e055c43284e50a0603bc331444186c223621e8c359031d05ae22083d080a70084268401d814602840b5801d01ee014a084c14f00ce0422150c2a10555141622984550dbd0cb6196879489a711042228424872f0e5c26942c182760cfc2a9405780ae0b0422442f185e20b94171867685e31b74178867089d31cbc40981cb05850c4619d837a85830b0413341e186220782047c395011d0cd62748805066a200a274c32f0662201a105c20b0f29074625b82c303a21cba25bc4b70fcd09be3a2880304de1ff225fc53110b206aa204c3c50c650fb60a6853887bb0f0c20443ab8e421c74136871486f30de41f3851106f3081c1bc439b897e1b6a1cbc2d905da1b72037c071004a01ba1bcc23f00e90dde210807486db1f6c0df87b286c70aa41db408381560224041435f81520a22194c22f10e50bce118836c82db05b41bc424d849a0dda028c051072d08e611c865283d307a40e942d785d61b12165c0f7025108e637186a303ba1b720d5c1ab09d206a2041c0830541016e02d81ea82e3019c3124107840a0c5a03ac07506fa041c0708316820f01d408380a8827b055429b408f835606a4047883680eb0df422c8107063602b400482390676207c1bd836300ea001c1b0835f084e05c40c283d500120cec41e813d05f20a6c1654239815a0df408281d303f606ac0d48013011e227441b417183f620f409e813f03020fb2083c37d043e041c0b88025119a02aa100c201107d05c608388b3020a041c46680ad06fa06b444f8878820f041c10f837c820f0df40ad895f03f6250c1be815b020e05c41798129065209ea083c37d015a041c4af83bd0e8207c4477809506de0b341d582d70d221b4c355862b0db2193434e8079070a0c0411c42d788a60c14272850307360b5c3d283a90d8e22b434643ab8d42194444286da83d30ef44084107820e0df40c2895e820f074c0c18411005607a408341d383a60e661ee83ab07321d3a1d5c1c7038a1d520e9c3ab0a0a1e4c0e9874c87bb07240e181cb0edd0e762ad893a869300a4489429d851e069a10bc39d042e0d22046c29d05360232196c76d03aa1fa216bc1d1036e1f0a083c15b065903f622983dc80fb03f416b810680f701ec03e42f388820bca2b5c6e90dd60f2437a45439216150a2b4c1cf03a21dea18cc00506310e6e3ca87bf037e1fa21c8c1a7073609dc14742db87222102083c0fd020e0b6a16bc2db05ae0bbc34244c3812623b425d4033898600ca194c361065101be08c806e8a7b14f40f981f90d41159e390826f0e29158e35e81f90c8d0d1640287f90eed0b2e1a282ca85ab1a6435a86a505aa1ada146c725051a1d222afc62b00ce19c22aec81b0619156e2ad81cd036a1d6a2adc76f03661f02029c05307f9155613282f88aa701d4212454f919e20322a5c0d90a3f013428f42bd85360af22a2c395124e061a2a1c2750291150620682228a7f0d94414453d8c8607d4328405b828e016a29dc73d0fce09bc3f141bb8376074c3ac4539829e184a29bc15702a2182229ac7d90faa09bc39b45338f0a06d43d2441b8f661e340df87da801f106c1be400d801e0032243c6230d6a19a435b86b30d4a053c2434531851e06aa245c40d0916112207fc41f05f902360468148801b003407f880e8a230ce405683b889eb0e1428d44e9811e08821d5c3ab0f150c8614781ac84ff116c484420b837a1efa083c20b0d05041613f83208207040c3a181050e49040e08381030ee910460a18510851f022c27a428b88220df2042c08501550a262748289051e0a2a297c7690f2206f43dc452d8e4a1de41368770811b0afc046447986ca099a1f4c45707d10da622c847886cb0d941b4451d8fa61cda15bc2ab09f60adc2634411867210441af837a8a331e143a881b90f29145e35f86b90cd2)))) (q (q (ReplayFast.packedGroup 6 0x53436f850507521e6c0fd869e82171b842278157059a0bf443284e30906042c32781170dbe0e942278157013a0a5208bc229071a1ab434f822f1291042e08582a90dbd042e0ab801d02b6105c100869e81f70c0435d40f7821606cc0e581b481bb05c41ce40d789521a32051c15b01f60c9401c81268143095c41c8198810b113c09984dc80f70b0c29681cd102501be06e80d70a3d015628781388093159c38f4039823200740128085028e01ba01ac1f7076d0076070801d014603640508009006a01ec1fe40358012051401c80f6803b05f400e821f05520edc0c081e902fa060400e8035043e0aa41db8159063a17ac08b813a803b0564124843d087e087c05180090a52032442b803501ee0b7400e8049098604a402a88e083bf0e1c405417d80120284051815900f6217209dc0a302b2204409d87ff02f9071e0fd81de83770a3c4414171838e06ea02bc36500ad059e0b38170838307041b6408d811a103a10ac21503a5067e1a881e5033d06d60da81cd0e9506ce3bd87c30366042a00ac23f002a07041878730866b0c043174331889e24e2131c07910ee137c4178263030d0c3e0da872a86070774343428f815204d44a64023851e008a0efc6d903be1b7a0c8c6c90d8a1a6c0ee864882db244448b41138936013c089816d0321086e3b6821b10b50c06033806485ff0f840548766857f0edc134428f83e207043c34219831221da0e3c1c7038a1dea0cfc4490432243a007c00f06f9031e063819f0d8909ae1ee86590792197210ac215021509a61d6877a84bf07c44af425d8816104c224402b80560974054421b839206cc3c140218c5e187c010862a80d7086c248895106560a6c15f404d83920d8201ac0d901be0134004830f00d600d416e425d87fa00aa0b9c23f072a24bc003825d04820a3c0b981e504ee03fa0b9c173030d097611888b4849f01c40fbc23503ee0e540d4815b08b207ec12441f783ee0c4c1ca83fb12be056c0fd84be83ef226c09ac3e712bd005e00b8134837f005c266417b802e0f6a0b1c017115504e600b84ee826f005c232412f802e1232092c01709e5047600b84ec81ff10542068448816f104420f812480a7115c0b1404981860d5a011c7dd0f1e06fc3db402188a6182c0aa80b703ee008c2718309004218c4024806510c21892024c23502b6250c31482cf0c4900861e280208047114c0aa80d2804323ac31240178e12005c37c82ff098a130424c84c9004204bc38880230e16014c46486fe8047005c011826900921c3438180ff023a083c38386fd039e1bfa097c017025e008a010c01700460084097c33905a604e2010c6f905fe1304264835b08be13dc2628473002e10dc097813708621c4412e870b00a61bfc01083370e1e230449a88a2808b157c35c40178df61c24387834102f6131422f8473093213dc00b8711065e1be400f80e30dfe06040c288c106a61c0438281f70065005e387817b00460ce400b82d30e15005e01184c109920c04022825f049e09ac1aa80170e190bfe46e870e80470bfc38983030e120cd438786f902f6008c26287050932038c0c286fe85ff1c4c181870f0e121be4198802306f21c1209cc05d06de01c41be8439060204bc09c843105fe149c37b847f0c6d0f2e19d82d287470df414583e8870f1c8c3d382e710110dfe103827e844f089c28041c18362072c3e1410b838224840df810a86f71284306437781321db2086c2eb02a222441fb810c86eb06c40e4876086c3072c3bd435782b20e1a0d7c1c3035e07143a5433d83f2228205dc0bb00c90cce1a1833284db09b440142f187b21dea16bc3c501f90b4e1b0837a8597204c1d580d10a590af61e2869e833708b435f4121870a066a07fc12101fd09b63f8826d0e8a0b2c15e811d0eee073c48c87e485971fc413487fc857b1fc413487fd0fe209b43d08745057a020c3bb42bd8fe209b43a289190fca06140e287d681270bd4049425182a20fb2035c02500d60464169405b880e016a10dc2bd092100ce01988fc826704cc29041358476112c1e2843a81ab04d406a413b8276056416541619102061a007c00f06ed03c603282f105ae1b2a029c02706ad00fe018802100a6058401f84b10436054c24a8451118603c20b4c45104a1020e041811b81b201ba041c54f0236061413f8909087e009404182aa818f05a406386dc866710b446b41a387e2068c443432d91ee074a08ec11d0a9d0c3e06f854a84370ccc10d80e285cf0ccc018805284570f341f440698086208423b84fd11b601a4115860c84b31f5c38d87d110fe1e320ddc1bb127a1daa11bc5251069080e1ef891c83c310fc4b241a18ad20cb20b8c1e1067a0e8a0b1c3b5084503be103895e817f0bd41fc8459046a109a05dc1710d6501fe17782e90d890196338867301de100c05f8675017618e430b815712521394281838109be20bc22a80650cc60c3c41a80790a1622b41ac807f069e0dd400f847a817f02ec31c861702ae24a426f84b509b20684332823b105e115417f8163128a089407782310cce20943378369077e0f2c33680bf0cc60e1441a807909da084423240ef8cee03bc33441a1817618e40b180c3040606844a2845b1256122411b41a1817618e40b1848507f60fe433586670cde0b3c25c8258817719c40aa86730c2e24a427285030702) (q (ReplayFast.packedGroup 6 0x1040904005807a008413a800504e60974003818701b6091408c82aa807b09cc0038126804309cc209838f12160c4c00383b8800b104c20f8005008a001c16683a1020e060c17f8563056e008418080d2800b104c0038273016a220c485841f012e099c17c8005002607dc02d80ab030602ca01dc01b0d721a2c31185930c8e00061c28079047a055c494895909ea142c00584df09d600ec01e882f106a095c1ac80430002011e0238069015d00060df813711ae000424f406980f201a2020c02f008101a607680e9014101061ac8043003e0104230846b08de1d5c249806903460f42029c00700a50026103800700060212003c00700120f8c047854107ce02341b4813500fa05a2047c3b1075e04fa004c135055202a2003c3b1103e0f8c004800308ae02341d78005000e00a401383e3026a10a41fc828708f202440328103025902361d783b1027e102c111407583122192035c173011d00e601c880c80b700741ff4045800620aa015c0030271006606780b8802b000c11a84591055003e11d8124801b05440a7862a8017255c2b8400386fa002c20e83790006050441e40038016000c220827a80170df4001800b088610fc18d8379001a0aa411580ef0102003c00a842705f202b41bc80a9003206a406e401588420904046835e801f02041bc822b028a05042f5883d030e058421080a90676001c0358288801b0df41bc895f001e0df4001800b031e0c6c0568379001a0cec47782d303020b144408007035a09ec0a28147064e05340f383d5053601f414480bb01a21922006c37d00ea00340c7800300160de40c38241001e0b1400a843f03ca0e42006c36f00ca011400d815109ea1874033868a80170de41d1828b080201d2001c37d06ba0c44223828b06360de400580750322003c222818f015a061c1628241032609cc13b8321001a0b24472814303d605fc001881d01ed003613b8447001a24040f5805b028600aa0c8c37912bd063e1be837912be01c20bec3350d7905d60f7818309f5015622583c300aa0cf20b8c2f10ecd04be11e8079025d03ae46a83e701c203ac1db80a903760c644158266812f0bdc414809705f105a63ba81690f1e07143cb4169839e07243e64167849e1d0403840a3836e1d7202ec3a100ba01c4466813501460b3417a8393054a131c069c01b00420644069864d0db61a7404e816881a7006c28281571252225c27186870d2a034c32040a386f208fc0b5807100720f9413d8071047e091c0518050812f04d444140098012025a035c00900d5002e004800a82b30024141414d80120caa09fc00905bd04f61178817055d04ee3c681d50fb5035606a891c81a31c9c39c80d10e2d04e63a0823303ee10aa089c09f0d650096012811282670cb4059412781d602d644181668167086c0d78767039e06e43c04001816602d40004125878a049208cc29f029104361b5860705b5042e1c78926821314d428e83cb04b103fe04e826881d7104c1db409785f603fa040c09705521924040801b01521b14075887709be20bc10383e10ece07cc33c81090d1903ae1548081012e0a8c36280a907c2006c103868d0ece115432483d7047a0e1403c83bb095a141c12b883502120e2c1f58359065e0d0c08584f101d603b40c7835308c6128a085c1f30dc90426156838508b6095c0ba82b112da04fc124817312da151415640978d1a020400d86190c6a018c35940818c4a0aa4362801b06fe08bc11a84550c92054c1eb82a30d1a08f41c2807909ea142c43b832f0d961a9c36084df09ca0fbc417811d0702095c1e483330101018e1e3862480bf017c031882f07ea025c0504101815202fa07dc01d108501be01c806f00e5031620182be817f08b41bb40b984a204f4259409b803a0e22042c45712cd01b6152828480c30fdc2c0401b8db21aec00d86c705de0184327809b029a040431680fb060e138427283f5070220b4084401b80c2193c03686cf00ca021436f80c50dc2097c09a80bf12be1b6436a81ff0d3e1b1c05c84db0902006a062c065010a1b7c0ad845b00c2193c36383ad018a07c412482af044a1ab41f7888f0db1031606280610c9e1b1c04e806d0d9e23ec36c40c5818a1aea042c0850db1031617686c6810b01b436783c300c2193c05c815508a624d4363407782aa21941fb822680c31b1c03b80650db2018411782350d5a08a4370406180ee019435d806d0d9e251436f83c30c5a1b640ab801d0d8e0184370810b11d625540f8884280ef1b1c316806d0d9e040435d80fb0db201dc370810b0a2a021408686d5044a0ecc35640778c5a053c363806d0db20b9418384e309c2143c1fa815d10921ab403b8231107a25c42b581f1024e1b7a036c6d90d8e0464032806d0c9e031415386de818b0314036864f05ca18b40ab850909c20fd442486ad0462041a093c3a901f90186030895f0dbe07c40fe82bd11d10466062806d043e193a062c6e1018a0b8c36340c58d8e1b8406280650c5a113c0ab809f022f0eb414a40c580da193c3168157018a07c410481fd0dbe1a7c49286c6818b01b4327801d018a210a036c2a3019e071c36c82a30dbe247426f882f0c5a055408b895f0dc20464363806d11d61a7c1df8435019607b40ba82570d25045e08b811983f20a8c36f4117819e0bfc10380cf05fe019436c86c70132) (ReplayFast.packedGroup 6 0x25403280f1112205440304017870a0a941028017018603ec03280f10d8a1b7436d86ab0d9a0e94226824a802f0a9435586dd0c561a7403c83ef089a0e1411e86db0b4a1b34373800f002e135c2558121106a1b140bc8177031a0e940bd852b014a0d3c140824c804301e41c2886311e20f4c26f832f069a20bc25a8021106900ae17580748047182c1c2807906e22244175830b09be138444b83d30aae156402f4019804600fc118869700560aa4320803f004608bc34880190d1a113c171809d022d008e3488045004601241bf806502021902024c691008a25140114045807e00ac02e8696805700ac348403f8d1201240228691007e1a5a022c641043e041c03282250d22006c0768455008a1a32024c691003600ac22a80030d12081c0248053059a01dc02140498d2e1a24348803f84521a32015c02b0d2900d604c81f9007900ae01580230d2d00ae30e802b03f200d40328099007a07ec181403d800a1d9a01ac45302ae257c0fd868d075202743cd8686805700d4015821f00c900d603e868c8047187434a8023006a00f400e80470d1204c4343403d803a087201ac15700360e9c015891d03f2057c0ee82030e7e138c06a834f069a0efc21a83c1095e146c1b8868f0d0e15fc2bd80cb03f6124c0f58495033a038c0eb809d0d1900ae015868c80470194011868a8053001410e40238036019c175815706621384265837304e10016011811b01be00740018005005221c41a4881d062600f401a8275012100d600e80df0692051406c8543014d001601180e1003a000c03282a9054a046c06f80d9019e00d4043806d007a01fc01f8049000a012c20c805b09d20aec13c83fc80b7067c0c3404b800607442aa8542800b0be425288f9000a251a024c1090f3e070c0e581df02e6016a01fc023003a019401a806d007a01fc154836302da0bf4400403d8046007403282a901be038404a86b9004a141417e819b0a2e123c45386b6806b008c070804b0046038408d8003003a019415480df019e02541b1802500fe00d42528316806b0424024826f0f3e06c417387c6804b1acc35c883d01ce1414172822504261a92011c023040e00ec011818506f20e7c054806f03e20254012811f007a0eac25b81d10e5e09b41d088d3006a00fc0db84030f8a1f241308734807b009415580a90632008c0c28379057203ac01e833f048e0bdc132827302b10096054802300de0de4048803d02da0edc1cb8800804702a4012895f00460edc0b6808506521f6c29e80030ac60adc161408580460aac054895f02da0edc3ed89410a79008e054895f004a000c22d827f055e047c01182ad116223e401d8109009209bc1cb879f036221fc3e34023815209fc08a811f08b60abc04082a30006257c0ad8025117a03340118029116202241da8815018e09d404882d4804702a422d82af111a257c45e8085076a04340118815018d02164a5817f030d00ee2ca803a81071b6c0ab862e80e708dc43b405d8462002202cc09f0189013e4768059128d00c60fd812a805b118401680310531012e20d81c10a65011e00a825a808307243b6403981ee0c9c14e4005800a0bf2013c95f02b6009400a827f121210fc21e8047004e207c47a8181062a037410783210356012c18f402580de020c08d890500e609fc4af8039010e0edc4084015802a08bc038401580e203e400a81fb048e0954466835106ce094a00ac07101f20abc21e8221041e01c407c82af087a0884481843f027a0dfc00a805d009e03240d288bf004a0e64020405d80e203e4157843d0442240c191813d077a01c407c82af087a0884481837f002a22fc0e94047876e074a00ac45904620fec001816708490046323801b0c9a182c2a685510022055c22a8641070a0d1c3298235002a192c168846700ea1912008c60b060200441b9865300ca0ba40ed84e107ea011c328802b0c91011e0328009044a0f8408740118c160c04008864080570f5c155807d075200ac02e86090c7e21dc271850f008e131c31e405d80560f5c047808b02ea0f5c0428095012e00ac047808b011a024c1df82a1016e01744af409384be23a4323408d87521f0c286825f00060c34271850f011a03f2045c4c70352069c1e7808b0541023e04b80030e8207dc179402b812e0284047802b01261d02047c097014209f400a80ab02ae023c32f865b059e10bc43e83088157114c307861101e60b3c1f982b309b20ad2047c3a910ee138c267850f008e023c16782908143025c042807d0752182431f85470a9221dc271850f008e18f405084bb02e90286118821901ad025e1d480a10c16025c27184cf04fa191c17082908143114c1d484c70c8607d416b851309ce025c30a82e30609025e0ab8877125a1982042c08505c2191a047c95f002a07ec32b408d87ae09ac22c823512be0614269818306960b02042c3d70752114c18284e3099e0a4c13e850f008e0aac263864280fb114c04f82e50752054414a404783ea0b5a021c009046a0192017c257005e010c00f804680d315144b6405b80e214ea02bc091090d01460b8817d0519011604f8850808303dc10a8196807b00f40028040807b08d400a845902b6000c0f084d3007a015c23c812300b60c62020c003046a13fc0b5801508b2056c0288057025100f6001823508b200540f0853e8043))) (q (ReplayFast.packedGroup 5 0x4cc06e818103da2342009c0190002000c00a827f00ca08b422d82490296251400d844d000a02fc3f3864d0aa2153401580228003006c00c8385047a004c0c08403001e000411f8243003e1b6c00b803500620194157839a803f054c00d8385068e007200bc6db0d9a00d402a806507de0abc3554013880600640078001047e006c13186db074e07e41db8016800302040028013047e090c201800300360064007818101fe027403488f5021600f413981f305961a742c185870001004e0408005047e006c20180030032003c131809d1062004a00ec0cf0075001e003822a8027004c3a9401780261e4a00ac1850026001411f8015002e234c0fb8518802f00141238245047e04140fd8047072100560c28013000a08141f087508027005400e8015000a007c0108011002607e400b4013803e004c3d9401d800a004c00e4021803e004c38d81c90e31005e2588016803f06c40de8766802f004c3af81c90f69005611f8005002e004e00f801500420f9c4698883004a24fc0358013032900960fd801e804305bc00281a0803f001400a801f0ece073c3e54015800a00840b988d30042009400a88cd11ed009601088f302de0e54088817306c6061c1208243042e003c0f1814904ea0b2c01d4021847e05bc026813b0ecd005e0b78016803f070c020401d82de0dd42974017802e073c105401781461db2008c005001e004410280e7005211640ae821f054a0aa40838003002e00640728327108a030400e8021081e019400d801f004a018c362402580e2027c0288344804301940018273003e01c403d401f8226009200ec41f0706103446388f5058e09cc02b4017800a211401c8383006e061a007c0110552006c0078017003a007c032401d803a011a00fc6db040a00a434e81f5007a027c3624017801e006400b820d0032008403c815710ee002c039895909ea137c1ac8747003e20bc253812108e2232a010c015054a08143128021045e001402c806480431894313809b009e019428a8628802f08342d985b70c6201e40ab82190a16002c03984f5045e0cbc1ac874706020dea007c019070a0a9411e801708aa003c35886d10b661b8c2db8631078601e40ab8877001601cc4ac84df0316007c08e802d042202f409b400f8032005c22a8385054a08f4007858b0d52163c31086af10ee01e40ab800b0786137c1a384f5023a1014010400f803200fc1528205008a019416c83ef08aa0e1401781570106187c24b800e805f03ec0588455070a0d1c43584df09d620bc0b1804900f2002c03983d3025e05940c68595005d0126204862e808b05b414b403f840a0574061820101f6) (q (ReplayFast.packedGroup 3 0x4001862f000a18c44af8065006a0042002c001000618bc3158011002e07e411284330c49000e00d80010c56115400180050c620024029804300ba0894166800d0c42219407684e107ea11f40404005803600641c280010c5600440aa83470c45000600280190022033c03c801b070a00540008007001621dc26f801d105e0c0412b895f04721b8c0ec81f900661f42003c6db0dba00d44af8064800b0f5c00c801102a601e400a800100360014040809d0ece07cc003850b09ea2564197833309f2098a003c6dd000e1a72000c00100260054201800f002f100c00280bf00ca056c4848047004e10fc20880f5076e) (ReplayFast.packedGroup 0 0x2a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13550 : (runProg 6 (evenMask 217) (s13550,get4 s13550 0) p13550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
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
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h26 h34 h44 h84 h86 h88 h90 h96 h102 h104 h106 h108 h112
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u40 := (R u104 Z2030 104)
  have u103 := (R (R (R u104 (R (R Z2080 u72 72) u102 102) 104) u112 112) u120 120)
  have u100 := (R (R (R u104 (R (R Z2082 u72 72) u102 102) 104) u112 112) u120 120)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u39 := (R u103 Z1977 103)
  have u111 := (R u127 (R u103 (R u79 Z2447 79) 103) 127)
  have good : Claims4 f s13550 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7765 u34 34) u98 98),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u84 Z1428 84),(R u127 Z3166 127),(R Z4720 u112 112)⟩,⟨(R (R Z378 u24 24) u40 40),Z2086,Z3432,(R Z5173 u106 106)⟩,⟨Z671,(R u63 (R u15 Z2417 15) 63),Z3826,(R (R Z6255 u34 34) u98 98)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z4256 u22 22) u86 86) u87 87),Z7215⟩⟩,⟨⟨(R u1 Z38 1),(R Z1497 u95 95),Z3223,(R (R (R Z4787 u22 22) u72 72) u86 86)⟩,⟨Z486,(R (R Z2241 u99 99) u111 111),Z3517,(R (R Z5350 u22 22) u86 86)⟩,⟨Z717,(R u113 Z2533 113),Z3880,(R (R (R Z6846 u34 34) u68 68) u98 98)⟩,⟨Z1247,Z2965,(R (R Z4294 u22 22) u86 86),(R (R (R Z7254 u34 34) u98 98) u116 116)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R u96 (R u88 Z1646 88) 96),(R u127 Z3250 127),(R (R (R Z4937 u22 22) u86 86) u87 87)⟩,⟨(R u79 Z539 79),Z2341,Z3645,(R (R (R Z5397 u22 22) u86 86) u106 106)⟩,⟨(R u79 Z744 79),(R u49 Z2597 49),(R Z4032 u72 72),(R (R Z6995 u34 34) u98 98)⟩,⟨(R u26 Z1298 26),(R u63 Z3019 63),(R Z4352 u87 87),Z7587⟩⟩,⟨⟨Z251,(R Z1894 u39 39),Z3319,(R Z5055 u120 120)⟩,⟨(R u108 Z607 108),Z2359,Z3759,(R (R (R Z5416 u22 22) u86 86) u120 120)⟩,⟨(R u49 (R u1 Z821 1) 49),(R u113 Z2732 113),(R (R Z4125 u22 22) u86 86),(R Z7104 u116 116)⟩,⟨Z1364,(R Z3097 u44 44),(R (R Z4612 u102 102) u120 120),(R (R Z7691 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z7793 u99 99),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u96 Z1439 96),Z3201,(R Z4733 u72 72)⟩,⟨(R u65 Z441 65),Z2142,Z3452,(R (R (R Z5315 u22 22) u86 86) u87 87)⟩,⟨Z693,(R Z2477 u44 44),Z3832,(R (R (R Z6535 u34 34) u98 98) u99 99)⟩,⟨Z1023,(R u127 (R u103 Z2849 103) 127),(R (R Z4264 u22 22) u86 86),Z7226⟩⟩,⟨⟨(R u65 Z69 65),(R u26 Z1507 26),Z3227,(R (R (R Z4794 u22 22) u72 72) u86 86)⟩,⟨(R (R Z508 u90 90) u106 106),(R u108 (R u100 Z2288 100) 108),Z3536,(R (R Z5357 u22 22) u86 86)⟩,⟨Z721,(R u113 Z2537 113),Z3884,Z6900⟩,⟨(R Z1283 u90 90),(R u26 Z2981 26),(R (R (R Z4300 u22 22) u86 86) u112 112),Z7320⟩⟩,⟨⟨(R u1 Z213 1),(R u96 (R Z1655 u95 95) 96),(R u127 (R (R Z3263 u95 95) u111 111) 127),(R (R (R Z4945 u22 22) u86 86) u106 106)⟩,⟨(R u79 Z555 79),(R Z2345 u111 111),Z3665,(R (R (R Z5401 u22 22) u86 86) u106 106)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R u113 Z2635 113),Z4051,(R (R Z7000 u34 34) u98 98)⟩,⟨(R u26 Z1302 26),(R u63 Z3037 63),(R Z4436 u102 102),(R Z7603 u99 99)⟩⟩,⟨⟨(R Z272 u22 22),Z1932,Z3341,(R (R (R Z5079 u22 22) u86 86) u102 102)⟩,⟨(R u15 Z619 15),Z2363,Z3763,(R Z5640 u120 120)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u113 Z2743 113),Z4140,(R Z7115 u116 116)⟩,⟨(R Z1389 u95 95),(R Z3119 u116 116),(R (R Z4664 u106 106) u120 120),(R (R Z7696 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1467,Z3214,(R Z4746 u72 72)⟩,⟨(R u65 Z450 65),(R (R Z2157 u34 34) u44 44),Z3465,(R (R (R (R Z5323 u22 22) u86 86) u87 87) u112 112)⟩,⟨Z697,(R u113 Z2525 113),Z3861,(R (R Z6563 u34 34) u98 98)⟩,⟨(R (R Z1070 u86 86) u87 87),(R u113 Z2943 113),(R (R Z4268 u22 22) u86 86),(R Z7235 u116 116)⟩⟩,⟨⟨(R u1 Z92 1),(R u96 Z1530 96),(R u63 Z3235 63),(R (R (R Z4798 u22 22) u72 72) u86 86)⟩,⟨Z512,Z2313,Z3572,(R (R Z5362 u22 22) u86 86)⟩,⟨(R u15 Z731 15),(R u49 Z2543 49),(R Z3980 u72 72),Z6916⟩,⟨(R u26 Z1290 26),Z3002,(R (R Z4308 u22 22) u86 86),Z7567⟩⟩,⟨⟨(R u65 Z227 65),(R u49 (R u1 Z1679 1) 49),(R u63 Z3269 63),(R (R Z4950 u22 22) u86 86)⟩,⟨Z579,Z2350,Z3716,(R (R Z5407 u22 22) u86 86)⟩,⟨(R u15 Z762 15),(R (R Z2670 u20 20) u36 36),(R (R Z4059 u22 22) u86 86),(R (R Z7043 u34 34) u98 98)⟩,⟨(R u26 Z1306 26),(R u127 Z3061 127),(R Z4460 u120 120),(R (R (R Z7643 u34 34) u98 98) u99 99)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R (R Z1950 u34 34) u40 40),Z3357,(R (R (R Z5084 u22 22) u86 86) u112 112)⟩,⟨(R u15 Z630 15),Z2367,Z3769,(R (R Z5807 u102 102) u112 112)⟩,⟨(R (R Z887 u20 20) u22 22),Z2755,Z4172,(R (R Z7129 u34 34) u98 98)⟩,⟨Z1394,(R u63 Z3137 63),(R Z4680 u112 112),(R (R (R Z7745 u34 34) u98 98) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1480,Z3219,(R (R Z4761 u72 72) u106 106)⟩,⟨(R u26 Z471 26),(R Z2214 u44 44),Z3496,(R (R (R Z5343 u22 22) u86 86) u102 102)⟩,⟨Z708,(R u113 Z2529 113),Z3873,(R Z6735 u68 68)⟩,⟨(R Z1153 u24 24),(R u113 Z2953 113),(R (R (R Z4286 u22 22) u86 86) u106 106),Z7247⟩⟩,⟨⟨(R (R Z139 u68 68) u99 99),(R u63 (R u15 Z1569 15) 63),(R u63 Z3244 63),(R (R Z4905 u22 22) u86 86)⟩,⟨(R u15 Z519 15),Z2329,Z3613,(R (R (R (R Z5386 u22 22) u86 86) u102 102) u112 112)⟩,⟨(R u15 Z739 15),(R u113 Z2572 113),(R Z4000 u72 72),Z6978⟩,⟨(R u26 Z1294 26),(R (R Z3015 u90 90) u106 106),(R Z4320 u87 87),(R Z7575 u116 116)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1788 u36 36) u39 39),(R u127 (R u96 Z3294 96) 127),Z4989⟩,⟨(R u108 Z595 108),Z2354,Z3733,(R (R (R (R Z5412 u22 22) u86 86) u112 112) u120 120)⟩,⟨(R u79 Z785 79),(R u49 Z2707 49),Z4075,Z7095⟩,⟨Z1341,Z3086,(R (R Z4596 u102 102) u106 106),(R (R Z7650 u34 34) u98 98)⟩⟩,⟨⟨(R u15 Z308 15),(R u103 Z2019 103),Z3378,(R Z5120 u106 106)⟩,⟨(R u79 Z647 79),(R (R (R Z2396 u102 102) u106 106) u112 112),Z3794,(R (R (R Z5991 u34 34) u68 68) u98 98)⟩,⟨Z935,(R (R Z2801 u86 86) u120 120),Z4188,(R (R Z7135 u34 34) u98 98)⟩,⟨(R u26 Z1410 26),(R u127 Z3153 127),(R Z4700 u120 120),(R (R (R Z7756 u34 34) u98 98) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z7766 u34 34) u98 98) u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1430,Z3177,(R Z4724 u120 120)⟩,⟨(R u65 Z434 65),Z2087,Z3434,(R (R Z5174 u106 106) u112 112)⟩,⟨Z688,(R u63 (R u15 Z2420 15) 63),Z3829,(R (R Z6311 u34 34) u98 98)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z2806,(R (R Z4261 u22 22) u86 86),Z7216⟩⟩,⟨⟨(R u1 Z41 1),(R Z1499 u95 95),Z3224,(R (R (R (R Z4790 u22 22) u72 72) u86 86) u102 102)⟩,⟨Z496,(R u108 (R u100 Z2276 100) 108),Z3519,(R (R Z5351 u22 22) u86 86)⟩,⟨Z718,(R u113 Z2534 113),Z3881,(R Z6880 u68 68)⟩,⟨Z1254,(R u26 Z2972 26),(R (R Z4296 u22 22) u86 86),(R (R Z7255 u34 34) u98 98)⟩⟩,⟨⟨(R u1 Z200 1),(R u96 (R u88 Z1647 88) 96),(R u127 Z3253 127),(R (R Z4939 u22 22) u86 86)⟩,⟨(R u79 Z544 79),(R Z2342 u111 111),Z3649,(R (R (R Z5398 u22 22) u86 86) u106 106)⟩,⟨(R u79 Z747 79),(R u49 Z2598 49),(R (R Z4036 u72 72) u112 112),(R (R Z6997 u34 34) u98 98)⟩,⟨(R u26 Z1299 26),(R u63 Z3024 63),(R (R Z4356 u87 87) u112 112),(R (R Z7596 u34 34) u98 98)⟩⟩,⟨⟨Z258,(R Z1897 u39 39),Z3320,(R (R (R Z5073 u22 22) u86 86) u87 87)⟩,⟨(R u108 Z610 108),Z2360,Z3760,(R (R Z5417 u22 22) u86 86)⟩,⟨(R u49 (R u1 Z827 1) 49),(R u113 Z2733 113),(R (R Z4126 u22 22) u86 86),Z7106⟩,⟨Z1381,(R u108 Z3100 108),(R Z4620 u102 102),(R (R Z7693 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z7850 u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z1440 84),Z3209,(R (R (R Z4735 u22 22) u72 72) u86 86)⟩,⟨(R u65 Z446 65),Z2143,Z3458,(R (R (R (R Z5318 u22 22) u86 86) u87 87) u102 102)⟩,⟨Z694,(R Z2478 u40 40),Z3854,(R (R Z6539 u34 34) u98 98)⟩,⟨Z1037,(R (R Z2883 u24 24) u40 40),(R (R Z4265 u22 22) u86 86),Z7227⟩⟩,⟨⟨(R (R Z87 u68 68) u98 98),Z1510,Z3228,(R (R (R (R Z4795 u22 22) u72 72) u86 86) u112 112)⟩,⟨(R (R Z509 u90 90) u106 106),(R (R u108 (R Z2291 u106 106) 108) u112 112),Z3540,(R (R (R Z5359 u22 22) u86 86) u112 112)⟩,⟨(R u15 Z726 15),(R u113 Z2538 113),Z3885,Z6904⟩,⟨(R Z1285 u90 90),(R u26 Z2983 26),(R (R (R Z4302 u22 22) u86 86) u120 120),Z7321⟩⟩,⟨⟨(R u65 Z221 65),Z1659,(R u63 Z3265 63),(R (R Z4947 u22 22) u86 86)⟩,⟨(R u79 Z557 79),(R Z2347 u111 111),Z3672,(R (R (R Z5402 u22 22) u86 86) u106 106)⟩,⟨Z758,(R (R Z2645 u99 99) u116 116),Z4052,Z7040⟩,⟨(R u26 Z1303 26),(R u127 Z3050 127),(R Z4444 u106 106),(R (R Z7633 u34 34) u98 98)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z1933,Z3351,(R (R (R Z5081 u22 22) u86 86) u106 106)⟩,⟨(R u15 Z620 15),Z2364,Z3764,(R Z5650 u120 120)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u113 Z2744 113),(R Z4156 u102 102),Z7117⟩,⟨(R Z1390 u95 95),Z3124,(R Z4668 u106 106),(R (R (R Z7733 u34 34) u98 98) u99 99)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1470,Z3215,(R (R Z4747 u72 72) u112 112)⟩,⟨(R u65 Z452 65),(R Z2159 u44 44),Z3467,(R (R (R (R Z5324 u22 22) u86 86) u87 87) u120 120)⟩,⟨Z702,(R u113 Z2526 113),Z3863,(R (R Z6567 u34 34) u98 98)⟩,⟨(R (R Z1071 u86 86) u87 87),(R u113 Z2946 113),(R (R (R Z4277 u22 22) u86 86) u102 102),Z7237⟩⟩,⟨⟨(R u1 Z104 1),Z1536,(R u63 Z3237 63),(R Z4832 u72 72)⟩,⟨(R u15 Z513 15),Z2318,Z3575,(R (R (R (R Z5383 u22 22) u86 86) u102 102) u106 106)⟩,⟨(R u15 Z732 15),(R u49 Z2545 49),(R (R (R Z3986 u22 22) u72 72) u86 86),Z6959⟩,⟨(R u26 Z1291 26),(R Z3012 u106 106),(R (R Z4309 u22 22) u86 86),(R (R Z7568 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z232 65),(R u113 (R u65 Z1704 65) 113),(R u63 Z3270 63),(R (R Z4951 u22 22) u86 86)⟩,⟨(R Z588 u44 44),Z2351,Z3718,(R (R (R Z5408 u22 22) u86 86) u112 112)⟩,⟨(R u15 Z763 15),(R (R Z2671 u20 20) u36 36),(R (R Z4060 u22 22) u86 86),Z7051⟩,⟨(R u26 Z1307 26),(R u127 Z3063 127),Z4468,(R (R Z7644 u34 34) u98 98)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R u104 (R u103 Z2006 103) 104),Z3359,(R (R (R Z5085 u22 22) u86 86) u120 120)⟩,⟨(R u15 Z634 15),Z2368,Z3773,(R (R Z5843 u106 106) u112 112)⟩,⟨(R (R Z915 u86 86) u90 90),Z2767,(R Z4176 u112 112),(R (R Z7131 u34 34) u98 98)⟩,⟨(R u26 Z1397 26),(R u63 Z3140 63),(R Z4684 u120 120),(R (R Z7746 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1494 u95 95),Z3220,(R (R Z4764 u72 72) u112 112)⟩,⟨Z472,(R u108 Z2218 108),Z3498,(R (R (R Z5345 u22 22) u86 86) u106 106)⟩,⟨Z714,(R u113 Z2530 113),Z3874,(R (R (R Z6819 u34 34) u68 68) u98 98)⟩,⟨(R Z1154 u24 24),(R u113 Z2955 113),(R (R (R Z4288 u22 22) u86 86) u106 106),(R (R Z7249 u34 34) u98 98)⟩⟩,⟨⟨Z146,(R u63 (R u15 Z1572 15) 63),(R u63 Z3247 63),(R Z4906 u87 87)⟩,⟨(R u15 Z524 15),Z2330,Z3620,(R (R (R (R Z5387 u22 22) u86 86) u102 102) u120 120)⟩,⟨(R u15 Z741 15),(R u113 Z2574 113),(R (R Z4016 u72 72) u102 102),Z6981⟩,⟨(R u26 Z1295 26),(R (R Z3016 u90 90) u106 106),(R (R Z4336 u87 87) u102 102),Z7576⟩⟩,⟨⟨Z244,(R Z1791 u39 39),(R u127 (R u96 Z3297 96) 127),(R Z4999 u120 120)⟩,⟨(R u108 Z601 108),Z2355,Z3735,(R (R (R Z5413 u22 22) u86 86) u112 112)⟩,⟨(R u96 (R u79 Z787 79) 96),(R u49 Z2719 49),(R Z4108 u112 112),Z7096⟩,⟨Z1349,(R Z3092 u44 44),(R Z4600 u102 102),(R (R Z7651 u34 34) u98 98)⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R (R u103 (R Z2029 u99 99) 103) u111 111),Z3380,(R (R Z5158 u102 102) u106 106)⟩,⟨(R u79 Z648 79),(R (R Z2399 u102 102) u106 106),Z3810,(R (R Z6063 u34 34) u98 98)⟩,⟨(R Z941 u20 20),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z4253 u22 22) u86 86) u87 87),(R (R Z7136 u34 34) u98 98)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R u127 Z3154 127),Z4708,(R (R Z7758 u34 34) u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z7767 u34 34) u98 98) u116 116),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u96 (R u84 Z1437 84) 96),Z3185,(R Z4728 u120 120)⟩,⟨(R u65 Z437 65),(R Z2133 u106 106),Z3437,(R Z5183 u112 112)⟩,⟨Z690,(R (R Z2475 u40 40) u44 44),Z3830,(R (R Z6455 u34 34) u98 98)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R u63 Z2815 63),(R (R Z4262 u22 22) u86 86),(R (R Z7217 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z66 65),Z1500,Z3225,(R (R (R (R Z4792 u22 22) u72 72) u86 86) u106 106)⟩,⟨(R Z506 u90 90),(R u108 (R u100 Z2277 100) 108),Z3521,(R (R (R Z5354 u22 22) u86 86) u102 102)⟩,⟨Z719,(R u113 Z2535 113),Z3882,(R (R Z6891 u34 34) u98 98)⟩,⟨Z1273,Z2977,(R (R (R Z4297 u22 22) u86 86) u112 112),(R (R Z7256 u34 34) u98 98)⟩⟩,⟨⟨(R u1 Z201 1),(R u96 (R u88 Z1649 88) 96),(R u127 Z3254 127),(R (R Z4940 u22 22) u86 86)⟩,⟨(R u79 Z545 79),(R Z2343 u111 111),Z3651,(R (R (R (R Z5399 u22 22) u86 86) u106 106) u112 112)⟩,⟨(R u79 Z748 79),(R u49 Z2610 49),(R (R Z4040 u72 72) u120 120),(R (R (R Z6998 u34 34) u98 98) u116 116)⟩,⟨(R u26 Z1300 26),(R u63 Z3025 63),(R (R Z4360 u87 87) u120 120),(R Z7597 u99 99)⟩⟩,⟨⟨Z260,(R u103 Z1911 103),Z3325,(R (R Z5075 u22 22) u86 86)⟩,⟨(R Z612 u68 68),Z2361,Z3761,(R Z5632 u106 106)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u113 Z2738 113),(R (R Z4127 u22 22) u86 86),Z7107⟩,⟨Z1382,(R u108 Z3109 108),(R Z4656 u106 106),(R (R (R Z7694 u34 34) u98 98) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1447,Z3210,(R Z4738 u72 72)⟩,⟨(R u65 Z447 65),Z2146,Z3460,(R (R (R (R Z5320 u22 22) u86 86) u87 87) u106 106)⟩,⟨Z695,(R (R Z2479 u40 40) u44 44),Z3858,(R (R Z6555 u34 34) u98 98)⟩,⟨Z1038,(R (R Z2884 u24 24) u40 40),(R (R Z4266 u22 22) u86 86),(R (R Z7228 u34 34) u98 98)⟩⟩,⟨⟨(R u1 Z90 1),(R u26 Z1519 26),Z3229,(R (R (R (R Z4796 u22 22) u72 72) u86 86) u120 120)⟩,⟨(R (R Z510 u90 90) u106 106),Z2300,Z3542,(R (R (R Z5360 u22 22) u86 86) u120 120)⟩,⟨(R u15 Z727 15),(R u113 Z2540 113),Z3902,Z6905⟩,⟨(R Z1286 u90 90),(R u26 Z2984 26),(R (R (R Z4304 u22 22) u86 86) u120 120),Z7411⟩⟩,⟨⟨(R u65 Z225 65),(R u49 (R u1 Z1675 1) 49),(R u63 Z3266 63),(R (R (R Z4948 u22 22) u86 86) u112 112)⟩,⟨Z562,Z2348,Z3708,(R (R (R Z5404 u22 22) u86 86) u112 112)⟩,⟨(R u15 Z759 15),Z2652,(R (R Z4057 u22 22) u86 86),Z7041⟩,⟨(R u26 Z1304 26),(R u127 Z3051 127),Z4452,Z7639⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z1934,Z3352,(R (R Z5082 u22 22) u86 86)⟩,⟨(R u15 Z621 15),Z2365,Z3765,(R (R Z5797 u102 102) u106 106)⟩,⟨(R u113 (R u65 Z857 65) 113),(R u113 Z2745 113),(R Z4164 u106 106),(R (R Z7118 u34 34) u98 98)⟩,⟨(R Z1392 u95 95),(R u63 Z3127 63),(R Z4672 u106 106),(R (R Z7742 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1478,Z3216,(R Z4750 u72 72)⟩,⟨Z459,(R (R Z2162 u34 34) u44 44),Z3488,(R (R (R Z5325 u22 22) u86 86) u87 87)⟩,⟨Z703,(R u113 Z2527 113),Z3866,(R (R (R Z6721 u34 34) u68 68) u98 98)⟩,⟨(R (R Z1072 u86 86) u87 87),(R u113 Z2947 113),(R (R (R Z4279 u22 22) u86 86) u102 102),(R (R Z7238 u34 34) u98 98)⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1542 96),(R u63 Z3241 63),(R (R (R Z4885 u72 72) u106 106) u112 112)⟩,⟨(R u15 Z517 15),Z2319,Z3589,(R (R (R Z5384 u22 22) u86 86) u102 102)⟩,⟨(R u15 Z735 15),(R u49 Z2546 49),(R (R (R Z3988 u22 22) u72 72) u86 86),(R Z6962 u99 99)⟩,⟨(R u26 Z1292 26),(R Z3013 u90 90),(R (R Z4310 u22 22) u86 86),(R Z7569 u99 99)⟩⟩,⟨⟨(R u65 Z233 65),(R u113 (R u65 Z1705 65) 113),(R u63 Z3272 63),Z4985⟩,⟨(R Z590 u44 44),Z2352,Z3719,(R (R (R Z5409 u22 22) u86 86) u120 120)⟩,⟨(R u15 Z765 15),Z2700,(R Z4064 u87 87),Z7052⟩,⟨(R u26 Z1308 26),Z3068,(R Z4504 u120 120),(R (R Z7648 u34 34) u98 98)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R u104 (R u103 Z2007 103) 104),Z3372,(R (R Z5086 u22 22) u86 86)⟩,⟨(R u79 Z645 79),Z2384,Z3774,(R Z5860 u120 120)⟩,⟨Z917,(R Z2778 u22 22),(R Z4180 u120 120),(R (R Z7133 u34 34) u98 98)⟩,⟨(R u26 Z1398 26),(R u127 Z3151 127),Z4692,(R (R Z7747 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z1495 u95 95),Z3221,(R (R (R (R Z4784 u22 22) u72 72) u86 86) u87 87)⟩,⟨(R u26 Z475 26),(R u108 Z2219 108),Z3501,(R (R (R Z5348 u22 22) u86 86) u112 112)⟩,⟨Z715,(R u113 Z2531 113),Z3875,(R (R (R Z6840 u34 34) u68 68) u98 98)⟩,⟨Z1235,(R u113 Z2956 113),(R (R Z4290 u22 22) u86 86),(R (R Z7251 u34 34) u98 98)⟩⟩,⟨⟨Z152,(R u63 (R u15 Z1573 15) 63),(R u127 Z3248 127),Z4908⟩,⟨(R u15 Z525 15),Z2338,Z3642,(R (R (R Z5388 u22 22) u86 86) u102 102)⟩,⟨(R u79 Z742 79),(R u113 Z2576 113),(R (R Z4024 u72 72) u106 106),(R (R Z6982 u34 34) u98 98)⟩,⟨(R u26 Z1296 26),(R (R Z3017 u90 90) u106 106),(R (R Z4344 u87 87) u106 106),Z7577⟩⟩,⟨⟨Z247,(R Z1892 u39 39),Z3317,Z5045⟩,⟨Z603,Z2357,Z3756,(R (R (R Z5414 u22 22) u86 86) u112 112)⟩,⟨(R u96 (R u79 Z790 79) 96),(R u113 Z2727 113),(R Z4112 u120 120),(R (R Z7097 u34 34) u98 98)⟩,⟨Z1355,(R Z3094 u44 44),(R Z4604 u102 102),Z7684⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z2083,Z3395,(R Z5160 u102 102)⟩,⟨(R u79 Z660 79),(R (R (R Z2400 u102 102) u106 106) u112 112),Z3813,(R (R Z6131 u34 34) u98 98)⟩,⟨(R u84 Z951 84),(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z4254 u22 22) u86 86) u87 87),Z7159⟩,⟨(R u96 Z1426 96),(R u127 Z3162 127),(R (R Z4712 u112 112) u120 120),(R (R (R Z7763 u34 34) u98 98) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7768 u34 34) u98 98),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u96 (R u84 Z1438 84) 96),Z3200,Z4732⟩,⟨(R u65 Z440 65),(R Z2134 u106 106),Z3451,(R (R (R Z5314 u22 22) u86 86) u87 87)⟩,⟨Z691,(R (R Z2476 u40 40) u44 44),Z3831,(R (R Z6495 u34 34) u98 98)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R u127 (R u103 Z2846 103) 127),(R (R Z4263 u22 22) u86 86),Z7223⟩⟩,⟨⟨(R u65 Z67 65),(R u26 Z1506 26),Z3226,(R (R (R Z4793 u22 22) u72 72) u86 86)⟩,⟨(R Z507 u106 106),(R u108 Z2278 108),Z3524,(R (R (R Z5356 u22 22) u86 86) u106 106)⟩,⟨Z720,(R u113 Z2536 113),Z3883,Z6897⟩,⟨(R Z1282 u90 90),(R u26 Z2978 26),(R (R (R Z4298 u22 22) u86 86) u112 112),Z7289⟩⟩,⟨⟨(R u1 Z211 1),(R u96 (R u88 Z1650 88) 96),(R u127 Z3257 127),(R (R (R Z4943 u22 22) u86 86) u102 102)⟩,⟨(R u79 Z550 79),(R Z2344 u111 111),Z3661,(R (R (R (R Z5400 u22 22) u86 86) u106 106) u120 120)⟩,⟨(R u79 Z751 79),(R u113 Z2633 113),Z4049,(R (R Z6999 u34 34) u98 98)⟩,⟨(R u26 Z1301 26),(R u63 Z3031 63),(R Z4368 u87 87),(R Z7601 u99 99)⟩⟩,⟨⟨Z262,(R Z1922 u102 102),Z3335,(R (R Z5076 u22 22) u86 86)⟩,⟨Z618,Z2362,Z3762,(R Z5639 u112 112)⟩,⟨(R u113 (R u65 Z847 65) 113),(R u113 Z2739 113),(R Z4132 u87 87),(R (R Z7108 u34 34) u98 98)⟩,⟨(R Z1388 u95 95),(R u108 Z3113 108),(R (R Z4660 u106 106) u112 112),(R (R Z7695 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1465,Z3212,(R Z4739 u72 72)⟩,⟨(R u65 Z449 65),Z2155,Z3463,(R (R (R Z5321 u22 22) u86 86) u87 87)⟩,⟨Z696,(R u49 Z2524 49),Z3860,(R (R (R Z6559 u34 34) u98 98) u116 116)⟩,⟨(R Z1048 u22 22),(R u113 Z2940 113),(R (R Z4267 u22 22) u86 86),Z7234⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1529 96),(R u63 Z3233 63),(R (R (R Z4797 u22 22) u72 72) u86 86)⟩,⟨(R (R Z511 u90 90) u106 106),Z2312,Z3566,(R (R Z5361 u22 22) u86 86)⟩,⟨(R u15 Z730 15),(R u49 Z2542 49),(R (R Z3911 u22 22) u86 86),(R (R Z6907 u34 34) u98 98)⟩,⟨(R u26 Z1289 26),Z2992,(R (R Z4306 u22 22) u86 86),Z7433⟩⟩,⟨⟨(R u65 Z226 65),(R u49 (R u1 Z1678 1) 49),(R u63 Z3267 63),(R (R (R Z4949 u22 22) u86 86) u120 120)⟩,⟨Z565,Z2349,Z3710,(R (R (R Z5405 u22 22) u86 86) u120 120)⟩,⟨(R u15 Z760 15),Z2658,(R (R Z4058 u22 22) u86 86),Z7042⟩,⟨(R u26 Z1305 26),(R u127 Z3056 127),(R Z4456 u112 112),Z7642⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),Z1944,Z3353,(R (R Z5083 u22 22) u86 86)⟩,⟨(R u15 Z622 15),Z2366,Z3767,(R (R (R Z5798 u102 102) u106 106) u112 112)⟩,⟨Z864,Z2753,Z4168,Z7127⟩,⟨(R Z1393 u95 95),(R u63 Z3128 63),Z4676,(R (R Z7744 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1479,Z3218,(R (R (R Z4752 u22 22) u72 72) u86 86)⟩,⟨(R u26 Z465 26),(R Z2212 u44 44),Z3489,(R (R (R Z5326 u22 22) u86 86) u87 87)⟩,⟨Z704,(R u113 Z2528 113),Z3868,(R Z6727 u68 68)⟩,⟨(R Z1074 u86 86),(R u113 Z2952 113),(R (R (R Z4280 u22 22) u86 86) u102 102),Z7244⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1551 u86 86) u90 90),(R u63 Z3242 63),(R (R Z4894 u72 72) u112 112)⟩,⟨(R u15 Z518 15),Z2326,Z3595,(R (R (R Z5385 u22 22) u86 86) u102 102)⟩,⟨(R u15 Z737 15),(R u49 Z2548 49),(R (R Z3992 u72 72) u87 87),(R (R Z6972 u34 34) u98 98)⟩,⟨(R u26 Z1293 26),(R (R Z3014 u90 90) u106 106),(R (R Z4311 u22 22) u86 86),Z7574⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1786 u36 36) u39 39),(R u127 Z3291 127),Z4986⟩,⟨Z594,Z2353,Z3722,(R (R Z5411 u22 22) u86 86)⟩,⟨(R u15 Z767 15),(R u49 Z2706 49),Z4073,(R (R Z7058 u34 34) u98 98)⟩,⟨(R u26 Z1312 26),Z3071,Z4512,(R (R (R Z7649 u34 34) u98 98) u116 116)⟩⟩,⟨⟨Z300,(R u104 (R u103 Z2013 103) 104),Z3375,(R (R Z5087 u22 22) u86 86)⟩,⟨(R u79 Z646 79),(R (R (R Z2395 u102 102) u106 106) u112 112),Z3793,(R (R Z5863 u112 112) u120 120)⟩,⟨Z934,(R (R Z2800 u102 102) u120 120),Z4182,(R (R (R Z7134 u34 34) u98 98) u116 116)⟩,⟨Z1404,(R u127 Z3152 127),(R Z4696 u112 112),(R (R Z7755 u34 34) u98 98)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1496 u95 95),Z3222,(R (R (R Z4786 u22 22) u72 72) u86 86)⟩,⟨(R u26 Z478 26),(R u108 Z2225 108),Z3505,(R (R (R Z5349 u22 22) u86 86) u120 120)⟩,⟨Z716,(R u113 Z2532 113),Z3879,(R (R (R Z6844 u34 34) u68 68) u98 98)⟩,⟨(R u26 Z1236 26),(R u113 Z2958 113),(R (R Z4292 u22 22) u86 86),(R (R Z7253 u34 34) u98 98)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u96 (R u88 Z1643 88) 96),(R u127 Z3249 127),(R Z4918 u120 120)⟩,⟨(R u15 Z531 15),Z2340,Z3644,(R (R (R Z5389 u22 22) u86 86) u102 102)⟩,⟨(R u79 Z743 79),(R (R Z2593 u98 98) u116 116),(R Z4028 u72 72),(R (R Z6993 u34 34) u98 98)⟩,⟨(R u26 Z1297 26),Z3018,(R Z4348 u87 87),(R (R Z7578 u34 34) u98 98)⟩⟩,⟨⟨Z249,(R Z1893 u39 39),Z3318,(R Z5048 u120 120)⟩,⟨(R u108 Z604 108),Z2358,Z3758,(R (R (R Z5415 u22 22) u86 86) u120 120)⟩,⟨Z811,(R u113 Z2731 113),Z4114,(R Z7098 u99 99)⟩,⟨Z1356,(R Z3095 u44 44),(R (R Z4608 u102 102) u112 112),(R (R Z7689 u34 34) u98 98)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z2084,Z3399,(R (R Z5161 u102 102) u112 112)⟩,⟨Z669,(R u63 (R u15 Z2411 15) 63),Z3817,(R (R Z6195 u34 34) u98 98)⟩,⟨(R Z969 u87 87),(R (R Z2804 u86 86) u102 102),(R (R (R Z4255 u22 22) u86 86) u87 87),Z7190⟩,⟨(R u96 Z1427 96),(R u127 Z3164 127),(R Z4716 u112 112),(R (R Z7764 u34 34) u98 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13550 ok13550)
