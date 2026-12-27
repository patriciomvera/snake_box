import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s31063 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8658067577) (lf 8560199086184591867974) (lf 155653)) (node (lf 516129) (lf 810743601377476654) (lf 516129) (lf 516129)) (node (lf 516155) (lf 9298275989428408090648) (lf 516155) (lf 516155)) (node (lf 12987084341976450695200) (lf 6567788562548890320904) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 84122371432581) (lf 3162419) (lf 84122371432581) (lf 84122371432581)) (node (lf 8486322024707295297670) (lf 918836589504331834) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15638012101) (lf 9297969756748374245422) (lf 15638012101) (lf 15638012101)) (node (lf 108807751488355205487820872) (lf 7305739392490930634764) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 10035172900632860393480) (lf 3514795) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 63225610018867) (lf 1135026965952036954) (lf 63225610018867) (lf 63225610018867)) (node (lf 12470404365078690807826) (lf 8265105215404137693238) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7718199347) (lf 828755793682972708) (lf 7718199347) (lf 7718199347))) (node (node (lf 14429905047) (lf 878304191582781456) (lf 14429905047) (lf 14429905047)) (node (lf 31339772813337) (lf 8264843990133075312664) (lf 31339772813337) (lf 31339772813337)) (node (lf 50033349713947) (lf 860280996443275272) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130745) (lf 7453367402570055188518) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1335435) (lf 17248952513) (lf 120960372670546) (lf 1335435)) (node (lf 1826971) (lf 1080971124630487086) (lf 1826971) (lf 1826971)) (node (lf 680003) (lf 9297969746852769595420) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 7305739390291907379208) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3195205) (lf 11476787339) (lf 11476787339)) (node (lf 3154468875) (lf 918841539252813888) (lf 3154468875) (lf 3154468875)) (node (lf 120410282221707) (lf 8264979113515059462196) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040943819) (lf 9396125708) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570256915) (lf 3506545) (lf 5570256915) (lf 5570256915)) (node (lf 31339638579221) (lf 7379382255796850196496) (lf 31339638579221) (lf 31339638579221)) (node (lf 2007261) (lf 8855337980866691924032) (lf 2007261) (lf 2007261)) (node (lf 66528306044981) (lf 882806686598234148) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 101715631349909) (lf 878287699444989976) (lf 101715631349909) (lf 101715631349909)) (node (lf 66524816023577) (lf 9150395792063801491480) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956382669815962) (lf 120959097602084) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 108863060230186) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 10000375941) (lf 3457297) (lf 10000375941) (lf 10000375941)) (node (lf 10805813401) (lf 963869287243235380) (lf 10805813401) (lf 10805813401)) (node (lf 1630279) (lf 7527172387765978988572) (lf 1630279) (lf 1630279)) (node (lf 7852564517) (lf 115457848393736) (lf 7852564517) (lf 7852564517))) (node (node (lf 112710479093899) (lf 3293515) (lf 112710479093899) (lf 112710479093899)) (node (lf 7315218445) (lf 963880284506996808) (lf 7315218445) (lf 7315218445)) (node (lf 59929625468941) (lf 9298059832039456702516) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211047) (lf 91269397528596) (lf 7584211047) (lf 7584211047))) (node (node (lf 29138736029701) (lf 3391869) (lf 29138736029701) (lf 29138736029701)) (node (lf 7852171285) (lf 6715425569931664982032) (lf 7852171285) (lf 7852171285)) (node (lf 103367511432038389123694614) (lf 9150503904843137646664) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9298276040563618513076) (lf 909835981346619428) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6107389979) (lf 963877532842246168) (lf 6107389979) (lf 6107389979)) (node (lf 1116998273120764056) (lf 9150449835259330035736) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 12839492372788972978204) (lf 884831) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8389501021) (lf 9003056040948131495986) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 13355901063) (lf 3391773) (lf 13355901063) (lf 13355901063)) (node (lf 1400995) (lf 878307492667850806) (lf 1400995) (lf 1400995)) (node (lf 7896134315035445444742) (lf 8265105201110486532124) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577781959) (lf 747674506507878412) (lf 16577781959) (lf 16577781959))) (node (node (lf 5301723147) (lf 3424599) (lf 5301723147) (lf 5301723147)) (node (lf 16040452263) (lf 1135019269370642508) (lf 16040452263) (lf 16040452263)) (node (lf 43435743043599) (lf 8265123228703135580212) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 111060607123476) (lf 1974385) (lf 1974385))) (node (node (lf 12147990677) (lf 113262784528419) (lf 12147990677) (lf 12147990677)) (node (lf 93696104730989123407757334) (lf 8265006115321614434320) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711868569) (lf 8265069198701746569292) (lf 16711868569) (lf 16711868569)) (node (lf 16577650871) (lf 1044956066809085988) (lf 16577650871) (lf 16577650871))) (node (node (lf 6241361941) (lf 878307490923020316) (lf 6241361941) (lf 6241361941)) (node (lf 3959857181) (lf 8265069170114444247064) (lf 3959857181) (lf 3959857181)) (node (lf 16980353229) (lf 81372987424776) (lf 16980353229) (lf 16980353229)) (node (lf 115457138689183988937637950) (lf 7453376426261984362564) (lf 115457138689183988937637950) (lf 115457138689183988937637950))))) (node (node (node (node (lf 286739) (lf 8658034785) (lf 127556637229126) (lf 286739)) (node (lf 188431) (lf 837765199141748782) (lf 188431) (lf 188431)) (node (lf 1564859) (lf 9297942725255005323292) (lf 1564859) (lf 1564859)) (node (lf 1153045214564941984) (lf 91268592222216) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 7379382255801213173892) (lf 3424567) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3825524745) (lf 981886984287633466) (lf 3825524745) (lf 3825524745)) (node (lf 1044945627757707400) (lf 8855337970971087274030) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789388489) (lf 107761535320076) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1224996691971768328) (lf 3260771) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 102816619602099) (lf 1135030262339436640) (lf 102816619602099) (lf 102816619602099)) (node (lf 16309215443) (lf 8265006138411358617658) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 945849385739436068) (lf 16443662515) (lf 16443662515))) (node (node (lf 84626873552489231146975240) (lf 918841536031588368) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 66524816023607) (lf 7527055291976643887128) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357961242) (lf 9396019212) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712114409) (lf 8560181054193896308774) (lf 16712114409) (lf 16712114409)))) (node (node (node (lf 1089541) (lf 3187075) (lf 14764834908) (lf 1089541)) (node (lf 8191210140627507527822) (lf 1135014320159031342) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1728707) (lf 7379535384781250838556) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 7305793433487435923464) (lf 1990851) (lf 1990851))) (node (node (lf 13624500363) (lf 3342661) (lf 13624500363) (lf 13624500363)) (node (lf 129205167055019) (lf 981890282822516800) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058123378647646346) (lf 7379562419573154644020) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 15772246187) (lf 1044912086612508684) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403094675) (lf 3277173) (lf 10403094675) (lf 10403094675)) (node (lf 7852171315) (lf 8264825971336519286800) (lf 7852171315) (lf 7852171315)) (node (lf 2007189) (lf 8265060184905422045248) (lf 2007189) (lf 2007189)) (node (lf 13724936103172250566708) (lf 945857082320945188) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 12416393365) (lf 878300893584719896) (lf 12416393365) (lf 12416393365)) (node (lf 136901614297269) (lf 8264961083723387158552) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332555816989) (lf 11140849702) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980598971) (lf 134151828045866) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1105927) (lf 3178773) (lf 1105927) (lf 1105927)) (node (lf 10805780625) (lf 1008905283517022260) (lf 10805780625) (lf 10805780625)) (node (lf 56630687948871) (lf 9150485866255372320796) (lf 56630687948871) (lf 56630687948871)) (node (lf 134155989721284) (lf 134149546344456) (lf 134155989721284) (lf 134155989721284))) (node (node (lf 112710479093893) (lf 3359055) (lf 112710479093893) (lf 112710479093893)) (node (lf 892941) (lf 1117002671837872200) (lf 892941) (lf 892941)) (node (lf 12249124504285601103884) (lf 8265060178308352278580) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7449960495) (lf 93468420816916) (lf 7449960495) (lf 7449960495))) (node (node (lf 10182836931262867980292) (lf 3383707) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 134702591025331) (lf 7600869285471334072336) (lf 134702591025331) (lf 134702591025331)) (node (lf 16577650839) (lf 8855401035659521736776) (lf 16577650839) (lf 16577650839)) (node (lf 8121147479) (lf 1044943972181000228) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550643867) (lf 1116999920173121560) (lf 12550643867) (lf 12550643867)) (node (lf 138001260109979) (lf 8265042148516679974936) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832853197) (lf 630578717038575624) (lf 14832853197) (lf 14832853197)) (node (lf 140754468946164) (lf 108863999754296) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 13745036271623) (lf 3522847) (lf 13745036271623) (lf 13745036271623)) (node (lf 6778429477) (lf 927848737836482614) (lf 6778429477) (lf 6778429477)) (node (lf 1646665) (lf 9298140883638609985564) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 9395535884) (lf 1908841) (lf 1908841))) (node (node (lf 9731956871) (lf 3391835) (lf 9731956871) (lf 9731956871)) (node (lf 12953444497) (lf 1080977173353726030) (lf 12953444497) (lf 12953444497)) (node (lf 12322920488879339945998) (lf 9150593965840568942644) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723052) (lf 9932996628) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1677910035) (lf 878285499884830736) (lf 1677910035) (lf 1677910035)) (node (lf 101717107859607) (lf 9150485859658302554128) (lf 101717107859607) (lf 101717107859607)) (node (lf 2040009) (lf 9150593979034708475980) (lf 2040009) (lf 2040009)) (node (lf 66528306077753) (lf 1099005860212703268) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121506572230797) (lf 918820090991370268) (lf 121506572230797) (lf 121506572230797)) (node (lf 8389091357) (lf 8043744270026546003992) (lf 8389091357) (lf 8389091357)) (node (lf 9298167940976811278492) (lf 747672307484622856) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 2105567) (lf 8117477227315245695044) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 1204357) (lf 8657838145) (lf 8560280150977884684358) (lf 1204357)) (node (lf 1319067) (lf 900827139535339566) (lf 1319067) (lf 1319067)) (node (lf 11806492703664705568800) (lf 7379508363183486566428) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892581) (lf 7453250292487068925960) (lf 1892581) (lf 1892581))) (node (node (lf 900803498022609028) (lf 3350935) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 7046897701) (lf 1080966176089964602) (lf 7046897701) (lf 7046897701)) (node (lf 58829979623499) (lf 8264961099116549947444) (lf 58829979623499) (lf 58829979623499)) (node (lf 1080992019110461640) (lf 8117459182130410602508) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10805715085) (lf 3178861) (lf 10805715085) (lf 10805715085)) (node (lf 6863008549520194945170) (lf 1135039060579942512) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728709) (lf 8855337977568157040698) (lf 1728709) (lf 1728709)) (node (lf 16846315699) (lf 1098971775351734308) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330428900450345582600) (lf 981891930814890000) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 4362543157) (lf 6715425574329711493144) (lf 4362543157) (lf 4362543157)) (node (lf 121510733373595) (lf 9932890132) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956185273) (lf 11140956198) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 16375513196) (lf 1409392645)) (node (lf 4362346525) (lf 878304193998700596) (lf 4362346525) (lf 4362346525)) (node (lf 11953832472922519257092) (lf 9150422815860589019164) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7315726437) (lf 7453376393276635529224) (lf 7315726437) (lf 7315726437))) (node (node (lf 1140957189) (lf 3293511) (lf 1140957189) (lf 1140957189)) (node (lf 1053937981793255562) (lf 1080969474624847936) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928551710789) (lf 9150449850652492824628) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584194661) (lf 828743699055018004) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013756563) (lf 3375481) (lf 12013756563) (lf 12013756563)) (node (lf 3825639461) (lf 6641530507245635469328) (lf 3825639461) (lf 3825639461)) (node (lf 16443285653) (lf 9298140903429819285568) (lf 16443285653) (lf 16443285653)) (node (lf 139104933028069) (lf 1098979471933243428) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12416393353) (lf 878304192119652376) (lf 12416393353) (lf 12416393353)) (node (lf 106115288703129) (lf 8264979098121896673304) (lf 106115288703129) (lf 106115288703129)) (node (lf 68725987057741) (lf 909834881834975295) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846250171) (lf 828760195219259442) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4765048839) (lf 3375385) (lf 4765048839) (lf 4765048839)) (node (lf 15100813457) (lf 1116991674574110772) (lf 15100813457) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 8043699236229295472668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 8560280116893024223240) (lf 7047274535) (lf 7047274535))) (node (node (lf 918820095555379338) (lf 3490127) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11142112669538808283150) (lf 927853684363739212) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 121509793800333) (lf 8265069185507607035956) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194319) (lf 8560090972305744085012) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537312403) (lf 3539327) (lf 10537312403) (lf 10537312403)) (node (lf 134152768102578) (lf 8855247882485865283600) (lf 134152768102578) (lf 134152768102578)) (node (lf 1761481) (lf 9150566955237920948296) (lf 1761481) (lf 1761481)) (node (lf 16712130803) (lf 990902974870536228) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 878297595318222876) (lf 12550627467) (lf 12550627467)) (node (lf 1126004372998078618) (lf 7600977376260437671960) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 121510733389981) (lf 76974940848136) (lf 121510733389981) (lf 121510733389981)) (node (lf 140754468896988) (lf 12348915768) (lf 140754468896988) (lf 140754468896988)))) (node (node (node (lf 1140924421) (lf 3162411) (lf 1140924421) (lf 1140924421)) (node (lf 6912598055) (lf 1080963977066709046) (lf 6912598055) (lf 6912598055)) (node (lf 57729259970569) (lf 9150666010240467468316) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642341) (lf 6272640659568023879692) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13892706443) (lf 3244381) (lf 13892706443) (lf 13892706443)) (node (lf 12886327440) (lf 1008923977362178134) (lf 12886327440) (lf 12886327440)) (node (lf 1071978770998050958) (lf 9298276004821570879540) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17248952553) (lf 1044916484659019796) (lf 17248952553) (lf 17248952553))) (node (node (lf 10268893331) (lf 878297594512916496) (lf 10268893331) (lf 10268893331)) (node (lf 135801968418983) (lf 8265105194513416765456) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101141145) (lf 9150593986731289870426) (lf 15101141145) (lf 15101141145)) (node (lf 13872496543863466164280) (lf 765703203366191142) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 720662262378037388) (lf 981891931620196380) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 532509) (lf 8265123213309972791320) (lf 532509) (lf 532509)) (node (lf 778319) (lf 891787497707962376) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 13154222148) (lf 2056415) (lf 2056415))))) (node (node (node (node (lf 1204359) (lf 17249050817) (lf 13556875338) (lf 1204359)) (node (lf 1826977) (lf 981891932828155950) (lf 1826977) (lf 1826977)) (node (lf 1597507) (lf 8043591149838238384156) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 765686710691774472) (lf 1876131) (lf 1876131))) (node (node (lf 9597722763) (lf 3506497) (lf 9597722763) (lf 9597722763)) (node (lf 1333122668064718856) (lf 1135009371618508858) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 99740291233317385788735498) (lf 7084387492795500675124) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 909804097791148044) (lf 1925227) (lf 1925227))) (node (node (lf 1543675923) (lf 3408241) (lf 1543675923) (lf 1543675923)) (node (lf 8929061901273685835922) (lf 6641512492847125954576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 16443400389) (lf 9150593969139103825978) (lf 16443400389) (lf 16443400389)) (node (lf 68727597867123) (lf 990889780730806308) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 101715094462601) (lf 1116999919636250640) (lf 101715094462601) (lf 101715094462601)) (node (lf 8120639541) (lf 7600869289869380583448) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029675210) (lf 1564708) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 101166478721066) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 4630814725) (lf 4630814725)) (node (lf 6509830169) (lf 918833285130903604) (lf 6509830169) (lf 6509830169)) (node (lf 13758963909) (lf 8265006121918684200988) (lf 13758963909) (lf 13758963909)) (node (lf 7852630117) (lf 111059801817096) (lf 7852630117) (lf 7852630117))) (node (node (lf 5167620109) (lf 3490121) (lf 5167620109) (lf 5167620109)) (node (lf 2885984269) (lf 1135012670153392192) (lf 2885984269) (lf 2885984269)) (node (lf 59928551710733) (lf 8043681235024925491252) (lf 59928551710733) (lf 59928551710733)) (node (lf 8389501005) (lf 945837291111481364) (lf 8389501005) (lf 8389501005))) (node (node (lf 1220629) (lf 3506553) (lf 1220629) (lf 1220629)) (node (lf 64325255864357) (lf 8264843985735028801552) (lf 64325255864357) (lf 64325255864357)) (node (lf 47834326425623) (lf 9298276011418640646208) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980549861) (lf 990899676335603748) (lf 16980549861) (lf 16980549861))) (node (node (lf 6107144219) (lf 918841536568459288) (lf 6107144219) (lf 6107144219)) (node (lf 864792845495992472) (lf 7527136356769936703512) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 12839492374438441861196) (lf 14093639762) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 68727732084845) (lf 120958225186866) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 13355786375) (lf 3490073) (lf 13355786375) (lf 13355786375)) (node (lf 319523) (lf 1135006070465912884) (lf 319523) (lf 319523)) (node (lf 127007486189767) (lf 9298077833243826683932) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257863) (lf 1098953083654602760) (lf 15638257863) (lf 15638257863))) (node (node (lf 1140973579) (lf 3227987) (lf 1140973579) (lf 1140973579)) (node (lf 11745452199) (lf 1008918479804039244) (lf 11745452199) (lf 11745452199)) (node (lf 120960038027404) (lf 8265105214304626065460) (lf 120960038027404) (lf 120960038027404)) (node (lf 16040911055) (lf 7748515297854340235284) (lf 16040911055) (lf 16040911055))) (node (node (lf 10268876933) (lf 107214463729699) (lf 10268876933) (lf 10268876933)) (node (lf 134152768102548) (lf 7084387473004291375120) (lf 134152768102548) (lf 134152768102548)) (node (lf 16711950551) (lf 9298167929425630068808) (lf 16711950551) (lf 16711950551)) (node (lf 16577880279) (lf 15570108452) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286173) (lf 878301993364799516) (lf 1286173) (lf 1286173)) (node (lf 532539) (lf 8855355973274968883224) (lf 532539) (lf 532539)) (node (lf 15101304989) (lf 666607514057605128) (lf 15101304989) (lf 15101304989)) (node (lf 1007735) (lf 990893080339775544) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4899151881) (lf 3440943) (lf 4899151881) (lf 4899151881)) (node (lf 819750800901554310) (lf 1135014320695902262) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 110514274869385) (lf 7379508373079091216430) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 8560054939110678544396) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600842263877932630150) (lf 3408225) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16107700368) (lf 1008926176385433690) (lf 16107700368) (lf 16107700368)) (node (lf 63228026216531) (lf 7527172402059630149686) (lf 63228026216531) (lf 63228026216531)) (node (lf 7852679251) (lf 891803990382395428) (lf 7852679251) (lf 7852679251))) (node (node (lf 12282159251) (lf 878300893047848976) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 9298275985030361579536) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 9298240000213807661152) (lf 1794139) (lf 1794139)) (node (lf 16712130805) (lf 8117396146029278461990) (lf 16712130805) (lf 16712130805))) (node (node (lf 990878240020267148) (lf 1116982328255512604) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1024053) (lf 9150593950447406153752) (lf 1024053) (lf 1024053)) (node (lf 1827023) (lf 1044909887320260616) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 1044942872938086468) (lf 1958111) (lf 1958111)))))) (node (node (node (node (node (lf 286725) (lf 8658067569) (lf 9002920943954426413126) (lf 286725)) (node (lf 221207) (lf 878300895061114926) (lf 221207) (lf 221207)) (node (lf 516151) (lf 6641611578635998052380) (lf 516151) (lf 516151)) (node (lf 12987084341976450695200) (lf 6789149491433807593480) (lf 12987084341976450695200) (lf 12987084341976450695200))) (node (node (lf 110510650499205) (lf 3326259) (lf 110510650499205) (lf 110510650499205)) (node (lf 3825524773) (lf 927843788759089210) (lf 3825524773) (lf 3825524773)) (node (lf 13490495625) (lf 9150404811357684154414) (lf 13490495625) (lf 13490495625)) (node (lf 136905372803303) (lf 101164465455116) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1224988445433233416) (lf 3539297) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 63225878437907) (lf 1080987066810892384) (lf 63225878437907) (lf 63225878437907)) (node (lf 12470512451469747699730) (lf 9150666024534118629430) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 111830139851395719213236274) (lf 891806189405683748) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 7896026202252887867526) (lf 864780748316999696) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524279136309) (lf 8855139800492854706200) (lf 66524279136309) (lf 66524279136309)) (node (lf 67626072694811) (lf 9127583752) (lf 67626072694811) (lf 67626072694811)) (node (lf 141303956283625) (lf 107763280150566) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 1597579) (lf 17248821441) (lf 127557442535506) (lf 1597579)) (node (lf 1237135) (lf 1116988376039227438) (lf 1237135) (lf 1237135)) (node (lf 1614019) (lf 7527091322972686172188) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 101164197019656) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3227973) (lf 13624270987) (lf 13624270987)) (node (lf 7181033515) (lf 927847087293972544) (lf 7181033515) (lf 7181033515)) (node (lf 8634058124478226456770) (lf 8855274923874838855732) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943787) (lf 134149814779916) (lf 16040943787) (lf 16040943787))) (node (node (lf 5570453523) (lf 3539313) (lf 5570453523) (lf 5570453523)) (node (lf 64325255864371) (lf 7526956208386795044880) (lf 64325255864371) (lf 64325255864371)) (node (lf 1810581) (lf 9150485886046581620800) (lf 1810581) (lf 1810581)) (node (lf 13724936103172250681444) (lf 891813885987192868) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10805780629) (lf 783715955561054232) (lf 10805780629) (lf 10805780629)) (node (lf 8120639513) (lf 9297969744653746339864) (lf 8120639513) (lf 8120639513)) (node (lf 1810525) (lf 12818677796) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 909820590465564714) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221601413) (lf 3490065) (lf 13221601413) (lf 13221601413)) (node (lf 10805813393) (lf 963877534721294388) (lf 10805813393) (lf 10805813393)) (node (lf 47834058006599) (lf 8043681221830785957916) (lf 47834058006599) (lf 47834058006599)) (node (lf 6778560549) (lf 120955406614536) (lf 6778560549) (lf 6778560549))) (node (node (lf 86321394720901) (lf 3342667) (lf 86321394720901) (lf 86321394720901)) (node (lf 303117) (lf 981894683016511560) (lf 303117) (lf 303117)) (node (lf 12249124504285601153092) (lf 7600977391653600460852) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7584211023) (lf 6567806583544469602324) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182728842672787832836) (lf 3416479) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 64324987297813) (lf 6862999522521609830416) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134471) (lf 9298077857433082495048) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 13288128548) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957988797898440714) (lf 981891931351760920) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3959840811) (lf 7527172385566955733016) (lf 3959840811) (lf 3959840811)) (node (lf 15101305051) (lf 1826924) (lf 15101305051) (lf 15101305051)) (node (lf 114852675792889672658419804) (lf 7453367412465659838520) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 13356032135) (lf 13356032135)) (node (lf 1466531) (lf 900827140072210486) (lf 1466531) (lf 1466531)) (node (lf 8486430125394151096454) (lf 8855401011470265925660) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 801717702841630732) (lf 16577781927) (lf 16577781927))) (node (node (lf 5301723143) (lf 3473751) (lf 5301723143) (lf 5301723143)) (node (lf 131403384971431) (lf 963883583041880142) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197523471) (lf 9150566944242804670516) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577380161132323242088) (lf 909808495837659156) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12147925125) (lf 117660831105059) (lf 12147925125) (lf 12147925125)) (node (lf 101717107957927) (lf 9298023783451228373008) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843401) (lf 8265123241897275113548) (lf 1843401) (lf 1843401)) (node (lf 9150697582724241866934) (lf 120953527566372) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6241361933) (lf 900827138327379996) (lf 6241361933) (lf 6241361933)) (node (lf 8389091381) (lf 8855364980474223640600) (lf 8389091381) (lf 8389091381)) (node (lf 14832738461) (lf 8117233999950018412552) (lf 14832738461) (lf 14832738461)) (node (lf 2105595) (lf 108864805060676) (lf 2105595) (lf 2105595))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8658034753) (lf 13288439878) (lf 77978150488493595035746308)) (node (lf 516119) (lf 878304193596047406) (lf 516119) (lf 516119)) (node (lf 1564855) (lf 6715425576528734748700) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 8560036922513145774088) (lf 942183) (lf 942183))) (node (node (lf 900799099506311300) (lf 3473719) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7046897703) (lf 981891933633462330) (lf 7046897703) (lf 7046897703)) (node (lf 1663051) (lf 7084369478396991160372) (lf 1663051) (lf 1663051)) (node (lf 136905372803273) (lf 8117450174931155845132) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9731956877) (lf 3309923) (lf 9731956877) (lf 9731956877)) (node (lf 100617462112403) (lf 1135030264486920288) (lf 100617462112403) (lf 100617462112403)) (node (lf 16309248211) (lf 8855301948771138011194) (lf 16309248211) (lf 16309248211)) (node (lf 16577880275) (lf 990885382684229668) (lf 16577880275) (lf 16577880275))) (node (node (lf 10330320810210796666888) (lf 927831143100301328) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3825655833) (lf 8264925054926368129048) (lf 3825655833) (lf 3825655833)) (node (lf 104576584825608357357895706) (lf 14966423564) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905641238713) (lf 115459861659686) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1409359877) (lf 3219847) (lf 134155183489116) (lf 1409359877)) (node (lf 1318945) (lf 819754099167117364) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 7527109337371195686940) (lf 1613893) (lf 1613893)) (node (lf 1597603) (lf 107761266884616) (lf 1597603) (lf 1597603))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129204361715851) (lf 981891934036115520) (lf 129204361715851) (lf 129204361715851)) (node (lf 8634058124478159274122) (lf 7527136372163099492404) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1126030764498567338) (lf 1098955282677858316) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 12013707411) (lf 3309941) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 8855121781696298680336) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443482309) (lf 9150503900445091135552) (lf 16443482309) (lf 16443482309)) (node (lf 139104933028083) (lf 990893079265738788) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 101715631349897) (lf 819744752580083736) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288719513) (lf 8855256894083166552088) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725718605901) (lf 105014769844266) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846315739) (lf 8560280135584721895466) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 2617319431) (lf 3277077) (lf 2617319431) (lf 2617319431)) (node (lf 12953329817) (lf 1008913530995081268) (lf 12953329817) (lf 12953329817)) (node (lf 47834057990151) (lf 9298059818845317169180) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 8117513223126915891208) (lf 1892455) (lf 1892455))) (node (node (lf 702640716170477700) (lf 3408207) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1351139264657915916) (lf 1135017065582231587) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 121509793849541) (lf 8855355988668131672116) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449731119) (lf 8117333085738890510356) (lf 7449731119) (lf 7449731119))) (node (node (lf 10182836931263069331460) (lf 3441023) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 134702322573461) (lf 7896017190651223769104) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 9298122893429356281928) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 108858899480612) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 1134996726496591896) (lf 14698127515) (lf 14698127515)) (node (lf 138001260044443) (lf 8855337958876459368472) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353243) (lf 6124949611188743929864) (lf 16980353243) (lf 16980353243)) (node (lf 1153060609606975708) (lf 8560181064089500958776) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1140924423) (lf 3375401) (lf 1140924423) (lf 1140924423)) (node (lf 1368103) (lf 963877534855512118) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 8855446047466539712540) (lf 57729259987013) (lf 57729259987013)) (node (lf 66528037642343) (lf 1044912086343516172) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11745239183) (lf 3473755) (lf 11745239183) (lf 11745239183)) (node (lf 16174817455) (lf 1117005970372755534) (lf 16174817455) (lf 16174817455)) (node (lf 12322920488879339913230) (lf 9298167918430513791028) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723048) (lf 134150351650836) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 3691192343) (lf 734172510832263184) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669479) (lf 9298059812248247402512) (lf 135802102669479) (lf 135802102669479)) (node (lf 1646745) (lf 9298167931624653324364) (lf 1646745) (lf 1646745)) (node (lf 13872528070710259515496) (lf 134148204101668) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 88521223348365) (lf 918841536836894748) (lf 88521223348365) (lf 88521223348365)) (node (lf 532533) (lf 8265105198911463276568) (lf 532533) (lf 532533)) (node (lf 794719) (lf 765686706262540296) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 909834884116725828) (lf 2105535) (lf 2105535))))) (node (node (node (node (lf 1335429) (lf 17249050873) (lf 990900776921169990) (lf 1335429)) (node (lf 1319063) (lf 918841538044854318) (lf 1319063) (lf 1319063)) (node (lf 12953526433) (lf 7527082315773431414812) (lf 12953526433) (lf 12953526433)) (node (lf 1925349) (lf 93467615510536) (lf 1925349) (lf 1925349))) (node (node (lf 1138699) (lf 3375425) (lf 1138699) (lf 1138699)) (node (lf 7046733833) (lf 1080971125435793466) (lf 7046733833) (lf 7046733833)) (node (lf 50032947060747) (lf 8855256909476329340980) (lf 50032947060747) (lf 50032947060747)) (node (lf 1117020816129425608) (lf 891789699281633292) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10805715081) (lf 3244397) (lf 10805715081) (lf 10805715081)) (node (lf 8929061901273753084066) (lf 1135043458626453624) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2007251) (lf 9150485882748046737466) (lf 2007251) (lf 2007251)) (node (lf 16309182643) (lf 828760191729549348) (lf 16309182643) (lf 16309182643))) (node (node (lf 84122774184073) (lf 1008895936393117712) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953542169) (lf 7084360455804573614104) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003407855819) (lf 105014769303588) (lf 138003407855819) (lf 138003407855819)) (node (lf 16712016057) (lf 134151559610406) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 4630618117) (lf 3326211) (lf 990907373990936658) (lf 4630618117)) (node (lf 6509830173) (lf 864790095440904244) (lf 6509830173) (lf 6509830173)) (node (lf 97926681079912863791333380) (lf 9297996768450533867548) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 108860778528776) (lf 7852597349) (lf 7852597349))) (node (node (lf 1946296333) (lf 3375433) (lf 1946296333) (lf 1946296333)) (node (lf 1053944578863022218) (lf 1080971125838446656) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 42336231399437) (lf 9298023803242437673012) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930637) (lf 882786895388770324) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161240211) (lf 3424633) (lf 14161240211) (lf 14161240211)) (node (lf 3825639445) (lf 6862891436130552741904) (lf 3825639445) (lf 3825639445)) (node (lf 1098999269451923604) (lf 9150593972437638709312) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980582645) (lf 891820483057057828) (lf 16980582645) (lf 16980582645))) (node (node (lf 6789122479188201341064) (lf 878307490654584856) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136902151184565) (lf 8855274908481676066840) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332555702301) (lf 13154115652) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846119099) (lf 9002839868166017318962) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 9597689991) (lf 3408153) (lf 9597689991) (lf 9597689991)) (node (lf 15101075617) (lf 1116999922052169780) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821732469624815622) (lf 8265060165114212745244) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6912794663) (lf 990866692060708872) (lf 6912794663) (lf 6912794663))) (node (node (lf 918820095354028164) (lf 3539279) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 11142328850567594852390) (lf 927853686511222860) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 120960038027460) (lf 8855364995867386429492) (lf 120960038027460) (lf 120960038027460)) (node (lf 16175194287) (lf 801722104780570644) (lf 16175194287) (lf 16175194287))) (node (node (lf 12147925139) (lf 107212047671312) (lf 12147925139) (lf 12147925139)) (node (lf 1098979476296319124) (lf 9150395787665754980368) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2040023) (lf 9298140907827865796680) (lf 2040023) (lf 2040023)) (node (lf 16712130791) (lf 111057922768932) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111115) (lf 810737553593761820) (lf 14698111115) (lf 14698111115)) (node (lf 1126004372998013082) (lf 7896125281440327368728) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 139103053766813) (lf 8117197971152999383048) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056891) (lf 134152767569976) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1677860873) (lf 3326251) (lf 1677860873) (lf 1677860873)) (node (lf 100617059360903) (lf 1080971125167358006) (lf 100617059360903) (lf 100617059360903)) (node (lf 1477220814650114056) (lf 9298239962830412316700) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7584161893) (lf 91268860657676) (lf 7584161893) (lf 7584161893))) (node (node (lf 11745222791) (lf 3277149) (lf 11745222791) (lf 11745222791)) (node (lf 16107700398) (lf 1080981571400237142) (lf 16107700398) (lf 16107700398)) (node (lf 1071978770998018190) (lf 7379562420672666271798) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 140753663541480) (lf 9003056024455457079316) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10268893319) (lf 810727101253836816) (lf 10268893319) (lf 10268893319)) (node (lf 7010591510958326464662) (lf 8855446040869469945872) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711950489) (lf 9298167939321234718810) (lf 16711950489) (lf 16711950489)) (node (lf 13872528070710259417144) (lf 7231952430489609371686) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 8117288054694580748428) (lf 1008913529384468508) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1024065) (lf 9150566928849641881624) (lf 1024065) (lf 1024065)) (node (lf 1843423) (lf 909801896485879816) (lf 1843423) (lf 1843423)) (node (lf 2056383) (lf 134153572876356) (lf 2056383) (lf 2056383))))) (node (node (node (node (lf 1335431) (lf 17249018097) (lf 134153975529546) (lf 1335431)) (node (lf 1269911) (lf 1008901984982138926) (lf 1269911) (lf 1269911)) (node (lf 565315) (lf 8264952078723155656732) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 9002776794681489833992) (lf 1925351) (lf 1925351))) (node (node (lf 10403029131) (lf 3522881) (lf 10403029131) (lf 10403029131)) (node (lf 1333122668064702472) (lf 1135014320964337722) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 120410416455883) (lf 7379535397975390371892) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742795) (lf 115458116829196) (lf 7315742795) (lf 7315742795))) (node (node (lf 1812111379) (lf 3441009) (lf 1812111379) (lf 1812111379)) (node (lf 1482805) (lf 6715299469142098378768) (lf 1482805) (lf 1482805)) (node (lf 14161584277) (lf 9298167921729048674362) (lf 14161584277) (lf 14161584277)) (node (lf 66528306159669) (lf 1044932977064558628) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10268893321) (lf 1134996725959720976) (lf 10268893321) (lf 10268893321)) (node (lf 66524279119897) (lf 7896017195049270280216) (lf 66524279119897) (lf 66524279119897)) (node (lf 8191345281055680184474) (lf 778276) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 828755797172748330) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 9463472261) (lf 3326221) (lf 9463472261) (lf 9463472261)) (node (lf 4362346513) (lf 918841538447507508) (lf 4362346513) (lf 4362346513)) (node (lf 15369609413) (lf 8855301932278463594524) (lf 15369609413) (lf 15369609413)) (node (lf 7315693637) (lf 8117477194329896861704) (lf 7315693637) (lf 7315693637))) (node (node (lf 81000833945388945089052676) (lf 3162443) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7315218469) (lf 1135014321366990912) (lf 7315218469) (lf 7315218469)) (node (lf 59929625468997) (lf 8265042163909842763828) (lf 59929625468997) (lf 59929625468997)) (node (lf 110016824881924623630630988) (lf 990873288056274964) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 15944596496403) (lf 3539321) (lf 15944596496403) (lf 15944596496403)) (node (lf 64325255864341) (lf 8855139796094808195088) (lf 64325255864341) (lf 64325255864341)) (node (lf 12617996332616565440534) (lf 8043699260418551283784) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664461493) (lf 1044942872669356068) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6107127827) (lf 927848735823216664) (lf 6107127827) (lf 6107127827)) (node (lf 1116998273120780468) (lf 7896071238244798824472) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12839366271999406604316) (lf 14764728412) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 68727329366109) (lf 127555295051826) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11208351879) (lf 3522841) (lf 11208351879) (lf 11208351879)) (node (lf 352291) (lf 1135014320561684532) (lf 352291) (lf 352291)) (node (lf 113812943986823) (lf 7896134290838605381660) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257831) (lf 666609713080860684) (lf 15638257831) (lf 15638257831))) (node (node (lf 1140973575) (lf 3277139) (lf 1140973575) (lf 1140973575)) (node (lf 11745452175) (lf 1080976071694614604) (lf 11745452175) (lf 11745452175)) (node (lf 990904631520952460) (lf 8855401024664405458996) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040911023) (lf 882786898073387028) (lf 16040911023) (lf 16040911023))) (node (node (lf 12147957909) (lf 107214597963811) (lf 12147957909) (lf 12147957909)) (node (lf 1499191) (lf 8264979093723850162192) (lf 1499191) (lf 1499191)) (node (lf 15101255833) (lf 9150666034429723279432) (lf 15101255833) (lf 15101255833)) (node (lf 16577880247) (lf 884772) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946378253) (lf 837759151358033948) (lf 1946378253) (lf 1946378253)) (node (lf 4362559517) (lf 9150503878454858579992) (lf 4362559517) (lf 4362559517)) (node (lf 139103322218701) (lf 6789068426640514777096) (lf 139103322218701) (lf 139103322218701)) (node (lf 1007727) (lf 9003002001051137835064) (lf 1007727) (lf 1007727)))) (node (node (node (lf 79791760533807327459983364) (lf 3457327) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1035927981531652258) (lf 864793393975787578) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 15638012103) (lf 7527082325669036064814) (lf 15638012103) (lf 15638012103)) (node (lf 8121098345) (lf 765688909715030028) (lf 8121098345) (lf 8121098345))) (node (node (lf 1187857) (lf 3440993) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1080983768276009050) (lf 1466419) (lf 1466419)) (node (lf 50033618214931) (lf 8855337975369133785142) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679219) (lf 11140382756) (lf 7852679219) (lf 7852679219))) (node (node (lf 14429642899) (lf 819744752043212816) (lf 14429642899) (lf 14429642899)) (node (lf 9076653868811560468630) (lf 6641530511643681980440) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 9298276029010826690656) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554745) (lf 8560118003799113007142) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 990879889489035404) (lf 1116999920441557020) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8389042205) (lf 9298167903037351002136) (lf 8389042205) (lf 8389042205)) (node (lf 1843297) (lf 74774038741000) (lf 1843297) (lf 1843297)) (node (lf 1958079) (lf 111063962566726) (lf 1958079) (lf 1958079)))))) (node (node (node (node (node (lf 155655) (lf 8658067553) (lf 115462009143366) (lf 155655)) (node (lf 221199) (lf 819750800632234030) (lf 221199) (lf 221199)) (node (lf 516143) (lf 6862972507520915324956) (lf 516143) (lf 516143)) (node (lf 1585337444088922144) (lf 7231871349203642138632) (lf 1585337444088922144) (lf 1585337444088922144))) (node (node (lf 110511187435657) (lf 3391797) (lf 110511187435657) (lf 110511187435657)) (node (lf 2617548809) (lf 927848738104918074) (lf 2617548809) (lf 2617548809)) (node (lf 128106595131529) (lf 9297996778346138517550) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404873) (lf 828739304498331660) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1224996691971784716) (lf 3162467) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 92487031301390908245950482) (lf 1080987068958376032) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512453668770955282) (lf 7379562422871689527354) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577896691) (lf 909820588183601188) (lf 16577896691) (lf 16577896691))) (node (node (lf 1253401) (lf 878307490117713936) (lf 1253401) (lf 1253401)) (node (lf 4362543159) (lf 6641611576436974796824) (lf 4362543159) (lf 4362543159)) (node (lf 104576584825608357357961290) (lf 105012488142856) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17249018101) (lf 8560172046994641551398) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1597587) (lf 9482761497348356702400) (lf 14093746258) (lf 1597587)) (node (lf 1564823) (lf 1116999921649516590) (lf 1564823) (lf 1564823)) (node (lf 1630403) (lf 8264961085922410414108) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 8560117987306438590472) (lf 1925315) (lf 1925315))) (node (node (lf 11476885643) (lf 3260741) (lf 11476885643) (lf 11476885643)) (node (lf 90068884532267569981440010) (lf 927848738507571264) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8043708269824413548682) (lf 9150422829054728552500) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16846250187) (lf 8560280119092047478796) (lf 16846250187) (lf 16846250187))) (node (node (lf 82814444134824463330082835) (lf 3424627) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3557187621) (lf 7600743184681767469072) (lf 3557187621) (lf 3557187621)) (node (lf 2007237) (lf 9298059838636526469184) (lf 2007237) (lf 2007237)) (node (lf 13724918087124272316468) (lf 909828284765110308) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 101715094446217) (lf 878297595049787416) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115288719541) (lf 7084369463003828371480) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332555817037) (lf 134153237332004) (lf 53332555817037) (lf 53332555817037)) (node (lf 16980599019) (lf 127554758180906) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 13221666949) (lf 3522833) (lf 13221666949) (lf 13221666949)) (node (lf 12953329821) (lf 981883685752750132) (lf 12953329821) (lf 12953329821)) (node (lf 56630687899719) (lf 8265042150715703230492) (lf 56630687899719) (lf 56630687899719)) (node (lf 16443580645) (lf 127552476479496) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787525) (lf 3391821) (lf 112709673787525) (lf 112709673787525)) (node (lf 892965) (lf 1008916280780783688) (lf 892965) (lf 892965)) (node (lf 12249052438445024641036) (lf 7896125296833490157620) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 7584210991) (lf 7231889370199221420052) (lf 7584210991) (lf 7584210991))) (node (node (lf 10182836931263069331474) (lf 3506557) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 93091568007182266614972436) (lf 7379508356586416799760) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16577650887) (lf 8855365006862502707272) (lf 16577650887) (lf 16577650887)) (node (lf 8121147507) (lf 945864778902454308) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537361555) (lf 1008913529116033048) (lf 10537361555) (lf 10537361555)) (node (lf 102816351084699) (lf 7600959361861928157208) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103322218715) (lf 16375513183) (lf 139103322218715) (lf 139103322218715)) (node (lf 139105067245789) (lf 107764488110136) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 7305658333200028598407) (lf 3440927) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 434213) (lf 918841538581725238) (lf 434213) (lf 434213)) (node (lf 8486466154191170060422) (lf 8265123215508996046876) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 882782497342259212) (lf 15503777959) (lf 15503777959))) (node (node (lf 5301985295) (lf 3490135) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971407) (lf 981897981551394894) (lf 131403384971407) (lf 131403384971407)) (node (lf 12322920488879339946054) (lf 9298140896832749518900) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 13577380161132323242088) (lf 120956211920916) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 6641530511650192507012) (lf 119859854393379) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 7527172381168909221904) (lf 101717107957911) (lf 101717107957911)) (node (lf 2040033) (lf 9298140910026889052236) (lf 2040033) (lf 2040033)) (node (lf 2039929) (lf 1098999263142838308) (lf 2039929) (lf 2039929))) (node (node (lf 85837127537679366701088780) (lf 918820090991108124) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 483357) (lf 9150512885654113337368) (lf 483357) (lf 483357)) (node (lf 16980353181) (lf 8559955857719852957704) (lf 16980353181) (lf 16980353181)) (node (lf 2105591) (lf 7748524331441874059332) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 1106053) (lf 8657969249) (lf 134153707094086) (lf 1106053)) (node (lf 516111) (lf 864786796906020910) (lf 516111) (lf 516111)) (node (lf 1564847) (lf 6862999529118679597084) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 747672312182259720) (lf 942187) (lf 942187))) (node (node (lf 900803497552822404) (lf 3506487) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7046750217) (lf 1008908582051905594) (lf 7046750217) (lf 7046750217)) (node (lf 50033081294923) (lf 7379517383576880857140) (lf 50033081294923) (lf 50033081294923)) (node (lf 9150666052579048063176) (lf 882782500026875916) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9731956873) (lf 3342691) (lf 9731956873) (lf 9731956873)) (node (lf 133602945179827) (lf 1117024662070427760) (lf 133602945179827) (lf 133602945179827)) (node (lf 8929206034056095482002) (lf 9150449853951027707962) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 1044928579017981988) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330428900450345598996) (lf 927848735286345744) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639543) (lf 8855220865286147522584) (lf 8120639543) (lf 8120639543)) (node (lf 121510733439179) (lf 105012756578316) (lf 121510733439179) (lf 121510733439179)) (node (lf 16712114361) (lf 120957419880486) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 15570141288) (lf 2483101701)) (node (lf 2214830105) (lf 878301994975412276) (lf 2214830105) (lf 2214830105)) (node (lf 55530505183301) (lf 8264979100320919928860) (lf 55530505183301) (lf 55530505183301)) (node (lf 8929278100447367282850) (lf 8117450172732132589576) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1155085) (lf 3211591) (lf 1155085) (lf 1155085)) (node (lf 837765199679471754) (lf 1008911880586788928) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1679437) (lf 8265006135112823734324) (lf 1679437) (lf 1679437)) (node (lf 7584194667) (lf 747678904554389524) (lf 7584194667) (lf 7584194667))) (node (node (lf 12013723795) (lf 3342709) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412517) (lf 9150269686876188377104) (lf 64324987412517) (lf 64324987412517)) (node (lf 14832672917) (lf 9298077853035035983936) (lf 14832672917) (lf 14832672917)) (node (lf 139104664576181) (lf 1044936275599491108) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10805780617) (lf 878301993096364056) (lf 10805780617) (lf 10805780617)) (node (lf 136902151184567) (lf 9150404799263056248856) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398229021) (lf 12348809272) (lf 51133398229021) (lf 51133398229021)) (node (lf 16846315707) (lf 990885383758381098) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4764803079) (lf 3293461) (lf 4764803079) (lf 4764803079)) (node (lf 15100813465) (lf 1080962877555081268) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821735768226848834) (lf 7600977378459460927516) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449944167) (lf 8560235080896750436360) (lf 7449944167) (lf 7449944167))) (node (node (lf 7526974222789667537028) (lf 3440975) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 1135017065582231619) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 9150503893848021368884) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194347) (lf 9002776801278559600660) (lf 16175194347) (lf 16175194347))) (node (node (lf 10268876947) (lf 3473791) (lf 10268876947) (lf 10268876947)) (node (lf 134702591025301) (lf 8043591143241168617488) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 8265123239698251857992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986896983) (lf 1098987168514752548) (lf 7986896983) (lf 7986896983))) (node (node (lf 12550627475) (lf 1135014318682636312) (lf 12550627475) (lf 12550627475)) (node (lf 855786745484361882) (lf 9150485864056349065240) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832853149) (lf 6272523563778688778248) (lf 14832853149) (lf 14832853149)) (node (lf 140754468946140) (lf 120958627840056) (lf 140754468946140) (lf 140754468946140)))) (node (node (node (lf 1677795335) (lf 3424553) (lf 1677795335) (lf 1677795335)) (node (lf 3691372583) (lf 981891933365026870) (lf 3691372583) (lf 3691372583)) (node (lf 40136939708425) (lf 9150593952646429409308) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500755017) (lf 76973061996556) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13892722831) (lf 3490139) (lf 13892722831) (lf 13892722831)) (node (lf 16174669969) (lf 1135020368882270286) (lf 16174669969) (lf 16174669969)) (node (lf 1071978770998051014) (lf 9150666023434607001652) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657395039200706664) (lf 990873289130475540) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5838675991) (lf 878287698908119056) (lf 5838675991) (lf 5838675991)) (node (lf 135802102669463) (lf 8265060158517142978576) (lf 135802102669463) (lf 135802102669463)) (node (lf 2039961) (lf 9150666036628746534988) (lf 2039961) (lf 2039961)) (node (lf 113643749955258445950943288) (lf 6789167522324991524902) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 121506840682637) (lf 927848736091652124) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362510365) (lf 9150548914451132366872) (lf 4362510365) (lf 4362510365)) (node (lf 778331) (lf 828737101985251336) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 120959433146436) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 1597573) (lf 17249050865) (lf 120959835799626) (lf 1597573)) (node (lf 1319055) (lf 927848737299611694) (lf 1319055) (lf 1319055)) (node (lf 17248559289) (lf 7600869292068403839004) (lf 17248559289) (lf 17248559289)) (node (lf 1990885) (lf 8117333079141820743688) (lf 1990885) (lf 1990885))) (node (node (lf 5033271307) (lf 3440961) (lf 5033271307) (lf 5033271307)) (node (lf 7046897673) (lf 1116994973108994106) (lf 7046897673) (lf 7046897673)) (node (lf 50033081278475) (lf 9150404814656219037748) (lf 50033081278475) (lf 50033081278475)) (node (lf 1117024664621465800) (lf 111060070252556) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 720655664502898824) (lf 3285391) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8929043885775664726162) (lf 5756068777307456864272) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728661) (lf 9298059835337991585850) (lf 1728661) (lf 1728661)) (node (lf 9224480056519836713138) (lf 882803388063301668) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715094462613) (lf 1008913528579162128) (lf 101715094462613) (lf 101715094462613)) (node (lf 66524816023605) (lf 7379508360984463310872) (lf 66524816023605) (lf 66524816023605)) (node (lf 120410684874907) (lf 108864469516324) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445854497302812360888) (lf 1044926380263669798) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 2483200005) (lf 3482023) (lf 1044956067077619804) (lf 2483200005)) (node (lf 2214797329) (lf 878307492533633076) (lf 2214797329) (lf 2214797329)) (node (lf 11953940559313576148996) (lf 7379562406379015110684) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258181) (lf 7748524298456525225992) (lf 7047258181) (lf 7047258181))) (node (node (lf 42333143965709) (lf 3424585) (lf 42333143965709) (lf 42333143965709)) (node (lf 8633913991695749628042) (lf 1116998271643877440) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 59929625469003) (lf 7527172400960118521908) (lf 59929625469003) (lf 59929625469003)) (node (lf 8389533805) (lf 909808493555646484) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161436819) (lf 3449251) (lf 14161436819) (lf 14161436819)) (node (lf 7852204085) (lf 7084252365015470014480) (lf 7852204085) (lf 7852204085)) (node (lf 1761367) (lf 9298167925027583557696) (lf 1761367) (lf 1761367)) (node (lf 139104933028021) (lf 909834881834975268) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269787) (lf 900827138058944536) (lf 1269787) (lf 1269787)) (node (lf 136901614280857) (lf 9150422813661565763608) (lf 136901614280857) (lf 136901614280857)) (node (lf 68725987057693) (lf 13288333382) (lf 68725987057693) (lf 68725987057693)) (node (lf 9298289549712696230074) (lf 7453367409167124955186) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 10134560903) (lf 3424537) (lf 10134560903) (lf 10134560903)) (node (lf 8265006124671490523280) (lf 1135006070465789987) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 98531217821735768159698950) (lf 8855355975473992138780) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040927463) (lf 9003001974662858768392) (lf 16040927463) (lf 16040927463))) (node (node (lf 918820095555379332) (lf 3162451) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11142328850567594852366) (lf 963882483530252364) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 990904631520952460) (lf 9150512901047276126260) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16040943823) (lf 101165002326036) (lf 16040943823) (lf 16040943823))) (node (node (lf 99516339658901) (lf 107212584542232) (lf 99516339658901) (lf 99516339658901)) (node (lf 1098979476296319124) (lf 9297969740255699828752) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1761433) (lf 8855446071655795523656) (lf 1761433) (lf 1761433)) (node (lf 16712130775) (lf 14093533220) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698373275) (lf 878300893853155356) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 8043699234030272217112) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305037) (lf 8559919828922833928200) (lf 15101305037) (lf 15101305037)) (node (lf 1056887) (lf 945857084065988664) (lf 1056887) (lf 1056887)))) (node (node (node (lf 40133852274697) (lf 3391789) (lf 40133852274697) (lf 40133852274697)) (node (lf 127005875364007) (lf 1116999922186387510) (lf 127005875364007) (lf 127005875364007)) (node (lf 1477237857281687560) (lf 9298275991627431346204) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 66527500738633) (lf 8560036924712169029644) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13892706439) (lf 3318163) (lf 13892706439) (lf 13892706439)) (node (lf 16107552912) (lf 1117010368419266646) (lf 16107552912) (lf 16107552912)) (node (lf 8781650092016033906830) (lf 7527136373262611120182) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986913395) (lf 765703198936973348) (lf 7986913395) (lf 7986913395))) (node (node (lf 12282175639) (lf 810737552788455440) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 9150593946049359642640) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711753881) (lf 9298276025712291807322) (lf 16711753881) (lf 16711753881)) (node (lf 13872528070710125199416) (lf 7305739406784581795878) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 990879889489084564) (lf 1080953531236483100) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 8389140509) (lf 9298140881439586730008) (lf 8389140509) (lf 8389140509)) (node (lf 1827035) (lf 9127100424) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 8560280149878373056580) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1597575) (lf 17249018049) (lf 990902975944425546) (lf 1597575)) (node (lf 1269903) (lf 1008913530592428078) (lf 1269903) (lf 1269903)) (node (lf 581699) (lf 8855247889082935050268) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 801715507710803976) (lf 1990887) (lf 1990887))) (node (node (lf 11476770955) (lf 3547567) (lf 11476770955) (lf 11476770955)) (node (lf 1400875) (lf 900827140743299136) (lf 1400875) (lf 1400875)) (node (lf 113813212455051) (lf 7527109350565335220276) (lf 113813212455051) (lf 113813212455051)) (node (lf 7315742763) (lf 120955675049996) (lf 7315742763) (lf 7315742763))) (node (node (lf 3422724115) (lf 3457393) (lf 3422724115) (lf 3422724115)) (node (lf 3825639475) (lf 6862873421732043227152) (lf 3825639475) (lf 3825639475)) (node (lf 16443400341) (lf 9298239979323086733370) (lf 16443400341) (lf 16443400341)) (node (lf 68727597867109) (lf 97863783039012) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12416393367) (lf 1135014318145765392) (lf 12416393367) (lf 12416393367)) (node (lf 4362543129) (lf 8264952076524132401176) (lf 4362543129) (lf 4362543129)) (node (lf 9224371956933029675162) (lf 1826852) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332443) (lf 107763548586026) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 10000343173) (lf 3375377) (lf 10000343173) (lf 10000343173)) (node (lf 6509830161) (lf 927840490224205876) (lf 6509830161) (lf 6509830161)) (node (lf 13758931077) (lf 9150449837458353291292) (lf 13758931077) (lf 13758931077)) (node (lf 7315693605) (lf 8560199052099731406856) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321394720907) (lf 3244363) (lf 86321394720907) (lf 86321394720907)) (node (lf 352269) (lf 918844288233209928) (lf 352269) (lf 352269)) (node (lf 51132458639373) (lf 8855337974269622157364) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 1044916484390027284) (lf 1957999) (lf 1957999))) (node (node (lf 15944596496389) (lf 3187075) (lf 15944596496389) (lf 15944596496389)) (node (lf 3557072917) (lf 9297861653864642740240) (lf 3557072917) (lf 3557072917)) (node (lf 12618104422856248672278) (lf 8265060189303468556360) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549813) (lf 107759387836452) (lf 16980549813) (lf 16980549813))) (node (node (lf 3959644171) (lf 963853888912646168) (lf 3959644171) (lf 3959644171)) (node (lf 1116994424628740248) (lf 8265006119719660945432) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 12839492374438441861148) (lf 14967079004) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8389566573) (lf 134152364916786) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13355835527) (lf 3326235) (lf 13355835527) (lf 13355835527)) (node (lf 417827) (lf 837769597188259894) (lf 417827) (lf 417827)) (node (lf 118211393151111) (lf 9150512887853136592924) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911047) (lf 81373255860236) (lf 16040911047) (lf 16040911047))) (node (node (lf 3154255887) (lf 3342675) (lf 3154255887) (lf 3154255887)) (node (lf 16040452267) (lf 1080976073842098252) (lf 16040452267) (lf 16040452267)) (node (lf 120960037978252) (lf 9150548929844295155764) (lf 120960037978252) (lf 120960037978252)) (node (lf 16040714415) (lf 7453376399873705295892) (lf 16040714415) (lf 16040714415))) (node (node (lf 99516339626117) (lf 109964249595939) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855654) (lf 9297996761853464100880) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711868617) (lf 9298239987019668127816) (lf 16711868617) (lf 16711868617)) (node (lf 16577781975) (lf 16375513124) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946329101) (lf 878304192388087836) (lf 1946329101) (lf 1946329101)) (node (lf 8389140539) (lf 9298077831044803428376) (lf 8389140539) (lf 8389140539)) (node (lf 123709890863261) (lf 7305577260705321746440) (lf 123709890863261) (lf 123709890863261)) (node (lf 974959) (lf 1044936275868319800) (lf 974959) (lf 974959)))) (node (node (node (lf 84122371432583) (lf 3506479) (lf 84122371432583) (lf 84122371432583)) (node (lf 1035923583015338118) (lf 878307492936286266) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512009) (lf 8264952088618760306734) (lf 13490512009) (lf 13490512009)) (node (lf 7584161865) (lf 9002812825677532119052) (lf 7584161865) (lf 7584161865))) (node (node (lf 9346855575561) (lf 3473761) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439284441139) (lf 1080983770423492698) (lf 32439284441139) (lf 32439284441139)) (node (lf 63228026183699) (lf 9150485880549023481910) (lf 63228026183699) (lf 63228026183699)) (node (lf 7986896979) (lf 91266713174052) (lf 7986896979) (lf 7986896979))) (node (node (lf 12282159239) (lf 878301992559493136) (lf 12282159239) (lf 12282159239)) (node (lf 1515577) (lf 7526974227183351070744) (lf 1515577) (lf 1515577)) (node (lf 51133398278171) (lf 666607518017028104) (lf 51133398278171) (lf 51133398278171)) (node (lf 16712130793) (lf 828753598149492774) (lf 16712130793) (lf 16712130793))) (node (node (lf 270359) (lf 1134996726765027356) (lf 270359) (lf 270359)) (node (lf 1024029) (lf 9150666008041444212760) (lf 1024029) (lf 1024029)) (node (lf 1585337444088922204) (lf 1098953083654012936) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9445859000902036996286) (lf 7748542346939895201862) (lf 9445859000902036996286) (lf 9445859000902036996286)))))) (node (node (node (node (node (lf 155659) (lf 8658034801) (lf 120959567364166) (lf 155659)) (node (lf 516123) (lf 878301994572759086) (lf 516123) (lf 516123)) (node (lf 1581247) (lf 7527055294175667142684) (lf 1581247) (lf 1581247)) (node (lf 15101304993) (lf 7305658325498614562824) (lf 15101304993) (lf 15101304993))) (node (node (lf 684626317392527492) (lf 3359031) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7046750245) (lf 963872585778118714) (lf 7046750245) (lf 7046750245)) (node (lf 15638012041) (lf 7527172397661583638574) (lf 15638012041) (lf 15638012041)) (node (lf 136905372803301) (lf 7453367388276404027404) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1224996691971784712) (lf 3228003) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 92487031319405306755432466) (lf 1117015865977405536) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14698602707) (lf 7527136375461634375738) (lf 14698602707) (lf 14698602707)) (node (lf 16846332147) (lf 11408850980) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759285257) (lf 900827137522073616) (lf 31337759285257) (lf 31337759285257)) (node (lf 35737953558553) (lf 6715398552731947221016) (lf 35737953558553) (lf 35737953558553)) (node (lf 104575551798932480008470554) (lf 12818939916) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 141303956283577) (lf 108862791794726) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 127558113624156) (lf 7158066364012550996100)) (node (lf 1564815) (lf 1135002774548742190) (lf 1564815) (lf 1564815)) (node (lf 1663171) (lf 7084387479601361141788) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 828737105475076104) (lf 1925283) (lf 1925283))) (node (node (lf 13624369291) (lf 3293509) (lf 13624369291) (lf 13624369291)) (node (lf 102816082649227) (lf 963877535526600768) (lf 102816082649227) (lf 102816082649227)) (node (lf 8634004080183119200394) (lf 9297996781644673400884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 990868891083964428) (lf 16846250155) (lf 16846250155))) (node (node (lf 10134659219) (lf 3178869) (lf 10134659219) (lf 10134659219)) (node (lf 3557187605) (lf 8043465042451602014224) (lf 3557187605) (lf 3557187605)) (node (lf 1613973) (lf 7600977398250670227520) (lf 1613973) (lf 1613973)) (node (lf 13724936101522781798452) (lf 12348489764) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10268876937) (lf 810737553325326360) (lf 10268876937) (lf 10268876937)) (node (lf 101717107974297) (lf 7527091320773662916632) (lf 101717107974297) (lf 101717107974297)) (node (lf 68725987057755) (lf 12819152934) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599003) (lf 11409391658) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 882786900221427845) (lf 3522835) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15100813469) (lf 981891933230809140) (lf 15100813469) (lf 15100813469)) (node (lf 47833655336967) (lf 8855337961075482624028) (lf 47833655336967) (lf 47833655336967)) (node (lf 15638241477) (lf 9127690248) (lf 15638241477) (lf 15638241477))) (node (node (lf 112710479126669) (lf 3457357) (lf 112710479126669) (lf 112710479126669)) (node (lf 7315169293) (lf 1080973874818842696) (lf 7315169293) (lf 7315169293)) (node (lf 12249124504285601153036) (lf 8043699249423435006004) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449960527) (lf 7453250299084138692628) (lf 7449960527) (lf 7449960527))) (node (node (lf 10182836929063844724740) (lf 3359103) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 7527082309176361648144) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430036119) (lf 9298086864632337252424) (lf 14430036119) (lf 14430036119)) (node (lf 8121147495) (lf 990900775847247908) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537361547) (lf 1080971123154092056) (lf 10537361547) (lf 10537361547)) (node (lf 138001260109995) (lf 7896107267041817853976) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890977949) (lf 5460866824533992112136) (lf 123709890977949) (lf 123709890977949)) (node (lf 1153060609606975708) (lf 882806689282687032) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1122313) (lf 3490079) (lf 1122313) (lf 1122313)) (node (lf 3557072901) (lf 927841589735833654) (lf 3557072901) (lf 3557072901)) (node (lf 8486466157489704943750) (lf 9150566931048665137180) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 909804095509135372) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9731956875) (lf 3359067) (lf 9731956875) (lf 9731956875)) (node (lf 8781505959233624260750) (lf 1008919579315667022) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322848423038629232654) (lf 8855446060660679245876) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657386792662171752) (lf 127553281785876) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1237015) (lf 138551552344099) (lf 1237015) (lf 1237015)) (node (lf 135802102669491) (lf 8855337954478412857360) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843353) (lf 8855446073854818779212) (lf 1843353) (lf 1843353)) (node (lf 66528440393833) (lf 127550597431332) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 86322065875085) (lf 918823944650850332) (lf 86322065875085) (lf 86322065875085)) (node (lf 1024059) (lf 9298086838244058185752) (lf 1024059) (lf 1024059)) (node (lf 139103053652125) (lf 666607518889443336) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105583) (lf 111063828348996) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 1138821) (lf 8657969217) (lf 8560235114981610897478) (lf 1138821)) (node (lf 86441664369572614215221262) (lf 878307492130979886) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1581121) (lf 7084360458003596869660) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 9002758780282980319240) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900803498022609030) (lf 3522871) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3825508361) (lf 1008913531397734458) (lf 3825508361) (lf 3825508361)) (node (lf 58829174317131) (lf 7527091336166825705524) (lf 58829174317131) (lf 58829174317131)) (node (lf 1117024664621465828) (lf 108861046964236) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9731940489) (lf 3178857) (lf 9731940489) (lf 9731940489)) (node (lf 133603213615283) (lf 1135039058432458864) (lf 133603213615283) (lf 133603213615283)) (node (lf 1810643) (lf 9298023806540972556346) (lf 1810643) (lf 1810643)) (node (lf 16846315731) (lf 93465736462372) (lf 16846315731) (lf 16846315731))) (node (node (lf 10330428900450345598984) (lf 963877532305375248) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524279136281) (lf 9150368770466037219352) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139083) (lf 747678908379611156) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018089) (lf 127554489745446) (lf 17249018089) (lf 17249018089)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 134155988795496) (lf 4630585349)) (node (lf 2214830097) (lf 837768497676632116) (lf 2214830097) (lf 2214830097)) (node (lf 11953940561512800755778) (lf 8855274910680699322396) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 1876069) (lf 882780301003620360) (lf 1876069) (lf 1876069))) (node (node (lf 1140957195) (lf 3260743) (lf 1140957195) (lf 1140957195)) (node (lf 1053944579064422562) (lf 1008913531800387648) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132458688581) (lf 8855301945472603127860) (lf 51132458688581) (lf 51132458688581)) (node (lf 68726792478797) (lf 765693303332306964) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161207443) (lf 3252619) (lf 14161207443) (lf 14161207443)) (node (lf 64324987412501) (lf 9297843639466133225488) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443482261) (lf 8265105220901695832128) (lf 16443482261) (lf 16443482261)) (node (lf 16443662517) (lf 101162317971492) (lf 16443662517) (lf 16443662517))) (node (node (lf 12416458905) (lf 837759151089598488) (lf 12416458905) (lf 12416458905)) (node (lf 136901614297241) (lf 7527109335172172431384) (lf 136901614297241) (lf 136901614297241)) (node (lf 68725718605853) (lf 105015709368376) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846250203) (lf 101167015591986) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 4764852231) (lf 3326229) (lf 4764852231) (lf 4764852231)) (node (lf 12953329809) (lf 1080971125033140276) (lf 12953329809) (lf 12953329809)) (node (lf 98530627489893313900199942) (lf 7896125283639350624284) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274567) (lf 945830695786921992) (lf 7047274567) (lf 7047274567))) (node (node (lf 918813498284261508) (lf 3457359) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 25841409253391) (lf 1135017070347386952) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793849485) (lf 9298077846437966217268) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194343) (lf 97866467393556) (lf 16175194343) (lf 16175194343))) (node (node (lf 99516339626131) (lf 3506559) (lf 99516339626131) (lf 99516339626131)) (node (lf 101167217918100) (lf 8264952072126085890064) (lf 101167217918100) (lf 101167217918100)) (node (lf 1843415) (lf 8855419050058031251528) (lf 1843415) (lf 1843415)) (node (lf 7986667575) (lf 13556596772) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 783715955829489692) (lf 14698111123) (lf 14698111123)) (node (lf 1126004372998078634) (lf 9298059816646293913624) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 139103053766861) (lf 6789032397843495747592) (lf 139103053766861) (lf 139103053766861)) (node (lf 139105000128732) (lf 127555697705016) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 40133852209159) (lf 3522857) (lf 40133852209159) (lf 40133852209159)) (node (lf 3154436103) (lf 1008913531129298998) (lf 3154436103) (lf 3154436103)) (node (lf 57729259986953) (lf 9298167905236374257692) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121032807) (lf 1098955282677268492) (lf 8121032807) (lf 8121032807))) (node (node (lf 11745222795) (lf 3178845) (lf 11745222795) (lf 11745222795)) (node (lf 16174817425) (lf 981902379597906006) (lf 16174817425) (lf 16174817425)) (node (lf 999912930287337614) (lf 9298239976024551850036) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16175194345) (lf 9003001981259928535060) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838921751) (lf 783715955024183312) (lf 5838921751) (lf 5838921751)) (node (lf 100617327796375) (lf 8855355968876922372112) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950537) (lf 9298276019115222040654) (lf 16711950537) (lf 16711950537)) (node (lf 13872528070710259515448) (lf 8560054953404329705510) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 121506572181645) (lf 963877533110681628) (lf 121506572181645) (lf 121506572181645)) (node (lf 8389140533) (lf 9298122867041077215256) (lf 8389140533) (lf 8389140533)) (node (lf 778327) (lf 882780298319003656) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 127556503011396) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1138823) (lf 17249050849) (lf 127556905664586) (lf 1138823)) (node (lf 1564833) (lf 963877534318641198) (lf 1564833) (lf 1564833)) (node (lf 1153027620231119008) (lf 7896017197248293535772) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1876163) (lf 8560054936911655288840) (lf 1876163) (lf 1876163))) (node (node (lf 5033517067) (lf 3473729) (lf 5033517067) (lf 5033517067)) (node (lf 1333122668064718884) (lf 1116999922454822970) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 99740291233316286277107722) (lf 9297978767246163886132) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664621449416) (lf 8117477196528920117260) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 1204243) (lf 3375473) (lf 1204243) (lf 1204243)) (node (lf 8929061900174174208146) (lf 6420151563962208682000) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14832787653) (lf 9298077849736501100602) (lf 14832787653) (lf 14832787653)) (node (lf 2007157) (lf 11945787428) (lf 2007157) (lf 2007157))) (node (node (lf 10268893333) (lf 1080971122617221136) (lf 10268893333) (lf 10268893333)) (node (lf 3825639449) (lf 7527082313574408159256) (lf 3825639449) (lf 3825639449)) (node (lf 138003407790235) (lf 516132) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056315) (lf 9002812842170206535722) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630683653) (lf 3383707) (lf 1099005860212736104) (lf 4630683653)) (node (lf 4362346521) (lf 900827139937992756) (lf 4362346521) (lf 4362346521)) (node (lf 11953940561512599404548) (lf 7527136358968959959068) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7047258149) (lf 8117459179931387346952) (lf 7047258149) (lf 7047258149))) (node (node (lf 5167521805) (lf 3457353) (lf 5167521805) (lf 5167521805)) (node (lf 352293) (lf 1116999922857476160) (lf 352293) (lf 352293)) (node (lf 51132458688525) (lf 7896107282434980642868) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584194637) (lf 9932406804) (lf 7584194637) (lf 7584194637))) (node (node (lf 7748434236364146507923) (lf 3473785) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 7526974222785304559632) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426781003847) (lf 9150666030031676768320) (lf 65426781003847) (lf 65426781003847)) (node (lf 16712114357) (lf 13153894436) (lf 16712114357) (lf 16712114357))) (node (node (lf 3959660571) (lf 918823944382414872) (lf 3959660571) (lf 3959660571)) (node (lf 136902151184537) (lf 7379562404179991855128) (lf 136902151184537) (lf 136902151184537)) (node (lf 68725718491165) (lf 13556768842) (lf 68725718491165) (lf 68725718491165)) (node (lf 2072701) (lf 9002893911361545863218) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208302727) (lf 3473689) (lf 11208302727) (lf 11208302727)) (node (lf 303139) (lf 1135006073083625524) (lf 303139) (lf 303139)) (node (lf 118211393167559) (lf 9150503880653881835548) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577798375) (lf 1044909887589253128) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171471) (lf 3195219) (lf 1171471) (lf 1171471)) (node (lf 11142328850567594819598) (lf 981896882039767116) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 112713499443340) (lf 9298086853637220974644) (lf 112713499443340) (lf 112713499443340)) (node (lf 16040943791) (lf 107762072190996) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537345173) (lf 107212852977692) (lf 10537345173) (lf 10537345173)) (node (lf 134152566751380) (lf 9150404794865009737744) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101255881) (lf 9150593976835685220424) (lf 15101255881) (lf 15101255881)) (node (lf 16712130743) (lf 14764703780) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618171440365453450) (lf 819744752848519196) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362559541) (lf 8265060162915189489688) (lf 4362559541) (lf 4362559541)) (node (lf 16980386013) (lf 630578721870413832) (lf 16980386013) (lf 16980386013)) (node (lf 1056879) (lf 8560280143281303289912) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4899086345) (lf 3359023) (lf 4899086345) (lf 4899086345)) (node (lf 127005338427527) (lf 1135007172595253302) (lf 127005338427527) (lf 127005338427527)) (node (lf 13490512069) (lf 6715425586424339398702) (lf 13490512069) (lf 13490512069)) (node (lf 8121032805) (lf 93467883945996) (lf 8121032805) (lf 8121032805))) (node (node (lf 13892968591) (lf 3375457) (lf 13892968591) (lf 13892968591)) (node (lf 131954281660560) (lf 1135024766928781398) (lf 131954281660560) (lf 131954281660560)) (node (lf 1728595) (lf 9150449851752004452406) (lf 1728595) (lf 1728595)) (node (lf 8255348851) (lf 828753594659684388) (lf 8255348851) (lf 8255348851))) (node (node (lf 14429659287) (lf 810727102260609040) (lf 14429659287) (lf 14429659287)) (node (lf 9076653869361651925142) (lf 9298167898639304491024) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867253129368) (lf 9150666047623862812768) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 136905775554793) (lf 101166210285606) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 990879889489084556) (lf 1080971123422527516) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 434205) (lf 8855446045267516456984) (lf 434205) (lf 434205)) (node (lf 1827031) (lf 990866690986508296) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 990899677409542212) (lf 2023615) (lf 2023615))))) (node (node (node (node (lf 1204363) (lf 17248952545) (lf 1044946171472969802) (lf 1204363)) (node (lf 1564827) (lf 1080959579020197934) (lf 1564827) (lf 1564827)) (node (lf 614467) (lf 9150395794262824747036) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 7231952413996934955016) (lf 1892547) (lf 1892547))) (node (node (lf 13624254603) (lf 3178821) (lf 13624254603) (lf 13624254603)) (node (lf 3959808043) (lf 918839888039215168) (lf 3959808043) (lf 3959808043)) (node (lf 129207314784459) (lf 8043618184630142189620) (lf 129207314784459) (lf 129207314784459)) (node (lf 7181262891) (lf 127552744914956) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 31339638579237) (lf 7084234350616960499728) (lf 31339638579237) (lf 31339638579237)) (node (lf 1810629) (lf 9298276008120105762874) (lf 1810629) (lf 1810629)) (node (lf 68727597867061) (lf 1098976173398310948) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88520954912905) (lf 734172511369134104) (lf 88520954912905) (lf 88520954912905)) (node (lf 8120705081) (lf 8855247886883911794712) (lf 8120705081) (lf 8120705081)) (node (lf 9224371956933029609626) (lf 115461539381284) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255266907) (lf 882798992701292586) (lf 8255266907) (lf 8255266907)))) (node (node (node (lf 13221568645) (lf 3440913) (lf 13221568645) (lf 13221568645)) (node (lf 6510092321) (lf 927848737702264884) (lf 6510092321) (lf 6510092321)) (node (lf 8412634141899923931268) (lf 9298023790048298139676) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 909801898767892488) (lf 7852564549) (lf 7852564549))) (node (node (lf 112709673787531) (lf 3260747) (lf 112709673787531) (lf 112709673787531)) (node (lf 892971) (lf 927851487487967304) (lf 892971) (lf 892971)) (node (lf 59928551661581) (lf 9150485879449511854132) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211051) (lf 81371108507668) (lf 7584211051) (lf 7584211051))) (node (node (lf 29139004497941) (lf 3219847) (lf 29139004497941) (lf 29139004497941)) (node (lf 7852171301) (lf 6641611572038928285712) (lf 7852171301) (lf 7852171301)) (node (lf 12618104422856248573974) (lf 8855355999663247949896) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443547829) (lf 1098986069003108388) (lf 16443547829) (lf 16443547829))) (node (node (lf 6107127819) (lf 963859940656201752) (lf 6107127819) (lf 6107127819)) (node (lf 1116998273120780440) (lf 8855301930079440338968) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 105181121531399715726917660) (lf 15570108511) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8389566557) (lf 9003001997752602951730) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 11208417415) (lf 3375389) (lf 11208417415) (lf 11208417415)) (node (lf 1368227) (lf 878304194132918326) (lf 1368227) (lf 1368227)) (node (lf 8486466157489772093634) (lf 9298086840443081441308) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911015) (lf 666609717912698892) (lf 16040911015) (lf 16040911015))) (node (node (lf 5301739535) (lf 3359063) (lf 5301739535) (lf 5301739535)) (node (lf 11745419407) (lf 1117004870861127756) (lf 11745419407) (lf 11745419407)) (node (lf 61028197556295) (lf 9298122882434240004148) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 7748524305053594992660) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537312389) (lf 112163272884259) (lf 10537312389) (lf 10537312389)) (node (lf 93696104730989123407855638) (lf 7527136352371890192400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430052505) (lf 9298276015816687157320) (lf 14430052505) (lf 14430052505)) (node (lf 16577781943) (lf 990907372917112868) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 864780749122306076) (lf 51129237020685) (lf 51129237020685)) (node (lf 483381) (lf 8043708241229526974488) (lf 483381) (lf 483381)) (node (lf 139103322218653) (lf 7453151213295266594824) (lf 139103322218653) (lf 139103322218653)) (node (lf 974911) (lf 1098979471933669432) (lf 974911) (lf 974911)))) (node (node (node (lf 110510650499207) (lf 3522863) (lf 110510650499207) (lf 110510650499207)) (node (lf 1035927981061849222) (lf 900827140340645946) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147913) (lf 9150395804158429397038) (lf 128106595147913) (lf 128106595147913)) (node (lf 8121032777) (lf 7231952416195958210572) (lf 8121032777) (lf 8121032777))) (node (node (lf 10035172900632860393480) (lf 3490145) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 30240126951443) (lf 1117012567442522202) (lf 30240126951443) (lf 30240126951443)) (node (lf 12470512453668972421186) (lf 9298059833138968330294) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255332435) (lf 801734195516096548) (lf 8255332435) (lf 8255332435))) (node (node (lf 14429642887) (lf 837759150552727568) (lf 14429642887) (lf 14429642887)) (node (lf 3825655861) (lf 7600761203478323494936) (lf 3825655861) (lf 3825655861)) (node (lf 67626072694859) (lf 747672311309844488) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905775456441) (lf 7305793449980110340134) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270351) (lf 1135014318951071772) (lf 270351) (lf 270351)) (node (lf 532543) (lf 9298239960631389061144) (lf 532543) (lf 532543)) (node (lf 1585320401457348640) (lf 6272640657369000624136) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105473) (lf 8117477228414757322822) (lf 2105473) (lf 2105473)))))))
set_option maxRecDepth 524288 in
private def p31063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x98c188431584c60c52286c4290a1909e612f827888cb1094232454d8bee15321b9c40b06e50dde20583768633098c18c431384c60c4a18bc263062d0ad613082b488cf10942334463884a118a22fc42508bd11862128460894f109c25344a9884e12a220bc407082d16862fa85a08b3b17d42ce459b8bea166a2cfc5f50b3d40fe213903e8c1317cc3045115884a44fa745c2611d1518ae315911483f7098c0fd508588164212833c25f20cd45660c6915791f6215649a8854a2ab00dc21a5153829245468768434a29f047c67b514d8c3a1d02436c93510d9239648088e4911324d4444514b8bc633328a4c1c903e1451e3929145886a229c495514385b602841585141909a24aa89fc0630cca119a89ec0f301de009a21ac41b086944ee30f801d04f944e62f588110c0144de3d385d30f9544d60e980e7045144ce12481b2a2631ea41e750c5816643140f246058bd61812897c65b0d2544b636786cd0c5944ae205817506e544a647d8933926a24ca893c3a3071a0e7c5d2512587460e7c4d94dc7a24a07840f18dc6a24b378c0ee8dd2a247196c347512180ae00f4043511f9102227a88ec7e50fda1f1a67bc41b006e051c8768434975b33dc5d6511b939201cc4cc5119956e0e744e440918082024288bcbf900e62dd288ac61f003a09fa1e8c40907a1444e108821b036521ce448887299ef0e741c58cf6975b2eb41c28bc0a2134424120821b03e9444600a801d010d443e00c8086a21b1f9c3e6510b8cc6197c3fe430584ba0c12884c2410365441e3d483d0a14b205485251059032105a881c03d034e0232880c37902ea05f404650ff84be196c13d5053880e092c20b4877a0a621da87ec0dd05ad43ee12185e71d2d0f4e20483d2a1f310243d483d29d2f07240fb4e8b8d5202a415946db8db61b5c3164e879d0e3a5c74584b11d4d3a5e7438e97095e3a3287bc4710c6a10d274bc4b51d0f3a6474b84bb1d0d43d625b84b31fed43ce01984378c7610da453c8f5114d213647a884ca1e31bc437787fca1df098c0b9812d04fe187418a50ed9152213e448884ea1d7186c30e87b4a1d3184c30a87b4906f199441b50e78fe61fbc13b82e6a1cb101c4118253082d438e4118608a1c320643e650df8d8a101406e82d4a1bb1b1435a86e88c0717ac4068602a1b7035440987fc8f231dfc3c887fc910324f444050d98d6a1adc6b550d781da0452450c8a11fe218fc81848a18c7218ec7f94839826a14321afc40306bd01ee017843300f620e445050ad87fe42b286ac02f0865434e0e581c7094943464a48876844f085c1138114a19f17ac30181e511f221864a18860a1571d2c85547a3a0a6232206ac7a50f4618b2068c0d1001e035213ec25f04f9433604f84a6906f097c41b4e89a19a3fc47448fe6a19b433425984b11d41433680c84bf1d29432e1428f5aa19338ac72384b11c71431e322878b0d1d43161028104a1871e9c2e987cca18306e42c54e89897212c474450bf8d8a1baa85ec6c504da0b5a278c5f901ee13c285dc09f095142e63d5850b0b3942de85b8ff1097a3a8285bc4bb09823a2285ace9d205212fc7f650b38bd608fc85686032163226447fc90111fd42be2018385215b08fc20850ab880609b436282d704120d82854c041024e009a853c4090f62429636687fca14717d420487b30ff94286022843ea13f1ccc3e541fb8e2604d418a41f983f208440fd509d865e04740a4509b873a0e2c67a493f814a188430f861b056a07340134839927e20e284cc7a90ff9425e40a87c6a12b237c4a48850a12720a444f442f883610ba848c7bb0e4d423e01d810f019d423620d8436a117032c0f381eb045142264518913925e244a843c6e105e9420e3de872690e3420c438482d905a24a439350858ec206041bb48bb9176420e49e889e8327067c0c98228a10318fc01b8436a0ff1c443d98316a0fb047c0a4507b8466083c3008863129223da83cc4210df2047c282484b922a212a3c1c7770f061ff283bc043087d41d60b68749031e41ce3b9907190b2240449c506f890e023a836c40302d61d2c1b0906b8ee6221c4a48930a0d31e9c2ce4091813a032a047c091001a023a3c7c77d0f1e1ff2832c42720c9419e32d836900be09fa832c6a90152129a82ec00300024172831c09d05b20ac2094c165003e049c08880ca824f04a4093822889e31b7427850618bf21b7427a505f857e3c2a3e8c2bf1e0d1f3e3e787e30fa1417637d8304a0b705d41d381b2a0b317e427848b191ea22c282bc2d905e941563f086eb128e414e4a48916915724f445d4829905222aa463c91f118d414634e869b1e09236e0bb8228918320b446d48ad8c9e1142415c82b115920c641888c0a09f0424826c8fd1083247c420417b82f605fc013417982fa05e4013417182e605c4013504b8f4e072c2ce504981ba041a823c6b9016e131a41bc06304fd20d6362880d0bda037411e860311ee23f441b883511ce210448e858b020a12e43745045868e04ac18a504387220e641bf8cf6a083084c10d81f6a07f071c0e584a88fd31fa43f38425084e13d281dc215043a07da7d9cfdb067e3caa18ed03b063a0cc478b4f1f9f660cd418e83311e3d3ece7d98329067e3c4a7d9cf31064a3eca81ec393072a272281dcfaf064a3c9a81cc05b00be08a2218c41b0861) (ReplayFast.packedGroup 6 0x48b638687fca4571b2c16a52298d6e180c87988f911fa21d448e82cb05261b9a913c2451d2d489635382b4a447168c2d39101a20207da910c0dd0d8a438a90fc22f080e0bac63f80dd020a20f442090d111fa42d43008cf10fae0b544a0829d053e09b46528c950f5243e41e78211044244141b387fca43b0eac64a521b916a11d290cc0dd0209485e4028600a42b23f448e884111ee434406e86c5217e25041468106a427168c2d487cd0f4e338a908c29d21bd483e40f860891b717dc46d520d8872134a905c8b711f94826470853ea2f7205c8bd520780ea041a902c23d00ea480e3029157031d47ee05991faa403205c2ed9186a3ff087483451fd90aa20fa8c0c075230147ee06e829f020a437c8fcd0d1107947de11181b2a3eb1e84246858aa2f345e40c751f382f20de28f8c0e509d547be3d985a0a3db1d3c0b7853ea3d705d41bb51918d8646428f4c48b09b1479e02080cca3cb466c08251e383aa167a8f0c2c71ced477e2f191a0a3bb10e426b51db82ea0de28ecc65b23af015c13e5185903e46128eac2532305474e36986f2a3a3196c13e51cf8362023a8e6c16d031d472e2ec8608a393072c2cf51c78d8613a28e2c077020d470e3328464a3831ad437351bf843a04528dec7990b1546ee1498e46a37345fc08251b78d8633528b4c5db22d146d667191b119aa46ce24d84f0a36308f436191afa2fa1ba28d6c2470bba18228d5c2512353175430451a7893646960ea87b30b3d1bb685989448dcf1bb43eb86e6a34708cc30051a1887213728cfc6bd05a9467614f82d4a337210c44c51999132465e47f8604a2f7177c8bd5195904e21240a3519388f61bca8c8c0df09d1463e4208106a31b1914349518b923a1baa8c4c09f01a5461e1288608a30b09448c1c5d70c114606084917f908223f4302517da2d618128bdc2470c1145e642c8898a2ef12342218ffaa2eb110c23a5173a1ea022a8b8c0d7020d45be36186eaa2db18048b5c8ff124145a61298608a2cf232441e51658cfa42fa8b1c6cb05ad45864278864a2bf041c8aed0dd0dd5456e46088a4a28f1e642c451438dc20be289ad04d020d449e44c88ff227144964538862a233241447b51018396338a87ec83311ed43de03980b30211413e11e80b7209e180287ac05300aa08a2417c82f10c543ce8278602a1df083c48450e3820a1ba486ec8451245435636884f2a19f00ec06590c5802e021a860c63f228d42de36886f2a16b20142da8600a16723fc30050af826a1c4c18b4129808204a2855c22f2189422e020908aa0f717ac83d48358b4a20d2852c40b2201427e11990ce80f7106c03d509d871a42aa848c80321b941b631c9090a0c70ffc8594bad871e41b24a8d0b72169253e2fa9134929b12e487a494b897e43ca4a4c02f21ed251e3d290a49287449488c4941880a43f249ed127175924d62f990e2925f05d48774437883610da494c41b21a924962f690c0915b1074456491f902242ba480c037213923d6409909e91db0984831441187fe104216ac40505a90a9612d82a48933107c24c489d84764122226c41d0899114e20e845286c3100c1b042d7880a0b5a168c40505a10d76201835c85a71014169430784ba0c1a219c41b0865140e2108502889f10742274451883a114222ac41d08a913fe21084fe8a03108428045878bda161a2c5c5ed0b1513a62f884e88b0b17b42c2485d913a2172092c89d0249226e44e889a911f2274447487f913a21fa437c89d10dd216e44e885a908b2274422420f9202083a468c90111a122e648088ec908724044214891920222e242cc90110b1070e44881c280172244005483b912220ea441c891110520be47a882e923b247c48e48cf923e233a45bc91f116d21ee48f887a8e0724d438148e1926a238245ac935116924564a1894091d3250c47448c592862312442c943110921d64a18874920b25244824833929220ca473c94911cd237e4a488de9193252446448879292221a486c915125123ce48a88f291e324bc47848bd925e22f2433c93d10cd209e49e882691ab24f446a47e1929a1f82485c9510fc124264a787e0920f252c3f04905928e1f82381c9250e05183e484860e90d3241c3074867920a183a432c90d0c1d218e485860e841f219c107485d90d2083a423c865041d20ce431820e838721740e14125908e0492005c833001520be417800a904f209c00545898bda162229ec5ef0a7915062f785408a7717bc29d453f8bde14fa273c5f109cd13962f884e489d717c42754497883e125a282c4210a0918062f586008bfb17ac2fe45ff8bd617fa89fc261228544e611f9138a263102489850698bea41a2882c407220944363f7910ca20f102488350fb818e43ea873c3b120a5180e11e8602a15b204485640f381e6439a869c42721a520e63898838a177109c85d50818836420283fc26320fd433621390cca143108c8505077884641da85cc5f52171412e2e9904a85cf103417344f58bf213d2156c26105590ac613082b0855f0984157443f884610fa2ccc5f50b3112ae21384aa894b109c25244a3884e128a822c263208913be2fc84ee89db17e427644f38bf213ca1bac40b06e90de6205837886f7102c1bd43d588120f521e7c409079d0f3620483cc84ff097c13f427b84be09ea140c25f05010ace13082b28623)) (q (ReplayFast.packedGroup 6 0x39dc63fccf1210e2e860c882a90486294c528840705de0ba46768c7f0d8a2e8406380bd0186042c66686b71b1645ec8828ce9243e20343748921122e23fc8688e7721f6169467185f5039608a287dc6011eae07fc15b82d49cef17941544d8b83220bbc67682a91742031c66686b7021e0ba463f86c519e242447238f5b122e0adc14290d105a52e860c882ef19da0ba463f86c5080a0aa41218d8b22f64414674880d1cee333488086b70dd2248447f860103fe08e492a921d174139de63f81910552090c2f390fb03ee32940e38e769b1706441778ced19e21ad466ecea105863d6a60fc5d91d2d14ee0ea83d0855314ec6668c1f055206441f88cb1049e20641778ced19ba460c6744cdd832208cc9274cbf84a22d4e40b91828a770aa460f83f107ca32c465288190f5217843e6451d85620ab435491e285530aa460f42d181ae20ca154c3fd19e1064628e8d8b196206440e4821987b232920c8cd8b19620aa41688191247233b20c8d143199a46d428e82d122f633a46c58cb110220aa40c880ad16a608f435b91b707b232943d483d3053a027416e80cf008207d410c82411742460465f92292362169466a8ce309e6412c220845709ee33740b686050a76472e47088faa287362c658851d05a20f6465287a9246a33b46c59142a36b0b446c58cb1055248e417b4d8b85520644056851d05a245ec6748b53048a20648da82eb19da362c8e58b530a3a0b448bd8ce9032202b415491b505d633b4406823d14a6294406480c1244608740e281c9004e48ec86e8cbf2362335436e845b09e548ee15f82c521c2484c783522394a2294c28e824505a244148da81910192030490f917b19d20bac676880d080e0aa40568b53047a07d491191b71b8608a2911c2bf058a367478382db2115487e0b881790779484e3d282b29b1720346c591d5858a3d5a8dac2d11032147412282a9032202b48bd8ce916a631fc92091b5239733348dcc5a519c617d491d51b5832231fc15482d10a3a030487087a50f520ac46528835853e3c1c1628fa6855306440568b530a3a0b448bd8ce9047a168c2f381e90ba60aa49208ccd19c632c463f82eb19da20d465292290f52452a0c8c2d1032232c415483d9194a1ea417c88150f990aa628e82d122f633a44088b53047a168c2f385d30c0233341ec88fd016e3294420924103921ea41e9810518fe0aa415380df095213c466a41918a3a09148da8e9703ee32940e3819119da0bac63f8e77a3960a7c1568e7683231474168917b19d220348da82d10a3a091488291b922f633a40c88b52a397329463f82ad053e0b0c78351b99d3a0b0c7ab51b596a61474168917b19d2168c2f38ccd016e490463f82eb19da1adc750514b853a0f4a168ccf105a2421e1f98cb085a3147412282d119d2208c8e54c959c8a37d41438e0885a30b440568cf116a608f44028c9519da0bac63f80dd23713256678880516a60b4405686b5247e31fc64a8d8b0b62169c8da8ccc9b1708f430090f31eae362c47e4c9596a608f467886b5015a48fc63f85a324c2333491482b71eb50b4628e824519e22d4c1688ce9104618242ee8ccd016e1ae475042d18a3a09145a9823d100a488c30088f711fa4344420908719da2084175841718fe0374920810700e62e841d58c9504da0af41685087900a2d4c11e851d048a488c30088fd123a23e446286b5247e1ba463f86c319aa0f9c2788ca509163a5c823914a8a3b307c28e9086a2d33a2c269451da4d633c428e8ced102a4754068916924d633c48ea80d124261fbc2f090e0a3ab2d4c60f822f0166147467682eb18fe0374082883d21a249ac678881524de4754909d26b19e21474676881516a6307c0599213243d49be35e82d5057e3a8228ecc1f0a3a421e1f88cb08a3b49ac67888190a3a03448439169a2d233a2936c5db0c11421e28e908701a249ac678881916a6307c1179261242602cc117860321e63d5c47e82c51b170a4c48e86e68a3b49ac678881923aa49ac6788c1f16a602cc1f28ca50f5220646c58e9d0f9616a40f08ce31cba075428e90689b172d4c60f908724d633c405983e5194a1ea46c58819080e08bc2d1860321e623f4039807710822e8465f81050496035c06f841719aa0eac36e84f30ffa115c22c87c90e0a1d8a935c3fd183d49661478f56906b180c47b88e70f4207048fa88350b16335492c8c7ea4d323a447c5267848e207c8e55265848e17749075263846a01cc0835261815a2d4c2d184cf0c0613c447e8cd51082497e06f8104a4bb178426e51d5a3aa33a292dc6c301be438a92cc48b09e1495e46f88f70c091c363868762a4ab1b1485e887790ee1ba2929c17903f549460e281c7004d44062d185a52201493e40685b30c0223f448e82e918fe1b1435b86e8a49b05ac0c7524b839607da86ec67d00ee1b9c86e8108a49323a44655247922e1ba2922c67d00ee457a921d1fd020d490611e80dd020a20f442090d111fa18043eb880505aa33c414e829f194a43e60e490f8a2af07140a881f483230df42d1823d03f204e40ab8ba100e618148ab8190917722ec21a523f901a08f490a8604a47b1f943f687cca477072c8259137a26e14740fa51b781ae03dc8db90e2a47320541ec8ca5246f1ea43e65235902a1f342f383f319e148ce3ac87fca4631234917c6cb09d1) (ReplayFast.packedGroup 6 0x4d3e01d808ca69b0274158534b821e021a879c23d21e51c8e3dd8722a693007c0b25127847e2044893841089fb209c27e8866a68f31242d48d56889713ec2258826a68b037c8dc44b78af6107c25b88bf1062230443180090a094d0e0958316a68345ac37452f38af64bca99fc70902560d2c18b510f8022443a99ec76b267724cc483533980a2194c22851418df2450483e5337891215da99ac239266720243009331a2521dca997c16d047220148ac8600a65b0e8c83a532b8096209a416c82d11494ca66648c130b52331a97ec6230a1914e697e88a88a6f02a435484aa89c31c2418b44df8a7214dc27084df21dd4c9e00b80caa64b03840718826a6470dec1de4147828e45068a08726a457039491553218e7a1f1a98fc8390a654c76119918b0c01050e8768142a633203c361823b112f225c208530b901a180c8c5d16b0dd5225e8c58896907310a441c51c380b211828dfc74902da202c1d08411112a21544708933031e14fc2378772a0bb1ecc0ea83d2914f18fc493892b1102229c82e8434a133018c8e1443d902a4262022c211237d00a601f804500524c746ec4029807e37d41638029263210f401f800f2616147c7294da785b209f225bc095096e369a98ec2c71bcd4c6e15c8e18a63300fc72c803f058e37f298bc65908c54c5631182b2a6271fd437953118f4e1662987c2b1261b186c13e530b86861be408f81df20fa212446a85050af215ec15c8e3f1c324c2635484a8a60f06bc0ce8228a60b072c2d053038c9e11bc0268450a6030d0484181dd1256213483e52ff8f521f2297ec84f028d4bee39d87c8a5f31d8493a52f7860e24041f48726a5eb043c23e8088a5e7048c3808504a5e34b3448452ef913624ea976c40b080e0ee22c6c4cf0b19220e183888310c94bae11b8410a5d3202c3b7893b11361042973c80b08214b962bd85049b0336046cc52e383b2034a6c0cd8125b14b86008801f019d4b7e00b80ce9b1b004400f80d29b0336041628d8c9b034aec6c28285021e3602841c6f921054abe29f844109e5369e2bd84969b0b1fec3f58da7255d36066c082bb1b094b76287859e916322c443152db913e10d2457c82d115d4b66206840705e14b5e838818ca5ab188c3a046af8d5e219a969c4090816103413c80190632187413d52d188121034967c6a901520ad26d3d2c91b4d465e8cb888ca59b17c4072820ea5971fcc10f85110a3e1672964c40b081a43fa226c64f089916362c690baa58f0164232469f812e1a7c24b52c589021a52957c40d080e4aba09ac1350e260c62961c485258300fc21f52bf8c8e120483b52bd8d8a0b4c43f890aa577102420692b68e4b051c8a08724a5731c2418952b7813a0ab295ac04d08a54ace2928794a563196423252af8de60bca956d04d25094aae2b683b8a5531b1437452a788021e6c482522d8e2248b2952ced51fa60d0c79352a3903e461a950c7490ed548be072922ea53f230430749458f86251494ec8ff0bf91bb637687c2a537028c04c84d6a30308f406f91810c094a66063824303ed4a5e3a4816d101208e40c6885110b2237c49c853f0ee6110494ac66909114a4e0ea87b30b394a4607380e9004d4a3e0e381c5251b020403e8026a4db205c936519ba336104249ac25312694a2e3af837aa51320142d38600a50f16942469014a4bf08f492f5285847a1812941c74f02de0d82940c16d0e9214f293fc2fb24fb1c5c1ab47e1923a1f8293dc179004e0c2c1bb50a9813a0984854526f871e49ba93cc38f02d643663a583609acf43646bc86b91acd49de33d8baca2df19ec8b7527583021532939c239031d49c63a4876ea4df05ac92a4fe99d0e25347f484bf203949ae099812f0451498633e847498d316c42d985a518d1496e35b8bfea4b305840f852559012480e11c9202a4a70ec40d9524f8812072411452478b8e1822920c1c907a548ee0e5849f0b3d48e62f180c9087a137291ac07524990aa615886d5055148a636e80f709e543ee0b790faa4470c6c8a18f1ea43f0724883451da10e075428e83d2a43b087489f83d28d2f241492346958d2a184434b5209a09a04128fec80d047a496a8f1c14d02b2009a8dcc23d22ff45fc08351b78076032a87ec5eb02da43f430251b580ea063a8d8c8591119460e01e8088a30313a48bcc8cf11f9450e0958310a26b10a4213859aa20307240fa50fb8e9e0d7a843c4a103a6167a831ccf1031d40ee401822f0d6a02cc8714e77a41223326ded1fd0311362e0e7822899e321544234ced8082032a674c0732269338e10e859e99ab20ec4544cb183f240ec0fb8cb102293336123920e996300f403f9250994b45e42084c7f807a43d40134ba1a1ea021a529c85514a3225420842a98d52416210cc43909a906461298823235105ce0c882a904862e846588219018e043c6668c7f22f633a40b98ced102a33c48dc88111c8649648314173855231fc8bd8ce9032208640638ccd0216030c05e8ba11962090c5298a5119aa0f6465284090392441c0fa812b004e05cc2d28ce30bea412c929822882e720446de9063045205cc0bc893c99ab06441548219018e333435b8ba1196231fc8bd8ce9102208fc08580ad0b46174c3008ce311f223f4462891d098e1ba4245848d0d7a416466a4219974232c41548191048633c474b821899e3))) (q (q (ReplayFast.packedGroup 6 0x4e1aa33c23528cd51ee00a802301a5142e28593a2a7bf05bc9ef471384c610a4389862c9e9307a406947d5861a0dda3bacf4908da3cea3b8c7750faa1dc2800ce31200211c47f05477900a51daa3cc0f9045151de2d885fca8eb02841585249a3ea492491853a182d64e8284ad09524e513ae072816f08861d3c27545078a0e15da7c2d3931f0951ce4029202a8e33f3c7e4846b1f8951be288854ca8db08b483a45078a0e4be2a35c5e70f9951a62e991c8a8cf01d4a295465a5ae1dbaa31c8090c0951862378e9ea8bf0c24842545d9f4a11c47ce545b83020deaa2cc25324d9515e2d99439816a3a727b4c16f0a793b461d687949cef3b44a1c8e771ed151567798f5d1d6e0cbc78b4e678cf2399a73bc32f06863c6a275ce7709d53f067e08f58a71f090c9c7545382da5124a28d095031d513e3b492549d27201c33c86e31d2645d2838c16b071e41c479c544d827214ca732c8071cc93f067e08f36a89705ac901544982da5102a23c309220d511610d837aa88705ac9d55441888650fe3a4853ea32f08e48cb543d901a1812a1dc80d0bf950e67688ebc8b3f17142cf543791120d82a1ac20909d5465e8cb92789e6711c42378f32a86737d479b84711eb150c601c908ca837506c723542f824e060aa16c3c5045150ae3a5838f0ee533c6678818ca8532044901473f8e7e10ec3245423911a05aca115427826208a2838d071031d4dde40692029fb71f043de8fda8ca7186430b937688ab194c22a54259012063c838876ea84721640c7542183020de2a0fc01901113a4e44889209d1b3aa4746846b1d255076723902d08de402aa0dcff108da402a835d06b250550667e28e2308da3f22a0bcf9d1f4211b47095415910e0d829fac79327e9504e3c98694a5f71fbc3f392faa8231d9434a4d038aee143c2a64cfb9a4233ec1c38bca96af2d5c6818b1907062c6a681c38f07362d025abcb5702e60e045964bab975605cc649838f173d2eae681839b07062eaa681cd0307022ff2a07c3a3177d50361db808ea8170cbc7574f5389a6033a259cf3d1cda12cc7a9540990124f3aa03c6b50d6e350aa02cf351ea63cf42578f62a807018c13e54018f1a0f029f5c05f27d541ce3a5907324694fa66fa93e91e6d4ffe9778772a7af1fbc3f393d6a7fb01842a38464a7f71adc05c848d1d314fe615893f7801e005c04653f58f1a19229f9c05700aa0dea9f8c809264f08e43024f23801a4c9a790cf211e4637b29f7c4b112514fb63cc8904a7d70da413f53c191124a0a90dc00f2781233690d88cca7d311b47a153e7888645d429f88df11653c8e2368f22a417482c3024e67900e399a992d325124d4f9611f93cea7c708cc9e75159a2b218129f0c74f27bf110c29f53dd82560c529edc12702c94f662f085e501a14f5e2eb87c6a2331e8488c53d5a4d614329e9c5ab091a40729e8c15b06b14f3e99886049e731d2c3b94f35a79e3ce425a8f34a79f12c425d8f50a79b0d1c0f853cb88fe016498b53c9a25218129e3c4cf21994cee99d87729ccf1d2c732c6e30ee612fe499891a897312fc79a84b91cc912fe25f84b11ccd4f1679b84bf1cd14f0e04e80cea783005c04453bf848607c29dec16d24054eee02c8462a77309f49dbc01705614ed605282b0a1fb08e487e50f7845e43da391c6390e45420e1a09082a60318e49805235846a48d228ec7b30a39270611989c0a70b08f49c253b3821e46da9b6c63526d910f6204843ca59b101496652538496494a918c0e5246147d60e091f4a17b101485e4bad90122eb293ac6432765491e3b09274a477091c92350b58ba248ea4a5c2332169106e20d894a9293106c4a450e781da4352825c81921cd17d62fa904aa76700e421953b18c9e19447c35189808613348c44cb1848632c2881c05908fa440a9d7c6450f12121c89753ad8caa195c3fe4da78cb6369a961c64725854e962e693a4a7571d2c1af53a98b8e33329d3c60122f213aa9d2c5072747072c2ce53a180f20e2c939539f8fea1fbc38a912ca73b12ac269539b8c3e185c34653998436084c0f953978d4212aa9cac65d08c5402602e82289fc7090c07482289c5338a47f1900908de3fba7f1d3951c5538a67f193951c513f8e8048fe29f8311ac7a14fbd9ba2391c1638df49de73bcc19583431f793bce775832d1d9d3b467798fc106863b42779c32d06563bca804c47108da40229cace4508d638ca9c9c47108da3e229c8d22d062d4e3e2fc80ed04514e3611b818ca4eb144c93a49c18b5218024dfc9bf138218b2979c4af0af64bcc2e0938b91e223629c4c3d707b6306a9c3c6d50c594e1606e92090c054e0e35a88030dd14e06053859109514a3604e82b29b171f9c3f787c6929f09244a7928d0bea362a9bfc5a50c054df612180c721ad4dee1228416a6f31b0c985537782e206ca9bac23d25114dce4049270a6e3226c856536f806a0d0c8a0448f883a20a4433848f2605495e404823924ae4a029b6c46b22a94dae2d38bdca5cb047c972536991aa140a9b3c349062933de08e832b19ed4d963848740a6c7237c498536180764d829aac03b26a94d8602b934aa6bf00ec02b810f011615ac04344b78d3612da9aec01f0022032a9adc439019d4d461a09350a6b30d8c1dd53578076043c045535580ae043c9a9c1b1010d4d460f087bf2281) (ReplayFast.packedGroup 6 0x21f6343868301a9052e0ba83c0828b48ac91788d110f900060a5800102894c76406931c8dc7123436188030d6616ac3cc86e3124222e4468858b299f081427453c9a792533aa8fc67d0dcd4dbe0b8894e8c8319049b750838c72420a980c031260151a6321951e91172024445459f8f4e167a3eac75b0fa9510e1c794428a771ecc29d51f18d9647c2285c7ab0a1550863d39468a8071d84a1052bd8cca500a85ac7af216913f621084fc89bf17c426f448f8c9e123a225c41d0895220e12e888299fb101495e4cf399fa0e341cf8cf299fb33f41c28d22aa8319ec33f8d551a9e16a46235011a02255046955011873e0e8c5dc4f779f9e3ddc1438f268db71b7421386db202155264048600aa8f1aec844842eaa8b072c94c55439d063e6415c8f269faf3e3c1418f589ef33de47eb82871e5555061ce8bda9d434784750553f853221b444a46db80421b6aa9ec2871d3d54ee02c9394914f18fc453553980ae546aa9bc5b911e2228aa9ac0a70b2a075aa36c67b28d9398673082bd1de939e616182b71ce20a1c73c55078a460d5a8a2cf371f060a1c7f747298c7e00dc8a28728914f229c3935005a04640142378e40a8770e7c5fc5341901a4d04a1d465f8cbe09ea8b6c80d22da1ba28f0d50705764782a83d5071cd137561618e7a9b9737541458dca9c1b54d472b828b1c1954d614a82891f2954cea9a8f2f2a6637eaa9ad5352a660a0c70655359c4e0a147be5533851e0a2477e4e859d0a3cba7cdc7350f913a1674282b91f355426a999508a1973e448658e46aa670b041638deaaa4f549c7ca8f67050a395aa93d5271bf60a1c70655278526549aa98c079031d46fe11b91be9ce30b0c15b8e709b9b0adc6e64e6b9cd60a1473a552f849e4412028c051105d54b66e582871ba954ae735828d1cc154a60b89132aa47548c1df55279dfa0a347b3552586b2548e1b18356aa435444a8a8df91bd20a2c6f65515aa2a0a441418e0aaa2b54547124f7b85260a147bd551f8c7618d47b3551d8c6e18f43218ff8aa37197c13e55199eb612c47a755178cbe0b8413e5515850e380a860c02f21813db67be82bb1ed9544e37c8726a5f709ec074472d8fde1f9c3e492fb0e5a44b2a87ce092a1d52763f7949caa23544414a82891f1d54467e7828d1eed3826a888e091be95446144828f1df5543e7bb8f27050a388a64ad50b192938261418e089e5b3cb47bd82851c4949de13692769adb19fc33e8d6c9edf3dbc14682931de93dbe78682851edd542ea85950d851a0a4c77d550b9eb20a147c7545da8ba384aa84cdcd05763722a83c2c11e0d4c6e6eb931b1bf50b8e17194bea9c3098ca705505806e43027c3c04d00963e1aa0dd505186a0f946825417a82e506c15d93e8aa0b0fc41ec8c28a8df51bc2bb54ff901a53fa750cea1057a3e9aa81c3e51a0d5406009802101a553fe35b91aea93b1f9ca4e54fda87a19e48c554fb8cf21baaa7cc64103be4dbaa7bc80f08210d763a5835ca33350ec8b5d16b0dcd21ee8cc90ac85a70d8443d82d2a9eb05841ac54f3901a46baa78c7350f2953be24d84eea9db02fc0628178a91744c4a459106a9d7084c1118114a7934f241ee83f518594f2668d83db18dd30c69e483dd07ea30c29e4cc7507b6347a7f5c80927924dca7f4d2ef16c53a1e2e587c6929b3a1c7f4894d098212f47f554e9891a3a52a73c16103f14f9e03a86790e9205b49f354d382720632977d2ef166a0fa45ac488b9016534a43dc87b11154bbe1ee83f5166549c69779270a9cb0cf477554e3847e1812a70c7f9004d537e4048749279d53760aa83588f7324143dc876aa96b0c24a5a83d088ab014422a54db847a50229f2c80b27c94f8e40493e2a9b3084430454d788ba0192a6ac1f70a4607c2a69c8011a69509e1f08d04a79b07249e683d08ff31fec3fc812d284d482e9058474a9a308e4a1254cf987234241f48d34a5bb4b7462c83dd18554b761fa83db1a2d3c7632e84668b434b742d04d0b9d7e0cbc78e4caf8e120c5261dc0ed09dd30be6178caf1a160f8461d4ed3865a3b4a074c0e900c953366908d5b07422f2a65cccc11976169c65c54cb8d460ad2a64c65d08bd531e074817d00c91b7e30886dea98b407c2578ff8a07b531481e8173074226a2a62ca35156e0e6c4d94d639016203c6ad46df8c261b7a651c5b70b5e358a617cc2f183a0f6c6514c2f87da0f5c61750118d42129a7fac6791ca240442368ff4a987026c04c8228a983003400780f8a86b1d2422194350a7d52fe35182b0a1f70bf487d54bd814a08a2a5dd16b287552e60f380d2a96f0c2488394b584360ddaa59c00d002e034aa58c5b10c0152be2ec92a2a95b11042a651198bd644644e04cc78b62169c66354ab8b5206e483d54a988524a4c5804c77871e31daa53c6a3055d52964728898a5af1d240b692d70ee5528e2469018a9431ad435b8ccea93f120c269450b8b9a142aa4ec73d0f91526e4be838f12d152662d18532a92b5254941549784da4a0aa4ad1b124e5524622194910c09524e32a8690a92345e48f84393872605ca29dc30f0a75523e1bb837502fa09f2a46c3cf276a0f42a45c1d105611126224882ea91301040b2548783920c241e854858bc607e29ebc73d27ad520e12f826306e95206351934ca8ff1fbc3f387c8a8fb195434753878db2)) (q (ReplayFast.packedGroup 6 0x9040aa81f4abcb0c24ade414f838a053c0fa55e3848a07d225cc241249d12ce25c84b2abc33f4c1988f5cabbf0c241e055a58a8614caa9dc6610ec24b1a466c8cd23e154761d5912a83fb1d2c0fe520b901a19e490554798cfe482a9b7c08126dd51a605384aa8b27164c29954518da254eaa16c16b071e49ca97fd4c328f14b561f88b3c9e7b0dbca164f3b869a0f02641c61325a91cc6a8e94691e7a18c479d472b8e561cc431643818702320a84ac40d01de029c1144f1b90324bfa75ec2b1055a1a9c1e845879d7a0c9c78d43078df60c1a272c16d28a24efa262c3a302da42549df44498da23c72071c0ed2b49038624681b9124a02e42c387db0f3a1e7c26281e5098e13ec27484e50c7600dc07080e30891518e1c68c8aa4c350f447d88b524c14dde33e880d26ed454611e946280034544000545b8ec2516aaeec24b2ad9576e05486a90561556e2c7955a8d5f18e437c86af2a2550fe3ab943eaad31d24ab44e67871e399aad5c81d2b5551ae40c946aa467187430a86928bef17dc919530da45a0c62467c48d0f4207048fa858b11d607fc46784e88e4b1be408f872491db090c0fa410985b24c344764103820607fc084485d880605ac42e55d98b4a12342c552698eb60de41bd830d0781162e30092690b15575e144828d0ee557563d490e0aba709ec13c861b276d57468b58602ab672074ad950b3901a42caae7c5e70f9d52f615680a1297957361cf90aca1ef0e94a014dbd872e01cc11a813f1b7a43da8c5c80d23163bfa8fdc22f23f5572e1cb83a302e557262ec893494a72a8454f8026937326e44db80268727294c1c98bda94a70e541d08b96860b08dc529412382460c12a17d42f0451335666a80ba9a2f0fcc1ec8d16a81f0e7ca074bfd97fa0e7469b55c78c36184c34755c58c3e185c34755c38c42186434755c18c36184c346557384c255caadfc40d103e1b4c3fe55bd8eae0ddaaddd25103e146363c4918ca82b08dc11d8b28a79f2024ac444eb8d9613aa0fec8090cfe0e341368f39279e24c40fe941480a3096402855b9890244ba282c6f90a0942c677f90b129ed56de0e582470b8e07d2adac3b3082d074e32c845e839f074c0e754d9a9b213caad9c3ad26f556c61d290e4ab5f02b426a55ad83aa1ecc1e855ab876e414aad4c659258d073e0e78026a423434490855a78da2524a839c38f20e55366111854c99c713b427787ef19c547be0ea91ee8b3f205c2e294d90b3d1eae3d587af0c5956963689058ab4703b427955a185b24af2acfc81b0de5567602c84790119557601f84792ab9566e04f80ceab330b3417a44ff8df217b42f784fea71717b42f786f90b724e2c27f45b98bda17ac2dc515b8bda17bc37c915b086d16e63dd85b8a2b7456c27f55978132027c82c444d8be217bc2264701a2b614062f685ef023e1402182c7010609565634d8496a39750f48e5853eab27171449a559184da3ce414b886f12754cb63958731270d4c2611a8073265940e6054930888c7018c2314f338d0e1a0c3164609903e1b44304821509e537be0098021019d0a0681c82808eeb37bc7998774ab1f2e540398b4488c719942314def9bf237bc2358df0ab1b01e403b8b189dc7186c30986929db748b4189470f9dda3b6c2578ee28e171c3c38587fcab17121c8e74b65845a08bc5914707978601cc5b247058e0e1c143fe52718476202c938841087ab1ea41ea50bba1761ec435483d2a38b08ec8e2516381ca458a43dc81110f5562644c88ff2509561e3ee87728ea7203c43d47518ea61d4431655858822082444a88552369560e2209228ab0320741d9937aaaff1b0c374519b8476466aabec23b01be203c361915eaae31d243b943b5876a1a52a1fc3af23b5502e11d80732337466c08353bf82da50fa9bec0f70dba55c42785377a2fa42fa8dac23523694a3e03c9376a32720641d994f09dff20349424e5b90261f1a4a3c45724511dde403928511f623f4499891d0ed61f743754583874242b22a5c6cb080a17b444a88991126238496689050b0614f20c9c8150da2439c8c9854b0eee064c2f386f309ba196432392c70aa61a4a3c1ce5b065e398a2fcd40b1dfd064e36888150de603b43bb90e70a9601648c984250da241642fc88150cb24b1c9be8193277e191434987550f06251c86d87a7004212a20c9c03d011a064c9478627207d4efe9df87c90f4a40fa9bec7f30f92191439986928eef043c2a5d19301da1b4482c90e70bf2090c08a937d0a9617e4368957d2afd152e3fb86610eee40fc85d82290a9617d23bbc7ed102a184c37986930eee1f228c9d0e70da220548c9557f902a251c3fe87a7217555f60568d808a97152c0308464aaf71b1406e924482bb057406481f8aaf3117ca6495778cc21ff2abac4ab09b155ce12f82e6aae33a2c173405d80ba1182ab7c6c529f5558633c86c52ac24a82a7dc80729f550d636188070cf21bac48d892111c250d2ab6c175036550d64689434aad7109c21184d2aad319e43b95567aace32a41f98cc0aacf0fac1fc8d24aacb055c0fa55638116014c02c84f2aac312fc375555f88ca017482c555d80b2022a9ffd3ff0821556e35284a2aab30ec49bd55578e6655562f287ceaaa71fbc3f186f2aaa31a1434480d4a9fb201ca7e554f8bca553639e87ceaa97202c43dc23f10f5) (q (ReplayFast.packedGroup 6 0x1cc921818e9cd723ac0c285c5222239ac53c8b1304ca01cc1cb83ad1bd939ae1fc88eb830a1714af984250852275452d8a3f145a4be4521911111d656cc0b948eb80e608d4211842510020e8c83a94530cd2122451b48cf8b9e18ac46782eb11d52a4e4e191ef136123ae0ec8023002a032c47583fd162123ae2e295f3152623ac1f28a9a91d70fa44758a84952710a421391ef0b8a02cc11795f308460ff45768b0101be041441e88c9238e123426b8ae0919f173c31585c50b46175c17588cf03b2008c00a80cb045e57cc0598a9315d22c1492f884111fa180499b83b307ee293a549c0b30826007430f8a93076e0eac82595c504fe36f487983f7149536f6a9582931cd52a4e05995f322222a4c03989bb138a497c8268602952702cc40c8dc921e637341fb82d9149654b4ada95c4919f07641758023002a032c2eb88190b8a168caf98625082e084412591111526271405988cf00e636f46e78dcd14960e2c159944714dd2a4e05983f707ca2a4c30190f311fa210492f807313752a4e4e38a4f152601cca238dcf071629ca674c0df19d2180a467c425085205ac0b685db94de4be457845c5abe6008c00a8427131a233c4ca82eb132e3e6c4b680cb260a176c2e2898927f62642982c3fd13393e6e0118423002a109c2ee85df0b8e2624067899d13221acc259848d05863a62467c8cf05d6265a467c8cf12da4c144cc881d07ca26041fe83f7133a25e43d48f9aa60b168c467896d2be62634361867b26393a561088416919f57cc4c685f10b4618a40128023002a109c21482451d2a25f420188cf133220243a582eb132e1b0cb0988f7120a1e5c9989305130226440e4879907a2267418a85e72c16033c9e65613901217f2998c42708521e5c3d093051321233e17585a31d2a56044bc8629004a0c54af9898d084e265c361880d2662179c90f9421131226044678990a6630fe44ce4e959d2a56cc4cc4e95848a57cc4c68e9512f20e9488282eb133a265c36186b526813a56212842925f2263c3a4880907320bac4cb867b266217f2315c5cf0c560bac74a560f9eca0cac7df4e959d2a15a44cc89970cf6266474a8563132a15ac2a88969131e08e41d194de9d2b261c00e86170846187c00a842501161a44714462b8b9e3a5401180152c1e18aa3bac423084a293c3ba8ac6ac2357142118425091118ae3158e8503f14cde99b8b07101a2c3299bc80710122c12742c5290f9d1dd613287748c570bac7428935266e0edc1d691110c561e4c64a5337884a10a4b08815702c24cdc97c83bcac23008c00a960f03f14cdeae28423084a055c88893369d0b0914011801505d64dec40e8e852c1f55ac0674e858046189474b81f929ce0acc0ab8015004a00740118423084e136c4a689b915c22b74ae586b51d0958360e48318ac17091488250158962405274ac5cf004600540658e94ac132c145868feb15e5581e4ec92f913dd58164218106ac070ecc8724dcd9b9a3722b00c8072bff19ec98443239eca3c641918f2aa623109c2149310a8af1b0ca794e95abe6108c21384db129a2b4c4f580df05d62b7436180b320762b84aa68a3b04ca39a2728c48d148d23ae06f86c32075231e46385af0b6a2be2463c9f30b4e27c22e7d5f3154a39442e78a7d154210a421391ef155612344c280b7118e3a522e7d457155e57cc5528e510b9e167c55d48c78046005406745cf918e515c55789851ca22a842e78023002a33344f080cd016a16dc74e48c7a8ae2abc4c28e511542175c55d88c707d22782463c5a32be62a944698aab091a47d447588c7208d298621284290e961d2453092f9154d515eaff8aab28ae580440285cb157558064c295f3154a515c2d1823d2c0257f43005601930a394405b8aa0abff57cc5528e51154212344c280230846005421380cf016e12cc1628e98a8af57cc5528e51130a2a840118015084e4a1c55595e913c20334a2b4e51884e108c72884d2abfb23f4420925eabdf0584299526dabd22aaa8b3c5e313c139462f180230846005421380cb09ad2a76932802308460054213894b819613522cfcaa1130a008c00a842722f6167c4f080cd155602d4a7448d38b8e57a22e7d5f3154a2acc361898501be108c21291670b9e2aec40188d312962abc9368107248a210c54e8921252a1baa469d1671ca226122e7d167156626144698aab0b9e3946af780771ca22a72469d167130a234caf780770ad62a72afbc67b26f139462118425091215d4ae248d3956657cc55280df2bf62abc72891c711a62114083926d846a159c4d94e519566009400e86170046187c00a8429091a294c2ed8563153a1a4433e8e511c9b15ec726516795662614af98aa501be007400a80672222022cafb8abb0b9e2aacafd8aaf22f6093493689e1154208bc246810722ce471aafdc23d020e57e642088fd1dfd173e213842928421e9c4f085990b46173c2e28aa1155e02d487955f780ce2accaf98aa5129615c455755f38dba57caafaca7d0f324dd68f78aaa9297037c11e8107108223f430193751296168c55595e913c157ce212842701ee13d2af8c21b042607d2af7c98500e626caaf6c21505cd417e21284270da213d27d6cfad20be3d8a7d6c2b7058a3eb2af5c6d109d957a60e59134a3f3497c8fc922a8697441c3d4834b0f95418607b9060abcf) (ReplayFast.packedGroup 6 0x1f224a2d2f915e923ae53c92f915ed23a605992189197100c2028a068b8b169492442f78046189415890f8828b179494340b185ee02c455d8025003a008c2118015084e1f4c0a285c514a51f4e2128427187505160588abb028a2aac2cfc5cb262105162cf8aa5155e02c455d8051141e169424692312492232c4648a7d11d223dc3e989e121f20a740a247d3924a1f4c4e0459f81622aec65f82f780a20bdc0588abb003a005401280230b3e173c529459f91d6167c5578985047a01445078427085202dc90c91f9107a0a7c4648a7d24624dd22cfc59f0162175c55d459f895a02c455d931115560bfc9048aa50b3e2aba2eec23d020902c605885dd155e0ff44f085a30b4e49b2475c2ff154902c647583fd13c202c42f1894481631774557880500a2283c05880ad129a459c4c2494d91d60ff44f080c7128b1ae455048eb8bba2abc40283fd13c2253455995e91556169c4a28051141e10144a685dd155e23ac55983fd13c257a455585a719d2298455b8553154e108c21487170a6604e40ab8161136628d419a932e99d320142f5929d12112ace6f685dd155e2a846748ab307fa278472895e91556482621382ff250e2a92728c5dd155e2a842d88ce9156601445078e51241202b417f8aa52462123446588c5098d48262ee8aaf0b6220142fe8ce915660ff44f08051141e23dc4649231154a417c10e821529a9459e06e915f847a39ae90486009ca30ff44f085cd155537b61fe916699d317745578ce90b46014450786c5268133a62ee8aaf07fa2784af48aab0b4e40a22eec3fd13c233a42ee956a99d30ff44f085d907fa27844698aab154216ac6668ab30d6640a24a6c42708521e6cafa48eb80a2283c21284270d7a1b2c2768aa4919f404c2358ff68ce7108c213862ba8f63a2217fc425084e57aa028c05105fe18ac1748abb07fa2782315c05105d20bfc0118423002a109c2e78aa101a63a222e7c423084e17162f084d285ff0144176805105d2171455d8ab30d6a57cc55284270852173c8f78aab05fe178c55086b5084e528a2e7cabb07ce29f22e2c05105d2109ca108aab2be62a941768ab306022a8435b94a289671734af443018846109c06385e709b50bfe21380b1018e4f4c55040b18846109c26d894d15410146af98629004a173c31585c5119e23ac1ad8ce9062a0bac6f68051147e293c17f8921149e28fc36180230c4a00549c180b114b50bfe06f85a311fe234430191c7149617742e38e51147502c690f85e70566033c75040518bb20994921801d06b6187c13f8629004a0c542e285a32be610642118425084e178c2598ad315ba2b6406f86c3047a20349d3930b1cd24ec478b8f4f1df63d6c33980b1012a0c0417f869b00a137b61758ce90b8a168caf98023002a27b44ea89f701be1b0c06582651bda17544f9823d101a180c985924511fa19ec4f1884113f639ac2ba89a09bdb108c21384b313d533a6175835b19d217142d195f31bda08d498289ed13fe27dc4018073279a457c1d989faa60b17140c2835b2be6007430f9581222209fc98e95c5046a01cca9386b515da4c14589531dab8a00741ad861f04fe2c44a9386b90bc62b726f6cce90b8a168c6f69581263a271c4e6801d0c3e444413f95c50d6a549a98ec2450c5200941d8815524860d3cb0681f09bdb57cc4d089ed13fe27dc1d8931c99d3412c1758ded1342171411a88190b4657cc6f689ed13ee33a4ada807313f64c16403915e9cd757cc4f680df24c537b682580230846005421284270bce560406791112b8a3a242448e29157923ae46785cf0c5617142d180230846005421388eb1cd64c1440c8ded2be60e941758ce9082d4c162128429260a4be41d282eb27f627dc579958126f601cc0b68b0d21ca1ffc1d1920316094feeaf993fb28a627b457195812bfe2baaa29d3fb279b037c11a8073020e4f3442088fd0c014fee3ff880326f627fa9e6c0df0d8649148af93cd2b02439458353cd93e6278c2b789fa99d308d4122825313da27cc67489f6a60b08d4af989d914d229e4ac08a75100201cc8af82eb14e5457e06f86c30cf6457a735c5cf0c56233c47585c50b4657cc735930513b229a44d6958107620bac53a90e514e657dc5374e6b91d639ac82589a0a60b173c1d288cf0c5617142d195f3260a27b44ff82eb13ee4c763619383124223fc30190e513e54c162e783a50c56008c312937b0fca1f8ca5a82b31d42490e01180150bc6033a475c8eb24864c1498e93cd075627341fc89a8a79b29e41fc8a2ca63b17142d195f305d64dec872881d263a10942148b11149e2c145868a73047a1c7c1cc92f92c114c7698e86b507f228fc52586c3266308f48b6531d95da2c2cafb8b12a60b27541fc89fea48723ac73589a113b2092c7cdc3ab220939ae012801d0046108c00a84270bce582c0678e8913720eac5324ddbab6656ac4d648eb8b8a008c2118015084e06144758e6b22223e6c6ed83ad1bdb27642f380cf1d1229926edc015030a0094b0589d502ca01cc1cb8ddb067a37b27cdc5c50b4627ec88d85df05d6179c5839337209e2b7a735c8eb0b8a08d40c285a3084a10a43b28e6b25f217944ea89ef073605b4039818f10aa23ecaa485d713e539ae4ec83bd2c1523ae2e288eb1cd60fe41cd82352be610942148aed14f2037c97c8af702da))))) (q (q (q (ReplayFast.packedGroup 6 0x2bd497c855114ea4e84564406f8472201430088f7119223ec42a879902da01bc3ee87df0e9e29d40b48aeb2bb21234a674169847217acaf987d3144a266406e883303822a5c184835306fa446c939406f8bf614d42bb88050c0223ec470879911ee17ac21284270a7a13e40378aeb2be62894202811ba74e2412037c46906361234211842720363b84a828fe68007000c004c85511f64fc2001c2390b06201446385fb063610642118425084e10a403792f9074606fc0b085330aee168c2f185cd08d2180447d88f71266239c00187450e8e1d244b18ad515de00243b8871d02d249cc0c6802b02362124425882910ce22942488435256a3f8208dc14920fa06ec8a34009884a10a497c874915aa1f6411c88050c0223e448a87670d721f0a001c239100a180447d893311c2109421492f90846109c3b9811b0006002412c825d12ca258c4af816d265e4efc93981491092212c41488a5260625242468fb51f020d8c7e1411b900a08e430088fb12661dbc38e87190ee623dc47388e10832081c3ed864d02d249cc0c6802b04164a0456a8aef228e161408d849122c20522105c02b0c9a047c83e88491052235443385030d8e4c0c9df41698832080c0b6816915aa2bbc8a391bd0a06124494f4207900a08e430088fb12661dcc3b788f711ce238447f85eb040e130c183818f041605b424744c38472201430088f70bd60634997820b091f4fb45774207a5022bbc3cc9147040e2422183c02b0e3223ec47088ff0832108c213811f20fa2124425882911aa2294282850312921e649df8909009a4c0c6d88495104d06fe11c88050bf6108c212842925e227bc0b69273031a019c09c85330aee06f62d1860111f624cc94a877280df0e8c11c88050bd610642118425085206f429985a30c0223ec47b893300de239ca16818f13b2256c0b38203041605b40b485e30b9a29ac5328a6d0a9a1e648de91470e86241424881bf0ede1dcc32685030e3a4a7a0dec13902c206340b589d880df2014444806f0cea50aa037c80500de06fc470823906361064211842913b2256c0b085330b46178c2e6860114ca29b447c88c5037a047c01581491092212c42688d5114a24ac28193bf26e655c4327936d0e3a1abc24784c2837f1bf438c876e837b08e4402860111ee239c2128427085206349978167040629ac8de85510a9a123453187f514d201d427a80ed12f901be44488e104720c6c211842508524a04037818d02d6276453581610aa23b6476f846d14c501be11c88050832108c2148139005614cc2d1860111ee338c08d8149109222040de866d038206fc183895b14d6209c2a8806f14c50c1e3a59443060e1dba0dec419084e10a48f785cd13ba255c4ec81bd265649e2671c8e70b46451c33685cd25e227643b98675851a49e2336c423084a10a45778a6d0aa250ac561846f08e23f922c1c8c7139a2c4c11c880919c6168c30088fb11ee240c42a88e1111224cc44d913513fe459c2e68b010b0627fc0b0831b03822a6c3368af7250219d453c830906a60e94a51467591d6202411c838f285a50aca54818d005618cc8a0466d838206ec404841908461094213842925f2154453c8acf071e510ca16942b0cea19b4a5486fb110611bc23884911fc144d62138429226a06e40db8b0123de2a6a89ac9cd04722c4c4048ce30b461804481889b11ee160e4e688eb162608e42f591351452160c0285135880a20cc06e80e527a5338e4e688eb162608e44638423085214cc09c93f111f6215456bc3a3031923ae212842902da05ac47548c78e2e231c4e68b130472202456b85212bd22c0467186010b4a55ac5704ad7918e2c4c40489cd04721c5c4ff8ad70b461804671c8fb126644d256bcad700a228a46718939226b0e8ca544ce3901208e42128427085223fc4e08b01226a166467181b504361fb457692cd0a9a05b457b54a99012109421494a895af2024212842907422b5ca54c76f26e61d2c4754ad7927223fc4e094a907b62a6a463cad70a42231aa96c4250852281c97c8a16a5e3109421487490e96581a463d52d100a17ec2f58425084e10a42da88c7134227ec8f791350b3208e44ee81b5043608743f687970fde100427a854d13da27bc0b6874925e227441f98050a5e31b2c9784ad78a42108c21395e92a5a134c56b552d804618941f9805105623eb2a95c1c92bc5528e2c180b095af169c2d88ad6a8a70f9c4ee53fb80a226929f7c2ef13293e6e058824b00a228949f78f9b14e94fbe1bf9496a7a726743e98aeca79b134c56c53b1884610940878e28a16742cc49053a78d7a13b29c1c0ed09e94dd633d9054a63b1e6c3cc8a8aa60b0ffc202805114394a7636186c524db2b9caf98a1c941f037c06e8a0ea49317644f652438bb227ea904c5d913c547e60ad83b1069d459e8b385e30bca2b828b3c9eb0bc227fa728c051016256ac5124ded8d8a2ba2674c3ab081e014489d912a95770ffc2028ab780a2280a559c2ed0115088611087fc86eb1d5c1ba4aaf83920f32555d5fd1dfd2a9e00588c309312a9658585ab15f12a8606f8aa1147e57cc5014aa181ba03944bc87d3147d29f617f82f494c301445084a53846e202c6524a358c764fba509c6c50d86283e50995f315a5278636286c315d626ceaf98a24930b168c2d885a516264c4457f494d8fda) (ReplayFast.packedGroup 6 0xc0ad8423085212cc08085330ad61c5c562867f1616200457c85ed0f32081c582824122022a3c2238423084e1dac9e6893911722be455291f515ce417c10e95e6840f111c982929d0cf24cf2080cb0b09662be422388010b46178c56c8101088a2c12080c4e901622084aac40038006081c08089f3041612cc57c420b800604041058b050926130c274c3f31615130e56c89c50046189400a805101620bbc8888995019e0ac405b80731b99124e0018101040e27cc2f1956a892320849bd420b800604045838447040e27cc58588010dc2082c2d185e3088a2b62223c42508521d243a585da888b1e642f686b3253a4c144828909122e097457395f32552287212ec8d111721234a6791bc8417000c080820713e605841058b05253a2c2c5838801260a271421184292bd214cc2a88af90e2e2bc42c187990e92241c485893310fe1dbc1be83a1071e01440588a6f143a578c9bd821b043a1f943f4837915ce09ac8b1420b960a4a745858b0710024c14211842508522b1433c820b0bc657a4299857715f21c5c97c85ed0f324cf43a58a6e84172c145838ac5253a2c2c4e2842508522b643598e670aee4be45374101840e1094213825d088a04042b1939b0a9e082c4fd89e313ee19e422385c30baa27c44f58c3b0dc627b2223c9f70846109cab589eb0d66531481a420b8ac64e6c128820b0832108c21284270852234c0b085d90a661614ab591010e2e4c742238493159225745608ac3157a16ac359870f206a404c7fb9033203a19ac338936d09f2124489244938b0613a4359842309263fe47fb86790b562bfa249c4250986124a274cadf15aa284c33c87492679130e21385ab095e2bfc33c901e892740d42359012888f55ac4698423084a2b1c57e8add0b561ae446790348203158c103825d088a00742118015084a4e6c04481011c52278a080c447003a0054044854f040e0974222939b0416108c212842911a605842ec85330202124c11b82350162265c4c3899103223fd42d589888927108c2128e291369111e2a7825d040e111410584230852490c4e489fb1332058411a81010a65082e4018801161904064698447084a109c326821d02021af427a8ae9137626345718abf15d61b1433c8075142a41d41d080508203234c10585850b06111c38b81010986124c99e84e9132e19e44c344e981ba13a4af9805113762b8c8df8abe89d3288433c8a108987266457580dd13650406469820b0c9a06d42c2858309d207e4056849313922b2457a899902da01d4419883d0201124e00e801501124e6c31486170c4a187c2138749137e263c5798ac10986124a326c2470046108c00a84271ea607ca2c2c3ff0802101402880b12a56282a2c1c5ef0bda2bba105c7970f361e6498e948704162b0c4c88afd15fe29b4281c67920e513a64698447048e109421381f5036a087487784ef137605b45714447803a0054044939b0be2111c4da8ac9158e2b044c38ac302da20043a486c301be08d43cc8503121243bc47288d125021604274450387fe101453044478846109421484470986110c28185830c9a01d44cb8585133119362118425085227244e385858cf23fd42bd900e8b0710942148e370af638d2281c99115fa270c9f38afe898718a430b86250846187c2128429137e2bd44c78af315de01d433c8e4d1fe9111e31486170c4a187c2138447088626fc57a898f15e6124e03a86791c79111e2118425084e4002222c425084e0bfc2b18445092625b44c3898d11a61764932854f13222624223898e8927158c40f82ff084a109ca5792a3235627b44f189eb0b86153c4f8917713dd11162b182ff0c52009400e86170046189430f8015084a109c22289a1136a26ec2a788d30bb249944df89c31372111e221848d0b563ffa222c0fb05fe007420c8423002a109421384290112153c261924913da2b8c4b08abf153a234c0b0807515a62b942d58e3b1c9638dc6f18e2d0926124427d84f9088a111c01b842d105d130e21384c313c64824469926515862af424685ab00e638ea261c42500ea130c2218e328987153c21389ef11a617649328aef15aa12342d58e3a891f01d406f823502da51048c788e284bb081c00e8423002a10942138429139a2c4c4ff88d302c2176458085330e2e158c2a78acf15ee097458882ff295e4994576899d01122b842218075091a38c212ec749100e19e43b58939126e239448e944915da57cc85f8a28840f000c0ec83fd161609741038ae0860f037c06e926c84bb1754ab5420b884e10a45494207895a19ca0dfc40f00a2282c1d28a5f04da49e20ddc0dd132105a61d2830906a5046e212842914d24be4571406f8466180448185eb084a10a483d885d02da251453a40038b060ff42c18805118e009400e80230846005421480031342058429985a30bc617344dc89c30f3201bc4dd848d0bfa23dc46488e7246246f44d28205238e271c08d82ed12d1046e40285fd11f22314823406f939217ac31486170c4a187c21284272be62694202806f0aa21f4c4df89690e9208f4300811b11ed01beaf989a5080a27242fd85eb084a109c214857725f217f44d688f711fa1d2c42089050d7a13d406b80ed12d208f405b81048007160c40288c7084610942148239000627ec0b085330b46178c2e6860115be2bfc47d885500de)) (q (ReplayFast.packedGroup 6 0x61c08142698c6622bc456416582da17f413380030b3e009400a8abb02ca27542478a4712f209a45258809154252aa247c2670bfa0054012816513aa1d240b6822d04d2292c92b880912b22aec00187b708321f4c51f84b3059e16147f594df027a04ec2e586f90c66291c3939325295509a600184230852205c2eb85330ac61c5c51b8269230e25e2134c48f147e57cc17f8a0304d2293a2fec267000616044d486730bf918ae2e78a3a8bfb000c2c085e50b0a45ec525458582da108c214880904723fac8ac8717289916062f2842308521cf4af742678006173c001831b0b0a099c31589c50b024c444e1801d002a009401189b90b4a19cc40485fd11f624cc9b987170f9d19ce1be960b207918ae31585848ce31b1436189a52be626ea315d17b0005161613380030b020c6c012801d0046108c00a8427085205944d085330e2e16144e285630cda18ac4dc466d936a00742118015084a480454e80890c9b4e6c71445db804a00740118015017202cc4dc920112d1161698889c3063620244e088fb126612cc9b9458184ce000c2f284e987ee2682133c16d07361d2413380b1101608dc1518a50868b205491b42a387362154499818d06821dba138c0891c51099e18d80030c52009413382450bca0a8c0fa95f103920c5cb05840f00a248f413842a38006099c2f28e8484e344ec9914269900e5582133c16d07360c6c3a48003004a00540b28271059e099c11682a313e5099e3a4839b02da0c6c00a802502ca0b3c20780510046189415887b7084610a40c6885110a6216446f888512724a049df84e90a661c5c3b885810846109c1a2826904ce0adc7628ec7095e11ac21a857b2a6d0d162118427068a3ad475983f725e516061328eba89d3175c222c3f713e50b3e2118429101208e4a32818d0e2e215429988fb0b465522138c003027e0a8c4f98239027e0b3c138896c859f103c02889d10f6e0b3c17789f6859f1f4c4f686cb0846109ca7f89eb22ce134a151c023084600542138563054648040698e8913d50a8e4f1840f00a2008c31282b1003a0054065896d011201d4150d509263509c6404816d0736082e0399202828308b411a896c8007000c1058a5b028209be1f580b0840f3abc761832d1d9905060a080230c4a103c02882b10416185c0018a5b162611144e6839b0c521d042138429077a09941038f111e123c141ef834115363abc8f78523160215ec785420794b6008c312840f00a20ac45148407002a2734012829f153609bc0b28245039249041e687f106ca081c114426f8852109c207805114520a7c54d91ef1602109497c8af70bde099489d88eb084614cc137827106820afc7b54271880a109c2148eb51d5a3ae42c082cf19e109be11c822d161617644ff41418046189420780510562082c51486170006296c5898445139a0e6c4b386290e8210642128427085244ec1328f311e4a3c047948ef70e421c6c14f82a3054209bc138826d1536219453c91ef25f22c0457b857b09f63cac005852302823ac2222c0030416296c58986290c2e1d041cc855515ee1d2421184290ace15ac5858acf101219fc222877313fe13a449c4583811a38a2274c8ff02ae52642fe44c3884a1b143658a4f21ce28fa259d5cb13920e644d4420b800618a401280230c4a0fcc02880b10562101c1fc83e707fa28c44ea81c9248209141e687e30fe20c549bd8365249e081ea6a801d021629f497f4201a3b61f9420b41018c2e187c34940038006159c0018201020215ac567410184022c4c001855515ee1d24080880902b6185c30f84690cfe1a4c10589ff046611141cf8051016228a412582070fa62bb4249c6cb292111163a493e2841719fc2aa8af70e92202410584450ee602c49b8893a84170df41cf838d00a202c453c913b2ab21f948ed42078cfe11a400e8015133a022ca6d905b071a29e2100c101041612cc001855502b6080457a8aff0b4e081c2b58ac8840f201410380b1227223dc47e88c9123a124c586912708d2090400e8015084a0df41c28a752ada022c8738aeb088647c45598a24892719f44f086ea840f11a420795591042081ca5d8b0c840312cc40285eb0006155430b861f040211a433f869309260df41cf838d00a202c489d95590fca20848ed88cb14e6281c5358a6d217e1b143a487990fc1124e2118425092606c4714449388461094a384445884610941d89470840312cc00188050bd615542498445040208fc02880b12ab220842b58ac11586284456387490f321b149ba449386fa0e7c1c68051016244ecaac87e523b615ac531444580061554222856b158111162598003100a056c2b58ac30b4e180447d893326e61c5c1f98359076202c2105c10100060ff4105856b13c5082e4fd92f10aaa27bc402815b0c2e187c234867f0d261114058820b123624cc95087730e2e0e344ec816928a5111633f823f073e537a105c469003a005402880b113a244ec1d890bf13ee0bbc0459520840f2b2472891651619040608080030aaa2bc4585856b158a17bc4f98b07088e200498286170c3e1a4c33f8207160a4a741058995088a019c3e98ae722ea3a4c45988b7126e1ee2222c423084a38a2105d29d045e0c1c9224207958a108c2128e29158a19fc00e8015084a109c0d8808b01c62b9c2218fcb073e0bbc0584101960e) (ReplayFast.packedGroup 6 0x5041ef898081c3108c214873d02b614ca05cc04f000602e44c380e10bc2454447e8841047a108c213813b142256bc90c413ba2a2240c44d805107b242b453f83f107121ea44f1813b290e298a070c98722a223f4420823d0b3e2b0c0118015084e2af406780b724322844af994e9157d02e62b58008809f00242b5856701722b1405c80030b3e00242b38af901c206143db8423084a109c214813d02ca292c39e815b293a14cc02785e115ce2b64221848d1ffa400c76e8fe109f213ec01b842d028d05961f689f2827b038405c8009000602c48258567088a292a070c0b9001215ac0018567158a04040b440b98012000c40480b9027a0594a7188fb126603841f589d5036e1c5c33f92a0836f108c21481570bca14ca070c59f01c20fb452340e19012538c1f681b7140657cc51f80e1091a18aa0dbc23f101210942618493147e439ca7e8a4e82cb2024004856b04921d24001859f00a202c40808141080205a40b28a4713aa28c450184c3223105960b283df13b905a60ab85e5276207e20b2c80907c208cc50584930fa62a120a0c629004a1894a45910507560c5209ec0b90ad628dc09e83f713c504f62b580b9146e108c21481570bca14cc38b813d00a20bdc1ef8a7e827b08fc1ca8fea82770fac51b40e191ee232447d88e1027502e6404859f084610a439e85812096056ca4e80b10a6608fca7185e10ad623ec47b88e11192013c07080b907e227b44f1848d02775104221820909cd02e6027880904921d245618ae508864f7c05c8a6c81c3013c40482490e922b4c55e844327be299405cd05b00ce51e2027c425084e4e0a004c0030b3e009400e8023002a109421382670bfa00244d489c313421cf40dc80b91192239c09d89c5101216a4119804f11f22184462813d293a05044dc80e1270626ea070c955083203820a0c0030846109c21485e10a6604e4ad7909e827b26844b480b312d2167c4e189a1009e23f4420823324320fc49fd413b801217f44d080030b3e270c012801d004600542eb85630cda26e42d68cbf12d20334a1c40b98006167c4e181b90e7a009400e80230846005421488f710be013c4e285d70a6604e42b1866d137216b405c822b16a502e62ed81e4809f20244e040098bfa000c2cf8423085205b40b2873d001227c4116804f10a223dc05c853302722b5a05cc59f0b46175caa48af8809f000c2cf85fd001227c4116816502da099c2f7888711be013c05c8ae52be628642028833036a06dc5459447220e29b417d838f275502e6940816d0b3e510456180b90ac62be205cc7b707462024116816d22b23faca6f813b0a0a18cc46a89272a25013e9df92810006167c00489650bfa27c40b682670e9217bc29a87b70846035c10680b915f220242bb846927e223ec47f885502822b9427180df1212264437f8169027a4a5c09c813b009d0506af987d30376286205cc59f084a109c2b18ac3289213bc57240098006059439e816d0bfa1d242f78425084e002405c81bd028206fc1ff880b0742063c272885110aa221c16888170bae4f5c3e587970f52241c167883301ae138c27a8a8507b627b2167c1b9059d06fe0a0873d02da108c21480b1037e214441e818b031e04e41be853321ca17844f9899515b20c1c05a80fe837f02c440c840700a2050439e816d0bde14d42cf8025003a008c2118429110e06fc168c9f3260a26540dc8307106506f605c80090bfa000c0b481bd01620bbc1278b5313e62c1499b946c837b05b452940b9801205942fe85350006019c05c885110aa22541688169037a202c97542d182820b4440583a108210b460a088870e7a05b42f785350b3e009400e8023084610a402880b1080e206424781bf8be6175c12990e50a661f2c1d287a91196075c0df942f03820b4205cc0670012000c0b2873d02da17f42118429017205041a580b1091e175c872853306fa534a247c07313290d2e39e842308520e849c681390a66175c1f889f28173002400181650e7a05b42fe87490a6a108c213842902d206f44058237271a04e429985d70bc227cc56c87d315ce12341a582ed160a51ec05c86b71d310d2e50e854b082106f6001873d01620bbcb08857701fb175c3e740098006059439e816d0e9214d42118425085217ec404823901fa15dc004813d02d2063409c81bd0a6505a61be83a12a5e02c209ec06724e60df4a97894281fb17ec0b285fd04ce14d400180fd08d215da07ec23910121cf40b685ef084a109c09e813927e2495c8ac88fb11ee05a41be83a110aa238447381b90b52427c02880b103164efc40c91050422085429187cb06961e5c3f7892509ea1004a5584df01fa2632200c401080a282a09ec2390e7a05b42f78423085214cc2d19549027a05a647d888911ee25b40b482cf1066037c06e89ed2be62742167c1b503822774883944705f6510c4ec416987fe101402889d0827b08e4211873d085214cc2d1954911f6238494084fb09f2240c404816d0bde06e409e94ab10ba0ffc200840500a202c45058169140d04f611c84230e7a10a429985a32a9223ec47093bf0bc21edc2478953009e526c1d080b102d20f944c0404f809e08e40b6874908320b3c7f594df027a18cc13493250e4d123e11c954911f623849df804f11fa210440487b7141e037c05a909f091e3fac13494de891f))) (q (q (ReplayFast.packedGroup 6 0xb441d483ad045605043c98015003a0234211842504de38a451b42d18456000c168856903fb271c08d801d0c2e108c30f8015084a2b1c046869100f207f470f42d184560b44888814105fe09c403c830780ee25a217fc9b504e20bde03c8073130d0b4600185690456005400e808d05da44eca8742cf823610947e442718236388a106c11b285107f6710846b1c4905a62b289c4823707f41f883eb07b20e14106816904e21ea408d89a11352521c4d6411b841a0df400182cf145a2754a1f811b21f10b3e39a93d084e3000c4d88a3114be277439a943f02aa5492106c1fd02d20df4001820d139a0e441c28a5b14f20f640ba95e5153508361f981fd841a01440fe846906fa007430b861f002a44ec348822b04cf0234a90422b8ada000a106c051016244ec00a82ef003a07f4234808b1c1106de4c3823b102218140db88fd157e2104af9889d142107f60b48003028215b44da416982d20df4106840f03f908361ce80b083fb000c05881e5903a06fe1278416837b15740014169828205a20ddc81329e106de06f917e82d305a489d801d002a06140448e0882d30e7402841658aca000a0a3c565158905062b48002827b1d5c1bc411b85b244ea004c0091bda2852080c8070a05038611b94f680df39c4730404f8d861b1408d95f32a59002636186cb1441000e0018009009e02c40378b070173175c49a406f8012000c070800900de26640808aeb009e014451280b9139208d4001859f15fe261491891790bfd0406004804f00a228940378999247e0bfc586406f80120404583806f144a013c0284101997e000a037c06f009e02c2070c5cf15bd01be16680230c4a0ac400480b9139217ec20280030b3e2bfc3e98aeb01ca03842c0806e81c3002405c89c90bf6000c2cf8aff084a10a407082ef2c1643e499b83bd152e4be40e090fd15e9038600485fb01722724001859f15fe01be4fd81b90b5201bc177933681730024001856b1592013c058904b020205cc05c899902d20fdc4fd40b98012013c0288a2501ba000c2b38b07047a02c482581730ad62b242aa8af51f3601dcb02888c809f002400183eb07e205cc2c089fa801303842b580e10aaa02e402780090006051c0a0898f047a454447e884102ca552c1ca8a430b0204f20b2c0510162285c1d5960b11d227ba0a0c1470172013c070800302820e7caa54141849218a401280510162412c6748141062d051e00480b9009e03842aa8ac114d61d2c33f81fd071a285c9f28050827719fc1c694da81c303842a886170c3e1a4c05c842501c210a497c804f003a108c00a84250b0626d49f888fb126620244da8a630e96465caeb926e81c302e4211842501c204ec2bb95c5091104ee00480b90006173c56a8577090e019c00480e115e602e402786250c3e185c31489bf0472000c2cf8aef084a109c9f8926f11fa210409d811b187613bc8b8898e82774fc447b88c9250e12348e38521202e0824a27901a81c302e402786250c3e002430b8629137e08e4001859f15de258c40484190846109421380e10b9e0bfc56a8ae30b4a4a1c24686010bca3fec7f388f713de15dc243852311ce249480b8ee10f3e1e7431a936d0c9e4492070c0b9009e189430f80090c2e18a44df82390006167c57788090aee03842d185e50bc218044f78ad511f606e449982391012108c21282ff09122b8c33495d90fb20e8c3b940e18b3e2bbc21385cf05fe2b549438ae281730024001859f0c52007430b86250c3e005421385670bae153c5778563158226fc05c918505fe263c0448a9d15c601d456a848d1c7102e600480030ace153c2b18ac127362d4c00e8423002a10941288270809f002400184250852111c57892f90aaa29bc4e2838f009e02e499b8b05253a03844f9813b10b224e433d8772827715544e2822d084a10a497c8a6f02d6108c0c780670aa2193456240e194de167c57c85ed260a111c31480250b02292c18a921f151e1e8417e890b111e510a05cc0b9151e03844f9858105de292c1eb80b081c30bbc1ed80b0817302e44f982ef07e202c205cc5e50689013e2aa89c5084a10a497c8a6f071e05ac2cf8af9132a08d40278851246a1544562404f932a0c1c2f69305110e20cc16893ab03820bec90f8a8e8013000c2cf8425084e00242b3804f15f203842e782ff15b22b9c2468ffb088602e2070c0030012159c0278b05253a4cdc982859f15f21d242f78427085215ac562939b0cf2405c811857f20a902e62b58ac4809f013c00180230846005421381470bc2252c0018009028e17840708809017204ec94288fb126608f40db87171fd64a841be86792c1602c41ec83eb14620d145274147901204ec94288fd1082013c004800300460054067814701c206ec0b2815703f106ee11e80b3243206ec1f8805083770fdc5014165800600240a380e1101204ec94288fd108208f44ea816513d5051e404813b250a23f4420823d0012000c3db85e5027a051c1fb916702cb0fac05b8051243227420a3c23d1476275405b83f124322ada09ec809250a240c44d873d2096056c05883d9215a0e241be83f106a6277418489d88277013c0048003027617944b683f107ee02c482589788277013c001800901c225e409d896d07c20fb44c080510162092c0a0413b809e000c00480e112f209041f580510162) (ReplayFast.packedGroup 6 0x9361318261079a0f3c10e87ef2ae505a619686190c4205a42b2868c82d346a4126816904be3252196c25f04c21b4c40f82e7042a46a2191c48109ad0bde00d801305ed0c1e0fe830706460bfc31386191bde008425380131d12158c21f43238c4e0bfc01084a705da03acab983232a02043c8bd832d0d6e1ae4587432d8c32097c31095272a661e4c34743238fce461c28f8e88860f07f418382e901d62a7cab987ef041a0984a80917b2482345a183cdef04190c061ce940a85ff03dc36e9572841b098475041fd841a28341ec83f3141207f451342f7810e15c404542d78426105a168c26302aa0d3a138c821082d08361068a0905ee0834504827107ca273a138c2d7074a28141d98a230e960ec44d1837d04e20834504825f04c20b441778a1f2b86201c33d876d1262221ca2183c31ede3c3470b810f1cf10b4617f8a2705ae0e9450283b1134605ac1d98a230e960df4138820d141225bc168823500e604e4a128a1b0bbe51646f781f885ff08341f38a0885af0834504826305fe28041a8834f0e7a289c1f482d685ff083450483e107c6273cb058a2685ef0f7c50042718e2e0834504826304e228041ab83e505af05844e742d1934605ac00d8261002625bc043807303122144443944307860b3e6f582c51c31062611a8073031109c610683df141109be0b0835684cf0ce4191422b84c6056c1aa420d84c6098455789cf03fa0ff451341fd84c6098489841bd8dae0b9a0dbc3a526f506363f687e51d2a0f420b4c013003602220b2c003008a030c928414790123ce20a1c74b02d621544448933031a510c3b7813924fd05061e883cd02371a9c9a64009847e1b0c00440b185b20bca036c7790f0a1ff2028cd59188a16bc6a6404fa13254ec8ed4025806e047c0a18434803b00fc045401580061eb43d88f328013203c44b4003800615a400a804f004a002400182d1016200741d98079146d0076027806d05a2014489d80150c2e187c37086912a210056012818500da1b8400e86170c3e00540a380512276046c0a0869104cd046e0a380b1004a013c036880d0012046c00183b3075a512c516414785a2013e00185690006051c0128185036d00960018025045605a2012c02505a202c4ad58002804b002403686e10236000c00e86170c3e00544d481410d22023416889b500a202c433e913b07663cb2011c63f08690026115806d000618a430b86250c3e059400489c507d6014405889a5247e25a401182331342154c2b487d31bb626fc4da84eb1375008e004806d02ca27141f58051134a48fc4b4880d0ce2009400e8023002a46bca7f86b51372273418084e8801301b41f58051037a08e4a1e88f721a22034004820902d605b4027952d05aa0afc8d740098236480c00180090ad20bda004d13b00da08e4a1e88fd123a1b84212842718760024a8686ea837b05940018569158a061423481b7803a005416b811b0006108c21280671c521e4c167846d1f89063e11e922080db06dc036826f023607f410681bd031e0144058827105de25f4196898f12e225a40b7826d292909c62b193ee831f06f4001842504e2439c176856b0ade0bfc5378a1d04da063a17fc11b047e42b444a885511120bfc53591cd13590bfe08d86290c2e189430f82ff137e525c4d242ff82364932138c0030d16108c212832d22221222106c1fd036e01b400e826f002a08341388307084a439c17682ff068a0b445374345869609b41a2434b85a228721a2c2d1143a063e08d8003084a10a4573916310f22154444928315e215843aa854d138a059c11b818e85ff000c00e80150ae60b5e04682fe84e3046c001842514c6261c87382ed157e284407286cb04da0b5c43c90d11112224c941891f15821564562420d816208341778986841b02c4028801d0c3e09fc0018423002a1094177897d011625c4138826d0f26381c705846b1c0907f630f811b0006185c2118425068a2b1c34881fd041a02c41db9470841b000c1688573160907f61a28ac7036e265c1378a7300da046c001801d002a02344e381fd02d60d2c058820d046e2c140c785590fa621445798ae911be4f821a5c6170c3e1a4400183b30ee90d161378a7300da046c00181bd0ad615bc57989c7160a1d3c0b7927310a22154443889506c209b4510891f00a10cb62ba8002836f050407d806d003a09bc00a808b036e0bfc53141b7802a007407d808b00da09bc30f827f02360d141968e0304da28440db8050865b005400e80fb0116187c13f80030c5200943c681b700a202c450883b304da0c5451b8e0f1bd20cb470041b781f6000c0db8146868b01b400a801d01f60c1e04582ff8236000c21184251c521e4c711406d800615b403642d1823621ea036c0030ad209bc168806d03fa0bfc00e861f04fe0bb41a2811b084610947ba846d1ee50bfe00e861f04fe0bb408d80230c4a298c508826d05623db477b406d85a20074137861f04fe000c212879305fe2b1c4da8a6305da01b4508826d060e3e241498ef8860f09bc5318ac705da2844136842521ce2afc1a58f8f0c6a0c1a1a5c4231f050c1e136811b00061d943278681121e458c41488792782114a17fc0030f260074137861f04fe108c21282ff05da0c1c1a2c079134a09b44d643079f0a4e4c2378f7e85ff01e44e342d185ee0c1c4da426f8006)) (q (ReplayFast.packedGroup 6 0x25ac131826102d244c44ed82d30012097cad8904b041e275c2b9899e80df0b4c0b481db2402540413182612262002412f83e503fa0d4c0378a7b04da56c452e41db83b6098c130816922620f944bf420f85ee0b4a0edc3e504c609840b4913109c605a41318261226207f416990e506fa08bc00480dd01f6098c13081692262101400d825f002656c4126904b010e0f9452e8a95135e1d2c136807302d60d846bf888d1086083c0ed80fe8ae709b4039854b078638022a5c00904be098413680731bfd123eacc800885a70b4c131826102d244c4004829f151a098c13081692262002414f89db0042004c1f881fd056e0af415f8a7b049a2a54404848f019639b2247c26304c205a4898824d152a0024a9782ef06fa0e94548867b2b222972169c26304c205a489882d3151a123c271c35314f5123e131826102d244c4010801309c6032c24791e11cf5138e131826102d244c400482ef049e2a44882880d03fa412c12683a5135e2a5493b8a5c85a70f94271826304c205a489880090a9627d436283d903fa277c825824d2a5e0e944cf89f906fa275c136816b0e960b4a2a5c26304c205a489882ef0a070d4c4ef44e384c2008400980cb23c2137e1308dd51e1d0d16362880d10ee437a0b4c4df02d2098c13083f307fa0d1455789de89bf05a4131826115720f641f884df153110a600482cd05e10c1e120956482d305a4271800904be098418386b504da10a2183c30702d2002412f82611532130e136829f1ee20b1477a4307801205a418382ef09c6130c136826304c22abc4fe825f07ee01bc52b810f049a139cae1952709d30afc7b744c384c60984557835b04be1ad426184299dfa0adc7b8416984c609840b48aaf09d2275c1fe8a7682d310a42818a9904c605a41f283a5069e05844fe450384c605a41fe83e7074a0d3c0b089da89c70c1c17784e3161d13a6131825f04c20f3c1e687ed2889138e131826107ce2a4455783fd13e910b6122924a860f0024166830705e91096131825f2a390c1e21288210012006c00984e302d20c1c043842d036e139c136842889cf097c1308de9056e37fa216c02104c2004c065842d1b9a0f9c24744e38012098c010825f04c2004c55783cf079a032c3f6821b00de0dec261826d14ed130e00483fd04da275a212c26304c2130c4cd83fd07ce1092261c82104c6098403984c313960c1c52b816907ee137e55789fc89870ff41fc83e70986274c183899e8987098c1308aaf02d255644d744b384be098415b8493858a0a147b8448f93b602cc4bf4453900a1812216c99b0042098400980cb13fa02cc6e6442592fe2abc4b543e384964412183c26323f1093613183b308a507f60fe83df07ee276a0feca2f07ca274a0b4c169145e0f9c52b416987f20f7c54c4155857e0b14783400982d207f4131825f04c2002436982e705d608740aa8aad07e62c241ea83d915190556183825f04c207f400486d305ce035c11e83e31022055489386011c1223f4033918e82ab0bb41308021002605540658ea082ab168c12f82610da60b9c06b88110602087410a824d07b20fac0fa89af02aa28ba1f1c1fd00120bb413082eb060e0bfc75080ad07c62a8c92f884111fa10b400d801301161a2c212442d84be543c3c98425a2a22ad21f1c25f00260bb400d8c9526a60f8a196ce732a7a39a2183c25f04c207f400486d305ce087417582ed04c6260c183899b07aa0f644bf430785da0bac1f9898285a32054379400984be0c1c00484251929002616881fd05fe0c1c216837d01d655cc3f787e705d209340b486210cd2431c3e48425091e359c1968ad100122b6a196c6b70659123e12f90ca885b097ca878425821e0832183c2630036097c0098425063a543c043830707c6123cae143e3885a097c1f18f76891f098cad58a3308a71cdc1a843e384be3f5a183c425085a0c1c1f1442d84be19a47bb842785160a4477d43e3884a097c131801b0026543c043912b14e20e141f1430784be098c00d80132a1e021c895806703fa0bfc183838512f655f45334307881e07f412682ff04c609847d78f99060e0f0c98c8a82884b10943c995c2884b006c12f801326a63252211c0df23350f8e0fe842502d22c0c1688adb03fa093431382ff0042129c1f18ab1224e16cc2d289f528422bea004c009153d0c1e0b481fd05fe264c4c5800913050b460b481fd05fe18841838423084e0934168842d0cd2570c86383b32b56114c4ba8a49147a269c40680df0d864574931445384c6111e1328f1706523d72216c01b04be09840098c95010e0ec41db842d0cf611167ac82b71f4910b60b983df15290b46131801b0c32008412f862104c2004c18e950f010e092cad5912b220a1a3c7bb842d02e63a8416880ca885b0e34214ca7707ce2972213c1fd08460c1c212c01b0c32097c3108013049a2a441f289f507be0f9c5268b0f20965604043868f1929108e18382f887c72ac454883dd161d0c1e0fe82e9060e0f8c2e8954488333df47ee82871e5d10062f391a0860f07f417480210c4e07f417f84ab060e136428f84d6860f07f406383e282d307f4183816901d655cc3f391aa87c709341a989df07ca29ea1a9c3d907e2276a1a5c23b29ed0d1655c83e714f50cb655883d9152105a60b481fd10460c1c19682f882d307f4183856302d1) (q (ReplayFast.packedGroup 6 0x8a24acd5a32ac5255e089810d015214dc001808d10ba0754745418d861206324aac2a720b9254e32384850d25190e3219430929f0024173494b80be016c1144945843a434c81f86d509e500c601881df20f9250e08982289257190c67b49258c7e4552480c90121da008a48fc1e70451231e01e88c6921f1d34893490b81ee4352483c0a5045123ae3ab8ed091d3037c361924491c709148a448d3a80e34fc35c8d5c91a3129c25286a50b391fc6114861f118d1d463f8875080c31fc403048cf8fe22e823aac7f10ea918ae3f8862a80db1fc403648cb8fe23b6a463c7f127b522e63f89094916f1fc497f44b98fe212e2459c7f11e7922c63f8942e8f1f1fc43c748af8fe24c1a456c7f1297922763f8930c912f1fc49c8488f8fe2530a385c7f10e151c163f88704910b1fc4abc42818fe20a02441c7f122e521fe3f88fe290fb1fc49d648778fe243c221ec7f1087921c63f8922c90cb1fc492745038fe2140a42fc7f124d5139e3f884e690bb1fc487a48538fe2422a426c7f122151e463f8879089bf1fc426f484b8fe2429a093c7f1024d04a63f881288ffb1fc43fe42298fe208a241fc7f10e164f5241ac03b269520be3f881e727b51e6e27882a88e9b31a43cd412f8fe2576c0758e8b25a21aa40548261022a08a416e803f21ea05c4013808d025e11e494995a3095514f61d0887a89f313e43a6853c8fe336741628dc2892b1854347444b9052096499c8495089510d643884348fd3007c15947218e4216d42d38c188fc3196c34847dfa5fa12aa3ecd3471aa1000601b8000800f565400385048fa715a42b583be8f974aac1dd4539a10200dc29c46e98d8620348c887a30dd11ee606f86c30d6a438a1c9c3931a562ee41cd8caa8f630584af147ab802e022a3d0c56b0d291e7e9b58bd48f3b15ac620479b8f1631642d38c508f1716a42da8d648f071cac6674775801a4b7a2c9c58f0b251dc640292048e9f1d3c7b4418d874a0634a5a83770fc60b5a3b5cd0b06863b4a3b3ce5f068639b23aac03b17411d4620388210e151d1e177893c8e4b0cec0c387248e8b18fc25d87bb105a10da396c6450f164d92395ccc7199216ac6704721983616bc670414b82960dea38ec2c11ed5018603090088e3720348d1471990324c82387c243018e178c36bc61f03e505a6a43830902f205a2363c4a90d4a1f322fac04d105d174e1228819039617d42e991368d5f13f496d468d81ea009a345c5e10f9d1a0605e80c302e119d62e6867383960c1a231d2bd09e2118a338c1b90466162a336c8b108a1197604d94b88c9b4a4c9e391ee84bb16ac361825c8c5b1fd43f387948c571974abb400380064dba314c0030e55189e00187aa839f000c0e74625800656ea30fc00324a1185e001887c8c03000c3a845fd800647ca2f9c0032659177e00195508bb7000ca9445d1800653822e7c0030e59171600194ec8b3f000c9c345858006253a2c1c003273d16060018cb08aff000c9484573800649ea2a5c00323c5140e00190a889cf000c63f44e3800644b226fc00321b5035600180d482f3000c0bc4171800605c20bdc00302f5009e00180268987000c31644b38f0639ba247c16d285110c6143902c8853047437d8882884b09b45d6406f80de135a1a9c0330861088610f822082771d2c09d42f7900e55a2169c23926ed0b3e3d38e86847f08fc85842cd81be47120fec1fd2a290a8e40894e284df0eacaee424d903a56d2107c23f282908362f995be8013000c1668009227907f61478f7a83b70e3c91a41698fda0dea037c4dd0ba212aa010c63b0d75004e0048261106a004c0378021018e0832010c02104c609840b4913115021adc13081939eb6051615b8fa68043098c1308169226200840048261106a2a42010c06f02d245ec009820d018e098c13091310042189c0c982ef094e50840ed8a8d15062a040a28a8883b700241ec8a9f155a2a8c2e28aa8838303b482c40138852076c0b4848f102a01bc004801b04be098400981c1053e0f7c4ba9559036e021c4bd826d1dea12cc27341c180de05a424788152186582c0ed800904be09840fe84c307be0704aac8425145507061ef8009053e006c1308013010e07040db89ab00e60b3a0e0c00901ba0df4202826304be0ef452289a728b617b40e0823500e629040b6906283fb01bc0ed801b002656ac12695b3010e07f41ef8a2a83fb002414f83df0a96269a0edc06f04c609840b491310012006c12f801312fe076c54a842903fa0934ad989af010e28bc52e826500e609b46f441db84c609840b4913103b626bc21481fd82d2123c40a806f04c60984898800904be55642128a2f14ba09b41328ef5057e3bf20edc06f04c609840b4913103b620248bd8a8c83b7083c131826102d244c44bf848f03b607f452e420f80de098c130816922620df41d0960b14f507f6131826102d244c412f945b150e1d240b685ef102a01bc0fe8a2f036e29ec938871704dd07f611a800901ba01bc131826102d244c420282a3107e225442385e5036a104453d824503ee02b403980fe83b70614131826102d244c44bf80090036004c043807304da139a0c7c80d031d050e1c7814311f501be131826102d244c40fe826304c205a4898806f13b60b4c00481db240254048f0829f09bd076e131826102d244c4037850300de) (ReplayFast.packedGroup 6 0x15da212c22705da044c0868425010a258477193b4884b0bb42438ee327f1089e21289ad142e089c344868504c21bc437782ed0492280c08a875d227e188c2af89fe942f0bbc3a3c747077e13524d6c487084913567938e83058e3f42212c2ed2bb6038c17786691dc60ac4a3a800f002e4c5c50b94eb022a09441248747077e10943238693087e195c26a442589ae3a242128fd1135a0b1c7904a1785da3b8c15782b103a21024a3a8a1593064fda0f9c51f03e5284e3be881b04c24aec00a878f0d4e4a32508c0a5004d151e0308547045126ae1e089aa941b18445064a0f9a2a0f646924a0d8c264ee2505c40b03021d8411483cb0ff928260b9839f28c5281ea9382c5059236f46e44a03855e186c3538a030ff92816293835894070abc456862302ee1d8a212ccf91a7a35046438425178528060c0876106120dea4ffc6570ec527f61ec83f3186527ee68b8d0707ce34b24fcc3f107fa0f9468749f780ca187a4ccc9991a4a0f9c68249f5902a1f224ccc3f307b234524b4c70510e20d5a3a8c3eb07ee0fe461f433982e62e5c92a8cc8866f266419b83391dd50e6e11a8b388707101c3a887050a650e063af837a844b25a4112839b070108961c18b8e842f085c11281b293e7029415949f190fa431a13fc65b129609fa3b9c8070ee527be40488011af127b606280bf0bb527ae32287050e811976020865c8ebb10243fe884b0eb9278e0a9802693bf1fb44ef49e19306486a26ad46f1a06135242fc85f0a190e0e1c18b8693bf1aac3af4135826a14ca4eec88f01a526ce00b89b293b7421484c449d893a4162475c81d11d5276621c848893af018423249d5929609e24e9d257169d27463af87fc939f030c13f49cd874e47aa3aec7ad098517de2fb875d0985272e2da8c1293932e741c78c90936b186c4da49c78d72496a4e2d2290a6d1d7e3af875b0985270e021935a937f0acc31183189377033c0c1888e93731a943fe49b58c461d8a3c3c807101235523bdc77b0f0e1ff24d9c01f030526c65cf8cdb24ae339a4d7c549030526b66e78e7f08da3a024d5d4030aed26a628f84d8848f07b412395a50aed26765ac83e716c51cd68328e8883771cd43f681ba828302740a082ac933726744cd4281813e129c069861b21a60a024d3c09b1e910a061358d85045205e414047358e6a269640987c884ff09fc30f81790451268e10e821503e926863f687e30f29262e4d0898b186926861f983f11895267e0f681e9045126761f992d493372cd41fe8b6293330cdc75b464d813a1aa4745864d0955265ea9183c0932b311c1f88d209327060c11449918e5e0d624c7c17109712636015935093170ff469245478a8e11820d5c1ab0332223a4c4c1ab033208a24c3d3eb04fa261643294b29307066c0d682289303223c06749798222042c114496f843a088c09b496d8c4e255a4b4c17318ee2e124a9c0a7045115ee4338f571e9e3d542bd8ce490934da44244883825a060a19bc33706763d723b3c7c10f7e40c2387c74b12d112163b38eaa857b21c418a412fa3b650fc32b86928007147c38781130006121442e810f258613640978d8723c20af46d54485843e191c242896311061fb432b878f12a5258e37794929107087c24288830fc61bc43c786949107087c387810f0006005c96187fd110613644abc6a50955220e10f87fd0b2e1362387c485011e06c438747f3a5b2220a387d2d9090a1fcc77186470d261c3c37786f1011e000c02b805500a6005c961887d12ae0bc417382b309721ecc8db957492af414c04748679eb61f047ab47f3890a1c8e2b6808e8e1f12144be808e8d3b0f2c15a44a18f4e075a00ac409002a1ff212cc6f925c9000e28882590a3e1c3c4b686210c36121400e803f011a09249618d9f0005096628f870f04b2368427b896d0c42186c242801d007e023412492c30007043c08684d9000651a4250425990ce107428f870f007e4b0c242801d12da1884292864b0c36043c27b808d049212b426c810d000612ac29b80a7094236146c982591b461a746d286f90e4512860cd82288007073c2ce84a10fe6000a433c51f0e1e00fc9618485003a25b431085250cb6192c9e584ad1b2a3d347a38ef904b2219c7a08f4b0a223d1421086f90e461a744ab8f0290cf3be412c8f4d258612b47a58f47000e14447a247238c721eec43488671226249c35d87230dc25042003c6390d36107c2bd86f910d2183c45e88c1000d1c3e28f85250f9e4b0c242801d130625b44c0803f011a1884387896f12f214444b1861b08120bb415787f3043e4a8c2ce87211f5925e6242801d12da260c01f808d033625e24c1c03f090a25f404649818a3e2602387c1570e1d260601f8485011a06c4292896f12da195c32d86210c3a121400e803f011a42942b68695130626040b887cf1de60c4c20489789303007c4c04983829a260618a8f1e92ff029c26c496f8a4a25ba4bec56d0d2925be242803f011a06c44b7497b8b6a169c62149798cae1884124810d10ee08a42c290eb12eb07444b8c1cd004d25be242803f27a202324b6c03f090a02342b6895292d7191c24295a7007e256243fc87f296525a6136838d20d5259e2bf811492cb08548fb49638812329c20383d91965258620581750451257e11c807924c12576404823d00ee51e24adc24901d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x282204ac19309d226aa025c04b01c6043c1768095257a3252130c5210f91089e3f587fb0de507366fd82b71c3106663f2931281c73a8407186d1012a0bb4a5f8017272a3c742ae81cd05da038c3669475022a092404a94a729d61fd495e82ef03310736071809508fa5142071c0e300960bb404a92bd140d038e750809500961bcc3f5847d01c506663a3812386f2577c1bd40e3812a0164086811305da576c07193bb08c2186c15880a511b64fda04ac04b012a043c249804b012a073437982ed2902055204accdd00960bb40e686f3012a546c00b94bf23c102560258095192902ee74f8e690526374204ac04b012a043408981cd0de61fec176831f1eb5025604a81cd23c2012c08686f30d9a1fec1768563044d025602581cd0de61fd405d809525663a8401f82ed021a044c3fd94bf033215a49fb40bb80960bb40e686f30ff60bbc09180951d42043408987fb0fea576ca5f8579014a1d6c11440958dc2012c17681cd0de61fec04a804b05da073437986cd0d9e0bbc05d8ea10fde098431487c881771feca4e84d12a721fd42bd8323007e15e4aed95430176120c8524323858a4f14191457b821a044c3fd83c1010206648f043238af6576caa1925d064515ee26b832309a913460868469044e3a820e6c04b0e4a043c0e684939c8e40b41498f5a839b012c17682ef0fca1fac40a881b103e1c9408781cd02a90b0e7d282bb1eb107360e6811102160b0c1628df5256e0274130811102161344244804302e2124a268d34d0c364adca858987018e262a0b8c17902e20efa161d34d0c364adc161952086ef0b1479342c384f622cca4741cd8222042c2348e2900860b0c130809d2bb64d3495b83771076186c309897910ca10fc0ea81cd09a2009c162875101d209eca378511074e15ea161c2c31f420aec7a142c3907e0aec16189aa907f26ac2378fa486ef38a40218261013a4d3495b861b107625e41e281cd06ee4bec013483b88d205c40bd85768e4b337416487248333098403e8199045222b405289708eb700fc02a8199090602322bcc57909a91c961628e688af302ec01f8483214a475c30882e2892f576c750432386fa02ec8ed9010812b048c1918725012a576c8f040bb99e6021449e40958c6203ec26b8e891cd23cdc7a7803308661a6c04a889f1152228c455883b1226125c05d86bb0af207642d785e91ead1c961648e9e86470b1419184b19c8e1096149902c86470b14089810d063f3a848168291050e13547c8805704f24c3c1b48906850312ac2c884dc8247048c1408f5a863b402c7f8846b20590a0614084251bea0b0e2378f58850304347e08ea12bb60a02113c2270561048e75082c3021a576c14081228587507416382c285c726a421f42c3884a51846e8428188d2089c158861313524b02113c0a51429048e16282c31d19012e0918f5b0dde089c025812314261f420a2c02b0e49048e162804b044e1bbc509814480970c8c23d804b1eb6012c09182e314320512091c3230902089c08886f10dde0bb4085810f21ce012c19186890d0a11a4171825f04d643fc8e88d8506b6003400b831d050225b443b836b06e21d843af849f107e0c7c091828f1f8d0c7e7178e271c3a0c7c727431d844e0444171826b1b0a0bb48e8894b0032005c87f825f0de21bbc177810f00960c8c34486851c8e12c44ef831d10ed12c64d684b0824749d444f8265051e22047d881231fa912c61478fd085c7012c113810f2195012e02582e305da4af2171c3230902012c17691d100b6017c00682c521ce09ac6c2825f044e04444bc82e3095a0a044d38f3485c7089c02582e305da47441358d8506460b1408891d900b6006400b8049001a43fc1ad868521ce097c344846901f62614140896d10ee0dac1b8875f0eb61d8424f850d1e6e26ac7938f171eaa18ec494807b072e12c24c2c22705da474402f826b1b0a25e437886ef0032005c34282ef21fe097c34489df04420c763ae85df0c4e075c06389fa85c7012c191822705c610e44c242e38096089c04e82e306462864162826b1b0a11a4087810b05da1bc40888da721fe4adc505894b06b626b445981d5107e3cdc6fa831d1e2e3d5431d84b1125128662568227130b042c17681111b4e4adc02f8984863f49d418f84b1a23e048a249c8650925012e19184810095124e21c80d28097089c025810f13561f4415d849280970bb41918469044e03ec95d934d256e5204aed86a705de043c1628f371df637d47a7863b0096042c378811110ee12c451a807b113e0614a878881077e0f041b3835b28b60c6c0a08f170246075441f8f54942f0e8c1ce8d22940718ec3dd954686470c8c4fc49fd9f3a3cdc15d8ff093f305540c949ab9c260aec6fa43239dc6089c176934c844f3a84113879305da0c8c11344259e860b1c74743238de21bbc191868304c21a1c3be875d055e1a9c3c78d851b5e0a0c6d1432384c21a1c341877d0eba0abc353878f1b020b1c6cc4227844e3a82128c9f913fa309c1f38c3e844f10941138249022a44fc2b58ee2844f109411382ed05de0944aed832309023a2480884d5135a432c4d582c91cd1280637d8f5c935b1a2434282610de21bbc6d3836b002e1d7415649ab858e37441428e7292c31a9c3fe455fa8762ef2128cee3055e0ac4a3a8017022a369c12889ab1402) (ReplayFast.packedGroup 6 0xa4c79348b9a20a0be2094c10b0251217e04e87ff85ba52fa3f8d0b30dcd1b6e7cc8fd105763c9a348d16b1dfd0dfe1bf869117260e145c84691873a0e2c64545f992964742195c4070655167e36294f28b1f19643484581825a0c5a2b7c81d26f510362cf84ec87f717a442f853287d329c468683e91a7105a60b48d2507f630d2019c03306571034178ca7305e1081e10385f906560d0c7cb448f85ba3a82019c03307df10c4047420d89ba135c2c7895683a3348c33d8d2082d30fbc1f68c4a815729bc232403388fa00cc247878d077e0df479d83c10692012c178922920de120c0cc955323a64fcc10687ff102a021c01d80670a4207e426e895102d202acad681d0891f0be4218c10f0e490ca62188f90806700cc36d4287900a4d12049c33f29c900ce019809305e105a65af8d29268a349a049c569077e00cc049910f1466004c369872500764d8453391b700120b9c0b48a351d16270c26941d1841e10441ec83f31a36347c9e78b5c82271aa475040ab921e0fc4629409380660be2041d0271f1a0a1c7ab407f8e922f4a019c08300fe044c0868013015607441e083b90eae28443f8822902f202a40e883b90106004c089810d00fe02ac1e0875714221fc41148179012606042b7810f01f611f4234837d00ce13bc19481d90c4a16048ef852d0e6a00cc24747f184360dec16c893f23ad0ca603f80ab021a044c041801303a20ee450888c728aa0f042b7810f06fa019c114818123ba123c2418e8883a302ac009808300fe044c086810f0652009c052925903a10bce5008f1683a3044c08680ab010601fc0098329004e11f4054810f03a20efc508835723ba29cc15384830a46293c3e78a0a83a3004c1948027014a08a41d4855d11b502ae009808300fe044c086810f009611f4179922903a2189430f8127004e02ac45c83b90fe2477c50a81bd094522e6087807f0106074408981610c4907460e886db8ad20f020e8c04b05e604342b483bf03a21f3ca4e82e70a4654920e8c569010601fc009810d02260ca4013804b021e0bcc23e8483090e19241df8a772452158c41281d1014e22e41b6836506d2298c1ab82e70a4642e436d41d1815607441284a7789ae137445c83652a0d29d67608ee7050e3ada534ca6905f129ce02582f28653049c096835680670ca419f83251cfa00cc7db432994e600cc79f83291e2929ce73783291cc529c66188c3c94df43ac3154a6da07213c2508c365025a28441144a6b9076135a534d1d305e107c610d81f08dab13bcad186d52701299e01d8a33019d277e3fa89de94cb18448a64a21806e454a096c12d14411fc612f83690fe117e62fc8f1094bb172c412431394ba0c4a531c9b909450c4e5cb839d19550bb66578709026304c409682ed062529860b9867f0cf632f250fcd6d143d297e4dc84a8872319ec5ed437f872e0e441bf8ba48d431a8435287912b8d1e56409879494bb0e5c1c88bb893731a844dc43238646000a0e0d1c3258e1b640e04a5b87fa0fc46594a499492576a52bc5b31895294e33f867d1a6d274620589d094a33a740ee8ee4949f48a439a4a4da81e2ff2525c61b0c261a42524d22920c928663538a190565291e81c95ad259d29163fa87ef0e2a167a24ac61d0929290e33e867f18e129062cf84f2943f350433d8d3e93df315433d8c5686730ce4662816d172d123e6558cc51992123c5cb41f1842607c200ac81b002919c62d486708c4b004c31245a187d61682480c03712011e2e2d9878a8f5b1eb450f496b900e27ba001c96b000528fe384936692b710344ad472d86921cb2300c7110c0128f623f95a8909709ac42546638cc61ff251dc41f154d28de403916e8b03004c2c04573a90615ca2e7c0130b9d28d60f681e90ea928ce00790c494634a6c07c4a2f81f208a239ac4ad0e690cde19b92a485030a0426b4a2d89ae12ac515c5c909b91eae00787aa943b426c50e4a29867e0ca478c4a27911628964028d389447186c00b827c8abf157c1ce83a31a6517f6a4185fc944304c41144a1f861e0f3a50ecbb9070a2e9a505d2dd14150f8650e8a1f195a0f846844a1fa7120fb46504a1d98724e246164a1b9b0225a209ac13506ad28661e38356942f188c35389ff0ff9285612185cd03ed27d630b89f49427029415a4a0b9a0e30dc1f48d2c9413304465483f519811bb640286ec8bef17dc3fe47f98ff20c424e6c0a70949269e006894b134e1f3a4d6c94b04f90c2e18583c0935302f40618026932715dc28a92f8930f4af4244498587220e7c0b9497b8f5227d24bac39d10f525c60b68ca492db0df443d492988921bca46dc21b110622c41ab48b3851e4fa21a9c40906a521362bb876128dd212e6c2884c907f186c3118763109520ee37990b7272d1dfe40d86ef0efe00520f9c243008a07ca3fdca17176e0e7c5e645c584d6361408889790b8a27523f5c46f1be90146028897b189616a46a94353811a25d44c141cf839e166a019c03319aa0d4a3d9c751181e0fcc6104165802605940fa475b87ca303a3a3c3d907e230aa314d433056e5172300c3c902620c622d0c3d907e230322bdc7b30b4115e64d9822889d321744c944d186122732230c44909110c7eae5831f07220e645e0431f863e05ca191c03f2b390c7e1d1839f17250bbe300801485db102411440e3a086)) (q (ReplayFast.packedGroup 6 0x34423d89511d1217a4524859305e221dc485836715590fee0688013080e0bac1d2841315460fec313887713fe188c29d82b51d410fee2f48ac2861f474c18782f10de61b3485b82270ad615441d2841307f6433c791892909110fee2b58551145a477494d89b312a50c3e8e982f10de61b348e990b7044e554c2b185510826173c56a857b291a487418783fa95ab474c1d2856b0826089c2a886f30d9a0ad453cc0d11d41108e53c8b6d1ad234a45eb8d6100e6222c21149bb8eea4b841d2841313752ab6128857b079a1eb456a4901815a102c009809f1202286c1ab84c306ce26e253cc87b15591fde2058a2f14f2172429987f709a524060b091e68287449c6968bb91a56201411c91272a9233d40a18bb88f672ddc1f98b608ea31d443d944099dca3ee47f6890120550af620482bc954f03440208aa692573d647dd892b1dcd2ace3fa945b06f605f42244a13838a07d23e1c7110a6504d60b0910102690c8675b83211e2d198e3318ab28f071a1456c474d95d6306a395c8010f85198e3c1872b0b4a3392155c2ab0e9a314c63785ab18c915e613d865f21d6198a15ac2b5142602842bc4a5b8b6216dc60d4a1785163d62463c8c7139f273c72282911be9273e14a828f1eb125be173896f129d0cd67d9833506623d92051c0a314810bbe34382ee90ff21fc3ba4007896a001a363c21f0d8d1ee640187b88f17488c19b42ab8f162b82077c0ef05550b9635182e48cdb090c4e7427f84be09fa123c241048d107620e866c905f1a8c50b42ef90360bba0b2c24302c9171612f85c4870720841c146c7842220ba214c09f0d8d0cbe1978428940712ec50143c78ffe0f1a24ec6dd08b7116c24e45b58b6a31b463a85a718cd116e22d870c93b30304064801303ce018446789d88b430fdc2d083df184d1ece52d87b295bb003c9a4415f87d60f7c1fc8d0e82a3057c0a8802695134d74a4445b5951216d42d48d7494a32b74528471183ea07140e5850c862304ac9ee871106212bf65738488878f0f1c3fe4a6d94da288a546c23915191d6e2d0875b19310b96172947495f7115c8304af99aee21ec69b4af78b4a2fd218ac7e506292bd657a83352bc12bd6af0833f1e4d2bce096831095e319ec7324ae199462b82577cfe925de2d741ed8b3c95db11bc8034aaf955e0efa575d3290b4a16cc60c46d9a0b213bc36c846495d3583c77740cd93460332573c8371929007602b801c95a713c495e8ad28297052c1dd4ae58022507a386c0f109e510262048310893b009c078849c8cc319843864a7994f209f2571ced71dce11c46f0406183d60182570cd6b0b5a35ca56fc5210a46024a56ec1e103c63972185c7d30ad60c2c94541478e9605bc29f9363028d0c9619e83251d9d2b6e3ed916c898b01cc26249d39696274c58c4ad988b21222544ca891af52b5e09a91a51585236e46d896895ab0874108855107f51d7e64d8ca907b630420a5c75f02952b4e27784ed01ea546a517c94b06d228ba25fc6790dce12fc3b94ad186ca0d9c1e4822104512b3e400930895930fd46234909864e3ada22ec5770a2a11742a6468d8d8a2422078c0f10d190f5e1eb8c28958f40bc7f984711c912b160499343088d1c5628a83470e292b0e98f83568297052c1dd4ac19e6e3e0c1428e2a957f450c82287118e2249021e4c2290792160255ec17906f52aeea5293be957341fc9d14ab78cf61b9a55ac67b217d2ace3958cea8b37072c2cd4a29a5a628a2465c7a9119528a613d89d50c02212a3fbc1332a6917de5148f65064a3efa18ac7ed0fea1fdc2fb413182620c52558d229106e288a557c3a7074a00ca049c0931eba0d0475b4aad9a4e2d7c5dc8d2d050f01cc14346a58d4a4332554c5b10b4a34c41d08d74954f07ac4c04a1183da07a445b44a184f6212c3d4826b1b0a09ec13c89d51096005c00c84a08fd30f941fe8d14878f1a9c1e387e911391d1e3a39503186d15ee82e906503aa15ea055c0ab002e00645084aa5954a34d41fe8c38954b0fcc1f88c6e8e4f1ae43934aa381aa1f22483c0a1120d2a2e676809f15152a8615d8ec8953f065c54ec88f19d9225e0958896828b1da431981449537078c62c4a999fb63f7c3df8fd88f6b0f1c3da4a099036004c00a889682ff05fc50442d785ae04f2545c52309a510de5458436941303d4a6b416982d228224b0d2bb12c24a32507c7bb141d2a5e05184a8952b1ffc7504a93ab962e5c1cc8bda952320249a2499d933a0fcc5b183d916b901860a881e700c2009a0fdc5150a260d640fd4a8f845e2ca2546c23d04662c52545d08900412a262d78d70950f148c2908358950b175caa641d3aabe074a1f4cc3107d129e600c8a788f6b1a9c3da4a83909626b2540c12d062909c6125827094ff09cc17849d78cb2275a4c2c9851a460e6465442ab85560b9a53ec4f301ea4742511c6dd01ee0b9a144cdcb052a0a2473a42af85b229ec178818d055e288c15649ab89a640424abc09f12ad24fe49f8cec839b26ac0e64a7b85b2574a315c7fd0c561d8a53cc01703ae252a53bcda705b24eda539d48f21fd1c76737871d1e2129c691482f494df1be48604a6783ca0bd2527cbd90d6a2f7251ac3771fa1285609683189423075c0304a01878a075a4f1c09d01a524fe04f84d2921f122c26348db82c6278a463cfcf1c46) (ReplayFast.packedGroup 6 0x198c9468fac83e7034c0ab81f285730ae415d8484879f117c07443c980c6117ca64861b056625ba1c1cc210b6633aa187d4b3039d0c3619589dc82ab2bac0aa932881a706a4069430b814a280215ac7910d2907469498e8b05661ebc2cc40d381a606c42b6856b0a4a012ca0981d10756325453d809304ef298422241d181a6147c29287cf0ea1058e0b1887b03a1034e025856b076a0e9c1d885110362067428f852506ae3254969801304920bc453d82e101d6256c08a812d0c02026c0219189004e166406986ab04ee075c21d87ad09850946128811483a3294c0e84163856a058c57c42b58cfe19ec6aa425181d60bc20f8c64703e1089e07686d4841f55042da41f18b1e000a0b8c32512123c5a0b1c67d1aad05563a685ad19c104de0e3903f136a297a078c223026e03c20a0c22d151d03be0aa80130a4603bc40a81630f8d03be0aa85690ad603bc00983c125da0ef4410841302e21a1434486ef0282225c1b3875c828303bc2b5856907820554291841302e21a14ac582eb25da050426e84d30082576c04f80cb03ce26b409a415387be0fe45ae414181de05542b585690782104c0b8958b05d64bb40a98aa70cba0504833813482a703bc0aa856b0ad2158c29183c1082605c437783bd104225440a98e9702860aac2fb81f082a7055429180ef0ad615a41e0841305d64bb4107904102a5083e56e82ad1d4105c60aa80ef002615ac28a856907820ef4175882125da148c2a886f30c92083c2c1836502e213744ec8cec82e31bcca5f8aa71d4105560aa881500261f240b1c5df2aa505562b4856b0aa203bc1e082eb1042104c0b186850d121bbc0aa8171044e14cc1c184dd0e224d74286422782e203bc2a8856b0ad2158c1e082eb1042104c0b1958b08f60ef4976837d0b46178c2e78f23099e4744af58a31044e51540b98669056a1d0c29d825119d633645678b9c856b21dc08d8134844f1bbc438836706ca0f2443b417181de15442b5856907820bac20981632b161bbc23d817101a21dd48e882270a660e0c388422787820bac1de82272bd6576c09a4251969e4cd458c422781a207a43ba92ed116e0d940a0813482e303bc2a8856b0ad2158c1e082eb1042104c0b186850d121bbc0aa92ed02e217a42998951107251540f8cc1307fa333a0b8c2eb11c607c20aac3bd25da004c0aa862702861ff44e8836d115a277c24f8a7882c703bc2b4856b0782104c41092ed0ac615443798171041e20ec0b184d3044e1dd48478460844f1bcc1078a9482c72084379820f02c6178c5358f23219e1182107c017146611820b1c8210de617a40b181e90eea1d54230416390421bcc17588e302c505c607785690ad60f0441086f30d9e42dcaa9841305d60ef42a8815502e217248438a2b0a6614748db87f7215e2acc2444171a16e1bcc2bd80d102c7529c75041558b9a142c3e14143a1460d9cad6413582aa432a077c1430aa2058c2f180ef0d0a1a2410740ef826a0bc436980ef0286058c2f1955309a61f4ca438e8b0182004c91c856902e205842a8873f041e5494185894e841f05842998357158642d43894163826a03bc056814302c207642b185690ad615441be846900264b840b187cf0a66083cac5847b0d0a1a243e98d810de21bbc178870b12161434313887706ce0dac2118409219612ec560420f8aa203bc3ba856b026a15a455784890892554c0a181630fa60bc4a4381610a6657c4a928ac324d247243888e8b2bd9058e09a80ef015a050c0b085630ad215ac2a8837d0026168c28785e5044e19a4ac586850d121f4c6c08357061a0d94184899f01ae1bc448089fb2192058c4459117102228920b1c25102c6083c20891e50f6509468af899c844f050c07781352aa6089c2b58569155e12242e685510fa60bc4a43825101ee29b41b4899e84a31dd488a84670c364a3404a413582860e9412282510bc604d2128c143048a0e9441082eb080e03bc0b085690ad6154400989bb25c21dd4007803b03060d5c09a8a11216e1e0c368868911b61b3444e40ef8286158c2b4856b06fa477c12882b508f61f4c37886ef05e2242c07787cf12a2108a077c37d0bca17340778e89084503be2058a63094a128c1b580ee856b0944aa9814323be1f4c178948723a62054a7385cd056a40e475042b59d1227ea128c14302c2238c20382eb048a07c60f88153915a3a820a1c1530de2050a0b1cd331a5e2d849848bbc8287050c0688a8b02c5050e2b58153104215a45578489102a1f8c3f2856306fa058c291834709ba254450595ad079e0f4415595a104360dec0a18aa482c7054c410881506ae09440a988210fa5054e009830f0a4614541a3815302c60fec23d86890b061c3415a84e3927e034215ac6890d0a55342b185690ad615441be84dd12a2108c009840705d60e9420982b5107e1d743f6948c856b3a8441782b487f70664aa986f30c921c54271430f8ad2154418786850d120fec49487d300262a8c1ab825186120942494c3a5015a36049ae801306ae1bbc44e8a1b0d9b20fc26143fb87f60c3c23d8a2b23ba1b34178890b0a6e3a82186c4e3061a160a366c3fb05d6173e24b91dc8a772a3499943fb861e15442b585690ac61a1434483fb08f60df40098aa30a760bc448584228a77004c18786890d0a2a8c2a8856b0ad2158c1fd87d30816))) (q (q (ReplayFast.packedGroup 6 0x2d486e4217843a072410b413195a204c2259c04f05f1104640284110ee112960b68073074651ca250d255082308248dc439d873a104224fc2370e920e84974449782da54c2242c23500ea202c1d0958523350f2e406917d146d029645683cb014a1a8ca46447f849e004c4b34465874e1ff21a8c99307790c4e189847f147a012c2a9869486470eb401943138096121c52584650d2a1e24a09804f27ee0c8c087848505e248a42538e8909aa28741898ea106a20c2415944658096121c525804f27ee1194191810f1459121602584870d2a504c0f2446f872e49ca232c10f2452125c61d44618e7a0b3a22fcff11fce12d47f6444989764052222d04d020510ee15982b1001212e2211cb6901663122205c5e703f110260d880328023004400c808a87af0ec404743cf83b646c4a2143c998960e0c62040f1843a03c2014ce4b0052374a13dc36b04f50f1674584da8777374c752846f1d2104a60278128876b3eb42238662875f004c0a843a78d4e0ac21c1c5b70b56310a1aac52709110d4e6478cc3198a13ac63d43358fba5022192c647087d0c56409947f11962692154c09d05510c2e724902f08de40320e2c1c520690b067ae9031058e3a8a15cce9d058e3d5a13bc365010208a2130c04f0096271c027804b149d001e12b864f000d09267b0846f1e8d08ae43887b50ff9088612d8006842f27cc173414d8ebe05341f683d68403546479b41fda2521dca069c4f5014f029c0698220814b029411086a70d3907ee5218c490cf6311a0f8d0271c860a4c7ab41478cf6051a0ebc09d0ffe0ba420a811b0441075612f8063004d07167b082bb1f5507067d482bb1eb9065e36f949282cb0b24706415b814e129a09bc7890d29034e2cb84a88157029409683c5137d020605283c5262a160203ec3150a99013e027808100fa02ac0ab8249021e1892027c0ab0e4a02f40618157009e004c2ed404f8e4a042c02780ad0156055c6c0856d0ace15ac05e80c7018609242aa804b033a504c457899f0972072c0b280d3074e0ec456182f10a26070439e8825026e13c41e48e291331034e12480ab02ae15542b68725018e013c0568d81021606744cf88af0396059406983ab082a04dc25c82e915e6012c2b594130ace2b9c71482b9064a3d64a028a1e81a70674392810b0ada15ac05580c70492055c2aa83bb05e209cc0748a6d01a6117c30e81c481571c9408780aa82b31f943f68261247902ae2b6804b0f42004c055824902b205d4392840b111e152c0ad81698756231a0b1c3ab0401056e178827302b606a429185290ea244748ed41598156092482d85670ad655b41d7837d0aaa09bc0278185009632549ac90991c5208aa055c725021e02aa0a6d427186904ce15b82c51f3d02ae0098725009e092402585550ad6159c2b6814d02b602ac4f68965042e444c34a94b31b1a2a1c4c8834f06b20c640fd873d252642ec15586d90a8e38a44699028815706741248725009e02b40a6815b1b02223c1d8804b0ad60ed41be856d0ace155408582f112f202ac71481330e7a262a099c0ad1b020d5c099812d1316172c1858163088902ae10387ff02b21484289872f0e7a074441280ab079618aa0acc357026628640968661078a1ff452e81d6829b004c0b48159029a15fc2948523032e06a42b685670ad6013c124804b0d2a07f4195822903e244140ea8c1107fa33020eac78b066a075402841f18ad607c465483f1182107c629481a915e905a62b6856b00261c94056804f0492012c6c0869503e227b4899911303fa05a488282e911a62754a994169a2261a540b4941b220e24bca9041fd9c5250cc41b81fc83e309dc3e5856d0ace15ac2aa824900960ba420a81f1057329840b98c79191a32dc3c3870e83e30ae40f88a2928a90ae634a8c9484ef15b42b5804f00961a545738e2884cf099c52d838284cf333c4e58cc88457058c4958fee843f0cac4c1420f8b222732103d09905ce288ca6441f38c7e20b2099c5331586165456b4085826602120f8c27b094229920e0c21f043a04b451f41b38b421d6a069c27325160f3a042c0a70b2a1f7a027c04f010a02f406380c302ae034c124856b20ee043c32940858492034c0278085010201f40ab851f00261b5a042c1570366147c9cc404f84ce043c133810d010a013c0f880d30a4a056c1aa92c10c3209240e0832b130604b41858ea083e3099c086804f04ce02149608619009607c406985250a3e159c2b6852703820cdc5308155204d07060cd92cb0b09013e288852704ce066c2b685550a3e159c21d808100fa034c2928249021a0cac114804f04560d54096897f004d013e027810d033609241958229009602140f8808100fa0b8c05381c112b253bc9149517297e362c2e8827703e6083c73b41c1821a066c124832b0452029c0e081d10a6d0706042804b066e09da027c32b021a012c04281f1010201f4124804f0382119430e862115020d4c7458277040e0ae438e84b305821daa133c0d3009615ac2b68695118d06ce29381b283e72ba41338f7881a707cc08781f3010201f40698157049218921fdc32b045107ce0698157049207cc06383fb04c61a042b5851f20ee185408581c5897207d410f81c50b020e9c18c43fb81a607cc06381570a4a092428f856b0ace41dc30981f50cea0d5ca2a87cf0392) (ReplayFast.packedGroup 6 0x1d9c54d45b7886244822dac05926ad16ce23b84d2878b4a341e245ab882e1e343e7459d846a481a13ac27505e11666195878e8b074d34392454d86561bbc50444af847208b46294335a9fa19e419a410d807e0432224c449203212bc81442e5a452576c17245498da248a453e4465899a566a211c32b1b4e0b6400b827b08c90ad619582b486631cdca7a42078656081a190c3310641074e36881d32bd507ee33f857a832707ec05981930845140e202868c860b0c149c644eda59217e2271c65b14e50c4e1898f7683bb077472f81e31dd911fe0198413119d11e6383807700f22c8a011c0370045101e3de802283bb07840ee8ea6857f08c4973411d8c7e047437d92f6856b423c08781aa83e710c4043419785f2013c019402383e6008a0c9c67b16cd04d620990d7003d046e74595db2b5a2712086c05908f2022a00fc01f05d2012c2039413023609ec00f82e9080e1c9408d810d0b8a075c0c9411b80961c9408780bf192a04d41d381970569007e174804b003e1c94087810d0d2a292c1d6934d21fe04d2086c10f082a0ba41278407192a0b1415f827b1e0e075c08d8a82803f0ba4127804f080e0434007801f27ee11fc04d84ec821b138c20a82e9049e012c20384ed1d420ac43ff83a71d7a186c3118a4b15061ff41b38a070f021d8c2a4810c89db012c087897909ce504ca9344e786d22752271c72509c60ba4025810f2966064c158930f1496549a271c21d04360ba4127840710ca22b40c944ab9dd22a8475b402d805a3adc0158df4895350dc43c44a3a1a2221c84e43b9a1420d621dac0d50f990e4e31e88d5124e1ae4a89436f868618e437c907911aa249c393408d865602320b1c24b02c50d4610e86c686230cac28142bd8fea0af2044c03f011105061198140856f0c4c04741eb862641ba065c041019607ac195891e82530cac094424784be19b2112c1eb048d088e1958a9c83a719640e94207920e0ac2051c4a90146128a0c7c8071006357a0bfcf590fd63d0a0bdc04f077100b601680351bc105e695685dc82a705cc1c68c9080070c4c00140f581ea16dc2d88c4481eb295c6ac40ef8b8615da030c78913d5017684c8a2300ba081a004c5270a46138c2949555031e0cac0f581e7002605e4060815112960104030852322ae139c0ab81610a52149c28a80092a1e03bc269835110361e4c85b80f50de500260c7832b03d6079c0098179018205444a5804100c2148c8ab84e702ae058429485270a2a02b4269817b0ad21224004864d01ea253c0a995c70955054e0099293157216743f68abd077a054a07ac7ef27464e5a004c32b03d6079c00980c102a2252c0ab81610082116c24e80f5290200242cc417b82f2149c29184d3065607ac0f38013018205444a5804100c2455c273815702c214a428a817b02fe48a438680f52bb61fbc429924102fa1fe452293f50ade0dfc36d417f8c9a04d20bdc1790a4e148c269818f065607ac0f38013018205444a5804100c2455c273815702c214a428a8577132605fc0bd864d0a9a13b43f68759158a3eb49d194171971063e19581eb03ce004c0bc80c100820184291915709ce149c28a85650ac624d48d6917b199a1f8c3f393a30e1a063cae0939c831f0584714956682f301040678157031e486c04f8523002614543ba81cf06562a9c9e1816103d614a4aaa8179199a0ed4188858306de543a0bcc5292aaa0104067809f0a46004c28a8775039e4f0c1958aa702c205e42a7818106220ed20bcc18f0082033c04f832b154e088c9e187750a4607ac0ab816103ce149c4588225056e15941e08178856f14a4aaa8041019e055c0c7921b013e148c00985150eea073c0b0852707262bd433190291c863fb422494a1056e234a1c9c18f02ae15dc3ba81eb0656079c553822311620104067921b27861e4c1b48094844b56cc49a8576831f0104067809f0a46004c28a8775039e058429485632aaa01049e1818f15ea08563318fac831f010406793c303d60cac2c183b482f31b6c09983928013004c1958041077a05e417a800910a503d6009832b042a088c04c80f502a22a720a9c7cf02a62a645ab8bab044a0fe40b989c9270a1f040c741538b56054c1ef8c8507be346c91f8d1c8b5733ac6408b55247e33ba2d0c79f0b622bda2ccc3d926f612443f3894f05e90f6617c82f10da60b9a0a4c11d03c200dc0a490ed2119057e0af859919660f64653459987ce0fcc64c44ef85b60bc2276c1c906220f32172c4ed05ca13ba2cbc6f9083904c643881308b2b1544274459189c20cda2c7c10f1d4116162b6817284f71fb43f2884b04f50af63f283670579123624691910f4628da2c1c88f013a0d9455f457f84e20bd22bdc80b073e4ffa1cec079046e203c33e953f0739152e06e8547901201dc8bf453980ae00fc29c453b80ae14e6241808a85c3419c4bc804f06c643fc30082e105d21e441df451da25e543a19dc33b0a7114360f789348113016423c80888a172b9438641a38626562a046c1a3011904a60948a88811b013c54f408b8116013c04641ab835628ca001d55d00050436086894289eb37846e88e492602391a275c7e51299136e51789d4875f012c897808f2a1d0d4e1a98cb4856f2dbc03a8bd8845f191c3f04133a80a04cc7d682b7058a12bc7d141c783ee071c1d740b5845e)) (q (ReplayFast.packedGroup 6 0x8ac3f9803b1d4106de875822881c7121c0d186450f120ebc9d7812f231a3b8c294852100961cf440a828107c6038c23581f9036e0bc2235c04b09aa1b6c22ac09d236d0bb640480730746128213bc34904ee0bb2227c5450b890c5e425827c84eb3d6c7e8828f1c8d098e16d82ac84831ce422788150bca48dc120954d257109062f2844f102a48dc99f89a32be21c24131923d076a0c5c39984550b0209041e0827488ab0d2413ac27506f1113e2f282f9062f1c241228819082e57541a49157062d113616e94a6887748dc4b040398072140a20dc03926750e4e01c869686f700e4953436f807233f219fc039108d0af601c883284ff00e4482425180aa460a0f1c12b057906de01d93570f560044047805501e610ec791413182625152073c645065a130a01cc0e703c611ec01c81158cb24632073c11501ce00e46df827f1b2209441b740e7867e360c0738db5036e00ec02c81b125e90cfe6d68dbf0522366a08ac1151b650a262388635030e0ccc0f0800084a31c044a441e381ce36d20b2c099013617a2073c03906de039c08ac5250071039e6d980e70a0209fc6c840e791ae20ac0b2811504a200e40738dbf275e14a46c740e781ce09fc6be416591ae20ac0738d8302ca235c4158251007236a49d78dbe836f00e419f8d910a5e3704144842b1b7606dc6c4841b114a23cc0f1433f80720cfc1b7c5131b710cfe6c482890a022304452841b1b810a266d98d89007214ac01c85311b2236ec6e081df098217b42f585bb007223bc46a85010a3236e20f1c5ed0bd6078c3e085be84ff14a401c416588d605949b64039851237046e280391b6609fc6dc84ff11aa249c29690831b2109fe14480390a2e36ca01cc2891b8a37046cd827f007213fc8ad833f07250a266e28dc11b760a246d984bb0b7223cc45286431b350a266dd8dc11b8a0a246c885ed1b3611341b7837a889b4e2c1bdc5111b710a261448d89008636ec6e08dc50f7617b42f5851b1b724e2c27f84ad096a23646db88f1013e4b8c2de42898592370213fc50f1b7109462f885ef08a906de6c48dbb097a36ca0b2d09308990456235844c81cf17c42f7804d08da113a061c9ff0c02044a037c4a91281011621880c301ce01140b28288808b01bc061824304a20ba4022847e81cf030c121825106fa01bc17480c7a1fe543a037c0c30486013c025837d018e0ba408a90d729d6011407389cf09da04f41bc92c52b8e1f9403781b7094e3a2454940c78186090c12840c39c120df405e80c3018e042c121804b139e196c13f8247039219741bd835906ff19143c4868e86f7013c025837d06f606fc0f282e90fca12542c084e286f729fc1bf42e7807607a43f9428b88f61524141c4872a1d07ee11d81fa80db1a9c03641198d6a45b207cd23d0cce0ed2043c03d010b3ddc042828305223e3a042ca171df5020e041828305223e52041cf6705163bf201ec431081200f41d287250362023c5198409082a104c0d1803b26aa0db406790cf043a072c0e481e9293e20ec74582f515624e5c173403d886200f40d88409011e11f40d18415216e29c201ec1b10812104c07c803b06da021c10d821d09ce10240d88415082603e41b6821d010a04c4047848303461bcc10d935508d200f41be8067126a15442b483bd06f648f439881710105021607c803d0c461fd420481b108260db410d9355011e120c519910f0aa215a41de837b010a527c8474085a72e021494984e10a65020e0b9896b0106451453a81e10002288408c811f240626c44e9960119b1188e20481b1082603e41b6821d043600ec04384e78ba23c8a195c32b09cd185619589888bf30cac50a45f786564e3a030c32b00c117a619589e083570cac0d540a5865602922efc32b120d0b8619582e089b70cac26d431586560c5213bc32b04ed04c6195813081570cac055408186560202115c32b04550f1e19583c68af30cac2bc45db865627c22e8c32b133d173e19589808b8b0cac3154581865616022dbc32b13ad16ae1958a5e825b0cac096459586561a822aec32b137113a619589a689bf0cac4b4427f865609fa123c32b048d123e195877a88ff0cac4ea445d865621fa1e8c32b12f10db6195875480db0cac0364365865622ba1a8c32b11590ce6195888e865b0cac382432386562212140c32b10f908a61958876841f0cac3c8420d8656137a093c32b024d044e19587fc81f30834247832b036208343f784090826044c42e8a3301f208a4107836507a2532c750420f865606c4887808f0812104c10783bc841b0cac0d884090826044c519808f221e083426d82df04520da42ca420d9d420cac20481b10826044c4678415007a28cc0478483065a443c0338281045204c41068323041f1574274420d86561cd420a837d077a0db4107820d0ff90a0616d94c0841f516c2b1852128aa0ce2089c1b1007a023c2b181b1011e120c519820f0502044c26b420f881206c42098415011e120c196820f1d1215a40d8837d00ce154456f8338865b019c49a81f909ba25445288b37189a314c04593450b56201462c408b966e315c6268a9118a500f619581b1007a022c218847f06a21c92045c03d220610240d883b3065a023c045801f2b4601543fa8523126a1172196c1b10862148c1a68483034616dc0b080090f9e13744a88083065a) (q (ReplayFast.packedGroup 6 0x1a4c322864702421d84a2f811321d248ec28381610b26118a090d2670aed041e34480ff0de204042b1837d09024dec32d893d0026058408382130faa130c09081612a4904861be937b055e24f4290834f06e2157409989aa820f0df40b0937b0abe24f41788273055e004c0838521015e07e40fa81cb0c3e3eb406485a115524042083c16106fa4deca92893c820303fc378837d26f60c7a07fc6f10dde03fc009801502020df4083937b05e1041e05782eb02bd04061be833081ff1bbc3f6859881c30384275879481c3004c4fa40afaaae1794aa6837d2c160c7a045c00d002e29fc2fe406f8486455c00989a9038e07e2035c06f020e048c070804b166e01ac5be82350202313c03984e5088205b4620823f28ce19fc6298c4d2612182440084b480df01ac5be81070202313c070804b166e01cc0918235239a214446f928109ee215447d885710821394220816d0e921d944f289e90ac6314c045954921aa242c2d180d7043a301c07f8405015e0cfc40494d102424c242be86f90a0a19bc33b8c5111ba230483481c30c1e3164364837a80d703840838101189e1d240258b3700d630dc0fd879c80d703840258567020e1d9441081b50cd201ac85b808a80d7041c0da86770cde19fc33480e105d6301c025856718a62cdc0918101189e1d244f2806b051a05a4611816f250601bc44688870d961b2447289310e9e47b42cb937282d3019c0b441b581c2012c59b856718a608f408381230202537c627416b88862332070c1070eca27bc62a81230202313c3a48773127224ec47f889b01c230dc0b58b372c023bfc5be844918a505ae62a8123020e040462787490eca27bc3b9893911fe013c5be816b0ac64fc4629416b98aa048c0838101189e1d243b289ef0ee624e4472804f16fa4efc220893b1136038461b886f1262434442c8c41286a125c03c8c4d03fe0a6c17495a3180e1af48cf82bb15e10386091834b01c2082c59b4123824605ac2b58b7c82d70e8c0834123820e11ac6208123186e0e540834123873e041a080c10702d630dc08083a107122df2080c1070202314c0b5954b186d0406083816b186e1544620855b16fa04040258485166d04062ad81070aa2310462a816b186e2df41d0810118461d840c08765073a09ac091874682d7040461185511882041c0b58b370096013c62a846d16fa19e422f893b10de01e414d829904d643dc1328c1282d7041c0b581b518a6156c23541b58aa2041c0b5846d088a31020b5c5511882041c2a78c53047a0cd42228c5482031544620810702022df40278b370276156c6294101820e1d2c620838f02d6315433c81010ee62cdc49d889b01c230dc1508c41020e0e3c0b58c550e9619e43b984a3126105ae083816b0806012c59b81db046a0f3c42882fb21a20a8c3eb880b100230dc62c82eb180e037416a82bd053a0a7c0da83d518550a8e083804b166e19fc839423f820e17ec404920508fa2cdc0258c54820f08fc59b81070417013c5be410784160df425d810718aa0a8c3a98c368547041c62a84bb0416315c1d68c2302d60df494784a085430ba4603423f84160df425d810718aa203462b823f095230da105c4bb020e082c61b830116fa0a84611838718aa038444c88ff0545082e1808b7d0976041c62a8c5704160ba41698c0684172cdc25d810718aa0c045be82a1184605ac406838b04150a8662b83850eae0a841bc821302ce12ec0838c550bf60c045be84af287a23ec42a8453180e0ba459b807308de093460944538976041c62a8c5705a70b4c25042a18976041c62a85fb06022df4257943d11fa247447b90d1070a203462b89e704d60a8459b82e9180e4af485f9163212219a46268c5911d617ccad142a18976041c62a85fb06022df4257943d11fa210447d8855070a315c3ab880d00e648549318103180e0824056846f1826129c62c919305b207ac150438586022df425d8975186d0c06180810709650c06ad58c56820f315c18084c10976012c59b823d020e181422985ff0fae31642d182eb180e0374824883d2baa43448ce8c2a820f13040258b3711fa21041c281068983012c59b807700e631042ba8b7c870b03741758c06860312ec61b896d060231343688c370976315c4f3887b0e8e130400a8757070a308a260cc3718ae0fcc1f58c590376304a180c04b166e037c25d8c371022315c1808b7d098215d462044c1902201dc9a244bd8c2e166225dcc570aca314a25ac5d718b111262b8844889530df41db83ad16fa308c039944a894f31546298eff11fa24748e089ef0cfa12862b48c4088bf117c23ecc53095e0cd2236c3a308922df2235c3a316f911266208449072b0e542b38c528893310462a86790eca11246208c550cf2013c59b83ab0762308c60980770276314c22f893b10de099414d445f85ee153c62744498d2a3f3a1cac04f166e111462a83950732304a222c23d05d6152c6034395a0963164404804f166e4a1447e891d0cf247021c4c40f0ac2315c1c483951846304c3b084d10e8d0ebe220906084a32e5c35b8b9e8457330435a8cbc834711148a8412f901205e2065d21b04a2460c02980ca81c739243dd8e468187112422f4011890e1e24919864501c61d040d183af0a2646342aa81ad275e04bc32b86cf009600442948521069e0c6494986f10186) (ReplayFast.packedGroup 6 0x201406e817880ff15a45e1402992f6090490f401d8ac60054b018bc317b619fc0258479011e00541758b8904a6153c5e9816b17a21b44907802901de3b8c0e99381152e16dc2794015802a00742b49010803b01fc5eb887b1771005600a80e300fe2f5c5dc896d003901fe025881f14d2005600a856500fd00565dc86ef02421df400a412197722f5c408804b16462f6cac495cc802b1a0c34389b7041a00545ee83dd175d01fe334804b16462ee411d8bdb0242155c03f857a82432ee4808815500962c8c11d8bdb25ce19a409082f082ab012c591823b17b64b9c44c88430cd2207c2b18bc3059a2f4436893a900d615ec3a181130f4e0fd45ee41219132210c44a886d00962c8c5e18479059a0a645e8826b14d9038e5e1804b011e38a423c802917b6206caa990b70aa60c8a014c67f1c89007602580290006120c00e40298052231c090950e805315a400385270a4a055496183250a3e14442b6833703822e5c65a8079005239046fa8e491bc2374407194f883830554323852507710556293852506b207040aa856d0aa64b0430c803f00ce14943168527006210acacf8337198a2e5c65a8ccb047250f447d88b508e6110c66195a30a1507062b285250a4e070419b8cc8838314945024155800e00c429385250aca147c4d08e5b066e0d640fc8155196a01ac133824903ba0b1c1dd41ad83f207020cdc0a905c503360cd81ad05b6087c43289f30c261a9c06641cf93b60dd20e3c6a30d4e083a0e2d3810b562a5c4d983fa8383294403541358eae17f2076c0c9008d02563a5921711f62224499835d05f649f43b7401f809e0254174801f2bb603b4154879b27ee04d204ac58f0096504c174801f01da070404a81c3a57a197c27941c18b1e0eb402586951d420ba400f81c1126a025495e81c315a6133c11341c185d20eb40258695012a4af40e041c3882a104c1b4833907a2136c27690b705e907061d5836306d20eb41d2825f109a15dc97c924713261424a2a81c1026a007c0858649148107067148173172a2d141768cba814b177c0528ebc836b013c2bf414b86ae052a021c1b10906010c00f803282df004409b41698f26048208fc659023d006e006801b003252cc4b3415583f2371c035414594da0b645584123ab06472a090c6472b71047e23d93fc81d31d94ae5822d00f241d2066c59905021a4a044c10f06d900d67218aed204d001e091803501d2010c28f8089000d010e24191ce800f147c02180e92786004c0918031000e149c06680650c3e07d412283d8800f001c07480350246010c29285270ad615a44cb82450b9d03a601a81230a4a00c4025804f021e0444003851f0f9e149c2b1856900de23b4af88097039203a44cb82e902420e941b1811e806b149401a92bf0906043c00ec01d010900d6502852715ea4afc00380350a3e158c28881450f9e198a0a2cee51f9a40847219027028a40aa098c48302c9048e068810f0246158c00341238a3e00d495f81f1055614943e7411fa57e231c01a80070062147c95f85690ad6158c08f84130781047e0218355019a047c4cb83bd06d60da419c83fb061a515400980430c3e270c0eb84e90429047e0218355019a004c08f95f113ee07d208fc35528aa05540f840cd8216026406640bb863604c419b40358a3e00d204bc415104900d601880970a224e8c2cd87ef006a1a9204bc0432a0252cc8c48511039d00d6ad1815e800f147c95f81f120ee184c01885250a4e147c28880070f9e076405d92bf0086268caf88097009604444698865251a00d204bc1d92786173c01a824511a6554c0e09241141d00d6802817f06161eec32084aa800f147c29287cf231241dc30c85110a3e010c187804313c602ec83b862f0a22147c2938525257e00c40b78035012e392c0038e55024637da04bc9e3006a07140b4803513c60a4c0158f5f1eca3d847a88f0b20a23d1c210811f0df2193c04b825b0be905be05d85110a3e149c29292bf008600c480289e302de001c0da8df71bf237f46f98deb1be2193c11041b582460aec70d412382460aec70a412386861be4836892711aa4b9409140079dd637646f18ddf1bca001c6ee416f81a201e413040bba57e124a044c5272be100d601a83c90b5e16b46a140359a760e0c6a9403188ee149405d852702de00c428f90770c5e06d401a8089006100d60e180351de23afc1498de6806b00d47b1898d1bf500d601a9351206a0a4c72941c39cb23dac1499036836b02ec28890248063147c28880bb204a11dc05d8031036a05bc086d0992a4d00c60b780bb021a3d6c0188ea90526375a018c5250176070c2938535021a05bc7ad84251bce39641a1811f0df2212401841c381763d8c0b7903505260a44729803d1fb102ee0868525058a3d7428f82c51eae144405d82c51eaa11dc83b862f0a4e00b49a88eb6817705bc28f85110a4a070c15c80bb058218e437c82c71eb23a84ad081c71df63d3c32884b6838f02a40e890388387144474d82c71ea906d69608611258d022623b90770c224b1c2aa810f011105be23b86470cb20c94349800d0aa64ac20b4cecb1d760aec776415f80861192099c1c90f61048e71f82bb1c21048623f81cb0af1041e5cf86b31745040626b8e8900d503fe1be80ff03d6543a07fc65b01fe1bc41be810126f624f437780af020e))))) (q (q (q (ReplayFast.packedGroup 6 0x28a0d6c0c301a206b2073c0d1049d027e010918d0cb60952010c52101ce0084240851312a20974240802112a2039c23d80c301a2027c4a280cf0082578a12ec47b09020bc406892290186027c4a288d081cf012c010847b09021e24322947d2b8e1484ad18951219a030a030c2611fe1008623d806124521e24322801301ce097c010947d2b460bd20f0c6c50293201c37540e780c2121c3c4864506fa0a2c8918e0880c31e24243806113f2039c1578e0881cf15ac549406184be0ddc24085290a420984073856b280210543c480130042191423484870a52448c290848104ba09840738513005a18ec21988a511e6227c1bf864b28fa11ec03087b7058a20a40168df51d6e3d0c7ab8f4f1df63d5495a81e108961702073c63b06360d241628eb71eae052478b402189021b8437786f10d0a039c34c802104c30b1479b40218c7614a42438469005a10cc451891300421484162886684bf121c3c48fd104be1bbc37889f90846432a12fc6452246432a12ec5950a4214a486681ac82770e9409d42558022543a116c6070459093e29285291d1206b2126c07308dd092612e89212afd091e2d8904e848720142d88e6a847f02b48f4423b8a223d520bec06f02fa04a211bc90f09e108b62098254836706cc3d48750840f2e7c1c58c9282830504546839a8387059c29f405b84f2016c0e1419d87560edc1258555033a208417589f906a220fc103422787f231ba0f5c1eb090e25f2111c09d055a52fc3bf959e812301bc04842218bc2553210ec23715764b9a10ac6c3101a4602065c1a70195083e7e082c5063908360d591b6836306c4047420baa5601bc91341ff815a019c0d140f1852a0a341b04047808e03c20fdc9af07f507c687281e7848a072c216806f03e9078e359902c834304e4adb4195882a00ca0bec04f03420654111417b800e1222037c00902c207bc0f38157253201bc22e817d02f60ef42b4801e83bb1c242fc408b811615ca0edc811144d075e501860d0e89074e11e854683a3201c55a41c184360caa053c55d014d06fe08790ce811f023c019416f890e05ba050c0a104c506ae08781aa82f3007c1eb40ab843a02aa040c21d010105ae00f940c81a7087406940bd817a091a041c083083102ae10880aa81030844040415585fe12720a8c30906e5023e00f808e827717e41ab4121809e0efa077c73d1e3502563d385cb0e3101fe16e82b30f4a044a014c80529610076ac6958e802b01fc00e8bdd002a0f9c5d7401581de2e2400e8bdd012a0ff403589b702420a9c00a85a32a56489c3ba8150802b00a45eb801d17ba00545ec809516460ff4035813b2b5a0bec0778b89048a08f435a860307f2574408c88fb172e1f6c36188892b0206343768bd117b62e9c07b87692756059c432413b824203bc5c4802917ae00745ee801517b20254591823d0b4240e408c86c309e22f42090c02917ae00745ee801517b2025459183fd00d61ad482e85a107f257445cb9581072103be0148bd7003a2f7400a8bd9012a2c8c35a86c5068a0f9c998829d175e41742d0409585d20254035801d17ba00545ec86b500522f5c5c4909107ce245c48c8baf21a224540e480ef17a2039491590bd053a2e9c82e83d32b6606342d0879717b62e5c38f872a81df0254035801d17ba0f9c5d781c90bee0254035801d17ba00545ec83e7175e0724022824f0d6a3f4419584312195025600e83fd17b900a60148563178500a600e8bdd00520fcc5dc4029803a2f7400a8bd900520df42b2854f17b62f4c3a486b5097d00a60148b23002a2f6400e8bdd012a01ac5b286b50166437204ac82326f500a6234802900ff2ee400e83f317b900a6411801f037d0076014806b003a0fc45dc401d802a2f6400e867b0cfa01fc5ed401d812a104c0778bdb049a0072077c01d002a2f64403809506fa20641d28ba70e9603bc1748b890d8a128c136886b122e24c414b86e50eda0aec38b836f0f2e1f22077c0ef150a2f5a077cb23012a0e945d3813b17861cf40774095812a4394b05806b17ae08cc00a8bd9101a54bc591812117b615a45e184792af623a49308b892b062f42090c0152a5e2c8c40c960b00d62f5c1198bd9101a19ec16787c90f9e2f543cb85a3138219c49bc921509162f442788b8881df00545ec856917b62c8c33d88192aaa01ac5b2880706fa0b3c3e487cf17aa1e5c2d185d717ae4c2c338937929be1b142458bd117a62bec5c440958e7a0072014d54f003b00a404a801d10322e5c077841307ee0f7c0358baf0f52487c8a481e3022503be40c937b01dd00a604a801d10322e5c132801517b200a40aa81210a5e1f14089848f0bb62f6c1de867b06ce161a090c01d172e3c6c0904155803a2e5caea812187be2eba077c3f700d5038e40c8f1b24261f2204ac7250fde2e5c1fb83df00d62ebc42f9240805320649bd952f01a100765cb83eb1771005600a8b97003a012c1ef83f7175e00a4035401d97ba00541fc8b96802b0054aa7873d00d60f944bd8bae802b012c00e80ef01c62f6c5918bd7002a0e945d3837d17ba202411e82eb08262e2413683e7175e04840b091010b460252090cbdd07fa01aa077c0e317b600745eb80151042012c591937b00d60bac0598b8901ba04ba071c01d17ae00540258b232b020ecc39b806b01c20bac5ee80b31712) (ReplayFast.packedGroup 6 0x4434a846913f229dc946950f21960f04090831b06b60c241628f5d1e2e0bcc3de88a680330b6413d8018806316440cd400781560d5a001c00700b6000c016c42b002d000e018804b010e000c01687250022024c4fc809d0de21bbc21180130dc2018402982eb05b600cc15982ef12f6432c1628f5d1bea3adc3de8089006e008c30686f9086e3d542c68200811311a49f4811f011201dc4cd4089844a2192019c9f900a60b6c00180110062012c04386f10dde108c34c81c7018600ca029c0030e4a0044018804b010e1bc437789f90846004c03e95db04461a64019cee308d200cc02f820080672284030802d0dc210cc451891321961aec1628088800727e439280310096000c15a820d00660bc4aed819d00a500ce01d809d00260bac16d80330c2a263c0f49168806f00dc7ab4031800e00c402dd02d00870b147ac4031806227e4392804b0086543c13a82c502123c9c07f8f22808700c44fc87250096115407f8a3480631c944fc885f009609c417882d9010a543c378845505060332003c007058a06ca003c725000e3adc0258008800f19a4003803100b6010c6fa40898f7a3d7202dc04b035608340f681e913f2022409784ef0c2900c60188f2726be109a01fc099043d00c633488c6800f3d5c01f806101463c9c00382891be9001e33480a31e4e109caa9800700ae0bac4108316800f19a4003803f00c200ec05180311eaa016c0cc804b14d2206c793808b030a0ccc8a7408b863e24f4519808a814719a40188f55000e00fc030805b2aa6012c0218df503560ad410684d303b24e8c012883b030a0652021c669051a3bec02186f31042028c178404383661b4ca4087d080633d5c2898030807f3d5c2928031800e06cc02586e11eba00dc030815f00623d3a01bcf5d027200dc04981d680631a6c5018016800f06cc334805b00961b8400380431bea50cc238815f007e3d3c75b80310a3e149434d84ad1eae3d743dd86bb1222235412c823a8087001c23485b4800f06cc33481992aa6012c107817f02be019caf58043000e149428f811b1e4e06b47ae8f57212e49943dd87691ade2de46bd849103b64d120dbc46908e206c472341b39eb619a40d98fd106521c949aa91ba83670a447ad405b8c6e016a0d6c81b25650546a668cf30ff626141be89f902ea012c15791db02a2066477182b30f56543a0d2c54f1a95067e5aa8b4f0b4e2d320cdc3211daa0cf41938f1282df005c2158067116650620b4c47b1f0d056e1798406829310ac450863b0c6a0044816413d95b61bb209bc1b3134904c635b87f081a717248d2409f91420044398408793f20244392405b8c623d6a00bc017007f149c0304019813a016a00bc061002e00fc29d8061002e000c0434017802e006404f40a9899a001a04fc0a32a1d006600b8061003208ec05280111eb613dc04f40a5992a028e16c89f88033005c0518c9505b2006415d84b0814701840b4805f858a432a01ac8c7002204f200ccfa50526384a00bc061026227e400b80190902325200cc01904f60bc42098415026e07040524017802e32545068017192a017c01a800d261d00d600c8017192a09ec02f805b0a4a00d202dc85f05e20e9c20a8112806b10fc3458093002e3254ad0948505c64b3c2658a51006a549402d85370a224a4a01acc1118420c2c3df803480bf003c04e819a802f006400980110c8e005c865805f001e0274054843f09b2145c05180d3050a027e0a48f5c80bf027c00c81c70561005e32389631b4e09ec897822f002e08a40e382ef24490066a8788c71b4e43fc00886470032017c1ac8481045e44bcade87570a99052675b8639005a3d549a8851f23a904f67ae8e49051e3f4a09bc36308261054514413180c200f40018539010904be41087ff0de504a606380b0823704c48db4107833e013c0d288b8818f1e4c06395ab0ad2079415b810700220d6419b801d039a0b64a8740c7903a1e4c20b8213020e0044063813d2b7a1d5c32d827d0032046c1ac854c82371e4c53340c7ab561e4c2b482b7018d04560379488820f041c1d9872503ca0022083c7932b5615bc094872481cf041c00a40d389ea3902061c6a90379028e7398f911d823e2c9808f92813f3b8c158407d8b0627e202ac017001e07ca029c04b1466134c26b883500aa014c2e891b6808f03447de4021923a1b0c0a440118a26008423d852513f2004429084d309ba0b94326402182de19143c485250a3a463400889f91dc61a5429080210e5a045408d84d28043195432b843d078900460108011009604da008c0110042463432a86210f123b8c290852903f257c4023865b022a1494322809f219a144c03e859b014629948bd82410aee05c41c080c3060e085c1a940a38c8a463431081150f123b8c29085292be2144c03e873d014615dc93386948147195c25c81b70d29011e2908046813f4634310861d0a4204543228a41008f14a44d140118042463432a86210f123b8c30e85210cae045429286450146144c532852902b60044378809f0e5a039c30495eb29b248a452080d3148e15dc06b8047079a47e405693c907d204bc57740e78f12008477180e720ca433475040e78a42039a0adc78900421a52051c021231a18843c48ee30c3a148408a85250c8a14a4289815b081a29048ff80a282b73b8c0d6815b20d2)) (q (ReplayFast.packedGroup 6 0x6d60018d1c81370fe4661403f837e4ecc04d803e8277137c09d414d974601cc08f4057891e320a02ac05705b24c3c17881b500a903f68c5943d0fba07f207cc679100e03e4491893b2b0e53ea07cc84510b6167410491b481c31d248e58209038100d6068872480331ccc01a80f901c200640dd40f9806a0ecc0e740358ad200d407c8019818e006207cc7330f9e147c39980fd11d60c54aab87cf134a268407c80350ada148c1f78813059e1e94275868b0aa60714a2a801d2192391465a867d199503f639989a513420df401a856d0f9e555c29183ef01fa168c3d4851f029a083c0ea8c2f07c2449c220895f172500d6399947f006903f639980fc806b00d416841e58c7e544a0d7c805048d03e60d780f883b7055c884412f800604ba0c2c5c703e102360ab808c828306140a040e98cfe03a20ebc44f022501d603a8410832f07b40cb41d5958e0d0457141cf800600620e6c0770185071e5ff83e717650706afc85dc837b06141f741b38cf24662083c10707dd06b66a080b7013101fe03f82ac8357000c0f5412b821e49bc08d4115888e024c095811483432f3c0cfc0730179004e8868012800b00149ec401f800a007a048c00501210676002819e833300143914047800a011a00ec00500390506002814081f3001411640cb800a032a009c01301f105960028164832f00141734193800a064a0cac013076900260028008830f004c22d417f800a274a0bec00526b905be0028a8c82d300143ba415f800a3c8a0adc00520ad054600293c28297004c30f4137800a4b8206ac01301a9033e00280ce81a30014068412f800a0bd2096c00512ed04a60028972824f00145954121800a2d0a08fc00516a904760028b44823700145a04111800a2d2a087c005169d042e0028b18804f004c01340ff800a2d6a07dc00516b903ae0028b1c819b001459f40c5800a2c92061c005165d02fe0028b74817b00145b540b9800a2c82058c00516e102960028b72814700145a4409f800a2d4204cc00516d102560028b16811700145a34089800a2cc2043c005165101f60028b1a80f700145964079800a2cea034c0051665018e0028b1480bf001459c405b800a2c7a029c0051679013e0028b76809700145934049a51a1a8c4b04035802612f2019c4d312ae1372011c0d704124aba00bc0170046553401980348047008c019c019002e00cc6ae954f2baa32f41ef8d1080670064122801707f232f40b0910107ce344200fd21f04821f3a00cc00505f1005e00280171a9e007c6ae87990032355440285a316ce08f40198d3f009257642c58d45091613c464480dd006d012600c8d55047a081401bc0b7048500ce2f18c47003e0ff46ae401f8bc2179462385a300323554290801f01a21c9200fc0331a42007ca974033809e103c89383ed07b60df467d8cbd1a2213aca5b4019806e35742eb80371aba205c8c38b670aca356c0198c470032348401b856702a20afc44a893311c221544498bcb0462005c6a781b91ac60ffc2a78d4902da127c1f6821d239a13e4ab882bd00d2037c1344037803234845648033803234848bd80328033572462383fd0172357200bc0371a42006400b8d5d22f6311c40b83ed08c232f201bc019002e564c6ae4017806e00642a78d490b86005c2b2804903e23482024cbcb1ab620040b683a103420c1201bc5670031008e00b8d5c8033008c69080191aba174c04a8035988e0fdc65e4019802e008c69080191aaa173433a81e726f62f2c2b787e31ab64e942528d488047008c019c3f31ab9008e2078d550b961e9c47a8d5b0a7a2f2c33a8994803300145b3401787fa311a002c725002e10ac00284310092006464a807d0065006600c800500223d7400b804b00921a5423480351d6e2494452890d1152213c44f8881105219a47ad8d97086237d41be803701261ef408e872900463c5c403860b0dea1bdc170847b083605a47a186c308a100d6002804b00921a54234801900223d7400b84311bea00bc7ad8035068e0c6c0ad4049800a1e4c0028431192a012400f80868093042c0028017085610c40248c9515fa122403183a900fa1e3433280bd00b501263c98004808b1bf437f827e806b05f4002401980321c92019c00506fa00cc0294019800a27e400c843100bd00160028431009237d403c8035146a0e5c1d18045005a018428a8a6f1ea9012651a828f011501160028a35008a061c0454045811228d2002c431000a231a00dc1ef1dd1001651a80450862006ca87804b01621c94088810b009e004c218802d00c228d401b803504ea027c35b808b002a02fc062800500f611ec41b81d50d2a04b40e74005800a012419d8027024e12aa00dc725022200b421882e92a1e027c95e91d10092006c256807b011710c46fa82c504e901ee016806101f605bc03d40899d6e10c41478de080fb0ba403e4087809602c44fc403793f2021c392810f006e006464a4037810e1e4c01b40878e4a012c01b810f118e543c09489f880b704dc3a84037806e016c00b842b05d21c9408788c7192a01f64c3801e80b70ba402595c700f900de01b804b009e2934029c9f905e20b6402983132a1d014e17882d901d6004c027804b032e0f041df8c950022571c3478659298e1c94088928d06220c240a540378e4a00ce08782f1002e184c027804b014a) (ReplayFast.packedGroup 6 0x4662035c0a72841002e406823d0c064cc4ae880b7209e23ec47b88f9120648543ee87db0d861b0435f915f11ce21d446282050412036406d8071098e132420f84710c6a026c06b8589093228ec461883100d6218c181800b0e05035e35788bb0931026e12b825b0595002e31a8471083e026c03582930596096c1e1800b01ae126445f88ab121a227c0f289250249035e2c484fd124e079204dc8c3125a12640f2858880d721cc152811a806f038c40683fd0d6a035c078823d039e046430193312ba204f447d88f911fa48541f387dd0d861b0435f863310aa222443a88c5123a01ac05b81af006e132406c807108e2026c08dc2930595026e21a82a480d701ac51c8c7b193a026c12280f710ca2adc0b381732b5615bcad9801506fa323c0c4832f06bd04663db85a304ce198c12281cb085a00240fa40f181c6035c04585b107fa022435a947707ce4d048cc88fb11fa04843ee86c30d8a222448e80a3019a03dc0e7824510ca059c55b81732b5615bcad9810b06fa046c078947281af1ad407183fd0f6e04641f381cf01ae02240908245027208e42b5810a827350f4a2b859f29e623ec05180cd0fba238491480f7128e110443281c30221046607183fd0f6e0464044811d0272042c0a3813902161ad48cc86790b09051e2d18673033904e635a880d264e23f448e951e81af034c07183e7027215bc06b85a30b4e079c1058c9e81af1ad406b413981c604e433d817282731ad4ae8902d00221d9a08cc6b501a6038c0e78119027205cc06b823b0f7e1dda09cc56f02d6062a08cc6b5039e0f9c071815701ae168c2d383072a56072c64f40d78bc640a2069c0e3047a034c61086b501ae04642d18139182a1ee411f86e88273038c0698c2101ae04642d191a707ce303208ccc21101a08f43018119242a1b0c60191b31829035e0698c210d6a038c406823d18321c849448119027a574447d88fd242a1d4436187170cd2238448e8c03182a19f455b8c1102e6251c91488eb182e11048f68c0a81a7038c40680b307fa054c0698ce5037216a484f81cf270a43cc09c8c8100ce053402880d704de56ac4a39229192e05cc66f8441071a051a069c15307fa126c0ba80d3194d05d60a983fd23f646cc640415387fa02cc0bb410f89160852071c1cf01c60df40cc8ceb021e31f40a9856f0349043e0cc8ceb01c60df40f8810f0d8a037484883e72076245c6508c1b21a24dec0e490df0fc6452a0a9c19919d6038c1be81532b962e741258175082e1f948ed82df07ce328425c81a587fa306a0ccc0e306fa0f8c00c95cb1739038e0f88199039e27e4392815b013a432c64a86b50022038c6754199833200f40b981a5197607c408780f9173906960b981f1007a32ec33c80670aaa336417b8939126e224448e847522ea55bc2208cd1245231f20ccc03d0331068601e8e22833f00f41f7418f8bce029c906418b803a391a0c3c0c7045101562eb8935039d00f6243803d010a15ac01e80548193045c51040a7aaaa073c2e9960b048a1484870910d014e100405480c900de00cc5098186814f48f488685d31032091421480a703ed052e008820e80ab01549b08ea080cb01940a5417783da047c6758aab19ad03d601586b5002d02f608580b316f5014603b811e805700ac6ac80510ace2f3a028c0510746357c01585651ab1014605e82350056356400b819f00a203d401590e51ab103d607a8d15005635640bb818b031e14342ec952a831f00ac6ac8253183d062e0cf8177031633041fb8c4a81eb067c07a81770342062e00b83b3031e062a0d0c0f502ee067c05e8235034a33fca1181a0834b00ac6ac80bd002e0eb46af960103490686660802b1ab233fc17e90fb2886352c2ac8d5e831702f411a801707660e946af8cff0cf641c20bbc19f017a08d40158d5900a2005a07ac19f037a388a028cd25101e25c40d2402b81ae068406b8bcf002e02f411e943d2bf623ec104885500560934660402b817a005c11e943d11fa210408195fb0412035c5e788fb10aa062c07a80512b02312c0ef802a81eb349406b8975179d035e2b68051817a005c6af823d00a219ec07e4051817a005c6af91511206226c1be867b07320bb4ae6877719822f3c692871700a200aca6e8c4a80a3168c05e83b100a2055c0fc81ff03b5014605e823d0bf6005c625805101ea02cc6a185551a9603840e0844101ae037ca778d46805702f4059802b1aa6076400b880d0e3643cc8af88fb0fd2262c1fb8209111256b466082fb031a33fc0cf8bcf2b56357c1c693aa8057076400b880d017a2b3456585a9138223ec47c88fd11c2218442080b3215643cc8af87e913160fdc09c80670056036406d8cc1031a33fc0cf8bcf24a605dc6a5874f09f64652001c003038d005e0018016820f000c08340e78006039a103c003040d025e00180968457000c1154241800609420c9c003032508ee0018a608463000c24a415b8006056a117c003282508b600195c68453000c34a41278006049a112c0031839088e0018bb2843b000c5c642178006334a109c00317c508360018c6a8403000c5fb40a58006029204fc003013d01e6001807883fb000c5cf41f38006336a0f8c00319cd07be0018b8283db000c67741eb80062efa0f4c00318c507560018c72838b000c63841bf80062ffa0ddc0031af1))) (q (q (ReplayFast.packedGroup 6 0x9143b2895520ba1ffc14e82db05b20b2c432828f050a059ca9990d9012e050c5d4403980460f9c8488bb1122e484482e400b8002002c01c80412b922f8201cc0012b922fc2005c4ad000204bc00583e707f22ec400e818d0289002e09784ad07f2002a012c001095a073c097802500722fe40c28bf307ce0fe45da801d031a01040a28be48083200c35b8248807300040e780252b02009a012c01b0aca00645fd401b980201545fc400b803a56c40a24001804602dc0978037004608f4012801b08d2002c0008028801700dc012801b00461c9435b91fd17ce02bc0358fd117be01bc2d28f5b1dd20cf4005401b8d6e008c8fe823d21ba2f12000c6b711fa247437388f9118a1c940ec823d0b620fe409e9029099218cc000801a804b1adc01b81d9095a00e42a886dd00461c94278922902d24d3cacb80a9019e018402081491dd23bfc47e8543123a409413a86e7036e009201cc037004608f401c804517de02bc0259557178e0cd45f6404b937a1adc01191fd006e08f4406846900d62fa42d2937f0262413c8af933111ee23e410280d901b601c43ed86c10d7e239c462858b0b12132431a80d6808b1adc011823d00520fe41f988fd003a2eec48e9581156e2fb201cc6b7004612b4022803911be23dc77f40458e4a48a40b4934f2562043201cc023006e11a401c85b109e2029cac18023047a03842b48c0080731adc8fe823d101a180c098904f22be4cc447c820901b2036c03887dd0d821afc43a88c501361324263863501ae122c1d78540806f12b401a4023804600d401b805b00460fc403140378046018c1fe80c30bc257541f280ea805f0f7c00e40238046007401780c30bca007c1ef80ea805f008c013c3f90039008e0e78023004e030c12281610bc644041f380ea804f0914ae785e728d6582c40c873b069a007c91e814f03f2057406a812f00920304079802680470054093802300aa030c01781852b0256c4025807b025e19ec3718145018900be011805501860fcc02d40238046553c061402382c2049c00a8087101a1adc2d883f300b60914ac0807b036602e41f380eb031a0724a9588e300fa173409b816908061d2c02590bb0f320e4c36186c5018a025483080f708ae060c432401d839e007449a85d9005e073c00e8935004601542b185d50ace039c00a8b9516f602d40fe402f803a15940b98023005e08942a79601182d00be00e856502e60154017854f006e07b400b81f3100203a201bc01d0aca05cc01195cb2c0203e465b40238046159400e4023803a073c0b9809f00aa047c33d802f030e008c0f1808a805f158c00e4023832200760e7812f003a008c10b801d013e038c01780192b5607b414381fc805f027c06f81731012074c9a2801700e600ba011c01d013e038c0118173003256ac0f681fd100a0ff403982252b66081c03a93bd002e251c0f94023803a027c0718023128e48a40f98441098a00be2b581fc8047007404f80e3002e560c4ae401d81c600bc00c8173006e0144011810b27e223f448e8039008a0334078801c808b00bc00c817301c600dc011810b27e223f448e81d0807300bc00c817301c600dc011810b27e223f448e88f71192434447d88e111fe073c04786b7011604b409480510d5a1ac4406811102fe05b43a493bf0882013405180cd080a1b140f0803929f60114335879710d21074a3588bd24560394917808929561a7a051ca372452028a011c051006e00bc00c8173011e038c11e80fd1dfe48fc47d88fd11c221040878241170a034c5cd8b990dba05cc3a4801d031e008c05e8104821f038c017801905da05ca07ec051006e00bc00c817301c60bb491f8173170a034c5cc89470039034e11e83ca80a30144017801902e6038c01b810b27e223f448e88fb10aa08e404786b70116034c07e81112b96473207ec12f01e3251c51b80a281a700640b9810b0256038c11c811d0aee482c0c087610d16144ca564051805e00640b9808f01c60b240d14037806e038c017801902e608f433d8050806f00dc2b5811c806f00bc00c817301c6034c0788089046600dc19a40f1811e1adc069808b005e00640b986792b9e179c91e8157002207e488682c3039e206421d40d381c600bc00c81730cf208f4028c0fd006f0df41f181ce805f023c01b80e3005e08ac164811f1dfe23f44208051020500be01b811f011e528406986b70d62038c23485e3087203c426e923900c202b4217889f14b2295408f8eff247e070447e8c8101b2036c42081550206045c017882681e3023ca508037023e034c2f180e319ae03c4056810f043103c601b811f01be0704071408f811e15ac071803701e2047c11e945719ae53cc3ee923f19022e8c047894719be05b409140f181e2168c0e790e12baa1e94392928d13f1023e07885a3011e00643e78011047640b2047c03701c6047c015808f02e619e4348408f81e2046401b802b039e014433e95ab0ade031c0478e56823300dc08f80d304cd03c601b80e302325744078811b003219f4015411b81e2038c08c823b2ba103c607181190c0623f448e93310d861af43ed87dd047a203490a80f1006e046c00c8ab702e5046e4068c8119ae333c8d98947245203dc6728cdf088241648e5848b0406162a08cc0f1006e047c04585e1205103c601b80e30016047c00c81730cf6) (ReplayFast.packedGroup 5 0x1c9404e800702b201fa00bc03926f9005600b8765045227e401189cf002a00e40e78163039e005416d801f06ca0ec40d4808102e2007200fc1cf002a0b6c12584d5011a001c01881dd00490056392802d013a0b6c01188c701220b7400b87650072073c20a8413000e005402482b304ee1fb400f83a528b6320c02a8576803f073c20a832d002e1d941de81d7006e007c39e80f48047008c0d383ee80470b6c011821f033d008e10d8211036200e401880ab06f21f9420b81ce802f008c00b8725004e032c01d804100620094008803f02ca00b43c287790ade083c01582f100b201742b0934e808305ac20440278e4a008c0138016805700e409a83c6804f073c01680c70012001c314928d089a028403680148047008c013822f0081009e0d88023845200e40424017802e008c2b2805501ea00e411480828047005c02a802b01ea073c00f8179004d005e00b8019039e00e407a802302d606ac041402381ea073c00fc039030e549a00bc043002e168c00f87d90f4e43840e7401f8086005c2d1801f0046344a021c03901ea08a402281cf07de020c1d88042808b03d42494043804e00aa00bcd570132005c30188fd123a08a402280430dcd01163348d570072325404c801700ce041c87980ad0326102c0d64031869e066c00e4015804a10542098014805f15ac0014015817604ec00e400180020052014c2450012001c00e8025006214848ab4007801201142b5804b0052001ca9582450bc614840b4804d031a0d5c4418865005e27e2026c1150039012e2a880448053001c014952a800f011401e800702be012a003c011004a1054209812f02be05f404989f9003a027401782dd143206341d88113000e07ea022c0452a56178c0cb818702d2012e4fc81091929011601f81870083325401cc15b13f100de01b822f1c5100de0a58024805f0b6c09740298a42009619b83590039002e6048c6f247e0752001c001002a002c0f785e3004a06fc1f981eb037e0fe40018133003900960008015001607bc2f1802480470f7caa6801c80170fc40f583fd004606fa000c001001606fc01b85e5004b007c111954f005d008e1fb83e5003a03bc111400b804600040058201047a02dc01485b10d72090c47c80dd01be231410e82370425002e0008055037e002c1fe81ee801757240e74001806e073c01286b7004602dc005800100aa2adc4908843020607342b1802a800304bc000800b17f6174c5f880250d6e008c05b8ab7091a24845f08843020601dc5e480a709e1002e01286b7004602dc00087b70016061401c8b8b156e246c49089191112210c43a810300820f9c5d8404180ce)) (q (ReplayFast.packedGroup 4 0xf9407d400f800215a4004856b001a002c91f80b30382037c007801707ca3212007cd6f05da2f9a006c1d507ca06d2005c5fb0012014c63a800b047a005c1e58c5e8017002c0294001801a0ff4000800f0ad215ac00d400f800200342b1803d002a01cc00780071f79005605f8019009d003e1f28d190032346a000c00107fa0032000c00f005e003c2b1812f0aa219ec2b58beb00022fec3a482210bc20074aea8399002e1dcc5f08021126d003e00685630aa2002401e83fd002a003a00fc009044200d200ac807028219ec1d180150162013c96b813f003a1cf478d83e501fd00561d1867b100e0fdc0399601003a068483883a51a01003e0dd80a507ee01cc00e8221008d00362b18009001a15ac5c0400d8012017c106855118c201ccb008c6d001a06841d98019044e0072006c81d001200e41be838b05ae3092004c725001a009c00e812f000e0024122801f005227e416d82dd013a0acc05d86a700ad0036097801508d2001c004802d03b20c6cac0800d002208b41188357004a228494683a513fa12ac0648318801b00344fc812f002a00f40038009048a00e416d8e8b02a2178c0fa95f10b660192006c12f002a00f40038017001200b4006800f01da27e4159861b0aa2119c0bd4027882a00a2011c015025d007e0e7881913f2) (q (ReplayFast.packedGroup 2 0x342001c7cf0f921a2c002851f2ab60fdc080400180021544004856b0ad2002c006800307fa071403c84a503d100360058001001215ac0b785690aa21ad4a2b800d07fa003c5bf8c5b2c023172007c00b000200341fe923f0012005c1f38c04801b002400583fd07ce01a2005c0010ad20024006800b001e) (ReplayFast.packedGroup 1 0x73c0118001000e1c92000c001003e001400088190012007409780170005001600087390a4a14840088819001200e4870819500261e9c22c87250066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31063 : (runProg 6 (evenMask 217) (s31063,get4 s31063 0) p31063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3894 := (m.poolC true [7] [16, 32] 0 1 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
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
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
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
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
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
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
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
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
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
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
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
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h22 h30 h40 h82 h84 h86 h88 h94 h104 h106 h108 h118
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31063 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u63 Z3265 63),Z7773,(R u1 Z5 1)⟩,⟨(R u15 Z729 15),Z4314,(R u15 Z729 15),(R u15 Z729 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5056,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2477 u44 44),Z6766,(R Z2477 u44 44),(R Z2477 u44 44)⟩⟩,⟨⟨Z178,Z3553,Z178,Z178⟩,⟨Z969,Z4478,Z969,Z969⟩,⟨(R u108 Z1858 108),Z5430,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2668,Z6973,Z2668,Z2668⟩⟩,⟨⟨(R Z375 u40 40),Z3763,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1239,Z4708,Z1239,Z1239⟩,⟨(R Z2105 u42 42),Z5639,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2932 49),(R Z7190 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z557 79),Z4004,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1397,Z4917,Z1397,Z1397⟩,⟨Z2313,Z5970,Z2313,Z2313⟩,⟨(R u108 Z3107 108),Z7354,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 Z3299 127),(R (R Z7819 u40 40) u104 104),(R u65 Z29 65)⟩,⟨(R u79 Z750 79),Z4360,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5114,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),Z6820,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u22 Z1026 22),Z4520,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z1906,Z5528,Z1906,Z1906⟩,⟨(R u113 Z2738 113),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z424 1),Z3831,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1291,Z4741,Z1291,Z1291⟩,⟨(R u108 (R u106 Z2174 106) 108),Z5714,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z2980,(R Z7228 u82 82),Z2980,Z2980⟩⟩,⟨⟨Z603,Z4052,Z603,Z603⟩,⟨Z1413,Z4977,Z1413,Z1413⟩,⟨Z2347,(R Z6218 u82 82),Z2347,Z2347⟩,⟨(R u63 Z3140 63),(R (R Z7454 u40 40) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3395,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z785 79),Z4398,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1765,Z5148,Z1765,Z1765⟩,⟨(R u49 Z2550 49),(R (R Z6863 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z282,Z3668,Z282,Z282⟩,⟨(R u22 Z1086 22),Z4568,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1944,Z5550,Z1944,Z1944⟩,⟨(R u63 Z2811 63),(R (R Z7061 u40 40) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z473,Z3874,Z473,Z473⟩,⟨(R u30 Z1307 30),Z4813,(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨Z2215,Z5759,Z2215,Z2215⟩,⟨Z3013,(R Z7257 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z634 15),Z4100,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1446 u84 84),Z5010,(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R Z2373 u42 42),(R (R (R Z6647 u40 40) u104 104) u118 118),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u30 Z3197 30),Z7631,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3452,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4428,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1813,Z5179,Z1813,Z1813⟩,⟨(R u113 Z2634 113),(R Z6901 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3719,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u88 Z1162 88),Z4620,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z1990,Z5577,Z1990,Z1990⟩,⟨Z2859,(R (R Z7145 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u106 Z504 106),Z3942,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1366,Z4855,Z1366,Z1366⟩,⟨(R u108 Z2278 108),Z5792,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u127 Z3063 127),(R Z7287 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u30 Z690 30),Z4148,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u30 Z1506 30),Z5032,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R u106 Z2391 106),(R (R Z6741 u40 40) u104 104),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u63 Z3247 63),Z7733,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u63 Z3270 63),(R (R Z7779 u40 40) u104 104),(R u1 Z15 1)⟩,⟨(R u15 Z735 15),Z4322,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5101,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2504 u104 104),(R (R Z6772 u40 40) u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩⟩,⟨⟨Z189,Z3575,Z189,Z189⟩,⟨(R u20 Z978 20),Z4494,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z1867 u104 104),Z5470,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2685,(R (R Z6994 u40 40) u104 104),Z2685,Z2685⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3771,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1262,Z4718,Z1262,Z1262⟩,⟨(R u106 Z2112 106),Z5659,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2947 113),(R Z7196 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z586,Z4016,Z586,Z586⟩,⟨Z1401,Z4957,Z1401,Z1401⟩,⟨Z2318,(R (R Z6075 u40 40) u104 104),Z2318,Z2318⟩,⟨(R u108 Z3111 108),Z7367,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩⟩,⟨⟨⟨Z35,Z3318,(R (R (R Z7828 u40 40) u104 104) u118 118),Z35⟩,⟨(R u79 Z757 79),Z4368,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5128,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z6839,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3641,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1064,Z4534,Z1064,Z1064⟩,⟨Z1922,Z5532,Z1922,Z1922⟩,⟨(R u113 Z2745 113),(R Z7034 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3847,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1295 30),Z4747,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z5721,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z2991 u42 42),(R Z7232 u82 82),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u108 Z607 108),Z4068,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1424,Z4987,Z1424,Z1424⟩,⟨Z2352,(R (R Z6267 u40 40) u104 104),Z2352,Z2352⟩,⟨(R u127 Z3154 127),(R (R Z7473 u40 40) u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨Z88,Z3412,Z88,Z88⟩,⟨(R u79 Z789 79),Z4406,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1782,Z5155,Z1782,Z1782⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6868 u40 40) u104 104),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩⟩,⟨⟨Z291,Z3680,Z291,Z291⟩,⟨(R u30 (R u22 Z1096 22) 30),Z4584,(R u30 (R u22 Z1096 22) 30),(R u30 (R u22 Z1096 22) 30)⟩,⟨(R Z1950 u40 40),Z5555,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2821 63),(R (R Z7075 u40 40) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R Z484 u42 42),Z3881,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1318,Z4818,Z1318,Z1318⟩,⟨(R u108 Z2225 108),Z5776,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3024 63),(R Z7262 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4116,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1492,Z5017,Z1492,Z1492⟩,⟨(R u106 Z2379 106),(R Z6714 u82 82),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z7653 u40 40) u104 104),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨Z146,Z3467,Z146,Z146⟩,⟨(R u22 Z882 22),Z4440,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1818,Z5186,Z1818,Z1818⟩,⟨Z2647,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z331 79),Z3735,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u88 Z1216 88),Z4640,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2001 u40 40),Z5582,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R (R Z7156 u40 40) u104 104) u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z513 15),Z3976,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1375,Z4866,Z1375,Z1375⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5812,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3086,(R Z7291 u82 82),Z3086,Z3086⟩⟩,⟨⟨Z706,Z4155,Z706,Z706⟩,⟨(R u30 Z1510 30),Z5042,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2398,(R Z6748 u82 82),Z2398,Z2398⟩,⟨(R u127 Z3251 127),Z7744,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u63 Z3274 63),Z7791,(R u65 Z21 65)⟩,⟨(R u79 Z742 79),Z4332,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1631 u24 24),Z5105,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2525 113),Z6785,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3613,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u20 Z985 20),Z4502,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1879,Z5517,Z1879,Z1879⟩,⟨(R Z2696 u84 84),Z7005,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨(R u88 Z393 88),Z3810,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1282,Z4728,Z1282,Z1282⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5669,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u113 Z2956 113),(R Z7201 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z591 u44 44),Z4032,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R u20 Z1405 20),Z4966,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨Z2330,(R (R Z6143 u40 40) u104 104),Z2330,Z2330⟩,⟨Z3115,(R (R (R Z7381 u40 40) u104 104) u118 118),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,(R (R (R Z7832 u40 40) u104 104) u118 118),(R u1 Z40 1)⟩,⟨(R u15 Z761 15),Z4376,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1734 u42 42),Z5136,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2542 49),Z6848,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u22 Z259 22),Z3649,(R u22 Z259 22),(R u22 Z259 22)⟩,⟨(R Z1072 u86 86),Z4542,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1930,Z5540,Z1930,Z1930⟩,⟨(R u22 Z2766 22),(R Z7041 u82 82),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u65 Z449 65),Z3858,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1299 30),Z4754,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u106 Z2182 106),Z5746,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3002,(R Z7237 u82 82),Z3002,Z3002⟩⟩,⟨⟨(R u108 Z611 108),Z4076,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1432,Z4998,Z1432,Z1432⟩,⟨Z2362,Z6537,Z2362,Z2362⟩,⟨(R u127 Z3165 127),(R Z7576 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3432,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u79 Z793 79),Z4414,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1788,Z5160,Z1788,Z1788⟩,⟨(R u49 Z2598 49),Z6878,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z297 u86 86),Z3686,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R Z1150 u24 24),Z4590,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1968,Z5562,Z1968,Z1968⟩,⟨(R u127 Z2840 127),Z7104,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u106 Z492 106),Z3886,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R (R Z1336 u82 82) u94 94),Z4823,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u108 (R u106 Z2270 106) 108),Z5781,(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨(R u127 Z3045 127),(R Z7268 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4132,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1496 u94 94),Z5021,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2383,(R (R Z6724 u40 40) u104 104),Z2383,Z2383⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R (R Z7671 u40 40) u104 104) u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3517,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R u20 Z924 20),Z4458,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1834,Z5190,Z1834,Z1834⟩,⟨Z2658,Z6917,Z2658,Z2658⟩⟩,⟨⟨(R u79 Z341 79),Z3745,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),Z4680,(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R Z2027 u104 104),Z5586,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u88 Z2903 88),(R Z7170 u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z539 79),Z3992,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1382,Z4890,Z1382,Z1382⟩,⟨(R u108 Z2286 108),Z5864,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R Z3095 u44 44),(R Z7305 u118 118),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R Z718 u94 94),Z4172,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u30 (R u22 Z1514 22) 30),Z5047,(R u30 (R u22 Z1514 22) 30),(R u30 (R u22 Z1514 22) 30)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6755 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),(R (R (R Z7752 u40 40) u104 104) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3294 127),(R (R (R Z7801 u40 40) u104 104) u118 118),(R u65 Z25 65)⟩,⟨(R u79 Z746 79),Z4352,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1659,Z5110,Z1659,Z1659⟩,⟨(R u113 Z2529 113),(R Z6791 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3618,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z4510,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z1897,Z5521,Z1897,Z1897⟩,⟨Z2700,(R Z7014 u118 118),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z408 1),Z3827,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1287,Z4737,Z1287,Z1287⟩,⟨(R u106 Z2170 106),Z5703,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2966,(R Z7223 u82 82),Z2966,Z2966⟩⟩,⟨⟨Z599,Z4044,Z599,Z599⟩,⟨(R u20 Z1409 20),Z4971,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2342,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2342,Z2342⟩,⟨(R u63 Z3127 63),(R (R Z7427 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u15 Z765 15),Z4387,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z1749 106),Z5144,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2546 49),(R (R Z6856 u40 40) u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨(R u22 Z267 22),Z3658,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u22 Z1082 22),Z4550,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1934,Z5546,Z1934,Z1934⟩,⟨(R u22 Z2773 22),(R Z7047 u82 82),(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨Z459,Z3863,Z459,Z459⟩,⟨Z1303,Z4764,Z1303,Z1303⟩,⟨Z2204,Z5752,Z2204,Z2204⟩,⟨(R u106 Z3008 106),(R Z7253 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z622 15),Z4088,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1441 u84 84),Z5003,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R Z2369 u42 42),(R (R Z6631 u40 40) u104 104),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3182,(R (R Z7614 u40 40) u104 104),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3437,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4419,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1797,Z5164,Z1797,Z1797⟩,⟨(R u113 Z2623 113),(R Z6883 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3701,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u88 Z1156 88),Z4608,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5573,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u127 Z2849 127),Z7131,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u106 Z500 106),Z3918,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R (R Z1340 u82 82) u94 94),Z4838,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u108 Z2274 108),Z5785,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u127 Z3056 127),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z671,Z4140,Z671,Z671⟩,⟨(R u30 (R u22 Z1502 22) 30),Z5026,(R u30 (R u22 Z1502 22) 30),(R u30 (R u22 Z1502 22) 30)⟩,⟨(R u106 Z2387 106),(R Z6731 u82 82),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3237 63),(R Z7683 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3539,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R Z964 u84 84),Z4468,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1848,Z5421,Z1848,Z1848⟩,⟨Z2664,Z6943,Z2664,Z2664⟩⟩,⟨⟨Z349,Z3759,Z349,Z349⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z4696,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2095,Z5608,Z2095,Z2095⟩,⟨(R u49 Z2920 49),(R Z7179 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z550 79),Z3996,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1392,Z4903,Z1392,Z1392⟩,⟨Z2295,Z5870,Z2295,Z2295⟩,⟨(R u108 Z3100 108),Z7339,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R Z722 u94 94),Z4182,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u30 (R u22 Z1518 22) 30),Z5052,(R u30 (R u22 Z1518 22) 30),(R u30 (R u22 Z1518 22) 30)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6761 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R Z7766 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u63 Z3266 63),Z7775,(R u1 Z6 1)⟩,⟨(R u15 Z731 15),Z4316,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5088,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2478 u40 40),Z6767,(R Z2478 u40 40),(R Z2478 u40 40)⟩⟩,⟨⟨Z180,Z3561,Z180,Z180⟩,⟨(R u20 Z972 20),Z4482,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R u108 Z1859 108),Z5441,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2678,(R (R Z6975 u40 40) u104 104),Z2678,Z2678⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3764,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1254,Z4710,Z1254,Z1254⟩,⟨(R Z2107 u42 42),Z5650,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2935,(R Z7193 u82 82),Z2935,Z2935⟩⟩,⟨⟨Z562,Z4006,Z562,Z562⟩,⟨Z1398,Z4918,Z1398,Z1398⟩,⟨Z2314,(R (R Z6003 u40 40) u104 104),Z2314,Z2314⟩,⟨Z3108,(R (R Z7355 u40 40) u104 104),Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 Z3300 127),(R (R Z7820 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z751 79),Z4362,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5118,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),(R (R Z6822 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u22 Z1027 22),Z4522,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨Z1918,Z5529,Z1918,Z1918⟩,⟨(R u113 Z2739 113),(R (R Z7021 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3832,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1292,Z4742,Z1292,Z1292⟩,⟨(R u108 (R u106 Z2175 106) 108),Z5715,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z2986 u42 42),(R Z7229 u82 82),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u108 Z604 108),Z4062,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u20 Z1414 20),Z4978,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2348,(R (R Z6226 u82 82) u118 118),Z2348,Z2348⟩,⟨(R u127 Z3151 127),(R Z7466 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3397,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z786 79),Z4400,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1770,Z5152,Z1770,Z1770⟩,⟨(R u49 Z2551 49),(R (R Z6865 u40 40) u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨Z284,Z3670,Z284,Z284⟩,⟨(R u30 (R u22 Z1093 22) 30),Z4572,(R u30 (R u22 Z1093 22) 30),(R u30 (R u22 Z1093 22) 30)⟩,⟨(R Z1945 u40 40),Z5551,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u63 Z2814 63),Z7069,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z481 u42 42),Z3875,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1308,Z4814,Z1308,Z1308⟩,⟨(R u108 Z2217 108),Z5760,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3018,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z643,Z4104,Z643,Z643⟩,⟨(R u30 Z1452 30),Z5012,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u106 Z2375 106),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3198,Z7644,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4432,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1814,Z5180,Z1814,Z1814⟩,⟨(R u113 Z2635 113),(R Z6904 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3721,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1168,Z4628,Z1168,Z1168⟩,⟨Z1996,Z5579,Z1996,Z1996⟩,⟨(R Z2880 u40 40),(R Z7150 u118 118),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u106 Z505 106),Z3950,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1369,Z4858,Z1369,Z1369⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5807,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3068,(R (R Z7288 u82 82) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u30 Z691 30),Z4152,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u30 Z1507 30),Z5033,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R u106 Z2392 106),Z6744,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3248 127),(R (R Z7734 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3271 63),(R (R (R Z7780 u40 40) u104 104) u118 118),(R u1 Z18 1)⟩,⟨(R u15 Z736 15),Z4324,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5102,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),Z6776,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3577,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z979 20),Z4496,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1871,Z5510,Z1871,Z1871⟩,⟨Z2690,Z6997,Z2690,Z2690⟩⟩,⟨⟨(R u88 Z382 88),Z3773,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1264,Z4720,Z1264,Z1264⟩,⟨(R u106 Z2115 106),Z5660,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2952 113),(R Z7198 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z587 u44 44),Z4018,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u20 Z1402 20),Z4962,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2319,(R (R Z6076 u40 40) u104 104),Z2319,Z2319⟩,⟨Z3112,(R (R Z7377 u40 40) u104 104),Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3320,(R (R Z7829 u40 40) u104 104),(R u1 Z37 1)⟩,⟨Z758,Z4370,Z758,Z758⟩,⟨Z1712,Z5129,Z1712,Z1712⟩,⟨(R u113 Z2539 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2539 113),(R u113 Z2539 113)⟩⟩,⟨⟨Z244,Z3642,Z244,Z244⟩,⟨Z1065,Z4536,Z1065,Z1065⟩,⟨Z1923,Z5533,Z1923,Z1923⟩,⟨(R Z2750 u118 118),(R Z7036 u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3848,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1296,Z4748,Z1296,Z1296⟩,⟨(R u106 Z2179 106),Z5723,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2992,(R Z7234 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z608,Z4070,Z608,Z608⟩,⟨Z1426,Z4988,Z1426,Z1426⟩,⟨Z2356,(R Z6342 u118 118),Z2356,Z2356⟩,⟨(R u127 Z3162 127),Z7483,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3417,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u79 Z790 79),Z4408,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1783,Z5156,Z1783,Z1783⟩,⟨Z2594,Z6870,Z2594,Z2594⟩⟩,⟨⟨(R Z294 u86 86),Z3682,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R u22 Z1099 22) u24 24),Z4585,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z1955,Z5556,Z1955,Z1955⟩,⟨(R u63 Z2826 63),Z7078,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z485 u42 42),Z3883,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1324,Z4820,Z1324,Z1324⟩,⟨Z2230,Z5778,Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R (R Z7263 u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4118,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1493,Z5018,Z1493,Z1493⟩,⟨(R u106 Z2380 106),Z6715,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3226 u94 94),Z7657,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3508,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z917,Z4448,Z917,Z917⟩,⟨Z1821,Z5187,Z1821,Z1821⟩,⟨Z2652,(R Z6914 u82 82),Z2652,Z2652⟩⟩,⟨⟨(R u79 Z334 79),Z3738,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u88 Z1217 88),Z4644,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2002 u40 40),Z5583,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7157 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z518 15),Z3978,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1376,Z4867,Z1376,Z1376⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5813,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨(R Z3092 u44 44),(R (R Z7292 u82 82) u118 118),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z708,Z4156,Z708,Z708⟩,⟨(R u30 (R u22 Z1511 22) 30),Z5043,(R u30 (R u22 Z1511 22) 30),(R u30 (R u22 Z1511 22) 30)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6749 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R Z7746 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3291 127),(R Z7792 u118 118),(R u65 Z22 65)⟩,⟨(R u79 Z743 79),Z4336,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u88 Z1649 88),Z5106,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2526 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨Z194,Z3614,Z194,Z194⟩,⟨(R u20 Z986 20),Z4504,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1880,Z5518,Z1880,Z1880⟩,⟨(R Z2697 u84 84),(R Z7007 u118 118),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u88 Z396 88),Z3813,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1283,Z4732,Z1283,Z1283⟩,⟨(R u108 (R u106 Z2165 106) 108),Z5670,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u113 Z2958 113),(R Z7215 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z593,Z4034,Z593,Z593⟩,⟨Z1406,Z4968,Z1406,Z1406⟩,⟨Z2338,(R Z6174 u82 82),Z2338,Z2338⟩,⟨(R u108 Z3117 108),(R (R Z7382 u40 40) u104 104),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3327,(R Z7838 u118 118),(R u1 Z42 1)⟩,⟨(R u15 Z762 15),Z4378,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1735,Z5137,Z1735,Z1735⟩,⟨(R u49 Z2543 49),(R (R Z6849 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u22 Z261 22),Z3652,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1074 u86 86),Z4544,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1931,Z5541,Z1931,Z1931⟩,⟨Z2767,(R Z7043 u82 82),Z2767,Z2767⟩⟩,⟨⟨(R u65 Z450 65),Z3860,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1300 30),Z4756,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u106 Z2187 106),Z5748,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u106 Z3003 106),(R Z7248 u82 82),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z612,Z4080,Z612,Z612⟩,⟨Z1433,Z4999,Z1433,Z1433⟩,⟨Z2363,(R (R Z6543 u40 40) u104 104),Z2363,Z2363⟩,⟨(R u127 Z3166 127),Z7577,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3433,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u79 Z794 79),Z4416,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1789,Z5161,Z1789,Z1789⟩,⟨(R u49 Z2610 49),(R Z6879 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3688,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R Z1151 u24 24),Z4592,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5563,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2841 127),(R Z7105 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u106 Z495 106),Z3894,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1337 u94 94),Z4824,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z5782,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u127 Z3049 127),(R (R Z7270 u82 82) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4134,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1497 u94 94),Z5023,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2384,Z6727,Z2384,Z2384⟩,⟨(R u63 Z3232 63),(R (R Z7672 u40 40) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3525,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z960,Z4460,Z960,Z960⟩,⟨(R (R Z1840 u40 40) u44 44),Z5191,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u20 Z2660 20),(R (R Z6925 u40 40) u104 104),(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨(R u79 Z343 79),Z3746,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z4684,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R Z2028 u104 104),Z5598,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2906 u104 104) u118 118),Z7171,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z543 79),Z3993,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1388,Z4898,Z1388,Z1388⟩,⟨(R u108 Z2287 108),Z5865,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3096 u44 44),Z7333,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z719,Z4176,Z719,Z719⟩,⟨(R u30 (R u22 Z1515 22) 30),Z5049,(R u30 (R u22 Z1515 22) 30),(R u30 (R u22 Z1515 22) 30)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6756 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3256 127),(R (R Z7753 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u127 Z3295 127),(R (R Z7802 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u79 Z747 79),Z4354,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5111,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),Z6792,(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3619,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u20 Z996 20) u24 24),Z4512,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1899,Z5522,Z1899,Z1899⟩,⟨(R u49 Z2706 49),(R (R Z7016 u40 40) u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3828,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1288,Z4738,Z1288,Z1288⟩,⟨(R u106 Z2171 106),Z5704,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2969,(R Z7224 u82 82),Z2969,Z2969⟩⟩,⟨⟨(R u108 Z600 108),Z4046,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1410,Z4973,Z1410,Z1410⟩,⟨Z2343,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2343,Z2343⟩,⟨(R u63 Z3128 63),(R Z7432 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3380,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u15 Z766 15),Z4388,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 Z1755 106),Z5145,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u49 Z2547 49),Z6859,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z269,Z3661,Z269,Z269⟩,⟨(R u22 Z1083 22),Z4552,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z1941,Z5547,Z1941,Z1941⟩,⟨Z2774,(R Z7049 u82 82),Z2774,Z2774⟩⟩,⟨⟨Z460,Z3864,Z460,Z460⟩,⟨Z1304,Z4765,Z1304,Z1304⟩,⟨(R Z2211 u44 44),Z5756,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3009,(R Z7254 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z631 15),Z4092,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1442 u84 84),Z5006,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2370 u42 42),(R (R Z6639 u40 40) u104 104),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3194,(R (R Z7615 u40 40) u104 104),Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3439,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4420,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1798,Z5166,Z1798,Z1798⟩,⟨(R u113 Z2624 113),(R Z6884 u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3703,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u88 Z1158 88),Z4610,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z1975 u118 118),Z5574,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u127 Z2850 127),(R Z7135 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u106 Z501 106),Z3922,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1341,Z4845,Z1341,Z1341⟩,⟨(R u108 Z2275 108),Z5786,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u127 Z3057 127),(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u30 Z679 30),Z4142,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R u30 Z1503 30),Z5027,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2388,Z6736,Z2388,Z2388⟩,⟨(R u63 Z3238 63),Z7684,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨Z163,Z3540,Z163,Z163⟩,⟨(R Z965 u84 84),Z4470,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u108 Z1852 108),Z5422,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u20 Z2665 20),(R Z6944 u118 118),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨Z353,Z3760,Z353,Z353⟩,⟨Z1235,Z4698,Z1235,Z1235⟩,⟨Z2096,Z5614,Z2096,Z2096⟩,⟨(R u49 Z2921 49),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z551 79),Z3998,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1393,Z4907,Z1393,Z1393⟩,⟨Z2300,Z5871,Z2300,Z2300⟩,⟨Z3101,Z7340,Z3101,Z3101⟩⟩,⟨⟨(R Z723 u94 94),Z4184,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u30 Z1519 30),Z5053,(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2454,(R (R Z6762 u82 82) u118 118),Z2454,Z2454⟩,⟨(R u127 Z3261 127),(R (R Z7769 u40 40) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u63 Z3267 63),(R (R Z7776 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u15 Z732 15),Z4318,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5090,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2479 u40 40) u44 44),Z6769,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩⟩,⟨⟨Z185,Z3564,Z185,Z185⟩,⟨(R u20 Z973 20),Z4484,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1860,Z5453,Z1860,Z1860⟩,⟨Z2679,(R Z6980 u118 118),Z2679,Z2679⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3765,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1259,Z4712,Z1259,Z1259⟩,⟨(R Z2108 u42 42),Z5653,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2940 113),(R Z7194 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z565,Z4008,Z565,Z565⟩,⟨(R u20 Z1399 20),Z4952,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2316,(R Z6022 u118 118),Z2316,Z2316⟩,⟨(R u108 Z3109 108),Z7359,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3316,(R (R (R Z7821 u40 40) u104 104) u118 118),(R u65 Z32 65)⟩,⟨(R u79 Z752 79),Z4364,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5123,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),Z6826,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3637,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1049,Z4524,Z1049,Z1049⟩,⟨Z1919,Z5530,Z1919,Z1919⟩,⟨(R u113 Z2743 113),Z7031,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z429,Z3837,Z429,Z429⟩,⟨(R u30 Z1293 30),Z4743,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z5716,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z2989 u42 42),(R Z7230 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z605,Z4064,Z605,Z605⟩,⟨Z1421,Z4980,Z1421,Z1421⟩,⟨Z2350,(R Z6230 u82 82),Z2350,Z2350⟩,⟨(R u127 Z3152 127),(R (R Z7471 u40 40) u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3399,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u79 Z787 79),Z4402,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1773,Z5153,Z1773,Z1773⟩,⟨(R u113 Z2569 113),(R (R Z6866 u40 40) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z286,Z3672,Z286,Z286⟩,⟨(R u30 (R u22 Z1094 22) 30),Z4576,(R u30 (R u22 Z1094 22) 30),(R u30 (R u22 Z1094 22) 30)⟩,⟨(R Z1946 u40 40),Z5553,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 Z2815 63),Z7072,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z482 u42 42),Z3878,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1312,Z4816,Z1312,Z1312⟩,⟨(R u108 Z2223 108),Z5765,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u63 Z3019 63),(R Z7259 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4108,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1490,Z5013,Z1490,Z1490⟩,⟨Z2377,(R (R Z6651 u40 40) u104 104),Z2377,Z2377⟩,⟨Z3209,(R (R Z7645 u40 40) u104 104),Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z139,Z3463,Z139,Z139⟩,⟨(R u22 (R u20 Z875 20) 22),Z4436,(R u22 (R u20 Z875 20) 22),(R u22 (R u20 Z875 20) 22)⟩,⟨Z1815,Z5183,Z1815,Z1815⟩,⟨(R u113 Z2636 113),(R Z6907 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3722,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1171,Z4632,Z1171,Z1171⟩,⟨(R Z1998 u40 40),Z5580,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R Z2881 u24 24),(R (R Z7154 u40 40) u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z506,Z3954,Z506,Z506⟩,⟨Z1370,Z4859,Z1370,Z1370⟩,⟨(R u108 (R u106 Z2280 106) 108),Z5810,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3071,(R Z7289 u82 82),Z3071,Z3071⟩⟩,⟨⟨Z693,Z4153,Z693,Z693⟩,⟨(R u30 (R u22 Z1508 22) 30),Z5034,(R u30 (R u22 Z1508 22) 30),(R u30 (R u22 Z1508 22) 30)⟩,⟨(R u106 Z2393 106),Z6745,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3249 127),Z7735,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u63 Z3272 63),(R (R Z7781 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z738 15),Z4326,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5103,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),(R Z6777 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3578,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u20 Z980 20),Z4498,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1873,Z5511,Z1873,Z1873⟩,⟨Z2694,(R Z6999 u118 118),Z2694,Z2694⟩⟩,⟨⟨(R u88 Z385 88),Z3774,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1265,Z4724,Z1265,Z1265⟩,⟨Z2135,Z5661,Z2135,Z2135⟩,⟨(R u113 Z2953 113),(R Z7199 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z588 u44 44),Z4020,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u20 Z1403 20),Z4963,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2326,(R Z6094 u118 118),Z2326,Z2326⟩,⟨(R u108 Z3113 108),(R (R Z7379 u40 40) u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3324,(R (R (R Z7830 u40 40) u104 104) u118 118),(R u1 Z38 1)⟩,⟨(R u15 Z759 15),Z4372,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1724,Z5134,Z1724,Z1724⟩,⟨(R u113 Z2540 113),Z6844,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z247,Z3644,Z247,Z247⟩,⟨(R Z1070 u86 86),Z4538,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1924,Z5538,Z1924,Z1924⟩,⟨(R u22 Z2757 22),(R Z7037 u82 82),(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u65 Z446 65),Z3849,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1297,Z4749,Z1297,Z1297⟩,⟨(R u106 Z2180 106),Z5724,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2998,(R Z7235 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u108 Z609 108),Z4072,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1427,Z4989,Z1427,Z1427⟩,⟨Z2357,(R (R Z6467 u40 40) u104 104),Z2357,Z2357⟩,⟨(R u127 Z3163 127),(R Z7484 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3418,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u79 Z791 79),Z4410,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1786,Z5157,Z1786,Z1786⟩,⟨(R u49 Z2595 49),Z6871,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨Z295,Z3683,Z295,Z295⟩,⟨Z1129,Z4587,Z1129,Z1129⟩,⟨Z1957,Z5557,Z1957,Z1957⟩,⟨(R u127 Z2834 127),Z7081,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u106 Z489 106),Z3884,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1330,Z4821,Z1330,Z1330⟩,⟨Z2241,Z5779,Z2241,Z2241⟩,⟨(R u63 Z3030 63),(R Z7264 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4120,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1494 u94 94),Z5019,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u106 Z2381 106),Z6716,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R (R Z3227 u94 94) u118 118),(R (R Z7669 u40 40) u104 104),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3510,(R u20 Z149 20),(R u20 Z149 20)⟩,⟨(R u20 Z922 20),Z4452,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1822,Z5188,Z1822,Z1822⟩,⟨Z2655,(R (R Z6915 u82 82) u118 118),Z2655,Z2655⟩⟩,⟨⟨(R u79 Z335 79),Z3739,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u88 Z1218 88),Z4648,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2024 u104 104),Z5584,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7168 u118 118),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z519 15),Z3980,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1377,Z4872,Z1377,Z1377⟩,⟨(R u108 (R u106 Z2284 106) 108),Z5814,(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3093,Z7295,Z3093,Z3093⟩⟩,⟨⟨Z712,Z4160,Z712,Z712⟩,⟨(R u30 Z1512 30),Z5045,(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6752 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R (R Z7750 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3292 127),(R (R Z7799 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z744 79),Z4340,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u88 Z1650 88),Z5107,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2527 113),Z6789,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3616,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u20 Z990 20),Z4506,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1886,Z5519,Z1886,Z1886⟩,⟨(R Z2698 u84 84),(R (R Z7009 u40 40) u104 104),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨(R Z401 u104 104),Z3823,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1285,Z4733,Z1285,Z1285⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5671,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z2961,(R Z7217 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z594,Z4036,Z594,Z594⟩,⟨Z1407,Z4969,Z1407,Z1407⟩,⟨Z2339,(R Z6198 u82 82),Z2339,Z2339⟩,⟨Z3119,(R Z7395 u118 118),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3335,(R Z7849 u118 118),(R u1 Z43 1)⟩,⟨(R u15 Z763 15),Z4380,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1736 u42 42),Z5138,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u49 Z2544 49),Z6850,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z262,Z3654,Z262,Z262⟩,⟨Z1075,Z4546,Z1075,Z1075⟩,⟨Z1932,Z5542,Z1932,Z1932⟩,⟨(R u22 Z2768 22),(R Z7045 u82 82),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z452 65),Z3861,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u30 Z1301 30),Z4757,(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨Z2189,Z5749,Z2189,Z2189⟩,⟨Z3004,(R Z7249 u82 82),Z3004,Z3004⟩⟩,⟨⟨Z618,Z4084,Z618,Z618⟩,⟨Z1436,Z5000,Z1436,Z1436⟩,⟨Z2364,(R (R Z6575 u40 40) u104 104),Z2364,Z2364⟩,⟨Z3175,Z7589,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3434,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z810,Z4417,Z810,Z810⟩,⟨Z1791,Z5162,Z1791,Z1791⟩,⟨(R u113 Z2621 113),Z6880,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R Z299 u86 86),Z3697,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R Z1153 u24 24),Z4600,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z1972 u104 104),Z5564,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z2846 127),(R (R Z7111 u40 40) u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z497,Z3898,Z497,Z497⟩,⟨(R Z1338 u82 82),Z4825,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5783,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R u127 Z3050 127),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4136,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1499,Z5024,Z1499,Z1499⟩,⟨(R u106 Z2385 106),Z6728,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u63 Z3233 63),(R Z7676 u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z159,Z3528,Z159,Z159⟩,⟨Z961,Z4464,Z961,Z961⟩,⟨(R (R Z1843 u40 40) u44 44),Z5192,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2661,Z6929,Z2661,Z2661⟩⟩,⟨⟨(R u79 Z344 79),Z3756,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4688,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2029,Z5599,Z2029,Z2029⟩,⟨(R u49 Z2914 49),(R Z7173 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3994,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1389,Z4899,Z1389,Z1389⟩,⟨(R u108 Z2288 108),Z5868,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨(R Z3097 u44 44),Z7334,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z720 u94 94),Z4178,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u30 Z1516 30),Z5050,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),Z7763,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 Z3297 127),(R Z7813 u118 118),(R u65 Z27 65)⟩,⟨(R u79 Z748 79),Z4356,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5112,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),(R Z6816 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3620,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1023,Z4516,Z1023,Z1023⟩,⟨Z1901,Z5523,Z1901,Z1901⟩,⟨(R u49 Z2707 49),(R (R Z7018 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3829,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1289 30),Z4739,(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨(R u106 Z2172 106),Z5706,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z2976,(R (R Z7225 u82 82) u118 118),Z2976,Z2976⟩⟩,⟨⟨(R u108 Z601 108),Z4048,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u20 Z1411 20),Z4975,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2344,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2344,Z2344⟩,⟨(R u63 Z3136 63),(R (R Z7446 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3392,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u15 Z767 15),Z4390,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z1756 106),Z5146,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2548 49),Z6860,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z275,Z3665,Z275,Z275⟩,⟨(R u30 (R u22 Z1084 22) 30),Z4556,(R u30 (R u22 Z1084 22) 30),(R u30 (R u22 Z1084 22) 30)⟩,⟨Z1942,Z5548,Z1942,Z1942⟩,⟨Z2806,(R Z7050 u82 82),Z2806,Z2806⟩⟩,⟨⟨Z470,Z3866,Z470,Z470⟩,⟨(R u30 Z1305 30),Z4767,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2212 u44 44),Z5757,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u106 Z3010 106),(R (R Z7255 u82 82) u118 118),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z632 15),Z4097,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1444 u84 84),Z5008,(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R Z2371 u42 42),(R (R Z6640 u40 40) u104 104),(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R u30 Z3195 30),(R (R Z7617 u40 40) u104 104),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3449,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4422,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1809,Z5170,Z1809,Z1809⟩,⟨(R u113 Z2632 113),(R (R Z6894 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3706,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u88 Z1159 88),Z4612,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5575,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u127 Z2852 127),Z7137,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z502,Z3934,Z502,Z502⟩,⟨Z1363,Z4848,Z1363,Z1363⟩,⟨(R u108 Z2276 108),Z5787,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨(R u127 Z3061 127),(R (R (R Z7277 u40 40) u82 82) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u30 Z688 30),Z4144,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u30 Z1504 30),Z5028,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2389,Z6739,Z2389,Z2389⟩,⟨(R u63 Z3241 63),(R Z7685 u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z172,Z3542,Z172,Z172⟩,⟨(R Z966 u84 84),Z4472,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z1853 108),Z5427,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u20 Z2666 20),Z6970,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨Z354,Z3761,Z354,Z354⟩,⟨Z1236,Z4700,Z1236,Z1236⟩,⟨Z2102,Z5615,Z2102,Z2102⟩,⟨(R u49 Z2926 49),(R (R Z7186 u82 82) u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z555 79),Z4000,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1394,Z4912,Z1394,Z1394⟩,⟨Z2302,Z5959,Z2302,Z2302⟩,⟨(R u108 Z3105 108),(R Z7341 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z727 15),Z4186,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u30 (R u22 Z1520 22) 30),Z5054,(R u30 (R u22 Z1520 22) 30),(R u30 (R u22 Z1520 22) 30)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6763 u82 82),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3263 127),Z7770,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u63 Z3269 63),(R (R Z7778 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u15 Z733 15),Z4320,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5093,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u108 Z2493 108),Z6770,(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R Z188 u84 84),Z3572,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u20 Z974 20),Z4490,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u108 Z1864 108),Z5464,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2684,Z6993,Z2684,Z2684⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3769,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1260,Z4716,Z1260,Z1260⟩,⟨(R u106 Z2110 106),Z5654,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2943 113),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z579,Z4012,Z579,Z579⟩,⟨Z1400,Z4953,Z1400,Z1400⟩,⟨Z2317,(R (R Z6074 u40 40) u104 104),Z2317,Z2317⟩,⟨Z3110,(R (R Z7363 u40 40) u104 104),Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R (R Z7827 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u79 Z754 79),Z4366,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5127,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),(R Z6827 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3639,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1063,Z4532,Z1063,Z1063⟩,⟨Z1920,Z5531,Z1920,Z1920⟩,⟨(R u113 Z2744 113),(R Z7032 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3842,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1294 30),Z4746,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5717,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z2990 u42 42),(R (R (R Z7231 u40 40) u82 82) u104 104),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u108 Z606 108),Z4066,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1423,Z4982,Z1423,Z1423⟩,⟨Z2351,(R (R Z6266 u40 40) u104 104),Z2351,Z2351⟩,⟨(R u127 Z3153 127),(R (R (R Z7472 u40 40) u104 104) u118 118),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3410,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u79 Z788 79),Z4404,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1774,Z5154,Z1774,Z1774⟩,⟨(R u113 Z2570 113),(R (R (R Z6867 u40 40) u104 104) u118 118),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z288,Z3675,Z288,Z288⟩,⟨(R u22 Z1095 22),Z4580,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z1948 u40 40),Z5554,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2820 63),Z7074,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z483 u42 42),Z3880,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1317,Z4817,Z1317,Z1317⟩,⟨(R u108 Z2224 108),Z5767,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u63 Z3023 63),(R Z7261 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4112,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1491,Z5015,Z1491,Z1491⟩,⟨Z2378,Z6713,Z2378,Z2378⟩,⟨(R Z3224 u118 118),(R Z7650 u118 118),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨Z141,Z3465,Z141,Z141⟩,⟨(R u22 Z881 22),Z4438,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1817,Z5185,Z1817,Z1817⟩,⟨Z2645,(R Z6909 u82 82),Z2645,Z2645⟩⟩,⟨⟨(R u79 Z328 79),Z3733,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1181,Z4636,Z1181,Z1181⟩,⟨(R Z1999 u40 40),Z5581,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z7155 u40 40) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z512,Z3970,Z512,Z512⟩,⟨Z1371,Z4865,Z1371,Z1371⟩,⟨(R u108 (R u106 Z2281 106) 108),Z5811,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3073,(R (R Z7290 u82 82) u118 118),Z3073,Z3073⟩⟩,⟨⟨Z702,Z4154,Z702,Z702⟩,⟨(R u30 (R u22 Z1509 22) 30),Z5035,(R u30 (R u22 Z1509 22) 30),(R u30 (R u22 Z1509 22) 30)⟩,⟨Z2394,(R Z6746 u118 118),Z2394,Z2394⟩,⟨(R u127 Z3250 127),(R (R Z7741 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u63 Z3273 63),Z7784,(R u65 Z20 65)⟩,⟨(R u15 Z741 15),Z4328,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1606,Z5104,Z1606,Z1606⟩,⟨(R u49 Z2524 49),Z6778,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z192 u84 84),Z3579,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u20 Z984 20),Z4500,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1874,Z5512,Z1874,Z1874⟩,⟨(R Z2695 u84 84),(R (R Z7002 u40 40) u104 104),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u88 Z391 88),Z3793,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1268,Z4726,Z1268,Z1268⟩,⟨(R u108 (R u106 Z2163 106) 108),Z5662,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u113 Z2955 113),(R (R Z7200 u82 82) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z590 u44 44),Z4028,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1404,Z4964,Z1404,Z1404⟩,⟨Z2329,Z6107,Z2329,Z2329⟩,⟨(R u108 Z3114 108),(R (R Z7380 u40 40) u104 104),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,(R (R Z7831 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u15 Z760 15),Z4374,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1733 u42 42),Z5135,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2541,(R Z6846 u118 118),Z2541,Z2541⟩⟩,⟨⟨(R u22 Z250 22),Z3647,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R Z1071 u86 86),Z4540,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1929,Z5539,Z1929,Z1929⟩,⟨Z2761,(R Z7038 u82 82),Z2761,Z2761⟩⟩,⟨⟨(R u65 Z447 65),Z3854,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1298,Z4750,Z1298,Z1298⟩,⟨(R u106 Z2181 106),Z5739,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u106 Z3001 106),(R (R Z7236 u82 82) u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u108 Z610 108),Z4074,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1430,Z4993,Z1430,Z1430⟩,⟨Z2358,(R Z6486 u118 118),Z2358,Z2358⟩,⟨(R u127 Z3164 127),(R (R Z7571 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3420,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u79 Z792 79),Z4412,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1787,Z5159,Z1787,Z1787⟩,⟨(R u49 Z2597 49),(R Z6872 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3684,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1141,Z4588,Z1141,Z1141⟩,⟨Z1959,Z5558,Z1959,Z1959⟩,⟨(R u127 Z2837 127),(R (R Z7100 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z491,Z3885,Z491,Z491⟩,⟨(R (R Z1335 u82 82) u94 94),Z4822,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5780,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R u63 Z3037 63),(R (R (R Z7265 u40 40) u82 82) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4130,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1495 u94 94),Z5020,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2382,Z6719,Z2382,Z2382⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z7670 u40 40) u104 104),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩⟩,⟨⟨⟨Z150,Z3515,Z150,Z150⟩,⟨(R u20 Z923 20),Z4456,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1828,Z5189,Z1828,Z1828⟩,⟨(R u20 Z2656 20),(R Z6916 u82 82),(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R u79 Z340 79),Z3742,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u88 Z1228 88),Z4676,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z2025 u104 104),Z5585,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u88 Z2892 88),Z7169,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z531 15),Z3990,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1381,Z4873,Z1381,Z1381⟩,⟨(R u108 Z2285 108),Z5837,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨(R Z3094 u44 44),Z7304,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z715,Z4168,Z715,Z715⟩,⟨(R u30 Z1513 30),Z5046,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6754 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R (R Z7751 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3293 127),(R (R Z7800 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u79 Z745 79),Z4348,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1655 u94 94),Z5109,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2528 113),Z6790,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3617,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R u20 Z992 20) u24 24),Z4508,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z1896,Z5520,Z1896,Z1896⟩,⟨(R Z2699 u84 84),Z7012,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z406,Z3826,Z406,Z406⟩,⟨Z1286,Z4736,Z1286,Z1286⟩,⟨(R u106 Z2167 106),Z5679,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2965,(R (R (R Z7220 u40 40) u82 82) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u108 Z595 108),Z4040,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u20 Z1408 20),Z4970,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2341,(R (R (R Z6205 u40 40) u82 82) u104 104),Z2341,Z2341⟩,⟨Z3124,Z7422,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3341,(R Z7852 u118 118),(R u1 Z44 1)⟩,⟨(R u15 Z764 15),Z4384,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1737 u42 42),Z5139,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2545 49),Z6852,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R u22 Z263 22),Z3656,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u30 (R u22 Z1081 22) 30),Z4548,(R u30 (R u22 Z1081 22) 30),(R u30 (R u22 Z1081 22) 30)⟩,⟨Z1933,Z5545,Z1933,Z1933⟩,⟨(R u22 Z2769 22),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨Z455,Z3862,Z455,Z455⟩,⟨Z1302,Z4759,Z1302,Z1302⟩,⟨Z2203,Z5750,Z2203,Z2203⟩,⟨(R u106 Z3007 106),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z621 15),Z4086,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1439,Z5002,Z1439,Z1439⟩,⟨Z2368,(R (R Z6603 u40 40) u104 104),Z2368,Z2368⟩,⟨Z3177,Z7596,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3436,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4418,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1796,Z5163,Z1796,Z1796⟩,⟨(R u113 Z2622 113),(R Z6881 u118 118),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z300,Z3699,Z300,Z300⟩,⟨(R Z1154 u24 24),Z4604,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5565,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u127 Z2847 127),(R (R Z7130 u40 40) u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u106 Z498 106),Z3902,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R (R Z1339 u82 82) u94 94),Z4836,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u108 Z2273 108),Z5784,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u127 Z3051 127),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z669,Z4138,Z669,Z669⟩,⟨(R u30 Z1501 30),Z5025,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u106 Z2386 106),(R Z6729 u118 118),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3234 63),Z7682,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3536,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z962,Z4466,Z962,Z962⟩,⟨(R u108 Z1846 108),Z5418,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u20 Z2662 20),(R (R Z6939 u40 40) u104 104),(R u20 Z2662 20),(R u20 Z2662 20)⟩⟩,⟨⟨(R u79 Z346 79),Z3758,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z4692,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2083,Z5606,Z2083,Z2083⟩,⟨(R u49 Z2917 49),(R Z7176 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z545 79),Z3995,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1390,Z4900,Z1390,Z1390⟩,⟨(R u108 Z2293 108),Z5869,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3099,(R (R Z7336 u40 40) u104 104),Z3099,Z3099⟩⟩,⟨⟨(R Z721 u94 94),Z4180,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u30 (R u22 Z1517 22) 30),Z5051,(R u30 (R u22 Z1517 22) 30),(R u30 (R u22 Z1517 22) 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6760 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R Z7764 u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u127 Z3298 127),(R Z7815 u118 118),(R u65 Z28 65)⟩,⟨(R u79 Z749 79),Z4358,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5113,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),Z6819,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3632,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1025 22),Z4518,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1905,Z5527,Z1905,Z1905⟩,⟨(R u49 Z2719 49),(R (R Z7019 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3830,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1290,Z4740,Z1290,Z1290⟩,⟨(R u108 (R u106 Z2173 106) 108),Z5707,(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z2978,(R Z7226 u82 82),Z2978,Z2978⟩⟩,⟨⟨Z602,Z4050,Z602,Z602⟩,⟨(R u20 Z1412 20),Z4976,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2345,(R Z6210 u82 82),Z2345,Z2345⟩,⟨(R u63 Z3138 63),(R Z7451 u118 118),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3394,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u15 Z768 15),Z4392,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1761,Z5147,Z1761,Z1761⟩,⟨(R u49 Z2549 49),(R Z6861 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z277,Z3666,Z277,Z277⟩,⟨(R u30 (R u22 Z1085 22) 30),Z4560,(R u30 (R u22 Z1085 22) 30),(R u30 (R u22 Z1085 22) 30)⟩,⟨Z1943,Z5549,Z1943,Z1943⟩,⟨(R u63 Z2808 63),(R (R Z7051 u82 82) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z471,Z3868,Z471,Z471⟩,⟨(R u30 Z1306 30),Z4799,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R Z2214 u44 44),Z5758,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u106 Z3011 106),(R Z7256 u82 82),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z633 15),Z4098,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R Z1445 u84 84),Z5009,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2372,(R (R Z6643 u40 40) u104 104),Z2372,Z2372⟩,⟨(R u30 Z3196 30),Z7629,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3451,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4424,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1812,Z5171,Z1812,Z1812⟩,⟨(R u113 Z2633 113),(R Z6899 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3716,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u88 Z1161 88),Z4616,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z1989,Z5576,Z1989,Z1989⟩,⟨Z2855,Z7139,Z2855,Z2855⟩⟩,⟨⟨(R u106 Z503 106),Z3938,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1364,Z4850,Z1364,Z1364⟩,⟨(R u108 Z2277 108),Z5788,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨(R u127 Z3062 127),(R Z7279 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,Z4146,Z689,Z689⟩,⟨(R u30 (R u22 Z1505 22) 30),Z5031,(R u30 (R u22 Z1505 22) 30),(R u30 (R u22 Z1505 22) 30)⟩,⟨Z2390,Z6740,Z2390,Z2390⟩,⟨(R u63 Z3243 63),(R Z7687 u118 118),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩⟩,⟨⟨⟨Z174,Z3543,Z174,Z174⟩,⟨(R Z967 u84 84),Z4476,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1854,Z5429,Z1854,Z1854⟩,⟨(R u20 Z2667 20),Z6972,(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R Z374 u24 24),Z3762,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1238,Z4704,Z1238,Z1238⟩,⟨(R Z2104 u42 42),Z5616,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2929 49),(R Z7189 u82 82),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z556 79),Z4002,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u20 Z1396 20),Z4913,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2312,Z5967,Z2312,Z2312⟩,⟨Z3106,Z7353,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z728 15),Z4188,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5055,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2476 u40 40) u44 44),Z6764,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3264,Z7772,Z3264,Z3264⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31063 ok31063)
