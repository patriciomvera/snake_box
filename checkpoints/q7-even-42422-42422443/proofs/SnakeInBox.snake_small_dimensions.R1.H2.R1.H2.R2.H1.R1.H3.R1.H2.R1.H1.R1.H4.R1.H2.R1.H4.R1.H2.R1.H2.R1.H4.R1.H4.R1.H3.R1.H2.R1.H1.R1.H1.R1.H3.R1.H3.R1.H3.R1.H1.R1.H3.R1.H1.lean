import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s33882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277139) (lf 111057922768904) (lf 57349)) (node (lf 57728185999397) (lf 5637767184) (lf 990899676335603748) (lf 57728185999397)) (node (lf 59929625468997) (lf 8855365002464456196160) (lf 1098992666073170000) (lf 59929625468997)) (node (lf 17181843694) (lf 1004411579695415334) (lf 17181843694) (lf 17181843694))) (node (node (lf 11476885643) (lf 3539327) (lf 828739304498331660) (lf 11476885643)) (node (lf 4094107699) (lf 1135017067730141212) (lf 9003001993354556440618) (lf 4094107699)) (node (lf 51133264076883) (lf 1080981565829988428) (lf 51133264076883) (lf 51133264076883)) (node (lf 140754200461496) (lf 936856481008582724) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 1761431) (lf 109964048228416) (lf 6567788569145960087572) (lf 1761431)) (node (lf 94905178124558541550600218) (lf 1117002670025932840) (lf 891813887195267128) (lf 94905178124558541550600218)) (node (lf 68725718491165) (lf 14965571592) (lf 68725718491165) (lf 68725718491165)) (node (lf 2105473) (lf 115455969452114) (lf 2105473) (lf 2105473))) (node (node (lf 778273) (lf 864776894657298448) (lf 945837291514511380) (lf 778273)) (node (lf 11953940561512599404548) (lf 9298239972726016966702) (lf 909834883848290372) (lf 11953940561512599404548)) (node (lf 7047274567) (lf 860278798225293332) (lf 7047274567) (lf 7047274567)) (node (lf 3162411) (lf 108856349065224) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597575) (lf 3490139) (lf 666609713080860684) (lf 1597575)) (node (lf 15772016811) (lf 136347495596048) (lf 990906273405468708) (lf 15772016811)) (node (lf 114912858267791) (lf 9150666030031676768320) (lf 1098999263142936668) (lf 114912858267791)) (node (lf 16846315731) (lf 1099000915765919782) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301739535) (lf 878294296783290396) (lf 8117450174931155845132) (lf 5301739535)) (node (lf 4093943829) (lf 1134992876326518812) (lf 882803390479368242) (lf 4093943829)) (node (lf 64327672045637) (lf 8043744299713359953998) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298289549712696230074) (lf 1004413780866187334) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107144219) (lf 131954818703472) (lf 801722103438393364) (lf 6107144219)) (node (lf 35738222026781) (lf 1080987067146436648) (lf 990893080339775544) (lf 35738222026781)) (node (lf 778319) (lf 114355585286152) (lf 778319) (lf 778319)) (node (lf 17248821441) (lf 120953527591004) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237135) (lf 1080956277062172688) (lf 801731996492808228) (lf 1237135)) (node (lf 127007486189767) (lf 1135007169977614390) (lf 990899677141106756) (lf 127007486189767)) (node (lf 13282196226605860044840) (lf 81370840555540) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3506487) (lf 846770192460890120) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630814725) (lf 3178861) (lf 801717702841630732) (lf 4630814725)) (node (lf 131403384971407) (lf 6862945485923151052828) (lf 134148204068900) (lf 131403384971407)) (node (lf 1513271052884099148) (lf 15034024020) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 136355885498596) (lf 122607492595762) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5435957261) (lf 109964250382376) (lf 936825694213242892) (lf 5435957261)) (node (lf 135802102669479) (lf 9150368779262130241576) (lf 7748569357542543196210) (lf 135802102669479)) (node (lf 66526426882133) (lf 1080983764853276756) (lf 66526426882133) (lf 66526426882133)) (node (lf 141304224719037) (lf 936859779543466058) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 51129237020685) (lf 963883583041880142) (lf 7674692292762348781588) (lf 51129237020685)) (node (lf 16980123837) (lf 900825490267832366) (lf 7674755365147364638780) (lf 16980123837)) (node (lf 942183) (lf 134148203995144) (lf 942183) (lf 942183)) (node (lf 3260681) (lf 846753699786227720) (lf 3260681) (lf 3260681))) (node (node (lf 352291) (lf 100060658843664) (lf 846774590507466788) (lf 352291)) (node (lf 50033081294923) (lf 123158725607482) (lf 990900776652734534) (lf 50033081294923)) (node (lf 68726792478797) (lf 107758515421220) (lf 68726792478797) (lf 68726792478797)) (node (lf 3227973) (lf 909828284765110280) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1188959098322862084) (lf 3449251) (lf 7231925394598193938444) (lf 1188959098322862084)) (node (lf 1369155863667130408) (lf 8855274910680699322396) (lf 936839988938145830) (lf 1369155863667130408)) (node (lf 63228026216531) (lf 1135043458961997944) (lf 63228026216531) (lf 63228026216531)) (node (lf 2039929) (lf 891816086688284732) (lf 2039929) (lf 2039929))) (node (node (lf 14161436819) (lf 1116999921649516590) (lf 1098955282677858316) (lf 14161436819)) (node (lf 106115288719529) (lf 864783492532666408) (lf 9003001997752602951730) (lf 106115288719529)) (node (lf 120410684874907) (lf 9298239994716249522262) (lf 120410684874907) (lf 120410684874907)) (node (lf 115457138689183988937637950) (lf 945870277333106768) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506840682645) (lf 1080981571400237142) (lf 891794095985967124) (lf 121506840682645)) (node (lf 869299194305118368) (lf 123156979875886) (lf 103361341489212) (lf 869299194305118368)) (node (lf 1876069) (lf 1004411577950584844) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 846758097832804360) (lf 3522845) (lf 3522845))) (node (node (lf 6715398561535624495238) (lf 963875879145439248) (lf 101160975794212) (lf 6715398561535624495238)) (node (lf 44535388921925) (lf 927851487286640704) (lf 111057922883658) (lf 44535388921925)) (node (lf 16175194287) (lf 122610311200804) (lf 16175194287) (lf 16175194287)) (node (lf 3375437) (lf 909834881834975240) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 90119) (lf 3359063) (lf 1098992666072973320) (lf 90119)) (node (lf 7046766601) (lf 136347495530512) (lf 909835981346619428) (lf 7046766601)) (node (lf 100344827939109294114947140) (lf 1080969471202066496) (lf 1098993765584666706) (lf 100344827939109294114947140)) (node (lf 17181843664) (lf 1004418176765280294) (lf 17181843664) (lf 17181843664))) (node (node (lf 1155085) (lf 107214866432016) (lf 7453331359479384997900) (lf 1155085)) (node (lf 4094058533) (lf 1080949679992700956) (lf 828760193877082162) (lf 4094058533)) (node (lf 51132995625029) (lf 1080983764853276748) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389615707) (lf 122608700555332) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642887) (lf 123158187761728) (lf 6567806583544469602324) (lf 14429642887)) (node (lf 103916399583387) (lf 1116985074618302504) (lf 909828287046959160) (lf 103916399583387)) (node (lf 123709890977949) (lf 105015306240008) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658034801) (lf 1099000918718709842) (lf 8658034801) (lf 8658034801))) (node (node (lf 188431) (lf 963856087935844368) (lf 9002956945263654748180) (lf 188431)) (node (lf 125357748953282) (lf 864791189650931766) (lf 8117504248913009967172) (lf 125357748953282)) (node (lf 16040911015) (lf 1004406080929234964) (lf 16040911015) (lf 16040911015)) (node (lf 3326251) (lf 5905874952) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597587) (lf 3277149) (lf 6936642381429482881036) (lf 1597587)) (node (lf 8633913991695749628042) (lf 1080981565829988368) (lf 115454627168292) (lf 8633913991695749628042)) (node (lf 131405532717199) (lf 13422461004) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 122606955855914) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 109964250284060) (lf 7453376395475658784780) (lf 13892706443)) (node (lf 11363464596172407341076) (lf 9298140883638609985564) (lf 7748524321546269409330) (lf 11363464596172407341076)) (node (lf 102762974726246480931749908) (lf 9298122896727891165262) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 68727329235005) (lf 122608834773062) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361555) (lf 5637767203) (lf 9002812830075578630164) (lf 10537361555)) (node (lf 68723570860061) (lf 9298239969427482083368) (lf 7305793462074738245692) (lf 68723570860061)) (node (lf 1827023) (lf 6376062984) (lf 1827023) (lf 1827023)) (node (lf 3195139) (lf 12818677864) (lf 3195139) (lf 3195139))) (node (node (lf 8191210140627507527822) (lf 837765192095219728) (lf 909818389160312868) (lf 8191210140627507527822)) (node (lf 8486466157489772093634) (lf 1080987068085960758) (lf 1098986069003403332) (lf 8486466157489772093634)) (node (lf 8255283307) (lf 1098959680724262932) (lf 8255283307) (lf 8255283307)) (node (lf 3440955) (lf 882803388063301640) (lf 3440955) (lf 3440955)))) (node (node (node (lf 107762072780933) (lf 3342701) (lf 891789696731217932) (lf 107762072780933)) (node (lf 1071961176664260750) (lf 756690504942682140) (lf 801732000116785190) (lf 1071961176664260750)) (node (lf 123709085573321) (lf 981902379933450326) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 105015306715186) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 1135014319756378152) (lf 9002947933666353479692) (lf 1204243)) (node (lf 9076653869361651925158) (lf 819747496258879528) (lf 936846586276347954) (lf 9076653869361651925158)) (node (lf 189124053770326) (lf 136354475212884) (lf 189124053770326) (lf 189124053770326)) (node (lf 1153060609606975676) (lf 111057050468426) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 85837127663781805736280084) (lf 1080977173353726030) (lf 846758100785922068) (lf 85837127663781805736280084)) (node (lf 532543) (lf 1008911881324724270) (lf 909830485801779260) (lf 532543)) (node (lf 1925349) (lf 76972189581324) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 936825693675814920) (lf 3244301) (lf 3244301))) (node (node (lf 1466531) (lf 1080963973643681808) (lf 936846584397053988) (lf 1466531)) (node (lf 99740291233317385855918146) (lf 963872580610654266) (lf 1098987168515031110) (lf 99740291233317385855918146)) (node (lf 13429734148749317144652) (lf 122608834625572) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3162439) (lf 101162317971464) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1188972292932182020) (lf 3219847) (lf 801717705391882252) (lf 1188972292932182020)) (node (lf 7717969971) (lf 864776895999770652) (lf 1098969576328855590) (lf 7717969971)) (node (lf 102158438002440724053245970) (lf 123159127375948) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528305946681) (lf 103360469073980) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 5704491029) (lf 123158390030390) (lf 828743699055018004) (lf 5704491029)) (node (lf 136901614297257) (lf 8043645199630836695080) (lf 846777890921480248) (lf 136901614297257)) (node (lf 9224371956933029609626) (lf 1117024664016584816) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105567) (lf 1004423677142073424) (lf 2105567) (lf 2105567))) (node (node (lf 103914386137229) (lf 123159933640794) (lf 9002902902068126203924) (lf 103914386137229)) (node (lf 1153027620231119008) (lf 1008919577906233390) (lf 103361341620284) (lf 1153027620231119008)) (node (lf 7047258149) (lf 1004418175020449804) (lf 7047258149) (lf 7047258149)) (node (lf 3522847) (lf 945837291111350280) (lf 3522847) (lf 3522847))) (node (node (lf 8486322024707295297670) (lf 1116998268757737488) (lf 882808885621522468) (lf 8486322024707295297670)) (node (lf 51132458688581) (lf 123158725656640) (lf 111057923014730) (lf 51132458688581)) (node (lf 16040911023) (lf 12818677796) (lf 16040911023) (lf 16040911023)) (node (lf 3457359) (lf 107759119400968) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 7248478216) (lf 77978150488493595035746308)) (node (lf 12349415590) (lf 981897974504865808) (lf 936859778536783908) (lf 12349415590)) (node (lf 1695823) (lf 1008923977160769600) (lf 1098993765584830546) (lf 1695823)) (node (lf 7718199347) (lf 990896932522786854) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887580933094851559428) (lf 113262784528400) (lf 846753702739410956) (lf 9887580933094851559428)) (node (lf 7852154917) (lf 1008919576698273820) (lf 7231970451485188653106) (lf 7852154917)) (node (lf 46734814781461) (lf 138553498501196) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980599019) (lf 107759119622212) (lf 16980599019) (lf 16980599019))) (node (node (lf 101165808402580) (lf 13423370316) (lf 765693307493105684) (lf 101165808402580)) (node (lf 138001260109979) (lf 123156577288232) (lf 9002947957855609290808) (lf 138001260109979)) (node (lf 123160135155868) (lf 107758515421192) (lf 123160135155868) (lf 123160135155868)) (node (lf 17249050865) (lf 14966128728) (lf 17249050865) (lf 17249050865))) (node (node (lf 1319063) (lf 819747494782369808) (lf 1098959680724205588) (lf 1319063)) (node (lf 1630279) (lf 109963377213494) (lf 945863679793578052) (lf 1630279)) (node (lf 1108016365720617126) (lf 1004413777510744084) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162419) (lf 134148203511816) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409359877) (lf 3195235) (lf 7674512144379207122956) (lf 1409359877)) (node (lf 1392780) (lf 1080983764853276688) (lf 120952453791780) (lf 1392780)) (node (lf 8781650092566125297806) (lf 131954818023500) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121131093) (lf 1004406082942500914) (lf 8121131093) (lf 8121131093))) (node (node (lf 927837190347636870) (lf 123155771580444) (lf 7674755338759085572108) (lf 927837190347636870)) (node (lf 1499191) (lf 6715398561528040243240) (lf 891810590002561074) (lf 1499191)) (node (lf 135804116164807) (lf 9298140911126400680014) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658288700) (lf 108858631249990) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627475) (lf 15033720908) (lf 7748461254658811691028) (lf 12550627475)) (node (lf 8389107741) (lf 819750795330633774) (lf 882808886963765308) (lf 8389107741)) (node (lf 1013431976714698912) (lf 122610311200776) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3285391) (lf 134148204068959) (lf 3285391) (lf 3285391))) (node (node (lf 1319069) (lf 95663149137936) (lf 990883183660941348) (lf 1319069)) (node (lf 8486466157489704943750) (lf 8043645209526441345082) (lf 909835983628353606) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 122606686879780) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 945853783786012680) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4765048839) (lf 3506545) (lf 76971719819276) (lf 4765048839)) (node (lf 7583686697) (lf 9297915703657241051164) (lf 7674692302657953431590) (lf 7583686697)) (node (lf 1080987069898670280) (lf 123159933681754) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16712130775) (lf 882806688410271800) (lf 16712130775) (lf 16712130775))) (node (node (lf 10134659219) (lf 109962840096803) (lf 990868890010189836) (lf 10134659219)) (node (lf 1515577) (lf 7084387486198430908456) (lf 945853785262669874) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 1008926177660452950) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056891) (lf 111063493050442) (lf 1056891) (lf 1056891))) (node (node (lf 86322065875085) (lf 119859854393428) (lf 7748515297854340235284) (lf 86322065875085)) (node (lf 1581247) (lf 109962840342574) (lf 936852083834486844) (lf 1581247)) (node (lf 1925351) (lf 801717705861644300) (lf 1925351) (lf 1925351)) (node (lf 3391763) (lf 76972793364488) (lf 3391763) (lf 3391763))) (node (node (lf 88859811084653856798556166) (lf 102259682131984) (lf 97863514603556) (lf 88859811084653856798556166)) (node (lf 99740291233317385788735498) (lf 1008919578711539770) (lf 936859780147445834) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 115461539381284) (lf 1957999) (lf 1957999)) (node (lf 3293511) (lf 909830483788398600) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2885902347) (lf 3473789) (lf 9002812825677532119052) (lf 2885902347)) (node (lf 63225878437907) (lf 9150449837458353291292) (lf 1098969576328986662) (lf 63225878437907)) (node (lf 120410953375891) (lf 117653516222540) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445950812216) (lf 122608163815484) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85771907383428) (lf 107214866579514) (lf 909808493555646484) (lf 85771907383428)) (node (lf 16711688377) (lf 9298023796645367906344) (lf 7453367412465659838520) (lf 16711688377)) (node (lf 68725718605909) (lf 12818677855) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056415) (lf 122609506025552) (lf 2056415) (lf 2056415))) (node (node (lf 6936696433977169445004) (lf 131956429054064) (lf 909808495569223700) (lf 6936696433977169445004)) (node (lf 680003) (lf 1135002771931168814) (lf 7674737355146901635140) (lf 680003)) (node (lf 7852564549) (lf 105012756545548) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 81371108376584) (lf 3260709) (lf 3260709))) (node (node (lf 57727112241189) (lf 13422460944) (lf 990895278289027108) (lf 57727112241189)) (node (lf 51132458688525) (lf 927847081589702720) (lf 990906273405534288) (lf 51132458688525)) (node (lf 62129856946281) (lf 134148203995172) (lf 62129856946281) (lf 62129856946281)) (node (lf 3211601) (lf 108858631045128) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335429) (lf 3359067) (lf 1098999263142838280) (lf 1335429)) (node (lf 10994736874783047434250) (lf 1135020364117164048) (lf 111057922768932) (lf 10994736874783047434250)) (node (lf 114912858300615) (lf 9298140903429819285568) (lf 7248609368) (lf 114912858300615)) (node (lf 16443662547) (lf 122606687420454) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537246859) (lf 15033720848) (lf 7453367388276404027404) (lf 10537246859)) (node (lf 7852236857) (lf 981870486714220572) (lf 846774593728774194) (lf 7852236857)) (node (lf 51133264076821) (lf 963883575726997582) (lf 51133264076821) (lf 51133264076821)) (node (lf 16846315707) (lf 1098986074036666436) (lf 16846315707) (lf 16846315707))) (node (node (lf 12349341846) (lf 117661167542358) (lf 7305712375291212873748) (lf 12349341846)) (node (lf 9224227824150619963546) (lf 1008923975550156840) (lf 990893079266000952) (lf 9224227824150619963546)) (node (lf 138553499295900) (lf 122608834625544) (lf 138553499295900) (lf 138553499295900)) (node (lf 17249018081) (lf 134155384815704) (lf 17249018081) (lf 17249018081))) (node (node (lf 1269911) (lf 92364077334544) (lf 81371109064724) (lf 1269911)) (node (lf 12027736546106338197510) (lf 1080973873946427446) (lf 9002956971651933814852) (lf 12027736546106338197510)) (node (lf 13282196226605860044900) (lf 81370236518420) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359031) (lf 990883183660941320) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3211625) (lf 666609717912698892) (lf 2483134469)) (node (lf 1433647) (lf 1117024657037197328) (lf 120953259130916) (lf 1433647)) (node (lf 62127843434573) (lf 123159128375374) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104933028069) (lf 1004411580500721714) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 18143082815497) (lf 1116999920441557020) (lf 909804097522712588) (lf 18143082815497)) (node (lf 101717107957927) (lf 783718699239850024) (lf 909824987169898546) (lf 101717107957927)) (node (lf 999917328870719638) (lf 9298239990318203011150) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105067245789) (lf 122608834936902) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698373275) (lf 136352529055820) (lf 9002839851673342902292) (lf 14698373275)) (node (lf 12685107357) (lf 837765193303277614) (lf 9002893916859104002108) (lf 12685107357)) (node (lf 843877) (lf 12818677768) (lf 843877) (lf 843877)) (node (lf 3457287) (lf 666609712007053320) (lf 3457287) (lf 3457287))) (node (node (lf 1843361) (lf 1116988373152940048) (lf 828755793682972708) (lf 1843361)) (node (lf 13490503876) (lf 9298023806540972556346) (lf 9002956972751445442630) (lf 13490503876)) (node (lf 15772246187) (lf 122607492284452) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 97863783038984) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 3277173) (lf 1098955282677268492) (lf 11208417415)) (node (lf 4362412049) (lf 8855256896282189807644) (lf 9002857875967457067046) (lf 4362412049)) (node (lf 1080987069898670280) (lf 136354475868280) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577781975) (lf 122607895248952) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013723795) (lf 963877534318641198) (lf 990868891083964428) (lf 12013723795)) (node (lf 66524816023607) (lf 8855274917277769089064) (lf 97863783350322) (lf 66524816023607)) (node (lf 121510733439131) (lf 1080987070233444438) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007727) (lf 111057922941002) (lf 1007727) (lf 1007727))) (node (node (lf 121506572230797) (lf 136352529055828) (lf 882786898073387028) (lf 121506572230797)) (node (lf 1581121) (lf 123158725509166) (lf 945859283089244220) (lf 1581121)) (node (lf 1990891) (lf 1004406080392364044) (lf 1990891) (lf 1990891)) (node (lf 3326229) (lf 747678904554258440) (lf 3326229) (lf 3326229))) (node (node (lf 127005338443943) (lf 109964048203792) (lf 882806686598234148) (lf 127005338443943)) (node (lf 981897982089117834) (lf 1008926175781404730) (lf 945866979670638666) (lf 981897982089117834)) (node (lf 7449731119) (lf 6376063012) (lf 7449731119) (lf 7449731119)) (node (lf 3244363) (lf 990895278289027080) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11476770955) (lf 3383707) (lf 7748461250260765179916) (lf 11476770955)) (node (lf 1089973376620322978) (lf 109961632448540) (lf 882798992432857130) (lf 1089973376620322978)) (node (lf 981902380672499858) (lf 136347495596108) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153058410315284664) (lf 891820484734795844) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5838921751) (lf 981891933633462330) (lf 990873288056274964) (lf 5838921751)) (node (lf 33539064487979) (lf 963880282695057448) (lf 8117450199120411656248) (lf 33539064487979)) (node (lf 68725718605853) (lf 81370235961352) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023615) (lf 990907373118521426) (lf 2023615) (lf 2023615))) (node (node (lf 8117414155484147122316) (lf 1135043458626453624) (lf 8117504222524730900500) (lf 8117414155484147122316)) (node (lf 1728707) (lf 1080987067549089838) (lf 7674755369545411149892) (lf 1728707)) (node (lf 16376438980) (lf 122604942622732) (lf 16376438980) (lf 16376438980)) (node (lf 3211559) (lf 97859890610184) (lf 3211559) (lf 3211559))) (node (node (lf 3825541157) (lf 131954818023440) (lf 909834881834975268) (lf 3825541157)) (node (lf 44535388872717) (lf 1080969471202000960) (lf 990906274210873424) (lf 44535388872717)) (node (lf 8657969257) (lf 860290894061338662) (lf 8657969257) (lf 8657969257)) (node (lf 3342673) (lf 945866977925742600) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 90117) (lf 3293523) (lf 1098989367538040840) (lf 90117)) (node (lf 57727112224777) (lf 119852807847952) (lf 107759119400996) (lf 57727112224777)) (node (lf 51132458639373) (lf 963875879145603136) (lf 1098992666073202768) (lf 51132458639373)) (node (lf 16175186128) (lf 909832139229970470) (lf 16175186128) (lf 16175186128))) (node (node (lf 13624369291) (lf 107212852920336) (lf 9002839847275296391180) (lf 13624369291)) (node (lf 3825623077) (lf 927827290380402716) (lf 1098971775352274986) (lf 3825623077)) (node (lf 48933972369477) (lf 1117010363385823308) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056315) (lf 945863680263340100) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 109964250579008) (lf 7231871355800711905300) (lf 12282159251)) (node (lf 103916399648939) (lf 1135017068535447592) (lf 891813888537444408) (lf 103916399648939)) (node (lf 12839492372788973043788) (lf 105014500835336) (lf 12839492372788973043788) (lf 12839492372788973043788)) (node (lf 8658067577) (lf 122609640243282) (lf 8658067577) (lf 8658067577))) (node (node (lf 221207) (lf 109961631989776) (lf 8117513229723985657876) (lf 221207)) (node (lf 11953940565910645915652) (lf 837769591349788726) (lf 909834884116725828) (lf 11953940565910645915652)) (node (lf 7047274535) (lf 765693306889125908) (lf 7047274535) (lf 7047274535)) (node (lf 3195179) (lf 111055640756232) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1204363) (lf 3539291) (lf 6272559594774731063308) (lf 1204363)) (node (lf 12550758539) (lf 138546787287056) (lf 114356189265956) (lf 12550758539)) (node (lf 131405666967695) (lf 9298239982621621616704) (lf 1098999263142969436) (lf 131405666967695)) (node (lf 16846315699) (lf 860285396771553322) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154239499) (lf 783715955829489692) (lf 882782499758440460) (lf 3154239499)) (node (lf 7852236837) (lf 8043744272225569259548) (lf 882803390747803698) (lf 7852236837)) (node (lf 51132995510293) (lf 1008923978100293710) (lf 51132995510293) (lf 51132995510293)) (node (lf 2072701) (lf 945864779774967878) (lf 2072701) (lf 2072701))) (node (node (lf 3959644179) (lf 136352865214584) (lf 8117369114535909539860) (lf 3959644179)) (node (lf 68723839311931) (lf 1117015864165466152) (lf 9003002001051137835064) (lf 68723839311931)) (node (lf 1843423) (lf 115461539381256) (lf 1843423) (lf 1843423)) (node (lf 9482761497348356702400) (lf 122610311331932) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1564823) (lf 1116985074618007568) (lf 846767993437601828) (lf 1564823)) (node (lf 127008023060679) (lf 1080963973643927606) (lf 990899677409542212) (lf 127008023060679)) (node (lf 13282196226605860028456) (lf 122605479460884) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522871) (lf 1098971775351734280) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000375941) (lf 3195245) (lf 828739301008506892) (lf 10000375941)) (node (lf 131403384938639) (lf 7084306414808068325404) (lf 134148204101668) (lf 131403384938639)) (node (lf 1513254010252525584) (lf 131954818023508) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 138554908754148) (lf 105015306682418) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 2214731785) (lf 107213658619944) (lf 8117504218126684389388) (lf 2214731785)) (node (lf 100617327796375) (lf 9297942731852075089960) (lf 936846584934170674) (lf 100617327796375)) (node (lf 1549304248486510676) (lf 1117012562409111636) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 141304224522429) (lf 1004417079669555274) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 51131384569877) (lf 981897981551394894) (lf 7748479269057321205780) (lf 51131384569877)) (node (lf 139101174472861) (lf 864786791067549742) (lf 7748542341442337062972) (lf 139101174472861)) (node (lf 942115) (lf 134155384815624) (lf 942115) (lf 942115)) (node (lf 3293449) (lf 882782497342062600) (lf 3293449) (lf 3293449))) (node (node (lf 417827) (lf 100061195714576) (lf 882803388063301668) (lf 417827)) (node (lf 58829174317131) (lf 1080973874214862906) (lf 990900776921169990) (lf 58829174317131)) (node (lf 68727060930637) (lf 122608700391460) (lf 68727060930637) (lf 68727060930637)) (node (lf 3260741) (lf 101160975794184) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9740061023700435124228) (lf 3506553) (lf 7305712370893166362636) (lf 9740061023700435124228)) (node (lf 1369155862459121680) (lf 9297996768450533867548) (lf 936839989206581286) (lf 1369155862459121680)) (node (lf 50033618214931) (lf 113255335444556) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528440295513) (lf 1004411581171810364) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 7748434236364146507923) (lf 1135002774548742190) (lf 747678904554389524) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 7600923341861002149928) (lf 97863783481394) (lf 12953526455)) (node (lf 9224371956933029675210) (lf 1080987070501879898) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105595) (lf 114355585351760) (lf 2105595) (lf 2105595))) (node (node (lf 103914654638221) (lf 1117010368419266646) (lf 8117459186528457113620) (lf 103914654638221)) (node (lf 1153027620231151800) (lf 1080959575597350958) (lf 1098981670956761148) (lf 1153027620231151800)) (node (lf 7315726437) (lf 909804096918732812) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 882786895388639240) (lf 3359007) (lf 3359007))) (node (node (lf 8486322024707362447522) (lf 981890277923356688) (lf 101162049536036) (lf 8486322024707362447522)) (node (lf 51132727140427) (lf 109964048367680) (lf 990902975675990090) (lf 51132727140427)) (node (lf 16040943823) (lf 12818645028) (lf 16040943823) (lf 16040943823)) (node (lf 3457357) (lf 936856480001851400) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 155655) (lf 3408215) (lf 1098993765584617480) (lf 155655)) (node (lf 57728185999369) (lf 138546787221520) (lf 108858631045156) (lf 57728185999369)) (node (lf 100344237589254090412032012) (lf 1116998268757901376) (lf 990907373722501202) (lf 100344237589254090412032012)) (node (lf 1990771) (lf 105014501244966) (lf 1990771) (lf 1990771))) (node (node (lf 15944059559947) (lf 105564055535632) (lf 7674692288364302270476) (lf 15944059559947)) (node (lf 4094058517) (lf 1134992876326453276) (lf 828760194950823986) (lf 4094058517)) (node (lf 64327672045651) (lf 1117012562409111628) (lf 64327672045651) (lf 64327672045651)) (node (lf 8389615675) (lf 990899676537126980) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429905047) (lf 1080969474624847936) (lf 7305676346494193844244) (lf 14429905047)) (node (lf 138001394393259) (lf 1134999473396219944) (lf 936849883469054008) (lf 138001394393259)) (node (lf 139103053766813) (lf 122607492284424) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034753) (lf 120952655151192) (lf 8658034753) (lf 8658034753))) (node (node (lf 778263) (lf 123155771523088) (lf 990873288056700948) (lf 778263)) (node (lf 109964384813188) (lf 1008911881861595190) (lf 936856481612562500) (lf 109964384813188)) (node (lf 16577781959) (lf 882786897200971796) (lf 16577781959) (lf 16577781959)) (node (lf 3522863) (lf 120952453365768) (lf 3522863) (lf 3522863)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7231790286609372577804) (lf 7158066364012550996100)) (node (lf 12684976269) (lf 1117010363385823248) (lf 115455700910116) (lf 12684976269)) (node (lf 131405532684431) (lf 117661166649420) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679253) (lf 93465736896554) (lf 7852679253) (lf 7852679253))) (node (node (lf 11745222791) (lf 107212853313564) (lf 891789699013197836) (lf 11745222791)) (node (lf 11363716799950966112292) (lf 1080987066341130268) (lf 891810588660383794) (lf 11363716799950966112292)) (node (lf 1761367) (lf 1008926177123582030) (lf 1761367) (lf 1761367)) (node (lf 68726792364093) (lf 990900776048754758) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361547) (lf 13086916684) (lf 6936804515414115024916) (lf 10537361547)) (node (lf 4362575901) (lf 9298275998224501112872) (lf 7453367414664683094076) (lf 4362575901)) (node (lf 141302345474257) (lf 14965997576) (lf 141302345474257) (lf 141302345474257)) (node (lf 3219847) (lf 7248609375) (lf 3219847) (lf 3219847))) (node (node (lf 2214830097) (lf 864786790262095888) (lf 936839987327189028) (lf 2214830097)) (node (lf 7896134315035445444742) (lf 900825491073138746) (lf 1098986069003436100) (lf 7896134315035445444742)) (node (lf 7315742795) (lf 1099000914557960212) (lf 7315742795) (lf 7315742795)) (node (lf 3506491) (lf 891810587452260360) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1105927) (lf 3285391) (lf 909804095509135372) (lf 1105927)) (node (lf 1071961176664227982) (lf 1008898685977034780) (lf 828753596807315494) (lf 1071961176664227982)) (node (lf 132505178595529) (lf 123159665246294) (lf 132505178595529) (lf 132505178595529)) (node (lf 7986667575) (lf 97863783407666) (lf 7986667575) (lf 7986667575))) (node (node (lf 5570207763) (lf 819750800632234030) (lf 945832893468000268) (lf 5570207763)) (node (lf 9076653869361651925142) (lf 1008906383363850280) (lf 9002947954557074407474) (lf 9076653869361651925142)) (node (lf 189124053770324) (lf 138553498501204) (lf 189124053770324) (lf 189124053770324)) (node (lf 1153060609606779068) (lf 122609103208522) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 85837127663781805736280076) (lf 1117005970372755534) (lf 846758101054357524) (lf 85837127663781805736280076)) (node (lf 516155) (lf 8855301942174068244526) (lf 909830486070214716) (lf 516155)) (node (lf 1990885) (lf 122604942032908) (lf 1990885) (lf 1990885)) (node (lf 3293453) (lf 945832893064773640) (lf 3293453) (lf 3293453))) (node (node (lf 10773348921001831055364) (lf 1116992771199516688) (lf 945853783786012708) (lf 10773348921001831055364)) (node (lf 99739700883462732043010058) (lf 123157785182266) (lf 1098987168515063878) (lf 99739700883462732043010058)) (node (lf 13429788193594314408012) (lf 111063492804644) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3211591) (lf 1098979471933243400) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1138699) (lf 3375485) (lf 8117369110137863028748) (lf 1138699)) (node (lf 3959840787) (lf 8043645193033766928412) (lf 990883184466690086) (lf 3959840787)) (node (lf 102158438020455122562727954) (lf 1080977167783411788) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926621024345) (lf 122608163684412) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10182981046450943836164) (lf 1116999922186387510) (lf 846758097832935444) (lf 10182981046450943836164)) (node (lf 16711622839) (lf 1008911880922071080) (lf 846777892263657528) (lf 16711622839)) (node (lf 9224371956382669815962) (lf 1135039062526099568) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105535) (lf 114356189388880) (lf 2105535) (lf 2105535))) (node (node (lf 121506572181645) (lf 1080983770423492698) (lf 7748542319452104507412) (lf 121506572181645)) (node (lf 565315) (lf 123156979941422) (lf 1098981670956892220) (lf 565315)) (node (lf 7852630117) (lf 76972190007308) (lf 7852630117) (lf 7852630117)) (node (lf 3178789) (lf 81369766199304) (lf 3178789) (lf 3178789))) (node (node (lf 1384489) (lf 1135012667535654928) (lf 891816085010481188) (lf 1384489)) (node (lf 59928551710789) (lf 1080973874617516096) (lf 1098989367538286666) (lf 59928551710789)) (node (lf 16040714415) (lf 7248535588) (lf 16040714415) (lf 16040714415)) (node (lf 3490127) (lf 107759387836424) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3227993) (lf 134148203937800) (lf 1106053)) (node (lf 12349415590) (lf 123159127375888) (lf 111056580591652) (lf 12349415590)) (node (lf 44535523139655) (lf 8855401031261475225664) (lf 120953259130968) (lf 44535523139655)) (node (lf 111830139851395719213236274) (lf 1004423674323501094) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 9887797105876965343236) (lf 13086916624) (lf 846753703007846412) (lf 9887797105876965343236)) (node (lf 7852154901) (lf 8855364982673246896156) (lf 7674692309255023198258) (lf 7852154901)) (node (lf 64327135158293) (lf 1117024657037197388) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980599003) (lf 122608700686404) (lf 16980599003) (lf 16980599003))) (node (node (lf 10738647188) (lf 113263121031246) (lf 765693307761541140) (lf 10738647188)) (node (lf 7010609527555859234970) (lf 1080956277062533160) (lf 945857082723811384) (lf 7010609527555859234970)) (node (lf 1135030266232520860) (lf 122608700391432) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050849) (lf 7248535640) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319055) (lf 837761893560287248) (lf 990873288862040084) (lf 1319055)) (node (lf 47834057990151) (lf 109963377279030) (lf 8117513256112264724548) (lf 47834057990151)) (node (lf 66528037642343) (lf 936830092729516052) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375413) (lf 828753594659684360) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483101701) (lf 3309923) (lf 666609716570521612) (lf 2483101701)) (node (lf 12617859212) (lf 131956428636176) (lf 6980042788) (lf 12617859212)) (node (lf 8781650092566125265038) (lf 113263120121934) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389566549) (lf 882810542271004722) (lf 8389566549) (lf 8389566549))) (node (node (lf 9346855575561) (lf 123155771842588) (lf 7748542315054057996300) (lf 9346855575561)) (node (lf 93696104730989123407855654) (lf 6862972514117985091624) (lf 9002902918560800620594) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 1080987069696573518) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792889672121417788) (lf 122608834904134) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111123) (lf 15033983052) (lf 828743701202665492) (lf 14698111123)) (node (lf 12953559227) (lf 1008906383766503470) (lf 8117450201319434911804) (lf 12953559227)) (node (lf 1153045214564941984) (lf 12818645000) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3318163) (lf 134155384815720) (lf 3318163) (lf 3318163))) (node (node (lf 12953329821) (lf 963865983540641808) (lf 91266444738596) (lf 12953329821)) (node (lf 114912455614661) (lf 1008911882130030650) (lf 9002920943954426413126) (lf 114912455614661)) (node (lf 16040943787) (lf 105014769303588) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 97862440861704) (lf 3408193) (lf 3408193)))) (node (node (node (lf 79187223900077411688054791) (lf 3539315) (lf 990868890009763852) (lf 79187223900077411688054791)) (node (lf 4362461201) (lf 7084333436405832597532) (lf 7748479278952925855782) (lf 4362461201)) (node (lf 123159329751240) (lf 1080983770759037018) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712130743) (lf 1004417078461595704) (lf 16712130743) (lf 16712130743))) (node (node (lf 10403094675) (lf 109964250431534) (lf 76973062422540) (lf 10403094675)) (node (lf 4362543159) (lf 900822191330246696) (lf 9002956961756329164850) (lf 4362543159)) (node (lf 104576584825608357357895706) (lf 8855419057754612645974) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056887) (lf 111057654505546) (lf 1056887) (lf 1056887))) (node (node (lf 103914386186389) (lf 15033720916) (lf 882786896731209748) (lf 103914386186389)) (node (lf 1564859) (lf 927851486078681134) (lf 9002947960054632546364) (lf 1564859)) (node (lf 1990887) (lf 1004400582834143244) (lf 1990887) (lf 1990887)) (node (lf 3178773) (lf 76973061799944) (lf 3178773) (lf 3178773))) (node (node (lf 88859811120682653817520134) (lf 102260219002896) (lf 97863783039012) (lf 88859811120682653817520134)) (node (lf 129207314800843) (lf 1080966172667183162) (lf 936859780415881290) (lf 129207314800843)) (node (lf 7584211023) (lf 115455096930340) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 936852081955274760) (lf 3342663) (lf 3342663)))) (node (node (node (lf 5033517067) (lf 3506557) (lf 7231952416195958210572) (lf 5033517067)) (node (lf 92487031319406406267060242) (lf 9298023790048298139676) (lf 1098969576329019430) (lf 92487031319406406267060242)) (node (lf 133605092909203) (lf 119852807913548) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905775554745) (lf 103361341546556) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1237015) (lf 927848738104918074) (lf 936830091722522644) (lf 1237015)) (node (lf 16711622825) (lf 109962437689384) (lf 7674728341350577111096) (lf 16711622825)) (node (lf 51133398294557) (lf 105012755791880) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056383) (lf 1098992666073096272) (lf 2056383) (lf 2056383))) (node (node (lf 8117288054694580748428) (lf 136354475827320) (lf 909808495837659156) (lf 8117288054694580748428)) (node (lf 1614019) (lf 1008923975952810030) (lf 8117459212916736180292) (lf 1614019)) (node (lf 7852564517) (lf 76972794044428) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 1098959680723648520) (lf 3309861) (lf 3309861))) (node (node (lf 2751782921) (lf 117661166649360) (lf 103361072824356) (lf 2751782921)) (node (lf 59928551710733) (lf 105558754033728) (lf 114356189331536) (lf 59928551710733)) (node (lf 62129722695761) (lf 134155384815652) (lf 62129722695761) (lf 62129722695761)) (node (lf 3244369) (lf 108858899480584) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1597573) (lf 3391835) (lf 7248609288) (lf 1597573)) (node (lf 10994736881380117200906) (lf 117653516222480) (lf 1098989367538040868) (lf 10994736881380117200906)) (node (lf 131405666967755) (lf 1080987068757049408) (lf 134148204068952) (lf 131405666967755)) (node (lf 16443662515) (lf 105014501408806) (lf 16443662515) (lf 16443662515))) (node (node (lf 10537246853) (lf 15033982992) (lf 7674728317161321299980) (lf 10537246853)) (node (lf 3825508373) (lf 123155771981852) (lf 9002857882564526833714) (lf 3825508373)) (node (lf 64327403610181) (lf 981897974504915022) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846250203) (lf 1098986069003329604) (lf 16846250203) (lf 16846250203))) (node (node (lf 12349341844) (lf 119860190797914) (lf 7453286327881157722132) (lf 12349341844)) (node (lf 9224227823600260169882) (lf 8855401018067335692328) (lf 101162049798200) (lf 9224227823600260169882)) (node (lf 1826911) (lf 111063492804616) (lf 1826911) (lf 1826911)) (node (lf 17249018049) (lf 120959097700444) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269903) (lf 927833887449874448) (lf 1098959680724336660) (lf 1269903)) (node (lf 12027736550504384708614) (lf 1117002670965456950) (lf 990899676335767620) (lf 12027736550504384708614)) (node (lf 108807751488355205487820840) (lf 122605479329812) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408183) (lf 91266444738568) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630618117) (lf 3260777) (lf 9002677717688710758412) (lf 4630618117)) (node (lf 91277957943849737030778894) (lf 1135039055815114768) (lf 120953527566372) (lf 91277957943849737030778894)) (node (lf 44535523155985) (lf 1080977173689270350) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135043461982863588) (lf 936846585403932722) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1140957193) (lf 1135014318951071772) (lf 909804097791148044) (lf 1140957193)) (node (lf 101717107957911) (lf 783718699776720936) (lf 909824988243640370) (lf 101717107957911)) (node (lf 1108007568553951382) (lf 123159664312404) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 139105067245757) (lf 1098987173548294214) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 8043618171440365453450) (lf 138546787221571) (lf 7231970434992514236436) (lf 8043618171440365453450)) (node (lf 16980091067) (lf 837765193840148526) (lf 7453376421863937851452) (lf 16980091067)) (node (lf 876645) (lf 7248535560) (lf 876645) (lf 876645)) (node (lf 3178761) (lf 76968229961736) (lf 3178761) (lf 3178761))) (node (node (lf 15101075617) (lf 1135002771930857488) (lf 891806189405683748) (lf 15101075617)) (node (lf 13960290502) (lf 109963645648954) (lf 990900775847395398) (lf 13960290502)) (node (lf 1126030764498567338) (lf 105015708942372) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3547567) (lf 1098976173398310920) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355901063) (lf 3252619) (lf 747674510937079820) (lf 13355901063)) (node (lf 7583834153) (lf 7084387479601361141788) (lf 882796793409601574) (lf 7583834153)) (node (lf 131956429430984) (lf 138553499123836) (lf 131956429430984) (lf 131956429430984)) (node (lf 16577781943) (lf 101162049855544) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161207443) (lf 123156980588590) (lf 9003001976861882023948) (lf 14161207443)) (node (lf 4362543145) (lf 9150422822457658785832) (lf 1098976173398622258) (lf 4362543145)) (node (lf 138003542139083) (lf 1117015867252473942) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007711) (lf 122609103372362) (lf 1007711) (lf 1007711))) (node (node (lf 121508719730843) (lf 138551552344148) (lf 9002893894868871446548) (lf 121508719730843)) (node (lf 96718788228421268288241696) (lf 1080973873409556526) (lf 9002956967253887303740) (lf 96718788228421268288241696)) (node (lf 1990851) (lf 882782499154460684) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 765693303332175880) (lf 3375389) (lf 3375389))) (node (node (lf 100616656707719) (lf 105558217064464) (lf 891813885987192868) (lf 100616656707719)) (node (lf 1053955576127045770) (lf 1080987068354396218) (lf 9002956974950468698186) (lf 1053955576127045770)) (node (lf 16175194347) (lf 14965997604) (lf 16175194347) (lf 16175194347)) (node (lf 3260747) (lf 103361072824328) (lf 3260747) (lf 3260747)))) (node (node (node (lf 13624254603) (lf 3408255) (lf 828739303156154380) (lf 13624254603)) (node (lf 1089971177395601554) (lf 981894680399265820) (lf 9002902914162754109482) (lf 1089971177395601554)) (node (lf 1089988771729391762) (lf 138546787287116) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153058410315284664) (lf 1004411581708681284) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237139) (lf 1080971125435793466) (lf 81370840072212) (lf 1237139)) (node (lf 94902964506261946789871642) (lf 981894681204572200) (lf 882806689014251576) (lf 94902964506261946789871642)) (node (lf 68725718556749) (lf 122605478772744) (lf 68725718556749) (lf 68725718556749)) (node (lf 1958111) (lf 1004423677276291154) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615890572) (lf 756690501989793808) (lf 936830093333495828) (lf 8117414157133615890572)) (node (lf 1613893) (lf 1117015864568119342) (lf 7748542345840383574084) (lf 1613893)) (node (lf 1892455) (lf 1098955282677751820) (lf 1892455) (lf 1892455)) (node (lf 3227943) (lf 101158828146696) (lf 3227943) (lf 3227943))) (node (node (lf 2751766537) (lf 136352864600080) (lf 936856480001851428) (lf 2751766537)) (node (lf 59929625501773) (lf 1116998268757835840) (lf 990906274479308880) (lf 59929625501773)) (node (lf 7584161873) (lf 882810541465698342) (lf 7584161873) (lf 7584161873)) (node (lf 3162451) (lf 111056580591624) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 155653) (lf 3342675) (lf 114356189265928) (lf 155653)) (node (lf 3825541129) (lf 15033008144) (lf 107759387836452) (lf 3825541129)) (node (lf 59928551661581) (lf 981890277923520576) (lf 990907372917162066) (lf 59928551661581)) (node (lf 140753663541456) (lf 1004413778718703654) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 13624500363) (lf 95668450738192) (lf 7231970430594467725324) (lf 13624500363)) (node (lf 3825623061) (lf 963856087936237596) (lf 6936804531906789441586) (lf 3825623061)) (node (lf 64327403610195) (lf 1135024762163740748) (lf 64327403610195) (lf 64327403610195)) (node (lf 8389615731) (lf 1004418178778546244) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429642899) (lf 107215269298240) (lf 747678908983590932) (lf 14429642899)) (node (lf 103916399648923) (lf 123156577222696) (lf 909828285704781880) (lf 103916399648923)) (node (lf 12839492372788972978204) (lf 122606686879752) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8658067569) (lf 1098993770618060882) (lf 8658067569) (lf 8658067569))) (node (node (lf 221199) (lf 85767007469584) (lf 945837292588253204) (lf 221199)) (node (lf 97926681115943859833552900) (lf 900825490804703286) (lf 9002920942854914785348) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 801722101760671764) (lf 6912794663) (lf 6912794663)) (node (lf 3244331) (lf 114354578292744) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1335435) (lf 3178845) (lf 6567707499954620760076) (lf 1335435)) (node (lf 15772115115) (lf 981902372551442448) (lf 114356457701412) (lf 15772115115)) (node (lf 131405532717255) (lf 9298276011418640646208) (lf 134148204101736) (lf 131405532717255)) (node (lf 16309182643) (lf 882798991828877354) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301985295) (lf 878301993364799516) (lf 882782500026875916) (lf 5301985295)) (node (lf 7852236821) (lf 1008923974744850460) (lf 9002893911361545863218) (lf 7852236821)) (node (lf 64327672045589) (lf 8855401038958056620110) (lf 64327672045589) (lf 64327672045589)) (node (lf 68727329366109) (lf 1004418178912763974) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959644171) (lf 138551888470140) (lf 801722104512135188) (lf 3959644171)) (node (lf 4094124061) (lf 1135030262674980904) (lf 1098979471933636664) (lf 4094124061)) (node (lf 1827035) (lf 115455096930312) (lf 1827035) (lf 1827035)) (node (lf 3162371) (lf 1098999263142862940) (lf 3162371) (lf 3162371))) (node (node (lf 1826967) (lf 1134999473395925008) (lf 882796790993436708) (lf 1826967)) (node (lf 118210990497927) (lf 1116992771199762486) (lf 9003002007648207601732) (lf 118210990497927)) (node (lf 1925227) (lf 81371108990996) (lf 1925227) (lf 1925227)) (node (lf 3359035) (lf 828760191729549320) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221601413) (lf 3244397) (lf 846753699786424332) (lf 13221601413)) (node (lf 855780147877691534) (lf 900812294920142876) (lf 7748434242956652068902) (lf 855780147877691534)) (node (lf 12396716465226540220432) (lf 136352864600148) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 138555110105316) (lf 97863514972210) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5435957257) (lf 107213658685480) (lf 936825695286984716) (lf 5435957257)) (node (lf 135801968418983) (lf 7084369471799921393704) (lf 8117504239017405317170) (lf 135801968418983)) (node (lf 189121973370964) (lf 1135026961187029076) (lf 189121973370964) (lf 189121973370964)) (node (lf 139104664395965) (lf 945866978798223434) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85835946946058649289785356) (lf 123159128072270) (lf 846758099712180244) (lf 85835946946058649289785356)) (node (lf 16980091037) (lf 864786791604420654) (lf 909830484728037436) (lf 16980091037)) (node (lf 106994141370981130044981282) (lf 666609717040283660) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326217) (lf 891789696731021320) (lf 3326217) (lf 3326217))) (node (node (lf 1368227) (lf 963870381587218448) (lf 891810587452260388) (lf 1368227)) (node (lf 58829979623499) (lf 1135017069743407162) (lf 9003002008747719229510) (lf 58829979623499)) (node (lf 110016824881924623630630988) (lf 108864469516324) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3293509) (lf 990893079265738760) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1188972292462395396) (lf 3539321) (lf 7674647252368028483596) (lf 1188972292462395396)) (node (lf 1466419) (lf 900825489059872796) (lf 990883183661350950) (lf 1466419)) (node (lf 102158438020456222141603906) (lf 963883575726948428) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66528306077785) (lf 936852082962071612) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1220629) (lf 878304194132918326) (lf 765693303332306964) (lf 1220629)) (node (lf 136902151184567) (lf 864783493069537320) (lf 1098976173398753330) (lf 136902151184567)) (node (lf 8191345281055680184474) (lf 1117015867520909402) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105591) (lf 122609505861712) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682637) (lf 1135024766928781398) (lf 891794097059708948) (lf 121506840682637)) (node (lf 9445602264933595545760) (lf 1116988373153185838) (lf 990895279094595644) (lf 9445602264933595545760)) (node (lf 7852597349) (lf 936825694683004940) (lf 7852597349) (lf 7852597349)) (node (lf 3408159) (lf 891794094777597960) (lf 3408159) (lf 3408159))) (node (node (lf 8486285992611741450374) (lf 123158187737104) (lf 101162317971492) (lf 8486285992611741450374)) (node (lf 59928820162635) (lf 963880284305670208) (lf 990902975944425546) (lf 59928820162635)) (node (lf 16040943791) (lf 6980100132) (lf 16040943791) (lf 16040943791)) (node (lf 3359055) (lf 107758045659144) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155659) (lf 3490135) (lf 120952453791752) (lf 155659)) (node (lf 12349415590) (lf 113255335444496) (lf 108858899480612) (lf 12349415590)) (node (lf 100344827939109294114947084) (lf 1135012667535818816) (lf 9003002015344788996178) (lf 100344827939109294114947084)) (node (lf 7852679251) (lf 91265841168422) (lf 7852679251) (lf 7852679251))) (node (node (lf 42332338626571) (lf 13423370256) (lf 7748479264659274694668) (lf 42332338626571)) (node (lf 7852236851) (lf 7896134290838605381660) (lf 828760195219259442) (lf 7852236851)) (node (lf 51132995624981) (lf 131956428636236) (lf 51132995624981) (lf 51132995624981)) (node (lf 8255135803) (lf 1004423676336767044) (lf 8255135803) (lf 8255135803))) (node (node (lf 12416376981) (lf 1080969471201927232) (lf 7453250299084138692628) (lf 12416376981)) (node (lf 102816351084699) (lf 1008919577503580200) (lf 936849884542795832) (lf 102816351084699)) (node (lf 139103322218653) (lf 122608163454984) (lf 139103322218653) (lf 139103322218653)) (node (lf 8657969217) (lf 122610311200856) (lf 8657969217) (lf 8657969217))) (node (node (lf 86441664369572614215221262) (lf 1080949679992307728) (lf 81370840498196) (lf 86441664369572614215221262)) (node (lf 1026930679425286276) (lf 8855301946572114755638) (lf 936856481880997956) (lf 1026930679425286276)) (node (lf 16577781927) (lf 891794096455729172) (lf 16577781927) (lf 16577781927)) (node (lf 3211569) (lf 6979616776) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1089541) (lf 3514795) (lf 7305577262904345001996) (lf 1089541)) (node (lf 12617859212) (lf 1135024762163740688) (lf 115455969345572) (lf 12617859212)) (node (lf 8781650092566125297862) (lf 119860189937740) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867093) (lf 1098983323848310826) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706439) (lf 107212853379100) (lf 891789699281633292) (lf 13892706439)) (node (lf 11363716799950966112276) (lf 1135030261869674524) (lf 8117459203021131530290) (lf 11363716799950966112276)) (node (lf 48934106587207) (lf 8855419053356566134862) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658419804) (lf 1004423676470984774) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550643867) (lf 117660831105100) (lf 7231952420594004721684) (lf 12550643867)) (node (lf 8389140541) (lf 7084369475098456277038) (lf 7674728343549600366652) (lf 8389140541)) (node (lf 123709890896033) (lf 120959097602056) (lf 123709890896033) (lf 123709890896033)) (node (lf 3252619) (lf 14966161512) (lf 3252619) (lf 3252619))) (node (node (lf 4362346525) (lf 109962840096784) (lf 945847186716147748) (lf 4362346525)) (node (lf 8486430125394151096454) (lf 864793388137316410) (lf 909835982286176326) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 105014500835364) (lf 7315742763) (lf 7315742763)) (node (lf 3522875) (lf 909824986230177800) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617319431) (lf 3408241) (lf 936825693676011532) (lf 2617319431)) (node (lf 4362461225) (lf 8855193845887406506012) (lf 828753597881057318) (lf 4362461225)) (node (lf 132506252353743) (lf 1080981571735781462) (lf 132506252353743) (lf 132506252353743)) (node (lf 16712130803) (lf 1098983324385181746) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570453523) (lf 837765199141748782) (lf 945832894810177548) (lf 5570453523)) (node (lf 9076653869361651826838) (lf 8855256902879259574312) (lf 945853784188928050) (lf 9076653869361651826838)) (node (lf 1794139) (lf 1117024657037197396) (lf 1794139) (lf 1794139)) (node (lf 1139548161054572732) (lf 990902975072010314) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 85837127663780156267462668) (lf 1135020368882270286) (lf 9002857866071852417044) (lf 85837127663780156267462668)) (node (lf 516151) (lf 9150449847353957941294) (lf 8117504244514963456060) (lf 516151)) (node (lf 1876163) (lf 860278797688422412) (lf 1876163) (lf 1876163)) (node (lf 3326221) (lf 76971719622664) (lf 3326221) (lf 3326221))) (node (node (lf 1368103) (lf 864793387331960848) (lf 97862440861732) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 1080966172667117626) (lf 936859779073704010) (lf 99740291179273090748661770)) (node (lf 13429788191944845590604) (lf 111057050353700) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3227975) (lf 882808885621522440) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2885787659) (lf 3391869) (lf 801717706465624076) (lf 2885787659)) (node (lf 7718002739) (lf 1008911880116764700) (lf 9003001991155533185062) (lf 7718002739)) (node (lf 102158438020456222074355730) (lf 1117005965339246668) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66527500640313) (lf 990895278490615868) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10537312403) (lf 1135014320695902262) (lf 882786895388770324) (lf 10537312403)) (node (lf 12953526441) (lf 8855301938875533361192) (lf 9002857885863061717048) (lf 12953526441)) (node (lf 1810525) (lf 9298276037806919712880) (lf 1810525) (lf 1810525)) (node (lf 2056439) (lf 122609505992784) (lf 2056439) (lf 2056439))) (node (node (lf 121508719730837) (lf 1117012567442522202) (lf 909808494495481876) (lf 121508719730837)) (node (lf 581699) (lf 1080959575597416494) (lf 1098981670956924988) (lf 581699)) (node (lf 7315693637) (lf 122604942458892) (lf 7315693637) (lf 7315693637)) (node (lf 3195173) (lf 990873288056143880) (lf 3195173) (lf 3195173))) (node (node (lf 2751782949) (lf 13422395408) (lf 936852081955274788) (lf 2751782949)) (node (lf 42336231399437) (lf 1117002671636545600) (lf 1098989367538319434) (lf 42336231399437)) (node (lf 8855513644349823500462) (lf 14966161444) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3539279) (lf 1098986069003108360) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3277145) (lf 120953259130888) (lf 1138821)) (node (lf 1507497) (lf 1080977167783411728) (lf 990902974870536228) (lf 1507497)) (node (lf 100949364644900102929465358) (lf 1008926176184057920) (lf 120953527566424) (lf 100949364644900102929465358)) (node (lf 16577896691) (lf 105014501376038) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887797112474035109892) (lf 117660831105040) (lf 9002857861673805905932) (lf 9887797112474035109892)) (node (lf 4094107685) (lf 9298086840443081441308) (lf 846774592386596914) (lf 4094107685)) (node (lf 51133264076869) (lf 1135039055815114828) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980598971) (lf 107759388057668) (lf 16980598971) (lf 16980598971))) (node (node (lf 101165808402580) (lf 13422460963) (lf 6936777493816350752788) (lf 101165808402580)) (node (lf 9224227824150620029098) (lf 1116985074618368040) (lf 8117513249515194957880) (lf 9224227824150620029098)) (node (lf 1135030266232520860) (lf 108864469516296) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249050817) (lf 14966161496) (lf 17249050817) (lf 17249050817))) (node (node (lf 1564833) (lf 864783491727163408) (lf 990873289130475540) (lf 1564833)) (node (lf 12027736550504854511682) (lf 963880283634581558) (lf 945863680867319876) (lf 12027736550504854511682)) (node (lf 66528037642341) (lf 945837291984273428) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391797) (lf 846767993437601800) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630585349) (lf 3342691) (lf 8117234002149041668108) (lf 4630585349)) (node (lf 12617859212) (lf 136354475212816) (lf 7248478244) (lf 12617859212)) (node (lf 8781650092016033906830) (lf 963883583377424462) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389332) (lf 882803389875388466) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1140973581) (lf 123158389817372) (lf 909804096448970764) (lf 1140973581)) (node (lf 93696104730989123407855638) (lf 7084333443002902364200) (lf 7674755359649806499890) (lf 93696104730989123407855638)) (node (lf 135804116066455) (lf 1135030265225117774) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852565098911132447113276) (lf 108864469827654) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12550627467) (lf 131948912148547) (lf 828743702276407316) (lf 12550627467)) (node (lf 106115557187741) (lf 8855256906177794457646) (lf 882808888037507132) (lf 106115557187741)) (node (lf 9445746397716005126304) (lf 6980100104) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326211) (lf 134153237332076) (lf 3326211) (lf 3326211))) (node (node (lf 15100813469) (lf 123156979630096) (lf 91266713174052) (lf 15100813469)) (node (lf 114362699792580) (lf 8855301948771138011194) (lf 9002947965552190685254) (lf 114362699792580)) (node (lf 16846250187) (lf 93464864047140) (lf 16846250187) (lf 16846250187)) (node (lf 3440961) (lf 990889780730806280) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208351879) (lf 3178869) (lf 76972793561100) (lf 11208351879)) (node (lf 7583834159) (lf 1008901984511967260) (lf 846767996390572070) (lf 7583834159)) (node (lf 131955422773448) (lf 1117012567778066522) (lf 131955422773448) (lf 131955422773448)) (node (lf 16577880279) (lf 1004418177973239864) (lf 16577880279) (lf 16577880279))) (node (node (lf 12013707411) (lf 107214061273134) (lf 1098955282677694476) (lf 12013707411)) (node (lf 3825655849) (lf 837761894768394280) (lf 990889780731117618) (lf 3825655849)) (node (lf 121510733439179) (lf 9150566962934502342742) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056863) (lf 122609103339594) (lf 1056863) (lf 1056863))) (node (node (lf 121506572230805) (lf 15033983060) (lf 8117450179329202356244) (lf 121506572230805)) (node (lf 1564855) (lf 963880283097710638) (lf 945859281747066940) (lf 1564855)) (node (lf 1892547) (lf 828739303625916428) (lf 1892547) (lf 1892547)) (node (lf 3195157) (lf 1098955282677071880) (lf 3195157) (lf 3195157))) (node (node (lf 100617059377319) (lf 123157785034768) (lf 1098976173398310948) (lf 100617059377319)) (node (lf 120410416439435) (lf 1135009369000935482) (lf 9002947967751213940810) (lf 120410416439435)) (node (lf 7584210991) (lf 122609640030244) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 945859281344233480) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9597722763) (lf 3539325) (lf 7453313345080875483148) (lf 9597722763)) (node (lf 133603213631667) (lf 109961632383004) (lf 801734198066298922) (lf 133603213631667)) (node (lf 133605361344659) (lf 15033073740) (lf 133605361344659) (lf 133605361344659)) (node (lf 141303956283577) (lf 1099000917242314812) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838659603) (lf 107214866645050) (lf 945837291111481364) (lf 5838659603)) (node (lf 1116998273120780456) (lf 927851485676027944) (lf 7748515317645549535288) (lf 1116998273120780456)) (node (lf 68725718605901) (lf 76972189384712) (lf 68725718605901) (lf 68725718605901)) (node (lf 2023663) (lf 115455096979538) (lf 2023663) (lf 2023663))) (node (node (lf 8117414157133615939732) (lf 138553499082876) (lf 9002920916466635718676) (lf 8117414157133615939732)) (node (lf 1630403) (lf 8855401021365870575662) (lf 891820485607211076) (lf 1630403)) (node (lf 6778560549) (lf 122604942589964) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 91262015537160) (lf 3326245) (lf 3326245))) (node (node (lf 7046766631) (lf 119860189937680) (lf 103361341259812) (lf 7046766631)) (node (lf 51132727140421) (lf 981890277923455040) (lf 114356457766992) (lf 51132727140421)) (node (lf 7584194665) (lf 860285396503117862) (lf 7584194665) (lf 7584194665)) (node (lf 3260753) (lf 1098987168514752520) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138823) (lf 3440987) (lf 134148204068872) (lf 1138823)) (node (lf 12550791339) (lf 15033073680) (lf 945870276460675108) (lf 12550791339)) (node (lf 114912858300559) (lf 1117015865776078912) (lf 134148204101720) (lf 114912858300559)) (node (lf 16577880275) (lf 122606687453222) (lf 16577880275) (lf 16577880275))) (node (node (lf 85771370446980) (lf 131952334995472) (lf 7748515293456293724172) (lf 85771370446980)) (node (lf 7852204069) (lf 1080949679992766492) (lf 7674728338052042227762) (lf 7852204069)) (node (lf 48933972254741) (lf 123159127425102) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846250171) (lf 1099000917779185732) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 15034024099) (lf 7674647256766074994708) (lf 1269787)) (node (lf 1548349) (lf 1008926174573445160) (lf 101162318233656) (lf 1548349)) (node (lf 778331) (lf 111057050353672) (lf 778331) (lf 778331)) (node (lf 17248952545) (lf 120953259155548) (lf 17248952545) (lf 17248952545))) (node (node (lf 1564827) (lf 92364614205456) (lf 1098959680724369428) (lf 1564827)) (node (lf 98531217821735768159698950) (lf 123157516746806) (lf 107759388000324) (lf 98531217821735768159698950)) (node (lf 13282160193960349040680) (lf 990873288258060308) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3424567) (lf 91266713174024) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 747674506507878412) (lf 2483200005)) (node (lf 96218744414351) (lf 1135043453861691408) (lf 1098999263142838308) (lf 96218744414351)) (node (lf 62127843434513) (lf 117661166649428) (lf 62127843434513) (lf 62127843434513)) (node (lf 1135043461982863588) (lf 945860937054306354) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 44531361882121) (lf 783718705078321192) (lf 9002920912068589207564) (lf 44531361882121)) (node (lf 135802102669491) (lf 1008901985317273640) (lf 909824988512075826) (lf 135802102669491)) (node (lf 1108007568553853078) (lf 1080981565829988436) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 139105067049149) (lf 1098987168514957382) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1286173) (lf 138551552344140) (lf 7305757411287486660628) (lf 1286173)) (node (lf 139100906021021) (lf 1008908582789791790) (lf 891816087292264508) (lf 139100906021021)) (node (lf 942181) (lf 14966161416) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 801717702841434120) (lf 3211529) (lf 3211529))) (node (node (lf 303139) (lf 864791188308672528) (lf 909820588183601188) (lf 303139)) (node (lf 13960290500) (lf 109963645714490) (lf 108858899628102) (lf 13960290500)) (node (lf 68727060930667) (lf 122608163455012) (lf 68727060930667) (lf 68727060930667)) (node (lf 3178821) (lf 846777889042399240) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13356032135) (lf 3375481) (lf 9002758782482003574796) (lf 13356032135)) (node (lf 7583637521) (lf 900822190524940316) (lf 9002893904764476096550) (lf 7583637521)) (node (lf 1728595) (lf 1117024662405972080) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 122607895412792) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013756563) (lf 1080959579020197934) (lf 76973062553612) (lf 12013756563)) (node (lf 8120705081) (lf 9297996775047603634216) (lf 990889781536456754) (lf 8120705081)) (node (lf 121510733373595) (lf 1135030265761988694) (lf 121510733373595) (lf 121510733373595)) (node (lf 974959) (lf 1098989367538212938) (lf 974959) (lf 974959))) (node (node (lf 88521223348365) (lf 981902379597906006) (lf 7453376399873705295892) (lf 88521223348365)) (node (lf 106115557171361) (lf 1117002670428586030) (lf 990895278289256508) (lf 106115557171361)) (node (lf 1990819) (lf 1004410478438940684) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 801722100888010760) (lf 3391773) (lf 3391773))) (node (node (lf 100617059360903) (lf 927847081589604368) (lf 909828284765110308) (lf 100617059360903)) (node (lf 1053962173196812426) (lf 1135030263882940474) (lf 990902974870650954) (lf 1053962173196812426)) (node (lf 16175194343) (lf 120959097602084) (lf 16175194343) (lf 16175194343)) (node (lf 3293515) (lf 103361341259784) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11476787339) (lf 3473791) (lf 8117396131735627300876) (lf 11476787339)) (node (lf 1089973376418857106) (lf 123158725361692) (lf 9002920928561263624234) (lf 1089973376418857106)) (node (lf 1089990970752647314) (lf 981902372551442508) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905708437688) (lf 909834883244310596) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237127) (lf 1116999922454822970) (lf 81371108507668) (lf 1237127)) (node (lf 94905178124558541550665770) (lf 123158725460008) (lf 882806689282687032) (lf 94905178124558541550665770)) (node (lf 51132995575837) (lf 12818087944) (lf 51132995575837) (lf 51132995575837)) (node (lf 1958079) (lf 115455701016658) (lf 1958079) (lf 1958079))) (node (node (lf 270363) (lf 783712100156669968) (lf 936830093601931284) (lf 270363)) (node (lf 11953940565911115702338) (lf 1135030263077634094) (lf 909834882774548548) (lf 11953940565911115702338)) (node (lf 7449944167) (lf 1099000914021089292) (lf 7449944167) (lf 7449944167)) (node (lf 3309863) (lf 103358119837704) (lf 3309863) (lf 3309863))) (node (node (lf 7046766629) (lf 138551887888400) (lf 945863679390810148) (lf 7046766629)) (node (lf 51132727140365) (lf 1135012667535753280) (lf 9003002014245277368400) (lf 51132727140365)) (node (lf 111225898279995991999184976) (lf 882796792805621798) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3195219) (lf 990902974870536200) (lf 3195219) (lf 3195219)))))) (node (node (node (node (node (lf 286725) (lf 3424597) (lf 114356457701384) (lf 286725)) (node (lf 7046897705) (lf 131948912148496) (lf 1098986069003108388) (lf 7046897705)) (node (lf 59929625468941) (lf 123158187900992) (lf 115455969394770) (lf 59929625468941)) (node (lf 140753663541456) (lf 945860936248999974) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7453250302387237781643) (lf 107214597963792) (lf 7305757406889440149516) (lf 7453250302387237781643)) (node (lf 7852204083) (lf 123155771916316) (lf 7305739413381651562546) (lf 7852204083)) (node (lf 48933972369429) (lf 123159932780620) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389615723) (lf 107758515585092) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159239) (lf 123158188548160) (lf 747678909252026388) (lf 12282159239)) (node (lf 138001394393267) (lf 1080956277062467624) (lf 909828286778523704) (lf 138001394393267)) (node (lf 139103322218715) (lf 105014769303560) (lf 139103322218715) (lf 139103322218715)) (node (lf 8658067521) (lf 1098993765584724050) (lf 8658067521) (lf 8658067521))) (node (node (lf 778267) (lf 85767544340496) (lf 945837292856688660) (lf 778267)) (node (lf 125907571875973) (lf 864791189114060854) (lf 936856480538820676) (lf 125907571875973)) (node (lf 16040911047) (lf 801722103908155412) (lf 16040911047) (lf 16040911047)) (node (lf 3309867) (lf 115454224138248) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597579) (lf 3244381) (lf 6789068428839538032652) (lf 1597579)) (node (lf 102816082649227) (lf 123159664312336) (lf 1098992666072973348) (lf 102816082649227)) (node (lf 113813078204559) (lf 113263120072780) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056519836713138) (lf 936842187357421610) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 864776894858919964) (lf 9002893890470824935436) (lf 11745222795)) (node (lf 7852040213) (lf 1008926173768138780) (lf 7453376416366379712562) (lf 7852040213)) (node (lf 64327135043605) (lf 9150548944137946316878) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329366077) (lf 108858027212870) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6107389979) (lf 113262784528460) (lf 801722104780570644) (lf 6107389979)) (node (lf 8389107771) (lf 9150666016837537234984) (lf 1098979471933669432) (lf 8389107771)) (node (lf 1827031) (lf 122609640030216) (lf 1827031) (lf 1827031)) (node (lf 3187075) (lf 1099000919389798492) (lf 3187075) (lf 3187075))) (node (node (lf 1564815) (lf 819750793317302288) (lf 891803990382395428) (lf 1564815)) (node (lf 127008023109831) (lf 8043744286519220420662) (lf 107759388131396) (lf 127008023109831)) (node (lf 7449976939) (lf 1098983322371915796) (lf 7449976939) (lf 7449976939)) (node (lf 3391803) (lf 846774590507466760) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3260781) (lf 882782497342259212) (lf 13221666949)) (node (lf 1071961176664260774) (lf 756690504405811228) (lf 801731999043043366) (lf 1071961176664260774)) (node (lf 1513271052884099088) (lf 138551887888468) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121147479) (lf 122607492726834) (lf 8121147479) (lf 8121147479))) (node (node (lf 82209907356971112272592904) (lf 123156577935400) (lf 936825695555420172) (lf 82209907356971112272592904)) (node (lf 7010591510958326464662) (lf 900819992306958376) (lf 936846586007912498) (lf 7010591510958326464662)) (node (lf 1549304248486510676) (lf 131956428636244) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1153060609606975708) (lf 1004418179181199434) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85837127537679366701088780) (lf 123159128334414) (lf 8117414150532183326740) (lf 85837127537679366701088780)) (node (lf 1135012671898730652) (lf 7896071250339426730030) (lf 8117477222917199183932) (lf 1135012671898730652)) (node (lf 1892581) (lf 105012755988492) (lf 1892581) (lf 1892581)) (node (lf 3178765) (lf 909804095508938760) (lf 3178765) (lf 3178765))) (node (node (lf 1400995) (lf 123157516566544) (lf 909824986230177828) (lf 1400995)) (node (lf 58829979639883) (lf 927843783054819386) (lf 108858899759174) (lf 58829979639883)) (node (lf 13429788193594314408036) (lf 108858027065380) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342661) (lf 101162049536008) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1188972292932182022) (lf 3187075) (lf 7748434228663000907788) (lf 1188972292932182022)) (node (lf 3959873587) (lf 864776895462899740) (lf 91266445148198) (lf 3959873587)) (node (lf 102157552558725185994768402) (lf 981897974504865868) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 66528306077753) (lf 1004418178241675324) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1946329093) (lf 107214598144054) (lf 801722100888141844) (lf 1946329093)) (node (lf 12416639145) (lf 7896071247040891846696) (lf 1098976173398786098) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 1135030266030424154) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105583) (lf 990906273606893648) (lf 2105583) (lf 2105583))) (node (node (lf 121508719763613) (lf 123159933378650) (lf 891794097328144404) (lf 121508719763613)) (node (lf 1153027620231151776) (lf 1135002771931103278) (lf 990895279363031100) (lf 1153027620231151776)) (node (lf 7047258181) (lf 945832893937762316) (lf 7047258181) (lf 7047258181)) (node (lf 3490079) (lf 909808493555515400) (lf 3490079) (lf 3490079))) (node (node (lf 8486322021408760414342) (lf 1080969471201902608) (lf 1098979471933243428) (lf 8486322021408760414342)) (node (lf 44535388921869) (lf 981894682815184960) (lf 9003002010946742485066) (lf 44535388921869)) (node (lf 16040911055) (lf 14966128676) (lf 16040911055) (lf 16040911055)) (node (lf 3408207) (lf 990899676335603720) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 286739) (lf 3178841) (lf 6980042760) (lf 286739)) (node (lf 1384614) (lf 963883575726948368) (lf 1098987168514752548) (lf 1384614)) (node (lf 100344827939109294114897932) (lf 8043744292016778559552) (lf 1098993765584797778) (lf 100344827939109294114897932)) (node (lf 7852679219) (lf 122606687289382) (lf 7852679219) (lf 7852679219))) (node (node (lf 42333143965709) (lf 13086851088) (lf 846753701665669132) (lf 42333143965709)) (node (lf 3422855189) (lf 8043708243428550230044) (lf 9002839868166017318962) (lf 3422855189)) (node (lf 64327135158341) (lf 136354475212876) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980599027) (lf 107764958167108) (lf 16980599027) (lf 16980599027))) (node (node (lf 12416458901) (lf 13423108172) (lf 7674611227969055965204) (lf 12416458901)) (node (lf 138001260109995) (lf 8855364989270316662824) (lf 936849884811231288) (lf 138001260109995)) (node (lf 138553499295962) (lf 107764957872136) (lf 138553499295962) (lf 138553499295962)) (node (lf 17249050873) (lf 6980100184) (lf 17249050873) (lf 17249050873))) (node (node (lf 1319067) (lf 783718697226534928) (lf 81371108933652) (lf 1319067)) (node (lf 125357547602052) (lf 9150449851752004452406) (lf 9002947964452679057476) (lf 125357547602052)) (node (lf 15503777959) (lf 909808494965243924) (lf 15503777959) (lf 15503777959)) (node (lf 3244337) (lf 7248052232) (lf 3244337) (lf 3244337)))) (node (node (node (lf 872488965) (lf 3162467) (lf 7453151215494289850380) (lf 872488965)) (node (lf 1540266) (lf 123159932780560) (lf 1098993765584617508) (lf 1540266)) (node (lf 8191291231262545068174) (lf 15034024012) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389599349) (lf 846774592856358962) (lf 8389599349) (lf 8389599349))) (node (node (lf 13892968591) (lf 963877533110681628) (lf 9002902897670079692812) (lf 13892968591)) (node (lf 11363716799950965997588) (lf 9150666010240467468316) (lf 891810589734125618) (lf 11363716799950965997588)) (node (lf 103367511432038939215151126) (lf 9150566958536455831630) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658419772) (lf 108864469794886) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698127515) (lf 119859854393420) (lf 7674674278363839266836) (lf 14698127515)) (node (lf 68723839311901) (lf 819750794793762862) (lf 7748515319844572790844) (lf 68723839311901)) (node (lf 1153045214564942032) (lf 120952655151112) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3260675) (lf 134153237332072) (lf 3260675) (lf 3260675))) (node (node (lf 4362346513) (lf 95662612267024) (lf 91265370996772) (lf 4362346513)) (node (lf 8486466154191170060422) (lf 864793388674187322) (lf 8117477228414757322822) (lf 8486466154191170060422)) (node (lf 7181262891) (lf 91265840758820) (lf 7181262891) (lf 7181262891)) (node (lf 3350935) (lf 936846584397053960) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 945832893064970252) (lf 4764803079)) (node (lf 3154452497) (lf 9150341751067296202780) (lf 7305757421183091310630) (lf 3154452497)) (node (lf 132506252353737) (lf 1135024767264325718) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712130791) (lf 1099000916571226162) (lf 16712130791) (lf 16712130791))) (node (node (lf 82814444134824463330082835) (lf 864786796906020910) (lf 9002956940865608237068) (lf 82814444134824463330082835)) (node (lf 9076653868811560468630) (lf 9150404808059149271080) (lf 8117513246216660074546) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 1135039055815114836) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609204125884) (lf 1004423676739420234) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 85837127663781805736230924) (lf 117660831105108) (lf 7453367392674450538516) (lf 85837127663781805736230924)) (node (lf 516143) (lf 9298023799943902789678) (lf 936852083566051388) (lf 516143)) (node (lf 1876131) (lf 1004393985764278284) (lf 1876131) (lf 1876131)) (node (lf 3457297) (lf 990868890009567240) (lf 3457297) (lf 3457297))) (node (node (lf 30239724216359) (lf 109963645501456) (lf 990889780730806308) (lf 30239724216359)) (node (lf 99740291233316286277107722) (lf 1135009369000869946) (lf 8117504252211544850506) (lf 99740291233316286277107722)) (node (lf 13429788193594314358860) (lf 114355585286180) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3260743) (lf 891816085010481160) (lf 3260743) (lf 3260743)))) (node (node (node (lf 5033271307) (lf 3416479) (lf 801717706734059532) (lf 5033271307)) (node (lf 63225610002451) (lf 8855301932278463594524) (lf 91266713714726) (lf 63225610002451)) (node (lf 133605361377491) (lf 1135020364117164108) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643749955258445950943288) (lf 103361073111100) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537312389) (lf 109964250529850) (lf 891794094777729044) (lf 10537312389)) (node (lf 136902151184553) (lf 9150449844055423057960) (lf 7305793459875714990136) (lf 136902151184553)) (node (lf 51133398294605) (lf 107764958093380) (lf 51133398294605) (lf 51133398294605)) (node (lf 2056431) (lf 114356457824336) (lf 2056431) (lf 2056431))) (node (node (lf 121508719730829) (lf 1135026965952036954) (lf 8117477200926966628372) (lf 121508719730829)) (node (lf 614467) (lf 1116988373153251374) (lf 7453376426261984362564) (lf 614467)) (node (lf 7315693605) (lf 990868890211549196) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 81370839941128) (lf 3227941) (lf 3227941))) (node (node (lf 22542605918217) (lf 113263120072720) (lf 103359999082532) (lf 22542605918217)) (node (lf 59929625469003) (lf 1135017070146060352) (lf 945870276863344720) (lf 59929625469003)) (node (lf 1974385) (lf 134153237332004) (lf 1974385) (lf 1974385)) (node (lf 3178833) (lf 909835981346619400) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3342681) (lf 120953527566344) (lf 1204357)) (node (lf 1400875) (lf 1117005965339246608) (lf 111057654333476) (lf 1400875)) (node (lf 100949364644900102929432590) (lf 8855419045659984740416) (lf 1098999263142838360) (lf 100949364644900102929432590)) (node (lf 16846332147) (lf 91266445205542) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887797112474236461060) (lf 119859854393360) (lf 7305793435686459179020) (lf 9887797112474236461060)) (node (lf 4094107669) (lf 963856087936303132) (lf 846774593460338738) (lf 4094107669)) (node (lf 64327672078421) (lf 1135043453861691468) (lf 64327672078421) (lf 64327672078421)) (node (lf 16846315739) (lf 122608700719172) (lf 16846315739) (lf 16846315739))) (node (node (lf 12349259924) (lf 13423370324) (lf 7231925398996240449556) (lf 12349259924)) (node (lf 9224227824150620029082) (lf 1134999473396285480) (lf 9002956965054864048184) (lf 9224227824150620029082)) (node (lf 138553297944732) (lf 108858027065352) (lf 138553297944732) (lf 138553297944732)) (node (lf 17249018097) (lf 134148203995224) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826977) (lf 109962437394448) (lf 9003001981259928535060) (lf 1826977)) (node (lf 12027664488512300269574) (lf 123158725574710) (lf 945863681135755332) (lf 12027664488512300269574)) (node (lf 66528037642281) (lf 1004418175557320724) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424565) (lf 909818389160312840) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409392645) (lf 3178857) (lf 666609717644263436) (lf 1409392645)) (node (lf 1540236) (lf 138553498501136) (lf 134148203937828) (lf 1540236)) (node (lf 1712209) (lf 981897981886939214) (lf 1712209) (lf 1712209)) (node (lf 139104933028083) (lf 891817741525762098) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1140973577) (lf 1080971123422527516) (lf 8117477196528920117260) (lf 1140973577)) (node (lf 93696104730989123407757334) (lf 900815594260381736) (lf 7748542335944778924082) (lf 93696104730989123407757334)) (node (lf 1108007568553951430) (lf 9150666037728258162766) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792886373586534460) (lf 108858899685446) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14698111115) (lf 131954482479180) (lf 828743702544842772) (lf 14698111115)) (node (lf 139101174472891) (lf 7084387489496965791790) (lf 882808888305942588) (lf 139101174472891)) (node (lf 1153045214564843680) (lf 14966128648) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3350935) (lf 134148204101727) (lf 3350935) (lf 3350935))) (node (node (lf 1581217) (lf 1080959575597105168) (lf 1098969576328445988) (lf 1581217)) (node (lf 114362699792580) (lf 9150449853951027707962) (lf 945864779305205830) (lf 114362699792580)) (node (lf 16846250155) (lf 105015306240036) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 97863514603528) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 3195253) (lf 76973061996556) (lf 13355835527)) (node (lf 7583686673) (lf 8855220867485170778140) (lf 846767996659007526) (lf 7583686673)) (node (lf 131956429430990) (lf 131956429357168) (lf 131956429430990) (lf 131956429430990)) (node (lf 16577880247) (lf 101161445818424) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161191059) (lf 95668451049518) (lf 990868890815528972) (lf 14161191059)) (node (lf 8120639543) (lf 1008908582387138600) (lf 97863514914866) (lf 8120639543)) (node (lf 138003542139091) (lf 9298140915524447191126) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007735) (lf 111063493083210) (lf 1007735) (lf 1007735))) (node (node (lf 103914386186381) (lf 131954482479188) (lf 882786897804951572) (lf 103914386186381)) (node (lf 1564847) (lf 981894681607225390) (lf 945859282820808764) (lf 1564847)) (node (lf 1892515) (lf 846753702135431180) (lf 1892515) (lf 1892515)) (node (lf 3293461) (lf 81366276538376) (lf 3293461) (lf 3293461))) (node (node (lf 96218610196615) (lf 1080966172666970128) (lf 846777889042399268) (lf 96218610196615)) (node (lf 1053962173398212802) (lf 8043744288718243676218) (lf 945866978328461386) (lf 1053962173398212802)) (node (lf 7449927759) (lf 12818513956) (lf 7449927759) (lf 7449927759)) (node (lf 3195211) (lf 103359999082504) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10403029131) (lf 3359103) (lf 7674674273965792755724) (lf 10403029131)) (node (lf 837769598262853778) (lf 927851484870721564) (lf 828755795830571050) (lf 837769598262853778)) (node (lf 1089990970954113218) (lf 131948912214092) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 140754200477940) (lf 891820491177246788) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 3691175943) (lf 963877535123947578) (lf 81369766330388) (lf 3691175943)) (node (lf 1531963) (lf 109962437754920) (lf 882806687940509752) (lf 1531963)) (node (lf 51133398229021) (lf 122604941836296) (lf 51133398229021) (lf 51133398229021)) (node (lf 2023647) (lf 122609640079442) (lf 2023647) (lf 2023647))) (node (node (lf 8117414157133615939724) (lf 1117024662070427760) (lf 936830092259754004) (lf 8117414157133615939724)) (node (lf 1663171) (lf 8855419035764380090414) (lf 9002902928456405270596) (lf 1663171)) (node (lf 16443547845) (lf 76973062479884) (lf 16443547845) (lf 16443547845)) (node (lf 3162407) (lf 93461307228168) (lf 3162407) (lf 3162407))) (node (node (lf 57727112241161) (lf 15034023952) (lf 1098981670956531748) (lf 57727112241161)) (node (lf 59928820162629) (lf 123158187835456) (lf 1098992666073038928) (lf 59928820162629)) (node (lf 7584194641) (lf 1004400584578973734) (lf 7584194641) (lf 7584194641)) (node (lf 3293521) (lf 936859778536783880) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204359) (lf 3473755) (lf 134148204101640) (lf 1204359)) (node (lf 11745452171) (lf 131948912214032) (lf 114355115524132) (lf 11745452171)) (node (lf 131405666967751) (lf 1135030264285593664) (lf 120953527664732) (lf 131405666967751)) (node (lf 16577880243) (lf 1098983323579875366) (lf 16577880243) (lf 16577880243))) (node (node (lf 3154255887) (lf 138551552344080) (lf 882782498684698636) (lf 3154255887)) (node (lf 7852204053) (lf 1116978477548601372) (lf 8117450195821876772914) (lf 7852204053)) (node (lf 64327403610133) (lf 1080977167783460942) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846119099) (lf 909835982755938374) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 15034024131) (lf 7748434233061047418900) (lf 3959660571)) (node (lf 4362575931) (lf 8855419032465845207080) (lf 1098979471933505592) (lf 4362575931)) (node (lf 778327) (lf 122609103093768) (lf 778327) (lf 778327)) (node (lf 17248952513) (lf 122610311299164) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826971) (lf 123156576927760) (lf 765703198936973348) (lf 1826971)) (node (lf 118211393167559) (lf 1080963973643862070) (lf 1098986069003272260) (lf 118211393167559)) (node (lf 13282196222757368004648) (lf 1004423673115541524) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3473719) (lf 1098969576328445960) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 765688905285795852) (lf 4630683653)) (node (lf 131403384971431) (lf 6715371533333206204444) (lf 7248609316) (lf 131403384971431)) (node (lf 62127843418129) (lf 119860189937748) (lf 62127843418129) (lf 62127843418129)) (node (lf 138555110105330) (lf 97862910935090) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 2214731789) (lf 878304193193394216) (lf 7748569336651822268428) (lf 2214731789)) (node (lf 101717107859607) (lf 8855220874082240544808) (lf 9002920932959310135346) (lf 101717107859607)) (node (lf 9076798001593970114710) (lf 123159932780628) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224719069) (lf 1099000917913403462) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 33537050976269) (lf 113262784577614) (lf 7453331363877431509012) (lf 33537050976269)) (node (lf 12953559197) (lf 8855274920576303972398) (lf 9002902924058358759484) (lf 12953559197)) (node (lf 876647) (lf 134153237331976) (lf 876647) (lf 876647)) (node (lf 3227913) (lf 828739301008310280) (lf 3227913) (lf 3227913))) (node (node (lf 319523) (lf 109963377033232) (lf 828760191729549348) (lf 319523)) (node (lf 1663051) (lf 963880283903017018) (lf 1098987168514900038) (lf 1663051)) (node (lf 62129722712141) (lf 107764957872164) (lf 62129722712141) (lf 62129722712141)) (node (lf 3195205) (lf 882806686598234120) (lf 3195205) (lf 3195205)))) (node (node (node (lf 9740061023700435124228) (lf 3424633) (lf 6789203536828359393292) (lf 9740061023700435124228)) (node (lf 7583834129) (lf 837755298235498524) (lf 909818391173873702) (lf 7583834129)) (node (lf 50033618231379) (lf 1135039060915486832) (lf 50033618231379) (lf 50033618231379)) (node (lf 9150697582724241866934) (lf 882808887433527356) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161240211) (lf 1116988376039227438) (lf 1098955282677825548) (lf 14161240211)) (node (lf 8120639529) (lf 900825489865179176) (lf 990889781804892210) (lf 8120639529)) (node (lf 138003407855819) (lf 9150666042126304673878) (lf 138003407855819) (lf 138003407855819)) (node (lf 909407) (lf 1099000918181838922) (lf 909407) (lf 909407))) (node (node (lf 103914654638229) (lf 123159665205334) (lf 7748524305053594992660) (lf 103914654638229)) (node (lf 141300197728441) (lf 1135017068938100782) (lf 103361073053756) (lf 141300197728441)) (node (lf 8929278100447367282850) (lf 891789698409218060) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 828743699054886920) (lf 3490077) (lf 3490077))) (node (node (lf 127005875364007) (lf 105558753935376) (lf 936849882931986468) (lf 127005875364007)) (node (lf 8634058124478159274122) (lf 109964048302144) (lf 111057654448202) (lf 8634058124478159274122)) (node (lf 16175194319) (lf 120952655151140) (lf 16175194319) (lf 16175194319)) (node (lf 3342667) (lf 1098981670956531720) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13624270987) (lf 3506559) (lf 828739304229896204) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 1080973872201596956) (lf 9002947950159027896362) (lf 8929061901273685835922)) (node (lf 8929206034056095482002) (lf 123159664312396) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140754200477880) (lf 1004413780731969604) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1499287) (lf 1135014320964337722) (lf 1098959680723779604) (lf 1499287)) (node (lf 94905178124558541550665754) (lf 1080973873006903336) (lf 9002893914660080746552) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 6375637000) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445859000902036996286) (lf 122609640210514) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270359) (lf 837755296490422288) (lf 9002947938064399990804) (lf 270359)) (node (lf 11953868503918561476612) (lf 9150666020136072118318) (lf 8117477227315245695044) (lf 11953868503918561476612)) (node (lf 7986815079) (lf 81370236092436) (lf 7986815079) (lf 7986815079)) (node (lf 3326247) (lf 107756703219720) (lf 3326247) (lf 3326247))) (node (node (lf 31338833158153) (lf 113254932774928) (lf 107758045659172) (lf 31338833158153)) (node (lf 59928820162573) (lf 1008919579114192960) (lf 114356457898064) (lf 59928820162573)) (node (lf 140753663541456) (lf 1004410480183771174) (lf 140753663541456) (lf 140753663541456)) (node (lf 3227987) (lf 111057654333448) (lf 3227987) (lf 3227987)))))))
set_option maxRecDepth 524288 in
private def p33882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10c629480af0861526603d83dca91f523c9c68403218d523e20084072135430e86193fb080a4e22974c0ff036e0b8c08c52898d1a049c17f52778bb61bfa49dc047071905ee31280e104f505e60bc818f02f521162c28051073520e60f787d583961f2603187818eda1cf6434873c8eef1784302473380860272393c72726351cb606a872b808605a40784727a63a3f0c396924b009a160c8f08203037a1ccc3e4872b260a4c7c2b0854f0a96072c3b587270eee20bc0e994b30562183c94494a08e5b3f0c8f082030f921cac9828561263a16ac0e5876f0e5a21143c085f50b8d1e067e191e104061f242b08839263a072c3b7872d0e921dac39387d50f021cac98285ab037a1ccc98f854f0a8e1a94353931925d224ec83d804502de08ac10a927700e6086411c81e5290f007404e493b8d4a4c6435185ab06de01bc1f983cf012a133409e8516926b15840e548398e6615e2340c2570b3919f634086e50cf91f2601991e08e57523c399931f0a9a1524395836d06e24c04989931d07ba0f6c26a84df08324c6498586a507f617cc49d89350e6f1c44363472ba91e3f0c2b0854d0a92521c97b91e1263a080c1ed949920f601140e5876b0eea1c9c39b88050f921caca4f930a8e5717cc2a68549291e0f742668733263e15842a7876d0ede1cac3968839108a16742d1853f0a8216042c193012496017401580c90b920fec98c84d5262611ac31685c6a933104410181cb0ed61db4393872b0f921fc4a4f930b29270ffca4c5491a9521dbaa43d48726321ccc98f9493291e3f0ca4887bd0e4e1f241bd854d0a920f6ca4f930b077a0fd461454878e664c7ca49948f1f8652443de87270ff61f241bd854d0a925274a43913307b6527c98583bd18520fe483d94a58086528e0b5809ca93b523c2a6854907b9526605e85f30889524e25384a1091e44cc98c931301ae5262a48c5610a9a15241c184a1091e52741ee548f9f861ccc98f8561004601ec83d802f29224bdc1b59493291e0e0ca5194992631524ea49931ca92f080c0e554938f821cb43a48fc329224bdc03d907b005e01aca529492a9233f0c03d907b005e021493b81c100d6008c00e8733263e15842a6854723c24c7410185ad03961dac3b787270e5a20bc3a48845296e4c2ca5c9319292e4c4c1b8860d0a8a160498083b32921525e2a6854b292d52e635284070b9952de01783ff017a024aa5ad46b0f79528e20183e9294552662a6854b091e5262a59c36f0b561512944c60d0c1e4c4c0709288a96316ac2e454af836e0452a56c1b1022952ae3e094a990b62112a50c27b25111cce98e8733294247842bb92f700821584a534733a3c215dc97b804106d64c742b094a5070247842bb92f7008215843e287330ee6529e0fe81caa94b0fac20294a3a60a01ec83d54a18ee61ccc3e2876b0e4e1f248f0857725ee01041b5931b0ac215342a4838107d60fdc982930b1f860f6ca4fc41108324c042c0804f0731527698c84d52625526e32e810b0595524ea498092a9334c4ca4bc4d508f952563ea88670f79524e05d8fc2a92310641d6548f86d60e0401a8fc2a91b156c2a5838ea917188c34f827ca913197408584baa90f133426a931306e21834065846aa90b1f544338746a90701141c640978282101c04b54818bbe1812a3fc1930322092c37a82cca8fb1784125547b8d26139aa3ac5230a6d173e1bb94748b97173c29d85caa8f3043c304c10d0351180e30186e70c1151de2d583ef0b9951d62dc808507b551ce29f859c81a3034c06881a8800f160c003859f28cf519c3bb44318bd610c2124c357049150de29485eb08691b3e0a8815d013206a406894368d9b1b3437186cea86f071404e802b02a20574a1b547180b600aaa24c1c9289151be29484308eff1cdc3bf47d190561f42a36c8670fa951ae39387c8800f001c000858303a151a63e4946790ce20da3f1c84f0fc5515e1b99456a37b16b42d591bca8cb219c3c05463800e000c2d68218900304040d447318e622002a30c5810731517e3958838a8bb167c2a086348f971cac3e5545b8fb2216c3ff47dd8fba1e1aa2cc5cd0faa219c420477990d21de2a2bc577071d09161ab82448fbb1ccc3ee54558ef221a43c1545390ce1dda3c2c85b0f0951462c1859e8e9f213c3a74107820a04240154103820e040c015544f81fa03ec015436786a20d9aa26c05d03cd512e19a81b306cd2e3e06a827a8c8b1bac373821f049118fe322854b0c7d2b3e5c782dd05a60b6c5674b8fa8962e3c16a8aeea8970b5c16f8ac4a893035430d827aa88f06c4a22c0ff02314c26095812f07b94bc6a229309080a4bc2a22c3f307da4bf2a1fc40526554d6e0c9819b02ed4a3e2508489262d072e0de81caa37f07142a9827503d10a06140928f287e47dc141929a850346fc14c8281052a475284ac37906e64d6c84a933926da1014495892f08be24b2a21c6eb0dc604b418b543f850e0a748e0528fa87e46fe947828d054646fa947d1e705124a3aa20c25504be26a2a1fd1d7250a0a44976543d8bee17ec9b4543b98ae30bc21c8c38a8730154a1bc059035150d612a943384be26e2a18c045071d50be02180f0a85b120c24a9182a85750a4a15802f00664082a15d4291eae00e479c5429806200dc01e8f3aa84f509c86984032829509e202840121a1) (ReplayFast.packedGroup 6 0x1d7e416875e8fd720b43f547af905a2082008c7af00211dd63d787748e9b1ebc3a647458f5e1d123fbc82b0fed1d2e415874a900720ac4014053909e014a3f4c84f0fd1201e43088068f2f21843cb40cf90de033a425c86f10d9206e437881a8f4f21bc3d3479590de1e523b4c8790ed11cd643c8734903321e440c480990f220223f2c8790fc91e9643c87a48f3321e43cc483590962162414c84b105120564258814904f216c41347f390b61fca3ecc85b0fb11e3e42d878e8e93216c3a4481190d220423f8c8690fe11e36434878c8ecf219c3b3472590ce1c923fdc8670ff51b8643e86e090672204370483190f61b82417c87f0dc11da643b86e08c27214c3094545906215123b3c82f0a891d8e41a85448ea320cc2a2418d8ece063239cc76903191cd63b1818c819f1d4406740538e72014a008c73500211cbe39780108e531ca400847258e4a0042abec047071d0bee1a582fa85ff0d2c17f430186960c02268c51d09a112be28f84ae882f148420b43cb86de0f2a1e7c36f079d0f261b783c888d70dc4235542d893a50b2aa4c3532a9151ee292947a8a6f148c29b436983760da2a95c5232a5550c61b99430a9eb149ca7a551b86a6546aa94c3792a5153162c794c4a9db16bca7654c186ee5302a61c3772985532e31294caa9330ddca4c548b8392522a944c34b251152ee1bb94ba908b0db4422548d808a523249dc3731275520e1b99482a8fb0d5ca3e424786ae091a21ac529086955ee1bb9430871b0dcc1c644e38a4a138a1c5c37307150e3e1b9838e87130dcc1c443df86ee0f7a1ecc37707b10f5e1bb83d6971f07245c7442f8a5210ba216c529085910ce294843285930d5416442cd86aa0b32167c355059d11de1bc847686370d4c18d431586a60c52189c3530625079e0e281e683c707140f141e9838a07a213bc1c904ed09ee0e4827a88ff0de423f447986f211e20f0c1c503c10ebe1ba83ae897f149c25f44bd8a4e12f225dc52709750b1e1aa82c685970d541654645814e1912a25c353289509fe0e4827e84f3072413c427d839209f2114c1c704510ec61ba83b0875b0dd41d643a986ea0ea21d5c37507550f6e1bb83da87bb0ddc1ee447d86f211f225bc527096d12e629384b886c70d441b1436586a20d921b0c35106c114ce291853289d7149427544e78a4a139a272c52509c913a629284e8a6130ddc98445318a4614c2297c5230a5d14d62918534aab30dd4aac555585d65552a92c3792a490d0e0d98342a913149ca44417b839205eaa4dc355293555e60239456aaef51341dc557581ae03c23b2c765031955ce01f8382aae3154c31e556f8202044a406c82d10191e76430879caadb1784300556b81fe0bd408b55698362044aab3c12d02e155960d98366aac706dc1b3556180aa555c0f2555f8b1a19e2aaec1b90231556e02e83b8aab301742c783b0aaaf02ac053802a87070dac1c1555586aa194c07f82caaaa7554c242849f09364542aa9d5530926123c8a95553a302129c9c8447b86f211eaaa8c1ad0642553e08f8148aa9b124c9c95395894e124c9ca47618f761d82aa5c1270d1a117c26855498d2a0c52aa3c4c118212c662608b18aa8b17742ed855eaa870d5407f82c690bf218442f554187d6101485e553fa2b64e7c2439398aa7b433c81d848721a954ee8cb93a509225032a9cc6e50dda1b1a23dc62508f554de095809902e154d638886c8aa6706e408a447b81c211eaa98c3b9077a10641d8552f8a4606e43898532862f0d4c18b552d831e0664088552b837214ca3c4c7af0f1154a606b847caa4f549c244848123fd549e914849523f95496292852708ed548e2c685890dfd548610e8314aa3f095c5a6551d86f2035c23d551b8d2a0c5a93bc71124ed54661bc847aaa2f160402795158b3e544e0329511907a1d0e4158742aa1f03fc166550d8a8a074c3bf883486330d4c18c550b86a61a5418c4177825a05daa84c7030c5e1ac2125c3570495541e1a881b306c154162b3859eaa07091ca80c5e90bca157a1bfc36b06fd53fe0e0806d043514de227871d0a6d53ee1de83b9083e0ec21b4c72106d142de85b94fb21420fac86c54fba16e53ec1f490a4a9fb159c1c154fb87de42de85d90b708024262a7cc6ed0dc619faa7bc7050d6153d608084baa9e70fc41f693a2a9e300eca7554ef831e066408954ed838201cc10d54eb8ada0e123e2c82b0f8953a60c7819902311d5e41587568eb31ebc3ac54e78802100c7a954e58aa2154c350544d8b1e5132a71c0e90291538639081bb06cd2136436886f10990d0e1a1871506cd537e383835aa9bb026436780550055536e1b583f70ada0e02a6cd4650ed5535e347870f0dfd53561ba85290a4e0ec2a66c7212999534e0398218a9a3087c11083dc8f23219c3c854cf84a2096c4d554cd8a4606ec29b411b823615cc2b793aa823748142b59206822f045c0c8811aa997038423f42b5869a0ad239ec73d0f7d532601a8380a98f0dd402b80af0761531615c944ca98701ec1ec54c1825e04ac1ec54bf8a4e041c015812903511d76437875ca97b040408c468f8d221a3c2af41e5838a0792a5dc07b07b551360e2944ca9670d4438d82e506d15276858938d293a4de2858d0b107da0fac86350b1a7a6101485854a186a20da2a4fc12109a552761f983eb2135)) (q (ReplayFast.packedGroup 6 0x360414895791c3d06560d18195071e011c0894d4d87060e0424e8483092a126c6c08e071c22387c06b86192a52135470183ed1a9a5a5e0b5942ead271db4a2f876f295215a42fa85c90a7e166ab48c581009e0e6aa82c5812a09385630880cd08d137e61a9835504f2588c30d8d81054e387a562cdad2d2637e41aa835706a2340c0198e15158a2ac4b4881caad2b04f41a3568bad160bd2b49d6931c3e15cc6d656939b5a15d4b498dfb2af23602b49c0e52d195a463b9874304a601a2b47c6192a515a360d1819502255a2e37586f90ced37e6b46968b1bea36b414782910512360470f8df91a0638541a986eb032a5a3c362853315ad5a3e1a986eb06a20d1c0b694f315ad5a2e1a983552d1538561018e14ad1b0d4c1aa82671bea5a2e13c96230c36360470f82a71b595a261968860ad0f0d2c3458768ad0b0c9c1968baaad070c8c07c864b04ce0b4c15a88612d031e643d8567f80820df4ad1d5a3039559f60e381c5048d59ee23984beacf31c5c30055d38c46574a8efc64904ce0b5c159512fa25e4c4415391deac2300acaab9610acef023c0d5814aaceb15dca4156738492092c11081d90abd59c60dc81010a6659be37284bcacdb066427545d9814a1762b35d4f52cd31b9437a860086c306dc1b0547183525934a38566782721a7c27356658e3253cab31c11f0d160bfab30c33b2a15597e38c845528e9597619f8366acb7192c07c82b6aca70bbcb2956598f3a1ea2ac3c5012b0d595e80d81fb247d59562ba8382aca71c6ca5055878652561ab28d651041207ec8f156519f8e07f47bd564f821612fa9f2c6470ce14dfe85b887726fe10149f2564d81be036c0d4564ba7c2434c1f6939ca84f509c9cd564986a604b40d45647825a0c62b22c5eb015e10cab0cc0f92c31590eb118280ac831e9c3d955e3867a578ab1fca3519d210fc64749cb85a6272ab1ec61b0c8158ee09084f329c557a609695e8ac73087418c484f8bd653ac057824b109e075c0ec83af086958de07c864b031a1e8415a5635815607741255627ac4e04cc13b5633809a074ab18c4552c5f17acb0d562782f6589c13c562d8e4214cab15c33f29c158a619994e0ac4f188c273548b8dda522c16542c7858e195c13e562584ce4a22b11c0d504ed588608584bcac3f555c125561d86f20ddc272561b815e092ab0cc64b056920be07c864b105d585e17094a12c131b943739608ac2b21d40a556138ebe1eaaac3c11f0d16561c0a55611843e0922b07c10129a158360cd84e8ac17517c2a2560783aa091c12286f52c0d58260ea824b2c0f068416655ed866657b2b02c21d29d702bca7556038e9a1f1ab00d45f0f7d57fe0da8536a6c74d8c8a284a7266157f62c583aeabf7513c08c55f98a9257de2ac8640abeb0e7c1da55f3829657c63af87b6abdf06c40b855edab7208741b3818f032656d2af5c6ef2b1d1436389850cabd30874a854301823e0c02af3c129025600aaaf2c10109790c0619483008fcf206c3f355e3825a542aaf0c3910771577e37286ed0d95577604a85cd2bb71d3442455d9843a08b2aebc6550dfd57561e085d98bb21052ae9c61f0dfd574638f8366ab9f167cae6d45f0ed956de09695b6ab9700ec04a55c98b6e08a2ae3c69d063157160d88118ab871a4c28386caab83185432055bf843a563c0cd950aab7b1c7cab155bb8e2a558aadcc21d0dc61b9c18c819b2b1d56de10e95b5ab1e1bbc18c43018d160c02ad9c577071920062938800ab631accad7c84b0f6556b607780ed005554b6a968172ab571c84ac555a9a8be210aad3c045071556960e6820eab471dd43e355a18a0e14caacfc68d0782134aacec1030599566e0528416ab331c7cac555978d3e13aaac5c1b72b15565628c84e88223064c0d08110ab1b563425f559381fe0b2aa81c5d32a0556462a5827aab1f0874124558d82f60c6aac5c2ed2941562640c875aab0f1acc43ac76110e956160c981a10225560e0da9474ab0304bc274557f8b1e0ebaab0d4910b99552e09c869f09d154fe1cf842e8a1b1434a79553181ca044aa90c0ff05e9543e07f8114aa07028420a54fd8d2613a2a79c1b50a6553c62f08248a9d717ac12454df811208c2a6ec7310f8520c6425883086d30d441b454d38f121d8a417c18d105d53461cf84bca99f1a2441654c9814e0912a5cc5e1048d529e070862504f9527e009801f01e1523e42586b6a8ff010ca6e546186ee54c2a2ec56528b949de1aa950ea1870d5ca814839806620e2440c1c52ac121feaa9953e812f00dc04b487d8ad652e243dd48f218521e628e954a90ef0fcca79486f880a53c2436c03529f91a46348927690d30d5ca90486784ba533a430c34929bd216e1b594ea90b30daca6448538b5e534a427c37729a120b628e949e90570654a3f482186da51823ddc569294d086e0e0821a8433070410c43d186de0f421cac36d07290e6e1b6839a856f0d3415b41d3837e074a0e8c1bf03a10f361b783cc85670d3415942fd86960bf211dc34f047509ce0e1827286b70d241ad438186d60e021bec36b06f90e161b5838488d30dc4234439786da0e5a1ccc36d07310e761b6839c88cb0dc4232446d86e211b2233c37108cd134e28e84d2882b148420a47398f761ce23dcc7bb0f711eb63dd87ac8f471eec3d1478b8f761e2a0c6c82d0319) (ReplayFast.packedGroup 6 0x74e2a58561005a005c39490591eaa074c147907083a7416414d9083040609ec15882b920ba160c02681d31e36072a394c0cb0a9600b400b83711f46490c80f81bd04060a6c993828f25ce0a8413d827d26da0ac415c830324e64a0c2c1804d00da074c3bc87289f47152c2b0802d002e486c7c8828f05423eec7ef96cd04fa3e7c17b830303e253fc7d156cd853609ec15c8fcaa437032c2b0802d002a486c10181cb0ee61d5c3a18c2900d2023c07556cb87e630a290dd6c90196152491b8c29244e0fcc90d83dd07b651dc2668411241e12b402788212d52119ab64c3ff18510f361f983ccad8f0ae413d56bb8b86310ab4fc54b0a8e005c00996bb2d3e506c1539232ad77466c87d96bb09560ebc8b284ad23195aeeb5d8c3ca9ff16b40e594d929fd5aee22e9489052209ec892569f88ba5a7c1d794892d764904147827b25c95aee14982a704f64742b4fd69f24160a9c9e4569f895a117461e968b820212e2b27c487090a466aad4c4050701524632e964ea8ef15242a38419075a00741ed545980de16ac1f9945907993cd601c80331e853cbe111813506251dee3c7877a9e5315d402081ca9e371de43b64ed78c323b4626a95289d771c2c1ad8eb59cee19c274cc0cd1d313abe36283469d3318442354e8f84ae074273bc7b910c90a1e2a482869c87514c0e84e3783da072a719c01700460272716c385295617226f4c3831bc753742344ddd804609da6ebc55904f137462d6887c9b97133c1e74dc5a92217226dfc5810be616726ddc09509f251da6dbc5fb0b3936ce2c0859c9ae3158c2c085f30b3a56a42e44d478c32546269cc559045134ce01a83830e7a018a3a8c7d10ea12b162d794d329d909a6a32821a832b06541348ac50ad2159c6df4ac59d1e15d46f14269832a09a45624d2da8be166a687c25f04ae2d12684c13d0a3133f605d8062850f156431e42718c325472134c2691a46343c1388de30522390a138cd230c525a7c1aa83511a1237146f48db70c1e0a1c6dd8cfd04e207acb454d099a465a7c1488d091c6d343e6df82911c6509c62c081c306d6375c6e58e2d1b6616b476b875084d309a468782709a2b013c0324d0fad3e343c68a8d231b6e34260208d09040634fa691c35306aa0d5c68dc27904ee154c00f81e89a1f0d4c1aa8d0e9a2b0d4c1aa8e991b5a38ca687ce371b5a3aea138c35306aa3cbc6d68e4284d309a474782711a65341e07883450c8533ce03c822884e35a7c757804f1bc60104794835506ae07ec0e5876b0ee651ac3a187c500c6216405d840107d635c478d8ed100f638b413881e9002602745c1c16f045d09c62a8857b297610441cc426f80da024a134c26f04e2343c69c82691a3638b45c185ad1a0d2e0e1348d1b1706182c308804106aa0d5c67981eb03c2078c68a801d0aa2348ca3583dd0f7a13541c084011a5933ce020835506ae348c0e587730f8a0e0420084051a5a3cd46794b8384d201041b58b83038615143b187cb0eea34540f581ca9a2b5a7c1aa835703c2078c025801d0aa2345468d83db08222082134c04106d62e0c0e183eb0b5609a43a887c507012e0eb4f85811a2909a61a9835504da09a45c1427199fa09be0e1969f06a60d541ab8ddd03d6080c0f081e31b7e37146f4804b003a15442a9857b06d600d41148db30b5a09bc6e583db08222084a3587cb0f7a151442c86111a8e3742137c5ad06d6070c1a9835507d601cc1c087bd0ece1c94138826f17053776b4f8ddd1cee3714b5d8eb4ad8b568c1c056bb8082072c3b9876d0e86517c2fa835506ae16742bd81e92d6b012c0324ddd9c7a36fc6f48dd71bba372a6ebc035009e0fac6eb4ddd806a1604027836d038638b46d985ad1dae1d4430586111ba2351c6ebcdd70701351e1aa8357080210146ee8d471e6b135403d847d07ba007c782c55103d13b5e01a804f2d75393601a8e49809e1e0271ec0331a7d38b61a983571c4716e404282289bdf17d42ce4dd78f8e1d140324d3f809e5af20cacac52d3e0d4c1aa8357032a151c2b085490a9615dc0f181e903d6012c00e801f045209fc69f8dd71d763cbc7268def1e6a38b41b68581038600cc2d681cb0ed651ac3b3839b0c2212aca8c8f049baf0d4c1aa827f06ae08a46eb8e371b6e390c7118e4906da16040de80330b5a072c3b5946b0ece0e6c3068e3c9baf0d4c1aa827f0386183c6eb96c52d6a19941a9835704521604b5b859f1b663b5c41b56c58522378a6ebc2911bad3b5e2c0836d1dad5b0e1f285c89daf51ac3b388210b5e16b420883db1dad34fe69f8cfd05223422b60d60b0b3d5afe01996bd8f02072ab5dc74300c95ae62d68766ad6f00cca8b56b59b8a38dc1488ebaad67097c12b8b42ad63005c1c756af93b626bc12a8a06ad5b15441ed56ab8736150423456a98e621f3a3c0c78100c95a9e3c081caad4b15943329516ad471c9439d80649c7b12aca8c8e3cad4330e421d89f6ad3f0d541ab969d8b1e01740f4569b8832173ab4cc5810729387e26a94989c3701cc2d783ce9c2301bc04a4e0b8aee50c2703c6190c75380ea5485c69bf7158c6fcc5f50b9136b630d8278958b2b146d64df580da02526c0c16b1a9b01ec04e4d038b5a53fa562cac503d6340c0198d4d0ee6072c2b78e1a9a9b340c0198e0b0f8a36046fd85751a9936066fc8df5051e))) (q (q (ReplayFast.packedGroup 6 0x9440e54eed8a4a14a404285b907bd3ace01c8f2d2b22148c294826f1eee3a4c69b80bd1dda114c1d98eb29eef0dc429185251eee12242478f1f1e665b3636285129eef01b42d680390ade21bc3de87c728ca1dd47bb8218ad97186c13e56c981ca55faa9ec5230a4a143c2888f2d0de21ba4a9e8e932d863b541f98d7502de382c36456c38a4a14a41ec83d7002a5a9e2a4838eaa7b54f41f58ed49d673acc2568f10ad3f100c1c2564f8de21ba40b695790d9158ce262960190221efa70cceb303de556470c55918a46149c29285291946334463f83c11daa0f5c1ec953d0a9200541c78e92aaff06940cb8112aa7b149429494c31aea1014796550d894e1244799921b1dfd53fe01780bb29a75a9c0345493890649cc6b4528381ae11fa939c5270a4a477290dc6192a4947ae0b88510a3bb035c23c4e8f8b3a3a3c0314d619ac255646a751bb8d3e04e418c51b98a720e0a716c5ab0ada38b28d3c1b705e252828cfc05d2afd45de38b867ea2db0b9c166515dac0216726f7c2091bdd43c615c91bf04f5014602881d09b9701bc1f88dcaa0bb1e9c17f5045a08a0a441498f56a08b3d741538f78a07f0c0c15c8276a07b1c5c33b86f50bfd408eb5484649eef093c0e54cfd88ba13b467e4f5f8cca130a7acc69309c533f627184cf07e231ca562c4cf18e5200e2a981e68eff18d42e18598878716e41ee4387ab9a072a02fc045008e00b400a80130aee0e1c0e183c3090e124c8098013002a00b41e1849308ba017ca9e4729868a08da02fc013002a00b41e18487092648dc0098015005a0f0c24384932836080c2b081cb0ee61d0c3a580bb01d2017c0048090878b01bc1f9809287870f0cb27918c87870f0c7b984851ed50f0e2a485610a8e0f0c1e2877f0e5243fc8ba820307b6072c208876b0ee651ac3fb878722d21064a49917e8e5315242b085470e52200c242916c926b143c0978518922b143c28c8821825e13aa401c3dd07b6080c0e5876b28d610443c384cd0ff61214306880308da12ac1d791609007080c0e5876b28d610443c38485001a458410181cb0ee61d2ca5b841922ed1dfe8ce90fd22e61834101949707ba0f6c3b58773099a1044a3587fb0e861e1c8b383af083212ac8be846d017a002c03143c5878a4674242918e878b0f1487f8729890a43da1e2c3f30b5601bc10181cb0ed61dcc3b7946d0e9652a41e683cf296e02542e485cd08221334278813d0bde1a8c22a851722f10f0e81d84852065074e2d585f32d85070e2a585490ac2151c0168017002a004c1b8845d2d3e074c39481c32072408481d81bd0c1a0f0c3b5946528d61fec1519029078a40bc2d587670b0240b41d78291204a1dfc81194ed29120bdc13f477f8a96005c181948904fd0f161ee83db099a1044232878709560ebc81643c3840624d20e1c54b0a9215842a383710386467487e860d037a080c1e2916718520f0c3b1c76b03950f0e2c0946b0ece1e1c1e1841107b645ca1e2c2030c1a0ebc2558291224e072c1e2876b22e61fec3b183dc878b080c0de860d06e2072c3b587fb185211941e287670b06441c14e827b057244da2dfc30304f9070e2a585490ac2151cb6481c30b7e43fc879877f21de51dcb6590f08eff183461483f321e20f741ed84cd08221e1c3e7873108ca12b487b45bfad92080c0e5876b28d616fc8bf96cb22ea0f6c20c84110f0e45a22dfc20303961db4a2f876b037a0dc4306877f2d9616fc22e915d075e522413d477f8c1a080c0e587730e861dac3fd83dd099a11ac0058cfc838715242b081c30ed6525cb6490f321ce5b2c87883dd07b61064266841121de3a642c0804f0ffa1f2c1cc41c38a92151c1b887fb0efe43fc873860d0386033474c8469099a12ac1ee83af21e243bc037804f0e491dfe3fd85490efe44a474c96cb099a0f748ba477f8ac2080c0e5876d28be06f4a3696c906e21834148911d0efe44642dfc5810ece30a42df859c8eff151c1d694770822446c1e6c06f0b560f323b1c4cd08c91ca61b88f711eae3dcc79c860d037a152c2b0829105460a747ae8f611ebe09ec13e82b905ee0c0c7ac8f5b0b0616b4a698d0283a7152c2a48017002a004c06581d30c1a1ca41538f8f1e760a947be8763100a1e241498f7904fa0bdc1818d031eed1d8e23584cd07ba5b2c7c147298a9615843948763054e1834065877905265b242a491c90efe1ff43e58c2907e6471c1ed8419082247143c3c581009e0e623bfc46b099a0f74b6591c68ef30a4c8e947638a8e0a9c3b181eb041607dc3bc91e51f4646d23bcc60d0196152c2a485610a8e0a94ac8827d03ee082c3bf83710ef21e1c401846908d612ac26683af07ba2b123bcc779057259423bfc04f18520fcc3bf83dd07b61334208846b2d5220823bfd1dd057246a23b1c5470ac20a9c30680cb0a9615241b882a5053e09ec13e877f0fa6201441f846908d612ac26683af07ba2b142c0804f0732167448a8c2907821d8c2df9218958b0bdc8ed91eb241a482415c830307e6469c8dd89290b062b123bfc2f705621e243bf8f1b0ef20ae48f291d71a060c0c8dc477985ee46d468191a30606467a394c60d06e21de43944fa38572079a78dc5832c651de615382a5053e09ec13e9057208a410c15882b9060640f481f81bf0b0607dc02685ad2a191ca614982a72081) (ReplayFast.packedGroup 6 0x20e4aee83c69bef149c2948df69c3305ac2884dff8b02160c7148cc9243638646ff8483082538a62c08583090a3ddc6ff4e198b02160c90d8dff090e012c7058d609bef38e4aac8df69bff149c2948e092ab23a926fcd6b529a9346629385291a3255646824d618a4e14a46b0478180661e026e4c04d2d7936de3b681ca9253149c29489289b3f1d143e94ac589120fa45624d3783fa0032689c56903fa36da66dc5250a5201ec1ef4c738a46149c6254a318382158cb5c45bd8b7a1662437c5830b0231ca41cc6a50c691cbe01180f08b37149c29485830b02365a230c04d1071012e0258eed29bd012e00685230a4a012cabf8a3100721eec3b9874b08c23b6c28985110de21ba40378e190d9204f404a872f1a25144e29185251a6d1186006856900721eec3b6945f03fa17d4289846110de3b7c66d859a8a270fcc2d5806f0a25366e3ba87bb80721eea518ca31005e3402518cded2afe012c00686fb0dd218046cd92730a4e149476385f51a3e02ec5184d9b8ac616ac1f98d9b0e9a21246fc4d9b87e601bc2918525012a04f42884d91a8da0f32289c5230a4a1dcc3b7874b295202542e6813d0d46144a437cc8b24e63b1c3b987c510de1cbc73f486f86e221bc2418eca9a67160c02681f703a134ae291852908ad28c650f8a3108be28a2689c3ed1d2d33f62b49496998715a40e54c8b82da148c29296cc9253160c2c084639b6255646e443cfac060e021c9c6c50c85012e1c9804b1b3e36441f88dab001a1ba429186f71b3619dc3328c8e80970e4c1e7804b08c624a41f892730dd21bdc2928677191633f42678481198533f6784849718f1322e1f885251dee133c6454929879e0e4c025846324e6148c29289291e323c242408e469253003437886651dee122c67e4463801a3b7c494846319b7199476549298dd21bdc33b44639dbe49cc763848b1d9649cc7638463188a148c29383b31d4212b466d44638a463b0c1fe8c8e88c3149c29485830b023814aac8ea08827149c29485830b0237fcaac8e7a80970e4c025800d1d3a3a2433286f70dd219dc29185270a52344c01784131bfe55641dc8c5888273a2474e86650aca160c230404b8dee0e4c3748677079e003429185290ace00ec714969f0f7a1efca35945f009624a433284130b0634ac0fb804d08c634cc05e84531dc9118e006856708c60ef2209c00d0a4e14a47079559077231cc7658d2b0f0e104c7728d438a4614a42294c738a4e14a470795591d51012e006804b0b061604664404b801a00ec2b38e292d3e1ef476f87bf28be1f1c3a28e7118e6154c0258df31a863a361018d148097514c0068cc91d7e53540258d4303ee3a3a738c5230a4a3c24723c4cf197d38a625084951e31365e70e95591d71332629385291c42556475f492992523b7c78c849524e6149478484cf198531ce2938525250524a629184a119910f3e1c983ce88c7148c294859d0bde115a230c04d03ee54521e7cecf24e63bec79183f31e4e003437486f70cee3c34242866518f10f1e29385290b06160470995591d590e4e0068d972af2391c1e78e8d07da00ec006856724363bec037836f0a4e14942948e7118e231cc6318929070a118423183c70f7a1c943b3804b072638a2738d21b1df6120c78643cf9c8e1bc473885671d263a641e74eb38a4614942798c869d33486c24a8ef6879f486c1e78f029d27122467e4e7187e2486c29185251d0a133c6434e47a4363b1c7678e7f0912100c2918c749b2f36446cf921b1b2e133c1f885230a4a321a1e7c40700760e143de87c70f8251b43a694a9079d38a62bd94d51d59379e30d8dbb81aa09f21e7c06f0b560f3c0378dba9b97186c2df4da38a4a14a4a614d75a8d61fec23484670a820f041ca472f9c16148c0cb819f0a4a55e48f5447f8e621cba0a1c7d90799003623f8ed51e5a16aca9e8e9307d63acc78f94cb1dfe133c24486ab02863ccc306846b001a00141e7949510b5050e0a18de68d570fac2d587ff0e621f643e183cf0006216a0a1c1431b4654f47498eb31e3e532c77f848908fe3b542678f2d0ada0fac2d5804110b61ef43e0946d0ff652a41e78e9900e6391c714861b01aa09f41818e710d5617320a1d53d1d263acc78f94cb1dfe122423f8ed5099e3cb41f585ab007e032c42d87bd0f8e51b43ac8dcb079e03ac6ba8073028638a41158e70a997149c29283792996391c9398da3051e379a759cf2d08fe3b54a9e8e9307d6564437886e90a4614942878511027a3acc6ba816b02de368c364803f2a1a486c42d8c731dfe1f1c231875901d53ace29285230a22143c796953d1d2615b423f8ed50b5601bc01d8eb2aa7b148c292953d0a1e1444b27957eabbb1bc437485230a4a143c288816f0d9154f67bb8eff0e8e3ccc796847f1daa1bc437485251e3e1b1c24584cf0d4a33127bbc1a5032e49cc0894f118a965ac23a3c1a5032e55e4089447f8e8e3bfc29385250a520f641eb80230ab211fa3a3c5250a521d1ca618d748e8f3bb40448de70e8e08d2759c6a31e5a04f4a9e95dc9c33148c292850e8e8f5b246d18f2d0a4614943a384071e3e34de0b685108e8f00e4796856f1dda38a403695910a4e14a43a3813d012a1d2c3b981cb1e2234dc2568e188e8f00e4796856f1dda38a403685ad1d661d1c3a6874b28ca21243b982190b92)) (q (ReplayFast.packedGroup 6 0x43bc3be92409b7336e491390f305264722822d04528a91df614982a723a101463be8050ac9f3e341488fb6ac5b041423e4fe9a40607ec7f44f85ac5a08240fe8f84ac6f004c1d6562da44607ec80250ef9b2e43ea6d1cda321dd588628384e8ac23013c796cf2d1b65523e06e81a8a5e3523c3d95075a5e2420483983eb20e9580e80d8fff07e63d42a69c03329a557a61f5885aa8c704e4098847c8f9300cc67e804f0f910b3608582cc9c87390c3b54f3380825b12701ce030edd2106420884928ca1dd4a3181ca8b0b3ccc3b540518b0a0142af0d3e921ba0fb49d355dda31a0a3c96b4db781ba4d1a3c6c78d1b6d57560d6832f10c156de7b8828f1f7154f6971828f233141168228f73051e3eea0a7d53d1edd05360a6817d029d567e01e81caab2310dca3a553d851e3edaa98c29120dd54961c884bcaa2b5564a638244aa230eb40558244aa1b00041c0550585ae26f2926c05903cd3e4e9268fc703ea3e4a926c20903e64932a7fc2d3159943be90790ef05264712a6fd4f308ad5356902905707da4862a65c13906353c6e78d9219240a0fa491d549780ba07927bacf7503ea3e3215fc059057d524e91985f5246951fe2009046a8cf08242c18d3328ce1672a2ad0451f214d1e182827ca4e717d49c6517da4e645f2999c2671c294a0e8ab8dbf233549ce2fd85f7233145f68be85f522f5486e37386f50cfd47e6381862f0ce147ae91981f5235d469e82680bb1f094686aad81e6a2f346dc8718293234145b61f588588fa351540e8477d8efa1f4442242bf857e079a825d16d0bee412a8b6d23f0bf648928aec043022542260dc9474a09717d49114f3580623dfa799d46503813cb6a8880629e4f17ac22b4f238dce1bd433b4e7f83aa39fa78fc74b07893c6e78d920107de47e278dc3eb0802485239ec03500c61cf442c4f0d8c5e324a77fc23f0bd93bee84483eb21093bde77b91f907e6411a77bc40507d6412a776c3ed21253b969d593ed07da438276fc0d904f53b5620d94ba9d9f45741c04ecb838a51fa763d67d2c213afea8096729d67147cb1b4ead8b620f7271cc6551c713aa60fd94fe9c5b0fac7164def8ac637ba752c1fd2d253a8624d8e529d3b00e40e54e998ace55ca0e9c56303a5029605295d49d270ce4adb4e8f824e567a72cc5751cb13a3638f94a099fb00cc67e4e8989fa3aca742c1f71e3539fe07f916c9cf7010479a4e718caa59ea731c3292cc5397619d95e890db06e4a5e485386d621b20e0c1c110a539660208380840f006400d954483f359440fc82071f19395624e83829ca715c41c14e4789aa0f72720c16d01e138e62ae855b020e00ac1d284bc9c5303440784e218cba588270ec1b32cb9385632482b49c270ce4707c21d23753826011801702ca0272702c12f09cd38060da85309bff06640c881729bf3161c1d64df78dfa1bd42938109097a37b602b81a89bd30814b284de39bc6448414490f69bc70a8414591cc9b7f128425391929b7336e414782a7259536e68bf82912239368e6d18291051e45a26d1d119054e4aca6cbcd9725ca0a9c8924d9785220a3c8cd4d6daba609f26b4c8270ffd354e6a9840107d64d1a6a9d33307de4caa6a7c2670559350e8bc9221054e4ff2693c5e30abd336e377946e9917028421e85d3082d31ce0dd962c8e8f020c26e83dc8def1b9c37786c68b4b1c3c33b41a58e36469a0cbc7470b360db41e385250a52353c2b396c9009655fc9398197034a35b46ed8f151dee39040de80410c2216943b387bd07020faca618eca8b4b16942d58cdb1d9506960cb96c92afe49cc0258d4f0ace166c0d28d531ad2352ca498611019a12b40208de8834b065cabf92730b36353c1c883b90b360db40d28db91baa322c2568611019a120c6f141a5aafe159c02081a50f7a1f1c3df87fb0e8a517c37b8c731d1a349c68584ad1c2931ce2608c72834b148c29283831c320692645cd011baa120c43646f78ace0f1ca8285990bea322a0d2c483092a3bea0cbc59b0722353cabf9273032e512415c83b90dee1ba433f85671b2e376c78a8e59008208046a18ee5034a536a6cbcd430a46365c3368c589b2f1bec37485ff0a4e395472e8e53095a17cc6264d618c365b1a6a7ce890b3655fc9398e85095a166c1c885230a4e0ee46254d3d8c3618f2645cded040634f20d2c7bf28be36fa0cbce0f0b3606940cb8c8b2a62149c2928529009655fc6a792731b46382470284ad186a31241e08c2a999300041c14c8b991657842cd4c8b9992353c6458e131a33382caee4c8b9992353c0228d191c0a38741f786e90dee0e3c2a585772a4a19dc7108c8b1c12121463c4d199b46353c664d6c90095322e71086651c1d24a610e966090df10e458648398fa21dca2cdc59b08c7149c29484628b3734641e38839006615a46f7859b107d20e629385291b2d166e3ba8cfc8af75364a76441381aa03c21e3c5830b0234641e3820312510f1e2c18581078e380429c8929006615ea1e3c5830b0220e46fb886f1bfe14e429385292ab224a414882892afe3324731859b19160f1cabc8413080259fa41cc1a5032e04640d281972a6216042c185392afe24a401988391992512415c8e010af715ec3b981ca8af715ec3a18df8907324a4019859b0b0616040258d6110de37fc29c85410c5219940e58771106a) (q (ReplayFast.packedGroup 6 0x569415b5781867208daa92d5250d9e5e3c373958b2e3308dc1a381b12e31549636786f52a4a5dc61739770aa4b1b9cac589e52f021b9cac589cb2f225e3c21186cf136a5dbc2ef8a130e16174437a82370672262cb7a87b70fd65494acd57818dce562c4f286e72b16272cbc8870b144e271cbc0833913165bd43da879d2f275694b2d57918dce562cbae578b84f6156ca274423af1606e436784232f1e5c62211c6cf084608c22f6d08301763f2a211d78b0d9e5e3c2d981b90dce1bf437d8237061206a421185ecaf1f03f4b86408783320684043944eaf1b16c420d83d6ae335d0c1184b2d965a3852a22c1b905ce51122f6d7190bd9108e2119474af171b9cac59756ae871bf437d85b304525d0c03e81a8af130d2c32482d704ce20cc3d187ad2f0f3854bc2c18305fd5dc6ac9976384620c0c11b537faee2097cbb150b78d9e0cec11b4877a16e4dfc43b840708064e0abc1c50929e55e063678236a5e31404978577f8dea12eabb2cc1f04a62df282ec32d2ec925fe4bf898106522732596d05d0f3526f659689bcaefb01e4117577b864a0c9c53955818a125602ba5c70b2e955de6050809f16d15dde5c5825316655d76bae8a3482930cc40a456f7adee2ff2662c50109ee13f4662497f86460cbc4bf4cb3887632ca73bc62f0e0606bc16e96891cee4f92bbac16f29e55dce150917ea623343c9888c08aee35d8c1298b80a623094c5b6530da61a19949884667a616199c9fb4bb18d122ec2bb7c4370c051b3ebb781b101361bf437d970d041e008407e80550d9e044abadd75b13d55d961938bb4965b2cb412f9764aedf521cb86497d84aa25f2bb6c39f1c415dae07f955caa0b038423e4b8d8a0e1b1a596cb2d1719272e4e5950513d1272e16e89caae4b03fcb92576984ae294abb1cc2304ae2d3a4dec9bd2ec62722596c25716592d765ae825317d95d9e0c78534913b234c12989029117227412a888aaecb094c59a576384aa269abafcb6304a62fe2badc9bb04aa28eabaac44921115d36baa974caeb3579420f9474aa3f2d0c2e18b4e968f2764a8f89f893672d1cbaf89b2aeaf5d5cbac4b47968e095c1298c12aeaf5d5c12f975a968f2d1c12f8b74aeb35d6451957619362277c12a8a1eaebf278412a8a28aebb2dec1298c1caeaf306c1298b78aa3f09544d65435aeae50d4610825316fd50d6a1a951eaeaf5d5c51c575b84ae2d22bacc9b504aa2792babd43513d15d5612f82571681009600c802501395d4e7e180bb20f55d465ac825313ed521e0099486ae9f38cc13e574d96b6094c5f556b58dde1bd4b5a574b8e06307a9a3c6fd0df61bd416781a9291e4d1aba4c3251755523e37e86fb01b2523aba3d19324720a3c96e57458e1a0d6aba1c0812e415d06385835aae7f4b2c1449226ae7b47b4949829126a55cee84793452e730fb499857378b86508ab9ac58707615cce9a885f5269d5cc61f691588ef31de487e572fae5e17ec2fa9006ae5f40142fb901aae5b186c13d5711ae222ed41928a6eae570a4489357298dde08ac18b9720aca74c742fa931aa92716046f752d9a926594c14792d8ae4f013c3eac0330fa95c9602c9700ae3f5c44b8f57238b862feaaeed5dd24654b6696b85f525b15c862d982288753161c1d4571f984629bc1948bb48f2b1e543d94a63863e0cac1968a62ae3b08c411b833904514fc60e3823097370b745cd53ef8e161c3462e4ac5a79a4e1c9f78ac527e15c6e5f28bed09822f8aa7dd4fb0b0e0ee2b8cc589041d5c5e60d8bff08722fdab8ac50109f2321a39ec56d0e795c4e0d6832b2dea57c40a255f3835a0cacaf996f4ae230cac18f8a60ae1b1bf437786fb0dce5c32b80c6fd0dde1bec3739700ae1f16c41ed570d842a083c1739700ae1701dc03a81a8ae13004c00a80b0ae0f03741828276ae0b015c1d6570384ce58626fbc6e70dea579429985871bed5c06a9181e8adff09f416756fd8b6252eab7dc20f039a08eab7cd65905f5052634484f902420522b7bc4f917e95a4e31f941ca7e75a4c10493f2ac6f06e429b85dd0bbe1b9c37a95e50a6637deb1b8df6adeb06b4195835aade711bca7a56f188de189ab77c5530ab217b20a4c14910eb21d4a84569f89fe5a7ab76c41f09795bae0e281c905915ba6a5394889a4f179c69356e7886e105a338c7030c5a19c2776d34b1dda4cda8c3d18709064562b29d18f0bea46320ddc1bb2ca55b9698e92f7080a41eab71c2f324355b861bc8375096d5b7e08582cf291207241bc86250abd585e170961703aa20aa877d0ef2089134614991cc824f1a3409384d0ad275a4c9f95267839a596a8f5d1eb03fa07b493356dd8c321902b6dc6c50c7d07e66f481f8adb306e429b4df787520eb4ab7801f1bee055407856d785ce07a2b6ac01303d15b4e1799176ada318b435856cf816206a2b66c6310c5e2c5ab62c407213d58b625e962d096d5af66308631188d5ae63188c968fcf3a3c3f380a4ad6b13ac0cc84bead631a24090969f8d6221d40a4567b87824d029f9cf8903fa403a7cdc1fd03da3e6a333c66727e546ae8d5967aad2707ec919567ba44607b493051ab83fa07d48d55673841207cc0fd91b2acc7142cac0566182160b3a808c3f3202159760fd90faaca350040fe9226a8ab03e4257467985ca19e2877c20903f643ba6cbcd9721df) (ReplayFast.packedGroup 6 0x5e74bcfc0c50a423964ba58442888f111c3f9876eae9b1484ba6579d87ee3cda038d46500e2086c0918724af371c541b1579989b211f423c86552bc938de2ba8e36af2f1dac67e57958fa65e463ba8cfcaf1f1c64a9556a1ad4230babc5c6370c72349abc2c3550ca61bfa1e1c08507855dfe02e977eaf0306e42985439a87207a2bbbd777054e0a4488b506ba0a60a44835577f8b1e0eb2bbcc65909795dde87682932385584eae982788603047c18096132ced5af6b5e86330c5e3112bb8d77112b618c44bc57718c6618bc4ac576fa32a45641f49172aecb173cbac83da8c43188430e86fe98f331ec3178c78aec31c7cab65759814e0922ba6ce592e9611023c6c78d04c15d2e3f987c0ae33185c30a86feac83590417e570d8c9e19342af57058bc259e2b7dcbcd04ba2742b74c6512dcf0e7ca6896cd834210cab42c6531cfd59ce22690418bbe1c7430343d587aa10d2810c70f0d8d2afe8108293208111d631b85a480d3194425e406788ea13aa000c0690002019a12ac255157e26841298aecac6f4c44bb0519f8b161bfa5e2d6cd2c6d2d1eb428bc4956b53bc0b9498fae9a2d1a12acab504be09544c74ab5956a095c4ca43a9a33e092c2f583a8acc71c64299412b81de03b41ab9557035204acad65637962a18cc5954aef95de268c12f8b26ac430b9ca23560b864e0cb45d74bc597de0c7c5e255a5a7d65084267940eab3713c422f940ca26344c49d455478aa65c12a92c1c901f603fcbc54b2d808e0e2a0bfc5b507ad05f60bf817d165954163da87b10f3a1e94bc282b4a9f70d04add549d8dde1b8c300549badd2526aa4bc6e30dda19daa38c0ff059d065e0cb800ca82306e49f2c71928e94f760fd8e9c9e5b013c2fa856304123cb2428c3c10ba61c142e184f50d1217f442887af0fd6134c0c28414a1770dd485d49c594862bc41948ad0931327144c44e558062395277fc5b31dfd2da62ba8b68a7071a4cb104ea1806a3a8274ec56f1d394c5e3499662859b1974166530f8b1e525a76ac5b11da939c60828e70a5e70dd4a3852f1895e53ea468c8d118b138b601f8e2c9bf3107c6fc50bb8b0e157a84cd49d21760fdc1ff83e5213141de978907707ee0ffc8395077a0ee101497952f1a61e4bf41fc9080a4df4e6c86883ed27b923464688c4092d725844b5845f12ad49562d883d6a17742ec1f383f9270542ee85283e1217546d643f9553093a120c8c451b1904e1f028d1c4f7197d460e04184e1027544c6a078491233521be590886f16093e663f888430b953dd67cc8f75040607bc93545898b12078a896d31b04123f0a4e2c9c5049a096c5bc498993122baa80dc56929a53bfe2c48efe9f3b0ffc1f290b49d6b3ad4937923f03de406a75aceb51f1e07c47ce4eb584063ad285bc487093250327cdc49f092e12148c14f999f323e2c0f890149eeb48e40fb91b09e6759cc7cd8f749d6b46d40fb923e97c344b489c848f22612dce2b4942496d315b42b3923e96bf15a42b78575274d2d762c481e496a72d4c2538491262d2d4e97f849325e9183e306860f1f61272e4e58fdb1efa07c47ca49cb939647cc0fb91a2939707bc1019254938b306c1288b4893132c8412a8abc91a31304625486590ca4e749d58485272d2196432848309365042432d41d091e501a431c6252a09203601e8f628fdb15b408d47b998ba0b645cc46cfac9a11e2343d183091e4552342c5751e65176632482b2828b1d7c0a244af86ea0dcc1dc4319843a04b419c83188847087419d822e856f06e437386f52eb102fe19692f12de9029621186cf056e1b3c37a9771216e108c05296d90372177c2f786e72b1607ac3dc80bf0d0a2f84257843b17bd12be05f86e72b16108c2ef80a52db242dc3dc81eb0bde06e434284af05ae2e12257c0bf0dce562c21185df014a58dcb6c90b70f7207ac2f781b90d0a5c6c373958b0846177c05296372db242dc3dc81eb0bde06e405f868517de2f843678b412f0218bc5f2834f0142148438186ef0ba2191c9f28b8514ca218c42e80f9035620343f587690e6a12bc2ec8689023a11741df84eb17cd1a1637385d104a606bc16e870b16be5a24317832d0f6a1edc3d9885f0fd6212ca3a8533086e13b435886b70dae1a14343866f0ac62d4c0508415082e0dbc2c08db311a2582a05fc7b9216e029421186e72b161b3c4e596d90dce562c4ec96d92c6e5e044fe862f017e27cc26089f0817f1c2c05f89c51312192475a96f4817f1c2c9f28983017e21923dcc423014a5b64373958b16ba108c05296d913f51b863cb8d4e814b029421186cf056f176c1188229003a5c32052d0b7014902fe3dc96f4814b1b3c373958b2f1e5c6436786f52ee25494bc784230bbe1b9cac597912eca5de4bbb834d0c920b5c05280bf16925dbc2ef86e72b162ffc290974b0dde174437a977f02f612f41c8959b0fda1fa43c586e10d12305409c831b042e5bea05fc5df2ef2174437a8253035e5a245b487b70fd612f430183912dcd0296211976f0dce562c15b8b490846177c5ff95252f225ddcbb2862f2ef21b3c05280bf018618fc7aa40a597ee0b5c60880f90c920d3437780a52a8e301a052c51f23f2218c40687eb031a12bc2ec80a5023a11741df84eb18290ade373958b2a4a5e44bbb82d70c925d9412981af2d122dcc3da80f90f3a))))) (q (q (q (ReplayFast.packedGroup 6 0x141cbb39382995f5ad42164ca78d2e1a6c2af4c99944e10fc66c4c6d9932329c3168ca8945b5aa41cb48598ae25f1a3f9c51f18951efe516862d1455181637a8425097d16662e18e948a0b1c44302444798de18b46364441995e18b4658437d9b520df43df85f30a42147c22388590a0a16641fd8d691dea199424b84410fe6130a42cc51f1d0e3a0c33284851ebe130a282c44706fa17cc1378da90a42110c2828ef51d9255f46cc84932f821ff43f88441054a0ffc7348d6b02de1fd60228d4c8a0b09bc6d48505093e1214abe8d948a0b36a41378505101e1fecbe0957d1b2a0a9c6e945999e163be42428f98888f36a41be85f3088e148442c84410fea20542cc485986fa17cc2218da90f7e0fec1ff88591cfa3a2c6ad84d51c3e1564a94974b9b1635461538dc090b30df41ff83fb0be6110c6d488591ade358c26a88631a920a446a8485984de50c2223cda906fa1efc1378e87088e0ffca188d6a888f34a46d4837d0aca111c6ec47bf8aca0fdcbd797b10fe21efc42c8d288007148428e8002aa7f125c7455499ad32345a820ccfd1bb11fce3f988129f333c2c77c85051ebf5edcbe04e459a52127c67c4d579b3a127c785483d892e12946cc43cb818a00021bec37d04de36a4abe8da5054e37aa1becda90aca3a541be83f907950df674a8da906fa123cbe087fd10221664789437d8aca0df476c83e107975ec4789437d8aca0df41df8f010aca3c84be184d50ab254a46d2803f07963c4a412c03b2f3e52541c040738a42147403985af07a11fde11c969c8b8b5ed441297a48b7f218c71f4447840617cc29084410fe21fdc421883d0b461674317853f0b89110e29083e52f6a11043f887d684df09bc6d484470ac2152422185bf1aad344ea3596991d4d16fe2f98045086e180c72281fd0b7e3d7c3f887f7108620f42d18d130c5e14fc2e34f5f8a4211041fd83e51e163b2403d94991c3e027477a850902d6331c2498d988b7f07f42df4e458be601142908dd90cca391422083fb07ca377c6e6807b2932387c04e8dd30a1212146634e458a3e1fd440a84c89aaf15846f585fb03fa3c4c2dfc6650b32168c40a883a8b33199428f84c88a0b147c7af44438bf616fc2b08521088611043fb883d0a0a37ac69d8f13040619942d145058a4211043fa8829027a14142cc8d571a91110e22183ff07f635246b78d5785460a9c6ab816d1a89110e6f584431aed141628e85991ade1a9428245bf8a4216fc6f58d490be60ffc22087f5102a147c6ec8e018cca1322640c521208116fe22185bf008e0a9c6a245bf854e351414880f101aa35422ccc5210be60ffc22087f10fee210c41e85c90b9614fc3178598888f09bc6d484471ae637942df82a7052236847228047082516fe79583ff1901111e6f28f2b1b52111c2df8c819e56147421b86030bee322464687ef8a1238022dfc3fb1e3a05ac1538da0888f09bc0228f2b086e180c2fb809d0a42147c21b807b00ea3b4c1f28c31190254fc635426f9b525d2c7cc826f1d2a0ffc1f28d5b1cfa16fc6e044438a4217ec3dd80c1088d09be7cc974b1b52148474a826f08861fbc2fb84408b7f01ecbdf97bd0139110e2a4946d0ff65ed473e8e1f2f523a0a137d74b1ab65d2c6d4854b0a42030422187f90e9a370401c82a704de0a8c1488d8b1c4a397c71a80d50b7d5f3e31994589f335d2c6d48e951d160fec35285210bee3e6422057c587f63a521e4c5210a3a17ec22087ef0fee51b441e83c90a7e344a1bec3f509425ec4be2837caf9b0fd479057c58f7e1fc478997af8a420fdc2f984408797147c24d86652f5e0e0a001c7cd28d61f643de83cb00060e02bd8c51f093619941be97afac02130abcfc5210a3a5ebaba5cda90a965f143de974b28da5e7c69d8cff07ee5ed4020885b1a3a349426a9529054e33e2bcfc7bf0fe2158429080352f8e5e7c1fb97b0af8b1584be6803510b25f1ca6d97c4af9b34ec67f804129b55d2e3e188292e9634ec69783f709425e92ba5d74b2f97126c2508f0aae971584be583f72e955f2e2b080352f8e5e7e6f597c52f3d5d2e062974aaf4b1474bd257c587ea5f12be3c48f2f8d5f26a6e8382af8b0fe41f097c4af8f0e0ca6e97c0af8b1524be1cf211aee3b6470f8f00af83147428f860d08c95d2e29084432e960df2bdfc16b02de362c1528e5eaf7b010cbddc2a71b155ea6306851d0a3e5ea26b4c51d0a3e183424597bb1ad21192bddc51d0d4a122c28157a988ca5e762428e8690b7147428f848f0c1a5e7442d57a58d4a140abced4dd08c936a6bd48da92f3a3a6abd0c4c5009e203ca3583969b535e846d497a51e0e3c5cbdcc51f090e1314bd597b78ff6203abd2d7a92f4a152479b83ff07f60f946bd8f251c3e3b72bd2d7a5286235eabd2d7a52f515ece40a87ceaf535eccbd457b58a4214742d583c8af535ea479857b39e6235043fc877519fa37c2bd8c0c508855a66290851f2d315ebe03783ca86ff00fc248837f2f5b5374bd5c51d0a3e032c2334825a8da2092bd4c5210bf61102bd0cf372f4237c4798876d19fa3502bd3c65129e941066188c27208230babd0d7a10a421fc422085f31e615e8e0278396af435e8cbd08edcaf470f9479b57a1af465e946bd807b2f423a6c02394a2af4b0ffc79b57a39e4a0fec79b4d8180863602bd0cdf11a82) (ReplayFast.packedGroup 6 0x18642738199033a1814b8c4cef89be0f2428f8cba99cb147cb064ce1994e157c1e984e899bf141c29743c9886e42241e44cb987fe0fe474a4a858a3e2a12654c6170c32381264cc63f04dd0f2628f83c9086e31fca408c98993f382c6c54c6d830e1b541689713017a33e2487c1390d3e0c5a1b1c2f106c51fc678084911d29137e21b9088879310dc1e481930342137c3f894750a3a3394628865129a11fc626f83c9034209bc28e84370cc21fc4628839f19525704a6847f18792064cac844df8792064c21b947509bd17fe1fc8d7689bf0f240d3851b04de243cb8c843709be286c21683770fe224742ff966c8fe30f2448784df18da10dc50d842d09aa0f4c32c8651034e146c1379719193e1fc4654c5770769327e13785e70a9e19022f3c37704de10dc2f3966c990309bc78583f507fa3a1c6b585772af531b648784370792137c50d8ce2945730bc4fb843f18ad286e37684b12b61137e0d381a10a3610dc37f84df06ea0e9c213839f123a329c4b3ca0d185d137e25f84df0859243e1e481a10dea10ac25e45e78aee11be23785e68faf267c21f8b208bc7146c23785e30dfe136c2f3ce8b07ee3c822f1ccef07ee33c2237c3f52f89111e1fb974c884b179c1d38432879309bc1e489670dea109430c94f4884b1bd4b7085e304de58b41cf8425088e15dc1c680192175111e2ef851d121e349c50684470fae11bc6294967879210dc219839f0a3a10dca4097b0921f147421b908912cd1efe2bb8388888f3a54789849d09063694a948f00879310dc1e4946f08660e7c2ff8389088e110a0d1d7190c32068a223c3c9086e51bc219839f0bfe111c13783f70f7d111e21b8433074e0e7ca3783d306ee09bc28d87f1121e157c22381a38c2a068c25d47f186ee186426a855f0a5e24c23dfd46f08660e7c1c4851b19de3a1c3df8e830962137c37f47bf8a3633bcb8c84811d16136c37f86510c8117fe13784370aee17fc22187bf1d2217cc8448c568f7f09bc2bb8443086e0fdc6408c2f0be614bc78784d509063bf2221ce951e26120c24a8f0109aa3c821e4c26f086e177c3df84430aee0f2426a84250a5e0ed462b8c2f0fe25f3474a47f187ee11be2f98e90888709bc21b87bf0c321bd4b7085e30bce11bc2af43c984de15dc50683c90fae39f474885f308851f5e3eb97b51da637342f9974c8faf51b43de87d70fe25ebc72c8de48793283476c8f2b079237aa506c26f0aee1fce3f98ed907c23a523dfc6f519c612ec2128cda88df1bd421b801908de0e3c3df958328ea00940c884bd084a42623dfc6f52c1e2472237c43708de0644a3a893088df1bd4a68890e888f329c37f946f0caa0f4c2af426f88de10dc844846f04de1c742908447193e318c21f8a0c888f14846d4846f0e321c4c13784470e3a1efc65c862d196d1efe137846f0e261c646d48521087e1efa3f9c3e507ee39f23dfca190c5a285a137c4370f7e09bc220c6e70dca5b9a1bec5530aae0e9cb36426f84de11bc38e84410e2610dc6d4837d0f7e1b9c3f98f2b188e5aec61447f398da10b41cf83890d211efe237851f0f7e1fcc38c871d19be320c21f8a2a8fe710dc844846e8f7f11bc220826f1b52148428f84370fe6286c31687bf0a5e51d42838193195231b4a3747bf9b52286c316846f0a3e1c7438987bf190931b66ab95f0943711bc21b851f18e2422438e8a1a8fe7198423784411b52147c21b86e70a5e141c6b48c6d0bbe286c3dfc6610c5a1efc21f8ce088df0df46d487f30d2211ba3f9d7b708df1fcc23784370a3e0eec1cf8cbaaf6f36a4137837d2f6d5efe787849f1b415ef6373842c9aaf0e3c023883d1aae1354bde849f09263bd2bdecd99090a36523f9c52104de0df43f98c9d1b525ede787849f2afa3682b74c13300555b3641e8d56abe357c424d8497090a3a2c26a8e82abe33a1c24784a11dea135478547f388de10dc1de4691add23c3a237c521187211041378da90a3610dcaf883790fe611bc48e8c411a4e59b425883a7194e157c1e9946f034e1bfc4fb869118ae10fc61746918a361a4438b8c5b0c5a3162b36cd27085a10cc1e981a12ef2157aa9fd53f1d0d57c6af887f299b706640d08cdb09d557c6220843719c657c437a86ef084a59b425d55f1820210dc67183a706ea110413784bb0dda1954ad8946f07a624742af55b18336109c2754ce3897212dc0d086f50865326e28e851f19a21bd4a7a4c7d8a3e147463e851d0a3e326c6244b57ab620d6a512d5f106b5110628f84410a3a338c21b8b5719361c7466994cd181e097c5124c7d8e3a334c63e843f1449326e28f851d0a425d546504441886e338c5ab8da90a421474220839f19365b343198cb0ad9b10dc67193e58e264222220c1b927ca51d437286e70e2612f4b66844096af338cbdb8437299a1474bd885210a3a30dc5f389f50bbe51bc1e1825329d62d5abd8d7b118a55ede21b819328ea5ea638e97a88883148428e844119355ea628e97a92f6330b421f89f4af53147462956e989363a42671c51d18a2147465f851d086e36a464396e919c610fc51756e98a421474655851f19a2177cb74863119c95d9e0d084beac1b289c21f8c7eab2f10b421786ef2c193e6609c959698db148428f8c6c9a9b1c4c6a64a1b943610fc65e4d69990632143168c708883148428e84409a9b)) (q (ReplayFast.packedGroup 6 0x25161938052921b194c33f490996a62f821fcc3f921c2429c1fb90c8920331e431996b887fb0ff41fd90a487f324041fc8405280524069d583ff271d230e46183f9080a4ffa461d3a707fe4e2a459c54d0ab6230c49c892b126e24f449785970c5a18ecad243f587ee0fd2453c16d046d202ebbb92a5051e456a3e8c4830936433a3d4d2f72626124489947a38f463e749e683f321811e8e9fa90d307ce4f823cfd48928990b36710930f05991e4e1ab871d0bc21bfa3b3c2dd065a18bc15647558e2e0ba433f4753aa8a180237dc56f1b8a3a72370cf1f0ee50fd61bd887b07f20fd486c46af8d5e463c9ce8491280d1abe8c3849d090e4e5a2e6c5ad0b990f1e1e38de08c2702ec79643c7801a15a469b83c70be217ec77445f18a7634aa1e3c3c70b3a20fc3ba8cfd1a61174625696908a771bec374860085fb1c9c98f9313091e124c97b957d22650616022809c82fb01b40be41838266038a0bec17d0a7614e43e8821882fb072c091876b0a7e519410c41258ad2080cb5b41239c86072a029c2d704ce192434587030c5e5414370817d0f26217443588611a9e0aac8fc866f0d621abc072803d037a12642b184ed0ba21ea473182ff05fa06140c18187023a048c09285ad1c2a5e243cf87a30be215f4405820303e203ac3a987551022131445387670e4a184c2568052914f229c459890903660cfc0ba48a798e6229c48095ff1219202e01e81cb0ee61d5c07545d18c5e1a2c381826705ae1b8443586af0d6213b4324885d0cde1e4c6a791f909320aac072950502fa218415886610f3a0acc70a81f101e6062cbc485d10be2202c40d8c0705da52ba40dc1b90225202e4058c7305ea54ca405cb2115d61fce38f860082fb0b5c133817c8dc31e643d297868c0b099c73180e90dc21ea22ffc4f110f117a6279963b2b1221e228dc651096d11be40d880a87a70d5c2f486fe84df3cf47aa82911e75069e21985770a6214bc0c787191c0e0f4a0d1c437034e146c0d3843727ca11bc13786050a3a14840d1851f194255e4223851688df17fc0d185210a3a319c3f994c308dd24d60478c668c0b10dcbc081a68bff10dc0d3851b886609bca08863e88671c4c66f43d389ce1b8c29741a78a42068c0d3851f19460f4c328851d195610cc21b94f508e2146c1de804701e1146e29081a3193a147c29081a3194604042198a910226045c0db80e917fe31b450943d38a3e14840d18ca307a609bc28d81990c82186430a84ba8a370f4c0d185210a3a32ac4a389450a3e328c28d81a70746329c30284eb0bfe005413795f707b5181613783d32db917fe1e981a7086e0e3c1de446f88de17fc74a4137826e5ba228dc1a30a42147c651826f0a36186430a84b68a37068c29083d30a3e328c137810100d21902219c4330aa6146a219c4330a42068c1e98947128a147c651826f0abe186430a94f48bcf0cfcae844338346148428e8cab0866142c1e9826f0bc71564321451b8a42068c137851d195610cc28583d30c85137e03f83da88df0ffc1fb8d5a888f0404ab4443388660f4ca18826f086655e429081a30a3a32ac221c12f036205ca219c521034611bc6344429a8d60e521e9c3d304de15dc2a481a30a4252ec2148c6904de15dc65c44299aee35cc6a48d5b0be6111a1e9c1a30a42283463443c9ac2a1ac20d3c1a30a4230e20d1c1a704de15dc0d186e5085210dc22083d3079210cc617846f09aa53d2219c1a707a610dc0d184290882259a0d3c1a3085210dc22083d31456068c0d3826f0e2e1c4431d44298a3e0f4c0d18ce519b21c440d183d30a3e10a40d38ce519b21c5c31e826e88530f4c137851f086e15dc1de8c4a87a7068c389871919310f260d1851d0a3e10dc1e48cd1088231421e4cc7d086e068c22097a8834f068c0d387210e261c641e9826f0c361b9431486db0a3a060436a851f086e0f2466b8c0f19aa5e042768429084a0b4416c9593174d10a628e851f063a0cbc1918aa328862f5a212c6b12b5e5d020d3c3d30a3a10dc0d186e50dce09bc30c851f19a210a40d343d384de18640d186e70dc61b9428f843708660f4c2738e050332109422184bb190232ec55284fd1df2121c2418d9d2af23a2a221c42503461b8c137861907a6139c0cc86e50a3e12ec63f4425834610dc371826f0c320f4c273818f0a610f4e0d1826f0d7e1b8c1e4842507a61c5c31f4433885a56c4a3743d38a3e336466e8cbb0c3231fc49a85c307a613aa212c1a304de1afc38c863e87a7110c7898f012af2121c6d243c9834609bc30c837d8dca53d20d3d7670865068e137843709be33bc0d386190c2a0df40d18cdb0975068e13786190a36326c0d141a799de137c1378437034e15dc1be8a0d2bea30ba1bec4372902178c2128cef09be1354671839f1455069e21b8cef0bc60df426f83c90a36254c0d3437d86f20ddc1ba8cae834f349c1be966d194e157c1e9946f034e286c37f45e389be0f2428e8cbe884b147426f8425079232fa214c39f18a1109667784df079210dc2129597073e3102212ccef09be0f24137851b084a069c21484272e32254c2f38c74884b0f4c67784df04de10dc21286050dda1bbc30b8433073e24741bb826f0abe15dc2f18c2e8c0b146c1378cef0c0a10dc21283d306ee137c1e48cf10abe15dc2378c7499e3137c1e489528c0b) (q (ReplayFast.packedGroup 6 0x1f44865848f21a92a5e2c586510761230e46190dd1186431446183f7214528c6518824f049a277a518cb4504b226c2516d0fb05164742433c867234a07d4901486783fa07b492d485190a207f40f6925e90a3485c0fa91a88a8715642a1480b90ce214440549b784ba2fe242ac259049a26ba428c24f049a279a405c9b704b22d2a402c43b16191e7e01f838087470dd41d18105097611cc2af477f8bc202923b8d77d046d1d962ef973480bf0e2c02f83888eb3194425d475788722142392c7112ad9182e07f924c8ba31974b3045bd9016481a2a2c1b72a1d150e11090c289b70c9c13396252cb25862038c071080a470c2b78071080a3aa47d4400181760002235c79f2ab10e6e81196908023121c00841c385ce5a7207ac02f0c2503ae20c977e819f0f0ca7583d8817301fc20e83d88167367c68a408b89b605fa038c071165a101c1f981c300e232bc07590e703f60e6a038c0eb03860ffc1f9840700e24b1488e92b52afa55e42b0854b25964b1c76892c1001e4b0a038c0eb03860fcc038911b25763eb495c9579257e471c332812480e303ac0e1808b224a3d748908071223e1744bca90e680e303ac027802f0386101c8918d871b0a0db422e84d50786439c88481bd00da16b43e497972f2a1c9405c80b300e25a4407a80cf0ec9022e075839107e6101cabc804701164b847da92dd25aa15ac00792cf01ae0e3c2a58cd6811755e407583912afa151c2b085490a963b4404592d123a23edc96b92e50072013c25684850c1a0e6c0f581ef03fe492494582bf097211ac39d82a3252e05b46728a9688d751ac3fd839708ca104426683d6873700e47248e9c811703ac1b683f30b0211ac04592db239a3ecc305860d010a5e5c51892748117003c8ea8fbb2f2a1742007c4ad0b020db433284850c1a022c007800b07361f3ca3587cb106a20dc2a285bd0c6911ae8e58fb1024a4b4c33292cc81d7070c1ff83f3080e11ac07585630a860ecc7d59119255a4a9c955957d2af2152c95991c50cca080c67e87710eda20d4a2f85a30b8651742428ed12551150e1ff840707e6070c23580eb0ac64b1488e92b52afa55e42a592cb1f5e4b0c8e482030cca3a743b8876d106a517c2d185c328ba121476892c088d711ac2a1838d165a44722a1cb2d223111ae596911a871b51dc20c838d00260054b5683ac81d74b1c1d992ae811718342c0856b095a199423487fd0ff6517c42a877e8023032c1b88037009e12b423585430a820e6c3e987590e8a0044075808b00c111ae0658037009e12b42348cf11009070e1f984070386005c011838f0a9215dc2358757054e4afc72392e08eaf473c72391c688d7070c00b838f0a920e2c0118c9b07e611ac3ab860b8c164b5a3abc1c3002e0e2c64d838f08d60ecc2bb80370eae127c2438a2c8eaf03946778d9688d70ffc8e492c325824b1c24387568387336c64d83ff038647243ab92c68387336c67181c319be11ac64d80e5076633bc8e882a1252e365c3628d2b8aee190a677c0371a5647349668cef255534ae01b8757238a472c02784ad2d22032c3e98cf18eb21d140758ce5811e01820e1cc9b01ca02241c487bf0716070c8e5875725a1338e66f8cdb08d6326c1f98cb9238e1d5c95d4cdf88d6326c1ff8407239e4b5467192cf2a3212ac1538cde99c7473c96282a719be4b8425687bf07664ab266dc46b07e6101c6718cdb193600dc1ff91cd25864b340de83710196124c96d87bf25ae0ecc67e8ce5255533be0de8cfd06e2032c672c04f0f921dac046872499b74ae465c92d499af54642558cd71972336c8e74cd799ae471a671c46b193600dc1ff83f3080e127c2438a2d2a3212ac66f8cb9256a471c95f87bf07664aec66bccd7254d337e97092c5239e1efc1d992dd19b74ab466bd7952d2128b61ff91cb25824b4c3df83b325a24aa467e82031c9111ae64d83ff07e6101c2ac854b071e0e2400a8a2d08d6127c2438cd70766337c1ee8cdb25ba13549684cdfa56e186495f4cdb8ab20f6c1ee841119b6186426a92e099b7472c95497950f0d335e96292b51c8e4b02516c3ff07e64b5c961860b87664aac8e692b907b65e54208878688d7152c1c78015071215643058c9b07fe0fcc2038cd7258e0ecc96e92bb255e391c1ed83dd009e4b4420884cd019612b4516846a99af326c2a58389071e00542ac860b07fe0fcc2038757239e471c8e483dd076613348e28cd71c8e472a66bc0cb08d65aa42e847578ac600dc67e82030ee6534c3ab8743011e019400580ea993703941ff83f3080e32bc64d8f791f6a3ebc7d683b31f6e3eac7d98581208a15dca2b8015002e33547d880cb095a335c305855908d20f6c3fe84110f960e5266bc4071f6a0a841c98fa699373ed47d68c9b28ae005c7d984871f62335630c8cb989aa11f2657c389071615247da8fad002a017c7238fb099373eec24f8fb299330a4415182a722293206640828f05424a6a640d14d051244a263ec2ed06c131e6198862f0d6d052e08f832902950d8e38d83628bc715242f147c984061f22607cc0f134a097c5784c6da82617d4a0a4c0f84b609744f54a5b94c65dec52d4bff8b065b025f0c55908f90d9e1a0836697af149caeb4ba7868257425a9c11f05f5179e0d985e6943712d41d84a0d8dae0bfa4b3c3412f35254e2a385530c85) (ReplayFast.packedGroup 6 0x147423648f38aea59fa460d64b11824df41f9909e91df0bac13d48ed8052006c72048c9804e006ca5148c187d623b20bec03902f922fe019856f1b8a072a44ec89d11e52286013801b01392276257888d06e622847f2837726fa12bc013801b018a02ec9c3909f013a22fc95788d3113a095c2f38920917f244c22983c1256a246a450c4af1142008448188d3111a23dc12b88c12b322482450c4af122212bc45f88a911420c8447a88ee91432284013837300360ddc46448f5895e22fc4508359004e006c446809d2bb2227245fc8bf095e143448f48bf914223e40f584af124a23d447d889f12360c8c94d84ed117d23ee257892511ea228447c81eb09ea0cb445fc37306ee0de48f7934526aa4d742ba88bf02d62f6c248914491eb2284257802706e6006c1bb88a9065e23269a2809d117d22862578911095e23d4454837306ee232447d926f1142484c1f6905091f70fa420190b4914315d425788f5115223e40f58bdb02da156c2a68393114123260b4816f122e232495348f5804e006c1bb813d11f623cc04e88f491f704f447c81eb095e156c014854d004e006c1bc888d013a02ec82890cb0aea2f6c2488c9b1a0e40ca47cc4af1182096444648f784b2093c01088d291eb3fec1f68f4c91e712bc48848ed880a42d2475c56d11d316ac1f585c88af715ec0e547558ca61d52472c56d22d9235601088d491930ddc1bc83e909124f5a2eac5d50ba6231646a92af124d22feb9c908e916752d41c148a581fe0bacaae48a186e60de4aa9939f0e6b46442489408889b0dd41bb85df089a10b2079c8c512ae165c4ac40538a0e4b72010c90300a603cc39a80212c5657b419f83431c3a1c6c4508c7d119122864b9894518fa22fa2aac3352491008601082b10aaa07ac0f38f32913732646404735856200842aa873503ce3ccc450473585da0da445a40f380a6240c079873519d1221e16081e68e6b58ac17188e881e7156c01488a52bda09f40c64053920622cc44d95ed110e4abc02980a1129a23cc0d280f3128a252a029d5ed110e13b402980f3835613b42ad8029034a09f4079818d11d623b447287030c5e1a2c19483c9011e239a0c6c1b705c603fc77482ca81e700a41bb8379023a048408f88f911ca13ac17180ff2915014e95780f32bda0ddc1bc834d00a60474090811f11f223fc47984eb034a1a0c37188fd06621c0c324950910d61da42e9956d11f503ce1ba83790a3e1484b45894080a757b40d581a5031a03cc07c87352626069493a832900a625ca39ac37506f212e447b418d869a1cd40c6875b0f421eac73188ff0662538c47a4e639cc625e416b93329cc7099c7315313a552259293ac1a501f203cca70831d24ea23dc0298962a4eb0dd41bc84b8913f0ddc1bc88ef1f32246a44dd4fb120522261a094e0910f226ca70831d06d20b443908e1d2bda0d044418889113e224c319860505c6221a4a3c71b1c3922ce48188b3128d436e91e828f25c1251e639889a9167240c86d833f18fa387438d8343027a0cfc48294e10bce4a6c957837306ee0de44598457128e49d49fd938925ab0fac9e750db9206009c00d809d25a941ae83590daa5bb0ddc1bc8f58928f10ec4a352d586e60ddc43b8c7312654b3e1a08236a59b22d427f89548297023c0a552c18dc655b295cc0e90c665a7a481c4af12054ad6284929aa55f17ac1ba8377015e10d2956c55b0a9a190a955d4052736123ca0b52a986ea0de4b4552a786e60de4a02939b0922462a94dc12f2c3949d627d84ef12dd241648288aca4bf0dcc1bb8877125524164aa889329c2497c482527384be255a92fc25f2242255a92dc0af286d4926a21956485cb0b9432982cb032252ca902c5470aa61d4a8fcc2eb2a1d4746a26962ea39f06c4b244ef79dee53528e3c1b70e3e0b8ca5051a9940a09645fb51a589fe2a1a8c7c68b2c81461e00b801502b604ea7d7cfaf160d44ce8a591f5054e4db2873d0e705463202873d13321fe0a34873513385160a948ea4b4384a226b242ac8551686093c4ed51298c4211f2891cadf04a62ada811d0231331448638e94f2a2372af41298aeaa22b0ce4ab350bba1762c82884c4212e1143661719542947f29045288945147d433e569894516050c2e2db830b045116f6bbb85bca177267c12b8abca0472b841298ab89f6f5c2cb674fb58aea2f6a4cdc43f0872266a7d7c5ef136e097c4cc4fad8cba5b7a7cec6190c853cb68c890f70522448278fca3b04b2308a774c6e52941392612d89de9837096460d46278dc6189a721c70f0cfd3616b17970f1b093786a0c849d233136a612d8259140d230e461866507f126de4ed89b715c1367e4c6825314ad36162e782469ad31c64ac14d57844208ba3acd1ff2452124487b4105820a1d625b4c61908f92d7e5af8b69240a158c9014d378c6e18e42af4ce9867e541a5edc04117b517de2fb85fb24e52f6ead183828bef4e2c2fb93a6975333a45d48ceb128a2f6a577cd3715dd04ae0d8812b022934de69b825d04b627a269bca3904b23082677ca1f19de2c4a698d3631a6244ec24d914c9a63127424f933899e358bc2e74cef84b23022672c25d04be2b925dcc3311771338ea1e973295832b0412b89a299bf456c24b915499b7336c8c7849b2339336e24e84a72839335ebaf8a06995f434c24190cc9937)))) (q (q (ReplayFast.packedGroup 6 0x952279c4eb09ca1a4c28c44af99de3394724899c889b26dc6d48fae86f31c5c33b43358c960cd21bbc7190cfd0dd634a833b2a690dce7729541270a0fcc853434b866a11bc2ff43379aa64d2c99b83e926cd0cd622f94548297177c30040538efe1802014c33511ed0086194954e80372274954801b00a600a401083372f1e25540a5834b12e9052e01083372f1e255402988b50052006c96e896909e6052a1a5d2cd02950cde1b98337098200841a58536866f0dcc029802900362564078833686e70dcc4a743678e2a0d9a1b9c053115e00842ad854d06ee0de44af8c73037214cc48196630e021b8c38981ad12c6138c4b2863b12ba0cbc27f862d216e5ac20a5c0f100420dcc1bc942d22aa121c9c9405380a6052a108c2eb288d014e010966500a5052e010814b0a6e084419b834b92aa224c63996d924e6240a19bc0210ab615341b98379098246d44b9952f0c750846010929b0ab615341bc8641042213044b9896d2a5e25e4bb8959a842304f4482816924bd052e010855b0a9a0dcc1bc894f12be2464a9796d912ca18ec44140218042014e257891e804f0bcc108402180425b640298021089a4aa40a580270036232404e92b51236244448b834b1225008601380530036027419b802100a6156c2a6837306f205ac286863b236a245a19bc5d500420cdc954814b00a6156c2a6802706e6006c1ba837706f202740b5850d0c7646d44ab895b0b8623f41e088b7127d175601092a90296014c013801b013a4ad44b684c112a114de49184c1122d0086029802700360274954814b095e0cdc029813d02d64ad448d8021069622a2010c66112ae0084449434b86ee0de422f83c111ea12748b5433780a6156c2a6837306f20cdc0b5850d125a24aa19bc8a100a5052e4af805306e60de40a588a102d64ab48da894e8297014c013801b0a1a027207cc2f3022d014e44a80f900a503ce11b8231066608a2010c25f04ae008448181a511c1014e499889501f2235444a80f91256014c44a814b2db203e449e80f304ca223c49b85d50e0a0cdc49786890a3e12ac27684c10a2e236431995551a0e239c18e864b106253da19bc3370a3e0ddc1bc8f99256a23c449588ab0696047c34584c1035624e4aaa882f11cd0cde050809f118903e61b9837506f203e446988f507e6248484e40f986ea0de445c88fd07da433425690ac80a722540a596d901e60994276850d0e26014cbaa80f9066e14dc44b88910782252447a4337912a0dcc1bc88ed066e250c44f893e8a6f1434255837306f2023c29b88ad0d8a22ea19bc89501e60dcc1bb88ed0782254464086c511de0a2477b40f98a3e24dc447892f115624ac49381ab0242130405089392aaa239c1a680f90e72208c43c88f104be240c19b8362829724440a5888c924312b484b48f586e60dd41bb837917b5234e20283eb11d922e61b9837506f24e5c25693749153245c45489130a1a11344b589248297052c48992af089a234c12b8920913f117c84e83eb195d052e44a84ed11ea133402992b5115206ac04788ed113e245c49283290d16052c64088b90ebe18a41f588730d6923d644a84ab0ab615341b9837911ea14dc48b88a90a1a05b4496c643236923d604788ed0782246a46ac349069e2352476c37506ee0de485484ad2165236649c897906e60ddc4bb90990b86112447e83c112952256954895f112a246245dc8ed236922e61b98379210a4274476848720552256b6c896111b2225245bd75508925ef2441c961125a170c43245379176143445684c1037222a445c853706c6220c47a88b691770dcc1bb8379128222ec4ad92b5098225bc49e892512f2117c38c9755129a0f049bd90b31293101447e494186e60ddc64c84c1115a245c95a81b50a6e25444959099128211244a44c99993224e44558d0786c6240c4958633256a4ab419690949933156c2a68dc512b218ec6408c990c66341a6e2c8ef06c60cb4481496b86e60de449085c3255a21924a4c37306f20f0449f894908be170c86683ed272d25061b9837706f223f42e1896b216610149bd48fd86ea0ddc1bc93d9095a4ec2477c8ef11fa0fb44a048d984ae097c01088d89a0f0dcc1bb837927b60fb49cc4c9986e60dd42418485095a4dda640c37306f21f463e8909d090a429a079c0f3046d2f6e9bd84ad26dd25061b9837506f24cbc47fc4ad265123f61ba8379210e12b484648ef86ea0ddc1bc933b095a4d0a134c3c1299d03ce95488fd0ab600a42a688ed129e03cc4ac82690c8623bc13d82eb11fd23be4a08bdb054e3202134c6c30d8a23f40798959129e156c0148269190209ec17586530cf509a647e80f312b2253c476892b0ab600a41b983771dee0a9c14e894111de41d2079c8fd129e23b41b983770cc2245c4aa80f32ee21b0c28680532eaa22b44a8892b112624fc77b808f07820a9c81740f3adb215342ad864100520de4640827b04fa511417b830301e609a4256940e8b5f1a2438386b084d30dcc1ba8377276642bc9bb920f24f601bc1f680390aea16bc1c282690f7932061ba837925a612b49594bdb86ea0de48e584ad238925061ba8379223e12b488c48ff81fe04540dc895491fb00a41b9801b06f223f472091b491fb156c2a68392833f067c37f48fb9936427a47cc653059123de096831291eb097c481446d8a3e) (ReplayFast.packedGroup 6 0x240a37fc00d11f91bc600694788c13003430440d1801a0342374c00d0dfd06a600681a88a4b1c0cb684523823e1a2c1e44321835a0c8451295508a2706c4a964451801a25341d643e38eda517c6d943c78aa619020f9c03303de37220cbc1fb00c90036289800c80971014342400d8a4a0f8c1e3800d1a1a340468582a119f60354b4b804b19ed003600696c90a45003600681f308a2065a2f8d791107d11460fb89550f0107ce0f98df308a239d22cdc4831f69114615085251c9e36ac06a83e3078e012cb4b8d7c83e707cc2284463806601340f7806488a314947188dbd054e362406a83e3078e012cb4b8d5883e70a8c2cd85f11b863ddc2288d011d421f0c40a87c70e8a00d424781f308c613122f8c2a3054a0f8c1e38d190096352a2cdcf771baa3c241518e668a77035472045258a760a2c144852387c60f1c29185252afe012c70c8d4a8a775b2429d85138a2655fa0f9c1cd009a07cc032451387c6144c1e3453b9b120f8c1e385230a4a012c70c8d5888c7375425684628a5307ec45f4527895a21120f9c1f31a0207b468241f383e607ec6d843e389da1bc437485270d960f8a293c7e1068a0f8a267c1af140911467358ddb05463c621f1c3e30a4614946438c9109e231d21f1c8af0a4e0fa41f7853b0a4614a41f18e9708a20ecc78a8eb9099e3ddc78145278a76148c294852708a20f8a293c5f10a76347c761800d0a46149c29483bb072255642cd81f7041e21ba4aac04d009e166a483c04f120d133e29185270a4a133c2568cd087c70f8c1fd83ef1d850f8e76d83e31de122be292852929865b0c4578e97080e3572457c401080635e23f0c5230a4a1f8454d8a8709de2a9a3f0c5230a4a3a244578c7489a71bd4b3c440b82420f0420587e10fca206420a86d909a51de63bc82a72e5502fe16e862f0b8602fa4a8c25304b22af2483c4ad01961314407946b0ff65aaa44cc17b1f31222e38886008f031e0467e4025804a222c01489511132094c4834951867e0d8a445c02511164fc438e977506c5222e1b1833f1115253e47b8112929b016c6f6494b889652023a9c6370ea525268fb82932381250e056802a92830b64ba048858d16221249fc6c50c32518ca8d475187ee1a12370c0bb00661b849ee43998ea20e6249ed4bb1f3124e61a281788b4700d405996908b43168c29c85a08b0f00c4032446f8b0e467a095c46f0669006e00d812a926f006c69b493380364812497c01b2c3d150e00d8542925b006c670492b8036329a3a9c01b0ea504de00d8136924f006caf3492580365c32491c01b2b39248600d978a923f006cafd40878036021a48dc01b1a4d246600d8ec6922f006c75f4913803656b2488c01b2a01220600d88809217006caa249058036430a481c01b1d9523f600d94d691f3006ca5f468f80361a3a081c01b020523de00d944e820f006c083402b803600aa2afc01b0abd23d619795d52b5e1ad2220c44908825d5218ac7b50f621e743d2831491e3173c06792552eb123be55f905891db08fc11848e7a8f60d1a471c6ef0c0d067e0ce819e912b0cbc44a455b892e156a134c4f504d1238619d95be91bf0c7487343f5886e0fd2412c3ed104923760208e36916b06e445a479380f25ca23bbc58b1435193638f87768a8b0b8c2a241338a461e4a033c13300cd11d63268474871b0ecc1c648db8346364a46cc1a31d01235e0d18d2091ab068c77548d383463b9a467c1a31c7523360d18e269197068c6e748c983463592463c1a31ddd23160d18ec0917b068c77048bb83463bca45cc1a31dc522de00d82390052555a05fc707017d22d615b8df6908315bc420434d869a3aca457c4fd234522b624f90b691570c7cbbd48a3a9d65452445c0291116094c451488b911600a2454d2a300e24182451c25712152286283952e913f1c4cae1489d8e3a422244bc2e911f1224e0d18e64910b047c95c454f820201a21b2d0fd050a474a003c5690b06167c003838680530d94014854f118e22144b8967d11321b9c12f958b120d22160e281c72971153e01481c5038e52e41b2897104ba2262237c46f10f10d2e325834a86cb00a4b3e80250dce53cc9f881c7170500a60148025804a4fc2014c36511b600a427691208053153c4668363063a0d1447188850d1600a44678707035e224c3d9884b0d6218cc46b489589f216ba449c029119e0cb40e481c510c20b4416995431195153e0e481c7067223da1b2c8dd0052233c12f888486c7071c11740298392071401490d9119500a60d28363005223340e488df06ca099c4a282d7250a0d04471436591be06dc01488cd05da25144718365174e23721b2c029119a237c4a288e304ce22f41b181c90b2e0d0494b436380522334192832711c60d0c4514315941a0ad2014c1c9038e00a4199954906260c540c786e306ca238c44988a3066215742a781c506c60bb431e88bd24b247dc0f78fde912718bc17888de8d6f0bc431f46b58d6e1b4435a48918bd65c3a447c07b0e65223658c8b109107316c53e84f918a121fe2c1856903e2167a418cc3f177a311c61e84db17251cd6aa9887f236a1cd2417cbe5170a2f9c5f784db1755202e399956e8e730cb4545460f83ee46b22ffd15d013917563078fbb0c22402a2adc49b090a4e4a2a6c497092a12049cc4537835a06ac4f242559016)) (q (ReplayFast.packedGroup 6 0x3232560c3c3121e388a558c4892811279612d89e4937326e45604a3b84ae2ac24ddca3b04a209744dd4a3b9476093c5c049b9a2a2094412e89b8a2a32dfc1278a3895832b0459351399222092a5b1c24f04ba2d8a89bd3a9094a4e82897c1df0abd44ae987858f114544a689482a105124492894d297051e452270dd1c321da0a2c8f447dda42e4aec1479170838307043ee8e1a832315a40fe878c82e306440b8512181fe5bfa442c3271109181631986049c63127c718492facfa24ba2a1c5490a850c062808300922f009448b4905804a2412113c0a7044d436602096548eef10f4a81469780b61dda033c69700cd408e26a854907ba008c2a5847c8fc307343f04eef86624ae2007c565001d1816194860498f31c0c63c45e9864a17a2773c0df2f310c061948300956b06c455a4e299dde2a6a42ac855204533ee15082a3227128c624a8a3099bf33ec7148cde99f74e6c9cf84a522a516ee01285ba9463126c773499d946226745724b4199f644ba4cec99d04a62aea4d6c9ad049e09645a04dc99b920cb486c511f9aa63df410491f2a2330b2cb758102a1cf08c4bb182289d0312347409398a1b30cc45364dc9955a0cac60f44258e061092491d6eb12452e6e6e482d31735433616e82d7170d432e111831aa1873bbc55684fb153542de19d8228a15303740d4509797f618bc5fe43c5878a576ca5850959f7e10147e4467facd219fa777c4fd0a02332a565cacb164a2c8c4a28ad696af1c1c5ab4de39bc645148f7828f25292dee82883f324252cce5be8b3316f6251459e4bb98e0618bc3374a239446316a455c8ab1771242e08384ba8f93504c91893bb0f9240322ddc90b0b7524ce38889330c02176c7775087a10e3d1c1f58f52a10f10141f6900097af54ec5eb954d0d0d42162a382be938b298c4e2503983f648e2721c6511c85196632c86e8a05f1c5c4994fb7a91e09da2c4c5e10b11020e04183d89f5f25bc0f24f9d860e25727bbc7bf1e453cb637786ca8fc306543f04ec1a9823b025a8d1f11fb2080c9b241cf95e6073c5a84f1986a606a278ac05b02020ec2784c3e521712e462a39570839f073c5c84efba44a41341f992109de73bcc77d4f039e461802779c3f3287d082e919820b1f113bc617982149ddf24dc7914d79aef207a267dcd7919f60a748bf4e8d836e3a32775ce1d2b2539c605783a908b6591271cc4b10dd116ee2dd855e874738e41d18e709dd32b5c3458b248fdb15c42ba87ed24853b9e714919696e301ec21a467b8dea1b9c33d46998d320c6a5b7c9250ced2cee34f94ca96632dbc59d8b71128a2cc2772c00d07613b8eaad81e897832fbc3178bec94472f045118b9691c71b8c471471ba936556233cc71b0cf13b8600683ae8163008c0584edb92b219042a3865e9d9f22345914ecb92de0782720c6bd1c813b1e1ab8247049201547594ec3ac5e115a760c15b10ed37b68f28ded226d3afe38789548d6b212c35a4eb986aa03fc11e82ce9d671f840f34e978356267a744c2c10dd13a06251868697af1a1c253953a881713dc205465997ae19642af4bdba5460a3c8ac44d19e5a2f6c26892369ceb129c86a4e6b89e23052511c94518b128865118a21138625144e94e6787720ef422595588c0f1c7422786069ccb06840c981189cc706dc4814e4f86ae11bca634e4992565bc2720c6c30dd138eeb9891729c6f40ac81c83eb205d38c625384a5273538a624e849f09324e92713c46f0759387632d86570abd38663878239005219cc1e989369bef16d43744df38e3214d26f6c28f2519376e66d939c9bab19cc33a86e89b9f05ecb454d278412349a6e4cb8505ae2fb255fc05b157d1bf603e80b08dd71bac37e86009b8b486cb3c4dc38cca3f5a6dec5cf213136c63718316910f16344434dab9ec212747eb4da9aab20ee2279c4f30a21364e38786c89b13079c4938103035105d60cd819302e935f60b28159035135e667d90f29adb53ac22b4d65836220026aed2ed054e44aa6acc3bd2efd326664c93529aa707f40fd8fda9a9710d422b4d3792b2157a693c5671d9d348615c969c9a3f0a7c8fb4d198fc207a2686c0d500550f2609086890791342e2bb8f9c8d1f1a3c3634d0791ee52b2682c13709cd038e07d80e29a0304ec0d44cfb85360a7c913424d936a09344f2430984620c2411b4cf78ade15cc8ce4cef820e12e2672d7b30985338640a84c2995f487c9fb82912585329e0d28254935b26b44ec824d132d32661539140990323f413d4bdb9e5a0a9c14792da826304d4098802a963307ec3a84abf896a57f21aac35501fe06a2512c2e92c0d286e179976a9293226c4a490ea844f089c09a95b4941b07ec0fe901c936f0c0ca534979892a13124bbc7132b4125d625884d709b21ba40068df892e7040408a4971883255624b7c05900aa06a2070c0e10c4a5b1a4b6c56528a125ae2b8957292d3240c0a881a88d0f1a1c4b49189094245424b4c4890916456a343c687232d253604081a88cf3194c33c400d801a2532237c00d08dd2596006961292c700347db4961801a44a24afc00d239d006e006801a87a700341e946cf801a1b3a4aec00d1ad9256e006970a8c4300343104959801a5c624abc00d2871255600697849207003471448fd801a574a45fc00d25e522be006964c8fc30034a914781801a) (q (ReplayFast.packedGroup 6 0x7340ca809b013206c44a780ed0f014ae689588a32dad4ad66b682548387070c1075151893a3ed2520c31f14812d765d7832514d102b6217842d015a2d72797c0bb20b1271612e825917d525feb8f89c5181e09744bf4905a9d65dfc48295470489284e509915082073cbc08152af83aa083a938c1e905d20792879c1cd03293e7e10782e912ad38a61de8421077136a65068f9104124902167d4f50df238a20cfc2bb057a0b3c0cf81a894c7298c6d44cb3866232ca6d4c2a3203a07bc9384a638546080c0f88f9e94b711246d4428b851643ca455ca5b14c622aa659c3271481284e6598a13087228ca675ca37087e33aa4a1c0a91285297618f8a5ca55751c417a5291aa4e48c292ac7472521487e0b081129937326c241849b07da4f6a5eac06704ed0a36146973c82c305840aa81a890c71744431948895630a84151915a948f54a426b8e39148d188e2c181228623588c5c786232c8d0b3e0d4831124a9040e08182ce9553007c7d14a478c4254722adc55b09fe13f4585455b94a213ec523454d8a9a156a277c4fb09fa13bc554487bac16303418f8bd48a9b153455884a110f52ac62a68ab1273d2f7690f832d063e2f72933c79d24cd05de0d881769cd75e9ca4482f49c53040425d86598dca19622add2ab0ab64e94241940c89cb04bc2724c779cd6307a278caad09e22a9a5f9ce2918e9280663b8bf304be280232cc6ed0dea19628c1cb8f04f603ec0894863a306218a0bbc17902ee36ea8c1d1bb294d037e06f9182a36f3e4492081f7236d0a36146973ea55b2aac4c5843d15214aa637686f50df2196278ccf1904f521ee245939087fb21ec1fe52a791be05ec39a487b90f6489c15290f2803703fc00d45b58b6a52ea951d1cf0a314a6e24883eb080a42ca7d7cfaf0b913bae2a385510aa636ec7755297a9ce3fac2038f428297052c3015131a2624e548c2848f22ad2e9649584ea85af0b5c16e82d317490b5e5c482d718154a561fb83e52655052e0a584529f2701342c18f92a527290c0478994a34b469464844519c6650ba106c00d03521144054802a80fb00340d4807d005504ce10681329c3b387493b50cda19a2fea4a6c07d12992be606a895c82572b4c5638af902562bea948c41d035144b6996934107d64d42891c9c5066d427e2028fe696e301d45b84e759cea40ca840cfe50176427a83ed0951e7d3ebea558380900b448c4028403080a4c82402d081080241f20bfd647237605fa3d4c51909cd1c6e4028b0482671ea40e681952cd25274a7481331d1a3ebcb3491770e362b7c8968afc9f5f5274b3487a9039a0654a74929102671c740dc81331f5d4a467468e6529d259a48bb949d0c061c6c3d489ad2ada1c4446881cd032a0b34af28d65289a03acac9959510c51c6e3d483bd0772112c987944d0bc23994ac7871a8f531ea4732947d1d1a26b27c9d5130b391ea6b3492771d1a45dc567860308961ea47c98603089e59a48bb8ecf0c060ee4732947d2cd23a3408b94e90dd653d46b280d7285e215483a969b04614a2e4ad809ca2474bf497c840720e526b64d69122a507287451384c11469448e8918996a4f71ed43ce91de8f534bdc98e81ff23c249cc7da96e507d6100498293192986360426a87a8a01f2cec28a4adfa01e2b7c16e8b00a4eb2c8c16e8aea900b20144cf4e039c06072a939d2f70d0a4782937c67d24bf55e408b45e9835617a292cc99715be097c57f4faf8fc23eba926c04712052afe55f8434a3af06dc48f47d78fae2c12807c2db05be2fb2562c9590c81082e2f985a084035a8456241ffa25a082c10081fe99c31ba4237865e8b1b1f0c3328ce083ff07fc80742cda912513425b84b90b1a4932084c2cd03c24c3c0f181092ef135766ae91d6a4ab42a413e5249923610b2540ca8117de0cc45325229851e4a4284ec48726f60fcc84e46a18cea25643505137acce44da518ca3119bd2a06196832b1501474e8e983aea43f2ecc1938c1ea14340dc147906c99334a4c147914090f70a8cbb943fd993247b21fac87b07ea0ff2659c43f19650ff61fe93a307fe4282909c485093e43d2908d211281e121c8cd5211890a127c8c2520fa0c20a448535205a1c254c482b51f7a45243dc24992368d431a846ea51f1852222a24a4d3390936121499748df91be252239cc73917fa0cc4533473986561ce28f7d12923e5474ea72846ea3a317acb9a4171833205c28e7c16702b606a2867c13709d542a606c90a89d034c94148928a97af2b1c8678b008d0f2f5c34384a51d0145e638c87130c7d243638c890ca26b365c0fe81f522f138ee89a91e3051e4a2a71bce371c760fcc202914ea39715a4ae781caa38b08c48c48236a38707f47da4e478b86332a1ebc55907ad32e6723855919714706bb18346a36b5cb430d8f1981ba036478c8278a2db16c41ee4d0186a20d741998d00a26f38141a34dbfa50636fc89b4df799aa135401185e307bd16c62d88df690ff0d44640827722da09ea23cc4d508f10a3614682a323910e1e43f8569070d468e35d9496a33f25547595189843a0d1a8b6d5ed2ddd45aebb1827c8b6f16dc2d98dd49b7f4a0c6df84a3284145760c98434a2a75c3c1ed83d90d36375269cc71908ad0c368e8964484ff0c3469c827ea25f08848974085810a08ca4f2c25d13c945465028c69087a) (ReplayFast.packedGroup 6 0x43d68fe849d21e947f68fe848721d91ea600a809b0f520f729ddc17b2cce589a298c5310a661c7422a53b1a9062ad29d2c63f0d764af29d1cb210e122c8a9cec5ad04350f3e01d83cf2b954e26118877104460d1a869d0d3284d4de69c6937907de4e2296ac40125a93cb63738f2ca1a7434cb62939ca73f267cb6c8996a1a7100c20090d2a6fb522425d937d2d3933564578cd49dff1ba415e89649d1303a453a40dbaa32547406d8114986338cc3954b1da85e08da21ecc3113da10f46134a6b95e62b4c522899706022c0a533ca6b14cd051e0d5808f028d2c361608efe8bd758bc2f58e8895af2b5c5868abd0fce2c7299ccf4304063bda313c6e50c4d346619f823695331ba41608d1889eb13d46628a98a2f745eca0082a7244547a699c91e8a7331bbcaca53978bea098a9cacd97272717d43bc53918ca216929c7cf3d00e23ee232fc4b10b16187432f538786c6253a304c1530c114e164028c28a5e71b9c37786c8a5c70c0c67351ef8a2e5e025b7c57916dd34de06b96968b6f15dc33a85b71a6d421eb388ee72d150ebe23783ae94bb47bc1958a5c810f04340434f43a10e3d0a96fc6c313754b5e9d085f52745364e34a8d929fd73fac2fa97468fdb2f8c5c982d918891de63bc92e724860a3c8ce411b8fda046a95ec3a30dd1496e2bb893a95bb3fd4a8b492b89d61bbc49543c78a8e0f1a043c049010d12fe56e84be81bb186c06e52298752496a77fceff0dd147beba48a64a25348a48f448f3880223ca854cb9f128a2f32516d129145a47ba779c4dd01053bb67798eeca07340e485190dd0802435a81cd039274e100ca0f5039880e10149d0419d833a066c854972c91cf599c47346358aca18d251dca3b20713fd62b485650ac6490a7c0cff51f014866a12829125c547269f6921905224af28b7d64f20393fd67d582911fe9375ea0d829125ad3266bb18dd721cd18d63328634810306a48548080851732648e4828b23d93fae91d9195051e4b7a559cad91566095c4c94fe9a5e63fa27f0c40107d645ba7a1cfeb1fc20fcc7a14dcf9c42373a99dc1d52c5d49261cf924899034cec6404e4f9c9e092a307d22b0c1e3e1a1e9c65b07a54dfe5fb8a0504a62d82807d00f068d4d0e8098fb305223e22868d0d520d20a448284ee3a6863b8a3e4d0d10f91328e28f852119454df637a8248a6ef03fcab45375ab0a53c281cd03920294d3680480bb2191249649b892507a54d0eb6a838ea61b1f840f450f5890643d260cc58f077113c660c84f0a5ff07ec10480bb20a9434680680bb21a11ace0d8894e881f103c35988718fc621c2495c6e90b2224aa962c0ed05313d5e0fe82091ead4aa611e86fca44305ac22851e79ec2452410190eaa2734b149a6828924412f261948bc8a05f527cac99700920f121c483427fac860a5a0bfc5cf02fd0206040827e9f3b009489c4e638dc6398a76dc05526853b062ab902e8a8700942a14d0d839234326c4c1c51b110e8e3728eda8733152c1d1436d86da0e620abc1571d810f2627c83c892d3010c4b44e638dde3e72693c3511cc52a6e01a8d2689e313c454d514da51e4bfa874d68d1dc912d625a81a89dcb53bc1dc956f1dc9037613d827901ba542a6aec2e72a1d347e6dd8b8f01fe257a67dc1712ad132ce48882488f0358d40ee86f512450a9612b89cc853307340ca8780852f0a948a682971a3e43aa14bc299052e43fa152cd5d19f6479c15290e895bb1b949544a5199662b741928a508cd3156c5f946678cce19a4986536f8c5a2bba334c6690cda50025a0c45714262d028a6c29b052a0a748a6536d87720ef422483b099cf42a413b4c19ae2a339a539c09d00ee01d43784a67adee299a535cc1914d629ca909d213245e121c87f50db94162ff412f8c949a97436c8cb4cb784be5da2218cd4b08b510be1258254885b0b9c21881c3085902b6218930f015910b6216842f00aa5c0250bca17087e10ec65b4a17947210e450b4c1989ee140460c4a6b89ea29aa9b1c5691d514d760dc956e9e3f303c78f8b28a6ab56141245353876638829a8c25f14cd4d168c59417092650129a1c23d03c13e2e0eb8f8aa4a7075c48c4d4b8766352a927d24f095a494a9a0d6c70aa63e8a92cd62f24b10c1e15e83070dd14ce689d82a726714cee1a98276a667087c9995259a4b22242561d157051e4a824ddc35f0e4526964dd8ac31652095c4d2520f9322264c4a289a4a23b4dfcbad4905a9d624121d4c3a9015602bc1d54905920a5dfc2a39510a14f00944a74fb79f6a483a68dc25f17a5339e64884f719cd09d644c8278820709d40814cf199e2388a64ccc9905420a2488e4a3f947e293a121cd1b12ca090c7db4a359fda02ec85349c7938e28d2999c8b704893e2e11f8918947708240fe8f8a93ab28ec56649c7946e271c4a289d4a6572e746478bcb128a3242994c25d049e2de2992c09b129d02c6a4f8903016203c24d9d43513661304b1b4a478c42291a990d4c704954c4eac28244a5e708240fe8f7ea5db462c1539416a06b3db405d903499371c645b74a5b94b60ef24a4d73b1936252292cc5cf2991271692c89c513f2096c4ec525ba9d60f0c92d52dd806a00fc7ab52db97c6310c12f89f0a5a7026404d802aa587026404d92c2a59b0ae468d52b98b1e017495c52c38362244c4a752bb86c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x398e0b589d49c9339241ff8f089c9343cc86243a38dea0e8a1ccc559073125a61ab89689a470fdc96a455d8aba3922659c359131d26b638989ac91f71bd48cf46078dea23ea1eac5e10c0d02a605483d4826b04d4865419d831e0672379c055255107863798e62838b079c2a981c50a8e32cc0f04d019f3e08521b1c33f1a01040e1b18102958b15b47d7407d838e01f237cc57715890e8e37c83a2873315741cc42439a46090a2abc5571dd539262a98e489dcb071c8974b8d887e10ec61d4b31a0861a1483949ad8d262e324c7c9ad131e2fa24d6d751131f26b44c784d316613a3619d889e9663263c02989ac905b1a2421244d389a65b4a3f2c2d3137d1d6e388814a8e3f028409083c1028e1d6c3f28819082a1b6441645899442093c59843518fe6471cacc85891e660d44acc81a52b7a471ca7d83332db22b2a1a8c3512b4e1fcc1a885db0e3e55b4079801507150d463f985dd0bbe06dc74691c72b3216240d295bd06a23b947998ba7216d3a36ade8e8d036e04343f9871f2ada0d441999743222a08c2405c10112b6202a8adc5cf046144560218169251543fe0239574a16f0ccc5eb503b9ea207ec82a458b8d9a55e419b44bb897612e42c583ac98b331643858be89ee73dcc386870719293dce5fc870517f9369e11b90b704612d6e4fc8b5b049e2bfa58cc8ad26890f167b990ff232246741e2915b1b4e2c640fd917f00961a147da903b07d61cd45189175115f387c26a8559017211f470488ae91d3313461585c3189d0f167b9919b233a17d447480c522fe0f141d9916907c643fa1e2c3c52b4e40ea474d19b233a158c10494d321fd0f168cd919d01ea45a41e283ff07e644548bf43c58bea02ec50385ef1ee64674474903b005e02ec8cd86030ac603d48b48ed522b60e348ba83f307893b56202878499ef013c3ea48e9a1fe23a48ad8cf722ea3dcc2f78ed499ef23a48ad80451ee607ec67b803303961dbca54919d0bde52c41f2917f23360f8c8b483b307153b568cd860307c60e348b448e9a33a3dcc58c917f0bde33dc0fd803303961dbca5488e922ea3b541bd86851f6a10048cb86010e221c749fa850ea29b0314a695115871a45d2883c5690be60ffca3986fa97ab0a0c1c0427582f609d47cc8bd4a2035ad441084350dda5d9a879c3f327a1014e38e8052832b07340ca948700aa01646be4e498caa39226bcd69d1af1438e871914d2645438e8719315091e4be2871d28f09164bd24eace3301e126464ea899099af29bc65b898094e70d5c0218a728dd75abcb598cd686af0d5c1a890f30dd60952782cf05045141a66e7847a9f0f06c4b2f4861804a4b0a003c11705e203e400384ae83eb0bc412a41ed848208c2003c0f9022e16441a28953036247e41788255000e4684965400781f2045c1788591222a09541ab8239068a08c44a98353036247e46d68629004a198468585b711da001c0f691ad21c6121c8d741ed83da095411c831d05a207d48348f87055e43f43cb85f50f6a2ca457689a1035e2182834d2d925c247327c3c487245a158c2fa94671f0d07b6aee922b090e43ea003d10103da41a400391990ade07cc7b75069851e441c24395dd254a41a2883d067254a4b42880d101051e491c2439244a203441c88291010bea07f4970cacd04ce2b62965d62f21d144560d8861f804a0264992459183620094a9b932519f50d4e1a9956901fa06c401292c322290d4e95f810d06a603bc01281b101da04b4965807d05e60bac4af88b71d960ce430f83170dda1bbca4b85910b6e08dc1dc816b2f1e3ccc57e461f85d60bc417981b12306512430f86770e2e0952965d2bf05d64b2a95fd2bf288e4b2e19c8310a57f06c407782232567009448f4311825a0c4418943a9875259127d2c9532abd3cfe82181fb1e7d12d625a86e891fb3f2c1488fa4833f23f40cf52a5807207c41c351d58e6a311223bc4772a5255ba8e1c50d2cca18fc3199416a33f1b9415e8c80a0e32794519501babd621a27ddc733022d1966a7c921b233d12de32c84b692d715bc0f948dd894e25aa39ec4050e791f560fd87d48d031eec3328ea488c3160c46e876d28be1daca29857503da34cc340846087034b941c085f525cd0e0697391d525ca0e0495983e31f750e061c0901b23864b2c1d98fbb0176569c83851c3a03603147dd4381a3aa4b940fe8569254a010479487730ede1db43e294a928be23a46d992bf2566470c1c0804b0ea2100483892cb25c210646c094c327eb135439a501b9f76475497281fd20350f8e2b4820307c633f29f8c56907c6567a9f0c5691c7b080c71e4785806a1e12696c7450001032606480f0953713541e147858bea158c54d853f1f5d173674e86fb0eda14fc696409580da1e143a494a91a06025419485cca4fb16b42d5927ca7b7070c10a516d8dca1c7c95550f5a2da008c4b04759a1ea1d629e6c6b30aee4f329ecc61b1a3d4bce979888aa7af5614a3753878e5205940b5809901364e1a9e7c56d079d1ace1a2872901361b340b5836301321aca9e6c72923d3026c1c74ab1956247a28aac93b2761380e2b78e02a29f15442a495f90d1d3f86bb78fe122aa0fbc8a751b1803e258a55fd1b10709020ea61808302e523ee0d08abe8fa31f4447d51fdaa321532879d0f3041d067e0cf8f189553152c2a38aa92d8d) (ReplayFast.packedGroup 6 0xb741ad87b50f621e743d28b0b17422cbe17082e708992c2e0dd826723be0bec0e682172972436a584c2e105da113256acb8704be2e7a564c77717e12a260ea9607043e248a4c2ca8926a22612505c02326652666195831f151239745e6492fa4a624ba226c21505c3113458282e103f11136170899906d21132170c999089a2b244cc82e103760b8caf694fb15aa282c4a296fa9417282c12e8c9495ab2e7c12e89c09593266417081bb089a53ec17195ed16162b244a28ad493330d444cc8b05133246a255cd56d037526be38e8600933306ec375c71d2ad90b860dd82e11612282412e825919265d845fd42e185c20bbeb8281ba85c3069422641bb8dd60d4437582ef140e2d8c5838999192a32340dd836929c2324c170833321512666a7d86ea85df1bac177899929f62d9a4ccc2ef135e097455c86eb13322ce4502c33318f926665b081bb06d22d941708945165d0bbe375825704a2266480d8333068227445058a0505de0b845048945138128161b48a04a037095c128899918fa1bae42a86eaa02b0b9c10a4855a02a2154029937ea02b1bac26988549edf59747b75009862622aa757c21d1d5d3d868448a1296b7126c24e83c4968707ac5ad825d16853a761a882f499e30d5c0ae8e2319e208f406882989a47066c20e8ba48df7348c9e983e927f5162e89c828b0b163c6c144929d08024b220bbc177082517c68a491e721d6452c37d91410be240a457ad1072b9a3a722f8c6fb2282479c8a585f30be11bee8a585f523ce43ac8a58af5227e16ac7b0902907e61bea7b0d1e70be33d848758afb2276382c8a283c50cca17c42d04af59ec243ac57d913b071a2bd23a8c1fd0ea12bee7b08afb21d536466c8876a95f707ec57d9144a00b12841e24afb86ae452c342859b009610041f583f7228640a48a3913f115e450257ac3e322790c4e10e83130336406a569c197247d2b1e1ab8045251511869cd9265201a48c423094128f271784793419da00a17842ef86390a8e4884804852d033a1e4a3f3c013003a253a3c9c5e10dde044c0cc8793063608bc0b786b7068d18162768af315ea2adc57b8b03158e2b4c3f3860515f61424522419d86ae152c175827b033a3b7c8d850098bbe114c28c816521d1401637a9176870f00cc0f783869fff083c9554ff1826609527d7c325139923aea5488ea9f1b1ae435f87e09ea3489ca01900928024ed42fa83e28fe71dfc3f94d2b8c3634aa166c2cd22553c269cf89a09dd707dc4b64e63883252ea58cc3f3296122b62ae855e894b2f8c57b825913e1123658c88ad094a1234a0449eb969e2bc412789ea9c63337c7188a310946505a724d3d528060fcc8644be1825213845f093089b771354bc690f49a3f02f401787450e9a018400494b6997316ac1b64a0da6720a7a433c2d304ce0aa2428c5810b3d2116257936f1e3d0e4e30d83928fbb12ac4228ff10fba482a422c29f09560ffc1c6900524461f762b78ea8895712ac82a477da0460e3c00a8017197112ae25590370ade1df486f9457002e3d4414d907f03e6416c1478d6120d91df625582a7206d12ae25590c507f6435cabc90df008e1df22bdc07f12860f6a0bfc0d5082636ec0b6817f1286347a255c29f071a12aa14fc7dd07d60fcc0cb90a31c920a7c2b7857b206e2cb41d984ab9ea242ac0278f510ade12aa3bec291054641b429d90908af70a9c86f87bf07663d44855804f095740ecb5f41978fba0fac2558197053e15bc3be93a92442455c01e82a1051e0a6c99a92a125f608ac93c861b02de38ccb6596c705ee219c2bd477d8fba0fac255829f0efa0a9c8ab477da442065a255c7dd07ca065c70584ab244245ea255ce0b053e15bc255901d2b4e0ecc9e4804f141a5afa255c29f054e12aa256c771013912ae29381971dd63dbc14f81971dd601142558023095a0272255c197053e3bac25584ad82de0a8c8a444ab832e50c42a3948d10a20a7c2b78eeb22ca011470587dd0b5612b42558e2103f600cc0e5809d0ed601ac00e807928ca51ac8888219108a08e40f49104895b013c14f856f0fba54648c292110c1a12b43be876b1aeb00cc4eac1fb039521460cb804510a2398c8c64851853e382c153941a832f1f741f794130fba0fbc80a87dd07de0fac9d088512af2508414f83e527f20fcc86b856f03e649ac29393c1009e5afc0f5873b281612140cb473b808a035c1c785470a9654747108299290e079a0cbc7dd07de0fac9d088512af25084306829f0066013c256877d0e76065a428c7dd07d60fbc9d083f321ae01148c9838f0aee5084153829f8fba0fbc14f92388efb51ac3fd83970782119214fc7dd07d6480c3ee83e524463e343ee83f320aa011473187dd21f60fcc82a829f2416149e1d995a688d338cc13d429f87e641547058851053e48ac920839120d21df214fd2332482127c01880cb0c1a365c14f91e3246612b46ba84690e761ff468a87cb03d6149c55491b290a30fcca1890548fbb1f7485c8fff242e15bc75492168fbb27549c0840127c64e04910917127be127490b8f091c66521c90b917127023ed43ee829b03d64c1c9a088509c733e7c7198b691a8e135c40581930a5a116c22985df1c7210d27cfc52b0d7e1462784c16f05424d224eac045071e485c2bb93eb054e4fac8b889d502d20a8c9a44eeb808a)) (q (ReplayFast.packedGroup 6 0xa3c1c049d1968a2db44e0c25f136126262469345078a122c8c0480b9312446c9cf435786ae202a4ccc3571b7526161ab8e38915f0d5c45744b586ae12d24a6c357129925d61ab93a4896f0d5c25b465986ae19624b7c3571dfd0ebe1ab83ae833f0d5c0cf496586ae33522f5c3570bd5258e1ab8b0c92c30d5c54c492b86ae24aa304c3570c1125761ab92bc92b70d5c926495986ae4b8a4abc357243d16de1ab85b692070d5c673430786ae0c1a040c357010124061ab8a4691f30d5c951416186ae0582058c357016122fe1ab9254916b0d5c680489986ae2be2448c3571af901f61ab807c841b0d5c10646f986ae1be2400c35723a51eae1ab8ce08d430d5c35047a786ae473a2d8c3570b611e661ab91528f270d5c720477b86ae3b823bbc3571c4d1ce61ab8eb28e5f0d5c6ea46ff86ae3b2a378c3571ac91ba61ab89748db30d5c4b746d786ae3622006c357001911be1ab846e8da70d5c4b246d186ae258a367c35712c11a361ab86ce8c470d5c4ae462186ae256a2ffc3570c4117961ab89588baf0d5c4ab459586ae240a2c9c3571001150e1ab88be8a0b0d5c37f44f986ae23e2267c3570de103461ab80d0899b0d5c37441a986ae06a2226c44d00f23eea226c079038e026c68381c700f223dc0d880ed12d218fc2f188b706a609821eac4a320090bfe074863107890b86141829b224909861ab894d045106ee00a872e8313379c08b412382462c241308b0902460b845fe818903762cbc5c382fb128a2eb2170c12303122c242868bf684c32ce45fd41d1802a008c49741238376048c2f0888b165e06ec091956d0376062459c86e30632048c38e932a83830054505412383760b845848b39089a0b440f58239165e09840e887b50f2e1e7442f83d521b60bfc0918ad504be07046498e150ece1764155864901ee00f45dc82b58ad2188a091cb09167206ec170844d07aa436c17f826103a21ed442f879d0f2e2cbc16881eb0472282450389c10c9207045dc82b505661d9c15585930b2a03dc01e812287ab06ec0c48b3904c207443da879d165e14341a28e5d07aa282450389c113a2338c8ef879308ae0734b0d43d5831211340dd8e5d068a2c2459c826103a21ec43d287b50f3a2cbc1688ad504be07046498bcd0bb258940e68c892c5e150c28593171e5a5d92130c1bb1612062418f832d21b6397413041d18312113416883d50a1a133c0e843d58312113459781bb16122ce41688f7306b606bc50490db138225144e882fb86720bbe10e822e84c3266412f89d083a35d1464641c1831206ec132826703a2062e19c8312830711c40c14189961207044c2818b0d4606220c5cb090382261422682e10376436c7b98b2f0e720bbc0d58ad504c20bcc17f8bfb128a2eb410e818b0d3e08c45fa80890791098622682e105e62c240e08985089a0b4486d95d50f66212c177825f165e2b5417f8c93112a2514644826117990bbe58481c1165e436c22682d1130a0b844e089db2baa1ecc42582f305fe282444a894514062744130c69f0315074613089d0838306ec2f08b2f15721b94371871d03820874ac794eb2972066c0c981a1063605ec3018453046253d45638e6683830bbc5978ab90e221c746478b9d038225145e541c183122a2a0c5c1890d4618fc584818905fe06ec351821d29d607441ea86e7031609140cd819306360bec0e084570a66145c597889883831a8c0dd82390382133427c93fd2112145217dc6e7037653ac21b94751425062e584818905fe06ec351821d29d607441ea86e71ee60cc411c82310112062c1e482fb1ec2070217dc35705c211341188b090376075c0c494eb0d46115422b81b910164bc4563810d05f5070693f81c127a90f562f2889129764e2217fc6a3212e18bc786825f14110bee4808a0101d20f120e8c1bb043a563c0c981a1014e17fc11841898376074421181d1161206240dd8bad13a2097c3928bcc83a32c2459c81d103121ce45fe8bcf192e06b4ba087b50f3a436c0dd821d05c252e4a7881cd03aa066c5d085d904ca4b0418d426184be2f320c4cb0b03122c240dd8b2f13821c9456a41d185a211320c4cb0905622ce40c5818905a643320c5c1ab035a276a0c4cb0904ce0c9408f81bb047214140c589db1412192470a974123be54140c487b70f62073436c868d0fd61e94b178a0305f627fc10b81c1082a52e41238437142649646a6418b823e0c94584850504ce06ec11c818b0f6e1ec418a87eb0f4a062417d962505fe085c0e086d70db253ac15981cd2972091c12292590336074412f8ac883a332246359383142610520c5c267023e0c9458485052c3206ec369818b01ee1ddc3d587eb0da20744ba29741191e324c64183d5116a222a0e8cb0905c207ac0dd823917f6477c0e6962f17e20744bc487090e4a2fe20e8c5d30bae09843bd81d08da3099cb0c8b0903761b4436b835b05661c940dd81cd2c5e2fc417081eb04722fe40288c8a8eef099c192811f03760becb1282ff042e1b4436b835b05662fd40e68247048a49640cd938317ed14161338b09037608e43d0879b0f321fac3d387b105f6589417f821703821b4436c94eb06b62fc44ed877701422fe420a85e1086e1412369ce15056a2fec36996f49673113417982e096172c241708b0b192e0bcc2264b0b97fa06b4192811f0e16) (q (ReplayFast.packedGroup 6 0x1b8c2739581010a1fbc2248719057e0eac19f81b103520d5437880fd05ea036c2a985590a9652ec6ff957d26d90cd61d581b1066a04041be81a902a653ba1bec37d066a00942a584730ab20b3a239c1b103360cd40808655097a0eac239847701de05a403e823086fb0cd42238335075606c40b6952906fa14ca23bc447066b0eac23b816d2b0a11dc1d5816d022e11dc28680852db20eac0b6833503621e9c07e815b06aa0afc19f82f50e3219dc7918887085d11de042978108925e3c09182bf07560cfcb6c84770a1a18fc25284bb1e3e0954577884511e213049f3973719a60f0465244bb8a1a18fc8e194170c622a2c51e825f19d9129627d8f1e88ef021415f83ab067e5b6425742bf810a511415f84772ad2111c07e8861156a1424252969d041d129607e958523a2092c12482d72ab20f0c1d993d6857f06c423b80852ad203f44308447156a142425d850d2db20eac19a8339288a5614481811705a203e40f5833f2856365c7fa82bf159228848228da31362097c2529517128a2e8a23bc3ab067206c407680ef02d211dc1c78549042a182408688b704c208c2252c25f199d11de1d581b102da05a407780ed0672085430488b70462117e7118a06884b23041b983f3080a12149bd43ab810a5b6411b809b0b2205ac96281b1013203b401288f712d222dc639834b841e095219ac0070c7d055601288b7043e0552191d52110350b5e60c936c857f41142688d971b46073eb5283c50702121c147922e81532e0c11840858362021405481cf165a111ca7793b10a8e1dea0e7c1b1010a14c4bc080a90832281c0b0c1b1004a218404c809b001a05444a740a9810a02a4ab48ab501fa2182054c0852ce206c429885330dce1b8cbc78c730a1a009407680ef165a18fc4a18435015238142a683c302c204644b486090469058659680ef2f1e009407f810d11ee0b5c5b89384815303bc01280ed128610d40d891dd17c202a40aac8f7035102162848477010904aeab59568810b02141ac83ab06960bcc0959673138904ae1d5835306961434452812b2ad20bcca0887190a123e1c78182d1086e254c2f186a1057e17847998604825714341d58353010a0d641a58b4705e60c8ca0888a5066a04ac0d88509097603b4077816b02da0554596810d02c2255c45b80b90dfe493c0e78abb12910d2e19183ab0a1a0d4c38c8335025606c428484bb010a0d6409e8025022e0464077816b02da2cb407e8b4711ee2004035834b090623fa1a5d359265e0d2c84643238a1a0eac4528353010a14242768b9518922efc1698c4f06461a244f981af0e0e30ac1ad8b570f6e23a43d796731d1e30d21d5c335025602141ac850909da14340d896bd084a588407f8adf2ad2255c1d580ed01de22dc2608b5504a627ca212c3592d7a2e6c1d584c1189e27cc62481af065a20b21d5cc5513f6318419681af0e0e0d6cad785ae866b02141ac850909da14346238c3d13e230fc0d78689066a31141d587ed2d7a10921d5c3592c42129219ac08513e206bc2868c4706a622945de9683172504ae0d88509097613b42868335022e55a416880ff07560d4c17988310256117c39a8389210a47aa22fc953057e3cca1d5c3350362142425d80850a1a5af431f940900be1cd48ea8c47187a39dc4f84335810a06c407680ef02d605b45968335021a255c45b8cb2866b02141ac850d036204f40129447123e01ac19a8353168e4cc48479361069710149e74335ad7a18fc5cd931e85fb230409140858a121434042962b05fa045c223956905a203fc5f18be517de2f9c5c283350696192c4048bab10ba0d4c3388bec85fb0214b1585090a1a06c41d58a47288e12ec22f8d6905f9117e0d8850d0a120214b158b2d0756291c08c80fd0976511c295845f15320bf631f8be317360bf222fc1b10a1a1424042962b0756291c25d8be317ca2fbc5f38bdf17d6117c2e19406875703b40778025036204344ab8943116e2cb40b580852c56142428683ab1ad2227431f8bc113b22f7c5c693f6875702e422a88c110a90216b15808482c306c4012810d01da03bc0aa8161128600341d544bba3ba56143464477836212ec23b40858a122ae40428101097a5a2c22386552a51021604282d10a121434b8d8353114a20ba564cc0d180630145d784db1711229e0b588a69577178c13082349573142428681b115725c6c38c8353100203f402b89569573142425dc101004a06c4ab4895701da03bc0aa80571286083425d85532a5111de08084b9097a195423b4085822e291cb8d94110a1a22941a987190a1206c4077816b02da2cb4959801d100257140d08a9908aa486c0428434953304cc7d2970503d12a2e6128bfb184213ec3199736879306ac1e449d1aeaa43a24c0cfaf130126c668d89d28b1316244d882f113a126c62c489b11b8a2db24d8c9b10b1206946874a47836252f24e8c2f313392706a1883b88b1316244e096d916d51626b1b858916d527065b58a47138227441a884548b130da4a7095ab05c60ccc55d83410b1110961968424948f2674029963693a3533444e89d0941704040dc8419083a421c0d449c196d62704b398b6c938326c44e08b452b56097455d4a09805611c46824a0790ee048a501c40502452806382958693ff1b6439c49898ade55840e5448d931212347cd83c493b7) (ReplayFast.packedGroup 6 0xf5c6ad4497894e050e28f814288f314cca4a95e887af017c6b5805f08fe147c24d8cf5028758cc750412588fe050c1eb812511b50f5e24f88b8824b017c4648143024a11fc1eb8d3711790f5e24288b88287049402f88c908fe050c46c804511960a9c46d816b08260a444674143824a11fc463805f1192232c0918143117a0fac46284d51c3e1564a9482a711b5050e28e97c10d560a9c4628d8111b504964698125118e11fc35288d5119622e446b86650a3e080c2618815102220ec42b945c824b11fc24b88b880bf017c23f88c70286234c46588b9024a22f424b88011052211c1518dd10522224c46689b7119d050e02f847f118e22e42b5814311b200ec202849b070a1f0c40a849b0dc1050e09288bd0efa23144658521079a1f7c3a683f3024a22f401c82a71c2211e446d412591721214be087fd10221b8202fc1431406017c26384a107ae050c092847f10122cb43718d7f1b3a200441488470546374414885f11b0626dc6c346e388fe1284263812500be2cb4371845d10260a9c3f6481387ae050c23f86a5080e20044148847054e37446da83c318f626b463a480988ba13b4596877d0fda0a9c6c7405f898e1284092847f00be2cb4371cd8f054e373202fc4c709420f5c0a1812508fe0e34404851f00be3bf43718d2490131f3c39888292f8220043f682a7165a3652367cc7f154a023c513461d8a42147c6388a0b18c5167e2908c9c898f11fc0a183d7094239f409184c71d06101c7458089153608c2263d7c10ffa204474384c70cca3a42263c51f098d12860a183f3024511e609e90fe87af049423f84a107ae5f2cb668b2d1d150f5e0a1812508fe167c3678809165a035c4098e7d1da20f5c23c861d2bc9204e290856b2f9d20263678809093e14846c5877d1afe5efc6c78e451b2233f2404ce87165a1f066ec82a71b311b3e24d84a71b32035c202803b06f615ac29087c10a5618cca2c8ec909aa5e3436747c18ad6148428e8c872be23b241e687df0e9a516470886a31a11167e2cf864b0076126c77a840510b5167e596805f0b3e127c77a47a78a3e31fa3b1c3f3080a39f2371d6911d45167e02f8d94894311fc0928497094220f45968e8682873c4c0a18d3a8b1b147c3328ce52d31050e09281431d2a167c2c68eb70d23148428f97a08b3f11fc24f8b2d1b4916360a18e95071a3b6469d81431d2a0494037847f0a42147428f83890ac23cac6f586650406130c407881528da20ec1e8853f0b3d050e01d8f1308fe126c28f96331ca504960a181251d2a00ec2c68eb71e2611fc24d8e530f7a51ac3b1412588fe0ecc75b8f2b1e2634ec33281251bd5050e23f85210a3e1a441d987a702861a8437186650986203c409946b28da209cb4c83cd10021f02371c5210a3e3ac469a804f072e1f4c3e787cd0eea20a43ec83cd0dc6200620397a48d43148428f88010f9e20243508eb09013147c332969909863d7c75148018a3e1cc440a97c10986199477e4143890a050c7518d251dfa19940928dd28f4f3a9c3d38f0e8287148424b8143100220241e687d91025050e2908d171a6a34bcb4c877d0f9a050c68e4809892e15ac290851f1002516431684c89003148428f86e30ed651acbd187c19d3e1df475546e38dc63c7467e8dde8dc71df47698cfd1b991b8628f84c48d2311fc2b585210a3a147c3708e9100761b8c2c6840509ce209475887bd0f823b4ca3594a9072a14fc43e8f1d0d22135439e8449190d1b8623f88010076163427386e11a261ef2400cd1108fe082428f8e870cca132469688168fdf0ecc74843d7883257c41eb8ed08fdb37346ef877d1ba51e9e07a8d288ef716bc27347638a6234ea39ec52118c51636371847f0ae2209401d85210a3a1d8c729858d0f863cac7698829080a5e9420c873d1e391d8e23f85210a3a126cbe58f131d921354202841918cd163623f8571104a00ec290851d1ca616343e18f131d9220a420297a508323c2c39ec4d518cd1b8e23f803b10b23bf477a86e189361632350c397009e34d2338ce2500e639f2329ccc9072d163628f858c8c975e7474145afa96a5a622c6c58d1ca512ee4a88aeb049e2d2223fc4bb1e6d032ebd580cb08fd15d61f58122897712ec6f844e78ada56a225dc4e71af612ec74d8d410096080c79845318a42147cbd144e7917612ec74d85310ed651b42998edd1a8215bc0fd84e71d7a106409194c308023c9426a8f170b363c1a299c3eb2f6914c66a080330ade275225dcd41006615bc25d8d7b1e62080c3b188bb1e621484a3587870a4e3af225dcd410a42147c2988ebd009e12ec9ee8d408a63350445d838d0dc23b72273c0410a42147c0fd804f039612ee41c8396894b1c9428c4477a9ea57940dc87192f1e1ba4a0843ab8d162ec20edc65322ed020602c81db01010df61d59075100a5b941be907320863ed42cd849b093a41e48418ed7204d0df684a847301760df42ba804b2e4e4c0a239d1d9080a47921d5cb31066a02ec1d591d923b64794027873c87571a141bed2fd25de15bc67b43359f7e1a147bd42bf825e06c40808593117e108488040db84ee3c4413c4085836202141d5833f06720afc19a97830a121fbc09786e50dc61c64224958109ce529c06d807f07b615441be80ed01de4acc44092aa86fb036c0d0881a81b70cd409785092f06)))) (q (q (ReplayFast.packedGroup 6 0x376434889070a62013c24c8dd30fa6377c5b48d470e8a3e7c26b935300ca07ac0fb87391b5d122e1d9805f0aee147c2458dc71bb21a4448385310932374c3e78ddf102a1b1426486611c0d122e1d9848b0fa614c49b18eb08917017ca2b801700260ecc3a297911d623c3c3488907009e126477e858708c63c745b48d4709ae07ac70b8f9f26a61ce223cc4990d2111b61d98d3519fe345cb4c8d9b0fa510ce2248ca088531efc02f43cd9e165ee477c41a780da01cc02f851d11b2236c1e6842911a605042198a7d034e29ea219c07311a6050402f85210a3a10cc23681a7151d11b603988d30282017c28e851f0882069c551443382822a1c20388c68853017c2bb88db28ae1efc00b801911725ee445e86190efa2da46a388c5249210a42198d0a8853148463483f3118d0f3645c88db00e6017c28e83cd11a65ee445e877d1a16231446393170a1a0fcc64343cd89da2ad2036c05f08f201cc214805f091601b41e6849708da370224bc5210a3a30dc61c8509184e29dc04789ee88db017c214848b083239f474a80390db614840c381810daa15bc3b197b528b230a43ef874d1dde38421e6c07300be0f34214406d80e601b421443cd891609ae745826b00e501b6039806d00be122c68887ef04db33f46e0406d80be122c0368dc084d73a5404ac407024501b602f848b0ed651b41e68e7d08321feca32969b1c4a01b404a8d031d29025602f82f71bce38d4144826d04d6397c23686c51bee3a0a036c05f09161daca3683cd1cfa5a6c712806d0fde3444101856908321dcc3a594650ede00bc2908e8b1d2a101c2d6939d18d2262404a8df505ee31cc35196951cbd122e1d9925a8853017c214847faaf239e223cd57911b110a621084790fa61dd42148e9488f314c468844298842344421093dd1b810f3629083cd1d291086abc805e87375a642988d3480e7017c0398d45073655e46ad43d78a7210a4407439b9ad60e6c6b784950a3e25e440a87c321b235221cdcd6b0a3a147c6b985670736203c40a946d0ff61f0c1eb8d6709060e0c002846687af01cc6a2805f0c323b446b185331aed0e6e6b9839b1abe017c0398d451ad62324290851f098a132424186610cda359c6aa82710c325a3c259810f1da2136431f8d631aee06a428383eb084231a21cdccf5006a14c43e987451a2a35241018d7287171844066846c870b159c1c1436d8ace5f24bd541438ace58cc1c140739192017c0398d5b0f7e0ecc67a94291ae635246af80b3840602ccb4c407380e612746b5407380e633d2092c5af1d3101ce0398d5b0a3e35ac26288150f8639542b68d7680e7232402f87bf076633d46af86911ad5017e23f805f028601cc6a282a71a9101ce02f81431a9233d402f81431ae6080c02f814300e604946b9847f1aee15ac5968d6b076619946af885128d214c20a1c073024a11fc290804502860db41c5838f07661584b668e452f7e1f0423c849f1b4a36546bf8d8d115e06f42c0804f1b1e18ac65c436d82860494039804508fe0e2c1d987c1070a0db469a858d1a2d0e166d0858d1b190db634882a71b8d050e039804508fe050c6f2829d0546396c7378169013a043408786208287050c1c2847f0c1a148428e851f0aca0f5c23c8f131bb23a9c0de804f0b020e6c1b6848b0b56194c785447988ba121435043d780e60f5c092438588fe01cc0928d351a5212142c683d71a2d050e0928073028651ac59683b3070a526469a438580e604940a1946b08f22cb4022838f0a9654749a983b308fe14c475880d72d320e146e34479824a01cc28f8d251dfa5a4475183d787662cb20a1c47f0a3e203c0a18ef51c023bf20a1c837101e0494039804508fe035c596838f0a9654749a9814307ae0e140928073008a0e3c2b08b2d076611fc6f28dc70cca3bac4288daf03d61cea1ebc51f1c0234d21c2c2a30e562e3c1488e2e82871dac69490411e1d01ce23f814300e654fc03981432f9611fa039c6e3028611fc2e280350d4a125c3ff838507ae11e476c83e900e511e623f888f02d20a8c73943858286171437180350d4a125c3ff847f1e4211e4766888f02d20a8c736407388fe15c41c287c310521ef4a36851d07ae140c76c86a900e639cc1158e2a892f050c2e286e3006a11fc325849708fe1fb478547ff88fe377c1eb8dea8c9711fc6ce83d71b49171623f8e9502863a2c2e28e7d00be356c3ff888f02d2192a3ffd74b08fd1b8e3718d108b8b0fbc2e246e3828611fcbe581430dc634ba3f6c3d71e251b8e69d847f07ae010467f43d78ae20f5a355c40102451a9623f857100be35dc6b783d788022afcbd241438286370423f814307ae5eea338ce7d0b560f42250c07b00f219c21ebc4a11a6e0f5a250c47f02861284325ce5f05463702250c3d7028612846c5847f0c963a0cbe087ff0fb208ac71280731b0239f2250c1431aa211fa247ccf91b4a363c29883eb0005050e1eb812508fe050c6948035091e3664250885911ba3bd43de84d528d6530c29884191d4d123e69480351e2611fc69b8ef5091e11e4329cd811d91131e01a803f19f1050e23f81431a7615d423f85710936130c0a18d1707ae04942908d1d1b02106473185511e2a206c64e41438936050a261c5210a3e1314407881528d61f0c32944a188fe3c4c6cc8ec9007e129c23c43d780be) (ReplayFast.packedGroup 6 0x1b40ab805f03ee1864a8e81a702f201b4059852118d20afc09794fd033205dc30c951d0dea5bb20bbc19b0a4231a419e8434825f05e40d3806d057e552c5e58c7501ca017c31486db030e060436a8c9102ee017c0fb86192a3a035c0bc852118d224c40d3812f07110afe02f81f70c32547406b81790a4231a449881a709b20afc28c83898de203bc4a142bf80be1b1411b41f7834e05e403680e500be1e9c63a81f7057e1ae427581990a4231a425c833d873e30ba15fc0e500da05e40d38c7503ee148463487a70166245428c869b057d07de7cc8bcb00be18a436d818703021b547ac84e5192205de0bb8a86834f14740bc806d02e2321a0bfd45b071505e603985210a3a02140bc817f142224d4547417f82f202140dc806d0db614840c381810daa05c44bb8a8318c63bbc637417982f202cc224806d02fe02140dc805f12ee069c31f865108ed069e072805f0c521b6c0c381810daa147c1388c71150a32147cc8bc92d3d05fe036817082f302cc224806d006e01cc0ab851d185905c601b807302af0fb42028ed8827f0214a4f406d80da042e0da812280db02cc02f8ed7027e10640b8810b02ae3a9c0368f0e82af01cc01b8405016618742418ea300da3bf2085c05f1dae042c0ab417180be3b5c01b80730a3e05c4059813f0832017c76b968a827f0394085805f1dae05e4b45813e82f302cc09f808b1de605fc296852b02f202e4bc684b482ff00dc039852118d210140ab417980be3bcc2e7808b063600dc03986290db614840c381810daa14242838157080a318c5418bc718de05de194969e82af01cc01b803b1e02392c7898f2b0716120ca6e8384827f02cc03985210a3a147c6508ca30a1205e461a410b816600dc039805f0a3e0724a24861b1bce042c76b817f002a04fc0ab8419089252440b8cc7f1976101478084831e25055e77983db0b9e15241c995c6827f017c76b85210a3e04fca448c34827f017c76b851d0a3e107420c94911892312c26e852d06a9042e059805f2892379c28e851f02ae042cb338171027e3122085c10b00bd055e02f80b32892379c0bb80150c36069ca8e865d03ee055c0fb826b836a148463441f780be512430d80b31bce069cbb6951c836b00dc039840508063c820d3c51d0a3e599c0b884190892069a0bbcde70c36104c0bb833d06a618fa0d3d49119a105c6290851d0a3e5224650410b8216005403f93d90825042e30d94492a3a19740858171083212f20b8c45302af0f6c8bc85b0827f1064a4840b380e600dc50188c680db01cc01b803b0ef5018628e8c87154e023c517403780c23a540308e8700e601840368d8b02e2069c0ab813f036a07dc225826b006e1d8c28e80b3197e331c2858e46816701cc030806d1b1605c40d38157027e06d4135803700be0e9c243850f1d061b145f095ee806f04f401b851d190e31d42438e830166135473e426b80c209aa0fbc1b500e601b40308d8b0a4231a4290851d19563a5420387631d1613547418c9d090e3a1a0dac07300da069c030817102ae04fc290851d0882113c2868e95071232b463385c3196104fe6c58521036a1104227813f150603a4631413f8a42147409f8a8f15263a5420385c31d16141c54a413f80be14840a0813f011e3a2c72f8a150d8a166450c41b580be14840da8a91028204fc7458e5f0d8a14620dac1230896017c0da8aab1d2a101c2e18e8b155a1b1472f82a11b8106d6225805f028204fc0478e8b1cbe28cc3628599146d055e0b881a700e6147c0ab86cf02f3148428f8449151a31940478a0e82af05c403081a70a42147428f815702f211242848ca082f3147428f8cd11946142c2258c7f19ba166466c415782e201840d3806d1d1607dc0bc85210a3e11240da8c6502ae05ca1c4c509025e06d40b9417180da01846c5807302e20efc7458141071229d21dfc17100da01846c580731d0e0efc6148e891b150efe28e83bf011e29ec1d38a78877f14744fa83a713e105c603680611b1601cc28e8171010a31446178c411d0e0e9e2438e8309aa1d8c74a417180c23a2c03680730a3a05c40da8173025e30b41c4c4071d2905c6036851d08863142030c1a700da017c290851d0a3e15dc030817109da0e241e683bf18a230e4625891d195204bc496891b02e60e9c8ae43bf89da37fc02f83b3077d0f360308dff0a42147428f81b502e604bc21483b3089253ccb378ca087130184276805f071206d40b994c108921efa1c4c06100be15dc1c4838d09da37fc02f83bf8aee07dc25c80692db907de276851d0a3e3344651812f089605cc66c8a270366097c608417180da069c030805f0aee07dc3df94570766005400c83cd02e20efc9e684330812112428483d88813069c036805f0c521b6c36a851f19f6337418e86b110e21022219c4b70a360a1a204c1a30a3e31fc65184090896170c66c417180be147428f84330d8a4c5c286817109723342219c05f0a42147428f846d0c760a1c30b84b7122a2084219446d8a42147428f851b08da10cc287446d80be04bc4a98ba4879b017ca2b801716d2142c68541f780c2017c6ce89391a160f32059d79f290a3842030c429076650ac0308cf91b1a36840598d7e80c30ecc039846d091607dc03082a11cc1018629887d30e8a013c2c392ff00c107de02f9457002e004c1d98de51b8e)) (q (ReplayFast.packedGroup 6 0x584a174057800a015c251810b01963c4a02bc00510a61ef414794531c7e05ec07082b11d0a3832004c00500be3a1c2bb800880630014694400b89225eb44294009800a000c01b8ea7117201a474340058016379402b8009093a0012005c0570012127401f851f02850026001803700be00247058e788013002c688800b1d22002c6e0820319fa002c02b803100c22364290851d0ed61dcca36874308c601946fe800901d639f41e885ab1d29018600588d900ae00dc290851d0fde344401880610a923a546e0820319fa1dac3b9946d0e86019473180090ce10186005805711b23444bdc8e830fde00dc28f808d00c239f420c94c309aa3a2c24c84c5102e1dd4136408d80be015cbdc8e830c32147c04687da80c33a54030805f00ae5ee474186190a42147428f85ab07a200242c38741011b205426486610c8101861018dc080af000c01b805f00ae018446d8d8b1b1a15dc034c3b32905018602b803700be0184034807b00f2043c21084a11b82394473e8e250fbe1e24a7682f70506379c71a4069806e0574399406180ae018401b802500d202340a8800d1225023602b80370e6601a601b805f00ea01dc1aa8593289209c470584a11d0605fc71a4061800611fc02f4057806e017c030861900d2547402b81b9011a00dc021802501ae04fc015408d80ea01dc2c94057806e035c02b808d02ba50ba02bc037004a035c021800300ea250c015859f00ae1254a528eaa811b00dc021808d00ee054404e408d80be18642c9951c80d3236c0308cf91b4a01a427680cb025d01a646d8069024a3694224808d1b3a100439e412580d2369446d80610a4204942cf8495025e0fac63441258006363446d851f08320e7c6c783eb18fd01a60018d8d11b6018401b805f0a4201a40928c390832310404684471309049667c80690006363446d80610a4214740928c3718660234296852b0dd104960018d8d11b610646c78da501972394a4a853280d3000c6c688db0a42147c61a84191b1e30ac1f58da480c301a46ca84c700c101b602d801f008605440ae820c80d301a4020803700c2001424a8ef91b023b140368f00800b147c00240618a3e120c03040698a3e374c2418cff006a0186262851d0a3e203c40a87fb0f8601842324005ac664362001c51f000a01a40018d251dfa168c1018dd280070e6ca3587bd00d200dc00188b911aa235c0a0885311b6125406b969711a5000e0348157019613b409281410216000c789412582ae032c0058391077201a46d085670249032e03484c7073651ac3de81710ace0e0c04680cb1b3105c67878da11a6a11e478e415781ae017c30c951d072200dc2a795e50dca1bb43958d370d9618fa0a0c0690a42147c24e84c507ae130a034c00b1a22002c01b8e912d321f343ec84a100d252946c587d30e8a013c104858680d3002c743805f000a3a0c30c8391006e3a2c1dc8d1108f2362ca8e968f01ae373c3958e21020259c403484bd121e577c511412f806e363c4578d9c824b00dc02f88af091e05ac4c2410b806e3c2c4578ec88167035c14c8732811700cc0f781ca8007148428f856d07d614cc001946d072e1ef4a86406d87d614cca4a8e588017017c2bb9431006d001601b805f1c16002c0028e868017001401b805f00161204243806d2af24884745400b80161ff43e5839a8017148428e851f08ce11940058541073a1f3c40a86e080db00dc64f805e800b148428e851f00da120c045846708ca0014085408b8a42147c3fe87310f961f0c1ca83970a723322036c03700da12442448d9900e74884785406d80da1ef4a3580b280db147428f812508ce119400280618a7a0e0a01bc03700da022c0a0806100e6366424897ab024b1ff43e580b38a6234a2039c0610116050403980370076148428e851f090602cc23384650217002c29e88b3072d02ce01b808b0282018424180730076148428f87fd0e621f2c3e191b907290186045814100be02cc097810b00c214b4092806d006e365477a849d0d223492045c0b3025e042c030852d0a5601b401b837b08323bcc045800d08de27443bb414180be02cc097810b00c214b4092806d00e600dc01d8d8d1d4e3a8c24e836d1d61049626a80b912c9032e2518f0a811b127424a8d9c80c30234092806100e502360918073011a023c01b8405028201b41bd81711b4a13543f88a1c811b04944c58073006e049454384050a422a44458851f154a050403680b300760dec1b5808d02ae116c0b8839f09aa36947808eb70fe2032c0278d3a82af04942908a910166112c53e414182ae04940da8141150d055e0398a03006d050603680731b4a0504790412580da147409281b50886321a092c12502ae048c036803706f601cc1f684051db2369426a87f11881055e28e8c50824b01b401b837b00e6017c28e8125190e10140b88da5078638ac28795e30d8a32fc5ec8e730fe2127417c85be824b0494097c17102450496285812f0166112c276813d00da01cc01b803b0a42147c20c84d5024a15b420284e70f7a51ac1e78009072e36341bf8ea2824b01b401b837b00be18a40d186df0db61b546d28eb70fe204946638ccb0bfa2134356412f80da00dc1bd80730a421474655812f18d2101413584d5193a1fc46d2412f8a4201b401b807318d20fb46c78c9d093a3b22036c03700e6) (q (ReplayFast.packedGroup 6 0x4c7410482151e125d4c1cd821503a607fc98e808b24964bdc1dc878507d610049879305263201ecb4d80cf09aa0b320e9d31d261607fc1de872723c209b467e907b0ede52a40e9957b260907fe98e872703fe4c2c8f0803304da33f483d87730f8a536ca4192f683ff4c74045924b23c207fc67e87730f8a0efc1ce92f71c9a23941d3439da63a1c9ca41907b07e60e7498243bf83fe4c74939821507350e9e98080eb26090e8e03683b88117160c98e85631bde20fc3ba808b23c10e6e98d8fc323c233f43b6945f07360ecca49930087371c9ca41907b07464c141f9839b26020ecc0ff8af287473f0c98d907b073b0e3407a930087374c6c07a8fc2872f048c83a90772d360df479f909503f611ca1cac3950bda02ec82f829120850e5647e8f7a832f065c8cc439380824b721c8c03f007a3cd21c5ce7f2c12581caa186f5043a092c44c811087130ffc255437f82b23cca1b6c4e31c0a1fd21b5c29f283d0d2e5828345964a13ec588434385420a8c1e2433d853a2f52192c04509590c1ea0190c900725004b288cc30bea1dbc3c7934d1ea24e5c78482f984724f6a172c737140e1a4c1e142c58d260f7450342bf9cca092a15ec5f5053d09f628a949d2b2904be3c5812e84e307046c2426d84062bd2135c1fb229909361ed8a0683c719cc08586370c72244201dc1e31e6500d601d803500823cea106cf571edd081e6de812284031ae435f84cc83ef0bcca08845506ee03e433e955d2af207be34b83b8839312ec126899e8387035481f419daab20174504415d9f1a254a04bc0bb012d052e1998143932226e44d28945156504260e28f32819723b4052405b9b8a0bcc38b860124361c5c30085df2dfa59a4760970500b610dc01282d10196521c53992711e6624cc33b80b32b4e052c5228af716062bcc19880e91fc217c40ce8393131e0ccc172860481971c5cb34805b0cee02cc38b8085029502ce1dc8577138101b61a8805b0766112c227806d01660584065822b26ea5274b3494870212222c2ee96fd0eca050c36285790a225bcc2dd41438e225274b3486c7022a3ffc0e1930e8213016c1d9844f00da02cc0b080cb04564dd40e1930f1e6614643348b1108c218fc51840cb876602cc0b0844f045e5a6c06581c3043a1c94bb088ab094a0cdc09140cb80da53bc0b083b3016608bcb4d949d290e113c0658f3318323e8c98797610e4a1294aca84f120122d42065c161076602cc117969b293a521c227844b00b6032c2a983b102125d84392821d2b2a14548918b048213152c2ac8553261e3eb474e40cb86a20ecc227806d02c21dc404e80cb045e5a6ca4e96691c66521c225805b0212151c1d894f508fa13a4252880a8213081c445863c81974bcc28c8031162102ce08b806d88960ecc03681332ab2032c059966a8197556403a807929e20854084406d94e605740a8800d01960434310405b80b6010c036844b0286521c04e8a9700ea01dc2679176828701b4225871700b605740a88143001a45dc086956d0da101b638b805b00da45dc9108a732cca052a036c0250c9e0724036948680b7016c719801f10c1016e02d81ef0402112c54b8379000a254c22383b083df016c38b81f70e2e1804225805b152e0de400289530762113c38b81ef0dde53d45b494ef2b29080638b805b03ef37e4300405b80b655a4a4341ef8b62398a0e4c6ed0ca20eba0d3d047034e40aa0dad0f7094e48da0d3c28f20c1068e133838083334bb49184187806620320c0c09b009105fe64083070c45020637d937880ab01540404179996e25f20bbc31d02ea05c4b88825d04b626020bac2ef04a905c60b88a43064a2b420b8c32b1481045630d833b04fa005ca2b861b067609f406c80230d8a09e46f386c10d7607240b88955021625bc8a782c502be369c415811482e3186c19d827d003e09e4a53948925e205c419d8dac82e305c408582bd067606220b8c17502e2057c02b861b1b6e1b1423d947b0676186c13e80231d5a21dc5dd89ed185629d461685e9185105d6a44833b294d05c630d833b04fa005ca2b416587e2101c800415f8676186c02b974e82b31f840f24157877608020a1c00d152d00a611c8029122105063ca8d4e8007000cb43412f800620ca092c0030ed1042e36086bb0999015e02b8215068a0d0c0928f2d025e222c0858254824b0d149c340578282015c7998125068a08dc0b5809b045e1dc435986b90d7e009428688f71122050c72e87252c5e09043eb845712de0a2a0a1c3430282015c799850d101505061078057824a0d1411b816502b2026c11787710d661ae435f80251f1a06540a08221047a08fc70c805709f213340ea83a2828307944b088b501490496092812f868a4aec11b4125868a3cb444583430696042e1a28f2d11164f34359850d1cba091cb17824b26b605d46788de70246115c509858a81970094489408d9a1a4462039d099024501a6aac8e4e80cb0ee44c7406188ae36f202fc15f0c11015e11e86d6806f1b640f340319462337c71883d52315002e86285f5218d0026086810f12d1001638b8639004a1d4a001c00500063a9c0028dd90012001472b8005006e0a6c14182951b3238fc3968e688013002400288b90062001401b8f0f1bb2015c77a800b1b32017c244807280bf080c7da4057800a00dc02b8d9901ae) (ReplayFast.packedGroup 6 0x40e32b810282db2d6c73a414382da2cac5918143010a0d444d18a4f164e06ac3828b15110a58a456d416d964622240a1caef16465b64580414189de13d4550411da34a2fca06fc5c31401033e14d829515f501ce3f289d880c30504118404393262b4412f8ad88033047403082eb023a01841738073003204740308047008600540098237046208740a180ef01fe043c8e28725095e033c0b686e50d861b04503854d294e037c75c416d846208841e985eb12c605b40f693470a963eb4978416d82da08c2067c6930d7a033c503416d87a617ac26689630cba4c841dc41418b9e281a039c11d00c20b9c08e807300c20b8c12a4073823a010c00b8015002608dc118816d061601ccb348231099a16cc2ee877f01e607949554073802a005c021811d046e05b4030835f0282083c8b640198286047403080730032050617380470365006608e801900e601841608043046208dc0a180470bc203bc8e2810b0f260b92039c0ef00e600641078043046e050c08e8061238247142e88141031b59a49554141808608dc1188015061600640a1804700261c5c1d7806480e7010c11b833b00321c4411880150e4a5c843004019828601cc021823101de063411091c5003258bc021801502821162075c1e30b49006602180ef0286011c08e818d238a08c411b807300c2006400b82c103aa23b40858793140e03ac0e1854b1c4247f425741c383be08f415c821d0d1e3b94313810f01be0d520d9d30f00c9063608e806102860b9c12a416da2d615648734143823a0b8c0304073808604740308047002a08dc1e8816d05c608c411b840300e60f441a38229040e1af436185ea823b07e40a1811d042a0da457e4143823a0854030801301fe050caa182cb0dca1bb40ac956d1389050e08e8215138a010cbb18047026603bc10a80610086004c2ab81e50277178444591c4823b04740218061008e005c2a9865b22d63064164411d808608c411b821500c2011c00b8015002607e40c68dcb22d60c0c2bc8559028606cc1b486792ec24e8c0218013002a011c0a1836912ce33a411880191c3a182c0db8a4b178a08f40d48e97023a267c09d8b251dd23bba0d9c013002a010c0238061042a005c0c6916b0ab2050c32b8231046e372c2bc862503f200640d980ef1c3a182caae91c111da1c943c984af24ea438a0d9c043002e08c411b8dcb0cf90636030955503f2063403082150366550c305955d24e906ce0fc8061042a550c305955d066a267a0c6c18d00c1050e0f280f31fe101ce2dc807280c3050c03082148283369cb1893e480c3043403081b9028656ac07780470086083c1df82370462471410e823d2a5e25dc8c381a880c3050c0238043057e0b3c10780610efe222c17680ef238a0efa09dca351f6a3cbc7c84061857e011c02182310286083c11b81c3063a0b3c0658b5f05a207ac00c8017002a004c07282ed01de04340878061077e087411081d9047a0d1c0d4813b03660e5c1be86290d8a042c86984b10282420434292331f1248d476a90508283050494894d30d0a3f920d9c20f03b206cca3082fc877f5a7403241b39ce206ca1bec579115905064c38a1f13be274c4e1853702825d12030c043008e0afc167823101de050c1769757043a083c11e8237021a043c0d481eb0196070c0ec837d00c20e5e1dc968b2bca06cc06f83be80c3050c0f582bf059e083c02180cb046208dc0e182ed2eae07641be8123008e010c030839f0736116c1e896db11850df60218047046e004c468946125060ee4503812325be5b6c4808f431dee02ec3e88fb686c7331c12f8c06859f0afc1798142857f08540a1c043057e050c11b833312ce07e41b481a51595050e15f82f1057e010c96780470d6e050c7998da92aee5af20a1c047057e010c967823706660d8ca2680150026005c00c810d0d6e050c2a880f31b0a048c5e28372828715e411b8e9d066609dc967823103ce3ccc0a182212c5e157c16783b106c70ee45eb42cf86be0b3c2ae85ff03da0d8a15fc0470086006411b823108120afc17a80ef04aa0874110834703c61c3c5b742bf881209540fc8043046208dc023821d04420afc1be8acf083219f215fc0430462088410e8237008e513415f83970833006456780ef068e1c3c35d83958c72249215fc395159e19ec15f4395808e010c1cb8230866b010c11b8047072a5b6c402833501762cc2204c043008e004c204813303ce51340fc8ec1159e0df2204c043046e011c00c82f501de0434087970500ca180c4999109068e0c240d44225838a09120d9c459040d04c60e3813101aa4ba4086810f01e22e3c4a6895f0ab222dc07941318aaa04c20abc07902ae179c3994157844a57b403c804329c2071c098816b02a2512c2aa894703661b9406a952503520a644a1807d05da0b8c9dd857b08ae284c25e9069171e46ac2a589b9111a270449d81568263527c20981311b62558a201c21d131d0fb6b8480b087b3376c66d9159093e4eaa1ebc7171a710f5621580250bca14143214035806a39ec7bf802f208d05fe0bf8db887a30fd409143cf810a47ba010c68b10ea00821e6c56f0b990efe37a865f08690e9e30d81150c850e7607f8ede873727ec62e825f17d90b3629b8a6c84db38dc09141ff8c7e18cc1e2408b81163f0a0e9d4112875022e98d965303a6))))) (q (q (q (ReplayFast.packedGroup 6 0x575466387b514361e745d1965b039a009a0a3c14705e619441bb8cc6828f051c0dc8cc6828f331cab780e5199a0f4c3db875f07a22a7450f83d5199e54bc4bb84ed1982051c09143d587a22a74ab780e5199a0f4c3da8797143e06ac3b38149293e09946608c4308825114a5e8ba3128a2f4c09c869f0636133c10e86fc87a71c2c1e896f515390f460428cc6876f0b4c5d143af85ba33321d5c27b1675051e09081468747485487c8e2d2475042e0858346809b47b47e99251269e00cc02681c28733017c87f4397a37e1a621cacb8d087907fe35181fe871f0bcc721437d867621a21b0c60308a626bc7bb871d2ada06e41a88b2d02265c94107832286970ce403e432f87460ef215bca1306050abe1a092f2804300845268085164100861578b1b056e050c3238b13098226840d5863116420084576832b05ba3aea15bcb21056e008457688a529fd0adebc7871915fe0084576832b162603a427689a12eaa2c3c58381c7011e2c7c0a685070eba2ca43d995d4855f2c4c59081b900422bb415b8b2909fe0cbc1a597a708ba52f416895d50f6a1edc07486330f2e201c3af88f5055e12a4025814c86972c840108aed02860b741a589a11642008457682b716522c4c27f832f2baa1edc3af814d011e2c1a1a5c0e916250ade59081b9162626844bb93e5160e2c7c21b808f056e2bfc2208b0f0142071c24e840a856f268459081b9160e023c4bb8b1f027a0d5c9f2952f0e262c4c1a597a70ca2153c4cc90b5078203a45879033056e24021a5cb21037225dc58f812113422c1c047952f09da008457681430e160b74af940ffa38a0952010d4e10e4226840d5831d06820ccc5948ad9034a050c4a28acd05c603fca95953309da0394010400bae5e02ec0054345802600740ee892282f3335c0bc8d9e866f510459f825313ad0cd600c830780be104a181c08102450bf602f8732800f017c00342d5860e489a167c9c71666095c5d442cb8ade2dca0a0ccc502810a6625590dc850b1bdc445411da186047206fc1ab011e037a108c77f1115068e896929526960f8499b41738252015c096c129010a0d12095c05f025504a6094855b1492140458b4129825204b427e8b1082b70b8c1b4412d949604a6276952e824f097c521403780be06c430f8036821307ac084406780be55a201bc05f03620214165831d180e00dc09388230f5a04a41a98bb3025a305422184ed0a16307c3198066825b4a24b1282652aaa2e2a094c03700be144c0428c1d024e206443582cb063a13b43948c1f2a121a2c19a4127810a0a640428037180e017c0d88633025213b409683531766049c60a806780ce056c4b9808517ee0d4c6038633006e0b2c18e805f036230448fc8bb3171636b4133970320be1e6c03886b482b7021402f821117160b5407c8aea80cf02145fb835300be06c401283c502b60a141c091f9294e09dc481827901b6008c2a985590a96019c1ed8d2307f1049e43c812718221174bd3415b80be02141a98bb3006e301c1088b8b04ce0e040bd80db121104b604280370596017c0d88c1d06720b3c5d9412985fa00de0428c0705960c7402f81b100ae307c319803702e6110c094812d182a31dc1d58bb302b6068c1758c1d0a4a21cc3d7812708ba12320adcc1f05a218fc1758303171500de0428057059606c40ad83370c7e254c17582f315d600dc7994303982a2da41814337810a015c60f82cb066e0bcc1738c1d1716251419a433780be4ddc0428c0700ae307c319805f17160bd41a98bb304ce0e040bd80db0e69068e5c5970703450cd619c8bb28623017c55a430b8362017cab74303af4e136c60842fd80be144a172c05f022d0b3e4a2950f17150b2e02f8cfa8533015c60f4261841207f47c7422d828621bc3334131a52e04c20b4c05f14e5055e1ea83b082a7015c31f415180b6180a098cf4f213e405a077c0250fcd03b619f807d8b22017e02f8d19004a03b407781311286066c03e81b100be0cfcae88947053202140b592d3001a284c22b91ab02a24f341db8afc82a318fc5e2834b27f904c60a8805f067e133c1b0407d80be4b1468c405f80be01f4962829901da03bc0d88231046e054c09892b280bf01f496280ed01de017c01289430de6040a02fc05f046d01f603e8103845e05a4118407d81da03bc0d8807d02a2055203ec8a700fa03bc0d8815702d208b4165838f0a923ccc1308229021a0a6404281b1129a03fc080867d02050b2e453815702d255e4116c07d08bd055e03e8e23114e021411b8cf300ae15248f4812317ba0cda098c155129a03fc37f41039d9e2b3c045407d825a03bc0d880ed257e043414c835302620bd419c822d020601f4a8e8057010a055a116c02501da03bc09692bf099e250c19c92c50de608b20abc63f02ae3b3c4e58eb514c646dc3538ccb090a183a0abc63f23d62f140ab407d9c4201f4431413181de4afc19c82e302620c420abd237202650744b592688263055c09842c7858e49da160cf3310dd0a6616080ed046e0a6410742c987725a9c1ed42c1804a03b4077821500be250c0b4820f0de608c20a8c15302a208da15fc70f07290ad60098780838f10ec0e340ad885a02b214ac6550731081e08a8d3c830f01040c341f18aee5b720f6c6f5205d077e9be84b8838f13dc38f41c383e20ad20d9c1c70b6d) (ReplayFast.packedGroup 6 0x32cc5cd80f704be26fc09e826501aa588c45b821d063209141b281cd2dea5a042ec413d937e0d645cd8cb3027a05164c180570316119a09ed3ef06b20e6c65981ad2dea1ed43cb80e7139e10841be89f5029227f2073c32b035a039c43340f786b22e6c1cd80e5196627e45cc81af01ee04f406e974103461ed413389450f2e317c154805701ce0d9207bc9f9003232cc06c80d52c4629fc45b8e92816b00641ac89f9138a32cc05a80d5116e24bc37a80f72c460374749832b06c903de1748a88816b0d644e28cb3016a075444b40b586b227e4659813d01ba068c5cc8267016a047c07b413d863a0c7c1898bc2816b0d644e282f317320b4c94280b501ef017c53f40b586b227e406e81a317320b4c07281af138a04f41a3838f189a5c0c1a687a1016a0512073c267023e0cac1698359138a07ac659823907364fbc32497412e261ed43d883150f3a1e9407b82b302fa2d4a06cc26504be1ee45cc93ef06b20e6c659802502f60cacb7a80dd0f6a068c13c82770f3a047cb8185530ab2152c00f80d9075231341d684be81bb0d644e2825f035e32cc10e890501ce0d9406e8a2517320aac6298139084224a40bd826518be0b4c383835b0f6a1e74b0c851b18990aae1ac80e706ca097c0d78cb302420aac189833b18be1c1c3448eef25b50aae1ac80e706ca048412f89c51966087406e8a251732581461d80a1120a06bc13282d304a70d340e1c54f1899039e12f8cb32c0a30ec19c83191c26089c34e83df18a6048c22a83952cf503769f78359073632cc10e8905138a097c16e96f50f6a1ecc3ce884b01ce581c5cc81c318be238434a833b0dce0df406e86c883870b74317889518a610841328dcf2c323132073d3ef06b20e6c16e96f50f6a217c3ce8797027a271412f82531966108c62f91c50c5e02241e48c530842099415682ab01ce0b9c5cc86491c2a17645dc80f703850fe617182e713890ea6b1794eb039a085cb7c85d880c30bcc03041a39756097c5e1406180ae119410a8477131e108c52e812300c229cc71982e704ee0fe423c81a314560ea4a75822b05150ea60d18a2b2cea015c539846d04561b1418196fd26a9068eb3a80570e260f4429783a92db657e4a5d81a288f3015c22a845b29d60f44115889f109d0fe602b846508ee263c1fc845508b60f444d6884e87f3015c719846508ee263c21182e704ee015c53993e505ab28ac6dc406188ca085423b898f07360b9c96d806107f24f94515863105a90fe602b845508b602bc4d683f926ba48a2030c23702461b143df86c1140e0fd4030841b08b6282c4ba447788ca263cb82860300a611dc99d845288ef11944c7970500a63164a4e96690bc2222c5cd8be913ee2e5c5118c5b065a06bc1ad821d08ee1ed41239267189511deac7821d03360684482958c88e74fc42f84465ab321192236c45b14e60a2a233c9bf13f6273c4a289fc88cb562cad58c7d034a119462b89f704ae2d62232c7150666585c511446388c611948af849f2771119624384850789118e8b093bf09264eda214d21323ed074e21b81d2836b10a40da91fe88c300c4257445f8676364a223d7231849110e91d9053080a4802216d05704064372212c2612cad104e14f95e083db1f442128864837f158ca398e02820b338c01040ad885a3e140df8105015a55e4080804700be0e64078949f2912034c6bc8667088e133a056c04700be104c082866101e2034c221955903da117c33384cf084e02b222fc63f08571b0437c41edaab2017ca4f91d10856133c0f6444387762cb2082c04708860e6402f810f01e2527c4ad845f05e60414a0883bb15f9117e02f810f12b6050c1768603286a111e11e8a73046104162c78105298e49c2221c3872af219f21c3c215028506fe7c2842d088606fc930845f24c506fe22395791fea160c0df839908c219941c3921d244a0dc4242860d12da5b0441d88350c6a17040914387888e118433283870c06083cb97802088c3111cabc940308bf180c2fa820f00411176023853a888f55e4a00922305220cd49634443885a110cabc93f6888710b421e8629195d10f6023830688670064686442d8c0617dc221938b0866426c21e91fb03d608e43dd876f0f1e10b41314433886608ac99691fb088608749c585f7087a07ac9c6856304723f8c0198d750f1a1db4a2f859d06b207ac29f905d1c0510ce2198443077a2412221c44327b610ca221c433261e3ccc2fb8020887b00841048fe2886747ec9b8938d0ade3f8c01981fb1a7d10b605d8fe288532d6c876849f240d0cde85185f521490a9619b8b37054a0cdc5da436594fe260c12f8a6485370d948f2428385360a0c8934421843a2cea20ec5bd16b6134220cc325046d102e7da88a887230e4487644099ec60a3c7d444038246447428081788103284ca5d808087f3043c1f0c0190b290f562e782b788ae0ada1e9d4a725550f460dc835686c70d8c50e43b7887e048a1d7d45f0f050dde1bb81a5028d0dde666814706ee333c1d795ed17a62514663815b17450ebe0138021143e093c2c44377a9f6051e2578027804e3024ad58cc6804f009c2c48253143d009e01383af2d0a0eda013ccc7004e33341e987b50f3a051c65e94452f262e8a013c2f306b2287c013870f2dc619f473285e50c72245c9884027828e32f41e88a9d199e)) (q (ReplayFast.packedGroup 6 0x34cbc783bb289a04942bb86730cea1654a4f819b02ae0e842378953016224a48d18239009a4ab443797170656272a092c0e705e60364aaa80eb01fe0eeca26839900be0bc4069978f06f6525c81080f7024a44dc2788f750fad04963eb8dc9139503fe07380d301d6496c09286cd0732017c179978f292e08dc1b680fe824b039c17880eb00be034c92d949720420e6489b82f32f1e03fe57e8883147503ae01680d32f1e116c07382f305e2095407f80eb005a039c17982f101b255540698025061a074c1188db9043a15dc0f19155068d03fe01680e705e60bc406c9555008a095418681d32b6636e2075c02d01ce0bcc17880d92aaa034cbc7845b01d60c3412a40eb83a60a2a026cf8502e20132030d1c500c2078ca9c406181d64712016c0ef2ade561401680e705e60364aaa83bb289a01848e8824a805b03bc07382f305e2036433083b3022603ec07f8f23005903963fa80e4823f2184188402d84aa24646cb90451b4643bc0168adc81ff039c17983b305e20094003825501fe02cc8e240ff83c602cc11b40e7822e0b94732895a81b310f4069958523f2036408b82f305e205ec24684ae81b347e48da40d381a60cd4ac2811f24de034c175802501b23c648da85590a9611d464d851881b303fc08f801701b249bc069833505e200940dc845701ce3c8c09280e50fea117c8e040e781ce24846954125a4de0bc400b82f302e903fe08f926f01a60bac178827704f2240c704847501fd047e93780d3066a0bac0d883532b0a240a06cd26f05d6034c06c835301b50366069926f05d6036423a827904f638ccbb140d9a822036428a40ffa382106206cd26f05d6034c00b82f305e209d43fa80fe802f036400b94570e2e3c0a06cc0d324de0bacb9688fb06f1034e012926f01b2039cb3c80d281cf19cc33a8577040217942f189530abd034e08f80e7071a49bc17982f105d6525c06981250372115c20886610279049693782f305e20baca4b80e701a6198408f838d024a115c208813c828b15cc165413d9b2e368c8228ff50f0e51ac41b90ef10a1049693782f305e20baca4b80e701a653bc08f838d0cc2021438c87f513fe365c6d19045285644d456e411fa4de0bcc17882eb292e039c06980d901ca06e438c958529de27fc21740e5ab0a10c2069c2d109da0094072804700be043c0868b2d2afa0e64078949f0b2a0ecc2a385490046034c0f3811f08920fb416490cf0a2e3ccc01081250e1a097c211897b0642264a092cae31486265457481c715c1047e22b88bf09e5039e1bd80e71b7203de056828c81cf039ca08926f05d60bcc07b87d70776513489a40f781ce504493782f305d60eeca2682c124de039c1dd804700be03c406983992822043c2ca842709e5039e596941105a9036679185771c1649bc06c86ef0dce55f43df9457000e53bc00a80e71a16146428b84eb2eaa1e62073c4750d8a546c01497210469036637786f524de00942ef85dd0bb603641bc96d9126e342ca2b8915002a1e6206ec05f021e02c206cc5df06c249ba05acc990462088c6ee406185e607d2028c05106a20182039c05108ee263c117821d042e178452e888b223e29aa030c06100a21bac4c7406180a211dc5f48afd04b227da028c051016a2fa406e80b501b22e6c0308051011621b4b8d406180e602d406e839b0e12014406c8b8513b227144c7806117de2f044a28bab043a581417d823106ca2a0404483c917ce10840bd893d0ab211a206ec0b5138a085405a82f31389036605a89c5255e263a05ac465016a03640ad8afc81b3069423280b500e6265c12b8ab72bda53ec5eb40b580e606945a1825d016a57b4a7d8466816b0fe4039825d06d227da039c05117d6119457f81a5168657b45e18073016a317c06c836918ad036662e894505c62e6205ac341045d01ce0288beb00e653ec62f407393f201445f5846515fe2d0caf68bc3042e03b453f8301024501461ac89c51966014405a80dd01b208744828a25137e01cc09e89fd065a5a243da87b70f3a1d7c1a9854f06ca4b6c4f9963b2c3227d4132842081b302d406e89f900a20d644e28cb3139e0c7c06c8905144a26fc03997450f6a1e74b81854f13e5036605a89cf06b2085c07b89bf00e6036406ec1ad13ee02144c140d986b2099c18f80b513f2039cba289fd0f62015c3d28b5306c902d60288359138a32cc0d7825f016a03640d180dd042e5a141ac89c51732039c0928c5e81cf099c169831f231e5a2206ec35901b2068c12f81af00a22714659890529d6289461d8b9901420b4c06e8a7f00ae317cb4181c281bb2e64133811f04a5036612f805106b22714659821d01ba28940a2405186b232cc4e292af01ce097c0d7835907360b744e281eb196608e45cc814903460c7c13389452e82317c3da87b100ae01843ce87a506ca477cb818b5301b2014410b8905250d0526073825f196603740a2c13d065a317a073c359073632cc07b80e7027a27f44fc82fb06ca02fe05f8122827b24a419d8695031e066c18995b9236a1b22073c35901ee039c4e28467024b018408b40f786b2271465981d507f20e2a073c01901ca0d644e28cb3173603dc09e825f0d061bbc4df892f01aa05141ac839b0c92097c9f78cb306925bd43da87b10f2e049407385d3139e58144f7413da7de0d641cd801901ca) (q (ReplayFast.packedGroup 6 0x146428b84eb07a254620a0c6c709d2050423e836b091a051c2fa923b232a0a9ca1141359c1619da094c02d05e602cc53994351c1604a488e81790c5e0f140749636825304a401680a5290e1af43618961041d04a670580b3286a00b40c2806b0fea29cc11581292a5e5d5a094c12303d64474201836b1fea0d1c31782f7078a508c91e928124fa086ca6c959e821318bc6a540b3805a05443f98005030a01dc016949d045601d4a788e33290e083c1a38135072e5b1a030c735294e1072018c29f283100b6016822b00620144539820d00c236a408480b30771042679984250246521c3fa8185053e01d410481fd02120ae41498f78816700b4018805114e608340308f33298a43ba030ce0b27e63fa4197849d2db60694257402d80a200b409480b300c104a6036860280c300b4091803114e608ac010806106821af419d86c304aa11bca7588a313364e4419182f502525224a538db880c300840168a731c66521c0cc835d06be0ccc03094a70c4609dca4482bb158e4bc20ccc12314e608ac78f82550b861de4a629312816701440188a7304561b1470583bd065e02cc12a94eb08ae14b4295895313a102ce01886c50d6d00b6059802c807b0eec225844f007a0ee2016c3bb006229cc1dc802d068204a40698322805b0ee41dd803114e60664b6c844904160c8c296802c841729cc719835d06be2b1c03082bb10fd06660c2807700ea1fd401e8515273210d2094c22b000a0d0495a403d830a01dc3fa827d08ad00c6539822b024604a411180310fea061403a8a3b06d63fd4105802102a253c40a181990cca0f1480c923d007a3e4c1f1926d261e4f12105c5f5041648ec15391948063088c0948a73045628ec018823518e62c4211ac99d26ea12ba111c129147629cc7058b5f044648ec91c80510bea0cbc0104223830e072c3b987c5044608d48c993a11caa504a11ac23500420cbc02842358bea4b5c6368e552329088e8068fe722a23db2094c1230252109420083ef1fd21fd414f820903fa3e0a105d4232486407c0fd812880c34e540104025804a01820fac02523ad078e01281e2833b00940ce401b804a006a043c025010d079e01282be83a7009467741c7804a242a0e1c025126d04de0128136835b009449341a3804a150a0c6c02509f105f601288f6820f0094083402b804a00aa0b5c5f307110566a8f8b4a826737b4141829a80833f74008856302b23f340998f41008217d47be81fd0f761dbc3b694a928be2c647e8838d1b663f3a0acc159026700447be8fdd03fa05f47ec812302663f3479483eb0ee63f443e28d811b564362099c17d1fb23df41928e0b02d604ca0becfdd002217d47be81fd008205f47e6812307de3f441c680eb08e63f3a0bec6ab1fb905667a08a031fb901060208f7c826705642f84041808204cc11b8079030a017c2f88e0b02b30a9c7ef41339fba3f3400887511fa501060088fd31f4204cc7e680411fba17cc2d683f7158904ce7ee8fa11fa616b409981591aa605f20c5c28f0be105f600885690be6172442487752b3e55e42f84159802215a47d085ad1fa617cc09985c91086517c7ef8dc31aa6082a099cfa10b5a00442b481bd1fa60fec1ff83e51fb23d047e8877d1c163f547ef8fd706e21834332829d1f7a04cc4e58bff1f2904ce7ef813305720a447d341339fbe3f4c0088fdd1f42354c09983fb07ca3f647e8807b054e52942f841338b5a17cc2b485c91ae221043fb8fce820b4c9c148928c800b0014388956d00ae083ca43949d202a4c32002c7112ada015ca43810503160012082d6d90265001602b817d083200140be87110266252c38d84ed1c160abc02280570fea521c719942f022e048c301806d020a027403b83752ada009435e8e9d2cd2056489083d30a9624ac56b418ba93a0dfa0bec32f0265057e1a881c88267180c3ad80050a5a2e9c02d8057290e057cad38e330e2255b4a4e815902665a5c191415f8eb60094499805282b70b6c16e8142800b0014796888a800b056c10a800482b7001438882850d76015ca43956d041e0b9c9864005850a015ca43815b068205f40af8005031905f602b948702b604cc02294570509056e38882850d7655b40ac400580b600144719020820b016c002903c812b15a42b191f4807f10b47a94011a6d200fc0be8fdb007e02249b480112af24dac2b581230fba013c8f980bb0fa900469b4818b012a17c47ed803f020a0e3499e877d26ae4d7c0088122812b00fc04a9368807f42440d1815b007e42420d1d36903170a7c0914095812a4d920beca03266900fe99a803f020b4da47ed810503d647cc2b7803303961dcc3a183cb269d041630181051aa647ca0b8c0af022d056e03e87f4807f048c9b4840126ca0a7c03d94a50be200fc2b688af26ae12441c187c70eea3f6c6ba91f282af17bc1d192008293114c301413d8aee081a092d04d1e9243040fd8125209a0dec7da86850b36126c24e90b107ea42fc8648ed7206104960569031024a4324153904c824b413411b909b0aee02b481883a7051e4192056d09b2af24324056908b0546413207fc3b900a103ae03d82fc81cf0ed402840d98936132a057d579009a043c33e404d81a65e3c07380eb008e013422b805f05e20bcc2ca80af04a9013607f80e701d60e64bd3805f008e0bcc17880d92aaa) (ReplayFast.packedGroup 6 0x1a608180a908c1018600d81a5002e0ce40ba400780a2005c003801a80534174193832d008609744e6401b834a009400d809500c24714339847503c618e401482330e5e080410f82210589018604a8231034a01848c480ae80c302bc00b8025034a01a419d8061095d02be11b8095834a005c0bb801b0132069400b8089045d023669884ae80d30064aba801b004a03fc03482eb289901a600b81a5003601a40bb8673004a03fc00c81c1038e0234a4f91d0811b091c10e810b011101a601280ff034a005c791809500d211ac387808d048d02567919497004a03fc0d280172c5e53aca26821d1d7e0162034c677292e3c8c3288068811b087402c402580360bac012403b88722772012c03b0036005c0d280af009a034c0d881b9004a04a479380e4804b009411b403b834a005c057944d2c5e005c01d83b308a900ee00b8f33004245f402681b1007603a4257405992fe0d1c044401ba9f20234a7582212c5e19f40f380590dca033c0d2834500360252067c08d2c5e005ca2680e700a1016632c8013003e016408b806701e102360d2867d243653e40468719010a2434763822103ce0252046ce65002e033c22c921b04960234073c117015e0ee2046d559289a017408b86510119033e90d8017019e045c73280af1ab2092a067c01702e2039a044d11f011102c613b8279003e200a04ac44d2389019648182410da5016e02d89e104b628a202dc25904ba304a01dc12712f5005e38b86011e461c5c30085df2e0a005c00c805f0162043c33f4017802e515cb8287170c023b0401d80950bbe06940328f15022606e457540178e2e1804b8280150bb63b040e1803b273e0254301805b01e65c744ce89eb148603a427f8049002e40d201dc0cf1d825c1401d40cf85d6076a04ac6032e0a0d64028844f0391022612a821d0086087c01080110bf617d42fc804104aa08e411b809523ea02246ba876b0ee6514c3e28d3324ae033c1bd83250246015c0b98f1f0d16103a067d1f5266e39640b99367294a06542f89133019e0a3c0ae92eb1f464a6205ec0bd1a3e1fe4222408d80322464011808c82a7080c67e95cd037d00369b6800d0771051e11e8916813b06bc4c5409b8726061c1c840819eda38f48b1407380e61a54002809900ae0c94a438e33084608bc04e820f01020c5c560819b028e258435f871301360f520a3c20f08463cb4b80893f291102760398099000a051c0ba40738132015ca438e332d9601cc0a3809d0ee208bcae4972104521cbc2a882f503ca174204ec09900ae01cca4382e70139051e04c95ba813b1dc41178f05041d01ce04c95bb013a015c539812d00e60bd42a786390c6e5614a268f9c825b0264192407385e6015c1e8809d01320d5c039818f2bbe03fc6ab865f025901ce02b83d1000a0264107822f047e08041ea960f00e505061449116825b13cc73180b3877a014204ec0571c665b2c32e8a73000a02641e8809d1456583c509409d87a2174432e8005064a08bc11f820107aa583c22d828a813751bc21a839f08b50266013805f02c6187a041c09d004e05bc02f816301660954115809b013253ac09681411be6284c026808282830954a7583d729bd04d683889e5183504b6059809d004e095411594eb00ae048c0b7805f010a284c22b81351a863e14096413582a6009a059c02700ae02cc1798085137502ce17980b282530eec02840838606039c04185b5033a3612059c02700ae18fc0594109854a4474a1a8945137902ce013833902c602cc1738243041d02ce013822b013a048c02b816f00be058c3bc80b329e604a422b40b39b7214d4675963f07f6042204ec33f004d020687892cc80d719842d0402780d60d04002822b14e600b4013805101020b9c1df820e810353ac10781d9077a115c38981b913a101ae0358075804e00b40a08075290e04d203ac027005a29cc115834700ea2cec80780810c0613c409185ef16be07acba3805100da112ca6180768103083c0918e3305ce02cc04040758a320d1c1828027024600b41158e33290e01d410796c705720e5ca75808080eb0d1c1828e3303c2050403a8027024600b40f58a73045617bc10792b91ac25b1c070855911ce1a1c3d484f102ae0dac04e8fe0828300b4539822b05ce0d1c0a0949d2cd2051c0bd94f4828f53bc18d41419c6608ac01683d10a320d1c173802702460204094d4eb2ead0206509845701020c0c2ac83ab298502769f882a7278901de78d8fe12b3e4fc43b79373275e23ac9e14075825201dc199809d00f601d4013802d0456521c17383d10202083c0ef8d7901c253c4a75900f056d04a603b8333013a01d4013802d0456521c0948135841e0b5c028412985ce083c95c83bf01ce53c46b640b3a9d60efa03bc34700d70bb40164027805a0bb40168185025208e4059806b0fea048c0f58a73045650c4705856100ee065c1e281350bea009c0a090f7237a43943328219075e16820a0c141221a3d6c1f283e3221e149c88541418b5a210431985c6826b3dc487e91732226161467e40779c161fd40918077053e2b4c153942480ef38cc539802d030a02cc094864503a2382ca18854b0dea04d40e081d500ee0cecb639393004e03a452c8a61155e099c318838080ef38cc539802d02461fd40c28077016604a432281d10dde382ca18854b0282)))) (q (q (ReplayFast.packedGroup 6 0x32d2026c02f0dd601340a4403f807e180c1d98050807f00bcb8287252ec200a40f585ef255e083c11b8231047a471402f831103625b6c4ac8ff509a250ac6d190452d4a00fa026c06100a100be0178031a7b603fa017d01500a200bc3bf888b0fe6018402982370462173c01884ed06220d1caa584f08063014405a86030766018411885cf046e00bc3bf888b0fe6014c0148031009a1994bae404d8c7e085401481eb0bde3fd401f801901b900fea158da3208a58441f18f2e80630854028802f0c06048c1d987c92db600c4268402f8eaa00ba01bc03714a500a610a82f3005100be76097052cf23c8c10785771dc500a602880610052456c01f812300520a64301805107660844b6c81eb02060a7cb0193e9278e00bc05d804f00de018c39f87491a120242014c60300a200fc1d98029042900fe091821503d601349d380ad013200fc9f483e906d608bc03c923f294a37847da40ad82460144030915b08250136091805100c20a7c2e78231007f014403085cf0fe6084410a8099298652ec075801123760a1c43d8dbf09aa44c2014c09900520ee201cc1f900723efc92f808b1f8e3f2c33e8665070d00e67e480391f8a3dec01f81f911e500fe01c803f1f8900e601c81171b0215d47e0403986f600e201fc495011500e683e8122801f05a401f800f00723bdc5af8ea8807f00e4007808500a25b640dc804d007e0ffc1f99579006205a4abe829f0ac202b4064866501b2080c1cc833501ad036677d83b32411035e1f994d3011e2a7c2428291256d03269d983b31c9102b607a829e807f55e40078039010a014401881692afa158401f80ad1d5248fa056c37b005e0984b528335015a47241d983e701ed02b69068291256100fe0239579005e50949f6924306de0f9c03781bd040639241d993cb009e0324b51400f80720144018800f015a01440b4957921c20a6482b803f00665a9485683b305464814bc0845d212502b60b4800f00a2429401c8031082602b41b986651d42580406c40ad80a205a400783b91dee42642248877037203c406796db0c7e0f1c776897707625a3ca449449051241ba007c03900a200c40b481b9001e02b41b98ef7141a035c06783eb0c7e25dcb47859b2165035e0288169001e00c401c80ad06e600d477b80cf082618fc351833702a502b620983b9213221dc2958665015a132c40b877519fa3bda056c4130cca18a443b81ed093624047918ef7141a050c173817b23e1003e0dc80512db20134abc837b006205a414f800f076602b4abe816b07ca152c1bb90bd090a19948598a1708825472007c29f00a200e4018957902d2003c8579049066a0a44831400f8ac6003c71e9058801f003c1cc833520ce0a44827403980a200c40b48f432af200e47aa8f471ea60f9409283b31e8a580c00783991e9500e60dc805102d23d0cabc803101ae407c80083e72c06401c7c78665076600e47f9858104c2472a06bc16502d23d0c023957907e60ffc7fe90031fee55f41d996030a8e152c7f78f830cca003c2c08039254a472c7fc8f9703d6035ca8e8ee71102164a018c16911821e8c1d980311ff640447a6403182d22304abc8031066a4342018c03102224ef49f0923482230fcc9d693e116f5040e14f829906d60fc49f440ab8e8e22fc26f81a8814f06e4732808507c102962208139037202149ae8593014a029c0558433084103ce38c86612db25d540fb809481e306e409f80ee80a7134c02940e58132045a067cef1000d02be5ae80a9863e0cac52f40a583260fb204ec08507a102560038aee811b029400b40838652148a02ac1d700a901961188065016901ee179800680b3015caae811701f60064078401b8a6e027416640158ee210ca005c01700360874005808300f6006c005822b002e087400a8069011a588c1718058811b005c00d821d14a201ec010800b045644cc2fa801080f7006c00b821d001601ec041ce332d9501ee00d8017043a002c11585e1002a001c0348e9d057258d4a3e84332b0901a614b827f004b006415a8d0c8017005c012800b0c9a4712005c021133e0edc4cf800b004b267c00d8025002e087402c802114a20054034807b0106151408881b712b1020e00b801b043a0d741af806505723b0a03dc0170032343406a962302fa077417182c680d3004402085f50176424a012c0172ec2471200dc231002e006ca7881a1032653ac563832f0291006e00a80070c7e005ca758231045e020c3998b40802b005c00e80a70382087c0e282c30036005c053821f29e253ac00a801d004624640e088ed045e01ec47c82b68037005c053821f29e253ac00e81c100464d04003822f08ae04f41164017804a005c12a94e121760954a7d89a501da006c00b8251049e2634198911e805301143b8817d00ce0c9200dc0290036057c014c029002e0954a709329136900a655e801729c2006c12a4017802e00961a88024802f005c12a834106662694014800713720954034825113ae25144e482e306d228ca034c9a9128a269c1718369136900a600389b904ba093c59f8945166a095417183692651005e00b83510051018622586028053005c012c1c900375b640284017800e09541a0814b05c609541b490ba800f005c653801b00be006c00b8025034a001c02b8f1f00c200a4046846102ce01a410f8181214d) (ReplayFast.packedGroup 6 0x2ac2037c06f002d01d6067963c80df01bc1078d2101fd01be10a801680b70cd402d81150c36045c0378075040e2aa4799839d0226019c0dc800a80eb001c037c05b022a03e431f405b81ca01bc08b805b01fe07aca628f3280b7016c7da406f822e046c0378d750ee61d0c0fd807501c21cd40a88001066d01d603781f324ba0a9c881406f9ec60a9c7f64069819e07c2031c2a713b5016e0b6804b07b101661708e3a807700ec1509128807705042f84037abda00aa016c03b036e005c0d28a0506ce4ba40a5402b802e00acad58059005a2d34091802b001a055c5a7805b006e140463c405b80b200ac0068b4f0246016c4d588730ebe018c01b402d805a00aa031c08f0a020cc40a6405b8b1201640748036805701645a4806f00550166031805906b2016c0068069027602fc09f4069819e50cc02c4063810a018c02b8b7c80c7017c0d88085019e005c3518d5d06962cca016c01705e600b202dc3590221016602c8069001a029a02cc01700b201e4173976b014d016600b82b100a2016405b82d90d46029c04280912baa1ecc42587b50f3a005c02882b10c5e021c44a8063014a5e4c075405985e6039cb4e82128057005c02c95ab01da00ac5be89b5014e016c52a406dacb22d4a02dc0df16c101664d480ad00b2097c59b4059967a00eead5801680571c54ac58016803b096412f802080270a3c7d9400f801e04d4069400f80a2048c0428007001e0034069801d0026034c04a813d04ba165c4ee875713c5004e0098a6701ba036403680f10186035c04781ab0e06028413481210782207440f882310be1d3c3f187e90ec2031c20684152cee081410486dd0d4e19ba00ec449001a003c1e7401380760562007c059037204040078013003a03bc1d2829500b659c476881d2801f034c02c886d001e027408081b926ba016c73584d508e200ac02381392072080c098402b826e164c03f802a801f01640dc94bd00b2003c081809d0372110400680d300ea39ac26a84e12f0259c42c983b300fe434c81c813107b619941018287248501d602c810100b5003ebd3978f10da4d7426a800e80b3016404a405b9036003caae405980ea003402c403b887e00ea02cc0d3181e016c09385c300b101d6006806d010a036428080dd011e06ac03b80d302a203cc0818703098218b404180c9002e383c31f82df21aa01d404540d395d60214575800d15e2008404a8ae101a6170c00686610c5e5a4a069c02115d600345788ae10b864a4c04a866115ca18b42608ae7013a18fc87040b9867a0412043c0b700d202b44a2807880df0ccc63e801680b3198431984c12d250036a978059001a4f942838051089201bc007812280df02e477984ce80c338dc35788c125364272006d3e52a5e141c00680610f2614b4089808700de181c1e18117013208c2043c00d2a5e4f9408b8099285614b4089956f0a0e5614346871300c2067c3c986c508921a5c04380d3023a057c1a0832282bf118c0f584d1208a073c6cb411da7ca54bc2968113001a01843c984490d2e045c04c942b2ade141cac2868d0e26067c36294fb024e07ac0b14087a7ca54bc2968113001a01843c9844903dd01869f2952f00c2003436285070a5a057c1a081172b0a55bc08994ef0132021c34680fb0092055439a811c82bf54bc069815f0119058e26890451b46365cb5293e1078a241c917415f801a54bc08b809901a60d0419188ed041d00362868419019e4f94a97852d2b0a53bc1aa800d0aa60f1c8c188de801b4f94a97852d2ade53bc00680508273110c203947e820730740818bb701ae27a45fd808514e2037c4508c24820704e434f80d71d1a30942238095020658e42108e1302be13a49dd81d504e1057e5fd89e914e2023cb6d8c0b0c6603a48708c3103fd057612482250dea564a0acc0f108760372044c1c1043e0712001c0030111016e001805a8213000c08440e78006039a0abc00302b1054600183768043000c010414b80060b3a021c003008505260018362827f000c0bc413d80063c7a09ac003026904ee001911c8253000c4d94127800612ba04ac0030129047600196368223000cbab4103800650d207bc0030e4503d600189d681e3000c60040eb80062dd206ec00313cd03660018a6e81af000c61040c980062ed2061c003182d02de0018b7e816b000c51c40b180062722056c003167d029e0018b788123000c52b407980062cd203bc003182501be001845480db000c611406980062e02031c00316ed0186001841b00c25e32029c1692af2014a030c50708ad014e02f810f0376006402880cf0b2a08dcb6d95f91c520932027d763007d01369e68184807f0ae4058403d87724bc43d540358006115a017c00302f258dc17f943480530a241c040038006001c1a88003005e005c014813a805f00a40018d19025500b60538116805300a4001835102a204ac028832f008a00b42564029822e017c228400580d20a02001c21500a2000c0b48099000a180c01481eb0bde0184227806d005e0474192803d045e2d7c09185cf00ed00be001809900f9000e10a82d1007e00d45af802f2ada1c0439286eb0472180c21b802903d617bc11b8231043a0c74091804d00c2173c7a18ef707c6330c0c8876f0eda1e3ca2f82630b42167405b80c32e8215fc2be87b70f621fac20b8bd10006)) (q (ReplayFast.packedGroup 6 0x7a015c00f046e0074015404f94d22e246058baf04ce01b48ef402b8766083c065823100560524215802fa85601a44db80030ef2365c82286131b4500ae0268062803b083c00681b90892007404c8325013a296a00ec2e7041e08dc1188063068e1bcc18484cf009e2e44017400f8056003c00e8135133d00ae0158169064500ae006801700c5007e00f802a80e30bbc015402d847200b2037c089005500be11c802e802f08e400b406b84720422000c001036901a6000842880c74714015406182aa00aa02ec001234d016e8e8802a80b300043ac40558002386a027c2390bad013611c81108097000482540498002478a023c23d0055011600091e48083000479d403d8002490a01dc21d005500d60009200806700049204031800247d2012c00121f1008e0ad800e802b00341dc80350d7e1ae4a438073083e179401e401380060ffc3bc400391de000600980010006017c7328023290e0064256822b002a005a011c023046d000e000801303f2008400180248047008c0008013022e08c4abc805107720ef4b4d80072db6281a011c001002607e40108003009e17d405c40158002000c0ae40138246000401181730042001c001801500a6004cb6d8fea802b048c000802302e6001c0a18021002e000c0188169021e043402f8237046208741108015259e0b8c51f920f087e023c092920520d602ac15e40318002008c01080032729008e00181fb03fa008c029916e80531de46cb85f31b71009602c85f50265008e0fd81fd0049004e01880290bea004a00ac00f068e0074006899e800b08e41df4001842a00040028013800628b400880530029001604c8023000a014c00081eb023639ec0e587730f8a000c019916f0076004c3428ea1080a437a009c00325420a449d440058046026400081eb00062b0c009804b0009008e04c82ed004500ee001921880470004011805300660e64023820f003e0bcc9ed968b025100ce0018dd68047026400080130ade009400280bb19ee1f740914013800654f2002c0032141000617681eb0002001411b81690006226c01d8023013600c479480290eda17d4a2f81530b421a8c330863e800b00140b48001000600140f580310052226c0348045041e08bc0098f8b29de038a018c289031500a600192990542449a009c02319fa1db4a2f80030066226c2bb85f50b42054c33086a3011a18f414385e519e6510c1924005846e000604c80050002006407f820f003e4f6a002c09903d6000404d8cc30ee61f14002804d0052004c1c2804b093a3ce2002c20f000207ac07f858f00ba0144059804900aa08c40188221047a087c7c58005051e01047578167031a25c413640418092000c503946107ba041c0c14005847a15a404d8cc30ee61f1400180ff00ba02cc024876d28be1d2c02a806f000a3abc0d68167034606344b8812300c2102a002c05b1caa434c3cf4001813200141cc804700a6083c2b481eb00060004148804104de175480f900b0f7617d4066876b0ede1db4118801f0f2252a4a2f8b192006388c17b827305625a746d98f80808300142b48001052238f41cc804700a6083c00f82f327b65a2c09493be800300140298041008e083c00f80008083000c1c0826f26863ee49c78680803f08c411e8f8b021e0342000c00119f9001604c81eb00aa15dc1078231000a076411f821d028e06cc30a96db0622042a002c1eb2856330c3b6945f0ede52a43b58791042e0154034820f0ad20014147806300523ce402085f5163218440668f671c460bdc13982b12d3a36cc00f406383d650ac661876d28be01542b48e3d27b6459c03185f500d65b6a031c5691c7a40b48b380810bea37bc2038062800b00ac1a781eb2856330c3b794a90ee61d2c10781cd000601c401480131e7a4e3c6fd80051d4a169c2d4823b0cd6198c097407183d650ac66180018ee61d0c0f5800327b64f84000906280df000c89390250bea37bc03880638a7e14a202ac09900a9016e0018bdb034e445c04b929e80ab50ac661876f2952000c0318779078a17d4148902500e20f3431785ca809f000c19e8e80809b000c204404180063da41478fb08053000cadb40258006053a009c00300263daa011c00300820a841448f5c803f000c7b2828f1f55005600182a30051000e00a801f000607e41b4896719d2002a001c015003e000c0118045002e57b401f81c105c606dcb1190a680470cd411b801f06ba0d7c199854500c9007e00f80030aee01d200fc003003e0114011830700a9008e001801f008a02641838116803f005400f801704625d8c10f8117004a588a00fc335002a003c003801d009e0c8c799899e802b01bc10a820f00b6005402a8d61003e008c00182b91b5a08bc177830f2e0207a4397804d172101560a28076802b08bc00a810f00a901de0018343008200442f8826b054e4f8402883fd07664cfa037c2150132016e0018215041e0ae4bb180da80870d1c0d88902800b027c05180928007016c002807700a6000c88f82a10419000e03f800500ee014c30d806f00b608bc17782790a8a010c007831f000501fe03b806f00b64abc1778dac80ef016c03b807f00be035458e407f8686447c008913300f317d4010407780de016c0f592af041e075c03b9623044e10ca002c06f00b61dc4117821d0312001203bd2a71f6a) (q (ReplayFast.packedGroup 4 0xbb4001801900a6000417181b7021a53ec69380071e6600845e28004800f55dc76d8ac70461000e08b800101da000400182ed002d000e00082ed0005001601e85f50065000e0008037000a5384a7d86b711be000c0054005800200dc171802700020d04003863f06be0d7403287791b2e17d48778020800700fc79940018002000c10a8006800701ec000c00105a208540114001800a0004004800d06160b9c107808500ae03dc02f81b1077603bc033807d069656140b082f92ab2016c08f80fb00865b6c208802900061de4822817f002602f2006c2e700ae017c0d880ef00ce01f41a5958529de218407d8043046201ac03081810c7e0ecc0178003208a02ec5104009800a04ac0004005807201140248de9042a01e2000c00f00020b9c10783bd07760be4025812d039a08dc1188063063a00ec006801b000a02c406e80b501ea49ec4a0400580ba031406080408003003c173820f0002007c1178325000a011c004822f041e0c940028071042e073400a80af0022013a00ad2a71b5a18fc6f18055002a007424a8024802302a40a880110bea00c200fc0990001007624e849900690006007801d05ce083c11b8231019600ac1dc800500c600ec0008019003d00060a4800100b21b0435d810b09622572015c00f041e00740158019009a) (ReplayFast.packedGroup 1 0xa2000c02f8001034a001410a8005000600040db8e6525d2046407e801903ea00b403740058002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33882 : (runProg 6 (evenMask 217) (s33882,get4 s33882 0) p33882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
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
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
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
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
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
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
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
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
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
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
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
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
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
  intro h24 h26 h36 h48 h68 h72 h76 h82 h86 h88 h90 h102 h106 h108 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3703,(R (R Z6861 u68 68) u118 118),(R u1 Z3 1)⟩,⟨Z985,(R (R (R Z4869 u72 72) u102 102) u106 106),(R Z7253 u82 82),Z985⟩,⟨Z1941,Z5729,(R Z7831 u116 116),Z1941⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6260,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z237 65),Z3886,(R Z6980 u118 118),(R u65 Z237 65)⟩,⟨(R u26 Z1289 26),(R Z5156 u36 36),Z7485,(R u26 Z1289 26)⟩,⟨Z2137,(R Z5804 u102 102),Z2137,Z2137⟩,⟨(R (R Z3123 u108 108) u116 116),Z6543,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4515 u36 36),Z7055,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1471,(R Z5275 u36 36),(R Z7655 u108 108),Z1471⟩,⟨Z2368,(R (R Z5964 u68 68) u82 82),Z2368,Z2368⟩,⟨Z3264,(R Z6667 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z730 15),(R Z4757 u72 72),(R Z7158 u108 108),(R u15 Z730 15)⟩,⟨(R Z1735 u36 36),Z5507,(R Z7745 u116 116),(R Z1735 u36 36)⟩,⟨(R u49 Z2597 49),Z6106,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3517,(R (R Z6755 u68 68) u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,(R Z6884 u82 82),(R u65 Z27 65)⟩,⟨(R u86 Z1053 86),(R (R Z4887 u72 72) u106 106),(R Z7274 u82 82),(R u86 Z1053 86)⟩,⟨Z2010,Z5750,(R Z7850 u116 116),Z2010⟩,⟨(R u113 Z2955 113),Z6292,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4124,Z6997,(R u15 Z309 15)⟩,⟨(R u26 Z1305 26),(R Z5177 u106 106),(R Z7594 u116 116),(R u26 Z1305 26)⟩,⟨Z2153,Z5823,Z2153,Z2153⟩,⟨Z3175,Z6572,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z622 15),(R Z4580 u36 36),(R Z7102 u108 108),(R u15 Z622 15)⟩,⟨Z1503,(R Z5307 u48 48),(R Z7683 u118 118),Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6003 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3300 127),(R Z6695 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4781 u72 72),(R Z7175 u82 82),(R u79 Z751 79)⟩,⟨Z1797,(R Z5624 u102 102),(R Z7763 u116 116),Z1797⟩,⟨(R Z2672 u36 36),(R Z6159 u116 116),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3578,(R Z6782 u68 68),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3810,(R Z6904 u82 82),(R u1 Z45 1)⟩,⟨Z1171,Z5061,(R (R Z7291 u82 82) u116 116),Z1171⟩,⟨(R (R Z2051 u36 36) u48 48),(R (R (R Z5770 u36 36) u48 48) u106 106),(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6432 u108 108),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4216 u36 36),(R Z7017 u108 108),(R u24 Z369 24)⟩,⟨Z1376,Z5220,Z7612,Z1376⟩,⟨Z2245,(R Z5844 u106 106),Z2245,Z2245⟩,⟨Z3216,Z6603,Z3216,Z3216⟩⟩,⟨⟨Z689,Z4628,Z7121,Z689⟩,⟨(R u86 Z1541 86),(R Z5454 u36 36),Z7705,(R u86 Z1541 86)⟩,⟨(R u49 Z2515 49),(R Z6027 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3355,(R Z6720 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4829 u72 72) u102 102),(R Z7216 u82 82),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1873,(R (R Z5668 u36 36) u48 48),(R Z7791 u116 116),Z1873⟩,⟨Z2761,(R Z6195 u82 82),Z2761,Z2761⟩,⟨Z3635,(R Z6821 u68 68),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3861,Z6961,(R (R Z163 u12 12) u36 36)⟩,⟨(R u24 (R Z1204 u22 22) 24),Z5135,(R Z7380 u116 116),(R u24 (R Z1204 u22 22) 24)⟩,⟨Z2095,(R Z5788 u36 36),Z2095,Z2095⟩,⟨Z3071,Z6499,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z452 65),Z4364,(R Z7036 u118 118),(R u65 Z452 65)⟩,⟨Z1425,(R Z5259 u102 102),Z7629,Z1425⟩,⟨Z2339,Z5861,Z2339,Z2339⟩,⟨(R u63 Z3247 63),Z6631,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z710,Z4684,(R Z7140 u108 108),Z710⟩,⟨(R Z1653 u88 88),(R (R Z5477 u48 48) u102 102),(R (R Z7725 u108 108) u118 118),(R Z1653 u88 88)⟩,⟨Z2541,Z6068,Z2541,Z2541⟩,⟨Z3458,(R Z6737 u68 68),Z3458,Z3458⟩⟩,⟨⟨Z964,(R Z4853 u72 72),(R (R Z7233 u82 82) u108 108),Z964⟩,⟨Z1925,(R Z5709 u36 36),(R (R Z7810 u108 108) u118 118),Z1925⟩,⟨(R u127 Z2841 127),(R Z6220 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3671,(R Z6840 u68 68),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R Z6868 u68 68),(R u1 Z8 1)⟩,⟨(R u24 Z989 24),(R (R Z4874 u72 72) u102 102),(R Z7257 u82 82),(R u24 Z989 24)⟩,⟨Z1945,(R Z5735 u106 106),(R Z7836 u108 108),Z1945⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6272,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨Z247,(R Z4004 u72 72),Z6984,Z247⟩,⟨(R u26 Z1293 26),(R Z5162 u102 102),(R Z7573 u108 108),(R u26 Z1293 26)⟩,⟨Z2141,(R Z5808 u102 102),Z2141,Z2141⟩,⟨(R u63 Z3127 63),(R Z6552 u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4539 u48 48),Z7069,(R u79 Z556 79)⟩,⟨Z1481,(R Z5283 u102 102),(R Z7665 u118 118),Z1481⟩,⟨Z2378,(R Z5978 u68 68),Z2378,Z2378⟩,⟨(R u63 Z3269 63),Z6672,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4762 u72 72),Z7162,(R u15 Z735 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5601 u106 106),Z7750,(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2633 113),Z6128,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3525,(R (R (R Z6759 u68 68) u82 82) u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3746,Z6890,(R u65 Z32 65)⟩,⟨Z1075,(R Z4891 u72 72),(R (R Z7278 u82 82) u108 108),Z1075⟩,⟨Z2019,(R (R (R Z5754 u36 36) u102 102) u106 106),Z2019,Z2019⟩,⟨Z2965,(R Z6340 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),(R Z4152 u36 36),Z7001,(R u79 Z341 79)⟩,⟨(R u26 Z1309 26),Z5186,Z7599,(R u26 Z1309 26)⟩,⟨Z2161,Z5827,Z2161,Z2161⟩,⟨Z3196,(R Z6584 u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4593 u102 102) u106 106),Z7106,(R u79 Z645 79)⟩,⟨Z1510,Z5311,Z7688,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6011 u68 68) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3319,(R (R Z6702 u116 116) u118 118),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z757 79),(R Z4801 u72 72),(R Z7180 u82 82),(R u79 Z757 79)⟩,⟨Z1812,(R Z5647 u48 48),(R Z7767 u116 116),Z1812⟩,⟨(R u49 Z2705 49),Z6167,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3593,(R Z6808 u68 68),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3817,(R Z6908 u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R Z1179 u88 88),(R Z5066 u106 106),(R Z7329 u116 116),(R Z1179 u88 88)⟩,⟨Z2061,(R Z5774 u36 36),Z2061,Z2061⟩,⟨(R u63 Z3025 63),(R Z6442 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4252,Z7021,Z406⟩,⟨Z1389,(R Z5238 u102 102),(R Z7616 u118 118),Z1389⟩,⟨(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R Z5848 u48 48) u106 106),(R (R (R Z2267 u12 12) u36 36) u48 48),(R (R (R Z2267 u12 12) u36 36) u48 48)⟩,⟨(R Z3225 u118 118),(R Z6611 u108 108),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨Z694,Z4640,(R Z7125 u116 116),Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5460 u48 48),(R Z7709 u116 116),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2526 113),(R Z6035 u82 82),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3375,(R Z6724 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4835 u72 72),(R Z7220 u82 82),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1892,(R Z5674 u102 102),(R Z7795 u116 116),Z1892⟩,⟨(R Z2776 u22 22),(R Z6200 u82 82),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3642,(R (R Z6827 u68 68) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3868,(R Z6966 u108 108),(R (R Z167 u12 12) u36 36)⟩,⟨(R u26 Z1239 26),(R Z5141 u106 106),(R Z7391 u108 108),(R u26 Z1239 26)⟩,⟨Z2107,(R (R Z5792 u48 48) u102 102),Z2107,Z2107⟩,⟨Z3087,(R Z6515 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u26 Z478 26),(R Z4456 u48 48),(R Z7041 u82 82),(R u26 Z478 26)⟩,⟨Z1429,Z5263,(R Z7638 u108 108),Z1429⟩,⟨Z2345,(R Z5869 u48 48),Z2345,Z2345⟩,⟨(R u127 Z3251 127),Z6640,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z714,(R Z4696 u48 48),Z7144,Z714⟩,⟨(R Z1657 u88 88),(R Z5484 u48 48),(R (R Z7730 u116 116) u118 118),(R Z1657 u88 88)⟩,⟨(R u49 Z2545 49),Z6080,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3467,(R Z6742 u68 68),Z3467,Z3467⟩⟩,⟨⟨Z969,(R Z4857 u72 72),(R Z7238 u82 82),Z969⟩,⟨Z1929,(R (R Z5713 u36 36) u48 48),(R (R Z7815 u116 116) u118 118),Z1929⟩,⟨(R u127 Z2850 127),(R (R Z6226 u82 82) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3684,(R (R Z6845 u68 68) u116 116),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R (R (R Z6876 u68 68) u108 108) u118 118),(R u1 Z18 1)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R Z4878 u72 72),(R Z7265 u82 82),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨Z1977,(R Z5739 u48 48),(R Z7842 u118 118),Z1977⟩,⟨(R u49 Z2932 49),Z6278,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4020 u72 72),(R Z6989 u116 116),(R Z268 u22 22)⟩,⟨(R u26 Z1297 26),(R Z5168 u48 48),Z7578,(R u26 Z1297 26)⟩,⟨Z2145,(R (R Z5813 u48 48) u102 102),Z2145,Z2145⟩,⟨(R u127 Z3152 127),(R Z6559 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R (R Z4556 u36 36) u102 102),(R Z7079 u116 116),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1492,(R (R Z5294 u48 48) u106 106),Z7672,Z1492⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5991 u68 68),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3292 127),(R (R Z6680 u108 108) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4771 u72 72),(R Z7166 u108 108),(R u79 Z743 79)⟩,⟨Z1765,(R (R Z5608 u36 36) u102 102),(R Z7754 u108 108),Z1765⟩,⟨(R Z2645 u116 116),Z6140,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3553,(R (R Z6763 u68 68) u82 82),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3767,Z6894,(R u1 Z37 1)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R Z4895 u72 72),(R (R Z7283 u82 82) u108 108),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2027,(R (R Z5758 u36 36) u102 102),Z2027,Z2027⟩,⟨(R u26 Z2981 26),Z6408,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4173 u48 48),Z7009,(R Z349 u72 72)⟩,⟨Z1341,Z5209,(R Z7603 u118 118),Z1341⟩,⟨Z2229,Z5831,Z2229,Z2229⟩,⟨Z3200,(R Z6591 u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4606 u48 48) u102 102),Z7112,(R u79 Z656 79)⟩,⟨(R u26 Z1519 26),(R Z5436 u106 106),(R Z7692 u108 108),(R u26 Z1519 26)⟩,⟨(R Z2502 u108 108),(R Z6016 u68 68),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3324,(R Z6707 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4806 u72 72) u106 106),(R Z7184 u82 82),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1817,Z5658,(R Z7774 u118 118),Z1817⟩,⟨(R u113 Z2738 113),(R Z6172 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3614,(R Z6812 u68 68),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3831,(R (R Z6912 u82 82) u108 108),(R u1 Z104 1)⟩,⟨(R u24 Z1189 24),Z5072,Z7346,(R u24 Z1189 24)⟩,⟨(R Z2077 u102 102),(R (R Z5779 u36 36) u48 48),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u127 Z3050 127),Z6455,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4329 u36 36),(R Z7027 u108 108),(R u65 Z434 65)⟩,⟨Z1394,Z5247,(R Z7620 u116 116),Z1394⟩,⟨Z2318,(R Z5853 u48 48),Z2318,Z2318⟩,⟨(R u63 Z3232 63),(R Z6618 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z702,(R Z4656 u106 106),Z7131,Z702⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5464 u36 36) u102 102),(R Z7716 u118 118),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2530 113),Z6051,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3403,(R (R Z6728 u68 68) u116 116),Z3403,Z3403⟩⟩,⟨⟨Z940,(R (R Z4840 u72 72) u102 102),(R (R Z7224 u82 82) u116 116),Z940⟩,⟨Z1897,(R Z5683 u48 48),(R Z7800 u116 116),Z1897⟩,⟨Z2806,(R Z6210 u82 82),Z2806,Z2806⟩,⟨Z3649,(R Z6831 u68 68),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3877,Z6970,(R u1 Z211 1)⟩,⟨Z1254,Z5146,(R Z7396 u116 116),Z1254⟩,⟨Z2122,(R (R Z5796 u102 102) u106 106),Z2122,Z2122⟩,⟨Z3094,(R Z6524 u116 116),Z3094,Z3094⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4480 u102 102),(R Z7045 u82 82),(R (R Z510 u90 90) u106 106)⟩,⟨(R u76 Z1439 76),Z5267,Z7644,(R u76 Z1439 76)⟩,⟨Z2354,(R Z5947 u118 118),Z2354,Z2354⟩,⟨(R u127 Z3255 127),(R Z6648 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z718,(R Z4710 u48 48),(R Z7149 u116 116),Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5493 u106 106),Z7734,(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2549 49),(R Z6090 u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3493,(R (R Z6746 u68 68) u118 118),Z3493,Z3493⟩⟩,⟨⟨Z974,(R (R (R Z4861 u36 36) u72 72) u106 106),(R Z7244 u82 82),Z974⟩,⟨Z1933,(R Z5717 u102 102),(R Z7823 u108 108),Z1933⟩,⟨Z2860,(R Z6231 u82 82),Z2860,Z2860⟩,⟨Z3690,(R (R Z6853 u68 68) u116 116),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3733,(R Z6880 u68 68),(R u65 Z22 65)⟩,⟨(R Z1046 u22 22),(R Z4882 u72 72),(R (R Z7270 u82 82) u118 118),(R Z1046 u22 22)⟩,⟨Z2004,Z5746,(R (R (R Z7846 u108 108) u116 116) u118 118),Z2004⟩,⟨(R u113 Z2946 113),(R Z6284 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4034 u48 48) u72 72),Z6993,(R u86 Z281 86)⟩,⟨(R u26 Z1301 26),(R Z5173 u106 106),(R Z7586 u118 118),(R u26 Z1301 26)⟩,⟨Z2149,(R Z5817 u106 106),Z2149,Z2149⟩,⟨(R u127 Z3163 127),Z6566,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4568 u36 36),Z7098,(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1497,(R Z5299 u48 48),(R Z7678 u108 108),Z1497⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5996 u68 68),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3296 127),(R Z6688 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4775 u72 72) u102 102),(R (R Z7170 u116 116) u118 118),(R u79 Z747 79)⟩,⟨(R Z1788 u36 36),(R Z5614 u36 36),Z7758,(R Z1788 u36 36)⟩,⟨(R Z2668 u36 36),(R Z6151 u108 108),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3572,(R Z6775 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R Z6899 u118 118),(R u1 Z41 1)⟩,⟨Z1129,(R Z4901 u72 72),(R (R Z7287 u82 82) u116 116),Z1129⟩,⟨Z2033,(R (R Z5764 u36 36) u48 48),Z2033,Z2033⟩,⟨Z3002,Z6416,Z3002,Z3002⟩⟩,⟨⟨Z364,Z4184,(R Z7013 u116 116),Z364⟩,⟨Z1369,(R Z5213 u102 102),(R Z7607 u108 108),Z1369⟩,⟨(R Z2237 u108 108),Z5836,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3209,(R Z6596 u118 118),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z660 79),(R Z4616 u102 102),Z7117,(R u79 Z660 79)⟩,⟨(R u86 Z1534 86),(R Z5445 u102 102),Z7696,(R u86 Z1534 86)⟩,⟨(R u49 Z2509 49),(R (R Z6022 u68 68) u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3345,(R Z6713 u68 68),Z3345,Z3345⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4811 u72 72),(R Z7190 u82 82),(R u79 (R u76 Z791 76) 79)⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z5662,Z7786,(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u113 Z2745 113),(R Z6184 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,(R (R Z6816 u68 68) u118 118),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3847,(R Z6916 u82 82),(R u65 Z128 65)⟩,⟨(R u24 Z1199 24),Z5124,Z7352,(R u24 Z1199 24)⟩,⟨(R Z2081 u72 72),(R (R Z5784 u36 36) u48 48),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u127 Z3061 127),(R Z6476 u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4348,(R Z7032 u118 118),(R u65 Z446 65)⟩,⟨Z1401,Z5255,(R (R Z7625 u108 108) u118 118),Z1401⟩,⟨Z2328,(R Z5857 u48 48),Z2328,Z2328⟩,⟨(R u63 Z3238 63),(R Z6623 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z706,(R Z4668 u106 106),(R Z7135 u118 118),Z706⟩,⟨Z1606,(R (R Z5469 u36 36) u48 48),(R Z7721 u118 118),Z1606⟩,⟨(R u113 Z2534 113),Z6060,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3420,(R Z6732 u68 68),Z3420,Z3420⟩⟩,⟨⟨Z950,(R (R Z4849 u36 36) u72 72),(R Z7228 u82 82),Z950⟩,⟨(R Z1919 u102 102),(R Z5698 u48 48),(R Z7806 u118 118),(R Z1919 u102 102)⟩,⟨(R u63 Z2826 63),(R (R Z6215 u82 82) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3665,(R Z6835 u68 68),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3881,Z6976,(R u65 Z226 65)⟩,⟨(R Z1283 u90 90),(R (R Z5150 u36 36) u106 106),(R Z7450 u116 116),(R Z1283 u90 90)⟩,⟨(R Z2131 u106 106),(R (R Z5800 u102 102) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3119 u116 116),Z6535,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u15 Z531 15),Z4496,(R Z7049 u82 82),(R u15 Z531 15)⟩,⟨Z1452,(R Z5271 u36 36),Z7648,Z1452⟩,⟨Z2358,(R Z5959 u68 68),Z2358,Z2358⟩,⟨(R u127 Z3259 127),Z6659,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z722,Z4732,Z7154,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5503 u48 48),Z7741,(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z6096 u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,⟨Z3500,(R (R Z6751 u68 68) u82 82),Z3500,Z3500⟩⟩,⟨⟨(R u24 Z981 24),(R (R Z4865 u36 36) u72 72),(R Z7249 u82 82),(R u24 Z981 24)⟩,⟨Z1937,(R Z5722 u102 102),(R Z7827 u116 116),Z1937⟩,⟨(R u24 Z2877 24),Z6250,(R u24 Z2877 24),(R u24 Z2877 24)⟩,⟨Z3696,(R Z6857 u68 68),Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3704,(R Z6862 u68 68),(R u1 Z4 1)⟩,⟨Z986,(R (R Z4871 u72 72) u102 102),(R (R Z7254 u82 82) u116 116),Z986⟩,⟨Z1942,(R Z5732 u106 106),(R Z7832 u118 118),Z1942⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6262,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u65 Z238 65),(R Z3980 u72 72),Z6981,(R u65 Z238 65)⟩,⟨(R u26 Z1290 26),(R Z5157 u102 102),(R Z7488 u118 118),(R u26 Z1290 26)⟩,⟨Z2138,(R Z5805 u102 102),Z2138,Z2138⟩,⟨Z3124,Z6547,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),(R Z4516 u36 36),Z7058,(R u79 Z550 79)⟩,⟨Z1478,(R Z5276 u36 36),(R Z7658 u118 118),Z1478⟩,⟨(R Z2369 u48 48),(R Z5966 u68 68),(R Z2369 u48 48),(R Z2369 u48 48)⟩,⟨(R u63 Z3265 63),(R Z6668 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4758 u36 36) u72 72),Z7159,(R u15 Z731 15)⟩,⟨(R Z1736 u36 36),(R Z5589 u102 102),(R Z7746 u118 118),(R Z1736 u36 36)⟩,⟨(R u49 Z2598 49),Z6111,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3519,(R (R Z6756 u68 68) u82 82),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3741,Z6886,(R u65 Z28 65)⟩,⟨(R u86 Z1057 86),(R (R Z4888 u72 72) u106 106),(R (R Z7275 u82 82) u116 116),(R u86 Z1057 86)⟩,⟨Z2013,Z5751,(R Z7851 u118 118),Z2013⟩,⟨(R u113 Z2956 113),Z6298,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z314 15),Z4130,(R Z6998 u116 116),(R u15 Z314 15)⟩,⟨(R u26 Z1306 26),Z5178,(R Z7595 u118 118),(R u26 Z1306 26)⟩,⟨Z2154,(R Z5824 u48 48),Z2154,Z2154⟩,⟨Z3177,Z6579,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z630 15),(R Z4584 u36 36),Z7103,(R u15 Z630 15)⟩,⟨Z1504,(R Z5308 u48 48),Z7684,Z1504⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6006 u68 68),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3316,(R Z6696 u118 118),Z3316,Z3316⟩⟩,⟨⟨(R u79 Z752 79),(R Z4782 u72 72),(R Z7177 u82 82),(R u79 Z752 79)⟩,⟨Z1799,(R Z5635 u106 106),(R Z7764 u118 118),Z1799⟩,⟨(R Z2673 u36 36),(R Z6160 u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3579,(R Z6792 u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3811,(R Z6905 u82 82),(R u65 Z66 65)⟩,⟨Z1174,Z5062,(R (R Z7292 u82 82) u118 118),Z1174⟩,⟨(R (R Z2052 u36 36) u48 48),(R (R Z5771 u36 36) u106 106),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6438 u116 116),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u24 Z370 24),(R Z4220 u102 102),Z7018,(R u24 Z370 24)⟩,⟨Z1381,Z5221,(R Z7613 u108 108),Z1381⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z5845 u106 106),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨Z3219,Z6604,Z3219,Z3219⟩⟩,⟨⟨Z690,Z4632,Z7122,Z690⟩,⟨Z1542,(R Z5455 u102 102),Z7706,Z1542⟩,⟨(R u49 Z2522 49),(R Z6028 u68 68),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3357,(R Z6721 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4831 u72 72) u106 106),(R Z7217 u82 82),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1874,(R Z5669 u36 36),(R Z7792 u118 118),Z1874⟩,⟨Z2767,(R Z6196 u82 82),Z2767,Z2767⟩,⟨Z3637,(R (R Z6824 u68 68) u108 108),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3863,Z6962,(R Z164 u36 36)⟩,⟨(R u24 (R Z1205 u22 22) 24),Z5137,(R Z7381 u118 118),(R u24 (R Z1205 u22 22) 24)⟩,⟨Z2096,(R (R Z5789 u102 102) u106 106),Z2096,Z2096⟩,⟨Z3079,Z6500,Z3079,Z3079⟩⟩,⟨⟨Z455,Z4366,(R Z7037 u82 82),Z455⟩,⟨(R u76 Z1426 76),Z5260,(R (R Z7630 u116 116) u118 118),(R u76 Z1426 76)⟩,⟨Z2342,(R Z5863 u48 48),Z2342,Z2342⟩,⟨(R u127 Z3248 127),(R Z6635 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z711,Z4688,Z7141,Z711⟩,⟨(R Z1654 u88 88),(R Z5478 u102 102),(R Z7726 u108 108),(R Z1654 u88 88)⟩,⟨(R u49 Z2542 49),Z6071,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3460,(R Z6738 u68 68),Z3460,Z3460⟩⟩,⟨⟨Z965,(R Z4854 u72 72),(R (R Z7235 u82 82) u116 116),Z965⟩,⟨Z1926,(R (R Z5710 u36 36) u106 106),(R Z7812 u116 116),Z1926⟩,⟨(R u127 Z2846 127),(R (R Z6222 u82 82) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3675,(R Z6841 u68 68),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3718,(R Z6873 u68 68),(R u1 Z9 1)⟩,⟨Z990,(R (R Z4875 u72 72) u102 102),(R (R Z7262 u82 82) u116 116),Z990⟩,⟨Z1946,(R Z5736 u106 106),(R Z7837 u116 116),Z1946⟩,⟨Z2912,(R Z6274 u108 108),Z2912,Z2912⟩⟩,⟨⟨Z249,(R Z4006 u72 72),Z6985,Z249⟩,⟨(R u26 Z1294 26),(R Z5164 u102 102),(R Z7575 u116 116),(R u26 Z1294 26)⟩,⟨Z2142,(R Z5809 u102 102),Z2142,Z2142⟩,⟨(R u63 Z3128 63),Z6555,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4542,Z7073,(R u79 Z557 79)⟩,⟨Z1482,(R Z5284 u102 102),(R Z7668 u108 108),Z1482⟩,⟨Z2384,(R Z5980 u68 68),Z2384,Z2384⟩,⟨(R u63 Z3271 63),(R Z6675 u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4764 u48 48) u72 72),(R Z7163 u108 108),(R u15 Z737 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5604 u48 48),(R Z7751 u116 116),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2634 113),Z6131,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3543,(R (R Z6760 u68 68) u82 82),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,Z6891,(R u65 Z34 65)⟩,⟨(R u86 Z1110 86),(R Z4892 u72 72),(R (R Z7280 u82 82) u116 116),(R u86 Z1110 86)⟩,⟨Z2022,(R (R Z5755 u36 36) u102 102),Z2022,Z2022⟩,⟨(R u26 Z2975 26),(R Z6343 u118 118),(R u26 Z2975 26),(R u26 Z2975 26)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4156 u102 102),(R Z7006 u116 116),(R u79 Z343 79)⟩,⟨(R u26 Z1310 26),(R Z5187 u48 48),(R Z7600 u108 108),(R u26 Z1310 26)⟩,⟨Z2189,(R Z5828 u48 48),Z2189,Z2189⟩,⟨Z3197,Z6587,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4596 u102 102) u106 106),Z7107,(R u79 Z646 79)⟩,⟨(R u26 Z1512 26),Z5312,Z7689,(R u26 Z1512 26)⟩,⟨Z2494,(R (R Z6012 u68 68) u108 108),Z2494,Z2494⟩,⟨Z3320,(R (R Z6703 u116 116) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z760 15),(R Z4802 u72 72),(R Z7181 u82 82),(R u15 Z760 15)⟩,⟨Z1813,(R Z5653 u36 36),(R Z7768 u118 118),Z1813⟩,⟨(R u49 Z2706 49),Z6168,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3595,(R Z6809 u68 68),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z88,Z3823,(R Z6909 u82 82),Z88⟩,⟨(R Z1180 u88 88),(R Z5069 u48 48),(R Z7338 u108 108),(R Z1180 u88 88)⟩,⟨Z2062,(R (R Z5775 u36 36) u48 48),Z2062,Z2062⟩,⟨(R u63 Z3037 63),(R Z6443 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4318,(R Z7022 u108 108),(R u1 Z415 1)⟩,⟨Z1390,(R Z5243 u48 48),Z7617,Z1390⟩,⟨(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R Z5849 u48 48) u106 106),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z2268 u12 12) u36 36) u48 48)⟩,⟨(R Z3227 u118 118),(R Z6612 u108 108),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z695,Z4644,(R Z7126 u118 118),Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5461,(R Z7710 u118 118),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2527 113),(R Z6036 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3378,(R Z6725 u68 68),Z3378,Z3378⟩⟩,⟨⟨(R Z887 u22 22),(R Z4836 u72 72),(R Z7221 u82 82),(R Z887 u22 22)⟩,⟨Z1893,(R (R Z5676 u48 48) u102 102),(R Z7796 u118 118),Z1893⟩,⟨(R Z2777 u22 22),(R Z6202 u82 82),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3644,(R Z6828 u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z194,Z3873,Z6967,Z194⟩,⟨(R u26 Z1241 26),Z5143,(R Z7392 u116 116),(R u26 Z1241 26)⟩,⟨Z2108,(R Z5793 u102 102),Z2108,Z2108⟩,⟨Z3088,(R Z6516 u108 108),Z3088,Z3088⟩⟩,⟨⟨(R Z481 u12 12),Z4464,(R Z7042 u82 82),(R Z481 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5264 u48 48),(R Z7641 u118 118),(R u76 Z1430 76)⟩,⟨Z2347,(R Z5870 u48 48),Z2347,Z2347⟩,⟨(R u127 Z3252 127),(R Z6643 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z715,Z4700,Z7146,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5490 u48 48) u106 106),(R Z7731 u116 116),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6083 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3488,(R (R Z6743 u68 68) u108 108),Z3488,Z3488⟩⟩,⟨⟨Z970,(R Z4858 u72 72),(R Z7239 u82 82),Z970⟩,⟨Z1930,(R Z5714 u36 36),(R Z7816 u116 116),Z1930⟩,⟨(R u127 Z2852 127),(R (R Z6227 u82 82) u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3686,(R (R Z6846 u68 68) u118 118),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3727,(R (R Z6877 u68 68) u108 108),(R u65 Z19 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R Z4879 u48 48) u72 72),(R (R Z7267 u82 82) u108 108),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z1978,Z5740,(R (R Z7843 u108 108) u116 116),Z1978⟩,⟨Z2935,Z6280,Z2935,Z2935⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4024 u72 72) u106 106),(R Z6990 u118 118),(R Z270 u22 22)⟩,⟨(R u26 Z1298 26),Z5169,Z7581,(R u26 Z1298 26)⟩,⟨Z2146,(R Z5814 u102 102),Z2146,Z2146⟩,⟨(R u127 Z3153 127),(R Z6560 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4560 u36 36),(R Z7080 u118 118),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1494,(R Z5295 u106 106),(R Z7673 u108 108),Z1494⟩,⟨(R Z2397 u106 106),(R Z5992 u68 68),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3293 127),(R (R Z6683 u108 108) u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4772 u72 72),(R Z7167 u116 116),(R u79 Z744 79)⟩,⟨Z1783,(R (R Z5610 u36 36) u106 106),Z7755,Z1783⟩,⟨Z2652,Z6143,Z2652,Z2652⟩,⟨Z3563,(R Z6767 u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R Z6896 u108 108),(R u1 Z38 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R Z4898 u48 48) u72 72),(R (R (R Z7284 u82 82) u108 108) u116 116),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2028,(R (R Z5761 u36 36) u106 106),Z2028,Z2028⟩,⟨(R u26 Z2984 26),Z6410,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨Z354,(R Z4175 u48 48),Z7010,Z354⟩,⟨Z1363,Z5210,Z7604,Z1363⟩,⟨Z2230,(R Z5832 u48 48),Z2230,Z2230⟩,⟨Z3201,(R Z6592 u116 116),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4608 u48 48) u102 102),(R Z7113 u108 108),(R u79 Z657 79)⟩,⟨(R u86 Z1528 86),(R Z5439 u48 48),Z7693,(R u86 Z1528 86)⟩,⟨(R Z2503 u108 108),(R (R Z6018 u68 68) u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3326,(R Z6708 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z787 79),(R Z4807 u72 72),(R (R Z7185 u82 82) u116 116),(R u79 Z787 79)⟩,⟨Z1845,(R Z5659 u48 48),Z7775,Z1845⟩,⟨(R u113 Z2739 113),(R Z6174 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3615,(R (R Z6813 u68 68) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z113,Z3841,(R Z6913 u82 82),Z113⟩,⟨(R u24 Z1190 24),Z5091,Z7347,(R u24 Z1190 24)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5780 u36 36),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u127 Z3051 127),Z6468,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4332 u36 36),(R (R Z7029 u108 108) u118 118),(R u65 Z437 65)⟩,⟨(R u26 Z1395 26),(R Z5248 u36 36),Z7622,(R u26 Z1395 26)⟩,⟨Z2319,Z5854,Z2319,Z2319⟩,⟨(R u63 Z3233 63),(R Z6619 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z703,(R (R Z4658 u48 48) u106 106),(R Z7132 u108 108),Z703⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5465 u36 36),Z7717,(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2531 113),Z6052,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3412,(R (R Z6729 u68 68) u118 118),Z3412,Z3412⟩⟩,⟨⟨Z941,(R (R Z4842 u72 72) u106 106),(R (R Z7225 u82 82) u118 118),Z941⟩,⟨Z1911,(R Z5690 u106 106),(R Z7801 u118 118),Z1911⟩,⟨(R u63 Z2814 63),(R Z6211 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,(R Z6832 u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3878,Z6972,(R u1 Z213 1)⟩,⟨Z1261,Z5147,(R Z7397 u118 118),Z1261⟩,⟨Z2125,(R (R Z5797 u102 102) u106 106),Z2125,Z2125⟩,⟨Z3101,(R Z6527 u118 118),Z3101,Z3101⟩⟩,⟨⟨Z512,Z4484,(R Z7046 u82 82),Z512⟩,⟨(R u76 Z1440 76),(R (R Z5268 u36 36) u102 102),Z7645,(R u76 Z1440 76)⟩,⟨Z2355,(R Z5954 u68 68),Z2355,Z2355⟩,⟨(R u127 Z3256 127),Z6651,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z719,(R Z4716 u48 48),(R Z7150 u118 118),Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5495 u48 48),Z7737,(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2550 49),(R Z6091 u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3495,(R Z6747 u68 68),Z3495,Z3495⟩⟩,⟨⟨(R u24 Z976 24),(R (R Z4862 u36 36) u72 72),(R (R Z7245 u82 82) u116 116),(R u24 Z976 24)⟩,⟨Z1934,(R (R Z5718 u102 102) u106 106),(R (R Z7824 u108 108) u116 116),Z1934⟩,⟨Z2871,(R Z6232 u82 82),Z2871,Z2871⟩,⟨Z3691,(R (R Z6854 u68 68) u118 118),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3735,(R (R (R Z6881 u68 68) u116 116) u118 118),(R u65 Z23 65)⟩,⟨(R Z1048 u22 22),(R (R Z4883 u72 72) u106 106),(R Z7271 u82 82),(R Z1048 u22 22)⟩,⟨Z2006,(R Z5747 u48 48),(R (R Z7847 u108 108) u116 116),Z2006⟩,⟨(R u113 Z2947 113),(R Z6286 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z4036 u48 48) u72 72),Z6994,(R u86 Z290 86)⟩,⟨(R u26 Z1302 26),(R (R Z5174 u48 48) u106 106),Z7587,(R u26 Z1302 26)⟩,⟨Z2150,(R Z5818 u106 106),Z2150,Z2150⟩,⟨(R u127 Z3164 127),Z6567,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4572 u36 36),Z7099,(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨Z1499,Z5300,(R (R Z7679 u108 108) u116 116),Z1499⟩,⟨Z2401,(R Z5998 u68 68),Z2401,Z2401⟩,⟨(R u127 Z3297 127),(R Z6690 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4776 u72 72),(R Z7171 u116 116),(R u79 Z748 79)⟩,⟨(R Z1789 u36 36),(R Z5615 u36 36),(R Z7759 u108 108),(R Z1789 u36 36)⟩,⟨Z2669,(R Z6152 u108 108),Z2669,Z2669⟩,⟨Z3574,(R (R Z6776 u68 68) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3797,Z6900,(R u1 Z42 1)⟩,⟨Z1155,(R Z4902 u72 72),(R (R Z7288 u82 82) u118 118),Z1155⟩,⟨Z2034,(R Z5765 u36 36),Z2034,Z2034⟩,⟨(R Z3012 u106 106),Z6423,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u24 Z365 24),Z4188,(R Z7014 u118 118),(R u24 Z365 24)⟩,⟨Z1370,(R Z5215 u106 106),(R Z7609 u116 116),Z1370⟩,⟨(R Z2238 u108 108),(R (R Z5839 u48 48) u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3210,Z6598,Z3210,Z3210⟩⟩,⟨⟨Z669,(R Z4619 u102 102),Z7118,Z669⟩,⟨(R u86 Z1535 86),(R Z5447 u106 106),Z7697,(R u86 Z1535 86)⟩,⟨(R u49 Z2510 49),(R (R Z6023 u68 68) u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3351,(R (R Z6714 u68 68) u82 82),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z794 79),(R Z4812 u72 72),(R Z7193 u82 82),(R u79 Z794 79)⟩,⟨(R (R (R Z1869 u68 68) u108 108) u116 116),(R (R Z5663 u36 36) u102 102),(R Z7787 u108 108),(R (R (R Z1869 u68 68) u108 108) u116 116)⟩,⟨(R Z2750 u118 118),(R Z6186 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3620,(R Z6817 u68 68),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3854,(R Z6929 u116 116),(R u65 Z129 65)⟩,⟨(R u24 Z1200 24),Z5127,(R Z7359 u116 116),(R u24 Z1200 24)⟩,⟨(R (R Z2082 u72 72) u102 102),(R (R Z5785 u36 36) u48 48),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u127 Z3062 127),(R Z6483 u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4354 u48 48),Z7033,(R u65 Z447 65)⟩,⟨(R u26 Z1405 26),Z5256,(R Z7626 u108 108),(R u26 Z1405 26)⟩,⟨Z2329,(R Z5858 u48 48),Z2329,Z2329⟩,⟨(R u63 Z3239 63),(R Z6624 u118 118),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z707,(R Z4672 u106 106),Z7136,Z707⟩,⟨Z1629,(R Z5470 u36 36),Z7722,Z1629⟩,⟨(R u113 Z2537 113),Z6063,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,(R Z6733 u68 68),Z3451,Z3451⟩⟩,⟨⟨Z951,(R (R Z4850 u72 72) u102 102),(R Z7229 u82 82),Z951⟩,⟨(R Z1920 u102 102),(R Z5702 u48 48),Z7807,(R Z1920 u102 102)⟩,⟨(R u127 Z2834 127),(R (R Z6216 u82 82) u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3666,(R (R Z6836 u68 68) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3882,(R Z6977 u108 108),(R u65 Z227 65)⟩,⟨(R Z1285 u90 90),(R Z5152 u36 36),Z7460,(R Z1285 u90 90)⟩,⟨(R Z2133 u106 106),(R (R Z5801 u102 102) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3120 u108 108),Z6536,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4504,(R (R Z7050 u82 82) u116 116),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1468,(R Z5272 u36 36),(R Z7649 u116 116),Z1468⟩,⟨Z2365,(R Z5960 u68 68),Z2365,Z2365⟩,⟨(R u127 Z3260 127),Z6660,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z723,(R Z4751 u72 72),(R Z7155 u116 116),Z723⟩,⟨Z1712,(R Z5504 u48 48),Z7742,Z1712⟩,⟨Z2594,Z6099,Z2594,Z2594⟩,⟨Z3501,(R (R Z6752 u68 68) u82 82),Z3501,Z3501⟩⟩,⟨⟨(R u24 Z982 24),(R (R Z4866 u36 36) u72 72),(R Z7250 u82 82),(R u24 Z982 24)⟩,⟨Z1938,(R Z5723 u102 102),(R Z7828 u118 118),Z1938⟩,⟨(R u24 Z2878 24),Z6254,(R u24 Z2878 24),(R u24 Z2878 24)⟩,⟨Z3697,(R (R Z6858 u68 68) u108 108),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3706,(R (R Z6866 u68 68) u116 116),(R u1 Z5 1)⟩,⟨(R u24 Z987 24),(R (R (R Z4872 u48 48) u72 72) u102 102),(R (R Z7255 u82 82) u118 118),(R u24 Z987 24)⟩,⟨Z1943,(R Z5733 u106 106),(R Z7833 u108 108),Z1943⟩,⟨(R (R Z2909 u88 88) u118 118),Z6264,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3990 u72 72),Z6982,(R u65 Z239 65)⟩,⟨(R u26 Z1291 26),(R Z5159 u102 102),Z7567,(R u26 Z1291 26)⟩,⟨Z2139,(R Z5806 u102 102),Z2139,Z2139⟩,⟨(R u63 Z3125 63),Z6548,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4528 u106 106),(R Z7065 u116 116),(R u79 Z551 79)⟩,⟨Z1479,(R (R Z5281 u48 48) u102 102),(R Z7662 u108 108),Z1479⟩,⟨(R Z2372 u48 48),(R Z5968 u68 68),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨(R u63 Z3266 63),Z6670,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4759 u72 72) u102 102),(R Z7160 u116 116),(R u15 Z732 15)⟩,⟨Z1737,(R Z5598 u36 36),Z7747,Z1737⟩,⟨(R u49 Z2610 49),Z6117,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3521,(R (R Z6757 u68 68) u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3742,Z6888,(R u65 Z29 65)⟩,⟨(R u86 Z1058 86),(R Z4889 u72 72),(R (R Z7276 u82 82) u118 118),(R u86 Z1058 86)⟩,⟨Z2015,Z5752,(R (R Z7852 u116 116) u118 118),Z2015⟩,⟨(R u113 Z2958 113),Z6311,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4140,(R Z6999 u118 118),(R u15 Z320 15)⟩,⟨(R u26 Z1307 26),(R Z5179 u48 48),Z7596,(R u26 Z1307 26)⟩,⟨Z2155,Z5825,Z2155,Z2155⟩,⟨Z3194,Z6580,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z632 15),(R Z4588 u36 36),(R Z7104 u116 116),(R u15 Z632 15)⟩,⟨(R u26 Z1506 26),(R Z5309 u48 48),(R Z7686 u116 116),(R u26 Z1506 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6007 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3317,Z6699,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),(R Z4783 u72 72),(R Z7178 u82 82),(R u79 Z753 79)⟩,⟨Z1800,(R Z5636 u106 106),Z7765,Z1800⟩,⟨Z2700,(R Z6163 u118 118),Z2700,Z2700⟩,⟨Z3589,(R Z6806 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3813,(R Z6906 u82 82),(R u65 Z68 65)⟩,⟨(R Z1176 u88 88),(R Z5063 u36 36),Z7326,(R Z1176 u88 88)⟩,⟨(R Z2053 u36 36),(R (R Z5772 u36 36) u106 106),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z3017 u90 90) u106 106),(R Z6439 u116 116),(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4228 u106 106),(R Z7019 u116 116),(R u24 Z372 24)⟩,⟨Z1382,Z5236,Z7614,Z1382⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z5846 u106 106),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,⟨Z3222,Z6607,Z3222,Z3222⟩⟩,⟨⟨Z692,(R Z4634 u48 48),(R Z7123 u108 108),Z692⟩,⟨(R u86 Z1546 86),(R Z5457 u106 106),(R Z7707 u108 108),(R u86 Z1546 86)⟩,⟨(R u49 Z2524 49),Z6031,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3359,(R Z6722 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4832 u72 72),(R Z7218 u82 82),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1879,(R Z5671 u36 36),Z7793,Z1879⟩,⟨Z2774,(R Z6198 u82 82),Z2774,Z2774⟩,⟨Z3639,(R Z6825 u68 68),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3864,Z6964,(R (R Z165 u12 12) u36 36)⟩,⟨Z1235,(R Z5138 u36 36),(R Z7388 u108 108),Z1235⟩,⟨Z2104,(R Z5790 u102 102),Z2104,Z2104⟩,⟨Z3085,Z6507,Z3085,Z3085⟩⟩,⟨⟨Z459,Z4424,(R Z7038 u82 82),Z459⟩,⟨Z1427,(R Z5261 u106 106),(R Z7631 u116 116),Z1427⟩,⟨Z2343,(R Z5864 u48 48),Z2343,Z2343⟩,⟨(R u127 Z3249 127),(R Z6636 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z712,Z4692,(R Z7142 u116 116),Z712⟩,⟨Z1655,(R Z5479 u102 102),(R Z7727 u116 116),Z1655⟩,⟨(R u49 Z2543 49),Z6075,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3462,(R Z6739 u68 68),Z3462,Z3462⟩⟩,⟨⟨Z966,(R (R Z4855 u48 48) u72 72),(R (R Z7236 u82 82) u118 118),Z966⟩,⟨Z1927,(R Z5711 u36 36),(R Z7813 u118 118),Z1927⟩,⟨(R u127 Z2847 127),(R (R Z6223 u82 82) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3680,(R (R Z6843 u68 68) u108 108),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R (R Z6874 u68 68) u108 108),(R u1 Z12 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z4876 u72 72) u106 106),(R (R Z7263 u82 82) u118 118),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1948,(R Z5737 u106 106),Z7839,Z1948⟩,⟨(R u49 Z2920 49),(R Z6275 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z251,(R (R Z4012 u36 36) u72 72),Z6986,Z251⟩,⟨(R u26 Z1295 26),Z5166,(R Z7576 u118 118),(R u26 Z1295 26)⟩,⟨Z2143,(R (R Z5811 u48 48) u102 102),Z2143,Z2143⟩,⟨(R u63 Z3140 63),Z6556,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4543,Z7074,(R u76 Z594 76)⟩,⟨Z1490,(R Z5288 u48 48),(R Z7670 u116 116),Z1490⟩,⟨Z2390,(R Z5988 u68 68),Z2390,Z2390⟩,⟨(R u63 Z3273 63),(R Z6676 u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4765 u72 72),(R (R Z7164 u108 108) u116 116),(R u15 Z741 15)⟩,⟨(R Z1761 u102 102),Z5605,(R Z7752 u118 118),(R Z1761 u102 102)⟩,⟨(R u113 Z2635 113),Z6135,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3546,(R (R (R Z6761 u68 68) u82 82) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z6892,Z35⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4893 u72 72),(R (R Z7281 u82 82) u118 118),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2024,(R (R Z5756 u36 36) u102 102),Z2024,Z2024⟩,⟨Z2977,Z6346,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z344 79),(R Z4164 u106 106),(R Z7007 u118 118),(R u79 Z344 79)⟩,⟨(R u26 Z1311 26),(R Z5189 u48 48),Z7601,(R u26 Z1311 26)⟩,⟨Z2191,Z5829,Z2191,Z2191⟩,⟨Z3198,Z6588,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z647 79),(R Z4600 u102 102),Z7108,(R u79 Z647 79)⟩,⟨(R u26 Z1513 26),Z5432,Z7690,(R u26 Z1513 26)⟩,⟨Z2495,(R Z6014 u68 68),Z2495,Z2495⟩,⟨Z3322,(R (R Z6704 u116 116) u118 118),Z3322,Z3322⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4803 u36 36) u72 72),(R Z7182 u82 82),(R u15 Z761 15)⟩,⟨Z1814,(R Z5654 u102 102),(R Z7771 u108 108),Z1814⟩,⟨(R u49 Z2707 49),(R Z6170 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3596,(R Z6810 u68 68),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3827,(R Z6910 u82 82),(R u1 Z91 1)⟩,⟨(R u24 Z1187 24),Z5070,(R Z7340 u116 116),(R u24 Z1187 24)⟩,⟨Z2064,(R Z5776 u36 36),Z2064,Z2064⟩,⟨(R u127 Z3045 127),Z6446,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4322,(R Z7025 u118 118),(R u1 Z426 1)⟩,⟨Z1392,Z5244,(R Z7618 u108 108),Z1392⟩,⟨Z2295,(R Z5850 u106 106),Z2295,Z2295⟩,⟨(R Z3228 u118 118),Z6615,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨Z696,Z4648,Z7127,Z696⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5462,Z7714,(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2528 113),Z6038,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3380,(R (R Z6726 u68 68) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z917,(R Z4838 u72 72),(R (R Z7222 u82 82) u108 108),Z917⟩,⟨Z1894,(R Z5677 u102 102),(R Z7798 u108 108),Z1894⟩,⟨(R Z2778 u22 22),(R Z6203 u82 82),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3645,(R Z6829 u68 68),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3874,(R Z6968 u116 116),(R u1 Z200 1)⟩,⟨(R u26 Z1242 26),(R Z5144 u48 48),Z7394,(R u26 Z1242 26)⟩,⟨Z2109,(R Z5794 u102 102),Z2109,Z2109⟩,⟨Z3091,Z6519,Z3091,Z3091⟩⟩,⟨⟨(R u76 Z486 76),Z4468,(R Z7043 u82 82),(R u76 Z486 76)⟩,⟨(R u76 Z1437 76),Z5265,Z7642,(R u76 Z1437 76)⟩,⟨Z2348,Z5872,Z2348,Z2348⟩,⟨(R u127 Z3253 127),(R Z6644 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z716,Z4704,(R Z7147 u108 108),Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5491 u106 106),(R Z7732 u118 118),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2547 49),(R Z6084 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3489,(R Z6744 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u24 Z971 24),(R (R (R Z4859 u36 36) u72 72) u102 102),(R Z7241 u82 82),(R u24 Z971 24)⟩,⟨Z1931,(R Z5715 u36 36),(R Z7817 u118 118),Z1931⟩,⟨Z2855,(R (R Z6228 u82 82) u118 118),Z2855,Z2855⟩,⟨Z3688,(R Z6847 u68 68),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3729,(R (R Z6878 u68 68) u116 116),(R u65 Z20 65)⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R Z4880 u72 72),(R Z7268 u82 82),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2001,(R Z5743 u48 48),(R (R Z7844 u108 108) u118 118),Z2001⟩,⟨(R u113 Z2940 113),(R Z6282 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4028 u72 72),Z6991,(R Z272 u22 22)⟩,⟨(R u26 Z1299 26),Z5171,(R Z7583 u108 108),(R u26 Z1299 26)⟩,⟨Z2147,(R Z5815 u102 102),Z2147,Z2147⟩,⟨(R u127 Z3154 127),(R Z6563 u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4561 u36 36) u106 106),Z7096,(R (R u76 Z614 76) u108 108)⟩,⟨Z1495,(R Z5296 u106 106),Z7674,Z1495⟩,⟨(R Z2398 u102 102),(R Z5994 u68 68),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3294 127),(R (R Z6684 u108 108) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4773 u72 72),(R Z7168 u118 118),(R u79 Z745 79)⟩,⟨(R Z1786 u36 36),(R Z5611 u36 36),(R Z7756 u116 116),(R Z1786 u36 36)⟩,⟨Z2658,Z6147,Z2658,Z2658⟩,⟨Z3564,(R Z6768 u68 68),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,Z6897,(R u1 Z39 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R Z4899 u48 48) u72 72),(R (R (R Z7285 u82 82) u108 108) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z2029,(R Z5762 u36 36),Z2029,Z2029⟩,⟨Z2986,Z6411,Z2986,Z2986⟩⟩,⟨⟨(R u24 Z356 24),(R Z4176 u48 48),(R Z7011 u108 108),(R u24 Z356 24)⟩,⟨Z1364,Z5211,Z7605,Z1364⟩,⟨Z2235,(R Z5834 u48 48),Z2235,Z2235⟩,⟨Z3202,(R Z6594 u118 118),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z658 79),(R Z4611 u102 102),(R Z7115 u116 116),(R u79 Z658 79)⟩,⟨Z1529,Z5440,(R Z7694 u116 116),Z1529⟩,⟨Z2504,(R (R Z6019 u68 68) u116 116),Z2504,Z2504⟩,⟨Z3327,(R Z6710 u118 118),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4809 u48 48) u72 72),(R (R Z7186 u82 82) u118 118),(R u79 Z788 79)⟩,⟨(R (R Z1865 u108 108) u116 116),Z5660,Z7781,(R (R Z1865 u108 108) u116 116)⟩,⟨(R u113 Z2743 113),(R Z6175 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3616,(R Z6814 u68 68),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3842,(R (R Z6914 u82 82) u116 116),(R u65 Z126 65)⟩,⟨(R u24 Z1191 24),(R Z5098 u48 48),(R Z7350 u116 116),(R u24 Z1191 24)⟩,⟨(R (R Z2079 u72 72) u102 102),(R Z5781 u36 36),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R u127 Z3056 127),Z6472,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4336 u102 102),(R Z7030 u108 108),(R u65 Z440 65)⟩,⟨(R u26 Z1396 26),(R Z5249 u102 102),(R Z7623 u108 108),(R u26 Z1396 26)⟩,⟨Z2326,Z5855,Z2326,Z2326⟩,⟨(R u63 Z3235 63),(R Z6620 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z704,(R (R Z4660 u48 48) u106 106),Z7133,Z704⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5467 u36 36),(R Z7718 u108 108),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2532 113),Z6055,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3413,(R Z6730 u68 68),Z3413,Z3413⟩⟩,⟨⟨Z948,(R (R Z4845 u48 48) u72 72),(R Z7226 u82 82),Z948⟩,⟨Z1912,(R Z5692 u106 106),Z7802,Z1912⟩,⟨(R u63 Z2815 63),(R Z6212 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,(R Z6833 u68 68),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3879,Z6974,(R u65 Z221 65)⟩,⟨Z1274,(R (R Z5148 u36 36) u102 102),(R Z7418 u108 108),Z1274⟩,⟨Z2128,(R (R (R Z5798 u48 48) u102 102) u106 106),Z2128,Z2128⟩,⟨Z3110,Z6532,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z525 15),(R Z4488 u106 106),(R Z7047 u82 82),(R u15 Z525 15)⟩,⟨(R Z1442 u90 90),(R Z5269 u36 36),Z7646,(R Z1442 u90 90)⟩,⟨Z2356,(R Z5955 u68 68),Z2356,Z2356⟩,⟨(R u127 Z3257 127),(R Z6655 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z720,(R Z4720 u48 48),Z7151,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5496,(R Z7739 u118 118),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2551 49),(R Z6092 u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,(R (R Z6748 u68 68) u82 82),Z3496,Z3496⟩⟩,⟨⟨(R u24 Z977 24),(R (R Z4863 u36 36) u72 72),(R (R Z7246 u82 82) u118 118),(R u24 Z977 24)⟩,⟨Z1935,(R Z5720 u102 102),(R (R Z7825 u108 108) u118 118),Z1935⟩,⟨(R u24 Z2872 24),Z6242,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3692,(R Z6855 u68 68),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3737,(R (R Z6882 u68 68) u116 116),(R u65 Z24 65)⟩,⟨(R u86 Z1051 86),(R (R (R Z4885 u48 48) u72 72) u106 106),(R Z7272 u82 82),(R u86 Z1051 86)⟩,⟨Z2007,(R Z5748 u48 48),(R (R Z7848 u108 108) u118 118),Z2007⟩,⟨(R u113 Z2952 113),(R Z6288 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4038 u72 72),Z6995,(R (R Z295 u72 72) u102 102)⟩,⟨(R u26 Z1303 26),(R Z5175 u106 106),Z7590,(R u26 Z1303 26)⟩,⟨Z2151,(R (R Z5819 u48 48) u106 106),Z2151,Z2151⟩,⟨(R u127 Z3165 127),Z6568,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z618,(R (R Z4574 u36 36) u48 48),Z7100,Z618⟩,⟨Z1500,(R Z5303 u48 48),(R (R Z7680 u108 108) u118 118),Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5999 u68 68),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3298 127),(R Z6691 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4777 u72 72) u106 106),(R Z7172 u118 118),(R u79 Z749 79)⟩,⟨Z1791,(R (R Z5621 u48 48) u102 102),(R (R Z7761 u108 108) u118 118),Z1791⟩,⟨(R Z2670 u36 36),Z6155,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3575,(R (R Z6777 u68 68) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,(R Z6901 u82 82),(R u1 Z43 1)⟩,⟨Z1167,(R Z4903 u72 72),(R Z7289 u82 82),Z1167⟩,⟨Z2040,(R (R Z5768 u36 36) u106 106),Z2040,Z2040⟩,⟨(R Z3013 u90 90),Z6426,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z366,Z4194,Z7015,Z366⟩,⟨Z1371,(R Z5218 u48 48),(R Z7610 u118 118),Z1371⟩,⟨(R Z2240 u108 108),(R Z5840 u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3213,Z6599,Z3213,Z3213⟩⟩,⟨⟨Z671,(R Z4620 u102 102),Z7119,Z671⟩,⟨Z1536,(R Z5450 u48 48),(R Z7702 u116 116),Z1536⟩,⟨(R u49 Z2511 49),(R (R Z6024 u68 68) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,(R Z6718 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4827 u72 72),(R Z7194 u82 82),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R (R Z1870 u68 68) u108 108) u116 116),(R (R Z5665 u36 36) u106 106),(R (R Z7789 u108 108) u118 118),(R (R (R Z1870 u68 68) u108 108) u116 116)⟩,⟨Z2755,(R Z6192 u82 82),Z2755,Z2755⟩,⟨Z3632,(R Z6818 u68 68),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3858,Z6931,(R u65 Z130 65)⟩,⟨(R u24 Z1201 24),(R Z5128 u36 36),Z7361,(R u24 Z1201 24)⟩,⟨Z2083,(R Z5786 u36 36),Z2083,Z2083⟩,⟨(R u127 Z3063 127),(R Z6488 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4358,(R (R Z7034 u116 116) u118 118),(R u65 Z449 65)⟩,⟨(R u26 Z1407 26),Z5257,(R Z7627 u116 116),(R u26 Z1407 26)⟩,⟨Z2330,(R Z5859 u48 48),Z2330,Z2330⟩,⟨(R u63 Z3241 63),Z6627,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z708,Z4676,Z7137,Z708⟩,⟨Z1644,(R Z5471 u36 36),(R Z7723 u108 108),Z1644⟩,⟨(R u113 Z2538 113),Z6064,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,(R Z6735 u68 68),Z3452,Z3452⟩⟩,⟨⟨Z960,(R Z4851 u72 72),(R Z7230 u82 82),Z960⟩,⟨(R Z1922 u102 102),(R Z5704 u48 48),(R Z7808 u108 108),(R Z1922 u102 102)⟩,⟨(R u127 Z2837 127),(R Z6218 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3668,(R (R Z6837 u68 68) u118 118),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3884,Z6978,(R u65 Z232 65)⟩,⟨(R Z1286 u90 90),(R (R Z5153 u36 36) u48 48),Z7467,(R Z1286 u90 90)⟩,⟨(R Z2134 u106 106),(R Z5802 u102 102),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3121 u108 108) u116 116),Z6539,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4508,(R (R Z7051 u82 82) u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1469,(R (R Z5273 u36 36) u48 48),(R Z7650 u118 118),Z1469⟩,⟨Z2366,(R (R Z5962 u68 68) u82 82),Z2366,Z2366⟩,⟨(R u127 Z3261 127),(R Z6663 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4753 u72 72),(R Z7156 u118 118),(R u15 Z726 15)⟩,⟨(R Z1733 u36 36),(R Z5505 u48 48),(R Z7743 u108 108),(R Z1733 u36 36)⟩,⟨(R u49 Z2595 49),Z6100,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3505,(R (R Z6753 u68 68) u82 82),Z3505,Z3505⟩⟩,⟨⟨(R u24 Z983 24),(R (R Z4867 u36 36) u72 72),(R Z7251 u82 82),(R u24 Z983 24)⟩,⟨Z1939,(R Z5724 u102 102),Z7829,Z1939⟩,⟨Z2880,Z6255,Z2880,Z2880⟩,⟨Z3699,(R Z6859 u68 68),Z3699,Z3699⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3710,(R (R Z6867 u68 68) u118 118),(R u1 Z6 1)⟩,⟨(R u24 Z988 24),(R (R Z4873 u72 72) u102 102),(R Z7256 u82 82),(R u24 Z988 24)⟩,⟨Z1944,(R (R Z5734 u48 48) u106 106),(R (R Z7835 u108 108) u118 118),Z1944⟩,⟨(R (R Z2910 u88 88) u116 116),Z6270,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨Z244,(R Z4000 u72 72),Z6983,Z244⟩,⟨(R u26 Z1292 26),(R (R Z5161 u48 48) u102 102),Z7569,(R u26 Z1292 26)⟩,⟨Z2140,(R (R Z5807 u48 48) u102 102),Z2140,Z2140⟩,⟨(R u63 Z3126 63),(R Z6551 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4538 u48 48),(R Z7066 u118 118),(R u79 Z555 79)⟩,⟨Z1480,(R Z5282 u102 102),(R Z7664 u116 116),Z1480⟩,⟨Z2377,(R Z5970 u68 68),Z2377,Z2377⟩,⟨(R u63 Z3268 63),Z6671,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4761 u72 72) u106 106),(R Z7161 u118 118),(R u15 Z734 15)⟩,⟨Z1754,(R Z5599 u102 102),(R Z7749 u108 108),Z1754⟩,⟨(R u113 Z2632 113),Z6119,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3524,(R (R Z6758 u68 68) u82 82),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3745,Z6889,(R u65 Z30 65)⟩,⟨Z1063,(R (R Z4890 u48 48) u72 72),(R Z7277 u82 82),Z1063⟩,⟨Z2016,(R (R Z5753 u36 36) u102 102),Z2016,Z2016⟩,⟨Z2961,Z6323,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z340 79),Z4147,Z7000,(R u79 Z340 79)⟩,⟨(R u26 Z1308 26),(R Z5183 u48 48),Z7597,(R u26 Z1308 26)⟩,⟨Z2156,Z5826,Z2156,Z2156⟩,⟨Z3195,(R Z6583 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z634 15),(R Z4592 u102 102),(R Z7105 u118 118),(R u15 Z634 15)⟩,⟨(R u26 Z1507 26),Z5310,(R Z7687 u118 118),(R u26 Z1507 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6008 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3318,Z6700,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z754 79),(R Z4800 u72 72),(R Z7179 u82 82),(R u79 Z754 79)⟩,⟨Z1808,Z5638,(R (R Z7766 u116 116) u118 118),Z1808⟩,⟨(R u49 Z2701 49),Z6166,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3591,(R Z6807 u68 68),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3814,(R Z6907 u82 82),(R u65 Z70 65)⟩,⟨(R Z1177 u88 88),(R Z5064 u102 102),(R Z7327 u108 108),(R Z1177 u88 88)⟩,⟨(R (R Z2055 u36 36) u48 48),(R (R Z5773 u36 36) u106 106),(R (R Z2055 u36 36) u48 48),(R (R Z2055 u36 36) u48 48)⟩,⟨(R u63 Z3024 63),(R Z6440 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z375,(R Z4238 u48 48),(R Z7020 u118 118),Z375⟩,⟨Z1388,(R Z5237 u36 36),(R Z7615 u116 116),Z1388⟩,⟨(R (R Z2265 u12 12) u48 48),(R (R Z5847 u48 48) u106 106),(R (R Z2265 u12 12) u48 48),(R (R Z2265 u12 12) u48 48)⟩,⟨(R Z3224 u118 118),Z6608,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z693,(R Z4636 u48 48),Z7124,Z693⟩,⟨(R Z1549 u90 90),Z5458,Z7708,(R Z1549 u90 90)⟩,⟨(R u113 Z2525 113),(R Z6034 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3372,(R Z6723 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4834 u48 48) u72 72),(R Z7219 u82 82),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1885,(R Z5672 u102 102),(R (R Z7794 u116 116) u118 118),Z1885⟩,⟨(R Z2775 u22 22),(R Z6199 u82 82),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3641,(R (R Z6826 u68 68) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3866,Z6965,(R (R Z166 u12 12) u36 36)⟩,⟨(R u26 Z1236 26),(R Z5139 u102 102),(R (R Z7389 u108 108) u116 116),(R u26 Z1236 26)⟩,⟨Z2105,(R Z5791 u102 102),Z2105,Z2105⟩,⟨Z3086,Z6512,Z3086,Z3086⟩⟩,⟨⟨(R u26 Z476 26),(R Z4436 u102 102),(R Z7040 u82 82),(R u26 Z476 26)⟩,⟨(R u76 Z1428 76),Z5262,(R Z7632 u118 118),(R u76 Z1428 76)⟩,⟨Z2344,(R Z5865 u48 48),Z2344,Z2344⟩,⟨(R u127 Z3250 127),Z6639,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z713,(R Z4694 u48 48),(R Z7143 u118 118),Z713⟩,⟨(R Z1656 u88 88),(R Z5480 u102 102),(R Z7728 u118 118),(R Z1656 u88 88)⟩,⟨(R u49 Z2544 49),Z6079,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3465,(R Z6740 u68 68),Z3465,Z3465⟩⟩,⟨⟨Z967,(R Z4856 u72 72),(R Z7237 u82 82),Z967⟩,⟨Z1928,(R Z5712 u36 36),Z7814,Z1928⟩,⟨(R u127 Z2849 127),(R (R Z6224 u82 82) u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3682,(R Z6844 u68 68),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3725,(R (R (R Z6875 u68 68) u108 108) u116 116),(R u1 Z15 1)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R Z4877 u72 72),(R Z7264 u82 82),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z1950,Z5738,(R Z7841 u116 116),Z1950⟩,⟨(R u49 Z2921 49),(R Z6276 u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z262,(R (R Z4016 u72 72) u102 102),(R Z6987 u108 108),Z262⟩,⟨(R u26 Z1296 26),Z5167,Z7577,(R u26 Z1296 26)⟩,⟨Z2144,(R (R Z5812 u48 48) u102 102),Z2144,Z2144⟩,⟨(R u127 Z3151 127),(R Z6558 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z4554 u36 36) u102 102),Z7075,(R u76 Z603 76)⟩,⟨Z1491,Z5289,(R Z7671 u118 118),Z1491⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z5990 u68 68),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3291 127),(R (R Z6679 u108 108) u116 116),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4769 u72 72),(R (R Z7165 u108 108) u118 118),(R u79 Z742 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5606,Z7753,(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2636 113),Z6139,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3547,(R (R (R Z6762 u68 68) u82 82) u118 118),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3765,Z6893,(R u1 Z36 1)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R Z4894 u48 48) u72 72),(R Z7282 u82 82),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2025,(R (R (R Z5757 u36 36) u48 48) u102 102),Z2025,Z2025⟩,⟨(R u26 Z2978 26),Z6407,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u79 Z346 79),Z4168,Z7008,(R u79 Z346 79)⟩,⟨(R u26 Z1314 26),Z5190,(R Z7602 u116 116),(R u26 Z1314 26)⟩,⟨Z2212,Z5830,Z2212,Z2212⟩,⟨Z3199,(R Z6590 u116 116),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z648 79),(R Z4604 u102 102),Z7111,(R u79 Z648 79)⟩,⟨Z1516,(R Z5434 u102 102),Z7691,Z1516⟩,⟨(R Z2501 u108 108),(R Z6015 u68 68),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3323,(R Z6706 u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4804 u72 72) u102 102),(R (R Z7183 u82 82) u108 108),(R u15 Z766 15)⟩,⟨Z1815,(R Z5656 u106 106),Z7772,Z1815⟩,⟨(R u49 Z2719 49),(R Z6171 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3613,(R Z6811 u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R Z6911 u82 82),(R u1 Z92 1)⟩,⟨(R u24 Z1188 24),Z5071,Z7344,(R u24 Z1188 24)⟩,⟨Z2073,(R Z5778 u36 36),Z2073,Z2073⟩,⟨(R u127 Z3049 127),Z6448,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z429,Z4326,Z7026,Z429⟩,⟨Z1393,Z5245,Z7619,Z1393⟩,⟨Z2300,(R Z5851 u106 106),Z2300,Z2300⟩,⟨(R Z3229 u118 118),Z6616,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z697,(R Z4652 u106 106),Z7129,Z697⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5463,(R Z7715 u116 116),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2529 113),Z6040,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3395,(R Z6727 u68 68),Z3395,Z3395⟩⟩,⟨⟨Z922,(R (R Z4839 u36 36) u72 72),(R Z7223 u82 82),Z922⟩,⟨Z1896,(R Z5679 u102 102),Z7799,Z1896⟩,⟨(R Z2779 u22 22),(R Z6207 u82 82),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3647,(R Z6830 u68 68),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3875,(R Z6969 u118 118),(R u1 Z201 1)⟩,⟨Z1251,Z5145,(R (R Z7395 u116 116) u118 118),Z1251⟩,⟨Z2121,(R Z5795 u102 102),Z2121,Z2121⟩,⟨Z3093,(R Z6523 u116 116),Z3093,Z3093⟩⟩,⟨⟨(R u76 Z496 76),(R Z4476 u36 36),(R Z7044 u82 82),(R u76 Z496 76)⟩,⟨Z1438,Z5266,Z7643,Z1438⟩,⟨Z2353,Z5915,Z2353,Z2353⟩,⟨(R u127 Z3254 127),(R Z6647 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z717,Z4708,Z7148,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5492 u106 106),Z7733,(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2548 49),Z6087,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,(R (R Z6745 u68 68) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z973,(R (R Z4860 u36 36) u72 72),(R (R Z7243 u82 82) u108 108),Z973⟩,⟨Z1932,(R Z5716 u36 36),(R Z7818 u108 108),Z1932⟩,⟨Z2859,(R Z6230 u82 82),Z2859,Z2859⟩,⟨Z3689,(R Z6848 u68 68),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3732,(R (R Z6879 u68 68) u118 118),(R u65 Z21 65)⟩,⟨Z1023,(R Z4881 u72 72),(R (R Z7269 u82 82) u116 116),Z1023⟩,⟨Z2002,Z5744,(R Z7845 u108 108),Z2002⟩,⟨(R u113 Z2943 113),(R Z6283 u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z273 u22 22),(R Z4032 u72 72),Z6992,(R Z273 u22 22)⟩,⟨(R u26 Z1300 26),(R Z5172 u106 106),(R Z7585 u116 116),(R u26 Z1300 26)⟩,⟨Z2148,(R Z5816 u102 102),Z2148,Z2148⟩,⟨(R u127 Z3162 127),(R Z6564 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R Z4564 u36 36) u106 106),Z7097,(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1496,(R Z5297 u106 106),Z7677,Z1496⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z5995 u68 68),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3295 127),(R Z6687 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4774 u36 36) u72 72),Z7169,(R u79 Z746 79)⟩,⟨(R Z1787 u36 36),(R (R Z5613 u36 36) u48 48),(R Z7757 u118 118),(R Z1787 u36 36)⟩,⟨Z2665,Z6148,Z2665,Z2665⟩,⟨Z3566,(R Z6771 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R Z6898 u116 116),(R u1 Z40 1)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R Z4900 u48 48) u72 72),(R (R Z7286 u82 82) u108 108),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨Z2030,(R Z5763 u36 36),Z2030,Z2030⟩,⟨Z2992,Z6414,Z2992,Z2992⟩⟩,⟨⟨(R u24 Z359 24),Z4180,Z7012,(R u24 Z359 24)⟩,⟨Z1366,(R Z5212 u36 36),Z7606,Z1366⟩,⟨(R Z2236 u108 108),Z5835,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3203,(R Z6595 u118 118),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z659 79),(R Z4612 u102 102),(R Z7116 u118 118),(R u79 Z659 79)⟩,⟨Z1530,Z5443,(R Z7695 u118 118),Z1530⟩,⟨(R Z2505 u108 108),(R (R Z6020 u68 68) u116 116),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3328,(R Z6711 u118 118),Z3328,Z3328⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4810 u72 72),(R Z7187 u82 82),(R u79 (R u76 Z790 76) 79)⟩,⟨(R (R Z1867 u68 68) u116 116),Z5661,(R Z7782 u108 108),(R (R Z1867 u68 68) u116 116)⟩,⟨(R u113 Z2744 113),(R Z6182 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,(R (R Z6815 u68 68) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3843,(R (R Z6915 u82 82) u118 118),(R u65 Z127 65)⟩,⟨(R u24 Z1192 24),Z5099,(R Z7351 u118 118),(R u24 Z1192 24)⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z5783 u36 36) u48 48),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u127 Z3057 127),(R Z6475 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4342 u106 106),(R Z7031 u116 116),(R u65 Z441 65)⟩,⟨(R u26 Z1398 26),(R Z5254 u48 48),(R (R Z7624 u108 108) u116 116),(R u26 Z1398 26)⟩,⟨Z2327,Z5856,Z2327,Z2327⟩,⟨(R u63 Z3237 63),(R Z6622 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z705,(R Z4664 u106 106),(R Z7134 u116 116),Z705⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5468 u36 36),(R Z7720 u116 116),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2533 113),Z6059,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3418,(R (R Z6731 u68 68) u82 82),Z3418,Z3418⟩⟩,⟨⟨Z949,(R Z4846 u72 72),(R Z7227 u82 82),Z949⟩,⟨(R Z1918 u102 102),Z5693,(R Z7803 u108 108),(R Z1918 u102 102)⟩,⟨(R u63 Z2823 63),(R (R Z6214 u82 82) u108 108),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3663,(R (R Z6834 u68 68) u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3880,Z6975,(R u65 Z225 65)⟩,⟨(R Z1282 u90 90),(R Z5149 u36 36),(R Z7429 u108 108),(R Z1282 u90 90)⟩,⟨(R Z2130 u106 106),(R (R Z5799 u102 102) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R (R Z3118 u108 108) u116 116),Z6534,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u15 Z529 15),Z4492,(R (R Z7048 u82 82) u108 108),(R u15 Z529 15)⟩,⟨Z1447,(R (R Z5270 u36 36) u106 106),(R Z7647 u108 108),Z1447⟩,⟨Z2357,(R Z5956 u68 68),Z2357,Z2357⟩,⟨(R u127 Z3258 127),(R Z6656 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z721,Z4724,(R Z7153 u108 108),Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5500,Z7740,(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2575 113),(R Z6095 u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3498,(R (R Z6749 u68 68) u82 82),Z3498,Z3498⟩⟩,⟨⟨Z980,(R (R (R Z4864 u36 36) u48 48) u72 72),(R Z7247 u82 82),Z980⟩,⟨Z1936,(R (R Z5721 u48 48) u102 102),(R Z7826 u108 108),Z1936⟩,⟨(R u24 Z2875 24),Z6244,(R u24 Z2875 24),(R u24 Z2875 24)⟩,⟨Z3694,(R Z6856 u68 68),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3738,(R (R Z6883 u68 68) u118 118),(R u65 Z25 65)⟩,⟨(R u86 Z1052 86),(R (R Z4886 u72 72) u106 106),(R (R Z7273 u82 82) u108 108),(R u86 Z1052 86)⟩,⟨Z2009,(R Z5749 u48 48),(R (R Z7849 u116 116) u118 118),Z2009⟩,⟨(R u113 Z2953 113),Z6290,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4048 u72 72),(R Z6996 u108 108),(R u15 Z308 15)⟩,⟨(R u26 Z1304 26),(R Z5176 u106 106),Z7593,(R u26 Z1304 26)⟩,⟨Z2152,(R Z5820 u106 106),Z2152,Z2152⟩,⟨(R u127 Z3166 127),Z6571,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4576 u36 36) u48 48),Z7101,(R u15 Z621 15)⟩,⟨(R u26 Z1501 26),Z5304,(R Z7681 u108 108),(R u26 Z1501 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6000 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3299 127),(R Z6692 u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4780 u48 48) u72 72),(R Z7173 u82 82),(R u79 Z750 79)⟩,⟨Z1796,(R Z5622 u102 102),(R Z7762 u108 108),Z1796⟩,⟨(R Z2671 u36 36),Z6156,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3577,(R Z6778 u68 68),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,(R Z6902 u82 82),(R u1 Z44 1)⟩,⟨Z1168,Z5060,(R (R (R Z7290 u82 82) u116 116) u118 118),Z1168⟩,⟨Z2046,(R (R Z5769 u36 36) u106 106),Z2046,Z2046⟩,⟨(R (R Z3014 u90 90) u106 106),(R Z6431 u108 108),(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u24 Z367 24),Z4208,Z7016,(R u24 Z367 24)⟩,⟨Z1375,Z5219,Z7611,Z1375⟩,⟨Z2241,(R (R Z5843 u48 48) u106 106),Z2241,Z2241⟩,⟨Z3215,Z6600,Z3215,Z3215⟩⟩,⟨⟨Z688,(R Z4624 u106 106),Z7120,Z688⟩,⟨(R u86 Z1540 86),Z5451,Z7704,(R u86 Z1540 86)⟩,⟨(R u49 Z2514 49),(R Z6026 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3353,(R Z6719 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4828 u36 36) u72 72),(R Z7215 u82 82),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1871,(R Z5666 u36 36),(R Z7790 u108 108),Z1871⟩,⟨Z2756,(R Z6194 u82 82),Z2756,Z2756⟩,⟨Z3633,(R Z6819 u68 68),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3860,Z6959,(R Z162 u12 12)⟩,⟨(R u24 Z1202 24),(R Z5131 u106 106),(R Z7374 u116 116),(R u24 Z1202 24)⟩,⟨Z2084,(R Z5787 u36 36),Z2084,Z2084⟩,⟨Z3068,Z6495,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z450 65),Z4362,(R Z7035 u116 116),(R u65 Z450 65)⟩,⟨(R u26 Z1409 26),(R Z5258 u36 36),(R Z7628 u118 118),(R u26 Z1409 26)⟩,⟨Z2338,Z5860,Z2338,Z2338⟩,⟨(R u63 Z3244 63),Z6628,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z709,(R Z4680 u48 48),Z7139,Z709⟩,⟨Z1645,(R Z5472 u36 36),(R (R Z7724 u108 108) u116 116),Z1645⟩,⟨(R u113 Z2540 113),Z6067,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,(R Z6736 u68 68),Z3456,Z3456⟩⟩,⟨⟨Z961,(R (R Z4852 u72 72) u106 106),(R Z7231 u82 82),Z961⟩,⟨Z1923,(R (R Z5708 u36 36) u102 102),(R (R Z7809 u108 108) u116 116),Z1923⟩,⟨(R u127 Z2840 127),(R Z6219 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3670,(R Z6838 u68 68),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3885,(R Z6979 u116 116),(R u65 Z233 65)⟩,⟨Z1287,(R Z5154 u36 36),Z7473,Z1287⟩,⟨Z2135,(R (R Z5803 u48 48) u102 102),Z2135,Z2135⟩,⟨(R (R Z3122 u108 108) u116 116),Z6540,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4512,(R Z7052 u82 82),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1470,(R Z5274 u36 36),Z7651,Z1470⟩,⟨Z2367,(R (R Z5963 u68 68) u82 82),Z2367,Z2367⟩,⟨(R u127 Z3263 127),(R Z6664 u116 116),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4756 u72 72),Z7157,(R u15 Z727 15)⟩,⟨(R Z1734 u36 36),Z5506,Z7744,(R Z1734 u36 36)⟩,⟨(R u49 Z2596 49),(R Z6103 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3506,(R (R Z6754 u68 68) u82 82),Z3506,Z3506⟩⟩,⟨⟨Z984,(R (R Z4868 u72 72) u102 102),(R (R Z7252 u82 82) u108 108),Z984⟩,⟨Z1940,(R Z5728 u48 48),(R (R Z7830 u116 116) u118 118),Z1940⟩,⟨(R (R Z2906 u116 116) u118 118),Z6256,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,⟨Z3701,(R (R Z6860 u68 68) u116 116),Z3701,Z3701⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33882 ok33882)
