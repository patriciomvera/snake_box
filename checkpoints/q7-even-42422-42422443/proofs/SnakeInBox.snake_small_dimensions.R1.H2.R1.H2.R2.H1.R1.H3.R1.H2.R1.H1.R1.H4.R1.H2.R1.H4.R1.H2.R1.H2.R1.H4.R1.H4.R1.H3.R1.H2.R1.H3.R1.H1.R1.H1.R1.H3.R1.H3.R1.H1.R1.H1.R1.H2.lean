import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s16473 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 122610043551804) (lf 57349) (lf 57349)) (node (lf 103916265447603) (lf 7785283620) (lf 103916265447603) (lf 103916265447603)) (lf 123709890961569) (lf 327704)) (node (node (lf 1206973497100812292) (lf 891787497707962376) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 68723839311931) (lf 909828287583830072) (lf 68723839311931) (lf 68723839311931)) (lf 68727329366109) (lf 9298140883638609985564)) (node (node (lf 10537361547) (lf 945837291111350284) (lf 10537361547) (lf 10537361547)) (lf 1679562) (lf 3490077) (lf 113263120072776)) (node (node (lf 1368103) (lf 972880883537641492) (lf 1368103) (lf 1368103)) (lf 9076798002144061472918) (lf 3539297) (lf 122610043125768))) (node (node (node (lf 2483134469) (lf 990900776048754758) (lf 2483134469) (lf 2483134469)) (node (lf 135801968418983) (lf 828753598149492774) (lf 135801968418983) (lf 135801968418983)) (lf 1639378441600868458) (lf 15033171992)) (node (node (lf 1187857) (lf 801715505026449416) (lf 1187857) (lf 1187857)) (node (lf 516143) (lf 118759873216572) (lf 516143) (lf 516143)) (lf 2105591) (lf 100059853537320)) (node (node (lf 103914654638229) (lf 118759872757772) (lf 103914654638229) (lf 103914654638229)) (lf 62127843434569) (lf 3162419) (lf 138552290541646)) (node (node (lf 102816082649227) (lf 118757188796436) (lf 102816082649227) (lf 102816082649227)) (lf 138003542139083) (lf 3408249) (lf 81370236092436))) (node (node (node (lf 13355835527) (lf 115455969452114) (lf 13355835527) (lf 13355835527)) (node (lf 66524279119897) (lf 972880885014036522) (lf 66524279119897) (lf 66524279119897)) (lf 2105585) (lf 10469310492)) (node (node (lf 14161240211) (lf 7748479262460251439112) (lf 14161240211) (lf 14161240211)) (node (lf 98530627489893313900199942) (lf 120954064437316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8658067553) (lf 13691682868)) (node (node (lf 1319055) (lf 81369229459476) (lf 1319055) (lf 1319055)) (lf 102158438020456222074355730) (lf 3260741) (lf 112163608395840)) (node (node (lf 16174669969) (lf 93466273333284) (lf 16174669969) (lf 16174669969)) (lf 6241869853) (lf 79167521751056) (lf 105014769303588))) (node (node (node (lf 109960357789828) (lf 6789068426640514777096) (lf 109960357789828) (lf 109960357789828)) (node (lf 138001394393267) (lf 846777889579302968) (lf 138001394393267) (lf 138001394393267)) (lf 66528440393785) (lf 8855247889082935050268)) (node (node (lf 5838675991) (lf 909801899304763400) (lf 5838675991) (lf 5838675991)) (lf 119310502125705) (lf 3326217) (lf 113262180548666)) (node (node (lf 4362346521) (lf 765693308298412052) (lf 4362346521) (lf 4362346521)) (lf 1761367) (lf 3342673) (lf 119860458618970)) (node (node (lf 31339638579237) (lf 103358656905252) (lf 31339638579237) (lf 31339638579237)) (lf 1008927827197264028) (lf 113259361976336) (lf 14966226980)))) (node (node (node (node (lf 1106053) (lf 115455096930372) (lf 1106053) (lf 1106053)) (node (lf 103366442524850) (lf 14496399396) (lf 103366442524850) (lf 103366442524850)) (lf 1153045214564941984) (lf 13690535960)) (node (node (lf 3154255887) (lf 74774038741000) (lf 3154255887) (lf 3154255887)) (node (lf 68723839311901) (lf 972892980581646392) (lf 68723839311901) (lf 68723839311901)) (lf 139105067049149) (lf 12214255656)) (node (node (lf 14698111123) (lf 101158828146700) (lf 14698111123) (lf 14698111123)) (lf 44535523139655) (lf 3178789) (lf 13422755912)) (node (node (lf 12215238823) (lf 118757188468756) (lf 12215238823) (lf 12215238823)) (lf 123159866687688) (lf 3244397) (lf 122604674252808))) (node (node (node (lf 4630814725) (lf 122608835002438) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651826838) (lf 945847186716393510) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1957999) (lf 100059853537304)) (node (node (lf 10805715081) (lf 828737102790721544) (lf 10805715081) (lf 10805715081)) (node (lf 11806208975238779568160) (lf 111056043720772) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 2056439) (lf 113254932676648)) (node (node (lf 846764701413228692) (lf 7785185292) (lf 846764701413228692) (lf 846764701413228692)) (lf 62127843434513) (lf 3359035) (lf 138552827412566)) (node (node (lf 102266259726474) (lf 765703198936973348) (lf 102266259726474) (lf 102266259726474)) (lf 120410684874907) (lf 3539321) (lf 81370236354580))) (node (node (node (lf 1122313) (lf 122610312216668) (lf 1122313) (lf 1122313)) (node (lf 66524279021593) (lf 6936804531906789441586) (lf 66524279021593) (lf 66524279021593)) (lf 8389599349) (lf 100066027552796)) (node (node (lf 3556974613) (lf 891787497708224520) (lf 3556974613) (lf 3556974613)) (node (lf 118211393167559) (lf 118760544305222) (lf 118211393167559) (lf 118211393167559)) (lf 8658034753) (lf 12080578612)) (node (node (lf 1564827) (lf 81371108507668) (lf 1564827) (lf 1564827)) (lf 14631461010) (lf 3227975) (lf 131955086458944)) (node (node (lf 1966224) (lf 97861903990820) (lf 1966224) (lf 1966224)) (lf 68725987057693) (lf 79172890460176) (lf 6375899172))) (node (node (node (lf 1006739467) (lf 7453151213295266594824) (lf 1006739467) (lf 1006739467)) (node (lf 102816351084699) (lf 846777892263657528) (lf 102816351084699) (lf 102816351084699)) (lf 1693419988264583224) (lf 112160655540252)) (node (node (lf 12282159239) (lf 74774039101448) (lf 12282159239) (lf 12282159239)) (lf 1663051) (lf 3326221) (lf 12483231802)) (node (node (lf 6510092321) (lf 6936804515414115024916) (lf 6510092321) (lf 6510092321)) (lf 12618104422856248573974) (lf 3424599) (lf 1135030265090900064)) (node (node (lf 29140480991253) (lf 108856349327396) (lf 29140480991253) (lf 29140480991253)) (lf 1826911) (lf 79172890787856) (lf 93464864260138)))) (node (node (node (node (lf 1204359) (lf 7248535620) (lf 1204359) (lf 1204359)) (node (lf 93696104730989123407855638) (lf 765703200681836582) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 13060808272824844697634) (lf 12214255640)) (node (node (lf 9731956875) (lf 747672310303211528) (lf 9731956875) (lf 9731956875)) (node (lf 139100906021021) (lf 118759604715576) (lf 139100906021021) (lf 139100906021021)) (lf 1153060609606779068) (lf 1671208)) (node (node (lf 8043618171440365453450) (lf 7784923148) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 131405532717255) (lf 3309861) (lf 14631403610)) (node (node (lf 22542605918217) (lf 891794097865015316) (lf 22542605918217) (lf 22542605918217)) (lf 15034163400) (lf 3375473) (lf 12818350092))) (node (node (node (lf 2617319431) (lf 14496292944) (lf 2617319431) (lf 2617319431)) (node (lf 35737953558569) (lf 118758396756006) (lf 35737953558569) (lf 35737953558569)) (lf 16175194319) (lf 123151745286168)) (node (node (lf 5570453523) (lf 7748461248061741924360) (lf 5570453523) (lf 5570453523)) (node (lf 11806492703664705568800) (lf 7248412740) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 2023663) (lf 123158993305640)) (node (node (lf 990895282853224596) (lf 120960775323660) (lf 990895282853224596) (lf 990895282853224596)) (lf 62128917192721) (lf 3440961) (lf 138553095848026)) (node (node (lf 11745452199) (lf 909818389160312868) (lf 11745452199) (lf 11745452199)) (lf 9224371956933029675162) (lf 3416479) (lf 1004418175557320724))) (node (node (node (lf 40134926082057) (lf 12818743404) (lf 40134926082057) (lf 40134926082057)) (node (lf 1531963) (lf 828760195756130354) (lf 1531963) (lf 1531963)) (lf 2023543) (lf 13691486236)) (node (node (lf 810733704834072708) (lf 118756383162376) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 117661167575174) (lf 118761349333072) (lf 117661167575174) (lf 117661167575174)) (lf 17249050865) (lf 113261912113206)) (node (node (lf 1826959) (lf 747678906567671828) (lf 1826959) (lf 1826959)) (lf 6241804309) (lf 3244363) (lf 1008918480139583560)) (node (node (lf 92487031319405306755432466) (lf 101159633616932) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 123709890977949) (lf 918820095554453520) (lf 115455096930340))) (node (node (node (lf 5033517067) (lf 8117233999950018412552) (lf 5033517067) (lf 5033517067)) (node (lf 7010609527555859234970) (lf 118759604387896) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 8389615707) (lf 927853683893977116)) (node (node (lf 10330428896601853558792) (lf 945830696323792904) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 120410416455883) (lf 3490065) (lf 13825065024)) (node (node (lf 123156108116112) (lf 828743700665794580) (lf 123156108116112) (lf 123156108116112)) (lf 135804250415303) (lf 3490139) (lf 12818571332)) (node (node (lf 64325524332597) (lf 14496071716) (lf 64325524332597) (lf 64325524332597)) (lf 778319) (lf 9298059812248247402512) (lf 97862910869554)))) (node (node (node (node (lf 1409359877) (lf 108858027147334) (lf 1409359877) (lf 1409359877)) (node (lf 101717107859607) (lf 828753596270444582) (lf 101717107859607) (lf 101717107859607)) (lf 7315742795) (lf 1671192)) (node (node (lf 11745222795) (lf 6936741458422261956616) (lf 11745222795) (lf 11745222795)) (node (lf 138551150149788) (lf 103359462277180) (lf 138551150149788) (lf 138551150149788)) (lf 1007735) (lf 15033172008)) (node (node (lf 85837127663781805736280084) (lf 97864319909900) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 999912930287337614) (lf 3162411) (lf 16913105020)) (node (node (lf 1400875) (lf 972892978165727252) (lf 1400875) (lf 1400875)) (lf 104576584825608357357895706) (lf 3539313) (lf 14967046156))) (node (node (node (lf 10134560903) (lf 7248535632) (lf 10134560903) (lf 10134560903)) (node (lf 66524279136297) (lf 6936804527508742930474) (lf 66524279136297) (lf 66524279136297)) (lf 70926084186193) (lf 113263388508184)) (node (node (lf 14161191059) (lf 828737106011947016) (lf 14161191059) (lf 14161191059)) (node (lf 680003) (lf 115456506216516) (lf 680003) (lf 680003)) (lf 9445859000902036996286) (lf 13691633710)) (node (node (lf 188431) (lf 846758097832935444) (lf 188431) (lf 188431)) (lf 12396716473473078771728) (lf 3547567) (lf 16107110512)) (node (node (lf 16040452263) (lf 801734195516096548) (lf 16040452263) (lf 16040452263)) (lf 6510321755) (lf 3441023) (lf 81371108990996))) (node (node (node (lf 110510650499205) (lf 74771354189832) (lf 110510650499205) (lf 110510650499205)) (node (lf 32439015923739) (lf 118759201833010) (lf 32439015923739) (lf 32439015923739)) (lf 8121147447) (lf 123155772080156)) (node (node (lf 810733704834072708) (lf 972886380290555912) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 40136939708425) (lf 118761349611602) (lf 40136939708425) (lf 40136939708425)) (lf 3162371) (lf 12214796342)) (node (node (lf 2214830097) (lf 747678909788897300) (lf 2214830097) (lf 2214830097)) (lf 7852499013) (lf 3490127) (lf 1008923977966157910)) (node (node (lf 102266662445202) (lf 118759604289572) (lf 102266662445202) (lf 102266662445202)) (lf 139103322218701) (lf 79172890591248) (lf 122610311200804))) (node (node (node (lf 13624369291) (lf 801715503818375176) (lf 13624369291) (lf 13624369291)) (node (lf 9224227823600260169882) (lf 7748524324844804292664) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16980598971) (lf 1080976071224852508)) (node (node (lf 3959660571) (lf 74774576201736) (lf 3959660571) (lf 3959660571)) (lf 981897982156300426) (lf 3424537) (lf 16107044928)) (node (node (lf 417827) (lf 828743702544842772) (lf 417827) (lf 417827)) (lf 135804116066455) (lf 3440993) (lf 891787499385962504)) (node (node (lf 33538661720085) (lf 108857020432420) (lf 33538661720085) (lf 33538661720085)) (lf 1827023) (lf 10469212184) (lf 118760075100216))))) (node (node (node (node (node (lf 90119) (lf 108858027065412) (lf 90119) (lf 90119)) (node (lf 101716973740181) (lf 118761349333028) (lf 101716973740181) (lf 101716973740181)) (lf 141302345474209) (lf 100059182333976)) (node (node (lf 1206980094170578948) (lf 909801896485879816) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 68723570860061) (lf 118759604486200) (lf 68723570860061) (lf 68723570860061)) (lf 68727329366077) (lf 9298167905236374257692)) (node (node (lf 12550643867) (lf 118757188075532) (lf 12550643867) (lf 12550643867)) (lf 14765629642) (lf 3359007) (lf 119860189937736)) (node (node (lf 30239724216359) (lf 846758101054357524) (lf 30239724216359) (lf 30239724216359)) (lf 9076798001593970114710) (lf 3309923) (lf 1004423672310235144))) (node (node (node (lf 4630618117) (lf 1004423676470984774) (lf 4630618117) (lf 4630618117)) (node (lf 7010591510958326464662) (lf 828753598686363686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 200118633341034) (lf 16107044888)) (node (node (lf 44531361882121) (lf 972875385174114312) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564859) (lf 108857020432452) (lf 1564859) (lf 1564859)) (lf 2105583) (lf 100063611633704)) (node (node (lf 121506840682645) (lf 5369266188) (lf 121506840682645) (lf 121506840682645)) (lf 44535523123217) (lf 3309875) (lf 119861129461846)) (node (node (lf 12483674283) (lf 118757188861972) (lf 12483674283) (lf 12483674283)) (lf 121510733373595) (lf 3424633) (lf 122605478903828))) (node (node (node (lf 11208417415) (lf 115456506323026) (lf 11208417415) (lf 11208417415)) (node (lf 35737953443865) (lf 93463857627178) (lf 35737953443865) (lf 35737953443865)) (lf 7852679251) (lf 112160655343644)) (node (node (lf 14161436819) (lf 972880882732335112) (lf 14161436819) (lf 14161436819)) (node (lf 98531217785703672605851654) (lf 118760544010310) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8658067521) (lf 119858847760436)) (node (node (lf 1826977) (lf 945837291111481364) (lf 1826977) (lf 1826977)) (lf 14631485651) (lf 3293509) (lf 109959216431168)) (node (node (lf 1425552) (lf 828760191729549348) (lf 1425552) (lf 1425552)) (lf 68725718605853) (lf 9663873040) (lf 122607492284452))) (node (node (node (lf 109960827576454) (lf 6936642379230459625480) (lf 109960827576454) (lf 109960827576454)) (node (lf 103916399583387) (lf 7453331383668640809016) (lf 103916399583387) (lf 103916399583387)) (lf 70926621122617) (lf 918834390011133980)) (node (node (lf 5838921751) (lf 945830694042075144) (lf 5838921751) (lf 5838921751)) (lf 13490512009) (lf 3178765) (lf 117660227125306)) (node (node (lf 6509830169) (lf 6789203541226405904404) (lf 6509830169) (lf 6509830169)) (lf 12618104422856248672326) (lf 3162451) (lf 1135026966556016730)) (node (node (lf 64325255864371) (lf 103359462211620) (lf 64325255864371) (lf 64325255864371)) (lf 1135030266232520860) (lf 123154966773776) (lf 91265841004582)))) (node (node (node (node (lf 1138821) (lf 14496292932) (lf 1138821) (lf 1138821)) (node (lf 103366241173652) (lf 14496464932) (lf 103366241173652) (lf 103366241173652)) (lf 1153045214564909216) (lf 8053391384)) (node (node (lf 5301739535) (lf 74774575611912) (lf 5301739535) (lf 5301739535)) (node (lf 68723570810909) (lf 8117513249515194957880) (lf 68723570810909) (lf 68723570810909)) (lf 141304224522429) (lf 12482723880)) (node (node (lf 12550627467) (lf 4563697676) (lf 12550627467) (lf 12550627467)) (lf 100949364644900102929465358) (lf 3195173) (lf 138551887888456)) (node (node (lf 11678310534) (lf 990873288056537108) (lf 11678310534) (lf 11678310534)) (lf 15034163414) (lf 3309933) (lf 105013292728332))) (node (node (node (lf 10000343173) (lf 111057050402890) (lf 10000343173) (lf 10000343173)) (node (lf 9076653868811560468630) (lf 118758396428326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7584211023) (lf 100063611633688)) (node (node (lf 87970662170760) (lf 7305739390291907379208) (lf 87970662170760) (lf 87970662170760)) (node (lf 11806492703664705601592) (lf 115454224498756) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 2056431) (lf 8053588008)) (node (node (lf 990879889489084564) (lf 14496169996) (lf 990879889489084564) (lf 990879889489084564)) (lf 62128917192777) (lf 3350935) (lf 123159932829786)) (node (node (lf 1433647) (lf 828753594659684388) (lf 1433647) (lf 1433647)) (lf 138003407855771) (lf 3187075) (lf 891794096455729172))) (node (node (node (lf 22541666230281) (lf 14496399455) (lf 22541666230281) (lf 22541666230281)) (node (lf 12416630964) (lf 828760192534904882) (lf 12416630964) (lf 12416630964)) (lf 8121131061) (lf 102265050841116)) (node (node (lf 3557007381) (lf 909801896486141960) (lf 3557007381) (lf 3557007381)) (node (lf 118211393151111) (lf 118760812445770) (lf 118211393151111) (lf 118211393151111)) (lf 8657969249) (lf 138550545711156)) (node (node (lf 1826971) (lf 81371645378580) (lf 1826971) (lf 1826971)) (lf 119861130453138) (lf 3293511) (lf 13691191360)) (node (node (lf 1466419) (lf 118759201587236) (lf 1466419) (lf 1466419)) (lf 8389369885) (lf 85771570872336) (lf 14965833764))) (node (node (node (lf 1812045835) (lf 666607517010395144) (lf 1812045835) (lf 1812045835)) (node (lf 138001260109995) (lf 846777892800528440) (lf 138001260109995) (lf 138001260109995)) (lf 1693423836756623416) (lf 1008892084880932892)) (node (node (lf 14429642887) (lf 74774575972360) (lf 14429642887) (lf 14429642887)) (lf 12175328519692063694914) (lf 3375377) (lf 138550948364346)) (node (node (lf 10805813393) (lf 828743699860488212) (lf 10805813393) (lf 10805813393)) (lf 119311441748167) (lf 3490135) (lf 131955086524528)) (node (node (lf 64324987412517) (lf 111055641018404) (lf 64324987412517) (lf 64324987412517)) (lf 794719) (lf 918844284810625040) (lf 1004423674591936554)))) (node (node (node (node (lf 1204363) (lf 7785406532) (lf 1204363) (lf 1204363)) (node (lf 93696104730989123407757334) (lf 801732000922091558) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 6912794663) (lf 12482723864)) (node (node (lf 9731956871) (lf 747672312182259720) (lf 9731956871) (lf 9731956871)) (node (lf 139100905971869) (lf 118759604781112) (lf 139100905971869) (lf 139100905971869)) (lf 139104999932092) (lf 13825065000)) (node (node (lf 1286173) (lf 828753594659684364) (lf 1286173) (lf 1286173)) (lf 113813078204559) (lf 3326245) (lf 15034056800)) (node (node (lf 31338833174537) (lf 909808496374530068) (lf 31338833174537) (lf 31338833174537)) (lf 1794139) (lf 3457393) (lf 6375899148))) (node (node (node (lf 4764803079) (lf 14967046224) (lf 4764803079) (lf 4764803079)) (node (lf 35737953558553) (lf 118758396821542) (lf 35737953558553) (lf 35737953558553)) (lf 16175194287) (lf 8053587992)) (node (node (lf 10134659219) (lf 972878683709046792) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 7785283652) (lf 565315) (lf 565315)) (lf 2023647) (lf 13691191336)) (node (node (lf 270359) (lf 14496464908) (lf 270359) (lf 270359)) (lf 12396716473473078771784) (lf 3473729) (lf 131956428636256)) (node (node (lf 11745452175) (lf 91264834125860) (lf 11745452175) (lf 11745452175)) (lf 9224371956933029609626) (lf 3473789) (lf 118757188689940))) (node (node (node (lf 79791760533807327459983364) (lf 666607512983797768) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 33539064487979) (lf 846774594265645106) (lf 33539064487979) (lf 33539064487979)) (lf 8121147507) (lf 113260167282716)) (node (node (lf 85771907383428) (lf 990866690986770440) (lf 85771907383428) (lf 85771907383428)) (node (lf 117661570228358) (lf 14496399440) (lf 117661570228358) (lf 117661570228358)) (lf 17249050849) (lf 117659958689846)) (node (node (lf 8191210140627507527822) (lf 747678907372978196) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 7852417093) (lf 3293515) (lf 1080976074177642568)) (node (node (lf 102816619602099) (lf 909828284765110308) (lf 102816619602099) (lf 102816619602099)) (lf 139103053766861) (lf 9664004112) (lf 122609640030244))) (node (node (node (lf 11476787339) (lf 666607518889443336) (lf 11476787339) (lf 11476787339)) (node (lf 9224227824150620029098) (lf 990893079265837112) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 8389615675) (lf 963882480913006620)) (node (node (lf 10330428900450345598984) (lf 118756383490056) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 113813212455051) (lf 3522833) (lf 14362001472)) (node (node (lf 303139) (lf 7748461254658811691028) (lf 303139) (lf 303139)) (lf 119311441649815) (lf 3318163) (lf 14497079391)) (node (node (lf 31339638464533) (lf 120952453627940) (lf 31339638464533) (lf 31339638464533)) (lf 1843423) (lf 927853683088670736) (lf 122610043469874)))) (node (node (node (node (lf 2483101701) (lf 945864779774967878) (lf 2483101701) (lf 2483101701)) (node (lf 135802102669479) (lf 7748461264554416341030) (lf 135802102669479) (lf 135802102669479)) (lf 7315742763) (lf 13825064984)) (node (node (lf 13892706443) (lf 765686708007419912) (lf 13892706443) (lf 13892706443)) (node (lf 532543) (lf 118759872823356) (lf 532543) (lf 532543)) (lf 974959) (lf 16107044904)) (node (node (lf 103914386186389) (lf 846777889042399244) (lf 103914386186389) (lf 103914386186389)) (lf 1071978770998050958) (lf 3359023) (lf 123159127523406)) (node (node (lf 10994736881380318601250) (lf 8117513229723985657876) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 121510733439179) (lf 3277173) (lf 122610311200780))) (node (node (node (lf 11208302727) (lf 7785406544) (lf 11208302727) (lf 11208302727)) (node (lf 66524279136281) (lf 828755794488393770) (lf 66524279136281) (lf 66524279136281)) (lf 1657395039200723052) (lf 123158993305624)) (node (node (lf 12013723795) (lf 846751501300236296) (lf 12013723795) (lf 12013723795)) (node (lf 1459205866317692932) (lf 120960775323716) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 2105473) (lf 123156980039726)) (node (node (lf 86441664369572614215221262) (lf 81368424153108) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 12396716473473078722576) (lf 3178821) (lf 138554572243056)) (node (node (lf 131403384971431) (lf 828755793682972708) (lf 131403384971431) (lf 131403384971431)) (lf 68725987057755) (lf 10469269532) (lf 81371645599764))) (node (node (node (lf 79174032212100) (lf 118756382703624) (lf 79174032212100) (lf 79174032212100)) (node (lf 94905178124558541550665754) (lf 97864320155698) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7986667575) (lf 131951865233436)) (node (node (lf 98966516703364) (lf 891787500795248648) (lf 98966516703364) (lf 98966516703364)) (node (lf 44535120453641) (lf 990907374527807570) (lf 44535120453641) (lf 44535120453641)) (lf 3187075) (lf 12482773050)) (node (node (lf 4362346525) (lf 6789167512429386874900) (lf 4362346525) (lf 4362346525)) (lf 6241689621) (lf 3178833) (lf 117661435363414)) (node (node (lf 102266796662930) (lf 990893079265738788) (lf 102266796662930) (lf 102266796662930)) (lf 123709890863261) (lf 98965710602256) (lf 12818677796))) (node (node (node (lf 13624500363) (lf 828737101985251336) (lf 13624500363) (lf 13624500363)) (node (lf 1548349) (lf 972886383511781432) (lf 1548349) (lf 1548349)) (lf 16846119099) (lf 112160655999004)) (node (node (lf 6107144219) (lf 81366276538380) (lf 6107144219) (lf 6107144219)) (lf 113263389532298) (lf 3490073) (lf 983104)) (node (node (lf 1315073083908046852) (lf 828743703081713684) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 9076798002144061571270) (lf 3473761) (lf 74773166686216)) (node (node (lf 64325524299813) (lf 108859436351524) (lf 64325524299813) (lf 64325524299813)) (lf 1843297) (lf 85766202163224) (lf 122610043519032))))) (node (node (node (node (node (lf 155659) (lf 5369266239) (lf 155659) (lf 155659)) (node (lf 103915996995733) (lf 115456506216484) (lf 103915996995733) (lf 103915996995733)) (lf 1153045214564942040) (lf 4295295000)) (node (node (lf 1206980094371930116) (lf 74772159692808) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 35738221977629) (lf 101162318168120) (lf 35738221977629) (lf 35738221977629)) (lf 114852675792889672658419804) (lf 11677319208)) (node (node (lf 14698127515) (lf 81371645247500) (lf 14698127515) (lf 14698127515)) (lf 1802445) (lf 3440927) (lf 123158724870216)) (node (node (lf 88858040197222780681601030) (lf 81369229721620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 123709622509769) (lf 3342691) (lf 74774039224328))) (node (node (node (lf 2483200005) (lf 108858899685446) (lf 2483200005) (lf 2483200005)) (node (lf 9076653869361651925158) (lf 972880884745601062) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 200119438647402) (lf 983064)) (node (node (lf 10035389081661512728584) (lf 801715508247674888) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 1564855) (lf 118760543928388) (lf 1564855) (lf 1564855)) (lf 2105567) (lf 109955995140136)) (node (node (lf 121508719763613) (lf 115454224400396) (lf 121508719763613) (lf 121508719763613)) (lf 62128917192783) (lf 3326259) (lf 123159664394326)) (node (node (lf 11678343306) (lf 990873289667346452) (lf 11678343306) (lf 11678343306)) (lf 138003542139035) (lf 3449251) (lf 860280997248581652))) (node (node (node (lf 13355901063) (lf 122609640308818) (lf 13355901063) (lf 13355901063)) (node (lf 66524816023593) (lf 118758664863786) (lf 66524816023593) (lf 66524816023593)) (lf 7852679219) (lf 95667980976156)) (node (node (lf 1220629) (lf 846751503984590856) (lf 1220629) (lf 1220629)) (node (lf 98531217821732469624815622) (lf 108859436433478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8658034801) (lf 123157382692916)) (node (node (lf 1269911) (lf 118757188206612) (lf 1269911) (lf 1269911)) (lf 119861130453138) (lf 3342661) (lf 113263388508224)) (node (node (lf 1966254) (lf 846774590507466788) (lf 1966254) (lf 1966254)) (lf 8389402717) (lf 79169132363792) (lf 122608163455012))) (node (node (node (lf 109960827576452) (lf 666607516205088776) (lf 109960827576452) (lf 109960827576452)) (node (lf 138001394393259) (lf 846777890384609336) (lf 138001394393259) (lf 138001394393259)) (lf 1693423836756623476) (lf 918836589034422300)) (node (node (lf 12282159251) (lf 118756383260680) (lf 12282159251) (lf 12282159251)) (lf 14564270217) (lf 3244301) (lf 123157785346106)) (node (node (lf 4362346513) (lf 801722102096216084) (lf 4362346513) (lf 4362346513)) (lf 12617996332616565440534) (lf 3359063) (lf 1080987069562355808)) (node (node (lf 33538661834789) (lf 118759872757796) (lf 33538661834789) (lf 33538661834789)) (lf 1135028616763637916) (lf 131951059927056) (lf 122610043371558)))) (node (node (node (node (lf 1204357) (lf 14967046212) (lf 1204357) (lf 1204357)) (node (lf 103366442524820) (lf 120954064437284) (lf 103366442524820) (lf 103366442524820)) (lf 876647) (lf 11677319192)) (node (node (lf 3154239499) (lf 6936723444023752441864) (lf 3154239499) (lf 3154239499)) (node (lf 103916399665309) (lf 945857084602859576) (lf 103916399665309) (lf 103916399665309)) (lf 140754468946140) (lf 524328)) (node (node (lf 14698111115) (lf 5369004044) (lf 14698111115) (lf 14698111115)) (lf 100949364644900102929432590) (lf 3227941) (lf 13826097230)) (node (node (lf 12215181446) (lf 81371645640724) (lf 12215181446) (lf 12215181446)) (lf 14564376776) (lf 3342701) (lf 12818087948))) (node (node (node (lf 9933226117) (lf 1004423676739420234) (lf 9933226117) (lf 9933226117)) (node (lf 1515577) (lf 91267250290726) (lf 1515577) (lf 1515577)) (lf 7584210991) (lf 109955995140120)) (node (node (lf 1204243) (lf 7453313342881852227592) (lf 1204243) (lf 1204243)) (node (lf 96718788228421268288241696) (lf 14496170052) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 2056415) (lf 112163608395816)) (node (node (lf 990895282853224602) (lf 118761349333004) (lf 990895282853224602) (lf 990895282853224602)) (lf 53331750363153) (lf 3375425) (lf 131956025983066)) (node (node (lf 11142328850567594852366) (lf 846767993437601828) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 138003407790235) (lf 3219847) (lf 81370236452884))) (node (node (node (lf 40133852274697) (lf 14496464991) (lf 40133852274697) (lf 40133852274697)) (node (lf 1515702) (lf 828760193340211250) (lf 1515702) (lf 1515702)) (lf 8389566517) (lf 10469507100)) (node (node (lf 99516339626131) (lf 74772159954952) (lf 99516339626131) (lf 99516339626131)) (node (lf 117661570236615) (lf 972892981789605962) (lf 117661570236615) (lf 117661570236615)) (lf 8657969217) (lf 12214337590)) (node (node (lf 1237135) (lf 6789149498030877360148) (lf 1237135) (lf 1237135)) (lf 6241804357) (lf 3342663) (lf 1080987063388209216)) (node (node (lf 92487031319406406334308386) (lf 97864319909924) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 123709890977997) (lf 702640711002193936) (lf 108858027065380))) (node (node (node (lf 2885787659) (lf 7748299118475156291592) (lf 2885787659) (lf 2885787659)) (node (lf 138001260109979) (lf 101160439021624) (lf 138001260109979) (lf 138001260109979)) (lf 1693423836756607032) (lf 918844285615931420)) (node (node (lf 14429905047) (lf 972892977360420872) (lf 14429905047) (lf 14429905047)) (lf 12175328513094792527882) (lf 3440913) (lf 13422362688)) (node (node (lf 15100813469) (lf 7305739396888977145876) (lf 15100813469) (lf 15100813469)) (lf 135804250415315) (lf 3359067) (lf 138552156323960)) (node (node (lf 64324987412501) (lf 5369266212) (lf 64324987412501) (lf 64324987412501)) (lf 778331) (lf 7896107262643771342864) (lf 105014769909802)))) (node (node (node (node (lf 80273610948740) (lf 14966227012) (lf 80273610948740) (lf 80273610948740)) (node (lf 101717107957927) (lf 6936804525309719674918) (lf 101717107957927) (lf 101717107957927)) (lf 1974473) (lf 524312)) (node (node (lf 11745239183) (lf 747672312719130632) (lf 11745239183) (lf 11745239183)) (node (lf 103916332548252) (lf 990893080876646456) (lf 103916332548252) (lf 103916332548252)) (lf 140754468700348) (lf 14362001448)) (node (node (lf 51131384569877) (lf 93463052107788) (lf 51131384569877) (lf 51131384569877)) (lf 131405532717199) (lf 3162407) (lf 16107798640)) (node (node (lf 31338833158153) (lf 118757188567060) (lf 31338833158153) (lf 31338833158153)) (lf 67626206978131) (lf 3482023) (lf 108858027065356))) (node (node (node (lf 4765048839) (lf 120952655151184) (lf 4765048839) (lf 4765048839)) (node (lf 66524816023607) (lf 801734196724121642) (lf 66524816023607) (lf 66524816023607)) (lf 16040714415) (lf 112163608395800)) (node (node (lf 10403094675) (lf 8117396129536604045320) (lf 10403094675) (lf 10403094675)) (node (lf 581699) (lf 118761349333060) (lf 581699) (lf 581699)) (lf 1958111) (lf 11677466670)) (node (node (lf 221207) (lf 801722100888141844) (lf 221207) (lf 221207)) (lf 12396644407632502259728) (lf 3506497) (lf 15033368672)) (node (node (lf 16040452267) (lf 91266713174052) (lf 16040452267) (lf 16040452267)) (lf 9224371956382669815962) (lf 3359103) (lf 122610043224084))) (node (node (node (lf 79791760605864921497911300) (lf 74769206706184) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33539064422427) (lf 97861904138290) (lf 33539064422427) (lf 33539064422427)) (lf 8121147495) (lf 117658213859356)) (node (node (lf 98966516703378) (lf 74774039003144) (lf 98966516703378) (lf 98966516703378)) (node (lf 1646665) (lf 14496464976) (lf 1646665) (lf 1646665)) (lf 17248952545) (lf 123157516910646)) (node (node (lf 1318945) (lf 7748380189865518874644) (lf 1318945) (lf 1318945)) (lf 5570600981) (lf 3342667) (lf 1008919579919646798)) (node (node (lf 100617462112403) (lf 101160438923300) (lf 100617462112403) (lf 100617462112403)) (lf 121510733389981) (lf 79169132494864) (lf 14496292900))) (node (node (node (lf 13624270987) (lf 666607519426314248) (lf 13624270987) (lf 13624270987)) (node (lf 9224227824150620029082) (lf 101162318069816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 8255135803) (lf 981896879422521372)) (node (node (lf 10330428900450345582600) (lf 118756383555592) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 120410282221707) (lf 3375385) (lf 14630469696)) (node (node (lf 319523) (lf 972878684514353172) (lf 319523) (lf 319523)) (lf 135804116164807) (lf 3375457) (lf 74773166325768)) (node (node (lf 64325255864357) (lf 7248314404) (lf 64325255864357) (lf 64325255864357)) (lf 1827035) (lf 1008918476381487120) (lf 122607492825138)))) (node (node (node (node (lf 4630585349) (lf 118760544133190) (lf 4630585349) (lf 4630585349)) (node (lf 135802102669463) (lf 972878685722312742) (lf 135802102669463) (lf 135802102669463)) (lf 7181262891) (lf 14362001432)) (node (node (lf 13892706439) (lf 972870987127537672) (lf 13892706439) (lf 13892706439)) (node (lf 516155) (lf 891816085681651772) (lf 516155) (lf 516155)) (lf 115457138689183988937637950) (lf 983080)) (node (node (lf 121506572230805) (lf 101159633616908) (lf 121506572230805) (lf 121506572230805)) (lf 1071978770998018190) (lf 3440943) (lf 131955220676686)) (node (node (lf 10994736874783047434250) (lf 945837293393559572) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 138003542139091) (lf 3252619) (lf 12818743308))) (node (node (node (lf 13355786375) (lf 118761349439570) (lf 13355786375) (lf 13355786375)) (node (lf 35737953542169) (lf 828755795293700138) (lf 35737953542169) (lf 35737953542169)) (lf 1657395039200723024) (lf 131955086458904)) (node (node (lf 14161207443) (lf 7305757404690416893960) (lf 14161207443) (lf 14161207443)) (node (lf 1630279) (lf 14496399428) (lf 1630279) (lf 1630279)) (lf 8658067577) (lf 12080119860)) (node (node (lf 1319067) (lf 891794094777729044) (lf 1319067) (lf 1319067)) (lf 1728595) (lf 3195205) (lf 16912449656)) (node (node (lf 131403384971407) (lf 93463052107812) (lf 131403384971407) (lf 131403384971407)) (lf 53332555816989) (lf 10469531676) (lf 81371645861908))) (node (node (node (lf 900799099506311300) (lf 666607514057605128) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103916399648939) (lf 118759202127922) (lf 103916399648939) (lf 103916399648939)) (lf 16577650871) (lf 10469965852)) (node (node (lf 1237015) (lf 909801896888844296) (lf 1237015) (lf 1237015)) (node (lf 44535120437257) (lf 120960775520348) (lf 44535120437257) (lf 44535120437257)) (lf 3318163) (lf 109963645616186)) (node (node (lf 6509830173) (lf 6936741465019331723284) (lf 6509830173) (lf 6509830173)) (lf 7852498965) (lf 3211601) (lf 1135024767532761174)) (node (node (lf 1482805) (lf 101162317971492) (lf 1482805) (lf 1482805)) (lf 139103322218653) (lf 109960827043856) (lf 7248535588))) (node (node (node (lf 909820593553129611) (lf 846751500763168776) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 35738222026805) (lf 891813889074315320) (lf 35738222026805) (lf 35738222026805)) (lf 138555311210682) (lf 1135019266753396764)) (node (node (lf 6107389979) (lf 846758097832804364) (lf 6107389979) (lf 6107389979)) (lf 119860459298954) (lf 3391773) (lf 16912449600)) (node (node (lf 10773132748219717271556) (lf 846758098370002964) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 8191327264458147414166) (lf 3490145) (lf 945830694914506760)) (node (node (lf 64325524299797) (lf 111058459639844) (lf 64325524299797) (lf 64325524299797)) (lf 12987084341976450695200) (lf 112160655245336) (lf 103360468910140))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6375997508) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103916265447573) (lf 120960775323684) (lf 103916265447573) (lf 103916265447573)) (lf 1013431976714764448) (lf 109955994943512)) (node (node (lf 1171471) (lf 118756382900232) (lf 1171471) (lf 1171471)) (node (lf 68723839311925) (lf 101162855039032) (lf 68723839311925) (lf 68723839311925)) (lf 114852675792889672658288700) (lf 12080021544)) (node (node (lf 12550627475) (lf 91262015537164) (lf 12550627475) (lf 12550627475)) (lf 1695823) (lf 3490079) (lf 131954818023496)) (node (node (lf 88859811084653856798556166) (lf 945837291111743508) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 123159866687688) (lf 3178861) (lf 74774576095240))) (node (node (node (lf 4630683653) (lf 108859436556358) (lf 4630683653) (lf 4630683653)) (node (lf 9076653869361651925142) (lf 91264834371622) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 200119438671981) (lf 16912449560)) (node (node (lf 9731956873) (lf 6936804508817045258248) (lf 9731956873) (lf 9731956873)) (node (lf 1564847) (lf 108859436351556) (lf 1564847) (lf 1564847)) (lf 2105535) (lf 13690732584)) (node (node (lf 121508719730837) (lf 14496071692) (lf 121508719730837) (lf 121508719730837)) (lf 53331750412305) (lf 3359031) (lf 131955757547606)) (node (node (lf 12483649674) (lf 81371645968404) (lf 12483649674) (lf 12483649674)) (lf 138003407855819) (lf 3506553) (lf 1004400583371014164))) (node (node (node (lf 13356032135) (lf 120960775348316) (lf 13356032135) (lf 13356032135)) (node (lf 66524816023577) (lf 93466273546282) (lf 66524816023577) (lf 66524816023577)) (lf 7718199347) (lf 98966515908636)) (node (node (lf 1946361877) (lf 846751504521461768) (lf 1946361877) (lf 1946361877)) (node (lf 98531217821735768159698950) (lf 972892981521170502) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8658034785) (lf 131953475846196)) (node (node (lf 1269903) (lf 990873288056274964) (lf 1269903) (lf 1269903)) (lf 14363025554) (lf 3162439) (lf 123158993305664)) (node (node (lf 16107552912) (lf 97861098684452) (lf 16107552912) (lf 16107552912)) (lf 6510321693) (lf 112159849906192) (lf 12818350116))) (node (node (node (lf 1138699) (lf 7305577260705321746440) (lf 1138699) (lf 1138699)) (node (lf 138001394393243) (lf 972880885953560632) (lf 138001394393243) (lf 138001394393243)) (lf 13872528070710259515448) (lf 900805692213428252)) (node (node (lf 14429642899) (lf 990866690986868744) (lf 14429642899) (lf 14429642899)) (lf 118760746303624) (lf 3293453) (lf 131953878499386)) (node (node (lf 6509830161) (lf 972875385979420692) (lf 6509830161) (lf 6509830161)) (lf 12618104422856248672278) (lf 3408215) (lf 123158993502304)) (node (node (lf 64325524299827) (lf 103361878130724) (lf 64325524299827) (lf 64325524299827)) (lf 1135030266232406172) (lf 900799095143661584) (lf 122606687518758)))) (node (node (node (node (lf 1138823) (lf 122610311200836) (lf 1138823) (lf 1138823)) (node (lf 1499191) (lf 6789167522324991524902) (lf 1499191) (lf 1499191)) (lf 942187) (lf 12080021528)) (node (node (lf 5301985295) (lf 747672309497905160) (lf 5301985295) (lf 5301985295)) (node (lf 139100906021045) (lf 990910677626093624) (lf 139100906021045) (lf 139100906021045)) (lf 140754468946108) (lf 13422362664)) (node (node (lf 14698373275) (lf 14495809548) (lf 14698373275) (lf 14698373275)) (lf 100949364644899552838074382) (lf 3260709) (lf 14362968150)) (node (node (lf 31338833174565) (lf 891794095449096212) (lf 31338833174565) (lf 31338833174565)) (lf 123159866687688) (lf 3285391) (lf 6375637004))) (node (node (node (lf 1105927) (lf 115455096930384) (lf 1105927) (lf 1105927)) (node (lf 31339772813337) (lf 945847188998209574) (lf 31339772813337) (lf 31339772813337)) (lf 7449731119) (lf 13690732568)) (node (node (lf 3422724115) (lf 828737103596027912) (lf 3422724115) (lf 3422724115)) (node (lf 11806492703664705601568) (lf 120952453726276) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 2056383) (lf 109959216431144)) (node (node (lf 990895282651873428) (lf 115456506216460) (lf 990895282651873428) (lf 990895282651873428)) (lf 62127843385361) (lf 3408193) (lf 14630715482)) (node (node (lf 11142328850567594819598) (lf 91264028819492) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 8191345281055680184474) (lf 3391869) (lf 945837291984273428))) (node (node (node (lf 40134926016521) (lf 14967046260) (lf 40134926016521) (lf 40134926016521)) (node (lf 1515700) (lf 972878686527619122) (lf 1515700) (lf 1515700)) (lf 13724936103172250681396) (lf 109961632350236)) (node (node (lf 99516339626117) (lf 945830694041976840) (lf 99516339626117) (lf 99516339626117)) (node (lf 113263121064070) (lf 118760812740682) (lf 113263121064070) (lf 113263121064070)) (lf 8657838145) (lf 13691699254)) (node (node (lf 1826967) (lf 6936723450620822208532) (lf 1826967) (lf 1826967)) (lf 7852499027) (lf 3162443) (lf 927853686846767176)) (node (node (lf 92487031301390908245950482) (lf 846777889042399268) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 139103322218715) (lf 7379400270195359711248) (lf 6375997476))) (node (node (node (lf 5033271307) (lf 972858892499451912) (lf 5033271307) (lf 5033271307)) (node (lf 138001260044443) (lf 945857082321043512) (lf 138001260044443) (lf 138001260044443)) (lf 2056315) (lf 900805695434719260)) (node (node (lf 10330428900450345598996) (lf 8117513223126915891208) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 12175328519691862294538) (lf 3457297) (lf 1671232)) (node (node (lf 15100813457) (lf 7453313349478921994260) (lf 15100813457) (lf 15100813457)) (lf 119311441748119) (lf 3391835) (lf 9298167939321234718810)) (node (node (lf 33538930286629) (lf 115454224400420) (lf 33538930286629) (lf 33538930286629)) (lf 778327) (lf 8043681215233716191248) (lf 97862910771250)))) (node (node (node (node (lf 872488965) (lf 909835982755938374) (lf 872488965) (lf 872488965)) (node (lf 101717107957911) (lf 828753595465138214) (lf 101717107957911) (lf 101717107957911)) (lf 1966280) (lf 13422362648)) (node (node (lf 13892722831) (lf 6789167505832317108232) (lf 13892722831) (lf 13892722831)) (node (lf 138551150198940) (lf 891816085010546748) (lf 138551150198940) (lf 138551150198940)) (lf 1056887) (lf 14630469672)) (node (node (lf 51131384569869) (lf 97861098684428) (lf 51131384569869) (lf 51131384569869)) (lf 1071978770998051014) (lf 3424553) (lf 1671288)) (node (node (lf 1333096278779019272) (lf 81371645739028) (lf 1333096278779019272) (lf 1333096278779019272)) (lf 104576584825608357357961242) (lf 3506545) (lf 6375997452))) (node (node (node (lf 9597689991) (lf 122610311200848) (lf 9597689991) (lf 9597689991)) (node (lf 31339772715033) (lf 801734199945347114) (lf 31339772715033) (lf 31339772715033)) (lf 1974385) (lf 109959216431128)) (node (node (lf 12013707411) (lf 828737105475076104) (lf 12013707411) (lf 12013707411)) (node (lf 614467) (lf 990907372917112900) (lf 614467) (lf 614467)) (lf 1958079) (lf 109962840309806)) (node (node (lf 516123) (lf 828743699055018004) (lf 516123) (lf 516123)) (lf 12396716465226540187664) (lf 3522881) (lf 138553498501216)) (node (node (lf 11745419407) (lf 91267250044964) (lf 11745419407) (lf 11745419407)) (lf 1810525) (lf 3383707) (lf 105013293449236))) (node (node (node (lf 110510650499207) (lf 828737101985054728) (lf 110510650499207) (lf 110510650499207)) (node (lf 67624059232299) (lf 97864320057394) (lf 67624059232299) (lf 67624059232299)) (lf 8121147479) (lf 119857237147676)) (node (node (lf 98966046916740) (lf 74774575874056) (lf 98966046916740) (lf 98966046916740)) (node (lf 44535120453701) (lf 118761349546066) (lf 44535120453701) (lf 44535120453701)) (lf 141304157569248) (lf 131953610063926)) (node (node (lf 2214830105) (lf 972868788909555732) (lf 2214830105) (lf 2214830105)) (lf 7852417045) (lf 3457359) (lf 981902380201885782)) (node (node (lf 100067639189650) (lf 945857082320945188) (lf 100067639189650) (lf 100067639189650)) (lf 139103053766813) (lf 112159850037264) (lf 14967046180))) (node (node (node (lf 11476885643) (lf 765686706262540296) (lf 11476885643) (lf 11476885643)) (node (lf 9224227824150619963546) (lf 101162854940728) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16980599003) (lf 1008918477186793500)) (node (node (lf 1269787) (lf 990866692597579784) (lf 1269787) (lf 1269787)) (lf 119860593524939) (lf 3408153) (lf 15033172032)) (node (node (lf 352291) (lf 8117396136133673811988) (lf 352291) (lf 352291)) (lf 118211661586583) (lf 3408225) (lf 74773166587912)) (node (node (lf 64325255864341) (lf 7785185316) (lf 64325255864341) (lf 64325255864341)) (lf 1827031) (lf 1080976070419546128) (lf 101161445654584)))) (node (node (node (node (lf 1409392645) (lf 122610043633734) (lf 1409392645) (lf 1409392645)) (node (lf 100617327796375) (lf 8117396146029278461990) (lf 100617327796375) (lf 100617327796375)) (lf 68727060930667) (lf 14630469656)) (node (node (lf 13892968591) (lf 6936777487219280986120) (lf 13892968591) (lf 13892968591)) (node (lf 516151) (lf 103361878294588) (lf 516151) (lf 516151)) (lf 2105595) (lf 16912449576)) (node (node (lf 121508719730843) (lf 118759604289548) (lf 121508719730843) (lf 121508719730843)) (lf 53331750412361) (lf 3506479) (lf 13825409102)) (node (node (lf 10994736881380117200906) (lf 990910675210174484) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 121510733439131) (lf 3375481) (lf 7785406476))) (node (node (node (lf 11208351879) (lf 122610043732050) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023605) (lf 972878685990748202) (lf 66524816023605) (lf 66524816023605)) (lf 1974511) (lf 13691191320)) (node (node (lf 12013756563) (lf 846751502105542664) (lf 12013756563) (lf 12013756563)) (node (lf 47834058006599) (lf 14496464964) (lf 47834058006599) (lf 47834058006599)) (lf 8658067569) (lf 109963242962996)) (node (node (lf 1319063) (lf 909808493555646484) (lf 1319063) (lf 1319063)) (lf 6107619411) (lf 3227973) (lf 100063611715638)) (node (node (lf 8781505959233624260750) (lf 118758664650788) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 8389369947) (lf 702640708586242064) (lf 122605479559188))) (node (node (node (lf 900799099506311300) (lf 6567707497755597504520) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103916399648923) (lf 97864320385074) (lf 103916399648923) (lf 103916399648923)) (lf 16577642678) (lf 138548935098396)) (node (node (lf 3691192343) (lf 972888579313844232) (lf 3691192343) (lf 3691192343)) (node (lf 14564270279) (lf 14496465004) (lf 14564270279) (lf 14564270279)) (lf 3211529) (lf 13691732026)) (node (node (lf 2214797329) (lf 765693305077186580) (lf 2214797329) (lf 2214797329)) (lf 7852302357) (lf 3244369) (lf 1008926176989413466)) (node (node (lf 33538930286643) (lf 101162854842404) (lf 33538930286643) (lf 33538930286643)) (lf 139103053652125) (lf 13691387920) (lf 7785406500))) (node (node (node (lf 9887580933094851559428) (lf 74771354386440) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 35738222026781) (lf 972888582535069752) (lf 35738222026781) (lf 35738222026781)) (lf 2072701) (lf 8265123215508996046876)) (node (node (lf 10537361555) (lf 81368424022028) (lf 10537361555) (lf 10537361555)) (lf 119860593516682) (lf 3473693) (lf 13691846728)) (node (node (lf 1315079680977813508) (lf 846758099175309332) (lf 1315079680977813508) (lf 1315079680977813508)) (lf 9076798002144061571222) (lf 3514795) (lf 118756383383560)) (node (node (lf 64324987297813) (lf 14496170020) (lf 64324987297813) (lf 64324987297813)) (lf 12987084341976450596896) (lf 1008892084880637976) (lf 1004418178241675324))))))
set_option maxRecDepth 524288 in
private def p16473 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xff626383fc81b708ec06d457187ea1a82044c2a1011108c611c82308a730a6c59c42ed85662cba162c02516250ac614d82b0835b0a840d6419b82ee066a0cec17703390a7e15a82c484270a7c109418782ea061a0c2c175030906be15081ae856f0adc176417d82e605f20bfc17302fd07460bc81d0839b05e40e6434185362b82156c29b05590aae14d82aa85530a6c15442c1856a0b02161c2b505850b1e15a82c685730ae41a0439987da0e62185c3f1061514de29c853689e714e4279413b8afe04ea280c57f0a0115662bf85588a5715fc2b844f18afe13c227dc57f09f5144e295851289d314ac27444e18a561382292c52b0a49139e2b984e68b1f16542c945578b2a155a2b4c5a50ad116162d885ae8adf16c42b745078b6e141a26cc5b709b115b62db856c8acb16dc2b245298b6e14a2293c5b70a4d160e2c7859a8abf16742af45518b3a1542272c59d09c915762d6855c800f16ac00345638b56158a24ec5b90939141e2da849c8823161420845058b06104209dc5070275140e282813a89b3140c09d400789b2001a58ec30505f90a760b98b1c84b70a7412d439787da0e5a1b1c3ef06c50d9e1f7836686cb0fbc1b2436987de0da2187c3f1061d0c361f8830c85df0adc17742eb856e0baa5b3c3eb07f92ad60b48ab48c530a8c314440b87e6102a5a8c2a316a12c962678b2496470ad459141bf854e06fa18cc3f906310c5e1fc8316863b0fe418e4225854a0892114c2a5045108ae152822a84f30a8c13c4273854609ca138c2a304e10e0e1fb838287030fdc1c0437f87ee0dfa111c2a50445089e152822686f70fdc1bd437d87ee0df25b2c43115c90ed61fa83b487630fd41d843af87ea0eba1d9c3f50765101e1f98406880b0fcc202440987e61022588c3f716212c5e1528b1696c7049c0324a3381de255e2bc84f98b4a13e24aac9571465145e2d285168ad715fc2b546ab92aa1aaa0d9c1b316c301cc0d24b5f808e0b4a55ac3eb099e0ff2514c27f16bd26664cc835706a626224ccc99906be2ad24abca2b06be255a4aacb6112aa0d7c5144b6186ae0d4c4a84b5f878e18ca55bc357156d1a86086809102a518ce0b486328c5311e413943ff87d60ffa302c5790b4716942d1460387d605741e383fc847308e43148605046a180a314c24704761a8211cc249047209143144b5d8056016a5adc1b103452b6e0dc843f03892b06290853a945f2694560835515b51cfe25084a9091908c630582308c5718ac32e46ab92b228bc1aa8a2c8d47030c1a3463387d6133c1fe8b27055d18ae37d827f0dd109d615182748c17182c12182330d45182e35582370e7d08c6315860b046218ca5acc0b906912d5e1fb83f307152d5601d818c839f05e40e74b5381720d1a5a8c47904e92d3e0158060969b0b7c1674089811206ba13bc2a304ed2d2e151847904ed2d2603d81a6968f2d140cfc17700da067a205c4d508152d1657a84e28a8715cc2a14b43888210fc25c48ef91de23dc1a988d29683032c08c431b87e6025c18d4b3f885a2cf62bd8b3b8b2a164c21e4b3989860ab215dc2b305752cde0368a8e966b106c0bb806d149e067457a85088a4316ac2904b33812e02aa4d7cb33032a064c4d74b33942e06444e84b3181860d2a108c29f0421014e00e82bb00a6137e26f853c964b0a6c5924b2f803a0aea596c0470372062a595c21515cd2ca6296851b8b6e146a27ec5b109f912561fc809f09292c9e29a857d8afe15f2592c169056104c61fa82a308f612e2097c12f027a04c2591c413006a0b12590c191163f05ec285c0550a16137e2d684de963b07ec0bf44db94e22a4426d891e963711e425c4b198a321432240c48108492a3e00b80a30101299e2a3853a949f05cc010817e8b13106421145878836108a2a7c2bb084a14fc28cc59d0b11136e4ec8021152605cc2a78b19162605fc527897503ba07ec05b81d914ce094412e8a3f00da106c0cf851909b6161c22684248a9f0acc28484db0a9e0d7c1ac835312ea2a3c54480b906920e4c1cd8a7f00de10641774b1982f2276454981eb02fd2c5e22e80ed044d2c562a785ab0a75017e007800b00bd2c4e0ff817e96231174076837e961f038422b8b0d81e62c2e2358b0989f615fc2d34b0785ca018a06dc29f01be1164109846b01ab149c2db859e80cb036c00680d480c701940048062960b0fcc2054b0384322c06021818c95ff02cc0684afd8832109257dc07b05f502ce05a80b302a5125621a831a8927124c24f849495f30fe418d454b8ae6152a2c8c49d087a16d42db859095ef16ac2a7454789b6151a57ac5ab0a312bce103824e95e31094577c54f0b56161a576c4bf0879154e05b80d889bb13742a949e19276274410389e08a2b16ac28a4aeb8af613be2ca84ee95d305ac09540eb81ce03ac00a40e981d2039400a4ae7808e0632572c3f505e20c6a157c29b055d294e09f814502592946080810505f9292625384a5023a048c0a949e78282051c09649c586b20d3454641e7842a092a0bdc17302f5077e0ef8a49138a279c0f08a5283bf079c0f881df03de27324e2c1e303ea2712524ca4903cf29440f381fb138529464ef81e514a129264e78a4903d629aa571c751066217aa429cae310a6005c00d88fa90a72b8c42e802110a52b8e00c801f004a2152570c1690559) (q (ReplayFast.packedGroup 6 0x131c63bc16307fd272650081e313912f4e0b48c769777222c16c89fa93f30b644fc461197762f4c1564527846a1842109c59f0b52149c29b821302660ab2131c263034d2ad655a8b27068131de2678b890681181630283fe98eb116423544df803a137a639c2e3007a0b3a26fc05509be0bb2638c3250de131be226844b0e7931b63208c6b82d604a2634c445015e0742633c0af1899319600781a498c701dc0d241db842a303c00881da982f12f460b4085802e02122d5c4c10b552eb60af8bac877b05741de4c61804205ea58dc2a3163504ee150813a87fb0fac1fe4c07898e036a5c8c029180d2d960b68b6496ef056c5bb4b6f82da2e42162c3d316dd05ce0b982c48683133c1a04c5f812e167262ec02905750676036841b0339316e1dc8ab493cf05ac4f34c59807a0b845a74ba388ba2e8a108c459042123661e88b82880f05b4203423780a208dc5d947558eaa0b7416d8aa48eab236416b88d08beb01040a945f38be617d419187548be70cb418f85f28bef3164196832b0bed31662fa832f0ec9024e0b5809302a5315e1fc809702a531560b080ee877b0ef45b345bf82b605940b085be97430f341788ba1081204f40a083b309562be2629c4a309561232628c47903a60a3c13a81450445313e0b58b32989b11140e74c4b83fe07b43e14c49864a1c02623c5650b3d311600982fe9887004c00580d28ae700c42b94c418a8a13a45f54c3f83ba019261ec309187130ee10382988b3305a4267859905612d7e33d83bd0ecd2bae1f983f7071120a6193808b02ce2bac05247e787ee0fe43f38b5f1051119623285a3093930e601a8413058530de0b18c35898e2d9c302c60508d530ce0708163098228cc5b34c3184922c3a617c3f507f230b603d82fe8c7b0c9431e4c2b8c3e0eec31341ad811e06b2614c4cd085605941948b3b85622cec2994c278b0a121a612c3f707ea02e41a24c2383fe05f2610c2b1183f14c460ec5a308d5306e23d810f04ed306602382d0982f0fac1e2844907fa18142334b51851e2d4258dc4d116352dd605e834690f304f45ba485f90be07ac0f6885c90bf217c0ff887897cb01bc20c8be4982b06c40c5408581460212609c06f0101097612e81d8982301bc20c82b6981f08540c64c0d895212842474c0b80f201ec13b4bb588ba2ed2604c02902fd2bc6037841915e20ada603c02100362162602c79d02fd1e461cd8b588f171e2c3c8479d8a4214223c5c78b06be1e72601c5370b5110460e885250821300626484670b5214dc1584bff89920ac2375c2890dd52ff605c80d2830f14540c34bfb88361082240c41b09012fe658c84228b17162c2738bea97ef05f45bf82ba97eb152c2824bf38476091c3664bf181c21b4c58480ee97df0e6c1a14bed8012004406b4beb80da02025f4c2a3054e2f9e03d81a8883b107415b413b87e2023c09d4afd82fe2c6457e4be58a1214442868af709ce146415b80810652108a5f1c03d05a10bbe038841d05dd2f860378a8e97bf0a941264bdd85061b6a5edc519084113962728080810701b4041425384a6067e20d819e89cb13942864bd980660a7a5a9c36b16a52f5e1b582df05a12f5601580b901ad2f4e293852c97a32dfc0bd4bcf92e22a1c0ff89d4979b13543504bcb82de102a03ac07506012f260b5812c8763043c23d83b0978f0244049801489e313c41584bc582de2c125e1c167065a0ffa5e0c0e108ae0d9a5dfc3250c352ef6074801503aa089a5ddc23b01be11641094bb9976e1cc41de865e976f0eec1e48656976b03b41c14bb382c603ca369c45708cd030606f80e10da502f606080bd02a52ec6081828d02512ebe151810302a52eb60268b8e97570f143194ba9886a027c18e4b4b85222d2a597c169165d03f623a80fc968303ec1e08b40974f01340794ba581ca088a2abc5570af516ae1e281630b552e8e07683808b572d9c2d5848697430bc424f84a30766051c57c450389f2140a5cec08109d215124f3c12f13ce04b45ce80aa970705b45c14b9f807a2d3a5cec02b00ae03fa5cdc09708620b2418e4b99805600dc00a4b97954226041af8a9a972b13e429882b096df11dc5b7495782ba031c4ab8602972700ac06b4b91820a0f4409645b982da0f6c5c1410189a616e207fc0ff020200525c7c0df01e52d2e0818b4a92af255c07a4b8d884a2e2e274858c835b10bc0d64b898a6a15f41ff4b8789ba1412248c477079e12425bbc28916ed2e1625881be9707135420445858b0a14ba5c0c4d307b21a825bfc5130a892bae57583fe96fb0ab42db80f2861b023c1864399818e03ba07ec0fd07312dee01d818a96f303840794b7789860aba5bac14701552dce07d83c316e311c41cc4b6f85e20eca5b6c2f109292dae164831896d30b2418e84b107012d961e88408967310a40d644f189e214d22dcc3dd0b712cbe26782ae9643025c5b24b138b2e10f2570c47707651a860b784088b2f165c1ff45b982da10222dbc4fb0a6916d645c88a906be21822d8c33f072d16be215843c8b2f15f42cb41af885e06ba279c0a509e610f22d6c471072d16ae2c285768b4b2bac05245998a6a15f455a4037806e00e40a944f389e616622cec4310639166e16483808b2b022c0524593898215fe1e48b668a9f002400880d885670acc2a740538566014a2b9c01b1641) (ReplayFast.packedGroup 6 0x340088060896b33f420b89b30969268656f8abd06be268225ac4ab0946123c13d8ccb19d62fdc5e28c53076e312411684b119da289409f814d096a26d44cc8ad4936b31c44da4d098e1a1c4c19287149a0f065c28b853098071bbc6018650936b18843998659136a1bda638c59918e21be2134c07704d202fc0884cf585922e8a662c995155a0d7c56a4c6381e616dc1544bf785ca04ca502c02917ed24961ab89249287250c502894a92870d4c1af8942989312ac2518cc4944b28941264133887e04ca512c4ab094612c41158201091d28860b78b32942b2894461819113c91abe50a88a70322273a303c6a50d5e091c303462983a618a24dac4cd0e9123e65da838a90bf1c1c6248704826704cc20b4749818e318a20ec68d0c02091c34e413390be04cc05084ab096221e467581c5136a1d240d58095015605bc0b5841d05aa0774514889111f221ec42b8b35112d23e647c817d141e2d1448948f993762d14484487391aa21cc1af88f8936b06d40e2485f826633ac0e28435012a217c449c89313ba26d44444893944226d40c78892944322dc0c88a2090bf02ac0b78cf50d36217c54249b5832a064c4da4cf58962107242fc85f0d252d1659b8b45033904ce67584b1026632741008cf099b7336c37b441d993a33d2038c07108393416468886f91ea0d7c4374b758dce1be2478c359069a23c225ac4b7096a2dd2681c3250ca534061ae8a76944706540c88a2299ff064c4db4cf999f2093267ec4b7095612d42588b428d67182435982470d4d25ce4b5897b06a625ca5bfcc0916fe3172670c20d19c2082267dc20d19f308541054a298d1a190434c8a290d1527ce49d89f706ba27ca546ccf906be0d545464cf994ee0d5c537486d99f22194436835310e933e667c835f06aa23c267cc8d706ae233a67bcc3d127d28161aa8a0499eb08a41184cf3962a0ada4f7c9ef12760d5c4fb417d832205f2678c22b049933be069820a943322cc4ec8191143926ce21a81c4912328644d98891110926ce0c981951365286650c89d5032222ba676c24d04020d9a448c18f112133ae0dc81c482fb00c40be41bb8376069256bcabd15be0d4c56b4ce980462bf2673c443089d3396012886495fb106c0368b8d010118c60128afc8c17182c37645ff8bfe18c259ec4cb16791b7628d81ac8c17193c13f86dc8a4f182c29386248e930a3c13b46318e9218c2601c27f0dbd266e2648c0305611b9e373865a9317266c1a9898a99c713341584b8997122c92670c0b701a5337e43c8bc8965f05a426783ff164e2cba21dc58f0875336e66d865899bb0bc418c46e784fe1b9a66dc27f0dc9327609f814d0155320613f86128bff1d240b0815b0bfd06a62558107193a09e2039c4b7096a06a4640807302a533661ec83049807300c234457f897a15fa5a0c507168117360b081570b99181626384570c09335e0618348958b2acc56282d911d533562f985ea992b32545824cd3827a1022668c38d1795333e076838c993b12dc25a80bb1939320603b81a8855b1324156474d898e13243a64c7f899231fa58fc09301a1006600b801912052b0e00d8b1e8a171324640417d8036142c0be474982d205740b185fa8cd71d544728aad05b22b0a318c63102ae19aa3a2c7490e8e0c943a24ccd80820b3a5a8c1d316a205141134cc987ba2f3229cc2470a71327e1238c9089b3136427a4b418b3e33221ccc157073113f61e384fc8683300c1a04557850a2d02186cb4b0d150afe18f82bf07fe155c1864c1f865a178226cc0fb09b114e622b816109920a2460f853898c7055c63182ac9923031c0b08289079614e4631c5310a6a13e42808c908d9308f4364427384e6318c13a457781c2327a27ec15716ce15e42bb84f909fa324664880ee999712ac2518293091d332625e844908cd331e145864c998b081c247460b97e6182a519c23518e907f60fe8a0a939707b44e5449782c6031c519860288db011411540cb9906183c06585f888d311b424b84689987024417f45e18bc20c7c2ee4caf870232bc1bd423781be08da660c44d0d9132fe37f8713063e1c32120c241048e08fc30742418c2a090435e4cbd8512196207ac0c701e916ae0b18c17089212642d54cbb86461c32205c385081532e60e98b1686cf03b411540e381c60d9a330c0c7019219825f8c0c708922fc2641c0c70192191a27dc4fb190532de26083c516cd32d61e48289156932ce1c28ba299630c843864caf81ce0d22654c0e1195132b60e98b509957074c5a881450455084606f821099530afc1b4c45706d1329e26583fe994b037c07743b3879e0eca651c31f17a5328622c823b08d5327e28180ee993b02fc0a94c9b86420cac38d4b0d88b2037c5864c9981da08a20c3c1870a110176008805c992f11242364bd180522f425edcbdb0a19325609f838084bf02fc12f4c9382b60a2429c452f8ade14ba5e8cbd118b9217e192869889f7217c43a81e9114904ce25584a3091d03d623685a709f603c607a813301e1324609a8118991f0edc1824b7d82c22df2646c3d30919322e44389ff05ba27c2644c10f04f1321e023818a961711645858bac990b00c426f4c8390be222a308c4c902c21842640c16118ff307c15649f9910a27e44f64373808a0dcc168425f84be076263ec1a518f7002c007806098f3))) (q (q (ReplayFast.packedGroup 6 0xc4c25384bb07e600f4076814501ba0124094827b06ef1bbc30c852716f900f61c0803d01fe0dda1bfc37f02a602e45e344d98fda295c0f4898c890f03b411843138ac60b8c2b1855d02da2c1425384a3080e0f6c086810107e60ccc26c8013068a0bdc386848706260c245568ad506a62b42189cacd06262b3a243c4871549136602b80ff06660b5417c80150d66136412680e506ed136648f89d915222a0c5388a7b14fe01bc20c830909b10dde053815286270c4c19f83768ac72f2c20b455d9796016420b455b9746321c20844f1854e135421984b8884b03fc094417788361092040c0810fb1001e0bb806d000d0206040878307e62124172839081031e6c278882d101e30bc3f5806d0042020229ecb9d05d913c63cd802100de203c040c4f105da15142748081014620da278c2d507ee0fe416c82cd104513666798c5c890f2b241a98ac6830f061c0bd44478d822c9c67143d189b203ba086c3d1080d0426086810887130e441c582c907110ab6243858505590e261c4831c8887128c25084f08213042400a43eb84762c2a1c4c14d070508461b5838881ab328406a821087d3134c1e78cd307650dde3b084490ec50cd62188af88667025c18e43138eba11243ad42c185aa0e4215cc1b1190d09762698bc4840b0044069403986263332017c127040a0192000c0010f260004223803907e20fac01783350ac213a428987c90042293c0b98beb053a07740f587a90fd21ff43f780b704b900be000802e84bf2bc42268a4e805f0284051877700c60b944054001888e00e4000825f0a7a15741f883eb005e0cd212fc2ed18ba1dd2017c33301420ae2000c4470072000401e802f04be0fc41f7835306ee14ec2a382c10f9a1e5440d437798ba0aec011878e800300045ae837706be1e821bbc0010c6a0ae621b81c884bf00043ee8c5d0a76151c12f8b5d06be1ee212fc3f107de00bc01e82c11049000605083f107de0fac1af83530f3e0cd42ad855d0a8e14f415d800105821f343d087d116a61f5201cc37710221f2416a82b910060b6c405877700721424288850d0a8e139c28c879305b61ddc1f883ef0042097c5f580810fd2000c16384130fc600ec60a425f87e20fbc19784230b0e10343f482c7005e00d460a87e280731f243b883e90f2605cc0108a4f0f520a740ee81eb00562d3c3fe87ef13662c1c01c825f163d0ae61bb877310120ae41ab87a885730ddc3b988090f920b545cf87770f26006c22183ed07de028c3bc85090a22158c27382b9000a02023bcca4f18c207d40f581910fee1fbc59587e28ee70ddc16a87af10150dde16a83e905ba0b5c3c287790efe20743b98c73007a0d4c41e837706be0d643d98b59108e00ac05c839f002a026c0a9812317f91de63c3877906a61df43d7c36b05a21eae00883468f0f1e1c3e6879506a6206a3cac0290f2a1ebc6048be506b20d7c40b88210f221eaa3d7c1dd03fe2f543d5478797c60dac1a9835f18b21eba3c2c8250f0a212c5f1836b06a62102223c813109a111c3de80270f0e0aec413878707e20fbc29d854705be0b943ef4827888e1ef4013878707e20fac15d853d0aba0ccc21b84168f0f111c3de82d510260b7416b8787109a209c5f1836b06aa210a223c4471025251e26a84048fbf1e1c413803305811e7e1f883eb12c9111e3ef89470f0e111c1f883eb18ba14f42ae879f0669251e4a3802b0fbe0fc41f58c5d0a7614f42a3855d066a028402d83f107de00bc01e82c1104d259662e855f066918d61f883eb0c69251e16b884d18b2209a3cfc0a30f3d111e16e8812839f111c0e74421890610823a7ccd50ea20c9c3a7485182be012c61847fb80f60bf23fcc047059d1fb63f681ff03d625923f6c93b03da271a3edc44919811ab61ac835f128d18d662e855f066517ae31a85eb00961ab219dc33b0abf157c29f41af811e06ba3e3c7fb0ff2054a3e0c4cf02d21ede15885310b46166a09cc2b1027214c427c878c89e7133c0b38b9501dd02960b280a488572a24549835314e10ca6215832909e5166e22b846a89e30b242cd814d0639029627880a48f4b038422b84c9056214c427c85690b4631545e0835708cd0da607083688f1b057c5d345b78b6e338a360c4cb0d811e2e1648ba8887b126c21e46c182ce0cc41ff458d848e2c9203fc07f06f30f7c182407f812e317c627803d145610c457c83f909a210dc0508be300fe2d3c0b5858d06f22944095458d94a231aa1bcc489023e12e41bc815280ff11fc08984af17d21e34246848f024e0a4c03f87ed0f4a07fc360407f8f160084036807f09d2139c2c6851117f61edc0b988508f1b1f043c687c719d21f6a518c16b015528ae04b8c5f02d60b8c055437786ee01141684a29885a131421e4041859a0b440208af8941313141958b12937f13244dac169171117360af85cc8e9b13143a643b388ee0eca108c23b0421104622e8c9882f305e4208490f886a10c40e24133826610fc20b44b5967a329a099cbf7026612d44da823100ae0b8c5d1805909622ef45a884a3178a0284665801308fe1acc18080d3068e2d2456d8a09145228ac518890f19d226fa518c18f0d5528ae515818f13e128265048a29031e28c24dac4b517ee136a359c6b316be26d43a54b5f848a09243174adf98820aea512cb5f0ec126d6121863e9367) (ReplayFast.packedGroup 6 0x41e0858107002912b6196845a894b2f2c1b98c5e8193032411e84cf050a13f2225c1b103490fe6021803f02a50efe00e83be87ef07b463341e5805607921a6c3f7069a26741ac8986869b0d341a7898c87ef262c4d243f5898e328458487788103092423440458102011204cc08101310fce040855e8127020404943b581022d0a1a0c08116350cf60408bae817b020405e423f81022e6201bc081006d07960408afe8167020405941e3810212e20a9c08102a505460ad82850a01052e122859881a3020402282ce81031a0c1a08151004602045ab80d1057615142898c0881a30fe40688c7302960d0416b881e82a32d5c3cc414f848e1f020a5c83302962bac419414b85ca03420a1ca4f00421392029c0a300a503465ab80d081b3058c22b8c3481a31f5c0688511101a020460440d18fae1e04068801b0a860aec40640d185aa112c252881e81032d5c068814b028607940ee823f01021fcc3eb814f0f6a049c05b80d9001214f4607881f094a0fd2068c14b03ca077411f8081029e1fcc3da80b7024e03420a7c84f03fe1f5a0a5c14b16ae213a0a5c3f307ee052c1c588008297052c0fd86808297052c3e9884503f61ffa0a5c33d184a0ed20a1c1e3029605440a781430965079625681e50d072d5c3eb44b396ae1f1a256c1cb095a1e9c11f8081024e30fa256cb571001078e0ee86c303c602dc5c986c3095a1a0c0fa81950f1112b60ee823f01021b0c25687e103e22d8c3e244ad8d86078c05b84b303ba07d43f38b930f12205416c8bd083c7078c25687f4896712cc361c6c30fc207dc3d146c383e607d43df44b3845a12cc0a78181045207740f1868303ea1fd405b81d68d0730943e987e10d030d4c3e5467f8a4202c229ec3f707f20b4a256c1f50f85078e0f181e10fc112963c082db1065034601580d088970fdc1fc82cc87eb20343f2878103222f421dfc0a30a790ed61fa83f70f4e2cc441287b086832d5c406423f847e0edc25684a5091908fe11f83f307ea0ed41a083b9077e1a0a1a0c3f507e60ed434083c50cfd002e005801301ad08fe11f83b70286052c095423f847e30943958b57107d08fe41383f507720d04361844b047e1bd2225c3f707ea1c8a1a0c293105508fe26783b9104e09ec1fa872f089608fc1a0482b878a0ee4398482782960edc0a1812c8e570fcc1fb83f50e4a0cfc3954825908a07fc3e947a7904a1efc3d181eb0f4d209662587f503d21f8233ac3c7077219d2411c3cf0d4120860b084c9161920766438ba2903707fc4b1452f88ee32321e1c3c30a5d17d60bb8aef05dd011602285f4903303fc0954817848e26fa297c0fb0b5a14bc64947ed990e12543fc42c397ea0b0a2abc8f3157a0b74569423588ee123a109c4c90fda08d422c82128a030aa429a85010aad05e6057844502f11fae0b08c628f371fac180474f86ce0932223c1490f3505a60b484468be717cc3a744f187e613c2314c28f0c511eb600087ac900f0004403477b80021dea409c00110691f3e00087ce8f2f00043cb4811800220e2407c0011055202e000882e9013000441d4803800220623fec0011061142e123850a8fef0b5460f47f1897a325a2bfc1570afd1fbe11d8bac8aaf056c2ab4611846618423f6c4c914651fae18283d505fd1fa604b8af88923134c24847e380021fc23efc7d105f51f760c18c068fb30d9c1c547d586ce0e323e8c3cd05fd1f3648989090322215a3e4c04b01e11ee626480a48f670dac60c43698b36311c1b4476f836207121f3c4c3184e0aaa1dac3c107960f1c3b743af876a0ebc23b83e68f5f0e445d147a9899a2cea2dbc1610b6e315222dc4cf1369038e22d80e28f4b2e1c17543ed89822d9a1e8c3ed018e0f42233c459046a119a281c0df0476140c5d6474982c2338a369c4c9048e1d22071c33f01c50d061a086d28f43038462a42bf885e0afa3cfc24519691e6e0a584b88f2b27c4501835314151dc63b889268f270b5c1848763162a30420fcc1fb03f2268a253c1d3044a088c25484a68f1f266455f89a306aa2b62194c4c501160ca23c3c21b03191e16218831683df2a1c50081ef153d1e0e006800b023e04422afc4b9074e0d2219bc55f066d1dfe1e683488efb074c12744d98fda13623bcc0df04762eca3bbc9a3128a07ac4b347758d321a343208cb50d3d1dce0618b1081330a9c04c807902a51dc6496835312651d8e01182ba8ec3008c5ce41d1888a074231ec02315bd17762908c4c890b025c19a443b887612122e1c5dd0c7a174c02885c28c7b013c02686008bbb1a3c2ee804b0c2d0d9e22e836689b313644fb46398736335a31ac2c9066516ce1d082fc834b01ec0d2458587360d222b1c233171d094e12981e515ea1424527455d836e062a299c097193a2da221ec4c50a6214cc2d1858f087a11aa25dc63b0c7a18e2253c14504e910ee21d85b2893f0e741a14407951a25ca1bfc18301b50dde66b8bb48637080c127431381e2073e0b08b94816302c40e7416d85ca00f2086c90f0665039e0b087a4807b05b41f98407160a1284253855d062600f408e837f01da05b40808b05080e0f6c2ae84a10626043401e812707e6129c08e803706fe039c25d80dd0dde32bc251849f06ee0054605831b18e50dde02483770e320a0436f452799ae082201ec40707b605b458284a10aba)) (q (ReplayFast.packedGroup 6 0x10541d58061142a09341278391071a05bc1b381d5040602ac0168bc6894b218c4a7819112710aae26482aa88e71bec312865d19221cf21d5c1c10152029c21f844116f61054252847317be09341c6845d06ce03b45da81530756335a239c41500c207040508c7d08e5129620a81c116f6029c0548c7317c612142528bdf06e60dc40a9824d18f626cc1da8229075a11f403f8110894b07046398485034a01840508473849e0774520892113ca0f560368142871f1c2437686b70e0213240d78b2905550b2e3898b2f0ddd099e0e082670d090a3631887fe80c30a3403082a38c021a7434684c903821a1412382ab0a6214b42d1851b0b361a5465086890822099e0c08c87035e317c34940618c620182109c2db13d101860308473042628845e683cd02de0c0466180aa84270a3420a847300c20e446478bcb11662a0c53882dd071d01862398415051a07045bd8305060201842088be318be18c463d82ff079a0f4c1ea84fc80c31054239830506020edc0e08b7b01520124220843f051a18c463d850b0efa0e341098b81079a0a5c17f82a318be0b2c2528c5706e201841338446842717fc40082130d9a0fd430a450b8c6207045e58801143a1b340c186b488e7105414681c10c62207428582a508e6321c3f28c5f02de32fc2f188ae88e70704146850b082211cc38b84570e1d2076318804916f61ffe285841110191f1e5fc817e81cf1bbc38b861901ce1c3a3afc63114311b664d788a88d77091c30846318c621bec12186248c63091412486148c231a3434e860101ce1a52083c0ff020d17fe37d86250ebe1b62285c6b90dde1c5c36786110c3111b65ed817e870f11741c342138dee1aec34c86d50e6a060c109428d849e0a34099824d054a11b4285845d0e5e10545e683908a1710541c6446d8f8e2f2c2ff828d09a211fc11681c1049e09340ee8133040e0804152850b0ffe12a420a848908ee11b462f8305197e0bdc4ca89ff15a618c4565446d990e11b416847ff891a078c1db845101b231fc2cc87348f8f0a34149824e851b10540e087c7051a0a643ff8bcd17960f34126838d08ba33b46438bb5031600441a447ff882a0e443e3824d051a0a641008415045a070428584fd8ffe16ac1f3882508b6328c5dc8b2109fa1c82400c5991002188406f86d4871f1bb42cc8704851b1f1c1c7822d0b72093c2d5820705191ffe38586ed17561c123e3c24d054a093c1c7841503821f1c3ff816f071a11743f28cec8fff10541c783910f8f0934107824f0402081c0ee8bcb0f8e07042428c5f034a321c40f47c7997e27fc56a88e5132a2964633801b180911ee30a80510d190e3e1278201049a0e3c20a8c7b03820c040d287c70efa11ec0e08b7b06ce0bfc5f18c5e8f8f07041c78301034a0c1412682a5014e02a4024822d17961f1c3f9c3b7023e1fcc0a9438f882a07041c782990402093440e838d16f60d9a1c7c0a70152105411681c1103a093c1268201054a0e3c076836702a6321c08f8c5f179a1bfc377870d19461c4a1c7ccd1071d04ae09583b70ffd2076024822d0382093c12682010a1620323f9c0dd100216aa1f3c7370c421cd464f8658851b1fcc14683b707cd142e40e836688e71864377850b0e2d0f9e2cc87370e6a1b94224847307cd16ae37b86fb0c2a16ac37e4825956a209430a80c70c99209655a86f30c2a30cc37e481f849a21e464e8c4f0f6212a43e040d98dee1bcc37d80d90c29203630c870f01c2203240ac0790029203630c87eb0ddd20062cc87eb0c411ffe38986330ddd1f163e2862d048a18da3fbc22904991fd60b780aa80fb051403e80e88fe721e4574475f81be1faa33ac6750ebe0f0433b47e7848e039a3f2c18b10f20fe23f0c02711f51dfe3d7877f17691df62dc8390866f0b7419b461183061842114c2290efa08aa19dc33b0ec5041e08382968faf0bfc1d183048fa733b412740b1958202c23e5c0e904991f1e23d83e28f8b0924121874288f70a6414b820108f518fe03b80148bc7178c028863f0c7626fc3174751854a03b422e815304de078a3a0c4d1091d178e3a0845b0ea107ce2f181f303ea265a131c07704c51f0e18283cd18591f0614c87c1052d1e0e03b81a68ee7131423546838d0622da1d2c773162d099e13383a50f051f06100827888f711ec644472f89121cba3dfc29702660a523dac9df138607b449b47b1845208ac100824e8f4f086c0f147a386b60d323bbc34d06be28ba259c7770966272c505479986be24ca3c4c39b18590d561aa835f125d1e0605e83468ef323fc482835312011cbe24581e28e5710040b847238e460d6c680472394e60d7c54a471b86b225da361c35f06ba2aea29ec53d0d8622f416b88ba8d870b6c16e8a968d0729d416e8a848d03299445382dd14c10f8644b8a3d05ba28ea1d7c3af07c10cde19b82ec8bc707cc4a045e199f2093a2afca6b03fe25a229eca9d117e0b6454c436581fe054a1b1c5790aea15a42b6836306ca126429cc135072d14065a38bea83ef140429c41f383e607dc50045018a7a1404380453d8fee0c8c38d45398bc2178a280c3270e09138e0128c22800f2fac00384e289fb13f41e4831f0ca513f637b86590e6a188429c872489cb07fc55043ab8756111a25ccd0705610bd65e380150696042417a807c89671ddc0ff81e914b9) (ReplayFast.packedGroup 6 0x4fc3d842bf85ba0efa029c2dd00a50ab61238820855713242334091812202aa151c4c70c050a6e25f843a851713142d74287849217a2082c1050df50a0e318841c84fb2aec55f835d131109563e88300848301ec3ef41f383e62f3a119c7d7060107061a887a3157106ce25e82ac835f1ac45e986a6817f02fc0a941ad8ed2324433b4199945e1ddc55b834c82930f141e3867c8277090431286c90df504c63108735048e1bda077c6cb01de1af2097c73d05021ba2094c60d0c2903e607c8cc70df904562ff86f6820701e417c40e38e2e1c4c37787190f3e1942049c5ab156a0f9a047c0d319f501fe155861480c3023c049868d00c21804071869f09a201fc320827f050a1a2c3438629195a04cc09e81470ea21aec34e407f8126038c34f868d03821a140308cc900fe1a6434981030d0e09f411e868b164a2d2c08a852c8207024c34680e30d3e332434c81030b1a1a72081c09301c61a7c0998cc90d3213443468161011e0a9429a852d0afa146c09780e10d2a11740f1847718b61a5a071c08f01261a340e0868500c209ec143828905021a1c320868b02d6040c0e98271036606640d28bb1067a121406280dd0d2606b428e84f918aa08b4104408f81261a240e0868505421a34030860102c208cc06f8129179a2f2c26a81310d3e208c1ee86970c8209fc14283d1018e1a2c343808f18aa04cc34984f50682317c2b2837101c61a52098c16f01be024c346823302c20184143828909860a04343864105621a2c29884f905463152094c0930d12180406f868d0466058434c84cf164a14d4296851b025204bc24b8640825f0704049868500c201fc34981ad0276066412a830c8253024c34c86890c021a3411980930d1a1a7c59285350afa058465b411583321b72082c65d05121cf2079c27f0dd503be14486468127024c07780f317021bba079c1c101de1ad430a809317962f34220843f00c21bf431886fb097a03cc326815705061b6c08286ed08f60dfc58786cd0de61174076813104520f94643818b00221dfa082c157097a0e145f886f281e716e437740ef81262f341db8441087e018413d80ef10460f743188415020a058408a8051025213244cd82b1062614c429a874109f214ac23780f3026a031c1ab83970cad04a613d862b181a0d0208ac27b051a182a082c27b051a142a077c09300c209ec318842f01de041413382ab00a2058418982b1018a14c427c85170b4603cc0cb80dd030211cc641861308d611443fb820c820b024c31880ef085e2f341db816f088201842dc8b650c32058415885310a6a13e42d1852b020a1c2c39e873100a211a4235831301e612641ab8538820b058415885310b4609ec140810500a20c4c0628115020604a208ac7f10dd104163f8870881df10bc5e5806103820b7c1c28c5f01de0aac2f1847302c21eda077c42f0b72236414d8161056214c42d187171336166c22487288127045430a86f7082a1bb423d86310df6131c04989570c99024e08a80930dfa0de43774093822a1bdc30a80930c9a0f2420a86ed029209341dd845d01da15fa049c631022a03bc376847b0dee05ac260861502c6070435a86fb020a0dfc58786cd0de60a94076809318ae0b3c3d740ef82d60454030827b01de06bc126824f054a03b41b2858a822b018413d81150c6204bc14583b70b32336c146c4790e810a2e13d8492825f045403f806104f61054097849307be1c4a097c59908b60edc1828cbe822b1054030812f04ce17fc1558051099e090c189859908b6045418f865f0ca2194c5908bb6825f18c40b5841500c2147c097870500a213f2097c42f025e018211bc24308b5060e22d87348293058c0e086b500c209ec260859305160a0c0a485790d7a1b6c37884f918be08dc64384a70d9905260b1831f057e31dc379857503060a32097c27b0b320edc66f8bc914a60524097451f84f61884306859902060edc5e443bb8c6203620d7c6150dee058c37d84c703821ad4030827b01de2e6c3788183035e147c2be83bb16cd060e0c0818308221b32077c6150dee058c37d86310de6115c60b40c1818203ba1ddc3b713cd04160b181050dea0eec1f685790c37168c3f8457f83821ad430a86fb00c215fc14185750db6146c1148181190e06bc62f86f08c2718ac06387f10cbd183631382810c2517fe65e8736825f05ac13d8049014e054c08284fd0b320edc615812f018a0c4a27ec62109fa1cda1b2c16b014e015c02c83648bc7195414487288b17327443c80ab0252024c0488589819a033c00a442f8992130c39e429b8536187430686250c36189c30f83ef08ae132421784711681142e64085f889fb0a1c14484c305021b1432c831305461b92155c627051217e2151c0c517610a3628d81ae84cf1c2c144864e81f30a1c142865e80c30a34151828d045a1a3434e82ab0a5a146c13385290a62168c2648061049a093c2cd869508d603b422e8367093208a40e582030d16096c07b80f918d90e3e43e8b7f11750a36146838f00c2070421b863114d2229c3408a61003a0aec29f85190b0e162427e428d80920e3c03081c1086e0284318891b16f629a414689cf14c20c0401481a51472162c2c344fd9472069453143ab875606540c989ac875721f40c7888c871f10541d5822d00c2070427e8181190e317c29e838e89fb)))) (q (q (ReplayFast.packedGroup 6 0x27520fec29311dd07e645c88a906a622c204ec09d03f207f44a2409d930213944f2405d892a321c04e40378242046c01b400d801a017221dc43b13d9119e0a08b04887b134c350442f843a062a039cbe700e5109647a835311d903ae06780eb02450de60328b96804f0074013885c813b027418c43558bee2b8c3a94123824604740a942cb93da289c0c888cc855b064444d426d8faa093205dc15304da02ea153c43d0e910a4e47888cf069e235a143c7d9049909be4fb88d7032228b212ac023121903465d48ae70605026e3bc8355124a24a2022c04502a6034404d801484270bf404d831c824b0494109887e824b0b5c16e888081cf02dc0ec40d38dde18643288719193e1c5a04fc00f06f101f614382a680eb0a0c03a8061020e049403e838d0822170c37786190e2e0ab4367407d870a039a03ac12519b216e403a81dd00ca0a6401680d280eb0494182810708020c0421b843f01fe03a4149838d00ea0b2c5d4809f16920dcc1b8815304de13c203ac30500fa095403a81be85270fec16a8385052618421f9c36d07e5107616b886687f30d1c203426b84d611f21fac6590b960c9c32943e785ae236a1edc41b0f8d0f0e391896b0e3625ea1d4c52f1859049620a839102490e8605185d286771c4c38683270bbd0a4e36c88910f9a2dfc149833a850f0e8412182868743171412285c8838b2e8c0e2438197b605ea18ac9bb141e064444b421d80220872083c381062a105a069cce1020e034a1c0c12501d20ca420a81c886fb13241b44365978a07221a6c0e9065302543fa416d82da293218fca1b0322275a092c125082e049418ac0610b860a0c45941c18c422efc3114125824a086414180e911662a4451f8a83035607020a7c9d916fe29c2092c1250ebe1a7434c86010d2a053c346413b975203a2092c13b043204940d5828311662a4451f8a8303832d1448f413b85aa04ec0ee875f08221a7434c86010d12131c5f98c7501b60fd44ec85a702fa15f436081c10d350c4e18e809d813a062a181c43505950bde3cc89028597027c0df42a78b82176412385d4852f06fc0744293814621ea10ec00f02220fe2102c18d001300241024219982a06c4632421781d2072404a81be83f7012c0af8328838b2c041c041c3835603a20e0c0610ba62a0c051891e835b07ec532413b8276136a0d0c0e9012a28c20b6ca8703d627520a1c8b9025f288c4ef412b812a03a2094cb1115ce2c041be41258ab60622084c0d90b85041e0ef80f90aa6157c4e740bb81760762081c2fb07520c540a9403d807a03fe15380e9883a070a071cb490929034e36586bd01a6183a01ec03d01bb018c06cc061082d035e182830107420bfa069cc910c8d023e19f83c280fb1f0c180407b835a18ea03bc35f140100f620a803c80cf250c4f7403d8392093c033805900ae02a4053824d007a03b40e08153017a205201ec24d00ee081c033827b00b2015c05480a700c20b8c0e28ba9007a2bec03e8153043206fc25184ab02660bdc3e08b65025500f603081c5049a01dc100805900ae02a4053803d060a023c03d8b810715023e1ed838a807b01dc0338061038a016402b80a7007a0a3c0998b49037e1e1c3978304807b01840e2824d040e080413d80a9014e08b4024807b007a206203ec1090205019e1278077045a081c033829300b2015c0548819014e0b9413d8049007b00f43f94067849a01dc100827b00b2015c05480a700c2019c0e2807b06020b9412e82ca80cf093403b8201014e016402b80a900c2071403d82e50266093403b8201014e0b8c18c827b00b2015c030822d00922e8c03e876f04ba019c1db83030e7e1d1425d822b01ba1faa033c0a705c609345d1805700b201dc099807d03ba02a4050826302a60874074872f00ce24c40a18a0680fb01840e2824d04f602a4053822d009201f40df81530f0e0c7c181880c80f710bc14b810703421f2c0a94077849e023c02c80570152029c03080a105c608b40ee83e7002a019c03b807b02a60c6406b8425049a03b40b680c50092034c180834c81a70e2c06940d78152029c047805900ae0492069c9ff028624aa047c05900ae02a4053808f084a02cc06b80a700ae016404780ff015210941b28061038a07741018271049a03b410c81bf02660b944f3805900ae02a421280c5045a012401e83b705aa0d4409480d9025e02662648312811f093c03081c500b202a405383e7049a0264099808f037d026605380a907ce0b94126805900ae005403081c50152029c04c80d3160a128c0df8c4319f5034e11680e30ee9026612680d30416085c04c830088772acc0f58a54885f0a5c083827902a612ac10c81be824b0934127812507ce33ba1a6c34d0e8a1d34266876a883b01840e243e7816602ec10543e5804a05fa1a6c745062612ea18fc72f020d0b863fd8494824b085c05d863f02a5047e092811f02a502fe399831f0e3902ee05d80be83832c441708bb4833306641a6835d03810f7e1dd8c5c868b0e6c1a243dd883614021e8c7610ec501ce18c8317175205040a68072804b00a4012426784ce1bb21e4c38b162e18e45da43bf80461f82012c021004a23fa1ddca6718710e5e180878906090dfe3ce83f686f30954182435195362dfc4f2433d8cf219c41928676861b1f14303427583a609d4254822885f3) (q (ReplayFast.packedGroup 6 0x3212140c7130bbe0cb437f42259972306411241f1850207c454a428185022a2c1a98a72850327141a78a6e84ef07240748433037d09ce1c98cd684870b6c1ab41bd862e06f418c423f855a284211bc02117d506ce19681b2846713241228c208367131c02785a5178505de0bb8a130366229401889cd0322296c52b82dd09be028c48c41fb85c6018a0f2c2dd0ec505de0bb88a50367029c5838a5c82ef297c48c817701d106a62738a8e82ef06ac52d8b45043228da0b3c0a7160d053e01882e08273124c0918a4908f504de1278cad049904761638033006a223a07ec86d00ce064435540f780c601d2059c38b09b502a602685d68107020c5c58176811b176c35f804f0d0d015e02b808c80e303ec2d840018bf201c432c80010152193411b86408153172c03881e50cb100060388659000202cc054400180e20004054c0710cb2058c030865b09960ffc2c085370c9a1904052c24305610006030865b0cb2000419286510ca6053c04b83b915ca195a038c0710cb902361c282c90886119c18e408991d60d7c4354071811201c432f408999b21942038c64d0992058412382b10c3614c202cc247054d00560af804d0992091c09c80a4800310a400a864f0cba000402c865b00c210c421985cb0ca6191404585f9009a057c2ca84ed09d613e42b4851b0fde32a404486490caa0604208822d0f72193202cc65d000210a42fc864d02c2091c3d440018cba005432784b7094610a42de85bb000202cc02c86590ca610c421a865b0c8a0cbc26282a10b9619440b78bc50d422e041c683cd076e197c32b844908e2119414d845508b2114c20f86490a0a03b426e8c5701ee02a42d3859f0a56146c5b88071056e023459c40a98cba005405986590c9e016432984310cb6194419785cb1702197c22481b30bf1016619183210239005625184290bf2005402c865307e2197407e865b098a059c32f81a90b962f141c280a90caa0edc09b8657079a19420d9c0810c8104de22b8471067e2f042b385690ade127409b85ac835317e400a80590ca6197407e865b03f619020b3c5f9002a19441ec80a881fb19442fc801501520f3432b83d90bf202a41db865d0cbe1124238864d0cbe01842e5815f086612ac1238c010366116413d828101de192432581d304e502a632e85f9002a128c202864d070a1f9c32a405980ae016200ac65d0cb2005432d843101fa194a00ac1630852282432780150b960cc40548166802b058c030865b0cba190412481a90466194c04b82c916d6194466e865707720052119c4cb064a165c14541a98caa0164681860480b319541f78429086210d432d86450542016432c84cb03520cc432885cb012e17e432e864108ae09242cd8c3706d2169c2cf82bd0ad6141c66e8bc1072a195a0d4c65b0cba115c2fc8c790af219042d182490ee501662fc84310cb6195432e84c50352172c04b864104920da415e8059063106a626288510c81015e164805682cf17e432984350c8a10c432d84c5167e31e2054c1670352165405485f8835313bc2bd8c790bf103f603085cb098e20a4054c04b0c81016632e83110bf2015c32a87e70c99015e25184b1070a325200ac2f10cae10d40d282f305d217e40b180970862196c2658b670aea15b407e864b0352016402b80a9002906a6178865705d210c432d84cb0bf2058c5b385750ada03f432585810a6e10d40d284ab10f209dc13d82af0c9902ce32781a9065a02ca0a7c6590ca208cc1788657029e196c26583310b960ccc31a85f9057a19540b18b67067e0d8a119c6590fd2172c0f2c3310cb6053e32c80610b960cb42fc806107ea193c32c814f00c20fd421886590c9e194432082df062e0bc432b865d04920ee42cc864c829f19040a786550f1633d432e86450fba19220a7c64100c2172c32e84c710a1047632d80b380c2172a053c0a705c60362053c0a7016600f426d40a7814e1aca059c0610165029e03080a701670b9420b40a7860204ec0a78c2d023a029c02c805705fe004c17a80b2814f04ec0a782ff00260d2409d814f185a029c0f280e8829f0c04182839b01671e3c07f80b2823b31ec17f40b38152029c059813b023a31ec119823e823b00f408e81dd05aa0b94141814e83cb04a45c2837a823b02a4053800b01fe02cc0f2823f023a0c121dfc025077d0b4e031810683db07b4634412d80120b4a067c32b19b503360b5812d019a033c24c44bb89761bfa0d4c1a90c9d12fe33c832b0ced06a6195865a802b06a400a4093878a024a169c2cf070a0b4a25dc71306561c520c1c1830df5070603081c084d709ac0f144a797ba1bf224ccbc70245111e24584d686af25b453e835714f10eb603c83ad088d0f2e20386ab031e019a071c0e301a10dde1bb8b16878f1f6c63786ca878b0f2c1e383c50cbd0f2e39b83cb0cb1125e03c82fa875b0eb417e44858de2194c13f86e0837306e43d340f985b2263a077c0f901dd04ae168866a815704ac055447b895e123a239c6f50dfa2dcc326446b8d9a166436a44698d7a1664362445b8b7e17ea181c24d00e901ee0a4807b0e8d049609289f885870ad4161417983da05e2170c2dd09bd0a4e12487c883e3271453b41ef8c2a116c31041b785c20c0a05eccd706860d241b381b7017906f60de8b60835b06b40f781f103ea278a0d6c1ef035a) (ReplayFast.packedGroup 6 0xee021818d01da00ec5818107043e083c07f814d027e0cbc1c682d50162008c5c889d0816304844e889d7138602c415d412182fe2dfc2848a4b0cfe29ba08dc2df06e503fe021818d043e039407681dd1606077c07f8b63068e07c2054c11b0242054a013c029004d01462f5805101521822040c081158905de3308065009105a60f1826103b10596470830911b505860fa81e082bf287c4ed817d116901ce5d48072829308740c64053860200ca00ec05310c2007449b405381ba0b944ba401d82be05244ad896b003a25e415d85450a26014c6044149843225340c8814902bf25ac16e897082932f444b5405380a603fc20383c3029218e44b74149889a101c13985f4826b019402940a58332084412f402380460074014885480ab01540fb4081836a0b741f34003814631845618511000606a203dc16502be185202bc061082a03da026c1e9039100ce33d803300ae01842e885fd02be0134339864300962de427c853117fe19a202bc679006619ec026867308ae1dcc2d485370cd200cc3a485fc806700cc33d404d8cf619a402682470bf9013633d80570cda013433b8669137e12b425f80610ba1013633d8669099201ec331845d01da015c33685fd02c2091c15885310a5a13e428b85290102018426a85d1009a00543c68323026a19c421881e308de190c0cb818106ce08a40e586651806096a040c057082d01ee02b85fd0cf61164336823b00f619e43b985a90a6e1d24334407b8cf601ec264866880f719ec03083eb0ba1015e33d80810ba2015c33b86690bfa091c40b81690b320c9c33c867105921e1403d80a50cc501ee164843108ba2ed433a807b074e13440f140a58102174402b86770cd219ec2fe858d0a62168c123859901be0aac1ae84f280af020433d86690b7e13242fe8247056214c427c814900ae32cc18c866280af029402b8c72814b0204334867b0bfa091c2648149014a102c09f85bf056214c428b82d50c86065c0c08075049e09340ee845d04521ec4601838e829302042fe85d10096190a052c669010219ec2fe82470ba2015c3388c290cf1020603086790bfa02940a484a30c6a020419e4149814a01840bb833d0c6a12ac33d85fd0cee0c4433c84c504920ff41db8669091a0522124c5fd0cf6160429b858d0cd1029633d80610cf213142fe82490cee31e42c08537014a190a124c5fd00c219e4040c38504ba19f40408668829305841238ce30a6a15f433b814916cd02060b0867b048e338c29885a30892020432140a5814a19a2019c5fd0492190a003c033000d0b6e100874e85b325141af8a0a838f006c67241b595662a9c16d88d6834706d40d1414b8d221c5c377814b0e2502e605c81c6858702e42c8410182020e4213ec1b90499097e13e82c3057e267a0fbc1f700c2217a113c01b032205ea05cc797101202e44098359100d02e6404881105b2202c3fe87cf100e0d7c3d680b904be203c31c83450fc60dac0f5880316fe0b54113425f87e2097a16cc353100d097e60885550a26097a113c2d901ba1dea05dc4a90176089a1b1c8a917a221ea1adcbbb13ed0d5e25585b315f108ce0b2823283d305ac05380aa82ef0e145e240ff8f6a03fc02981e902ed03fe0f5881a806f03fc01b40cd81fe0332135c0ff04d506e607f81b8869f03fc21740eb81fe03aa091c0ff024507ee07f81fa808b03fc022410381fe040a10ec0ff0439047e07f811e867f03fc397433b81fe0ed2198c0ff0ae1078e07f81e282a703fc0a9432f81fe1e02196c5d50d4a0c8c35442bf86b60afa18cc1610ac50c5e60d849116de03ce00080f3094d0c4e0ab8ca48623058c0ab867682b7056c31741c782be140a0decba9034a06f2036c43117520c4a024c97d130201240b38862809324e400e8049130625fc16e82bb0a7e1464036843717a2129410c858712b9067614681a680db25fc16e801d057614ec57a8bd1009201b44c184a5038e06ac0d8895d033a23f215fc35900a501b64bf893901b2029c43182d500c2028447e8573129e25f443182bf00da1dbc4ae40838042020a0e7c1cf18a901ae03585cd08b500ee01d80a716b90bd649d895102ce064443240518bd6013c02885c685db01842e142e3841e0932170c25116910b5e24f878e858f056c5ff42c384fa1b0c1ad8adc80b7029c02d40f985860b7407c42c3883a21aa14fc29f056f0d845f742ad8612106416142a59a12018419d40a582c20292038c3c100e102ee25780ba8537029c299403f807e1572048c0a7012102f615280bc83f70fcc1a340bf92122f4448e408580421f1a035c15702b2056c2e2406987561aba02acc9b017d014e4d18053132626344cb829b03f621d4176854509d22f84482405380a60b7c1564053931a265c14d899103f621d4176854509d2138429d8547006600743de87bb120a028c0298b37151e021402a896100d201ac0ab844b12b2064c2bb8b22855b105c15681fb10ea018448283a1132d0ab60fd8875055a25640c8894a855b07ec43a80e9035606c44b08997134e2d14482429b85ba21d40fdc94b014e07ec14d8307131a00a44cb899117520b5c5bd82bb0776256214dc03d05350a9e1cb8afa8537269c4c6899718e6264416b8029057614ec57a829b12b22dec01d8c15035625840ce8904853725ec0c78bd083c307840bb428b8146))) (q (q (ReplayFast.packedGroup 6 0x6c017819f15ea1424113817b149e289c0ca81dd14da079c21d404f930a00bc20d89ed156605cc2848af50386066a017c92315660944027898500be295405b802f04060762017c05f14aa013c4c289ed0042106c4028a6d03ea05fc59a85090a1e143457b85830a321204557802f1532095c2418421085a01c46738051155501c623084630585017e4f681eb04a62a640278985004205fc286851909022abc09380010a22139c12c805f0232056411b405f804207ac0bf850d0a322cd4222841b09fe163c02f8423085a2bb202fc17f0a1e160c2368a29089d014631c8cd7026a2aa2027c9ed03fe070c59a4043955a0b7c551404199fe04ba01dc10705be06f201cc2e7082d00b606e8106803f1dac3ad80e10e95003e00f806105aa00fc0078b031602333c169400f89a2007c16a843f00c200b466c8305060214bc2258039067e00ec3fc82ff001e017c0c683870cd500ee01b806d0216034201cc01f09a20b54180844b060a0edc2978cd900c2123c01c803b00da034460c8391025216145ac83a519f6027411684688077055c1804039831600dc019c00f01ad00b6019815302aa00ec24984d1091e007c21f802d006600e402082d5030201843fc835700be177c38b86910dde300c0278197099212e201dc01f05aa134421f802d01d200ec0f1833f08ee01043fc80510cea052a020c06100da177c38687170d221bbc65d804f011609143dc403b803e00b416a843f09a200cc01c806101d212a439f803b037205c420082d280772d540c68ae701c6117c335800f06da100417d83ae8073134423c8341021e0a3410c82790442010c0b44033887e0184019834108a2177c38b869104661bba019c13d09a2007c16a843f005a01843c1803b0ff2125c01c803307d21b7c2ef870d0d2205640a4834f0e2202f465d804f0b2a2ed423a84eb0e1e15b4038403b806e01b424a80d1183211741d640398066177c38687170d221c4c0ac808b036500b600f847f007e07845ad802d0076044c030843705aa018c14180230b8600e40ed80cb008205fc022c0b110fd01062868519084e21ca01dc0a9027100e634183e110ae020c43d402d850600ea00fc2d5003e018407b401f80c20b54031802d09a200e411a8041086e11fc2ab801f02a2322a020c2d501ba2d6403082d50b8607da01cc02d007210fc022833f010e0f5c020803d040e153c125845d025501063c783cf087e018416a833f073602941a38041001a1d5466240a585aa01841ba814d1989021e21f802d008a0cfc579808708ba0932043c06105aa1e3c1a58011001a04aa022caf304bd00b60b682d500c2018c016853d051a00e40808c02805b029403082d502021cac16a806102da00e405284d1046a0a34080811b181a123c03182c1005a039c621812d04560bf41ab81b700a6021c38886190bbe1ae438b86cf01f60a8405c402d80c20b54016824f049a082c0ea8045028e09a413b416d85aa093c16d838c814b00e4268848d0e7e124c23b816d15e610fc03082d5014a09ec16a8063045a02040bb8cbf042605320bbc1af01f20b2a0b6c40905f209320a8c09d084e2c640bf403980c20b54031830100c210fc66c830507a6055c17982d502a200e414b819d034e098c09b415185aa05420abc2d505fe003c02f82cf02a30e44335410f851e0a32085c45d183103e61af80f881cf080c073410383f60e9c62240cb8b8613ea028cba9082e01844a387b3060a059c02881fc81930f1c065405b873a0cea01bcc8700d900ae015805b006e153a058c85d06be222a026c7390df2013439387e70c450136311804d0e7202c439d8001193e1be2058c7390002031c05886d70476040c27c8531058e1be2058c1510e66134c39c80c901621b1c000815702161be409f8b7502da0abc1e085310e5a13e4087416d8dce1b4a085c479195a32ac31481e3021606ea087c7390002031c0a8873309a6032405886c708ee078c099810e82a31ce400082a30b0214dc2c686f8821f05b42f2410384760c4a064c00108ba1b5c39c80df04761be4163853109f20e62058c00101621ccc06486f88163077408186d7045e092c0584103820607a437c410383ba05dc076845d09a600040ab86f9052a08f4154847902a214d40f1872d0ab210a41e7810f07660ec417481030bca1c545d0871d01160c3c18582bd064632cc383410382de2e04198810282db0a4c34d416182da05844e4415d876e06c434883d30d3e1a64000815d07da160429b8b770d1906c61f18699076e1a34319868d00020a1413f86870d161664116823101d231440d88628843b08c412684da84230b7c1c841f7884a23420f4c28500010786148828c803f0efc00f41c78052071a0adc15702b5077e0e98224819b0334635412b85aa04aa0ebc231036b074c111416983ae08840b4405d85e201720d4cbe3183201d20ccc0a70699065e07f887c82c305840b64025804a00a40108922804b09544f6402380462e4443f80171215007e012890b003e24ea070c0e10b6d05361aa87850be504d61c982ee8197032c09a413f8992131437c412186d61eac5eb40ff832a0eac46381f5118a03fc21b88bb00520e3c1ed853d0572226207fc41705aa0e3a072c3770fda1042067cb75019e182a058c0cb00ca0072021c011031900ee01d80431606063407680e507f1) (ReplayFast.packedGroup 6 0x6c02a8061009a2884027826701e601fc08a82510996255c05380a1002e01644ee83dd007626ea02ccb7f02fa285a02ac857121205f4489404f806200d4028804f018a0832027c01b014e2884599804f0266055464e8879019a000402c80550c2e18d405940598266029c51088790dde1bb416286350a4e0e2c215405580c20134265827f0e9214c429a84f90afa1e8402a86ff058a0ef43814055826618d437181b50181013e0998333057a1c1431086f70c6a1cd41be87248037029c64e8879019a0004030804d004a0cac0278a210c42031c00d8058809f0094030804d06420b5402a804f17021bc4144872080b30094030804d06560b540538c9d1442188406786f7036a133436a80df039d014601a8031014e327443c80cd00d2011200dc01b00490116053834d007305741828690806b093405380ab02de3274018887904ea0334012803503462d243f48301054900d603080a7015605bc1168217026603cc0494031814e327443c80cd00c207740188ae7006a085464382b904e206ac194841705aa0b7c1a882d500c201340128cdb064a300c242805d05360d0c56b87950ee22cd45bf8a44806b00c464380a7065208440834031814e0d34018802500c203a45d480548063029c64e8879019a0094173803f0fea2b6c18e82a506020c1401883c9040a0832018c5e1049a1e4447c402f93560a2c4e8402b804a02840a740298daa0c943684027982610645c6402585060184026802f0332060c0f780590dee1bec30a8c7902c612d42bc849b1839006e030804d065604c2008c01101d100561d4830080231054008869d00c2174c347868d002a1802008c06100c6009c2198061112211040088025011a006a013c03d049e00960ee82ed0037009400d843711d2221447587c706be10641a9835910d62374471879111cd00760368416802721b4051809a802307740f98161035a02dc0b4400d807a00344aa8013003a06240c68011004e1284254827c804f1e3c0e28346803b097c10d8ba305ae0cec01c40139a0a004c03084150b85004e5818ae7190e1e3c12f803f0026093c67d84470806054c1cf80bc802700fc5968b03008e1e1c573878f04be078c1ce824f19f60cfc08f836507c500360098191003a0034013803d11a1009e0c881750302059c17a80fd038e09bc46a812106ba2324469801b082600d4013841705aa00a41b0836d16461534289829d0fa622ea014c6a317de228405288ca804f064409088c908260ad400d88d502ea009c351834317de22841c988cb088a106418487a4804f064409088c9082606041b0836d06760e7466b88a1004e094423e800f09122c8c45d854d0a260a72013c2b502f207b420d84190a4608fc465854b185a0c1c08e400d803a060420384db078601c402880870db2003402d401d802606440c0801d05aa009c06e886e804f059c07e812101f2020200ec027002600740c88029007a21ba014c029057e06440c0816701fa0484015835f10e2219c15d8413006a0f7c29d83090a8e0a7c434402b8052236c47b8413006a0aec1ef853b02ca151c14f401d804e004c0c0801d080e136c038805106be048403a843f0882017c53e800d03f60f7c1848a80804f004c0c88cc502ce0222009c18100ce022c0b38045013a0b54009802700ee00aa013c167004e0aec29d8547024200c4039835f19ee24f2039c9fb187a27f2018c2bf00e6283401889fa80e70d7c356893d00630e6c2098bd906c20d0a009c09d05aa022c0b380450062019c0ba89f713e627d409089e90036104c054836117b215342a4852509d215440588585073618e448580ad002613644e38b3705fe07444de825100e502c64f5841906120ab417584450726335c4e340a98d462fbc4e389eb014b1114156409d8116059c022803100ce05d404e89f713e627d4090841713d2006c09282b508260e341b0836d17b20cec2a6854b073a149466b834909b2271c05681d1088a094428282ad083627ac5a489bc813b022c0b3804500ce0afc013809d141a04841ad89fb14020aec209853b0a8e30f45ec82b713f902760458167004e0114018806702ea0d7c35689490242105c49e809d024a250420980c3057624d429d84450a8e0ab45ec82b7127d027615f809d00b6283204ec6ad00b70d1c1a4836d00b5022e16c89f08107063c44a40718796105c03880830462021e26d82e50db1020e1e58071046200741af805e80e310443518ba5068d017e26d812f05ca22e2028c01d014e1b641af8142803f186403086b300a2031c648801f0fce1b4c3ae83b7087901460ad82a90a6a15f429885a3022601442678ab5196a0ef41db805f0b361d74570875680bf0edc3b68ae1144901463b287590ece13342cd404f80c232c4026404388fa09ac132820a805f133409f86fa805721ac4a0819112a5006e00d81671559006e4f688cd00362ac4559802f086e010c0158a2700ea00c407481ab009e2a64579898509c6142428a82e30309013e2418187081a0e02015c02b0432290a021c02b14860864165402f8056290c10c82cb119a00ac5218219144e00c44f6801b005e06ac20b81870826010a017c02b14860694180869080572ac40158a99005e27b44918025033e2bd4284829d156500ae02888cd009e00bc4f68923033e2bd42848a4f03ba00aa028c92313da)) (q (ReplayFast.packedGroup 6 0x77421b800310b6221c479800900420f6c0e98b491139002621b800310b6221c47988a3149e00843e383db0a12103c44e852105c20732003c24f000b005c000c0dd0022001400680010016004a000c00d01ba135400080070b722c1400781410b3a0024168400d800a037426a8001000e2e84218801119b210dc1a18b5919ae00345828141134234142ce88530966022c051837500560f6c17b81e300862452002c0dd0002001c5d0830700220fec21b83390ac2144c0028b5919ae00346828337003227c426c817e801b00040038ba119ae0374090801d04da01d2002c00507f610dc0088007060e0ce42b0851300460374007800b0136101c127806703ba293a002c02301ba00040038ba10b7233641c68343000a04ac004c0090f1d001e00a800701ba004410e800d08ba0b343aa400d800e0374008833b001a1d5200ac38d0036009424380148037000422e801b013e0632012c00b071a001c06e80110676005400680ed06de09341218028803711741268056802b10fc00084d5067600341c18103060100360008033059d001e00080110b723364385830d000e18dc3a18c910cdd001e18684bd000e18b400d8667004e112402580f4800f0c34012802c800b006c0028015001a023c003400f962204a41814003886e23cc42d88df110e106404240018002105406e8030800300bc000822d082a042407486ff0d22000c377800f00f61c6426184b9030206dc46c80d28003004420a8000805f004401784150dfd00c61418109005100be65d8002805b11244cd4029915222dc01488b506b222e2014c1f9115e136c2da8857005222b43c98b53115500a62da879103f1005e1c8802c8017002c1278203049a0e341c8826d01da00fc00b81231705005e005824f040609b4103803f049a0e34076839102ce310c0048c150212005c18b8b59176a2d343f6802f163a00a40a9400b82ce01d41c6839100621354005806517da2d942dc818d05fa0392018c1dd043203a40d581090506215c44b88b7166a21ea017c43102ce051c05a831d066a01e4017803100ea06a401b87b3008e2b9c22e858903be04445b683a30d6607c2018c02f028e0cd403c82e908620c740b380c5045a081c2208b53071a0dc41d68389060a2e840758cd90212005c03f8105006202642b78472806313dc2d080f10c4a1fc4313402f849e051c218831d028a04f40b3807503522b9c22e80bb06750006000828080570004046402980021caa013c00106590096000806a8047000403e401f8002072200dc0010bcd005600085f0801b00042f74007800217b2002c0010b9d000e2ef8001814e06840018001002a0664116877480030054002800101910016003800d0006018420b82df05aa005414c824d041e0012003c003001a066410c824f00020804143400583ba000c0008207040200140038b7f12220d7c47d4007921624a447f891706fe0f92002c1dd0036029c000827b0006081c10080230142001400383e50a12144429084e717d628d44af83f7148d001e001822d014227844de89c713d202bc15a8006800b009405081e507a218f45bf853b000a26e42ee89c08037029c050801b003e18f45bf8876803f029c050887f07aa226a00dc0a710b22dfc42a400d80060054006801b187603bc1bc400d801a000a00dc003040e0002006c22d0019005600a80010035005601380a710f20664001802500c209ec0748295040200a45a48219092a00ac24582db002a014c00f87448057029c64e80030e7e33c2014c00301d2009c14a8207012a1efc0df824d04360cfc12f80e9033200941c882df060a2ea41524027814e21e409b80028037093c001c02f00c20a0c0cc804d014e041c06c82df004e009418083050276070401484c50006060406d83c908d5000e06c80a7020e0b7c09d802f06020664015803905060b5400182a7003500ae053810701b20b7c0cc8025005605ac0538c4f01221e6a017c0a7020e036416f8199004a00ae08682a480531c7c1928734804f0edc0cc8025004e0c141524027814e041c01382df012e0ccc1db8c530332029c51883c4804f0edc0cc802500c20c1425d40038006029c0508857121215cc4894003814e028400183150c7a1b62001c025014e0d8c05f8003005d006e00d86d906a60c7c0fc401b803622e4041888a8037288c020401790fa22ec463835f0092006c44f81eb16fe0d4c29e80171185006e45d801b114e231c1af831b0091006e46380ff117607d4502835306be14f446188c116a6012200bcb531181000602880350062029c64e8879019a02840ee801b0002005c011802710fe222442a888b05760f4431e84830a8201bc43b82b30b06220c2078b49089e06d411c4027814e008c0bf85110a860aec053888f031e011200bc001014e327443c80cd002e06540224017806200d40538c9d10f2033400b88930089005e0008031002e241c0c9802b1215005e0008031006a01440538c9d10f2033400b802703260112013c0a1136e120c0138afd136226a40eb8b48800300c401a80510036029c64e8879019a0004030804d004a02840ee8055022e057c01d804f002e01644ee84390412277c0e58483004e2bf44e989bb04822d246168afb038206d41e9802901aa0412027c87b16fe22a201dc03500a2029c64e8879019a00040ee80a10062) (ReplayFast.packedGroup 0 0x1f082a00141268109000e00f40008391041e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16473 : (runProg 6 (evenMask 217) (s16473,get4 s16473 0) p16473).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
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
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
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
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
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
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h42 h44 h70 h76 h84 h86 h88 h96 h104 h106 h114 h116 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u115 := (R u114 (R u113 Z2525 113) 114)
  have u117 := (R u114 (R u113 Z2526 113) 114)
  have u121 := (R u114 (R u113 Z2527 113) 114)
  have u97 := (R u114 (R u113 Z2528 113) 114)
  have u81 := (R u114 (R u113 Z2529 113) 114)
  have u50 := (R u114 Z2541 114)
  have u118 := (R u116 (R u114 (R u113 Z2568 113) 114) 116)
  have u122 := (R u116 (R u114 (R u113 Z2569 113) 114) 116)
  have u98 := (R u116 (R u114 (R u113 Z2570 113) 114) 116)
  have u82 := (R u116 (R u114 (R u113 Z2571 113) 114) 116)
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s16473 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6516 u44 44),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1315,(R (R (R Z7277 u82 82) u104 104) u122 122),Z1315,Z1315⟩,Z2493,(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z6755 u82 82),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1504,(R Z7666 u122 122),Z1504,Z1504⟩,Z3194,Z5186⟩,⟨⟨(R u79 Z646 79),(R Z6895 u70 70),(R u79 Z646 79),(R u79 Z646 79)⟩,(R (R (R (R Z1973 u70 70) u98 98) u104 104) u118 118),Z3456,(R (R Z5374 u22 22) u86 86)⟩,⟨⟨Z917,(R Z7123 u44 44),Z917,Z917⟩,Z2240,Z3764,(R Z6012 u44 44)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6587,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1382,(R Z7341 u118 118),Z1382,Z1382⟩,(R (R Z2775 u22 22) u50 50),(R (R (R Z4948 u22 22) u76 76) u86 86)⟩,⟨⟨Z353,(R Z6808 u98 98),Z353,Z353⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z7726 u44 44) u122 122),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z3249 127),(R (R Z5236 u84 84) u96 96)⟩,⟨⟨Z709,(R (R Z6987 u44 44) u70 70),Z709,Z709⟩,Z2036,Z3553,(R (R Z5396 u22 22) u86 86)⟩,⟨⟨Z1063,(R (R Z7165 u44 44) u118 118),Z1063,Z1063⟩,Z2329,Z3859,(R Z6103 u82 82)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z6667 u118 118),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1410,(R Z7439 u44 44),Z1410,Z1410⟩,(R u116 (R u88 Z2903 88) 116),(R (R (R Z5057 u22 22) u84 84) u86 86)⟩,⟨⟨(R u65 Z450 65),Z6833,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1787,(R (R Z7765 u98 98) u122 122),Z1787,Z1787⟩,(R u63 Z3267 63),(R (R (R Z5331 u22 22) u38 38) u86 86)⟩,⟨⟨(R u79 Z744 79),(R (R Z7046 u82 82) u104 104),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2109,Z3637,(R (R Z5708 u38 38) u96 96)⟩,⟨⟨(R u88 Z1218 88),(R (R Z7201 u82 82) u122 122),(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R u42 Z2355 42),(R (R Z4734 u76 76) u84 84),(R Z6174 u82 82)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z6736,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1480,(R Z7633 u98 98),Z1480,Z1480⟩,Z3075,Z5112⟩,⟨⟨(R u15 Z519 15),(R Z6862 u122 122),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1853,Z3359,(R (R Z5355 u22 22) u86 86)⟩,⟨⟨(R u15 Z764 15),(R Z7081 u122 122),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2189,Z3696,(R (R Z5809 u38 38) u124 124)⟩,⟨⟨Z1290,(R (R Z7238 u82 82) u98 98),Z1290,Z1290⟩,(R Z2396 u106 106),(R (R Z4791 u22 22) u86 86),(R (R Z6232 u82 82) u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6547 u98 98),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1336 u82 82) u122 122),(R (R (R Z7285 u44 44) u82 82) u118 118),(R (R Z1336 u82 82) u122 122),(R (R Z1336 u82 82) u122 122)⟩,(R Z2504 u104 104),(R (R (R Z4928 u38 38) u76 76) u84 84)⟩,⟨⟨(R u15 Z308 15),(R (R Z6762 u82 82) u118 118),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1516,(R Z7673 u44 44),Z1516,Z1516⟩,Z3213,(R (R (R Z5195 u22 22) u84 84) u86 86)⟩,⟨⟨(R u79 Z657 79),(R (R Z6905 u70 70) u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1978,Z3488,(R (R (R Z5380 u22 22) u86 86) u124 124)⟩,⟨⟨(R (R (R Z965 u81 81) u84 84) u115 115),(R (R Z7132 u44 44) u98 98),(R (R (R Z965 u81 81) u84 84) u115 115),(R (R (R Z965 u81 81) u84 84) u115 115)⟩,(R (R Z2290 u76 76) u106 106),Z3813,(R Z6028 u122 122)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6600 u122 122),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1392,(R Z7356 u98 98),Z1392,Z1392⟩,Z2806,(R (R Z4980 u76 76) u96 96)⟩,⟨⟨(R u88 Z396 88),(R Z6819 u98 98),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1627 u24 24),(R (R Z7741 u98 98) u104 104),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u127 Z3253 127),(R (R Z5260 u84 84) u96 96)⟩,⟨⟨(R Z718 u70 70),(R (R (R Z7000 u70 70) u98 98) u122 122),(R Z718 u70 70),(R Z718 u70 70)⟩,Z2040,Z3589,(R (R Z5407 u22 22) u86 86)⟩,⟨⟨(R (R Z1075 u81 81) u117 117),(R Z7173 u82 82),(R (R Z1075 u81 81) u117 117),(R (R Z1075 u81 81) u117 117)⟩,Z2339,Z3864,(R Z6131 u98 98)⟩⟩,⟨⟨⟨Z141,(R Z6676 u44 44),Z141,Z141⟩,⟨Z1414,Z7567,Z1414,Z1414⟩,(R u42 Z2977 42),(R (R Z5075 u22 22) u86 86)⟩,⟨⟨(R u42 Z475 42),(R Z6839 u98 98),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1796,(R (R Z7790 u44 44) u122 122),Z1796,Z1796⟩,(R u63 Z3271 63),(R (R (R Z5338 u22 22) u86 86) u124 124)⟩,⟨⟨(R u79 Z749 79),(R (R Z7051 u82 82) u118 118),(R u79 Z749 79),(R u79 Z749 79)⟩,(R (R (R Z2134 u97 97) u106 106) u121 121),Z3645,(R (R Z5722 u38 38) u96 96)⟩,⟨⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z7220 u82 82) u104 104),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,Z2364,(R (R Z4749 u76 76) u124 124),(R (R Z6195 u82 82) u98 98)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z6740,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1490,(R Z7641 u118 118),Z1490,Z1490⟩,(R (R Z3095 u44 44) u52 52),(R (R Z5139 u38 38) u96 96)⟩,⟨⟨(R u79 Z555 79),(R (R Z6867 u104 104) u118 118),(R u79 Z555 79),(R u79 Z555 79)⟩,Z1871,Z3380,(R (R (R Z5361 u22 22) u86 86) u124 124)⟩,⟨⟨(R u15 Z768 15),Z7107,(R u15 Z768 15),(R u15 Z768 15)⟩,(R Z2214 u44 44),Z3719,(R Z5813 u38 38)⟩,⟨⟨Z1296,(R (R Z7248 u82 82) u98 98),Z1296,Z1296⟩,Z2401,(R (R Z4857 u96 96) u124 124),(R Z6311 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6563 u98 98) u118 118),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1364,(R Z7297 u98 98),Z1364,Z1364⟩,(R (R u49 Z2524 49) u50 50),(R (R (R Z4939 u22 22) u76 76) u86 86)⟩,⟨⟨(R u79 Z328 79),(R Z6772 u104 104),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1536,(R (R Z7680 u44 44) u118 118),Z1536,Z1536⟩,(R Z3227 u118 118),(R (R (R (R Z5199 u22 22) u38 38) u84 84) u86 86)⟩,⟨⟨Z669,(R (R (R Z6916 u70 70) u82 82) u122 122),Z669,Z669⟩,Z2015,Z3495,(R (R (R Z5385 u22 22) u38 38) u86 86)⟩,⟨⟨Z973,(R Z7144 u122 122),Z973,Z973⟩,(R (R (R Z2294 u76 76) u106 106) u124 124),Z3826,(R (R Z6062 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6635 u44 44) u104 104),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1399,(R (R Z7390 u44 44) u118 118),Z1399,Z1399⟩,(R u127 Z2840 127),(R (R Z5008 u76 76) u96 96)⟩,⟨⟨(R u1 Z426 1),Z6823,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1631 u24 24),(R (R (R Z7752 u98 98) u104 104) u118 118),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u127 Z3257 127),(R (R Z5281 u38 38) u84 84)⟩,⟨⟨(R Z723 u70 70),(R (R Z7027 u44 44) u70 70),(R Z723 u70 70),(R Z723 u70 70)⟩,Z2050,Z3616,(R (R Z5411 u22 22) u86 86)⟩,⟨⟨(R u88 Z1156 88),(R Z7180 u82 82),(R u88 Z1156 88),(R u88 Z1156 88)⟩,Z2344,Z3875,Z6148⟩⟩,⟨⟨⟨Z161,(R (R Z6710 u118 118) u122 122),Z161,Z161⟩,⟨Z1447,(R Z7577 u122 122),Z1447,Z1447⟩,Z3018,(R (R (R Z5079 u22 22) u38 38) u86 86)⟩,⟨⟨(R Z506 u76 76),(R (R Z6843 u44 44) u98 98),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1815 u97 97) u115 115),(R (R Z7818 u44 44) u104 104),(R (R Z1815 u97 97) u115 115),(R (R Z1815 u97 97) u115 115)⟩,(R u127 Z3292 127),(R (R Z5344 u22 22) u86 86)⟩,⟨⟨(R u79 Z755 79),(R Z7058 u98 98),(R u79 Z755 79),(R u79 Z755 79)⟩,(R u42 Z2143 42),Z3665,(R Z5757 u38 38)⟩,⟨⟨Z1260,(R (R Z7228 u82 82) u98 98),Z1260,Z1260⟩,Z2378,(R Z4759 u38 38),(R Z6211 u82 82)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6744,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1494,(R (R Z7647 u44 44) u98 98),Z1494,Z1494⟩,(R u63 Z3127 63),(R Z5157 u38 38)⟩,⟨⟨(R Z589 u44 44),(R Z6873 u122 122),(R Z589 u44 44),(R Z589 u44 44)⟩,Z1899,Z3397,(R (R (R Z5365 u22 22) u86 86) u96 96)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z7111 u104 104),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,Z2223,Z3739,(R Z5915 u98 98)⟩,⟨⟨Z1301,(R (R (R Z7252 u44 44) u82 82) u98 98),Z1301,Z1301⟩,(R u63 (R u15 Z2421 15) 63),Z4867,(R Z6423 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6575 u104 104),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1375,(R Z7336 u104 104),Z1375,Z1375⟩,(R u49 Z2706 49),(R (R (R (R Z4943 u22 22) u38 38) u76 76) u86 86)⟩,⟨⟨(R u79 Z340 79),Z6782,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R Z7690 u98 98) u104 104),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,(R u63 Z3237 63),(R (R (R Z5204 u22 22) u84 84) u86 86)⟩,⟨⟨Z694,(R (R Z6970 u70 70) u122 122),Z694,Z694⟩,(R Z2025 u104 104),Z3517,(R (R (R Z5389 u22 22) u38 38) u86 86)⟩,⟨⟨Z1023,(R Z7158 u44 44),Z1023,Z1023⟩,Z2319,Z3832,(R (R Z6084 u44 44) u70 70)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z6647 u104 104) u118 118),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1403,Z7423,Z1403,Z1403⟩,Z2873,(R (R Z5021 u38 38) u76 76)⟩,⟨⟨(R u65 Z441 65),(R Z6828 u122 122),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7758 u98 98) u122 122),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u127 Z3263 127),(R (R (R Z5318 u22 22) u38 38) u86 86)⟩,⟨⟨(R u15 Z735 15),(R Z7042 u82 82),(R u15 Z735 15),(R u15 Z735 15)⟩,(R Z2054 u38 38),Z3620,(R (R (R Z5415 u22 22) u86 86) u124 124)⟩,⟨⟨(R u88 Z1162 88),(R Z7189 u82 82),(R u88 Z1162 88),(R u88 Z1162 88)⟩,(R u42 Z2349 42),Z3883,(R Z6163 u118 118)⟩⟩,⟨⟨⟨Z180,(R (R Z6721 u70 70) u98 98),Z180,Z180⟩,⟨Z1464,(R (R Z7613 u44 44) u104 104),Z1464,Z1464⟩,(R u63 Z3025 63),(R (R Z5084 u22 22) u86 86)⟩,⟨⟨(R Z510 u106 106),(R Z6851 u44 44),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1822,(R (R Z7836 u44 44) u122 122),Z1822,Z1822⟩,Z3317,(R (R (R Z5350 u22 22) u86 86) u124 124)⟩,⟨⟨(R u15 Z760 15),(R Z7067 u122 122),(R u15 Z760 15),(R u15 Z760 15)⟩,(R u42 Z2153 42),Z3686,(R Z5803 u38 38)⟩,⟨⟨(R (R Z1286 u81 81) u121 121),(R (R Z7233 u44 44) u82 82),(R (R Z1286 u81 81) u121 121),(R (R Z1286 u81 81) u121 121)⟩,Z2388,(R (R Z4782 u84 84) u124 124),(R Z6220 u82 82)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z6751 u82 82),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1499,Z7654,Z1499,Z1499⟩,(R u127 Z3154 127),(R Z5162 u38 38)⟩,⟨⟨(R u15 Z621 15),(R (R Z6883 u118 118) u122 122),(R u15 Z621 15),(R u15 Z621 15)⟩,(R Z1919 u97 97),Z3434,(R (R (R Z5370 u22 22) u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z7116 u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2235,Z3760,Z5995⟩,⟨⟨Z1305,(R (R Z7258 u82 82) u104 104),Z1305,Z1305⟩,(R u127 (R u79 Z2447 79) 127),(R (R (R Z4905 u22 22) u76 76) u86 86),(R Z6474 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6535 u98 98),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1317,(R (R Z7278 u44 44) u82 82),Z1317,Z1317⟩,Z2496,(R (R Z4924 u76 76) u84 84)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z6756 u82 82),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1510,(R (R Z7668 u44 44) u104 104),Z1510,Z1510⟩,Z3195,Z5189⟩,⟨⟨(R u79 Z647 79),(R (R Z6896 u44 44) u70 70),(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R (R Z1974 u70 70) u104 104) u118 118),Z3460,(R (R Z5377 u22 22) u86 86)⟩,⟨⟨Z922,(R Z7126 u118 118),Z922,Z922⟩,Z2241,Z3773,Z6016⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6588,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1388,(R Z7342 u122 122),Z1388,Z1388⟩,(R (R (R Z2776 u22 22) u38 38) u50 50),(R (R (R Z4949 u22 22) u76 76) u86 86)⟩,⟨⟨Z366,(R Z6813 u44 44),Z366,Z366⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7734 u98 98) u104 104),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u127 Z3250 127),(R (R Z5245 u84 84) u124 124)⟩,⟨⟨Z710,(R (R (R Z6994 u70 70) u98 98) u104 104),Z710,Z710⟩,Z2037,Z3560,(R (R Z5403 u22 22) u86 86)⟩,⟨⟨(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R Z7166 u44 44) u122 122),(R (R (R Z1071 u81 81) u86 86) u117 117),(R (R (R Z1071 u81 81) u86 86) u117 117)⟩,Z2330,Z3860,(R Z6104 u82 82)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z6671 u122 122),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1411,(R (R Z7446 u98 98) u104 104),Z1411,Z1411⟩,(R u49 Z2920 49),(R (R Z5064 u38 38) u84 84)⟩,⟨⟨(R u65 Z452 65),(R Z6834 u44 44),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1788,(R (R Z7777 u44 44) u104 104),Z1788,Z1788⟩,(R u63 Z3268 63),(R (R Z5335 u22 22) u86 86)⟩,⟨⟨(R u79 Z746 79),(R Z7047 u82 82),(R u79 Z746 79),(R u79 Z746 79)⟩,(R (R (R Z2130 u97 97) u106 106) u121 121),Z3639,(R (R Z5715 u96 96) u124 124)⟩,⟨⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R Z7215 u82 82),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,Z2358,(R (R (R Z4735 u22 22) u76 76) u86 86),(R Z6184 u82 82)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z6737,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1481,Z7635,Z1481,Z1481⟩,Z3084,(R Z5118 u38 38)⟩,⟨⟨(R u15 Z531 15),(R Z6863 u104 104),(R u15 Z531 15),(R u15 Z531 15)⟩,(R u116 Z1854 116),Z3372,(R (R Z5357 u22 22) u86 86)⟩,⟨⟨(R u15 Z765 15),Z7095,(R u15 Z765 15),(R u15 Z765 15)⟩,(R Z2210 u44 44),Z3697,(R Z5810 u38 38)⟩,⟨⟨Z1292,(R (R Z7241 u82 82) u104 104),Z1292,Z1292⟩,(R Z2397 u106 106),(R (R Z4795 u22 22) u86 86),(R Z6255 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6551 u44 44) u98 98),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1339 u82 82) u122 122),(R (R (R Z7286 u44 44) u82 82) u122 122),(R (R Z1339 u82 82) u122 122),(R (R Z1339 u82 82) u122 122)⟩,(R Z2505 u104 104),(R (R (R Z4935 u76 76) u84 84) u124 124)⟩,⟨⟨(R u15 Z309 15),(R (R Z6763 u82 82) u122 122),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1519,Z7674,Z1519,Z1519⟩,Z3219,(R (R (R Z5196 u22 22) u84 84) u86 86)⟩,⟨⟨(R u79 Z658 79),(R (R (R Z6907 u70 70) u82 82) u98 98),(R u79 Z658 79),(R u79 Z658 79)⟩,Z2001,Z3489,(R (R Z5381 u22 22) u86 86)⟩,⟨⟨(R (R (R Z966 u81 81) u84 84) u115 115),(R Z7133 u98 98),(R (R (R Z966 u81 81) u84 84) u115 115),(R (R (R Z966 u81 81) u84 84) u115 115)⟩,(R (R (R Z2291 u76 76) u106 106) u124 124),Z3816,(R Z6030 u70 70)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6603 u104 104),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1393,(R (R Z7357 u44 44) u98 98),Z1393,Z1393⟩,(R u63 Z2814 63),(R (R Z4989 u76 76) u124 124)⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z6820,(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨(R Z1628 u24 24),(R (R Z7748 u98 98) u104 104),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R u127 Z3254 127),(R (R (R Z5266 u84 84) u96 96) u124 124)⟩,⟨⟨(R Z719 u70 70),(R (R (R Z7017 u44 44) u70 70) u104 104),(R Z719 u70 70),(R Z719 u70 70)⟩,Z2047,Z3613,(R (R Z5408 u22 22) u86 86)⟩,⟨⟨Z1129,(R Z7176 u82 82),Z1129,Z1129⟩,Z2340,Z3866,Z6135⟩⟩,⟨⟨⟨Z158,(R (R Z6683 u44 44) u118 118),Z158,Z158⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R Z7568 u98 98),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,(R u42 Z2981 42),(R (R Z5076 u22 22) u86 86)⟩,⟨⟨(R u42 Z478 42),(R Z6840 u98 98),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1809,(R (R Z7798 u44 44) u104 104),Z1809,Z1809⟩,(R u63 Z3272 63),(R (R Z5339 u22 22) u86 86)⟩,⟨⟨(R u79 Z750 79),(R (R Z7052 u82 82) u122 122),(R u79 Z750 79),(R u79 Z750 79)⟩,(R (R Z2135 u97 97) u121 121),Z3649,(R (R (R Z5723 u38 38) u96 96) u124 124)⟩,⟨⟨Z1235,(R (R Z7222 u44 44) u82 82),Z1235,Z1235⟩,(R u42 Z2367 42),(R (R Z4752 u22 22) u86 86),(R (R Z6196 u82 82) u98 98)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z6741 u104 104),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1491,(R Z7642 u122 122),Z1491,Z1491⟩,(R (R Z3096 u44 44) u52 52),(R Z5144 u96 96)⟩,⟨⟨(R u79 Z556 79),(R (R Z6868 u104 104) u122 122),(R u79 Z556 79),(R u79 Z556 79)⟩,(R Z1892 u38 38),Z3392,(R (R Z5362 u22 22) u86 86)⟩,⟨⟨(R u79 Z786 79),(R Z7108 u98 98),(R u79 Z786 79),(R u79 Z786 79)⟩,Z2217,Z3722,(R (R Z5814 u38 38) u124 124)⟩,⟨⟨Z1297,(R (R Z7249 u82 82) u98 98),Z1297,Z1297⟩,(R u63 (R u15 Z2411 15) 63),(R Z4859 u38 38),Z6336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6567 u98 98) u122 122),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1366,(R Z7331 u122 122),Z1366,Z1366⟩,(R u49 Z2610 49),(R (R (R Z4940 u22 22) u76 76) u86 86)⟩,⟨⟨(R u79 Z331 79),(R Z6777 u118 118),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1545,(R (R Z7681 u44 44) u122 122),Z1545,Z1545⟩,(R (R Z3228 u118 118) u122 122),(R (R (R Z5200 u22 22) u84 84) u86 86)⟩,⟨⟨Z671,(R Z6920 u70 70),Z671,Z671⟩,Z2016,Z3496,(R (R (R Z5386 u22 22) u38 38) u86 86)⟩,⟨⟨Z978,(R Z7151 u122 122),Z978,Z978⟩,Z2295,Z3829,(R (R Z6063 u70 70) u98 98)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6636 u44 44) u104 104),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1400,(R (R Z7391 u44 44) u122 122),Z1400,Z1400⟩,(R u127 Z2841 127),(R (R (R Z5010 u76 76) u96 96) u124 124)⟩,⟨⟨(R u65 Z434 65),(R Z6824 u44 44),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z7753 u98 98) u104 104) u122 122),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u127 Z3258 127),(R (R (R Z5283 u38 38) u84 84) u124 124)⟩,⟨⟨(R u15 Z727 15),(R (R (R Z7030 u44 44) u70 70) u122 122),(R u15 Z727 15),(R u15 Z727 15)⟩,(R Z2051 u38 38),Z3617,(R (R Z5412 u22 22) u86 86)⟩,⟨⟨(R u88 Z1158 88),(R (R Z7181 u82 82) u104 104),(R u88 Z1158 88),(R u88 Z1158 88)⟩,Z2345,Z3877,(R Z6151 u44 44)⟩⟩,⟨⟨⟨Z163,(R Z6713 u70 70),Z163,Z163⟩,⟨Z1452,(R Z7587 u122 122),Z1452,Z1452⟩,(R u63 Z3019 63),(R (R Z5080 u22 22) u86 86)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z6844 u98 98),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1817 u97 97) u115 115),(R (R (R Z7825 u44 44) u104 104) u118 118),(R (R Z1817 u97 97) u115 115),(R (R Z1817 u97 97) u115 115)⟩,(R u127 Z3293 127),(R (R Z5346 u22 22) u86 86)⟩,⟨⟨(R u79 Z757 79),(R Z7061 u104 104),(R u79 Z757 79),(R u79 Z757 79)⟩,(R u42 Z2144 42),Z3668,(R Z5758 u38 38)⟩,⟨⟨Z1262,(R Z7230 u82 82),Z1262,Z1262⟩,Z2382,(R (R (R Z4768 u22 22) u84 84) u86 86),(R Z6212 u82 82)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z6746 u118 118),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1495,(R Z7648 u98 98),Z1495,Z1495⟩,(R u63 Z3128 63),(R Z5159 u38 38)⟩,⟨⟨(R Z590 u44 44),(R (R Z6876 u44 44) u118 118),(R Z590 u44 44),(R Z590 u44 44)⟩,Z1901,Z3399,(R (R (R Z5367 u22 22) u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z7112,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,Z2224,Z3756,(R Z5935 u44 44)⟩,⟨⟨Z1302,(R (R Z7253 u82 82) u98 98),Z1302,Z1302⟩,(R u127 (R u79 Z2437 79) 127),(R Z4868 u38 38),(R Z6432 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6579,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1376,Z7337,Z1376,Z1376⟩,(R u49 Z2707 49),(R (R (R Z4944 u22 22) u76 76) u86 86)⟩,⟨⟨(R u79 Z341 79),(R Z6783 u98 98),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z7692 u44 44) u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u63 Z3241 63),(R (R (R Z5205 u22 22) u84 84) u86 86)⟩,⟨⟨Z703,(R Z6971 u70 70),Z703,Z703⟩,(R Z2027 u104 104),Z3536,(R (R Z5393 u22 22) u86 86)⟩,⟨⟨(R Z1045 u22 22),Z7159,(R Z1045 u22 22),(R Z1045 u22 22)⟩,Z2326,Z3847,(R Z6088 u70 70)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z6651 u104 104) u122 122),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1404,(R Z7424 u98 98),Z1404,Z1404⟩,(R (R Z2881 u24 24) u52 52),(R (R Z5025 u38 38) u76 76)⟩,⟨⟨(R u65 Z446 65),(R Z6829 u98 98),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1735 u38 38) u50 50),(R (R Z7759 u44 44) u98 98),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,Z3264,(R (R Z5323 u22 22) u86 86)⟩,⟨⟨(R u15 Z741 15),(R (R Z7043 u82 82) u98 98),(R u15 Z741 15),(R u15 Z741 15)⟩,(R Z2056 u38 38),Z3632,(R (R Z5416 u22 22) u86 86)⟩,⟨⟨Z1168,(R Z7190 u82 82),Z1168,Z1168⟩,Z2351,(R (R Z4125 u22 22) u86 86),(R Z6165 u122 122)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z6726 u44 44) u70 70),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1470,(R (R Z7617 u104 104) u122 122),Z1470,Z1470⟩,(R u63 Z3037 63),(R (R Z5085 u22 22) u86 86)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z6855 u122 122),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1825,(R Z7839 u122 122),Z1825,Z1825⟩,Z3318,(R (R (R Z5352 u22 22) u86 86) u96 96)⟩,⟨⟨(R u15 Z761 15),Z7070,(R u15 Z761 15),(R u15 Z761 15)⟩,(R u42 Z2154 42),Z3689,(R (R Z5805 u38 38) u124 124)⟩,⟨⟨(R (R Z1287 u81 81) u121 121),(R Z7234 u82 82),(R (R Z1287 u81 81) u121 121),(R (R Z1287 u81 81) u121 121)⟩,Z2389,(R (R Z4785 u22 22) u86 86),(R (R Z6226 u82 82) u118 118)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z6752 u82 82),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1500,(R Z7655 u44 44),Z1500,Z1500⟩,(R u127 Z3166 127),(R (R Z5163 u38 38) u124 124)⟩,⟨⟨(R u15 Z622 15),(R (R Z6884 u70 70) u82 82),(R u15 Z622 15),(R u15 Z622 15)⟩,(R (R Z1920 u97 97) u117 117),Z3437,(R (R (R (R Z5371 u22 22) u86 86) u96 96) u124 124)⟩,⟨⟨(R (R Z887 u22 22) u50 50),(R Z7117 u122 122),(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,Z2236,Z3761,(R Z6003 u104 104)⟩,⟨⟨Z1306,(R (R Z7264 u82 82) u122 122),Z1306,Z1306⟩,Z2454,(R (R Z4910 u76 76) u96 96),(R Z6476 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6541 u98 98) u104 104),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1320,(R (R Z7282 u82 82) u122 122),Z1320,Z1320⟩,(R Z2501 u104 104),(R (R (R Z4926 u76 76) u84 84) u96 96)⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z6757 u82 82) u104 104),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1512,(R (R Z7671 u104 104) u118 118),Z1512,Z1512⟩,Z3198,(R (R (R Z5193 u22 22) u84 84) u86 86)⟩,⟨⟨(R u79 Z648 79),(R (R Z6900 u70 70) u122 122),(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R (R (R Z1976 u70 70) u98 98) u104 104) u118 118),Z3463,(R (R Z5378 u22 22) u86 86)⟩,⟨⟨Z938,(R (R Z7130 u98 98) u104 104),Z938,Z938⟩,Z2273,Z3774,(R Z6023 u118 118)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6595 u118 118),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1389,(R Z7348 u44 44),Z1389,Z1389⟩,(R (R (R Z2778 u22 22) u38 38) u50 50),(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124)⟩,⟨⟨(R Z378 u24 24),(R Z6817 u122 122),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7736 u44 44) u98 98),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u127 Z3251 127),(R (R Z5258 u84 84) u96 96)⟩,⟨⟨Z713,(R (R Z6995 u70 70) u98 98),Z713,Z713⟩,Z2038,Z3561,(R (R Z5404 u22 22) u86 86)⟩,⟨⟨(R (R (R Z1072 u81 81) u86 86) u117 117),(R Z7169 u122 122),(R (R (R Z1072 u81 81) u86 86) u117 117),(R (R (R Z1072 u81 81) u86 86) u117 117)⟩,Z2331,Z3861,Z6110⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z6672 u122 122),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1412,(R (R Z7448 u44 44) u98 98),Z1412,Z1412⟩,(R u49 Z2921 49),(R (R Z5073 u22 22) u86 86)⟩,⟨⟨Z459,(R Z6837 u118 118),Z459,Z459⟩,⟨Z1789,(R (R Z7781 u104 104) u122 122),Z1789,Z1789⟩,(R u63 Z3269 63),(R (R Z5336 u22 22) u86 86)⟩,⟨⟨(R u79 Z747 79),(R (R Z7048 u44 44) u82 82),(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R Z2131 u97 97) u106 106),Z3641,(R (R Z5717 u38 38) u96 96)⟩,⟨⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R Z7216 u82 82),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,(R u42 Z2360 42),(R (R Z4740 u76 76) u96 96),(R Z6192 u82 82)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z6738 u98 98),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1482,(R Z7636 u104 104),Z1482,Z1482⟩,(R (R Z3092 u44 44) u52 52),(R Z5129 u38 38)⟩,⟨⟨(R u79 Z550 79),(R (R Z6864 u44 44) u104 104),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u116 Z1864 116),Z3375,(R (R Z5359 u22 22) u86 86)⟩,⟨⟨(R u15 Z766 15),(R Z7097 u98 98),(R u15 Z766 15),(R u15 Z766 15)⟩,(R Z2211 u44 44),Z3716,(R Z5811 u38 38)⟩,⟨⟨Z1293,(R (R Z7243 u44 44) u82 82),Z1293,Z1293⟩,(R Z2399 u106 106),(R (R Z4796 u22 22) u86 86),(R Z6276 u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6552 u44 44) u98 98),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1340 u82 82) u122 122),(R (R Z7289 u82 82) u122 122),(R (R Z1340 u82 82) u122 122),(R (R Z1340 u82 82) u122 122)⟩,(R u49 Z2514 49),(R (R (R Z4937 u22 22) u76 76) u86 86)⟩,⟨⟨(R u15 Z314 15),Z6768,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1532,(R Z7677 u122 122),Z1532,Z1532⟩,(R (R Z3224 u118 118) u122 122),(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96)⟩,⟨⟨(R u79 Z659 79),(R (R (R Z6910 u70 70) u82 82) u104 104),(R u79 Z659 79),(R u79 Z659 79)⟩,Z2002,Z3491,(R (R (R Z5382 u22 22) u38 38) u86 86)⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u115 115),(R (R Z7136 u98 98) u122 122),(R (R (R Z967 u81 81) u84 84) u115 115),(R (R (R Z967 u81 81) u84 84) u115 115)⟩,(R (R (R Z2292 u76 76) u106 106) u124 124),Z3817,(R (R Z6034 u70 70) u82 82)⟩⟩,⟨⟨⟨(R (R (R Z87 u70 70) u82 82) u98 98),Z6616,(R (R (R Z87 u70 70) u82 82) u98 98),(R (R (R Z87 u70 70) u82 82) u98 98)⟩,⟨Z1394,(R (R Z7361 u98 98) u122 122),Z1394,Z1394⟩,(R u63 Z2815 63),(R (R Z5002 u76 76) u96 96)⟩,⟨⟨Z406,Z6821,Z406,Z406⟩,⟨Z1629,(R (R (R Z7749 u44 44) u98 98) u104 104),Z1629,Z1629⟩,(R u127 Z3255 127),(R (R Z5268 u38 38) u84 84)⟩,⟨⟨(R Z721 u70 70),(R (R Z7022 u44 44) u70 70),(R Z721 u70 70),(R Z721 u70 70)⟩,Z2048,Z3614,(R (R Z5409 u22 22) u86 86)⟩,⟨⟨(R Z1153 u24 24),(R Z7177 u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,Z2341,Z3868,(R Z6143 u104 104)⟩⟩,⟨⟨⟨Z159,(R (R Z6687 u44 44) u122 122),Z159,Z159⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R Z7571 u104 104),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,(R u42 Z2984 42),(R (R (R Z5077 u22 22) u86 86) u96 96)⟩,⟨⟨Z491,(R (R Z6841 u98 98) u104 104),Z491,Z491⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7803 u44 44),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u63 Z3273 63),(R (R (R Z5341 u22 22) u86 86) u96 96)⟩,⟨⟨(R u79 Z751 79),Z7056,(R u79 Z751 79),(R u79 Z751 79)⟩,(R u42 Z2141 42),Z3651,(R Z5747 u96 96)⟩,⟨⟨Z1257,(R (R Z7226 u82 82) u122 122),Z1257,Z1257⟩,Z2376,(R Z4757 u96 96),(R Z6199 u82 82)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z6742,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1492,(R (R Z7645 u98 98) u104 104),Z1492,Z1492⟩,(R (R Z3097 u44 44) u52 52),(R Z5148 u38 38)⟩,⟨⟨(R u79 Z557 79),(R Z6869 u44 44),(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1894 u38 38),Z3394,(R (R (R Z5363 u22 22) u86 86) u96 96)⟩,⟨⟨(R u79 Z788 79),Z7109,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2218,Z3733,(R (R Z5816 u38 38) u124 124)⟩,⟨⟨Z1298,(R (R (R Z7250 u82 82) u98 98) u104 104),Z1298,Z1298⟩,(R u63 (R u15 Z2417 15) 63),Z4862,(R Z6346 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z6568 u98 98) u122 122),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1369,Z7332,Z1369,Z1369⟩,(R u116 (R u114 Z2685 114) 116),(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96)⟩,⟨⟨(R u79 Z334 79),(R Z6778 u122 122),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z7684 u122 122),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,(R (R Z3229 u118 118) u122 122),(R (R (R Z5202 u22 22) u84 84) u86 86)⟩,⟨⟨Z690,(R (R Z6936 u70 70) u98 98),Z690,Z690⟩,Z2019,Z3498,(R (R (R Z5387 u22 22) u38 38) u86 86)⟩,⟨⟨Z984,(R (R Z7153 u44 44) u104 104),Z984,Z984⟩,Z2301,Z3830,(R Z6067 u70 70)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z6639 u104 104),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1401,(R Z7413 u98 98),Z1401,Z1401⟩,(R u127 Z2852 127),(R (R Z5012 u38 38) u76 76)⟩,⟨⟨(R u65 Z437 65),Z6825,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7754 u44 44) u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u127 Z3260 127),(R (R (R Z5316 u22 22) u86 86) u96 96)⟩,⟨⟨(R u15 Z731 15),(R Z7040 u82 82),(R u15 Z731 15),(R u15 Z731 15)⟩,(R Z2052 u38 38),Z3618,(R (R (R Z5413 u22 22) u86 86) u124 124)⟩,⟨⟨(R u88 Z1159 88),(R (R Z7186 u82 82) u118 118),(R u88 Z1159 88),(R u88 Z1159 88)⟩,Z2347,Z3880,(R Z6152 u44 44)⟩⟩,⟨⟨⟨Z164,(R (R Z6714 u70 70) u82 82),Z164,Z164⟩,⟨Z1455,(R (R Z7590 u98 98) u104 104),Z1455,Z1455⟩,(R u63 Z3023 63),(R (R Z5082 u22 22) u86 86)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z6846 u98 98) u118 118),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1818,(R (R (R Z7826 u44 44) u104 104) u122 122),Z1818,Z1818⟩,(R u127 Z3298 127),(R (R Z5348 u22 22) u86 86)⟩,⟨⟨Z758,Z7062,Z758,Z758⟩,(R u42 Z2145 42),Z3670,(R Z5792 u38 38)⟩,⟨⟨Z1264,(R (R Z7231 u82 82) u104 104),Z1264,Z1264⟩,Z2383,(R (R Z4773 u84 84) u96 96),(R (R Z6215 u44 44) u82 82)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z6747 u122 122),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1496,(R (R Z7650 u98 98) u118 118),Z1496,Z1496⟩,(R u63 Z3140 63),(R Z5160 u38 38)⟩,⟨⟨(R Z591 u44 44),(R (R Z6877 u44 44) u122 122),(R Z591 u44 44),(R Z591 u44 44)⟩,Z1906,Z3432,(R (R (R Z5368 u22 22) u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z7113 u44 44),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,Z2229,Z3758,(R Z5963 u82 82)⟩,⟨⟨Z1303,(R (R (R Z7255 u82 82) u98 98) u118 118),Z1303,Z1303⟩,(R u127 (R u79 Z2443 79) 127),(R Z4872 u38 38),(R Z6448 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6583 u44 44),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1377,(R Z7338 u44 44),Z1377,Z1377⟩,(R u49 Z2719 49),(R (R (R Z4946 u22 22) u76 76) u86 86)⟩,⟨⟨(R u79 Z344 79),(R Z6788 u44 44),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z7698 u104 104),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u63 Z3247 63),(R (R (R (R Z5206 u22 22) u84 84) u86 86) u124 124)⟩,⟨⟨Z704,(R (R Z6972 u70 70) u98 98),Z704,Z704⟩,(R Z2028 u104 104),Z3539,(R (R Z5394 u22 22) u86 86)⟩,⟨⟨(R Z1046 u22 22),(R Z7162 u122 122),(R Z1046 u22 22),(R Z1046 u22 22)⟩,Z2327,Z3854,(R (R Z6098 u70 70) u122 122)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z6655 u44 44),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1406,(R Z7427 u104 104),Z1406,Z1406⟩,(R (R Z2884 u24 24) u52 52),(R (R Z5026 u38 38) u76 76)⟩,⟨⟨(R u65 Z447 65),Z6830,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1765,(R (R (R Z7761 u44 44) u98 98) u118 118),Z1765,Z1765⟩,(R u63 Z3265 63),(R (R (R Z5329 u22 22) u86 86) u96 96)⟩,⟨⟨(R u79 Z742 79),(R Z7044 u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2083,Z3633,(R (R (R Z5417 u22 22) u86 86) u124 124)⟩,⟨⟨Z1171,(R (R Z7192 u82 82) u98 98),Z1171,Z1171⟩,Z2352,(R (R Z4127 u22 22) u86 86),(R Z6167 u122 122)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z6731 u82 82),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1478,(R (R Z7626 u44 44) u122 122),Z1478,Z1478⟩,(R u127 Z3063 127),(R (R (R Z5086 u22 22) u86 86) u124 124)⟩,⟨⟨Z512,(R Z6856 u104 104),Z512,Z512⟩,⟨Z1831,(R (R Z7845 u44 44) u122 122),Z1831,Z1831⟩,Z3326,(R (R Z5353 u22 22) u86 86)⟩,⟨⟨(R u15 Z762 15),Z7071,(R u15 Z762 15),(R u15 Z762 15)⟩,(R u42 Z2155 42),Z3690,(R Z5806 u38 38)⟩,⟨⟨Z1288,(R (R Z7236 u82 82) u118 118),Z1288,Z1288⟩,Z2390,(R (R Z4789 u22 22) u86 86),(R (R Z6227 u82 82) u118 118)⟩⟩,⟨⟨⟨(R Z244 u70 70),(R Z6753 u82 82),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1501,(R Z7659 u122 122),Z1501,Z1501⟩,(R (R Z3175 u117 117) u121 121),(R Z5164 u38 38)⟩,⟨⟨(R u15 Z634 15),(R Z6890 u70 70),(R u15 Z634 15),(R u15 Z634 15)⟩,(R (R Z1922 u97 97) u117 117),Z3452,(R (R (R Z5372 u22 22) u86 86) u96 96)⟩,⟨⟨(R Z888 u50 50),(R Z7118 u98 98),(R Z888 u50 50),(R Z888 u50 50)⟩,Z2237,Z3762,Z6007⟩,⟨⟨Z1307,(R (R Z7271 u82 82) u122 122),Z1307,Z1307⟩,(R Z2477 u44 44),(R (R Z4912 u38 38) u76 76),(R Z6495 u98 98)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6543 u98 98) u104 104),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1326,(R (R Z7283 u44 44) u82 82),Z1326,Z1326⟩,(R Z2502 u104 104),(R (R Z4927 u76 76) u84 84)⟩,⟨⟨Z300,(R (R Z6759 u44 44) u82 82),Z300,Z300⟩,⟨Z1513,(R (R Z7672 u104 104) u122 122),Z1513,Z1513⟩,Z3200,(R (R (R Z5194 u22 22) u84 84) u86 86)⟩,⟨⟨(R u79 Z656 79),(R (R Z6901 u70 70) u82 82),(R u79 Z656 79),(R u79 Z656 79)⟩,Z1977,Z3465,(R (R Z5379 u22 22) u86 86)⟩,⟨⟨Z940,(R Z7131 u98 98),Z940,Z940⟩,(R (R Z2289 u106 106) u124 124),Z3810,(R Z6027 u122 122)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6599 u122 122),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1390,(R (R Z7355 u98 98) u104 104),Z1390,Z1390⟩,(R (R (R Z2779 u22 22) u38 38) u50 50),(R (R (R Z4951 u22 22) u76 76) u86 86)⟩,⟨⟨(R u88 Z385 88),Z6818,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z7740 u98 98) u122 122),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z3252 127),(R (R (R Z5259 u38 38) u84 84) u96 96)⟩,⟨⟨Z716,(R (R (R Z6996 u44 44) u70 70) u98 98),Z716,Z716⟩,Z2039,Z3572,(R (R Z5405 u22 22) u86 86)⟩,⟨⟨(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R Z7172 u118 118) u122 122),(R (R (R Z1074 u81 81) u86 86) u117 117),(R (R (R Z1074 u81 81) u86 86) u117 117)⟩,Z2338,Z3863,Z6120⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z6675 u44 44),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1413,(R (R Z7452 u98 98) u122 122),Z1413,Z1413⟩,(R u49 Z2932 49),(R (R Z5074 u22 22) u86 86)⟩,⟨⟨(R u42 Z472 42),(R Z6838 u122 122),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1791,(R Z7782 u44 44),Z1791,Z1791⟩,(R u63 Z3270 63),(R (R Z5337 u22 22) u86 86)⟩,⟨⟨(R u79 Z748 79),(R Z7049 u82 82),(R u79 Z748 79),(R u79 Z748 79)⟩,(R (R (R Z2133 u97 97) u106 106) u121 121),Z3642,(R (R Z5721 u38 38) u96 96)⟩,⟨⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z7217 u82 82) u98 98),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R u42 Z2361 42),(R (R Z4742 u38 38) u76 76),(R (R Z6194 u82 82) u98 98)⟩⟩,⟨⟨⟨Z194,Z6739,Z194,Z194⟩,⟨Z1483,(R Z7638 u44 44),Z1483,Z1483⟩,(R Z3094 u44 44),(R Z5138 u96 96)⟩,⟨⟨(R u79 Z551 79),(R Z6865 u104 104),(R u79 Z551 79),(R u79 Z551 79)⟩,(R (R Z1866 u98 98) u104 104),Z3378,(R (R Z5360 u22 22) u86 86)⟩,⟨⟨(R u15 Z767 15),(R Z7102 u44 44),(R u15 Z767 15),(R u15 Z767 15)⟩,(R Z2212 u44 44),Z3718,(R (R Z5812 u38 38) u124 124)⟩,⟨⟨Z1295,(R (R Z7247 u82 82) u122 122),Z1295,Z1295⟩,(R Z2400 u106 106),(R Z4849 u96 96),(R Z6292 u122 122)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6556 u98 98),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1341,Z7295,Z1341,Z1341⟩,(R u49 Z2518 49),(R (R (R Z4938 u22 22) u76 76) u86 86)⟩,⟨⟨(R u15 Z320 15),(R Z6769 u98 98),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1533,(R Z7678 u44 44),Z1533,Z1533⟩,(R (R Z3225 u118 118) u122 122),(R (R (R Z5198 u22 22) u84 84) u86 86)⟩,⟨⟨(R u79 Z660 79),(R (R (R Z6912 u44 44) u70 70) u82 82),(R u79 Z660 79),(R u79 Z660 79)⟩,Z2003,Z3493,(R (R (R Z5384 u22 22) u38 38) u86 86)⟩,⟨⟨Z972,(R Z7138 u104 104),Z972,Z972⟩,(R (R Z2293 u76 76) u124 124),Z3823,(R (R Z6035 u70 70) u82 82)⟩⟩,⟨⟨⟨Z88,(R Z6631 u104 104),Z88,Z88⟩,⟨Z1397,(R Z7387 u122 122),Z1397,Z1397⟩,(R u63 Z2826 63),(R (R (R Z5003 u38 38) u76 76) u96 96)⟩,⟨⟨(R u1 Z414 1),(R Z6822 u104 104),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1630 u24 24),(R (R Z7750 u98 98) u104 104),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z3256 127),(R (R Z5275 u84 84) u124 124)⟩,⟨⟨(R Z722 u70 70),(R (R Z7026 u70 70) u122 122),(R Z722 u70 70),(R Z722 u70 70)⟩,Z2049,Z3615,(R (R (R Z5410 u22 22) u86 86) u124 124)⟩,⟨⟨(R Z1154 u24 24),(R (R Z7178 u82 82) u98 98),(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2343,Z3874,Z6147⟩⟩,⟨⟨⟨Z160,(R (R Z6688 u44 44) u122 122),Z160,Z160⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R Z7573 u44 44),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,(R Z2987 u50 50),(R (R Z5078 u22 22) u86 86)⟩,⟨⟨Z502,(R Z6842 u98 98),Z502,Z502⟩,⟨(R (R Z1814 u97 97) u115 115),(R (R Z7811 u44 44) u122 122),(R (R Z1814 u97 97) u115 115),(R (R Z1814 u97 97) u115 115)⟩,(R u63 Z3274 63),(R (R (R Z5343 u22 22) u38 38) u86 86)⟩,⟨⟨(R u79 Z753 79),Z7057,(R u79 Z753 79),(R u79 Z753 79)⟩,(R u42 Z2142 42),Z3661,(R Z5753 u38 38)⟩,⟨⟨Z1259,(R Z7227 u82 82),Z1259,Z1259⟩,Z2377,Z4758,(R (R Z6207 u82 82) u104 104)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z6743 u44 44),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1493,(R Z7646 u98 98),Z1493,Z1493⟩,Z3124,(R Z5155 u124 124)⟩,⟨⟨(R Z588 u44 44),Z6870,(R Z588 u44 44),(R Z588 u44 44)⟩,(R Z1896 u38 38),Z3395,(R (R (R (R Z5364 u22 22) u38 38) u86 86) u96 96)⟩,⟨⟨(R u79 Z793 79),Z7110,(R u79 Z793 79),(R u79 Z793 79)⟩,Z2219,Z3735,Z5865⟩,⟨⟨Z1299,(R (R Z7251 u82 82) u98 98),Z1299,Z1299⟩,(R u63 (R u15 Z2420 15) 63),Z4863,(R Z6411 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6571,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1370,(R Z7333 u98 98),Z1370,Z1370⟩,(R (R u116 (R (R Z2698 u84 84) u115 115) 116) u124 124),(R (R (R Z4942 u22 22) u76 76) u86 86)⟩,⟨⟨(R u79 Z335 79),Z6781,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z7688 u98 98),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,(R u63 Z3233 63),(R (R (R Z5203 u22 22) u84 84) u86 86)⟩,⟨⟨Z691,(R (R Z6961 u70 70) u98 98),Z691,Z691⟩,(R Z2024 u104 104),Z3510,(R (R (R (R Z5388 u22 22) u38 38) u86 86) u124 124)⟩,⟨⟨(R (R Z995 u24 24) u52 52),(R (R Z7157 u104 104) u122 122),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,Z2318,Z3831,(R (R Z6075 u70 70) u104 104)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6640 u104 104),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1402,(R Z7422 u122 122),Z1402,Z1402⟩,Z2859,(R (R Z5019 u76 76) u124 124)⟩,⟨⟨(R u65 Z440 65),(R Z6827 u118 118),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7755 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u127 Z3261 127),(R (R Z5317 u22 22) u86 86)⟩,⟨⟨(R u15 Z733 15),(R Z7041 u82 82),(R u15 Z733 15),(R u15 Z733 15)⟩,(R Z2053 u38 38),Z3619,(R (R Z5414 u22 22) u86 86)⟩,⟨⟨(R u88 Z1161 88),(R (R Z7187 u82 82) u122 122),(R u88 Z1161 88),(R u88 Z1161 88)⟩,Z2348,Z3881,(R Z6162 u118 118)⟩⟩,⟨⟨⟨Z174,(R Z6719 u70 70),Z174,Z174⟩,⟨Z1456,(R (R Z7596 u98 98) u122 122),Z1456,Z1456⟩,(R u63 Z3024 63),(R (R Z5083 u22 22) u86 86)⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z6847 u98 98) u122 122),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1819,(R (R Z7835 u44 44) u118 118),Z1819,Z1819⟩,(R (R Z3316 u96 96) u124 124),(R (R Z5349 u22 22) u86 86)⟩,⟨⟨(R u15 Z759 15),(R Z7063 u44 44),(R u15 Z759 15),(R u15 Z759 15)⟩,(R u42 Z2146 42),Z3684,(R Z5802 u38 38)⟩,⟨⟨(R (R Z1285 u81 81) u121 121),(R Z7232 u82 82),(R (R Z1285 u81 81) u121 121),(R (R Z1285 u81 81) u121 121)⟩,Z2384,(R (R Z4775 u38 38) u84 84),(R (R Z6216 u44 44) u82 82)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z6749 u82 82),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1497,(R (R Z7651 u98 98) u122 122),Z1497,Z1497⟩,(R u127 Z3153 127),(R Z5161 u38 38)⟩,⟨⟨Z618,(R Z6880 u122 122),Z618,Z618⟩,(R (R Z1918 u97 97) u117 117),Z3433,(R (R (R Z5369 u22 22) u86 86) u96 96)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z7114,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,Z2230,Z3759,(R Z5991 u98 98)⟩,⟨⟨Z1304,(R (R (R Z7256 u82 82) u98 98) u122 122),Z1304,Z1304⟩,(R u127 (R u79 Z2446 79) 127),(R Z4873 u38 38),(R Z6455 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z6584 u44 44),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1381,Z7339,Z1381,Z1381⟩,Z2755,(R (R (R Z4947 u22 22) u76 76) u86 86)⟩,⟨⟨(R u79 Z346 79),Z6807,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7717 u104 104) u122 122),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z3248 127),(R (R (R Z5207 u22 22) u84 84) u86 86)⟩,⟨⟨Z707,(R (R Z6977 u44 44) u70 70),Z707,Z707⟩,Z2035,Z3542,(R (R (R Z5395 u22 22) u86 86) u124 124)⟩,⟨⟨(R Z1048 u22 22),(R Z7163 u44 44),(R Z1048 u22 22),(R Z1048 u22 22)⟩,Z2328,Z3858,(R (R Z6099 u70 70) u122 122)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6656 u44 44),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1407,(R Z7429 u44 44),Z1407,Z1407⟩,(R u116 (R u88 Z2892 88) 116),(R (R (R Z5027 u38 38) u76 76) u124 124)⟩,⟨⟨(R u65 Z449 65),(R Z6832 u104 104),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1770,(R (R (R Z7762 u44 44) u98 98) u122 122),Z1770,Z1770⟩,(R u63 Z3266 63),(R (R Z5330 u22 22) u86 86)⟩,⟨⟨(R u79 Z743 79),(R Z7045 u82 82),(R u79 Z743 79),(R u79 Z743 79)⟩,(R u42 Z2084 42),Z3635,(R (R Z5606 u96 96) u124 124)⟩,⟨⟨Z1181,(R (R Z7197 u44 44) u82 82),Z1181,Z1181⟩,(R u42 Z2354 42),(R Z4733 u76 76),(R Z6168 u122 122)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z6735,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1479,(R (R Z7632 u118 118) u122 122),Z1479,Z1479⟩,(R (R (R Z3068 u115 115) u121 121) u124 124),(R (R Z5087 u22 22) u86 86)⟩,⟨⟨(R u15 Z518 15),(R Z6858 u44 44),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u116 Z1852 116),(R (R (R Z7848 u44 44) u118 118) u122 122),(R u116 Z1852 116),(R u116 Z1852 116)⟩,Z3352,(R (R (R Z5354 u22 22) u38 38) u86 86)⟩,⟨⟨(R u15 Z763 15),(R Z7072 u98 98),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u42 Z2156 42),Z3691,(R Z5807 u38 38)⟩,⟨⟨Z1289,(R (R Z7237 u82 82) u122 122),Z1289,Z1289⟩,Z2394,(R (R (R Z4790 u22 22) u38 38) u86 86),(R (R Z6231 u82 82) u122 122)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z6754 u82 82) u98 98),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1503,(R Z7662 u44 44),Z1503,Z1503⟩,Z3177,Z5183⟩,⟨⟨(R u79 Z645 79),(R (R Z6891 u70 70) u98 98),(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R Z1923 u97 97) u117 117),Z3455,(R (R (R Z5373 u22 22) u38 38) u86 86)⟩,⟨⟨(R (R Z889 u22 22) u50 50),(R Z7121 u104 104),(R (R Z889 u22 22) u50 50),(R (R Z889 u22 22) u50 50)⟩,Z2238,Z3763,(R Z6011 u44 44)⟩,⟨⟨Z1308,(R (R (R Z7273 u44 44) u82 82) u104 104),Z1308,Z1308⟩,(R Z2479 u44 44),(R Z4917 u76 76),Z6512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16473 ok16473)
