import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s31785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087408144) (lf 891803990382575654) (lf 57349)) (node (lf 100617059360903) (lf 7084387479601361141788) (lf 100617059360903) (lf 100617059360903)) (node (lf 131405532717255) (lf 122606955347980) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577650871) (lf 74773770665992) (lf 16577650871) (lf 16577650871))) (node (node (lf 110510650499205) (lf 107214463991860) (lf 97863514685490) (lf 110510650499205)) (node (lf 8929043885775664726162) (lf 13691732026) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 67626072694859) (lf 90165322702884) (lf 67626072694859) (lf 67626072694859)) (node (lf 2023663) (lf 107757508788236) (lf 2023663) (lf 2023663))) (node (node (lf 14161240211) (lf 918833289694183440) (lf 1098979471933636664) (lf 14161240211)) (node (lf 33539064487979) (lf 109963243061300) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925351) (lf 909832140437930040) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 990889784489246770) (lf 3309863) (lf 3309863))) (node (node (lf 87971467575444) (lf 109963242799128) (lf 990907372917112912) (lf 87971467575444)) (node (lf 1026932878649893058) (lf 131955087179888) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1639378441600868452) (lf 990910678095855704) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3391829) (lf 747687705076613156) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1138823) (lf 878300893853155356) (lf 6789203553321033809962) (lf 1138823)) (node (lf 15772016811) (lf 981894680399265820) (lf 15772016811) (lf 15772016811)) (node (lf 63227757748243) (lf 122610311200780) (lf 63227757748243) (lf 63227757748243)) (node (lf 8389615707) (lf 90163980304396) (lf 8389615707) (lf 8389615707))) (node (node (lf 11476885643) (lf 131955086458947) (lf 97863783284786) (lf 11476885643)) (node (lf 101716973740197) (lf 13826064462) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956382669815962) (lf 105014501015590) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105585) (lf 134148203872268) (lf 2105585) (lf 2105585))) (node (node (lf 3691175955) (lf 927851484065415184) (lf 120952453726268) (lf 3691175955)) (node (lf 33539064504349) (lf 7084387493895012302902) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315693605) (lf 122610311200828) (lf 7315693605) (lf 7315693605)) (node (lf 3424565) (lf 115458653700156) (lf 3424565) (lf 3424565))) (node (node (lf 1826977) (lf 927847081589604376) (lf 118754504409176) (lf 1826977)) (node (lf 127008023109831) (lf 119860458373204) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856946281) (lf 81372987359240) (lf 62129856946281) (lf 62129856946281)) (node (lf 3162467) (lf 828752498637864996) (lf 3162467) (lf 3162467)))) (node (node (node (lf 10000343173) (lf 13087752250) (lf 93463857561642) (lf 10000343173)) (node (lf 16040452263) (lf 102266258800686) (lf 16040452263) (lf 16040452263)) (node (lf 51133264076869) (lf 14966489148) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727732084845) (lf 882798990016725004) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 5301985295) (lf 79170474541072) (lf 7969876246530466807864) (lf 5301985295)) (node (lf 31339772796967) (lf 14362001492) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510666272924) (lf 122606955495466) (lf 121510666272924) (lf 121510666272924)) (node (lf 3227913) (lf 945846091634065444) (lf 3227913) (lf 3227913))) (node (node (lf 84628054252200188107210760) (lf 10469212184) (lf 909834882237677636) (lf 84628054252200188107210760)) (node (lf 1581247) (lf 1135017069743407162) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 122608700719172) (lf 16040911047) (lf 16040911047)) (node (lf 3473729) (lf 108861583917126) (lf 3473729) (lf 3473729))) (node (node (lf 4362346521) (lf 119852807913496) (lf 4362346521) (lf 4362346521)) (node (lf 118760746287240) (lf 1135039055815114836) (lf 118760746287240) (lf 118760746287240)) (node (lf 16577880275) (lf 6789140484234552836104) (lf 16577880275) (lf 16577880275)) (node (lf 3342701) (lf 7969885242734605287460) (lf 3342701) (lf 3342701)))) (node (node (node (lf 11208302727) (lf 1597524) (lf 972870983906623530) (lf 11208302727)) (node (lf 63225878437907) (lf 12080283700) (lf 63225878437907) (lf 63225878437907)) (node (lf 135804116164807) (lf 134155385077876) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609606975708) (lf 909828284765110284) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10035389081661512728584) (lf 100065222246416) (lf 972878680488017976) (lf 10035389081661512728584)) (node (lf 9076653868811560468630) (lf 7084369478396991160372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876645) (lf 122607492366386) (lf 876645) (lf 876645)) (node (lf 3391773) (lf 801734202092830762) (lf 3391773) (lf 3391773))) (node (node (lf 12550627475) (lf 12482723864) (lf 1098986069003436100) (lf 12550627475)) (node (lf 581699) (lf 1080976073640771648) (lf 581699) (lf 581699)) (node (lf 7449960491) (lf 1099000918181838922) (lf 7449960491) (lf 7449960491)) (node (lf 3162443) (lf 990907376675291218) (lf 3162443) (lf 3162443))) (node (node (lf 1466531) (lf 119857237147676) (lf 1466531) (lf 1466531)) (node (lf 8634058123378647646346) (lf 105012487913480) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980549861) (lf 7969822176946659196936) (lf 16980549861) (lf 16980549861)) (node (lf 3219847) (lf 1098968476817391652) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548869) (lf 286744) (lf 91266713354278) (lf 548869)) (node (lf 1035927981531652258) (lf 7896044218846057807900) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1071978770998050958) (lf 12818284556) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 17248985305) (lf 97866467393548) (lf 17248985305) (lf 17248985305))) (node (node (lf 109960357789828) (lf 1135006070465912884) (lf 7748515314347014651954) (lf 109960357789828)) (node (lf 33538930286643) (lf 119859250413626) (lf 33538930286643) (lf 33538930286643)) (node (lf 121510733439179) (lf 972882533879054372) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958079) (lf 108857020432396) (lf 1958079) (lf 1958079))) (node (node (lf 99516339626117) (lf 8043591143241168617488) (lf 972885277557686332) (lf 99516339626117)) (node (lf 102816351084699) (lf 927853685504589876) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 122607895380024) (lf 1990891) (lf 1990891)) (node (lf 3244331) (lf 101165002358840) (lf 3244331) (lf 3244331))) (node (node (lf 120956816408724) (lf 963869282075574296) (lf 990910671452045392) (lf 120956816408724)) (node (lf 1026932878448541828) (lf 1080977173689270350) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449731119) (lf 122610042896472) (lf 7449731119) (lf 7449731119)) (node (lf 3359067) (lf 6789203550022498926628) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204363) (lf 85767544659996) (lf 9002812842170206535722) (lf 1204363)) (node (lf 8633913991695749628042) (lf 981896879422521372) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 14966161420) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 8255135803) (lf 972867685371379724) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944059559947) (lf 113255335444515) (lf 1098976173398786098) (lf 15944059559947)) (node (lf 134702322573477) (lf 16107765872) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241869853) (lf 1004413778718703654) (lf 6241869853) (lf 6241869853)) (node (lf 3195139) (lf 118754235842572) (lf 3195139) (lf 3195139))) (node (node (lf 14429642899) (lf 1080976070419546128) (lf 115455700910140) (lf 14429642899)) (node (lf 68723839311925) (lf 963882482657837110) (lf 68723839311925) (lf 68723839311925)) (node (lf 16443547845) (lf 14966161468) (lf 16443547845) (lf 16443547845)) (node (lf 3277113) (lf 9932996668) (lf 3277113) (lf 3277113))) (node (node (lf 1826971) (lf 1135012667535654936) (lf 1826971) (lf 1826971)) (node (lf 8486430125394151096454) (lf 1080983771027472474) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17181843694) (lf 74774038544392) (lf 17181843694) (lf 17181843694)) (node (lf 3342691) (lf 90165322678308) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13221666949) (lf 13087801408) (lf 1098971775351881770) (lf 13221666949)) (node (lf 1433745) (lf 113261375242286) (lf 1433745) (lf 1433745)) (node (lf 12544200349672429731908) (lf 122609103700042) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 68727732019261) (lf 1098971775351734284) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 13892722831) (lf 6641530507245635469328) (lf 7453376419664914595896) (lf 13892722831)) (node (lf 93696104730989123407855638) (lf 131955757547606) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138553297830044) (lf 122606955659306) (lf 138553297830044) (lf 138553297830044)) (node (lf 3195149) (lf 90169886474276) (lf 3195149) (lf 3195149))) (node (node (lf 1946378251) (lf 837755296490422296) (lf 990899676335702084) (lf 1946378251)) (node (lf 1581121) (lf 9298086856935755857978) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 1004418178912763974) (lf 15503777959) (lf 15503777959)) (node (lf 3178821) (lf 1098987170662613062) (lf 3178821) (lf 3178821))) (node (node (lf 532513) (lf 1080983764853276696) (lf 532513) (lf 532513)) (node (lf 12175328513094792527882) (lf 122604673400840) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16309182643) (lf 6789149491433807593480) (lf 16309182643) (lf 16309182643)) (node (lf 3482023) (lf 7969903257133114802212) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208417415) (lf 16107462768) (lf 1098971775352045610) (lf 11208417415)) (node (lf 92487031319405306755432466) (lf 138550545711156) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9076798002144061571222) (lf 860285396368900132) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140754468896988) (lf 101162317971468) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1204243) (lf 13691387920) (lf 1098979471933440056) (lf 1204243)) (node (lf 35737953558553) (lf 918836590645035060) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 122607492530226) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 909820593149919274) (lf 3408159) (lf 3408159))) (node (node (lf 14698373275) (lf 13825064984) (lf 108858631127110) (lf 14698373275)) (node (lf 1630403) (lf 9298086860234290741312) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 122610311200848) (lf 16040943787) (lf 16040943787)) (node (lf 3293515) (lf 990910675210174552) (lf 3293515) (lf 3293515))) (node (node (lf 1315106069256880132) (lf 6862999529118679597084) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 120960038027460) (lf 122604674154504) (lf 120960038027460) (lf 120960038027460)) (node (lf 1135041812513980596) (lf 9002839845076273135624) (lf 1135041812513980596) (lf 1135041812513980596)) (node (lf 3539325) (lf 765703201487142950) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548875) (lf 113254932701208) (lf 891803991053746214) (lf 548875)) (node (lf 1400875) (lf 918839887569354780) (lf 1400875) (lf 1400875)) (node (lf 5436465169) (lf 122608834625548) (lf 5436465169) (lf 5436465169)) (node (lf 140753999134936) (lf 111060607123468) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 1812045835) (lf 112163273785402) (lf 9002893911361545863218) (lf 1812045835)) (node (lf 64325524299827) (lf 13691781184) (lf 64325524299827) (lf 64325524299827)) (node (lf 138003407855819) (lf 122606553202724) (lf 138003407855819) (lf 138003407855819)) (node (lf 1056893) (lf 111056043720716) (lf 1056893) (lf 1056893))) (node (node (lf 98966046916740) (lf 7084387473004291375120) (lf 108857020432444) (lf 98966046916740)) (node (lf 855786745484361882) (lf 1080976072835465268) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8929278100447367282850) (lf 107764957872188) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3359023) (lf 945857086750343224) (lf 3359023) (lf 3359023))) (node (node (lf 221207) (lf 100061195714584) (lf 120953259130960) (lf 221207)) (node (lf 56630687883271) (lf 131954818023508) (lf 56630687883271) (lf 56630687883271)) (node (lf 16175194287) (lf 122610311331932) (lf 16175194287) (lf 16175194287)) (node (lf 3318163) (lf 828752495416639524) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7158066364012550996100) (lf 13087653934) (lf 7453313361573549899818) (lf 7158066364012550996100)) (node (lf 25841409253391) (lf 9298086840443081441308) (lf 25841409253391) (lf 25841409253391)) (node (lf 1089990970752647314) (lf 105014501736486) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980598971) (lf 91263491948556) (lf 16980598971) (lf 16980598971))) (node (node (lf 1206973497100812292) (lf 1135024762163740707) (lf 972878680487854136) (lf 1206973497100812292)) (node (lf 134702591025301) (lf 14362968150) (lf 134702591025301) (lf 134702591025301)) (node (lf 6241820701) (lf 1004423674323501094) (lf 6241820701) (lf 6241820701)) (node (lf 3260675) (lf 134148204101644) (lf 3260675) (lf 3260675))) (node (node (lf 963870385950048390) (lf 963849490866536464) (lf 1098997064119550012) (lf 963870385950048390)) (node (lf 11658900736126696767540) (lf 900825491073138746) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1892455) (lf 1004413780731969604) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 107762072289348) (lf 3506491) (lf 3506491))) (node (node (lf 1564815) (lf 138551887888408) (lf 1564815) (lf 1564815)) (node (lf 110514274869385) (lf 981897974504915022) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986896947) (lf 81372987752456) (lf 7986896947) (lf 7986896947)) (node (lf 3260777) (lf 90167201726500) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1543577607) (lf 1671203) (lf 7969876238833885413418) (lf 1543577607)) (node (lf 1974465) (lf 131953073193006) (lf 1974465) (lf 1974465)) (node (lf 1761367) (lf 118760074805336) (lf 1761367) (lf 1761367)) (node (lf 70926889492541) (lf 945853783786012684) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 13892706439) (lf 7600761199080276983824) (lf 891813888537444408) (lf 13892706439)) (node (lf 135802102669491) (lf 138554572243056) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241853521) (lf 105014769811498) (lf 6241853521) (lf 6241853521)) (node (lf 3326221) (lf 91269397708838) (lf 3326221) (lf 3326221))) (node (node (lf 6107127827) (lf 85767544340504) (lf 7969939303522319876164) (lf 6107127827)) (node (lf 11806492703664705601592) (lf 9298239979323086733370) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1621357445551800420) (lf 1099000917913403462) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3293509) (lf 111060607402058) (lf 3293509) (lf 3293509))) (node (node (lf 105563922071696) (lf 100066027552796) (lf 105563922071696) (lf 105563922071696)) (node (lf 113813212455051) (lf 1004392885984198664) (lf 113813212455051) (lf 113813212455051)) (node (lf 13724936101522781798484) (lf 765686708812726280) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3195253) (lf 90166933454884) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1122313) (lf 16912769148) (lf 7305739413381651562546) (lf 1122313)) (node (lf 102816485367955) (lf 13691699254) (lf 102816485367955) (lf 102816485367955)) (node (lf 5973401685) (lf 105014366797860) (lf 5973401685) (lf 5973401685)) (node (lf 2105591) (lf 111055640952844) (lf 2105591) (lf 2105591))) (node (node (lf 5570453523) (lf 119856431841296) (lf 8117540271112959230008) (lf 5570453523)) (node (lf 1405158271937331224) (lf 9297996781644673400884) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 942147) (lf 122607492726834) (lf 942147) (lf 942147)) (node (lf 3195173) (lf 1098971777499824170) (lf 3195173) (lf 3195173))) (node (node (lf 33537319477261) (lf 16107044888) (lf 945866977925791818) (lf 33537319477261)) (node (lf 1459221260487139394) (lf 1135012667535818816) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1126030764498567338) (lf 14966161488) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3490127) (lf 120956212052060) (lf 3490127) (lf 3490127))) (node (node (lf 15369412773) (lf 810733700471226396) (lf 15369412773) (lf 15369412773)) (node (lf 14765629636) (lf 1099000913752653832) (lf 14765629636) (lf 14765629636)) (node (lf 7986667575) (lf 74774038937608) (lf 7986667575) (lf 7986667575)) (node (lf 3441023) (lf 7231952430489609371686) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138821) (lf 10469269532) (lf 990883183661285414) (lf 1138821)) (node (lf 10994736874783047434250) (lf 8855301932278463594524) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 115461539381260) (lf 1728595) (lf 1728595)) (node (lf 140753998905528) (lf 9932963852) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 2885902347) (lf 113263389466702) (lf 945853783786258482) (lf 2885902347)) (node (lf 64325255864357) (lf 119859653066816) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956933029675210) (lf 1099000915631702052) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056833) (lf 118753162035212) (lf 1056833) (lf 1056833))) (node (node (lf 1677910035) (lf 8043645186436697161744) (lf 972888576092618812) (lf 1677910035)) (node (lf 9224227823600260169882) (lf 981883680853753908) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 12818448444) (lf 7047258181) (lf 7047258181)) (node (lf 3277107) (lf 1098979474081218616) (lf 3277107) (lf 3277107))) (node (node (lf 1319067) (lf 963872580610506776) (lf 134148204068944) (lf 1319067)) (node (lf 127007486189767) (lf 113263388557390) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040911023) (lf 134153237332072) (lf 16040911023) (lf 16040911023)) (node (lf 3473761) (lf 828752496758816804) (lf 3473761) (lf 3473761)))) (node (node (node (lf 4630585349) (lf 12214255651) (lf 828755796904312874) (lf 4630585349)) (node (lf 11745452199) (lf 9298140883638609985564) (lf 11745452199) (lf 11745452199)) (node (lf 64327403610195) (lf 105015307042866) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846250171) (lf 91266444738572) (lf 16846250171) (lf 16846250171))) (node (node (lf 3154255887) (lf 783705503086870544) (lf 1098979471933276216) (lf 3154255887)) (node (lf 1098979476296319124) (lf 117661569302606) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733389981) (lf 122606687453222) (lf 121510733389981) (lf 121510733389981)) (node (lf 3326211) (lf 90169886081060) (lf 3326211) (lf 3326211))) (node (node (lf 10330428900450345598984) (lf 8855401004873196158992) (lf 134148204068924) (lf 10330428900450345598984)) (node (lf 532543) (lf 7896071256936496496698) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 1004423676336767044) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 107762072485956) (lf 3350935) (lf 3350935))) (node (node (lf 2214830097) (lf 963883575726948376) (lf 2214830097) (lf 2214830097)) (node (lf 972888033719779464) (lf 1080981565829988436) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16577896691) (lf 990873291009523720) (lf 16577896691) (lf 16577896691)) (node (lf 3195245) (lf 882795693897973796) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4764917767) (lf 13825761358) (lf 7969903260431649685546) (lf 4764917767)) (node (lf 1466419) (lf 105565196386356) (lf 1466419) (lf 1466419)) (node (lf 12618104419557713690646) (lf 14966489192) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 68726792364093) (lf 1098976173398310924) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 9346855575561) (lf 8855139796094808195088) (lf 8117477220718175928376) (lf 9346855575561)) (node (lf 7010591510958326464662) (lf 918839888777314350) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585337443753328672) (lf 1099000916034355242) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3375385) (lf 972868788909965350) (lf 3375385) (lf 3375385))) (node (node (lf 10537361555) (lf 1134992876326060056) (lf 972885278900027460) (lf 10537361555)) (node (lf 12953526433) (lf 1080973874617516096) (lf 12953526433) (lf 12953526433)) (node (lf 1925227) (lf 1004423676739420234) (lf 1925227) (lf 1925227)) (node (lf 3227975) (lf 9932963920) (lf 3227975) (lf 3227975))) (node (node (lf 417827) (lf 13691486236) (lf 417827) (lf 417827)) (node (lf 120410416439435) (lf 105012487749640) (lf 120410416439435) (lf 120410416439435)) (node (lf 112434676543674628493180980) (lf 828737102253850632) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3342709) (lf 972867686445547556) (lf 3342709) (lf 3342709)))) (node (node (node (lf 1188963496369373188) (lf 878304193596047406) (lf 9002839868166017318962) (lf 1188963496369373188)) (node (lf 133602945163411) (lf 131953610063926) (lf 133602945163411) (lf 133602945163411)) (node (lf 14564384969) (lf 891817740586237988) (lf 14564384969) (lf 14564384969)) (node (lf 2056439) (lf 120952453562380) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 7084333429808762830864) (lf 990893080071340088) (lf 14161191059)) (node (lf 12953526455) (lf 864790090139303988) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 1099000916571226162) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 909824991196430386) (lf 3326245) (lf 3326245))) (node (node (lf 10478164998020038606860) (lf 927837185984806936) (lf 1098989367538090058) (lf 10478164998020038606860)) (node (lf 125907840344261) (lf 113263389507662) (lf 125907840344261) (lf 125907840344261)) (node (lf 13429788193594314408036) (lf 1004423677276291154) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162451) (lf 134150351650924) (lf 3162451) (lf 3162451))) (node (node (lf 56628540203047) (lf 9297969746852769595420) (lf 56628540203047) (lf 56628540203047)) (node (lf 61028197556295) (lf 122606552645644) (lf 61028197556295) (lf 61028197556295)) (node (lf 2023607) (lf 909801896888844296) (lf 2023607) (lf 2023607)) (node (lf 878287698908119056) (lf 7969822193439333613606) (lf 878287698908119056) (lf 878287698908119056)))))) (node (node (node (node (node (lf 90117) (lf 927831143100301328) (lf 91264834306086) (lf 90117)) (node (lf 127005875364007) (lf 900822190524940316) (lf 127005875364007) (lf 127005875364007)) (node (lf 113813078204559) (lf 105015306240012) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896665) (lf 74774039101448) (lf 16577896665) (lf 16577896665))) (node (node (lf 79174032212100) (lf 963877534721294388) (lf 97863783120946) (lf 79174032212100)) (node (lf 8929061900174174208146) (lf 113262180548666) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 50033349713947) (lf 105014366961700) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023647) (lf 972885277557686284) (lf 2023647) (lf 2023647))) (node (node (lf 14161436819) (lf 7600869285471334072336) (lf 1098979471933669432) (lf 14161436819)) (node (lf 33539064422427) (lf 963880283500363828) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990887) (lf 105015709139000) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 97866467835954) (lf 3326247) (lf 3326247))) (node (node (lf 990879889489084564) (lf 112162266054680) (lf 115455700910160) (lf 990879889489084564)) (node (lf 918844288368394372) (lf 138552156946556) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1957999) (lf 118760074444888) (lf 1957999) (lf 1957999)) (node (lf 3424597) (lf 747687705345048612) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1204359) (lf 878301993364799516) (lf 7231925411090868355114) (lf 1204359)) (node (lf 12550758539) (lf 1080973872201596956) (lf 12550758539) (lf 12550758539)) (node (lf 63228026183699) (lf 12818645004) (lf 63228026183699) (lf 63228026183699)) (node (lf 8389615675) (lf 891802890870751244) (lf 8389615675) (lf 8389615675))) (node (node (lf 13624369291) (lf 138552156323875) (lf 1098976173398556722) (lf 13624369291)) (node (lf 101716973740181) (lf 1638484) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810525) (lf 882810541465698342) (lf 1810525) (lf 1810525)) (node (lf 2105537) (lf 972892974139195404) (lf 2105537) (lf 2105537))) (node (node (lf 5838659603) (lf 981894679593959440) (lf 6979977276) (lf 5838659603)) (node (lf 68723570860085) (lf 9297996782744185028662) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852564549) (lf 12818645052) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 118757188632636) (lf 3424567) (lf 3424567))) (node (node (lf 1269911) (lf 963875879145439256) (lf 1098997064119681112) (lf 1269911)) (node (lf 127008023044231) (lf 131955086458964) (lf 127008023044231) (lf 127008023044231)) (node (lf 62129722695761) (lf 828737101985054728) (lf 62129722695761) (lf 62129722695761)) (node (lf 3195235) (lf 9002839860469435924516) (lf 3195235) (lf 3195235)))) (node (node (node (lf 11074084997) (lf 12885426211) (lf 972870983906459690) (lf 11074084997)) (node (lf 131403384971431) (lf 105564793733166) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327672078421) (lf 107764958527556) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727732084829) (lf 909820588183601164) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 9731956875) (lf 1080943082922508304) (lf 8117450199120411656248) (lf 9731956875)) (node (lf 31339772698647) (lf 14630469716) (lf 31339772698647) (lf 31339772698647)) (node (lf 138553297944732) (lf 882810541734133802) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293449) (lf 972867689398337572) (lf 3293449) (lf 3293449))) (node (node (lf 10330573028833030774792) (lf 783712100156669976) (lf 7969903274725300846660) (lf 10330573028833030774792)) (node (lf 1564859) (lf 1080976073238118458) (lf 1564859) (lf 1564859)) (node (lf 16040911015) (lf 1098986074036666436) (lf 16040911015) (lf 16040911015)) (node (lf 3506497) (lf 972886381096009798) (lf 3506497) (lf 3506497))) (node (node (lf 270361) (lf 131948912214040) (lf 270361) (lf 270361)) (node (lf 1663051) (lf 122608700391487) (lf 1663051) (lf 1663051)) (node (lf 16577880243) (lf 738665109706276872) (lf 16577880243) (lf 16577880243)) (node (lf 3285391) (lf 891802893152731172) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13355786375) (lf 14362894422) (lf 990885382684540970) (lf 13355786375)) (node (lf 92484965266054652776169490) (lf 117659824472116) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 118211661586583) (lf 860278799299035172) (lf 118211661586583) (lf 118211661586583)) (node (lf 140754468946164) (lf 101160438923276) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 9731956873) (lf 102264245534736) (lf 990893079265935416) (lf 9731956873)) (node (lf 1515577) (lf 918834391621746740) (lf 1515577) (lf 1515577)) (node (lf 942181) (lf 882810542271004722) (lf 942181) (lf 942181)) (node (lf 3490077) (lf 828755799857102890) (lf 3490077) (lf 3490077))) (node (node (lf 14698111123) (lf 12885426200) (lf 909835981749305414) (lf 14698111123)) (node (lf 614467) (lf 1135019269169315904) (lf 614467) (lf 614467)) (node (lf 8255266859) (lf 115454224498751) (lf 8255266859) (lf 8255266859)) (node (lf 3195211) (lf 115458653880402) (lf 3195211) (lf 3195211))) (node (node (lf 1351717) (lf 131951865233436) (lf 1351717) (lf 1351717)) (node (lf 8634058124478159274122) (lf 122604673957896) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980549813) (lf 8117396129536604045320) (lf 16980549813) (lf 16980549813)) (node (lf 3375485) (lf 6789167522324991524902) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 90119) (lf 548888) (lf 7453367402570055188518) (lf 90119)) (node (lf 1035923583015338118) (lf 8855274910680699322396) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071978770998018190) (lf 14965768204) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 17248985273) (lf 101165002326028) (lf 17248985273) (lf 17248985273))) (node (node (lf 109960827576454) (lf 1135014320561684532) (lf 7969876243231931924530) (lf 109960827576454)) (node (lf 31339638579237) (lf 131953878499386) (lf 31339638579237) (lf 31339638579237)) (node (lf 138003542139091) (lf 1004421475165995044) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445859000902036996286) (lf 972886377069330444) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 810733704834072708) (lf 8855247882485865283600) (lf 107759119401020) (lf 810733704834072708)) (node (lf 138001260109995) (lf 112162266316852) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925315) (lf 105015709368376) (lf 1925315) (lf 1925315)) (node (lf 3260715) (lf 882806691967041592) (lf 3260715) (lf 3260715))) (node (node (lf 120957017759892) (lf 1080962874132037656) (lf 118754235842640) (lf 120957017759892)) (node (lf 1630279) (lf 1135020369217814606) (lf 1630279) (lf 1630279)) (node (lf 16175194347) (lf 1098997069152944216) (lf 16175194347) (lf 16175194347)) (node (lf 3391835) (lf 801730897652367396) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597579) (lf 107212853379100) (lf 828755793951522858) (lf 1597579)) (node (lf 1400997) (lf 1135019266753396764) (lf 1400997) (lf 1400997)) (node (lf 1089990970954113218) (lf 134153237331980) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599027) (lf 90166933094412) (lf 16980599027) (lf 16980599027))) (node (node (lf 15944059559941) (lf 117660831105108) (lf 882806686598266936) (lf 15944059559941)) (node (lf 134702322573461) (lf 16913072252) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398294557) (lf 105014501179430) (lf 51133398294557) (lf 51133398294557)) (node (lf 3219847) (lf 1098997064119549964) (lf 3219847) (lf 3219847))) (node (node (lf 12282159239) (lf 927820693713305616) (lf 990910671452045372) (lf 12282159239)) (node (lf 68723839311901) (lf 927841584434233398) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443547813) (lf 134155384815676) (lf 16443547813) (lf 16443547813)) (node (lf 3326265) (lf 134150351650876) (lf 3326265) (lf 3326265))) (node (node (lf 1237135) (lf 13691846680) (lf 1237135) (lf 1237135)) (node (lf 8486466154191170060422) (lf 1135026966556016730) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990771) (lf 765693309640589320) (lf 1990771) (lf 1990771)) (node (lf 3178857) (lf 972867685371576356) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13221798021) (lf 1638435) (lf 7453367404769078444074) (lf 13221798021)) (node (lf 1974447) (lf 11677630510) (lf 1974447) (lf 1974447)) (node (lf 12544308438262711230546) (lf 14966489168) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 70926889558109) (lf 828760191729549324) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 11745222795) (lf 6715317483540607893520) (lf 891813886658396216) (lf 11745222795)) (node (lf 93696104730988573316399126) (lf 138552827412566) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827035) (lf 1004418177033715754) (lf 1827035) (lf 1827035)) (node (lf 3244301) (lf 1098968478964940836) (lf 3244301) (lf 3244301))) (node (node (lf 3959660571) (lf 864776894657298456) (lf 107759119499332) (lf 3959660571)) (node (lf 35738222010401) (lf 1080966172667183162) (lf 35738222010401) (lf 35738222010401)) (node (lf 1108016365720617126) (lf 1004423676470984774) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3195205) (lf 111060607172682) (lf 3195205) (lf 3195205))) (node (node (lf 10805813393) (lf 1135026961187029016) (lf 10805813393) (lf 10805813393)) (node (lf 12175328519691862294538) (lf 105013293678600) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9224480056519836713138) (lf 6789167505832317108232) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3506545) (lf 945846087204864036) (lf 3506545) (lf 3506545)))) (node (node (node (lf 13355901063) (lf 16107044931) (lf 1098971775352274986) (lf 13355901063)) (node (lf 102816619602099) (lf 102266795671606) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061472918) (lf 1004400584444756004) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007735) (lf 1098979471933243404) (lf 1007735) (lf 1007735))) (node (node (lf 3422740499) (lf 113259361976336) (lf 7969939296925250109496) (lf 3422740499)) (node (lf 35737953542169) (lf 837768492375031860) (lf 35737953542169) (lf 35737953542169)) (node (lf 942187) (lf 1004418177570586674) (lf 942187) (lf 942187)) (node (lf 3490079) (lf 93468421128234) (lf 3490079) (lf 3490079))) (node (node (lf 8043618171440365453450) (lf 688152) (lf 108858899562566) (lf 8043618171440365453450)) (node (lf 1663171) (lf 963875879145603136) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 12818645072) (lf 16846250187) (lf 16846250187)) (node (lf 3342667) (lf 118757188796504) (lf 3342667) (lf 3342667))) (node (node (lf 10773348927598900822020) (lf 7084360458003596869660) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13758972100) (lf 105012488142856) (lf 13758972100) (lf 13758972100)) (node (lf 2023543) (lf 882780298319200264) (lf 2023543) (lf 2023543)) (node (lf 3359103) (lf 6789203551122010554406) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286739) (lf 13086916632) (lf 7969885243834116915238) (lf 286739)) (node (lf 58827831894059) (lf 7600923335263932383260) (lf 58827831894059) (lf 58827831894059)) (node (lf 62127843434513) (lf 111063492804620) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753999134904) (lf 9932767244) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 2885787659) (lf 105558753935395) (lf 891810588123512882) (lf 2885787659)) (node (lf 64324987412517) (lf 113262583201856) (lf 64324987412517) (lf 64324987412517)) (node (lf 120410684874907) (lf 105014367191076) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067521) (lf 972888576092618764) (lf 8658067521) (lf 8658067521))) (node (node (lf 810733704834072708) (lf 7600923328666862616592) (lf 972886377069330492) (lf 810733704834072708)) (node (lf 1126004372998078634) (lf 1135019268364009524) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1876069) (lf 122608700391484) (lf 1876069) (lf 1876069)) (node (lf 3506479) (lf 972878684514615352) (lf 3506479) (lf 3506479))) (node (node (lf 221199) (lf 864793387331960856) (lf 120953527566416) (lf 221199)) (node (lf 12027736546106338197510) (lf 138551887888468) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943823) (lf 1099000919389798492) (lf 16040943823) (lf 16040943823)) (node (lf 3375457) (lf 7231952429390097743908) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1089541) (lf 12080021539) (lf 828755795293700138) (lf 1089541)) (node (lf 61026049810471) (lf 963856087936303132) (lf 61026049810471) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 122606687780902) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315739) (lf 909818389160312844) (lf 16846315739) (lf 16846315739))) (node (node (lf 1206980094371930122) (lf 1135026961187029027) (lf 990893079265771576) (lf 1206980094371930122)) (node (lf 134702322458773) (lf 16107798640) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389369885) (lf 105014501376038) (lf 8389369885) (lf 8389369885)) (node (lf 3285391) (lf 765702106538917924) (lf 3285391) (lf 3285391))) (node (node (lf 31337759301641) (lf 981863889644453904) (lf 120953259130940) (lf 31337759301641)) (node (lf 11658900736126696767516) (lf 918839889582620730) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 7449944167) (lf 122608700489796) (lf 7449944167) (lf 7449944167)) (node (lf 3522875) (lf 945863683820109892) (lf 3522875) (lf 3522875))) (node (node (lf 1826959) (lf 13690896408) (lf 1826959) (lf 1826959)) (node (lf 119310502125705) (lf 8855401038958056620110) (lf 119310502125705) (lf 119310502125705)) (node (lf 8255332435) (lf 882786899952435208) (lf 8255332435) (lf 8255332435)) (node (lf 3309929) (lf 1098968476816998436) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2617319431) (lf 1671331) (lf 7453376411968333201450) (lf 2617319431)) (node (lf 1974417) (lf 138550143057966) (lf 1974417) (lf 1974417)) (node (lf 48934106587207) (lf 122610043224152) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727329366109) (lf 972875381952888844) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 13892968591) (lf 702640712344371216) (lf 909828285167910968) (lf 13892968591)) (node (lf 101717107859607) (lf 9297969756748374245422) (lf 101717107859607) (lf 101717107859607)) (node (lf 8657805393) (lf 122606955855914) (lf 8657805393) (lf 8657805393)) (node (lf 3375377) (lf 882796796362391590) (lf 3375377) (lf 3375377))) (node (node (lf 3959644171) (lf 963856087935844376) (lf 9002956971651933814852) (lf 3959644171)) (node (lf 96718788228421268288241696) (lf 112163609378880) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 197919140266084) (lf 122609103142986) (lf 197919140266084) (lf 197919140266084)) (node (lf 3342661) (lf 115458653700176) (lf 3342661) (lf 3342661))) (node (node (lf 303139) (lf 102265050841116) (lf 303139) (lf 303139)) (node (lf 129207314784459) (lf 860280996443275272) (lf 129207314784459) (lf 129207314784459)) (node (lf 13724936101522781798452) (lf 6789203534629336137736) (lf 13724936101522781798452) (lf 13724936101522781798452)) (node (lf 3228021) (lf 90167201890340) (lf 3228021) (lf 3228021)))) (node (node (node (lf 13745036271623) (lf 16912449603) (lf 828760193340211250) (lf 13745036271623)) (node (lf 133603213615283) (lf 113261912113206) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106603545) (lf 122606552842276) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105583) (lf 5369200652) (lf 2105583) (lf 2105583))) (node (node (lf 10134659219) (lf 131951059927056) (lf 972878681561825336) (lf 10134659219)) (node (lf 1405158271937314840) (lf 900825490670485556) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 942115) (lf 105015306715186) (lf 942115) (lf 942115)) (node (lf 3227941) (lf 97866467475506) (lf 3227941) (lf 3227941))) (node (node (lf 51131384569869) (lf 16912449560) (lf 972888576092667978) (lf 51131384569869)) (node (lf 1459221259480481796) (lf 8855401031261475225664) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930667) (lf 134153237332048) (lf 68727060930667) (lf 68727060930667)) (node (lf 3539279) (lf 1098999265290518620) (lf 3539279) (lf 3539279))) (node (node (lf 1026919682161262724) (lf 7896017197248293535772) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1695823) (lf 12819005452) (lf 1695823) (lf 1695823)) (node (lf 2023667) (lf 882780299124572168) (lf 2023667) (lf 2023667)) (node (lf 3473791) (lf 7305739406784581795878) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204357) (lf 10940022812) (lf 91266713518118) (lf 1204357)) (node (lf 10994736881380117200906) (lf 9298023790048298139676) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618231379) (lf 122609640030220) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753864687800) (lf 9932996620) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 5033517067) (lf 13690896419) (lf 972875381953134642) (lf 5033517067)) (node (lf 64325524299813) (lf 131954281152576) (lf 64325524299813) (lf 64325524299813)) (node (lf 8191345281055680184474) (lf 860280998456541222) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105597) (lf 120952453726220) (lf 2105597) (lf 2105597))) (node (node (lf 1677910023) (lf 8855301925681393827856) (lf 111057654333500) (lf 1677910023)) (node (lf 35738222026805) (lf 1080962874132299828) (lf 35738222026805) (lf 35738222026805)) (node (lf 7047258149) (lf 14965932092) (lf 7047258149) (lf 7047258149)) (node (lf 3309875) (lf 107762072191036) (lf 3309875) (lf 3309875))) (node (node (lf 1319063) (lf 1135009369000722456) (lf 134148204101712) (lf 1319063)) (node (lf 113812943986823) (lf 981897982155374670) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040714415) (lf 134155384815720) (lf 16040714415) (lf 16040714415)) (node (lf 3490145) (lf 7969822192339821985828) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483134469) (lf 12214362166) (lf 828755797172748330) (lf 2483134469)) (node (lf 11745452175) (lf 9298239962830412316700) (lf 11745452175) (lf 11745452175)) (node (lf 51132995625029) (lf 122607493087282) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846119099) (lf 91266713174028) (lf 16846119099) (lf 16846119099))) (node (node (lf 5301739535) (lf 810727101253746704) (lf 7453367412465659838520) (lf 5301739535)) (node (lf 1098977826827436180) (lf 119860592590926) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 139103053766813) (lf 1098983323579875366) (lf 139103053766813) (lf 139103053766813)) (node (lf 3350935) (lf 882795696850763812) (lf 3350935) (lf 3350935))) (node (node (lf 10330573015638421454856) (lf 8855419019271705673744) (lf 134148204101692) (lf 10330573015638421454856)) (node (lf 516155) (lf 8855301948771138011194) (lf 516155) (lf 516155)) (node (lf 7449927751) (lf 107764958167108) (lf 7449927751) (lf 7449927751)) (node (lf 3375425) (lf 107762072518724) (lf 3375425) (lf 3375425))) (node (node (lf 4362346525) (lf 981897974504865816) (lf 4362346525) (lf 4362346525)) (node (lf 110514207752328) (lf 1135024762163740756) (lf 110514207752328) (lf 110514207752328)) (node (lf 16846332147) (lf 81372988145672) (lf 16846332147) (lf 16846332147)) (node (lf 3244397) (lf 882795694166409252) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4765048839) (lf 13826023502) (lf 909820590197129258) (lf 4765048839)) (node (lf 32439150206995) (lf 13423247412) (lf 32439150206995) (lf 32439150206995)) (node (lf 119311441748167) (lf 12819005548) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658288700) (lf 101159096745996) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 18143082815497) (lf 9297861653864642740240) (lf 909828286778523704) (lf 18143082815497)) (node (lf 9076653869361651925158) (lf 864786791604420654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1585337443753263136) (lf 860288695843356722) (lf 1585337443753263136) (lf 1585337443753263136)) (node (lf 3424537) (lf 990883187419480102) (lf 3424537) (lf 3424537))) (node (node (lf 10537361547) (lf 11677319192) (lf 9002983993249698086980) (lf 10537361547)) (node (lf 1153027620231119008) (lf 1135017070146060352) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449976939) (lf 111063493050442) (lf 7449976939) (lf 7449976939)) (node (lf 3260743) (lf 9932996688) (lf 3260743) (lf 3260743))) (node (node (lf 1351843) (lf 113260167282716) (lf 1351843) (lf 1351843)) (node (lf 8634058124478226456770) (lf 1004411577682149384) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13724936101521842143284) (lf 7231952413996934955016) (lf 13724936101521842143284) (lf 13724936101521842143284)) (node (lf 3252619) (lf 972867686713983012) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1188963496839159814) (lf 878301994975412276) (lf 882803388063383602) (lf 1188963496839159814)) (node (lf 133603213598867) (lf 138550679928886) (lf 133603213598867) (lf 133603213598867)) (node (lf 14564376776) (lf 1004411579561197604) (lf 14564376776) (lf 14564376776)) (node (lf 2056431) (lf 6979813388) (lf 2056431) (lf 2056431))) (node (node (lf 12013723795) (lf 8855220860888101011472) (lf 990893080339775544) (lf 12013723795)) (node (lf 12953526453) (lf 7896071253637961613364) (lf 12953526453) (lf 12953526453)) (node (lf 1990885) (lf 105015708975160) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 97866467639346) (lf 3162407) (lf 3162407))) (node (node (lf 10478164998020239958028) (lf 1080959575597105176) (lf 7969939306820854759498) (lf 10478164998020239958028)) (node (lf 112713432342661) (lf 13691846740) (lf 112713432342661) (lf 112713432342661)) (node (lf 1639371844329750628) (lf 122609640210514) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3277139) (lf 6789149506826970382372) (lf 3277139) (lf 3277139))) (node (node (lf 56628003266567) (lf 6863008536317934354460) (lf 56628003266567) (lf 56628003266567)) (node (lf 43435743043599) (lf 105014500835340) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880247) (lf 945830694042075144) (lf 16577880247) (lf 16577880247)) (node (lf 9663963152) (lf 8117396146029278461990) (lf 9663963152) (lf 9663963152)))))) (node (node (node (node (node (lf 155653) (lf 107212048072720) (lf 972868784883204134) (lf 155653)) (node (lf 127005875298439) (lf 918836589034422300) (lf 127005875298439) (lf 127005875298439)) (node (lf 1071978770998051014) (lf 122607492284428) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577896633) (lf 1098953083654373384) (lf 16577896633) (lf 16577896633))) (node (node (lf 900799099506311300) (lf 981891933230809140) (lf 1098976173398392882) (lf 900799099506311300)) (node (lf 8929061901273685835922) (lf 12482936890) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12765696388745191374874) (lf 122606553006116) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 2023615) (lf 107759387836428) (lf 2023615) (lf 2023615))) (node (node (lf 7748434236364146507923) (lf 810727103401459728) (lf 107757508788284) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 981894682009878580) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 972882535221231672) (lf 1892547) (lf 1892547)) (node (lf 3162411) (lf 97866467868722) (lf 3162411) (lf 3162411))) (node (node (lf 990879889489084564) (lf 927840484519739416) (lf 115455969345616) (lf 990879889489084564)) (node (lf 8412634141899923931268) (lf 113263120121934) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7584211023) (lf 122610042863704) (lf 7584211023) (lf 7584211023)) (node (lf 3408215) (lf 6789167521225479897124) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1335431) (lf 112163273539612) (lf 7453286339975785627690) (lf 1335431)) (node (lf 15772115115) (lf 1135017067730141212) (lf 15772115115) (lf 15772115115)) (node (lf 102158438020456222141603906) (lf 14966128652) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8255332411) (lf 909817289648668684) (lf 8255332411) (lf 8255332411))) (node (node (lf 13624500363) (lf 138552156323907) (lf 8117540267814424346674) (lf 13624500363)) (node (lf 134702591025331) (lf 14362935382) (lf 134702591025331) (lf 134702591025331)) (node (lf 6241869909) (lf 1004410480183771174) (lf 6241869909) (lf 6241869909)) (node (lf 3162371) (lf 115455969345548) (lf 3162371) (lf 3162371))) (node (node (lf 5838921751) (lf 1080973871396290576) (lf 7248412732) (lf 5838921751)) (node (lf 68723570860061) (lf 918839889314185270) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564517) (lf 14966128700) (lf 7852564517) (lf 7852564517)) (node (lf 3522871) (lf 120956211920956) (lf 3522871) (lf 3522871))) (node (node (lf 1269903) (lf 981890277923356696) (lf 134148204101736) (lf 1269903)) (node (lf 8486466157489772093634) (lf 138552156323924) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13577380161132323242064) (lf 74770817318920) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3228003) (lf 882795691481989156) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13221568645) (lf 12886237248) (lf 990885382684377130) (lf 13221568645)) (node (lf 8781505959233624260750) (lf 13423198254) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327403610181) (lf 122608701046852) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727732084797) (lf 93463857414156) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 9731956871) (lf 85771570872336) (lf 882806689014251576) (lf 9731956871)) (node (lf 65424767508519) (lf 16107044948) (lf 65424767508519) (lf 65424767508519)) (node (lf 1135028616763637916) (lf 1004410480452206634) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3326217) (lf 990882087907852324) (lf 3326217) (lf 3326217))) (node (node (lf 1269787) (lf 810733698323546136) (lf 945863679390908484) (lf 1269787)) (node (lf 1564855) (lf 1135019268766662714) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 1099000917779185732) (lf 16577781959) (lf 16577781959)) (node (lf 3522881) (lf 990900779605524550) (lf 3522881) (lf 3522881))) (node (node (lf 4362346513) (lf 138546787287064) (lf 4362346513) (lf 4362346513)) (node (lf 58829979639883) (lf 14966128703) (lf 58829979639883) (lf 58829979639883)) (node (lf 16846315731) (lf 738665111048454152) (lf 16846315731) (lf 16846315731)) (node (lf 3375473) (lf 891802893421166628) (lf 3375473) (lf 3375473)))) (node (node (node (lf 11208351879) (lf 14631329882) (lf 93465468338218) (lf 11208351879)) (node (lf 92487031319406406334308386) (lf 119858847760436) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 135804116164759) (lf 860280998322323492) (lf 135804116164759) (lf 135804116164759)) (node (lf 140754468946140) (lf 972878680487821324) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 10805715081) (lf 105562780467216) (lf 101162049732664) (lf 10805715081)) (node (lf 35737953558581) (lf 9297978767246163886132) (lf 35737953558581) (lf 35737953558581)) (node (lf 827459) (lf 1004410480989077554) (lf 827459) (lf 827459)) (node (lf 3522845) (lf 93468420964394) (lf 3522845) (lf 3522845))) (node (node (lf 12550627467) (lf 1638424) (lf 945864778902536262) (lf 12550627467)) (node (lf 680003) (lf 927847081992372288) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 122609640030288) (lf 7181262891) (lf 7181262891)) (node (lf 3244363) (lf 115458653913170) (lf 3244363) (lf 3244363))) (node (node (lf 1315079680977813508) (lf 138548935098396) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 121509793849541) (lf 1004418174752014344) (lf 121509793849541) (lf 121509793849541)) (node (lf 16443547829) (lf 828737105206640648) (lf 16443547829) (lf 16443547829)) (node (lf 3391869) (lf 7231889380094826070054) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 155655) (lf 1597464) (lf 882796791798988838) (lf 155655)) (node (lf 1035927981061849222) (lf 9297996768450533867548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092016033906830) (lf 107764957872140) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443449529) (lf 9932603404) (lf 16443449529) (lf 16443449529))) (node (node (lf 109960827576452) (lf 107214598209590) (lf 882803390479368242) (lf 109960827576452)) (node (lf 64325255864371) (lf 138550948364346) (lf 64325255864371) (lf 64325255864371)) (node (lf 138003542139083) (lf 1004423674189283364) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105473) (lf 108858631045132) (lf 2105473) (lf 2105473))) (node (node (lf 85771907383428) (lf 9297969740255699828752) (lf 107759387836476) (lf 85771907383428)) (node (lf 138001260109979) (lf 963882482523619380) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990851) (lf 122607895412792) (lf 1990851) (lf 1990851)) (node (lf 3309867) (lf 891813891221798968) (lf 3309867) (lf 3309867))) (node (node (lf 270363) (lf 1135006070465789976) (lf 118754504278096) (lf 270363)) (node (lf 56630687948871) (lf 117661166649428) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194343) (lf 120959097700444) (lf 16175194343) (lf 16175194343)) (node (lf 3490139) (lf 801730898994544676) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335443) (lf 981891931620196380) (lf 7231952432688632627242) (lf 1335443)) (node (lf 1392804) (lf 927827290783072284) (lf 1392804) (lf 1392804)) (node (lf 981902380672499858) (lf 134155384815628) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599019) (lf 90167201529868) (lf 16980599019) (lf 16980599019))) (node (node (lf 9887580933094851559428) (lf 119852807913507) (lf 891813885987225656) (lf 9887580933094851559428)) (node (lf 101716973625493) (lf 13826097230) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718605853) (lf 1004418176765280294) (lf 68725718605853) (lf 68725718605853)) (node (lf 3227907) (lf 7248609292) (lf 3227907) (lf 3227907))) (node (node (lf 14429642887) (lf 7896134284241535614992) (lf 118754235842620) (lf 14429642887)) (node (lf 68723570810909) (lf 963870381587464246) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369543845) (lf 1004411581708681284) (lf 15369543845) (lf 15369543845)) (node (lf 3359035) (lf 891820488291565636) (lf 3359035) (lf 3359035))) (node (node (lf 1564823) (lf 13422460952) (lf 1564823) (lf 1564823)) (node (lf 8486466157489704943750) (lf 1135039061183922288) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7852679251) (lf 801722106659618824) (lf 7852679251) (lf 7852679251)) (node (lf 3211625) (lf 990882084149493796) (lf 3211625) (lf 3211625)))) (node (node (node (lf 882795696851320965) (lf 1638467) (lf 882798990822244394) (lf 882795696851320965)) (node (lf 16174669969) (lf 117659421818926) (lf 16174669969) (lf 16174669969)) (node (lf 12544308438262509879364) (lf 115461539922002) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 70926889558077) (lf 97860561813516) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 13892706443) (lf 6862891436130552741904) (lf 7969885253729721565240) (lf 13892706443)) (node (lf 101717107957927) (lf 131956025983066) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 972882534281707562) (lf 1827031) (lf 1827031)) (node (lf 3260685) (lf 801732003069575206) (lf 3260685) (lf 3260685))) (node (node (lf 6107144219) (lf 109961631989784) (lf 107759387934788) (lf 6107144219)) (node (lf 70922862567481) (lf 1135009369000935482) (lf 70922862567481) (lf 70922862567481)) (node (lf 1621357445551800420) (lf 122608834904134) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3227973) (lf 972888580119265354) (lf 3227973) (lf 3227973))) (node (node (lf 12953329821) (lf 95667980976156) (lf 12953329821) (lf 12953329821)) (node (lf 120410416455883) (lf 122605479723016) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007157) (lf 765686707470549000) (lf 2007157) (lf 2007157)) (node (lf 3539313) (lf 972867685371740196) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13356032135) (lf 16107724912) (lf 828760191998033970) (lf 13356032135)) (node (lf 100617462112403) (lf 105565330604086) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798001593970114710) (lf 860288694903832612) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14093889000144529899582) (lf 107756703416332) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 3422773267) (lf 9664364560) (lf 8117513249515194957880) (lf 3422773267)) (node (lf 1405158271937331252) (lf 7896044232040197341236) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 876611) (lf 972882534818578482) (lf 876611) (lf 876611)) (node (lf 3522847) (lf 93468421324842) (lf 3522847) (lf 3522847))) (node (node (lf 1286173) (lf 14362001432) (lf 1098987168514834502) (lf 1286173)) (node (lf 1728707) (lf 981890277923520576) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 14966128720) (lf 16846250155) (lf 16846250155)) (node (lf 3359055) (lf 1098997066267263064) (lf 3359055) (lf 3359055))) (node (node (lf 10773348927598900822020) (lf 900818891990007836) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14765629642) (lf 122604674187272) (lf 14765629642) (lf 14765629642)) (node (lf 7986896983) (lf 74772159889416) (lf 7986896983) (lf 7986896983)) (node (lf 3383707) (lf 9002812839971183280166) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 117658683621400) (lf 909818389563260966) (lf 77978150488493595035746308)) (node (lf 10994520702000933650442) (lf 864776895999770652) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 7583965201) (lf 122609103093772) (lf 7583965201) (lf 7583965201)) (node (lf 1153056760913395896) (lf 115458653700108) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 5033271307) (lf 105558753960000) (lf 9002902918560800620594) (lf 5033271307)) (node (lf 33538930286629) (lf 12885590080) (lf 33538930286629) (lf 33538930286629)) (node (lf 138003407855771) (lf 122606553235492) (lf 138003407855771) (lf 138003407855771)) (node (lf 1056881) (lf 111057654333452) (lf 1056881) (lf 1056881))) (node (node (lf 98966516703364) (lf 864770298930003984) (lf 108858631045180) (lf 98966516703364)) (node (lf 1126004372998078618) (lf 9298086853637220974644) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7315726437) (lf 122609103093820) (lf 7315726437) (lf 7315726437)) (node (lf 3162419) (lf 101165002719288) (lf 3162419) (lf 3162419))) (node (node (lf 188431) (lf 109963645501464) (lf 1098999263142838352) (lf 188431)) (node (lf 12027736550504384708614) (lf 1135024767264325718) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040943791) (lf 12818677864) (lf 16040943791) (lf 16040943791)) (node (lf 3408225) (lf 7305739405685070168100) (lf 3408225) (lf 3408225)))) (node (node (node (lf 872488965) (lf 12080144436) (lf 7969822195638356869162) (lf 872488965)) (node (lf 11142328850567594852366) (lf 981870486714220572) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133264076883) (lf 105014770171946) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315707) (lf 91264834125836) (lf 16846315707) (lf 16846315707))) (node (node (lf 1206980094170578948) (lf 702640708586242064) (lf 101162049568824) (lf 1206980094170578948)) (node (lf 828761849185206420) (lf 16913105020) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 68725718556701) (lf 122606687420454) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293443) (lf 801730903557947428) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346057) (lf 1080943082922999824) (lf 120953527566396) (lf 48929945346057)) (node (lf 11658900734477227950108) (lf 7600923351756606799930) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 7986815079) (lf 945863686705791044) (lf 7986815079) (lf 7986815079)) (node (lf 3277117) (lf 972885281584382020) (lf 3277117) (lf 3277117))) (node (node (lf 8191210140627507527822) (lf 138552156323864) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 119310502109321) (lf 9298239990318203011150) (lf 119310502109321) (lf 119310502109321)) (node (lf 8255332403) (lf 81372987916296) (lf 8255332403) (lf 8255332403)) (node (lf 3342697) (lf 882795692287361060) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4764803079) (lf 1671235) (lf 891806190077001770) (lf 4764803079)) (node (lf 16174817425) (lf 100067638165556) (lf 16174817425) (lf 16174817425)) (node (lf 65426781003847) (lf 122610311659612) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329366077) (lf 97863514603532) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 7600842263877932630150) (lf 7895909104260166680592) (lf 7748542339243313807416) (lf 7600842263877932630150)) (node (lf 135802102669479) (lf 8855274920576303972398) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585337443753328720) (lf 105014769844266) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 3457297) (lf 91269397872678) (lf 3457297) (lf 3457297))) (node (node (lf 6107127819) (lf 981870486713761816) (lf 8117540277710028996676) (lf 6107127819)) (node (lf 11806492703664705601568) (lf 927851487286640704) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 197919610052710) (lf 1004418179181199434) (lf 197919610052710) (lf 197919610052710)) (node (lf 3162439) (lf 118757188632656) (lf 3162439) (lf 3162439))) (node (node (lf 319523) (lf 105563585773596) (lf 319523) (lf 319523)) (node (lf 120410282221707) (lf 860285394489851912) (lf 120410282221707) (lf 120410282221707)) (node (lf 13724936101522781667380) (lf 801715505831755784) (lf 13724936101522781667380) (lf 13724936101522781667380)) (node (lf 3277173) (lf 1098968476817162276) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13745036271621) (lf 16913031292) (lf 7969822200036403380274) (lf 13745036271621)) (node (lf 102816619585683) (lf 12214501430) (lf 102816619585683) (lf 102816619585683)) (node (lf 5973401625) (lf 882810541331480612) (lf 5973401625) (lf 5973401625)) (node (lf 2105567) (lf 115454224334860) (lf 2105567) (lf 2105567))) (node (node (lf 10403094675) (lf 138548129792016) (lf 972878681830260792) (lf 10403094675)) (node (lf 106115288719541) (lf 918839889179967540) (lf 106115288719541) (lf 106115288719541)) (node (lf 106994141370981130044981282) (lf 122607492759602) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 882803393432158258) (lf 3260709) (lf 3260709))) (node (node (lf 10478164982626875817996) (lf 810743593928343576) (lf 111057654382666) (lf 10478164982626875817996)) (node (lf 11953940565910645915652) (lf 8855419045659984740416) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 68727060930661) (lf 134155384815696) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211601) (lf 9932996712) (lf 3211601) (lf 3211601))) (node (node (lf 1368103) (lf 8043591149838238384156) (lf 1368103) (lf 1368103)) (node (lf 44535523139655) (lf 14966489100) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023655) (lf 7969876220142187741192) (lf 2023655) (lf 2023655)) (node (lf 3506559) (lf 7453313359374526644262) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1335429) (lf 10469531676) (lf 1098969576328790054) (lf 1335429)) (node (lf 12550791339) (lf 927851484870721564) (lf 12550791339) (lf 12550791339)) (node (lf 63228026216531) (lf 118760074313740) (lf 63228026216531) (lf 63228026216531)) (node (lf 2056315) (lf 134150351650828) (lf 2056315) (lf 2056315))) (node (node (lf 11476787339) (lf 117661435977814) (lf 990889780731052082) (lf 11476787339)) (node (lf 11363464596172608782372) (lf 138551351017536) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9224371956933029675162) (lf 860285396503117862) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050865) (lf 6979977228) (lf 17249050865) (lf 17249050865))) (node (node (lf 3691192343) (lf 9298023783451228373008) (lf 115454224498748) (lf 3691192343)) (node (lf 35738222026781) (lf 1135006070466052148) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852630117) (lf 122609640030268) (lf 7852630117) (lf 7852630117)) (node (lf 3326259) (lf 108861583835196) (lf 3326259) (lf 3326259))) (node (node (lf 1319055) (lf 109964048203800) (lf 990910672257384536) (lf 1319055)) (node (lf 127008023060679) (lf 1080977173957705806) (lf 127008023060679) (lf 127008023060679)) (node (lf 8855513644349823500462) (lf 134153237332076) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3514795) (lf 8117396144929766834212) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 13087719478) (lf 882798990016872490) (lf 4630618117)) (node (lf 16040452267) (lf 98967723868206) (lf 16040452267) (lf 16040452267)) (node (lf 64327672045651) (lf 105015709696056) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298289549712696230074) (lf 801734195516096524) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5301723147) (lf 864770297587499024) (lf 882806687403638840) (lf 5301723147)) (node (lf 1098979476296204436) (lf 131955220676686) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 139103053652125) (lf 1099000915765919782) (lf 139103053652125) (lf 139103053652125)) (node (lf 3178761) (lf 891802896105521188) (lf 3178761) (lf 3178761))) (node (node (lf 10330573028833030774806) (lf 9298140877041540218896) (lf 891820483728162884) (lf 10330573028833030774806)) (node (lf 516151) (lf 927851486883987514) (lf 516151) (lf 516151)) (node (lf 7986798631) (lf 122608700686404) (lf 7986798631) (lf 7986798631)) (node (lf 3408193) (lf 1098986071150985284) (lf 3408193) (lf 3408193))) (node (node (lf 270365) (lf 1080977167783411736) (lf 270365) (lf 270365)) (node (lf 972888033719779464) (lf 1080983764853276756) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16443662547) (lf 1098959682066612232) (lf 16443662547) (lf 16443662547)) (node (lf 3260781) (lf 7453376408669798318116) (lf 3260781) (lf 3260781)))) (node (node (node (lf 9597689991) (lf 688163) (lf 909820590465564714) (lf 9597689991)) (node (lf 63225878454323) (lf 13691682868) (lf 63225878454323) (lf 63225878454323)) (node (lf 135804250415315) (lf 14966489196) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067245789) (lf 882806686598234124) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 44531361882121) (lf 95667175669776) (lf 909828287046959160) (lf 44531361882121)) (node (lf 9076653869361651925142) (lf 981880382318870574) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1585337443484827680) (lf 1004403883919212594) (lf 1585337443484827680) (lf 1585337443484827680)) (node (lf 3490073) (lf 91269398102054) (lf 3490073) (lf 3490073))) (node (node (lf 12550643867) (lf 12080021528) (lf 107759388131396) (lf 12550643867)) (node (lf 1597507) (lf 927853686309896256) (lf 1597507) (lf 1597507)) (node (lf 7315742795) (lf 122609103339594) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 134150351650896) (lf 3293511) (lf 3293511))) (node (node (lf 1368227) (lf 10469670940) (lf 1368227) (lf 1368227)) (node (lf 8043708269824413548682) (lf 909832137216704520) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980549875) (lf 7453313342881852227592) (lf 16980549875) (lf 16980549875)) (node (lf 3449251) (lf 90167202086948) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1188963496839159812) (lf 878304193998700596) (lf 97861904072754) (lf 1188963496839159812)) (node (lf 6863008549520194945170) (lf 105565599039546) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 909832139095752740) (lf 1794139) (lf 1794139)) (node (lf 2056415) (lf 7248248844) (lf 2056415) (lf 2056415))) (node (node (lf 14161207443) (lf 6862999522521609830416) (lf 9003002001051137835064) (lf 14161207443)) (node (lf 105565532897460) (lf 8855301945472603127860) (lf 105565532897460) (lf 105565532897460)) (node (lf 1876163) (lf 122607895019576) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 945853788215459890) (lf 3211559) (lf 3211559))) (node (node (lf 121506572230805) (lf 837768490630152216) (lf 972888577166475338) (lf 121506572230805)) (node (lf 125907571875973) (lf 117661436018774) (lf 125907571875973) (lf 125907571875973)) (node (lf 1639378441600868458) (lf 122609640243282) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3293523) (lf 7305658340891777351716) (lf 3293523) (lf 3293523))) (node (node (lf 10847144907794593103878) (lf 7084369465202851627036) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920481182758551566) (lf 122606686879756) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16577781975) (lf 972852292208951304) (lf 16577781975) (lf 16577781975)) (node (lf 10939924496) (lf 828753597881057318) (lf 10939924496) (lf 10939924496)))))) (node (node (node (node (node (lf 286725) (lf 981891930814890000) (lf 91266444918822) (lf 286725)) (node (lf 819750800901554310) (lf 837755298235498524) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 999912930287337614) (lf 105015708942348) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577667257) (lf 93468420816908) (lf 16577667257) (lf 16577667257))) (node (node (lf 900799099506311300) (lf 1135006070465789987) (lf 882803388868755506) (lf 900799099506311300)) (node (lf 1482805) (lf 117660227125306) (lf 1482805) (lf 1482805)) (node (lf 12765696388745191309338) (lf 1004418176631062564) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1958111) (lf 1098986069003108364) (lf 1958111) (lf 1958111))) (node (node (lf 99516339626131) (lf 7896017190651223769104) (lf 945863679390810172) (lf 99516339626131)) (node (lf 94905178124558541550600218) (lf 1135017069340753972) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 105015709335608) (lf 1892515) (lf 1892515)) (node (lf 3195179) (lf 1098976175546335282) (lf 3195179) (lf 3195179))) (node (node (lf 120957017759898) (lf 98961684070424) (lf 1098993765584617552) (lf 120957017759898)) (node (lf 1026930679425286276) (lf 981897981886939214) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584210991) (lf 118760074477656) (lf 7584210991) (lf 7584210991)) (node (lf 3424599) (lf 7453250307880231714852) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1597575) (lf 85767544397852) (lf 801734197529428010) (lf 1597575)) (node (lf 15771984011) (lf 112160655704092) (lf 15771984011) (lf 15771984011)) (node (lf 102158438002440724053245970) (lf 12818677772) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255266907) (lf 90165322481676) (lf 8255266907) (lf 8255266907))) (node (node (lf 909820593553129611) (lf 138552156905596) (lf 1098976173398753330) (lf 909820593553129611)) (node (lf 99517816152213) (lf 14631370842) (lf 99517816152213) (lf 99517816152213)) (node (lf 8389369947) (lf 909832139229970470) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 1098993765584617484) (lf 3187075) (lf 3187075))) (node (node (lf 12282159251) (lf 112159850397712) (lf 134148203872316) (lf 12282159251)) (node (lf 35738221977629) (lf 864791189650931766) (lf 35738221977629) (lf 35738221977629)) (node (lf 6778560549) (lf 12818677820) (lf 6778560549) (lf 6778560549)) (node (lf 3211577) (lf 9932963900) (lf 3211577) (lf 3211577))) (node (node (lf 1564827) (lf 1080969471201902616) (lf 1564827) (lf 1564827)) (node (lf 7896134315035445444742) (lf 1080981572004216918) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13577380161132323209296) (lf 74772159496200) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3309923) (lf 891802890870947876) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11074183301) (lf 12885450816) (lf 93465468174378) (lf 11074183301)) (node (lf 1581231) (lf 13691633710) (lf 1581231) (lf 1581231)) (node (lf 64327672045637) (lf 122608835264582) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727732019293) (lf 945849385739436044) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 11745239183) (lf 6420169578360718196752) (lf 882806689282687032) (lf 11745239183)) (node (lf 65424633258023) (lf 16912449620) (lf 65424633258023) (lf 65424633258023)) (node (lf 1135028616763637916) (lf 1004413778987139114) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3178765) (lf 90169886441508) (lf 3178765) (lf 3178765))) (node (node (lf 1946378259) (lf 819740897712504856) (lf 972885277557784644) (lf 1946378259)) (node (lf 1564847) (lf 927843783457488954) (lf 1564847) (lf 1564847)) (node (lf 16577781927) (lf 1004413780866187334) (lf 16577781927) (lf 16577781927)) (node (lf 3547567) (lf 108861584146502) (lf 3547567) (lf 3547567))) (node (node (lf 270353) (lf 1080981565829988376) (lf 270353) (lf 270353)) (node (lf 50033081278475) (lf 105012487356424) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846315699) (lf 9002749773083725561864) (lf 16846315699) (lf 16846315699)) (node (lf 3457393) (lf 909817290051633188) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13355835527) (lf 16107044899) (lf 93465736773674) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 131953475846196) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571270) (lf 1004396186398179364) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139105000128732) (lf 101162049536012) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 87970662170760) (lf 13422952464) (lf 101162318168120) (lf 87970662170760)) (node (lf 31339772813337) (lf 900822192135553076) (lf 31339772813337) (lf 31339772813337)) (node (lf 876647) (lf 97861904097330) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 891806194640404522) (lf 3359007) (lf 3359007))) (node (node (lf 14698111115) (lf 1671192) (lf 990900775847329862) (lf 14698111115)) (node (lf 1614019) (lf 8855365002464456196160) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 118760074313808) (lf 16040943819) (lf 16040943819)) (node (lf 3260747) (lf 1098993767732379730) (lf 3260747) (lf 3260747))) (node (node (lf 1315106070263537698) (lf 6715425576528734748700) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 120960038027460) (lf 105012488110088) (lf 120960038027460) (lf 120960038027460)) (node (lf 139104664461493) (lf 828737105475076104) (lf 139104664461493) (lf 139104664461493)) (node (lf 3416479) (lf 7453250308979743342630) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 113254932439064) (lf 7969876236634862157862) (lf 155659)) (node (lf 8486322024707295297670) (lf 900825489059872796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583965263) (lf 122608700391436) (lf 7583965263) (lf 7583965263)) (node (lf 17248755897) (lf 107762072190988) (lf 17248755897) (lf 17248755897))) (node (node (lf 1138699) (lf 1135014320695902262) (lf 882803390747803698) (lf 1138699)) (node (lf 33538661834789) (lf 13423345728) (lf 33538661834789) (lf 33538661834789)) (node (lf 121510733373595) (lf 105014367158308) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067569) (lf 108858899480588) (lf 8658067569) (lf 8658067569))) (node (node (lf 98966516703378) (lf 7084369458605781860368) (lf 1098986069003108412) (lf 98966516703378)) (node (lf 138001260044443) (lf 981896881033134132) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990819) (lf 1099000916973879352) (lf 1990819) (lf 1990819)) (node (lf 3326251) (lf 101165002522680) (lf 3326251) (lf 3326251))) (node (node (lf 270359) (lf 112162400288792) (lf 1098997064119550032) (lf 270359)) (node (lf 47834057990151) (lf 119860189937748) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175194319) (lf 122610311299164) (lf 16175194319) (lf 16175194319)) (node (lf 3539291) (lf 9002812838871671652388) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597587) (lf 11678277678) (lf 7305739408983605051434) (lf 1597587)) (node (lf 1433647) (lf 8855364982673246896156) (lf 1433647) (lf 1433647)) (node (lf 1089988771729391762) (lf 122606553563172) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599003) (lf 828753594659684364) (lf 16980599003) (lf 16980599003))) (node (node (lf 9887580933094851559428) (lf 138546787287075) (lf 101160438956088) (lf 9887580933094851559428)) (node (lf 134702591025317) (lf 1671252) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389369941) (lf 990896932522786854) (lf 8389369941) (lf 8389369941)) (node (lf 3252619) (lf 134148204068876) (lf 3252619) (lf 3252619))) (node (node (lf 14429905047) (lf 8043708236831480463376) (lf 118754504278076) (lf 14429905047)) (node (lf 11658630518499585720348) (lf 1135007169977679926) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 134155788124324) (lf 909834889686761540) (lf 134155788124324) (lf 134155788124324)) (node (lf 3391803) (lf 909834886801080388) (lf 3391803) (lf 3391803))) (node (node (lf 1826967) (lf 119860189937688) (lf 1826967) (lf 1826967)) (node (lf 119310502125765) (lf 963883575726997582) (lf 119310502125765) (lf 119310502125765)) (node (lf 7852679219) (lf 828743704423890952) (lf 7852679219) (lf 7852679219)) (node (lf 3228009) (lf 90166933291044) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1105927) (lf 1638595) (lf 7748515309948968140842) (lf 1105927)) (node (lf 1581201) (lf 119858445107246) (lf 1581201) (lf 1581201)) (node (lf 12544308438262711230532) (lf 122609640570962) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 70926889492573) (lf 97861903990796) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 11745222791) (lf 7084252365015470014480) (lf 891813888269008952) (lf 11745222791)) (node (lf 101717107957911) (lf 138553095848026) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 1004423674591936554) (lf 1827023) (lf 1827023)) (node (lf 3293453) (lf 828753600833847334) (lf 3293453) (lf 3293453))) (node (node (lf 3959644179) (lf 927827290380009496) (lf 1098986069003206724) (lf 3959644179)) (node (lf 11806208975238779568160) (lf 9298140900131284402234) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1621357445551800420) (lf 122608834936902) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3260741) (lf 111060607369290) (lf 3260741) (lf 3260741))) (node (node (lf 12953329809) (lf 98966515908636) (lf 12953329809) (lf 12953329809)) (node (lf 129206509478091) (lf 860277697908342792) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727329169461) (lf 7453250292487068925960) (lf 68727329169461) (lf 68727329169461)) (node (lf 3178869) (lf 990882084149657636) (lf 3178869) (lf 3178869)))) (node (node (node (lf 7305658333200028598407) (lf 16912449571) (lf 7231952437086679138354) (lf 7305658333200028598407)) (node (lf 133602945179827) (lf 13423263798) (lf 133602945179827) (lf 133602945179827)) (node (lf 1777753) (lf 1004403882979688484) (lf 1777753) (lf 1777753)) (node (lf 2105595) (lf 108856349261836) (lf 2105595) (lf 2105595))) (node (node (lf 5570256915) (lf 117657408552976) (lf 945857083797553208) (lf 5570256915)) (node (lf 1405154423445291032) (lf 8855274923874838855732) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 876579) (lf 105015306682418) (lf 876579) (lf 876579)) (node (lf 3178789) (lf 93468421357610) (lf 3178789) (lf 3178789))) (node (node (lf 33537051025421) (lf 14630469656) (lf 972886378143219782) (lf 33537051025421)) (node (lf 1613893) (lf 1080969471202066496) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 7248412735) (lf 15772246187) (lf 15772246187)) (node (lf 3457359) (lf 120956212019292) (lf 3457359) (lf 3457359))) (node (node (lf 12148056197) (lf 918833290499489820) (lf 12148056197) (lf 12148056197)) (node (lf 120960038027460) (lf 1098983321566609416) (lf 120960038027460) (lf 120960038027460)) (node (lf 7986896951) (lf 74773770502152) (lf 7986896951) (lf 7986896951)) (node (lf 3408255) (lf 828753594928267302) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1106053) (lf 117660831105048) (lf 972868784883367974) (lf 1106053)) (node (lf 10994736881380318601250) (lf 7896071240443822080028) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1513271052884099088) (lf 14965932044) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 135256306548920) (lf 118757188632588) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 5033287691) (lf 13691846819) (lf 909824986633027634) (lf 5033287691)) (node (lf 64325524332597) (lf 117660629778496) (lf 64325524332597) (lf 64325524332597)) (node (lf 138003407790235) (lf 1098983323445657636) (lf 138003407790235) (lf 138003407790235)) (node (lf 8657969217) (lf 115454224498700) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237015) (lf 7896071233846752313360) (lf 111056043720764) (lf 1237015)) (node (lf 1126004372998013082) (lf 963869282075836468) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7852597349) (lf 5369225276) (lf 7852597349) (lf 7852597349)) (node (lf 3227955) (lf 101165002752056) (lf 3227955) (lf 3227955))) (node (node (lf 10551816850932691550222) (lf 927843783054671896) (lf 7248609360) (lf 10551816850932691550222)) (node (lf 118211393167559) (lf 1135039060915486832) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040911055) (lf 14966161512) (lf 16040911055) (lf 16040911055)) (node (lf 3440993) (lf 7453313358275015016484) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2483101701) (lf 13087703092) (lf 8117396148228301717546) (lf 2483101701)) (node (lf 11142328850567594819598) (lf 1134992876326518812) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 48933972369477) (lf 122606956216362) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846250203) (lf 972868784883023884) (lf 16846250203) (lf 16846250203))) (node (node (lf 1206980094371930116) (lf 9663873040) (lf 101162318004280) (lf 1206980094371930116)) (node (lf 1098979476296319140) (lf 13825114190) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103053766861) (lf 105014501408806) (lf 139103053766861) (lf 139103053766861)) (node (lf 3318163) (lf 828752501322219556) (lf 3318163) (lf 3318163))) (node (node (lf 48932092846089) (lf 1134986279256752144) (lf 7248609340) (lf 48932092846089)) (node (lf 1564735) (lf 864793388674187322) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 1004418178778546244) (lf 7047274567) (lf 7047274567)) (node (lf 3326269) (lf 990899680093896772) (lf 3326269) (lf 3326269))) (node (node (lf 2214830105) (lf 113255335444504) (lf 2214830105) (lf 2214830105)) (node (lf 118760746303684) (lf 981902372551442516) (lf 118760746303684) (lf 118760746303684)) (node (lf 7718199347) (lf 945837294735736840) (lf 7718199347) (lf 7718199347)) (node (lf 3178861) (lf 7969876235535350530084) (lf 3178861) (lf 3178861)))) (node (node (node (lf 4764852231) (lf 1671363) (lf 909820588586516522) (lf 4764852231)) (node (lf 131954281660560) (lf 102266661453876) (lf 131954281660560) (lf 131954281660560)) (node (lf 12618104419557713788950) (lf 12819005544) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 68727329235005) (lf 97863783038988) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1187857) (lf 8043483056850111528976) (lf 7969903268128231079992) (lf 1187857)) (node (lf 100617327796375) (lf 9297996778346138517550) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585317652275527712) (lf 122606955888682) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3490065) (lf 945847191145693222) (lf 3490065) (lf 3490065))) (node (node (lf 6107389979) (lf 1080949679992307736) (lf 972885278631592004) (lf 6107389979)) (node (lf 11806492703664705568800) (lf 109964048367680) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 197919610052708) (lf 972888583004946506) (lf 197919610052708) (lf 197919610052708)) (node (lf 3211591) (lf 120956211920976) (lf 3211591) (lf 3211591))) (node (node (lf 352291) (lf 13423050780) (lf 352291) (lf 352291)) (node (lf 129206375243915) (lf 860288693024784392) (lf 129206375243915) (lf 129206375243915)) (node (lf 13724904574675183108148) (lf 9002812823478508863496) (lf 13724904574675183108148) (lf 13724904574675183108148)) (node (lf 3309941) (lf 8117540260117842952228) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1188959098322862084) (lf 878301994572759086) (lf 828760194950823986) (lf 1188959098322862084)) (node (lf 133603213631667) (lf 117659958689846) (lf 133603213631667) (lf 133603213631667)) (node (lf 5973385241) (lf 1004410480049553444) (lf 5973385241) (lf 5973385241)) (node (lf 2105535) (lf 118753161871372) (lf 2105535) (lf 2105535))) (node (node (lf 12013707411) (lf 6641611572038928285712) (lf 9002983986652628320312) (lf 12013707411)) (node (lf 12416639157) (lf 7600923348458071916596) (lf 12416639157) (lf 12416639157)) (node (lf 1892581) (lf 1098983324385181746) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 891810592686915634) (lf 3309861) (lf 3309861))) (node (node (lf 10478164998020239958042) (lf 864786790262095896) (lf 111057922818122) (lf 10478164998020239958042)) (node (lf 11953940565910645915652) (lf 9298239982621621616704) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13429788193594314408036) (lf 972892981051457618) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244369) (lf 134150351650920) (lf 3244369) (lf 3244369))) (node (node (lf 30239724199943) (lf 8855247889082935050268) (lf 30239724199943) (lf 30239724199943)) (node (lf 61028331806791) (lf 105014366601228) (lf 61028331806791) (lf 61028331806791)) (node (lf 2023639) (lf 891787498379329544) (lf 2023639) (lf 2023639)) (node (lf 3539327) (lf 828753596270444582) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1597573) (lf 13087506460) (lf 972868785957175334) (lf 1597573)) (node (lf 11745452171) (lf 109961632448540) (lf 11745452171) (lf 11745452171)) (node (lf 50033618214931) (lf 122610042732556) (lf 50033618214931) (lf 50033618214931)) (node (lf 8389615723) (lf 828752495148040204) (lf 8389615723) (lf 8389615723))) (node (node (lf 13624270987) (lf 119860459233370) (lf 97863514849330) (lf 13624270987)) (node (lf 11363716799950966136882) (lf 1671368) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9224371956933029609626) (lf 860288695038050342) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050817) (lf 7248412684) (lf 17249050817) (lf 17249050817))) (node (node (lf 5838675991) (lf 112163608985616) (lf 118753162035260) (lf 5838675991)) (node (lf 68723839311931) (lf 9298140896832749518900) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315693637) (lf 118760074313788) (lf 7315693637) (lf 7315693637)) (node (lf 3375413) (lf 9932767292) (lf 3375413) (lf 3375413))) (node (node (lf 1564833) (lf 112163071459352) (lf 990910672525819992) (lf 1564833)) (node (lf 118210990497927) (lf 117661435084884) (lf 118210990497927) (lf 118210990497927)) (node (lf 1974385) (lf 134155384815724) (lf 1974385) (lf 1974385)) (node (lf 3539297) (lf 828752498369429540) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4630814725) (lf 12483584058) (lf 909820588183748650) (lf 4630814725)) (node (lf 11745419407) (lf 100067235512366) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158341) (lf 122607895740472) (lf 64327135158341) (lf 64327135158341)) (node (lf 2072701) (lf 828755793682972684) (lf 2072701) (lf 2072701))) (node (node (lf 5301723143) (lf 927820693310210064) (lf 7748515317645549535288) (lf 5301723143)) (node (lf 1499191) (lf 138552290541646) (lf 1499191) (lf 1499191)) (node (lf 138553297944780) (lf 860288695306485802) (lf 138553297944780) (lf 138553297944780)) (node (lf 3211529) (lf 90169886244900) (lf 3211529) (lf 3211529))) (node (node (lf 10330573028832560988168) (lf 9298239956233342550032) (lf 7969885260326791331908) (lf 10330573028832560988168)) (node (lf 516143) (lf 1080973874214862906) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 107764958199876) (lf 6912794663) (lf 6912794663)) (node (lf 3440961) (lf 909835986312708166) (lf 3440961) (lf 3440961))) (node (node (lf 2214797329) (lf 1135020364117164056) (lf 2214797329) (lf 2214797329)) (node (lf 118760746303624) (lf 1135026961187029076) (lf 118760746303624) (lf 118760746303624)) (node (lf 16443662515) (lf 6567779555349635563528) (lf 16443662515) (lf 16443662515)) (node (lf 3309933) (lf 891802891542118436) (lf 3309933) (lf 3309933)))) (node (node (node (lf 10134560903) (lf 688195) (lf 9002920928561263624234) (lf 10134560903)) (node (lf 32439284424723) (lf 113261777895476) (lf 32439284424723) (lf 32439284424723)) (node (lf 119311441748119) (lf 134153237594228) (lf 119311441748119) (lf 119311441748119)) (node (lf 141304224719069) (lf 891813885987192844) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10035389081661512728588) (lf 98965710602256) (lf 945857082321141816) (lf 10035389081661512728588)) (node (lf 9076653869361651826838) (lf 6863008549512073887796) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 843877) (lf 105015306321970) (lf 843877) (lf 843877)) (node (lf 3375389) (lf 1098969578476568614) (lf 3375389) (lf 3375389))) (node (node (lf 14698127515) (lf 12214255640) (lf 1098986069003403332) (lf 14698127515)) (node (lf 565315) (lf 112163071623232) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 122609103372362) (lf 7315742763) (lf 7315742763)) (node (lf 3342663) (lf 972892978165776466) (lf 3342663) (lf 3342663))) (node (node (lf 1400995) (lf 117658213859356) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 1004413776705437704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16443662517) (lf 828737103596027912) (lf 16443662517) (lf 16443662517)) (node (lf 3187075) (lf 1098968476817358884) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110510650499207) (lf 112163273736244) (lf 972875381952970802) (lf 110510650499207)) (node (lf 8929061901273753084066) (lf 13423296570) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133398278219) (lf 1004413778584485924) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056383) (lf 134148203708428) (lf 2056383) (lf 2056383))) (node (node (lf 12013756563) (lf 7084360451406527102992) (lf 101162318364728) (lf 12013756563)) (node (lf 1531963) (lf 112163609280564) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 882810542673657912) (lf 1876131) (lf 1876131)) (node (lf 3227943) (lf 972875385979732018) (lf 3227943) (lf 3227943))) (node (node (lf 121506840682645) (lf 864790088797028376) (lf 9002983996548232970314) (lf 121506840682645)) (node (lf 125907840311429) (lf 119860459274330) (lf 125907840311429) (lf 125907840311429)) (node (lf 1639378441399517284) (lf 1099000918718709842) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3375445) (lf 747687703466000420) (lf 3375445) (lf 3375445))) (node (node (lf 10847144912192639614982) (lf 819740899725983772) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322920481182758518798) (lf 105014769303564) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16577781943) (lf 990866690986868744) (lf 16577781943) (lf 16577781943)) (node (lf 9664225296) (lf 828753598149492774) (lf 9664225296) (lf 9664225296)))))))
set_option maxRecDepth 524288 in
private def p31785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e41c144ff8a260dca278c51309fe4304904874d0d5e1b2c0158de11cca023c27844ff805637847328035011e144c2968f9b1f661bcc35786cb09e307a487044618ca615fa0f4c03501ba02c2015d22121ee13fc27e84fb09ee34140f480210052023c01584e909d613cc2d685af21d641d43b090c10a5a3e6c87a84f121ae029481a8e650076487437786a70df61c1410d86b305fe3fe414282bf03fe016c86683b10756118c23082de89e307a487a922121ee00ac2d690eb09e213ac04780290a2613f427d843121c211f42d183cb23aa15ea3b0c02b09e2488487b876121e2111c28983710e9a1abc3dd920c8ec3488487b802b09e213ac0f480290a261d8486b838321c20dc487a92118e9a168c35787bb0af51d860f4922121ee00ac2d690eb09e213ac04780290a2613f427d92090e921a9c3b083cb08fa10c2906d22121ee00ac27590f50a2648cc2bf438389fa13ec21f9216805743d40f4851300563e6c29690c124121d3435783830f76435c05290350abe48421c1c55d03d200ac7cd852d2182488487b851321c2168c2bd835f011e00a428984fd09f61edc3dd86a70d5e1d843a683cb06e211f421f920c805707a4910851303a6078c297838306c6157401583b121c243342d185370af6489e27a86b78f6e1f7c3d0402b8aba00aa1c1d22121ee435c732803b07063fe435987050d4e1bbc90e46b383d2435c05290350abe074c047802109fe13dc10c822f04150e0e0f48e650076029481a855f2442078c29781d30042006428984fd09ee14e47d986ef0d4e1e8427a8361219a0ec41d483d1070507a678981e909fe13f491090f7246a3e6c91486b72182011401880e903a6144c27c80f720ea16bc0f386ef0d4e1c5413482ff244e40d411486b304723fe2359c4f9244243dc0f492351f3648a427f84fd0d6e4304022803101ee41d407481d30b5e144c87a81e70dde1a9c38a826905fe489c81a8229045e03e487586b3087a43c43d086fb06ca14e427a81fd0aba016c86b90cd07ca0ec41c15227a46a3e6c0e9922121ee07a427f84fd24521adc8608045006203dc83a85af01d2144c87a81e70dde1a9c38a8267057e03e487587a106ca13dc2af84f50a7208347fc41e783a6079a0f6c1d3007607b2359c6f50d661f5491390b0a477168c91bc55d0af548a627f84fd05263c4c83a804101ee00c235bc6b700823c4a35bd2351f3600fc0f4922121ee144c27f84fd006248a43a886b70dee00fc0e981ed052648dc789523983a60a6c0f6523583d2488487b84ff09fa010c87a8031241e14b486090f50a2648d4732523781ee41d291ac03d24521d3435787bb246615f2914c35f06ee3c4c21f80f921d5488e2af857aa40f19542be41e9a16201847fc81d5244243dc28981e91f360a6c87a922303cd07a60f4852d240e43020f4d22900c23fe40f490c100c643341b0851321ea0dcc3a686af0f76488487b90b10caa483c2be52338caa42c2918c3730afe48be3a6922d8fb61eea0f4c1d50a2614b40f48f9aa45714b47cd5229a1ea488e2899222a44f0a6c32a85d8a44b05b408652238de21aac3d68063219a14dc9078550a427484c38252218a563e6c29490c1007e0d7c28983730a563e6c29490c1007e144c90fc7510d6e1bdc7d9521d83a6144c0f6829b2161486e300812f05b948660e981eca42f43ac2448430a42b1d84909c7df0e9148462bd920f8b464382015d0f521e6144c27b808f06c643842d1802b0af647541e4402b805600841f983f507524332906c43121d5482e3b087df0ddd48261af8373240f00f473252058c0204bc23451ff837a065c26c86e70fda1e4a374c487032e1e2c3f386e8822b1d843ef86c6821f18bc24e408d822a006c087408b811a005c045458186d647fa2bec58109c215f2901d1f9021548062ae857ea3ff15bc05283dea3fb3cac1578f08a3f7139c2a851f981ea03cc0da51ef8aa647bc37d44098b361022334c3670705199e333866f0cd146e60f082ab23714776004800323b91c0e26784088d771aec381475d8e021e443ae51d3a3a61c128fbc7df0ec147d61b383888eab1a9c3aa51f381ee04428f8c75523df1f7c3d551d186ce47428f6c7df0e0947ae3ab87628e571aec395477b8d661dea8f4c0090002479e29b8392a3cb154c8f1c6ab0f5947862a984e90ba11c663598718a3bf00d401c8e808eaf1aac3ab51dd8aba0f228edc367070d47663b4870ca3af15fc8eac76123a71f7c3db46fd8fc21bf28e8c5290711473e07b81128ed31adc3b451cd8fbe1bea38bc71723971f6c38451c98a72154a8e3c799238b1f2436a51c3825204b401851c18256049c01851bf8c5e057c24e51bd80da08328ddc4cb079a10221aac33906a942fe04e823b045111068dd8435088242fa8ddd0c1087643aa8dcc0f70b7e0a028dbc19b0346061a8dac5170ba146b60ae815b235946ce33b867502fa05fc0da5079a0f246cc839829121d146ce14b8289214541e683e90af051a449a836c19d034a061a7d9c1d303d13e2e83c906d1f163ecc1459084a36319dc3378223062d41e683c829705120a547c751af8cee19bc0ae83149f170a3414c8f8aa0db41e483651ad81ee00c42868282a0f341e4148829b1f1141e67d1828f20f141b67c8906d052642e28d5d0b50b4642da8d4c415123d469e21b84411ec1) (ReplayFast.packedGroup 6 0xf2e1b183ca88530d9421452a983924aa294ec34325390e1e1b38386821f132c087435b86820d6a93fc1dd24fd4a261b39288a51b077c9465277868649da943c36d250d494e0e39252a59b1a6438252598aca496291ec5c924794b2e29081ec8d7f0cec35f46af86c21aba8dfc4bb237d09161a3824483e7076c0f9440d899e10321c2c36707091266265849887030d9c1c043e386d60f8a1eec36b07b90f6e1b583da880f133c2034405899e1012205c4cf08150b6e1a282da85bf0d1416f42e1868a0b82215c36d08550c661a1831886270d0c189431186860c42106c1dd041908260ee8208841f077410750bf83be42fa13ec1e104f90a060f0828088670db4219442d86da10b2103c1dd040d0eae1b483aa88db1334236446b899a11aa234c4cd08d10b661a282d885bb0d1416e428583c20a1213fc1e104fd0a0e0f082828453077c11443ad86d20eb21d4c36907510e961b483a4874f0da41d343df86d60f7a1f0c36b07c110c61b6843088cf133423344a18996128224ec4cb0939126e265849a893f132c24f52b786d24ada93ec36d24f9490e2959242a1ef076c87b5205899a48120c5c1e10315486e1a2921aa59301248e852c780824a0408552c5827a4b0e3cb86db8fba1b6a960c5a31f31082e2a4820a8e471f7439152bf843a0c4295ec15d03014aee1038209002e13dc0f952b98bae0dd476fc7510fad3b5e76b8edea56f01b42a483ac819f0784318862b0509032e06780cb00610dd61af8374a56b141401391bca5531a6426c51b182ca46c2906c69908ee12c46dc920d25514ace94d85a8a55f4abc21c84451e654ac618e92aaa55f3d7c21f8f34a55b2a3c4b282e914dd10be1b6842e9da73b642228ed29daf3b5c21f8ed2a55712c494752a983760c74953c14b02ed4a960b380c303694a8e0de879f02ee1b963a386e4a51f072494752a182ae18a494fc41b09094a763188312a4eb49d475d4387808a0e1a94dc58d0b1614426dcc1bd096213625bacb6f16e6106c5ba4da19b6236e40b98da0a533018494bc041010510be2e4842ea52b056c0c052938d3a198a948c4cd0bfa0e74235442f820610ba947c69909b21e6c1aa528d86d615bc288431586860c52945c04300c2020a387c7390e1d0e261f28388a513012c1c4528781f210c2942c01f004e020a941c041021a4a060118082a4ff0184106527d89961334215527b8a8e150c345426783b2099a93cc36d01f210ba93bc631062949d6760843b1d8949ce2af81d70d6d0d6e34f835aa4e30db4217526f8a6e01542a9807924db1ecc361c7910d851aee02080888a7b02e411b42c78a7a16c416384f503fe1aec3d4431786860c5a935c3430c620c5a934c15d030d499e92f92648b3314642a945958b321654288526583ae024c10d52638a320dd2930c55f03ae024c927821b24bf47b4363525d808e042a92dc6790cde18621bbc03d06ed49660eb809b04350dde28f8376a427147c2af835f03ae024c01e821b24260dda3a8c7910ea143de296804b03e51c4633d866f0b511c262a490f68dff19fc33d867904060b840d582448dab1a7c3324121882a071c34a8587067e02e417f87930f321fb43e486e70e221fac36a87c724ae08dc06f80e10b4a169c108853900a6024c01a855f0a2a086c38687090f221f6c35a87a50dfe005427a81ff024217bc0cb866d028a187418b52578b0e0cfc05c8234a4ab1a4c1a952538d2a105426d524383b60acc921525186be147c1b9524f812607a2926c51d0caa15fa925d2090d361a2a924c369099e13341d652478136086238ac7df0e2949160ed82ad2487011c0f952418192039a91fd23f229a148c8cd523f8a3a147c8a7523d820610ca164c33d059148d61c1874aa46711c423a89b28e0b0ce4382522b80720dca914c36900ce034c1d6420b83ba01b4120820a84f300c48e0827905b9488639d921d8fda1c4290bc19f0362039a907c4db02ea48363ca86e18fce1b82904c62d0c5614428eac5670b3946f60ee820aa1ef07748de50eb86820d6a682c62f09761992452c14d090d102626780d30811228625d86668f77072438287ad89b61e6e3a187618f3a1e6a382c1c906ad1afe31481570609062e2e48103050106260c4819903151ade27a86b70afd07ae28d81ea8d5f14fc02d83948a0f028428385050a0208a40b080308d573ecc30dc07709e31bc41c1c7e10d7d00ae879802b1bc213c41c190d721ea144c3558f9b1f661bcc35787bb0aba186c9078578898f05b423e863f098d1ace3d585528d5700ac6f0852d218213c41c190d706c6144c87a855d2462186e91090f7246643d230bc61b0ce2185a278c039006e48ac860438389e2488487b851309fa13e41c1835f06ca4304875852d1f3643d435983e10912124487890e10ca6168c45288a10d3a19821c1c513070643042968f9b21ea3ecc87085a30a261bc437986ab0d5e1eb43dd86fb8aa2139c2bd46b387ca43c487086530b463ecc353c57d09ff48b43794383a44243dc27f874d0d5e1eec1c190f121c243d432985a30af90e0e91090f7070600ac27f874b0d561dd43a486a70ef20dbc359847d091243ac78985ad085203a407890750df60f045bd46fb897214bc02382a702251ace278802b1bc213f427c83e307e643d48708e6501ba168c20b4383888e10fc78990f121d6)) (q (ReplayFast.packedGroup 6 0x4f56021852b03e54f4e1a18345272630c29e8c345068e4f3e0308206a79b161c2d253cb8676188c3d24b89833a06940c04925924a2bcc18f8ae6924b0c8c1948b309243249420a840f12412496492841117114f2601f921f06e14cf62e3933ca67f030499f5397838e02ec9cb84dca78f072c0c353c582d218ec24e53c38186031401852e9a5d20d5a9e0c14b0c460c129b0c1c708224d829dfc6f90dd94ef62598ac6a7774704018826d05b94ee613883149447103c51153b782e6385a9dac12f08d94c8e0e193228203129c4ac40fd820203f40da53b380820432594c11d023e2ca21a9c1c106521a4c1758352a7630d0c0ae81b4a75f057418b47e382be0f4c24f47338c421a640ab84870f1e1e243a287330fc60d4435f828d0cb54eb62578477251d4eae2cd80d308153b7e29183731dbe174297ac15b019a4bd29d4c04902211cbe397873ca6ff4dfc1b953a7a44208d2973c1c925cd4c36314930ca64b12dc99253a582ba49da3e2c7a50f894e8e8e380dea74305749ab523988ea047c91c84dca73f014c0ff539d832204e29cdc1b702ed1cc63988176810b010404253998b0a4e5e1fe93958ede1e629c9c0f704f94e46097846aa57f4afc32d538f86da0dac24d46d38da60382398c6e30e614e368f187a2a7171d5c3645389829e0c129c3c03d06e64e1605893838da21d4a9c0c21b00a61ad4386537f8aa64df68f1874aa6f30624836818726f2039a9bdc47725514de6020807f26a94dde0208110a6eb18e41128316a6e701049188030a6e348c4041536f808a19a29b6c6db0e7e0d5a97ec62f25f94d360de8477269a36e29b5c04126d347e4088536782d20c529adc22326b54d963c58794a6c74ba496653618176037a9afd31d06e94d7602381f2a6b709d4018535980c200c29abc21d24d51ac638c86b0a653052c994535582b2056c0185329864a4ca29a9c15f030d4d462de92788f8b1f142d2534f82ba49aa9a6d2c302854d2e33886790cc94d262bf93478da21f029a2c18924d2061c332866702b618b49219343845208b29a0c6310cc94cfe2c483fca67b170c345533b8b1208d299cc553266f478c37853358e861d8426e5333807a02d2998c06301094cbe2b68228a65b1a943779218a60f0cac983530f864a4c3a995c4b30d22136a98bc32b262d4ca63118306a64f14a48ed47a78faa1cf222cc7a70f0e1162992c62f02be4bf23d6c1c90f594b7696e85a4a64713749618140a643478c3dc531f87860ff298ec6f90ea54c6e8e384dca633470416f5317837612cc97053158c761282989c4c9093d4c462f8812508b14c3e0a584b325454b8620a87ac8fd3161497046e58dca1fa2986c157090d4c2e03091bca61316442d453078d260d52982c15f093d4c0e2a483aaa603069407352ff829a12b43108486a5fb0f3424f52fb8a424be696592f789fe15fa97ac3d1014d4bce1e68408a5e30e5c205868108d54bbe0de84daa5db06ec975c69706a94ba636b8742a5cf1a641aa52e5808607ca971c7610e251eb634c87ad06a94b8605d83fca5bf1f1c2d347cd8e8a1f3296ec7cb09b91b7636e8742a5b70534310929ea5b3136c3e5c7610f951b4e3b686d2a5af093c04552d58b1208da969c77b0e9d4b463108484a57f1f543ca52a5a4a6498e8e380e0a4ab1d44375470f8e1e1bb2923c3f107d60f3426152398d721e4a918c05d00be06d2915c1970f51483e2c7840aa3cf148c95c51e18b1e16a28d6c39708d51fde05d80e08feb1a4425984d88fe71ccc3cf47f182061724141412186860482359c5230d6509e61a282788fdb0d7c91847e78a2e4782163c1d5058d1f960de920e8d5700dc35547bba55e3cf2230c51d08c10ce619c87ba8fc307848d647df86864afa3eec4cb25491f6e01c926287130dac1c4453d867e14f23e4c33924a91e761af922a8f231594923478d86c2479a3a3c525247107ae0e981ea84c7076413141e583a607921abc33906ad08d619f8234842f075c10b421b83ae086a10cc1d704310e561b0839483ff07540ff41fd83aa07f211bc33f046d0f261b183c885970cf4165421583ae0852134c1d904d109960ec826486a70ce41a9435186720d421a7c339069d0dce1af837286e30d7c1b8442786ca109a1c9c361072510961b284248dcf1d1c37347458e8e1d12399c7470e651c963a38724832f1e740cb46e38f3a1b8a3b8c79d0ee11ce63ce878c8daf1e7436b46dd8f3a1b7200ac73900291cde39c87368df31ce437c46d18e721b42362c7390d891c7639c871c8d6b1e4435a46cf8f221b3a3bec7910ef91f1e3e487c68edf1f243b747838fba1e0a390c7dd0e411e1e3ee87868fab1f9c3f2478b8fce1e2a3c0c7e70f011cbe3f3872e8f4b1fb43d246b98fda1ae23c4c7ed0f111db63f6876c8e5b1fb439647c38f861f5239ac7c30e691ca63e187288eef1f6c3bb47658fb61d92365c7db0d951dd63f087748e4f1f8439347a18fbe1e82352c7df0d491de63ef87788cdb1fcc33647ef8fee19b23f5c7ef0cd91ea63fa866c8f4f1fc433647a58fd619b227ac7a509e91e8e3d184f48f431e8427a46ed8f5213d2375c7a709e9065e37581968dcf1bb40cb46b98dce065a00ac6b900291ad635a80148d631ac400a46ad8d5a0052354c6a900291a963528014a59f01248fa430586760c12183c33b060d) (ReplayFast.packedGroup 6 0x1d023d3c7a70cb55396278807ca9c719d43418610a9c3133426585ab0b5a306c07c8432a9bf133426594daa4bb03dc92e54dd8b7a49f2a6dc0f90859536660892b717f9535e03183a6a9ab28dc51ac4a714694c0e31d8169062d288e195832513252876036930292ab288c50e410182022552a2ed45d06e14c060cc9300a9a7016c0fe547f812a51faa17c2690e2e4fd23bec0950aba50ba38dc77d0e3553463508611299f1a042d454cda44e506aa65c4190946532a24cc62f0931532e24c847f1741532628d8fb2a98f17dc23354c58ade0f82a61c51528f6530699b8fb286ff1a842d4437d86fe0df454f46b18d6209a2a5fc0dd016d52f604a80b081df0d9407780910d4952ee25f815f099152e60af84a0a96f4ce47d954b58dde3ecaa58c095296152ce29b8055072552c62ae83c8a95f0b3410654ad8c62198a9cfc539273d52ae16682808bcf19e433885e70cc54ed630093b4a9530e941d680630781475e04a855d23ae0f22a53c22302ca0c42a4dc0f1051e09a4a4d9218a943529c27181e70dde47b438a94a0a94f0994a0287190dea0792a52cc0328560a1c14593df180d528e2de8489250d5286132826309d6003c10d549f8d32136aa4ec527007e4862a4dc7150ddd526607885b708511bb656f81d506860d1c0fc81f70dda1a942ac9497811e08a2a4ac00f04d1524e293941d807e5072a48c55f0afd2d3e5a784a91419523e134948d8e3a1bb2a45c71504cd2c8e1a1834506822c84591832b13f5520e1928b368d671acca418bf6a91348b492654878f9e174aa41cc1917e550961a183450b7e0aa413f53dba39a07f260cc343068a0a9c9c946b383c634ec60c86b318ad4b4e9698426a6bf014c3554c5f86860d142df82a504fd306660c8c0c98b70c7c2e94c19868a0d0c9c98287007e4f6c1a2834327260a1ca2085ab2372502c60c8c4d18551ace1a18345290600fc3598c5b2725313621f85d68d67520c01f940b06860d1462686b3087e317c2df827f18b70a1ca1246b3807e0d0c1a286b318be16fc13f828726bd1acea058c4d06be2b7c29c81d506860d141a385ad290e0a1c13e827f005214241148c350d661e842af8c5aa90f00fc9afd35f03d55096a1281eaa9070d0c1a29483050e52169c98c42a907520c0f3454f8a72153aa41cadf0a724ce2a40c3470682095a230c55f08c151fe23f83caa8fb14dc2a944ff89fe15eaa3dc53728f3168c2a8547780ee49b42a854758abe15746688cb31ab551ce1809404a3d70fd48ee91eb23d1304e5ff8cb3182551c629b8550a8df145429b85a30aa24c842bd546da3d60f2256fcadf27a251ae344867728d30d1c1a0921728cf16a412b5465a7ee1c3638686cf27f5518e1a38341242e095aa30c51928bf0dcca2ed4490e95516e2de9270a8b30c046615457807e00e45e754558a1208a2a29c093012a330c6598d2ea8a30a6490c544f80720dd491a80768acb15943879258a897512c3a5544da486184a69dcd3b0a36146463a4d3b9a76149c647544ba3c61662a24d1e30a9d511e29b9445a672079aa21c0f10d4951061a18345287f03dc14253e1a7c22952a1ec05500f150ee1478d10a87300f41b9938327f550de00b9435804604429f6c03f1f661bc48f193eca8670d0c1a28347040e008c1428503041150c604980b0a43f1d241b94cb7a43e0dca659c343068e32be2b780a5045132ae2db93be99474e342a94ca1a66e15423bdc55f0f411d6e3bd875a993b146c99c81ea89e313c47d94c9b8a4a36623c6c6ef0eaa1e32631c6b50ded2b7e56f8cb697f70ec41c34adf95be2fea618c521243213fc9004adf993632746318521186232bc56f828725961bcc916857f0cb23282618cc9d18c62b7c1438c312856328a653c063011130c66558c31196e329c65985a319364b3c2898c9d18c62b7c143857b0f8250b637c81e6994f32ac64e8c6315be0a1ca168ca307ca32dc6538bfb0a42326c01d92cb012a50be37786f70de647dc367922d079202c4209857aa85b32746318adf050e50ae2939429807e509e90c94258dee508e3a88372a8430254a0fc6f70d9e02d2a0ed35f2431506e2d1857aa833116ca0bc0630755505604d85650795504e04a81e8a823025405a540f863a0cac5a6540d8cee1a14309540b86860d14a04c1030b920a12a03c6f527f31f0c2e94c9b8abe4fe464d4579a45a15e2a02c003000a086c38b826899771bdc36780b0993b30c456f867f068619dc15982a719763274650822b196e198c64d94038caa0c0454654018b7e09fa9ffc31d15e14ff69a380b4a7f7024c05a53f986860d1c2ac855d0452029465353f786024fd62af9264a7e71b2c37949e993d627a418f89f8a7e314dc02a8394a7df14a41c353ed8a6e16629f5c45b24f14fa62db80f1084d4f6607c8110a7af14a49e9c3b5070d2b7e56f93d31939327e2eb8ae18f861bd256fd3d918c60d141a093d7193e32841a2834115c20d0c56f867f0cee0c7c18e8ae513ce199425e8ae2a7b34f649ee4c9f868a0d0417e8c9ea7cf16bc2eb53e58bae4f6e3ec86f92431327e9ed834127c2327a9f1c5bd250d4f864ae82e914b14f7e1a2834105f94f7633b83450d0a0d0417e8612a7b74f4c64e834506824f6c63193d785164f5a9edd3d3193a0d141a093d919760a349eb53d9a48630c29ebc2fd193d))) (q (q (ReplayFast.packedGroup 6 0x2e6c25391b4815f537c05780dd1ac902be223803d0a320dd43a986d1015e05cc68e4481899a133ca774459817e0e3c2138013087600f402b851906ea1d2c8f184e70b3110a620880bb038e4c6c0704013802634c2212c4cd099e14e429b8ca5256e34b2009cd4529be34dc02b846f0025048e11c82068027145c21e847f0b5a0d8c5e18481084a10a4009812309a651fc3b387690f861bac2e885330a6a14dc321864b08b1134e2ae8d4089031de43e785d10cae344a213c0bf29c5107e02083f780c202221e3c4cd099e32f495b8d50872303dc141438f87da537c6bc80570d0e19d426684cb1b2235a42d485a317522e9c20d8ba284ab133426785390a6e32c495b8d4a817f015c12a839107ee0f1c69c83e9007a015c28c94dd1af202541b184cd0996133c2138b9f17422e6444d8375083a107c1e287490d4a1e84027838f017d109e01e805729ba35e404a86870cea13346c88427083612042d48ba68903168c6b444278aba14641e591f7243d0f1e1fb809507d2109c28c803d078e0dcc3a986d1096202d2213d4dd0cfa06840d484cb1a6e11fca6584b1030e28a21fbd4dd1aaa3564698843b07d20f1e0d081a909962e842548187144d0e461f692c8871b08e41074255a9ba31546248c4f18ba14542ae947f23ee1edc90081858cb231020aac51b03d902fe29892491a9502462df80f705560a0a02bcd6d0122366c33a81a103521a0c02b8c590c320ac40c3808c80af02fc0488d851b36015c69e94dd1af613342678c2529e2357462c815502da02f46a692b72a1232d45f48053006a0374a5f94eb00ed02f622983f501790556265808d0bc6130a05ec4cd099e025e23b8bae8123366c02b8d3d0a5253746bd81b3099a068426793d708f60ebc5f48d6d1a9a316402480911b1e0e2461280e71aba03741fa892d1255024625180571a7a35b46cd93d717d23494a6e8d7b036613340d081a9099630940c380e701ba05cc46a88d70836234a02bcd2501223244293803f1b3653746bd8057086e36143068d09052a509a048cd9b18b2011c1598111011a03dc0b68cf1184a34946cb803d0a3e0dcca32875319a61b44a81951080af0244a8d80568123147c6cb4059952a0ba453a40579b3653746bd83750ea61be4277860d1a12015c07480f118b233c41558111008e3244a7a921880af13bc1ba8749078e35346cd84cd08de1de4a6e8d7b06ca132c2678057176222b45db8429017a0e3c2d986a5012201646cd94dd1af6132c2668bb708aa02fc08f84cf1762070c5e286e71ada0fdc26987ee812302fc26584cd176e047c2678bb103862f1402c86e70f3e135c9548411081e2db44998255177901660488c2480af13bc1ba8749078e35346cd94dd1af6015ca8c9501017e070c3bc87551b3653746bd8365178a3574a818cd303ae02f404b842709d216ac2db839519e205542d980590dd105566cd84cd0946129c2548bbb1466178c9a7828301ee061204bc365083a0e3202bc4ef06ea1d241e38d4d017e366c266874d245a47dc3aa875329ba35ec1b284cf175e22a408f84551ada015c352839309ce14ec04b8d5d2a06334c0498c24812f055405f81c31b3653746bd8365178a120404b86e70fde365c34a86910aed015e6cd94dd1af6133c2668baf08aa107405f811f1152070c1b28bc500ae0e443d095190dce065c3c785610aba365a2b0c627178a3574243950309a6334c2b087a89657016c29f8392878f366c266860d1a1253ec0d78683099e4adc1d98cb505be2fa46b68053289e316420891b92a162caa1c6c4cb099e0e3c1c686a50f42023c1e3855907c63572277c37518b21a0c33a86190ea61b446cd82b1011a05b42779512a9f702fc266847b171a11d46c24d9ba9f634f433a86831b361844a86c4cd076a11ea6cdd50d17d23094a7d8d3d1b3606cc0d08d6d01ce03743438675081e16a449a551d899a132c216927d0046140c924550d97d23094a7d8d3d1b3606cc0d084cf1ada039c06e892a9b37366c62c47658eca52c26cdcd9b036613340d094df1af610f421c8d8f1b0a11ec1d783b5184a35b40738d4d17d2037449683f529e23572496c4cd0996133c496841b125d53ee6cd950d29f6546e01e8c2489df540c27755198906055c6ae950319a6365c9098c2489df334c9fd8c24812f025c02b83c909de0052a8bc0f7008e0442a7dcd9b29f616b429183750e9e1f0c2e88d970caa3492a8ac16d0119544e6129511a8223572a87d2c509b1543621f94fba9f63162a84c4cd099e5422a85c2c119e1542603183b1074d541e06e83f5125d54160b680b4886714242194bbf899628dc2548bbeaa07132c26794ff814a15bc1f154fd8b7e0a0aa78c3e529f1272631f84c2817f53c4a7e8d7b29fe1a1c33a84cb1ada16a405f841b139154061fa8d6ca9ff132c26789bb083626daa7ed4df18b153eea6f8d7a9393103c4e454f98996133c1ee83db003213e48fa40bf899e26dc20789c2817b02f405f86a4a9ef00641f149cb8cfa19d43324101820212a425989caa9eb0a5469254f38b7e17a20c2c1a10352061299dc0c1267553c634386750b5253b46b654ef8766535aa76c4cd099e26e420789c6a74f06f4382c7cb09b5162634c8705018216249d354eb8d961b0296fd2df06ad53a634a841524a61f2e3e585a6a9cf1b2c35652dfa5be) (ReplayFast.packedGroup 6 0x1da464a94df1afa540c66b84d30996133c45483db0ab253e46a0803d11461d241ba843f115b490c6cf48a383ae228a454c0092a061da464a8c5d115200f445648a980ae002462e8769192a540c4548373115b35041f28d9119ae19f433a81a10352132c92190f71b3e198415383171a52061c67a83010cae2d3a454cc5d192a537c6be874f0f8622a41f28d91248643dc6cf82870b5a10f42eb48a998ba32546a0874929be35f41b2950319ae075c26984cb099e490c6cf85ad087e1e842ac83e3005222a414392b891531d4c36880470f1d134e26684cf0a7214dc26948a386ca47b43d092650b6e16b417f8cf50122367a44dc7530da250c23c7d3fb02da042a3b4c0092a061d9e0f1822c8dd30a1c046464b99423eca2b0d50d17a114ee29693d289df13342658560890303c4134442787ea2caa091d383016902be38a82648027132c3744009802602bc09184ef0902157404a800900ae1454265864b0a761d9c31f91d70afe1efc36794bd016a05b42608c8507d603741fa84272a1231ea3b3c013015e13bc09180570a2a002424080950aba192c29d84cb098605b405a86d10f8248ec642464b89961bdc37986cf0c9515de0209281022114ee09180570a2a00247d944818012015c091851518fe3ecc02b86f123c6120428a94791aa513be057805702461454a6f84ef1aaa12042bb44ef802602bc091855d012a537c277853b0012015c28a84cb06e61ba63a9874d0da2192e91680b50afe190e0b689c88a77015c28a8d31084a34dc1b192431a8a16b429d4627860250ba29dc22b1a2614ec66245b38a72014c0fe457786ca490c1158d611a2a331c2d6853b8caa49ca277c0470012048ca6f80570d0e06cc33a84cd0342132c27785a901ce109c29d8d551aa6168c06e8561926a24ec20d89388a77145433e8675099602542ae853b0ac215fc3df86cf016a05b426190f70566198a2b0c52d099618fc261816d1a3619546ba82b30bd208ac2df8cc928ca33a229dc0950a2a48ec9a381e8884f14545ef8be324761edc3df91f70d9e52c420894bc801300cc01e80350076002463f8d3109de2f7a004c03b006a00f40918057001231dc2138bd080131574004800700ae1454a6f853b084a34dc9218d450b5a1adc32a8d128a7700cc02b86750d0614b492291db09de2f8c8f58bdb075e1862277c52d06ce076ca6f86870cfa06cc33a81a90d06132ca84924303e60a9c11586630b96029c2b884c30a22041c9ac854a8247357c09184ef007a00ec6a090f7192913be29d8bed09de357c091809506c6015c2b087490ea61b4437c94c9192a011c2bb9505022515de07480f70d4a076467a45618a762fb46af812300ae15842bb8c948ac3011c2b045778a3615dca5a456183e643dc28985608b3308ac18b457789de02541b181d30a361a940748111009215861b98d408a77357c0208123286a015c02080950106022406b8d7101621b443a9853b1a8214641b9453ba9be35f426684cf2a120ed46a78d89017a0fd422989b8824702541b194df1afa015c1438123055a0a8c64a8cf503a600ec0aa80f10dde1bdc35286cf009e13bc5f680410106035c05844ef899a133c02a805309a7353c95b8cb882470a1ca6f8d7d00ae06bc3418d0d09a60acc1558d29192a0b7467a81d30a3600ec0aa80f10b6e526c37786a506021c540278cd704ce0b040918cb889a719d4341861288b30b7c1404427aa1231ec8f58c848847545405a438f83921a641ab879b255102fe9c18372815f31240578057071e312c1fa8c5d0a2a168ca5894490ec502be6248057188e02bc05f8c4518ba133c26692b7186654245e68053006a547462781d5012a0d8c1c785150aba108c3d594791895108e35284230f4102fe02b803d0a320dcc3a591e3071e154a057cc47015e3114a848bcd00ae1a1c0d986750342132c62580e718ba16a406e85a3127502be02b80950a3200f41b9874923ee109c1e5401380ae02fc0098c551892318428b80af188a00f422383750e96478c2cc838f899a133c29c853718664adc62340af80ae19d43418611015e313c23f838e884f157462e438f836606842658c4b071e11646239509179a039c21344598996133c1fa8b86871f312c0d981a10996133c1d783b5188e2f340739506815f0d9c04a8363099a132c91e8c3b24fa10b40ec850309f603a401193d324922f346238c4b006a0fd402a86a90eae52ca009c0bf0366068426584cf071e004ca6f80af29c613bc1d783b501ce11646b28d4917ca0fd406e892b094a24ba22cc0bf071e004c05794e309de116421e84d289df133423d44d39aea06cc0d083af076a35440738bf107ea03744964459817e0e3c057867d07da532a213c0dd124502bea6f8d551ac210f433e86750cc2357c1f686531749004e1c780bf00ae19f433a842729be004c1af8519007a02bc22c8d551ac210ec2d683750e9212043d0866107de357c32988a28903133426785390a6e32a495b8d4688b300f402b851906be537c26684cf012a12046bf8459088e1f6c3a591e328fa352495b91c91959120601e843b28fe48541ba445980ae1464a6f8d7f17ca111c24083751a921d248fb83c907ea3592057c38f017e109c009803d00ae1464a6f84cb099e13ac22c8d551afe025422383750e9e1f0c0578be5090235241f48d6507ea)) (q (ReplayFast.packedGroup 6 0x4a670c5192839336601e837299af1454a3c4cd3806a52fa667c5152835332e20893969993111463b4bc5838e2f12663c03b1f65331628a947a9983147c9004cbd8a2a48ea65cc1c725c132d625592da9963076c95d4c8b8a4e322a5f8c2ad17e132b619293c08fc712e43f14ca983764c1a652c1bd2655325625b92fc86ef0d7c1bb479183ae1e42648c69906a1323626591be991700fc1b94c878a6e14e48084c858a321e7263fc411155931ee049855f043131de291837498cf12241f04c61894a4dea62ec1cb26f131661e880cd080d315602085290762476a629c06307661aea627c6012721312e10e930287ff136c9ca83fe9893057c24e4c478d0219ec2e5929a874f01ac1d34c458346066c0c14c3b8ace0f8a61bc4b9086130ce2a083a880cf019c0da4c259dfe0a3c7614c0f85ee0822600c53903f92ff677b82931e912fd678182931eed2fc692193dc97db52946064be9a67a0a0a5f2c4cf019206d25f1c1c10279205e0ee83690a92482240ac815102e14425efc1bb038a070445a4bdb88ee12c47b44bd1883612ac7b049f386360c744f94bcd8ade029425e84bb07c12f262c98510978b02e420a93a324a50ce634c8338978702ec209858507fd2eee051848f07c12ece339867b0cc12ebe34d8610973b072c9204b87839a43aa5a7c1bd02ed25b63cf874525991f6e1fa8b9c8ef714b494440bd970e02f40048c1e817b53745a7896d0ef61f6c2298009184219d4a788c15182e02f4a76496d8012134460b48af8b460fd42298bb28fb72e1c0048c1f115e13d4a6f8b870ef62ea41c583b704aa13d43bd896d06c2107c5d78c6b190e1f6c22985b701e210dc9694baf8a324fb23edcbd1190e10dc3ed48af970e13d44b691b9059a22ba5d3c2a505012e1e5c38ba7175300246074ba7801230a40048ba704aa305c28a877b28f61ed437c8bf9006e3eca5d3d3d7173700245e44b8784aa1dec0048bf9185200fca618c16969f002460d493b8a5624ea4e4c5e314c125b60048bfc92770abc0f944618a5a012c2304939806e532249ac96d08e225aa497c55d249924b615793d492570b341408023295d22ce15790f68ceb1a1c33a85a8916314dc29c877b80121dea457c6830cea18623c7c52b05524b923bdc4cd099e53623bcc2a323e513c627880788ed31da4145829519c11da667e828f19b9189e28d94288ba30b3413f4561807e32da27ac00917e913be908837289a74df4a3c44258a9a15749c6425580122fd4212805704aa304429b8c290a2a30a461684f529c2537c60d83650cfa19d426684cb0cc649cc6009503182a157435b88b31162106c457442591ae109212ac4251852015c12a84cf099a4adc5fe851529be306c1b2804729c2134c27787cf0ba213d632a8c0a89df14e40ea85150f420f1c2ae8c012a063052269c43f0872303c60f852d08c30ebc8ed44258cea1a0ca2643c783ae14543bd425591ae30b20d9c0f7054e0a0c27d81f2830b03c42db948e802705cc05a40098012015c26982550026540c61b851529e2311401e84f4802709540098c530ed230bc0049503186e134c62a818518c2248c2308c450f7e14b49e986cf1896493c5e6418580ae134c12a80092a0630dc0098c5318aa1a1c0d98675034253746278185188a4f5c2d48c4b179a039c2d180dd09dd06162af8515007a0612009c6750d0611bc30880092a06095461b805709a614541e394dd189e53c4622803d086e004c1ba43c784aa315412a83c6830b06143f643c789a2312a12ac4d30ed2002402b8255078e32342128c8b09a23212212c0572a06319c1e38c8d084a31dc2af8515190a506c3df86cf249e1582212c55f012614541af803d12463264a6f8c8708760ddc90987490ea61d3417f87790da248b404880b50afe31ac2569498878f540c63394f10f1e31da12ac05709a60024313825529be540c1e3842512561e3c665492baa0616b4921878f19b11096a6f867d035234dc2d685b71a8a339418b8090878f537c28a9503078e33142128d3703ae157c1b294cd1a650f1ea8183c70f1f00f428a84f586e6004e2af8093007a004a1e3c51509ea537c665835f087e0ddc3a787c30ba2195466042558c4e015c28a950304aa333c662835f29be332c21d83770e9e1f0c3c785ad078d1e3ea8184f5a48633621e3c6530ba10956313805729be24ac12a92431a89095602b862729be24ac1e3855f0a2a0d7c01e825509ea16ac3c78d7f087616dc9098cf905fe03dc15382828f1f14ac15989cb0bd10f1e02b85390a6e490c1e344f5807a0d7c2af81d709ea1e8435b86cb0e924fec25a837684ab075c02380570996133c12a8d930a560acc4e585e90b56142427a83e30d9600a43c7492b8abe075c28a892b06be248c12a8d79087e16b492a83769257157c0eb85151a6e109469c83650ca616b435b492386be111c230922f06ed235e2959244915b14b49224627a486537ca8180570d0e19f433a81a10352132ca7886610b5243dc14382a7062e061c31388d703ae157c4568d1d1af233ac32a8301169d22b628a83650b5a22b492686550f7a1adc3e18255087a1762456cd1b115a3482313ccd91afe34ac67c85b701e2189a46bcccb199e3324456c653087a168c5e048a9806a49ba451c55f28dd134e3b4805718ba325426985171159134e02b800918ba) (ReplayFast.packedGroup 6 0x4df4116555993b22a0418e8a9087b7159c1ed5307a60e4812aabc01d004a0222aaad10928563eaa619c0631865554e5b78477134d1eee3dd92af086e3d9aaa8ca1509522db2aa7c38f16a548ee020923a95c3079c57085da8dbb050436e834e99eb15042008cf4aa9b0184a9544938146124c0b5554b82ca0c5a96cc54304112dce23a8b7297732ee44e18471138d2ee623b8bb88b4b1a5496c85a48f9b1f34a7855478ce619ecaa3554984d64a72aa3c5e30cc555162a083beaa7754ec5594d098a863422aa1c55d0abe40c2aa0caa11552103c19c8a8e8c37146c02a861aaa7f259c54882e914e154f619c8a90aa77103c556525fa49e497c63d4ebd83863af2a9ccaa1081e2aa2a77d4ef17011f363e694ecaa6f12944f055359746103c5cc5233a4662ac2a99cf0b1e3210fc7885531857a539c15b552f8a3e14647ee552d8a361484293915caa57150c8de5529807e3272120c543048246f2a93c539193936de6d98db7087e36f2a92c5af0bb1548e2d685d8aa432a2c18e89e2aa3f043415d47058d2a1c12a8ec5150a3e455aa8cc0532a31546e29085151fb15466290861b806e186c90c51d588024752a81cc332a06008c21855138aba4be29a4c5ad0ba54c6e2e4931aa63b157c0499349016107ae6f891371f62443401c8c85263a07aa0c2c1d7060206123edc5a30fb5544633d86730cc9543e34a87caaa1712a45d05507a226447c896912f1cee33947d5550581fa10b2a81c6810a8248d49bc46878d121a1c6a555019ec210fc79b54fb85823c02a7cc14d09522d3a5aacb5516b153d628d818ea9e31a5c1ab45618a4e1582a77c40f16f153b634b85a4a9cf03dc0864b55881e2d5296ec69525b953960e494e18d3213743cd92e6a9bf178c30954d98bc61852a69c19b0356039a670c44519c10ee61b4836707714ca610e93aea62713ec14147f3994a1fcc994491d82c64c4a466c8cd123950a634486870ad208a4a14809d036953361918b32a997247419688fea97f1fc49da54b58cf619cc25e866482ef12d40bb48cd919a233c1928910a94b4a442884a1b86420c8c50d48cd863e0cac466549b8a321582a4cc1c909b94c6e081843091b709ac98d83149193236c194832b1191236e46d83271219523e33d86730cc551fe1b0947b8aba1ada240c5af0901513e083818096630c84598544d84d6529aa1ac223014d50a6050937ca84f00fc79a541da83a28ac18f8a04a83b364418e8b4496930c745a4541ba1460a3c7ea53ed9f5241f41499126a7bb03e408653db863e280a9e0c54107594e5e33d86730c1a198a9cac5bf05012bf6064840693ef27dc57e8b3b064228629c8c2931e094e0e062806ea6ff07240de81c312954df62b48228a6f712a42588b8ea6f315041d25367818a04ac037535996ee28641928b3aa36b487c8da4a0d86360c9c1948a0ca02714e48094d658a423592577c51f1a2527de9ac89f7063a2bba9acc3270636282a99ac56707bd31fe63f88e8a65709ac93b931b83460b72983c12f24220b8297ec02902194b8625a86911a9311dc6a452bba5761b628ffc4a9029a47fa96dc2731a194b4e2588d48a58b078417052c3a9520eda939c69124e54aee0a686b8a573140c284859c976712f45d952a984e64d9a951c2dd05b604ac8de528983b2061293ec14b064205da939c1c308ee12bca87526fa5861362936c26b062949560ee81e105b535260db84d90f2e1e5436d86e11a9204f2398ccad064a052c3984bc98b2e2f22924c2730629490625884d7258604ea91ecf65086e3cea91dc6890d0e47e40865239823a070c1738d1aa46b11a4233812d0751487e1b6836908cd48460f0836d0b921442905c26f05b946fe23b81c3258a36e28dad1c308d5363e2358d8f08cd43f693884a0a023070c08e8ebc8dcb18840a6865b0dca05da77bc4bb26093b1ea7380b49d7b4b1426b4da984d6486a22bc12f05c1049609284569b3f4a8c26d4a77823a047c53b4d9b85f2184a6c4c6951b11365e34884af09b1364e20d845697cb072c5f24d9189660cac6484d8f825210c26c4c11d2645361613592769aff0e0c3544be38dba2f8a6bec69509b935ee08e813c9af31a5426a4bf597ea3b1a5fecbfd1d7935d629b8c9c977311d45dc4d7180aa02dca384d6da3f204c26b4c3090369359601b94e49ac303fc0da4d5f8cb2195487e46418c821e926aec16902c210c26acc0371272015430d4d55825e0b7a6a9d3db0ddd354601b803b1b5115e62bc86f29a9f14fca6947c983760cac3e44d4d8f161cf26a5c0fd0861063e01d817b2861063601d80b302f74fcc7d94179a4160f2a0a1c179031a05ea09fc143031e04fa6a4c19102ed351e25183f09a8b23cc20788ea9a83103c5494d3d80d2083269cc97115360ba453c4d378fe20b82699c97108ee2b12330c4b70cc134c603691bc9a3b01a468e4d2d80a6344a5b3c41116cd34a600c802101113496306852e9a43018402f82e09a3b0b4c1064d158392345268dd2c509b93246954879b1921345634c9335192102de9368076816702dc00180b29a2700e403b92350f3934360ae83149a13090c2ce4cf98396060267ac063075106161b2818499e314649bf4ceb8b6e526a2b2c3630ac91cce194873299d3070c91c42798a1a09e23f6c51f0fd92fb63598bec99cb00eca6140138126)))) (q (q (q (ReplayFast.packedGroup 6 0x31d60d183148f03136422787810f291b4e0e280bb0da62f0a243c4db26ca121a62dc6352491310e31886d4981b0e5c57e4bf389ee140c2f44bed8d462e1a592c6a32c01267e06995a71a9509962d7830104c91f2e2f186168f530be438cc5f90c3116c62c386952b2a10543e5448b891610aa10ac5210429158e98d93b4870b0ed49b7434d827e07049b6434b81e256fa19bc51b03cd0cbe4cf8b2505ce2bd2176cbed17ed0b166b681b48587077c0ed822c84c7147c28c8523234902fe01e9250815b00f405f80ac846710dc2228ea6846300ec90c93f30159086605f80b2842b00ecaf641f983be561a0fbd2050e11065e6278d311aa905c61a281271ac203be2fc82dc81db4d540c040eb809614b41c240af9a2203b414380eb18ea2b7c1a18347015e330c6578d2f1a7e30342ae85212596514c01d92f90dee18fc32a86cf1a8602d4621816d064a0ac41558b232c1e33fa057c343015e0c0467180ef1a86024462140ef81d602bc1808ce30d6631d401d83450686502469a80ed050e14943a385ad0dea1f0c3948c43054633fc0778c5b05d903be0758c75015e0c0467186b3068a0d0ca048d3500761d1c076828715be1bd43e186ef23da16b4292836528a6075462d80ef0f4207e410c40ef868e0d041098a42815f03b40578ce301de0a8c62140ef868a0d0c0578ce3281234d41b280eb18ea1acc01d945301da0a1c56f81d5066e33fc0f286ef0dee1bd48f686cf0e6a085410d82330462158c13181f7058a0b0c35a80ef01d20a142df8d43065e05c40cb87a9069a1934198432f866a02b4197864d038a48aa131c343068a29aa057c0af01d631d4131803b1819098e076828701d631d469d9218815f03b414380eb18ea2b7c3778715015e0d2c67f40af858202bc002826286971bbc1a5871523da03b4143926504362fcc00782b12c2209a21a5c55f1a7d03b607680eb18ea50ec0768adf068a4f7c67f82c114a903b61a18345290a338a075d61519c6586c56f8343066e0d141a0961d19fe0b04606822b28b2344469f8cc316420a249fb834b069a08cc118870b0e32098c13280ed01d616d42d8922aac3b2fc4621561bac365854671945984565164688561b86860d1c52056198a4213fcab156178da21f0492656159832310ab09c343068a0a8c13e56118b5e350ab07c2c119c548f691e8f6a84cf289c2598ba4801b14e416085530f56473438a81ff001a099ab06d34727f5582e32a86b68c2b0ab430a560983ae024c352558980965622ae5c0212b9530860048c20a70b4e143ce4efd9e0e10fc77e416382c60412b03c51b12724cdca3e4d539aa63ecab02d5950f3653c2b01c4a518c24d9495047858f161e1295dd2bb027957ce0b395f2ac030be45c355ff8b7616f462455fb82d24c5421795faabfb05a4afdc63b062946b62fb8479235957661db95d9077d57e62948380abef165c1d0840aabeb05f408655f382c600c291ac5f7246957c62fb8468abdf19cc30855ed8efa4b2a98ac169262957ae17d90ea8c6f18cc31b8510abd3149421e86570536548aaf3c0c90815579602491daabc71be4ab144018d02100423652fd80324bf2af0c2391a61577e1d98774abbb092469855db834611a2aecc04523e91dde3bb8758a8330ecca0c55d780761d1a653c2a723e51dd60218ca68ec71dd43b155d58b1e0dfaae9c6a10bee1842ae2c0632b895746011810cab9f01141d89330ab9b1edc90055cb8032020aae4d55d0219571e06e95b8ab8b0ec404455c380860222a52c36706f25292ae0c0371f661bdc361805300f102668f680990436053c35255bf8b6e099aadec4bd0ccd56ee2ae83caab7300d403b55b78a72512aadac69509b5528697284f7261502be16081e529421bbc27580ae923f247c2088b78ab6717742f08bc8ab630d142fc868aa98b0294a6255ad80da56b2ad7c5f70c2556b62a483a8ab5717f423555a9a67a09fa9f2c52527c9569e2e285c10d1556962238ec48b7316ec2dc868aab4714ac2f455a1820e042406552bf862a041431d86350855135634884af0b9e188c95f84d4a5ab030496a559f865653e2acec5f50be61442acdc6a305f62e1a974c1c525d15666a5e811529614ba697480e0ab2f18bc315867908f22ebc2f08d8f073a4822acac695038e105426e55938afa4d1c05955918bba2eba03ec5f708d501ee03e800100f5563e2a2868aab1b13e41f1558b89ee07caac0c9252b01562629691daab0f0774122558586460ca459b5583838a0d52ac0cb5b06362d02abfc5bd0855021e043805d00c6102aabec19d034a33e4a278109278555ee02486689a6f04bc62792051a6234daabcc5e30ccd55de1a48256a67f4cec99f87710e2502f605e805698c7318c0f253a78d2a4e9aabac31f13a555cea5d8cf9099155861b49560aae329fc4eb831d151d4ee60528caf277200c2ab7ca13166a0c945b4556d93aa2a741928a7caad7129c5614a3b863e28eaab4c2432a99559e34a869116ed54de2589536a7174e2c05955658a323362aa5c2232a9534262b48d08aa5f149ca97525d854e4972905c5fb24154aa631d92a8999300e466455638a42331a96dc63525b53bde3178ef69aab18046aa4d318a9234c23f1c6370fc54d1625e9344aa1f543c6be55618a821442aafd22f06e1226e44d8372aabb006c0118088aab7) (ReplayFast.packedGroup 6 0xdac31f81131e9a33047b54499805e0d9c00f836d10fe1bac24c88851102044ca13923d0a42487c90c88830dee106c3a88c8b22a11bae410836b06da222c192887d262a130a23fc69123fd0f1642d83c508fe21fa1e2c35d078a11fe1b3836b07d110761b3801f2116473c79a43c5904a0cb41908327114e2244621884886bb216c017801f06d60f141ae81111e990f16017801f06da04447af435d89c2216c286802f09fa007c23f835d10fe12f444085e9022258421aec1d30a1a00bc1ae836706d20dac1b6829505361f84b0d8f35184a3c4c7a1852719160a0c14087490ea24c549da82cd0eaa227c44e8ed9083a14fc59583c50dd51f86286802f09fa007c25e85e902223db223fc36706d64e3c3f0847f07d2227a3f0c3b9004e0d9c00f915519161d4c37c949d051e42947b487e1278e4a1242dc85b050e50ac270c3691f820dac7e48fcd07ea216cb0f80d71c5200f404a80b10d8e1b448fb875309c20f22b0fd2850771216e1dc928506ce0dac8a18369227e580442d961d87ea451a63ac26b05b60b6433c8c7487730ee4427561b805e007c088561586ce0dac1b69143087e45eaa6cc69b29b158461b3836d255e3db2b07c6790cc521de19e833f10ed126625b8498ac030da41b58afc8f7711bc3dd53a38172037e0e380dea6cb071c9d184da996b071c20a85a4940312cc0de869108e232d49b284d893d328044f455ed88ea4c8a403c19921d5201640284b1094a1fe49c78806abd307341ad55d3a0da0912adfc247109112661b5836d0931561e2c292dca43f17dc90f555f8c3a12829c7c15f271d54be23a952f0bee22aaa97c46f08ea487c455552d84d603ba5e8c36d10c2218c4328bd1103d544e2e2842aa7ff11e4ae9425f8656097a506c25f141a4ffa243c157090d52fe8748fd5052a449aa56c2f71b51525631784309d6b3ad414d89e89d6b3b2c1488eb489231a2c2488af0a927179430b548593b2364455a543582ca50d2a2fc40f154151660de84a91b3d514e25b83e2a8971a6c23d8618a8830bac1738a6ca87712bc55a53c98a4e4f22983c39d0c024c1aa16c5bd0bd14e4e7b68ec305263bfa6b4c2d71ad14db62fc93598d36186298fc48909852d462548c909477179429741f7881207da505d3591476282c1958b5094770c7451d4b7396e6269a55ec41115794be622b810324094bc625b810ea5db1d34916857c825304a4af852658b7a10c27ddc6810ce618627dcd52d2a5e3eec28a8fb8a49317742f085108f531a8c3d4521393520c8c4c951d39e463c6c2228f2aa2631a7ca564d8b9e7a110c79b423384663a8c21f8eaa9b0f14ac15985e89b07478c2a74d81814a0faa6bbc3ad0a020f8a6b6d55f0af9359e2fc82e0923b24742624d57807a352e28c853928bd350e7d5913105663c8a69ac301292a086a68fc75106e11386270837299db10444de4ccd8b1e4f02644c69b0cc619e45d7437d8cd20df41c04af7881e2bda006c5af051a003222bc60108ad3146a258c848e1b1c349fa4639844a18e418c4c1d80aa0d943aa86a508424fc20fbc1f7256d30662b5848d07c12bc6ad3843095cb14a42f44ad38b7a286e244843094030a4c14d8ef293d33cac1478f068f9b12c419c4767863a4bb23a3c2e90f991bb6a5f921a8c2b13e428485e883f7347c0fd8c5084bf27a45068a1b140107ee30a81fb015e097c87b8c8884bf0d0c30a8345272633b40fd80af0092097c29486ed1b020e246c38c1d1aae148401d8d348ddb07ec057825f0a520d0c30a8345272633b4147867f034e128c3a386ed0cb2361a3a3c67f0cee1992376c4a30bd22c742de84a5093a2c7a12fcd8b0a4a0d0c30a8345272633b42d7828f0cfe19dc1a38d870cc6307432a8af100761d1c6b0888915ca2b4c12f86ef0df21bb46664615850e1854676940b1aee1d9c6c08d1f18a230641558c891b1657a4292942d0fb11d9e68f8c1d1b0e1d9c6c5861519da0a1c0fd80af0caa147462880491832510464484fb0712544c6ab47678c2a33b414381fb015e0d0c1a285290b7e509460e82851912006c1c48d871a86355a30ac6770d0a1d9c6448c51056618523b3cd4b0ecd0d3634c834c9a97352c01d8c1c9a970d1c1a18caf1aae361c2ae8d1f050e148490c86f3245a352c9268d8a9a97148460e8d3518a1350e10a8d6683f7361c1a181fb1b16350c676809118a1350e6a18ccd183a352c6448d1f1ac34fdc14791ed0dde4b2a6a5c1fb1b16490c6284d439a8600f460e4d439a3e0d1c1a18caf1aae07ec6c5851f18a2307469a822b191134d604a855d051e4b2c97c86ef0dee47dc36783cb016a11f419293e319d635da0fdcc1d03f610fc6bb8d1f0caa502c676851f1a6a355c6598ccd292234fe8e993f69a6b347c01e8d2f8caa15743f641fb8a3e0d7c1a1834703f633346578d570aba30741bb87490ea6314437c8adf03aa34bc6448c1919da16bc3d085391b0534be1a1834525960a1c1498d2e83f734d40fd8d769a6b3074a058ced24260c0468f41fb9a6a322469f8ced0b5e03c40fd8377183907ee2af851f06be2b7c0ea874923da1e8460e809318f607ec01e86a49a7f30646284d3586860d14a49828705263144697d39319d934463a187710826161405d931f07d933fe11f91bc8c6b4e9418a86350bd1338e06494d325e1330e19e811d0dcd)) (q (ReplayFast.packedGroup 6 0x1a742d448a5a642153244cc3cd10e1196e2e784af0cb5224625994e88dbb070436e487590ea0faa412c1a7104921de0f081dd1acd208623b887686db06f41b647e18a3e2082369c0410fc1097e1a4825e8a1f104c36942658522099213cc50f04f1223e17b952c89171714245488d8d4657aa2f9c5f32b2121f634c956690f703dcb0940cb803e08bc0fc80ca90f306f46cf4877836e4902372c4ad0dc905de0db81768acb075c2b24733894e1cca13cc5fb04f105660ac944e90eb0fc425c83e290e30324381486d89764f1a434d2e7244208da183c4a911490c1631786d484270c14109830690b315cc3d0484588ee0e3a41fc15f09724f1a417d25923da573240dc03d27f5200e2db947319d51ff60e69352858f1584885421384260b1a126c2f703c2077416d41f9905e07e4126886d08221ff2126c84f049a2164207886883f320bc0fc82490ff907e60fc882f048e21120fcc1c701ae20bc427887503f2200c97394e108de20fc42c41f983f220bc18e831f10e2206c42981dd03be12f4a5a95d290eb092c43441f983f220ba436c84f10b120fe3a187710dae128c68887f7178601c41c583bf112d07e60fc883e90cb02ec974480399721eb4207880290c712cc3d64861a7a60faa42bc1c529e107e60f081df06220c4c0d2867b03f1213e069859b03f11e163c292a09093161420794ec908307840ef929c89bb070c23b84dc907b1b7c30b85f905f91cc60db84b30e61201e33c8671100e0c5241bc01f0d424aca418c6030c121a2a416c5390a36154a415c41512091eee34095ee8f4f17d42a54693a55e1eec7b643518d261e9c1a84823865228aa40fc6550e4f157c285c0390fd91416250849b0c5e13221f4c9dd152a364456343b997be0d3a1b5c69725bd0da69808180803f007c427436788da11ea00fc369109207241dc960106d22124282801f0a160d9c1b5838f0e4e128c20783e911310da61278368901b3e547cb83f51f310ee6282801f0a160e3cb0283b8900b3c54400c5a31e2d1fe6b038f408e4f007c28586d88dd74b8c26b46df8d42184236cc69911211416436825306d2213a1dcc4a3100904962f8812486db12c493e436986ce0da494283ba803f007c40641cfa76a11ea0bac6a3039e43aa00fc175003e0b8c124824f256a2124174850510fa2104430802f241a580c0d1881f10ca4f1c25c885682eb4a140ba83b884671a6ca6f4175909e11e400f82e30a160db40ba8233109221044318861241a580c40f8865271e3234251896d10e908ce1a486a32b7e08ca286c19b21d505d617185052b7e21245f681748a0b0ba441e4175803e213c23c87f910f2142c420880110c6218441e8831103e047c05c814b0962330c35c879f0db21b7c26b813b01ba05d227ec7270de1007e00f82e9107a007c17582e309fa20dca96826b03461f7a27ec01f05d60bfc375883688b3072c934401f85c656fc42486a321d6073c22c801f100202e441844598d4608ce875819b256a00ba00fc2e32b7e212411986a3170e007c4158877111a04741b6836b262a21d4285847f10c900be2fc82de804f1a4426c401f85c608cc42486a32b7e0db41b59315005e009c1b38505003e0da40868459050e43ac41684c303363d8479b8f45087e3dcc7b785190a6e54b41078edb00b6154c31387ab1d8a473415494fb03fd1166171836d06d211649da802f003e0434119836d06d64c542618bd088b31434171823309fa17a4017801f021a56fc01383670a0a0db4140820f1dae11641608efd1de91166286802f05c608cc27e85e9003e0434447882310f6173c1968f2a8467212435195bf0a161434017863121d606640cd831504664ad433186030bc61162416c4a5096220b2375d2b5108209ac3754a0d895e0e3a4b6c31f251d22ae6bf8078913b3a0444e8e96824b106c09248a7a3e251f244fcf5d087e3cc244ec43f1d4122464b694989117070c68d4885881e561a43cc33b067e21e23fcc1b7037e1fe2441ceb31dc20a4c7784881838e498a43fc325254d05460a892d090fb0da41b68863276a20f240ac4351e651c5e2db871690270844116450b902611bc90f88ab0a1a13f428585051029204e238952f1025205623b88148c431884349865a8e5f1cbc656482583521a2a3f0c2b102211bae17182da86bb148c2d7834b0e3a1f6462642db8bf20b6a119c36d06ce20948a8836b22860d7427e801f03e60a1c11982a92212422c2db871704564142119c367104a456c412836706d6450c1b4913f0466456437587e12c3a475a412c36b104a44641b5882506ba21f48bf92431e9921f64128233007a585429183750a462094b0a836d06d645ec2d6835d09fa1d3c3e18f4d248a435c14b85d690b73c4c15390748e2f03c418082690e2e4962412c8250a3e14648d0482584660ee404a803d06e61d4c36880b101ae4a12410c3f519b24854a5847e1a2b2195488446eb8a4614748ac44e182ba0c42119c35d0466490c70b423386ce3a0c755852306da08cc1ae84fd003e07cc75184e1050e175c68f87d689c316b42db8eab0552394a24cc1d300760254996441d83a614842ae93bf24310f1614d8f6c84bf097c506435d90b60d74017801f02223c8a1aec4e110b60d741e28499051e1074645874d245a1bac14d850d005e13f400f81130bd23db2375c02f003e) (ReplayFast.packedGroup 6 0x1224a7f538f81fa49c29bdce0f1c3a10fc70a537389924c7c1f553718bfe17ec288536b8ad61a2a9b4d1d10c2d4d6e302860b0d1504c60148130a6ab0a4c72753538c0e183c345533d8586313497c5339826e3c8a1cad1a71e4500060008394a65b4dec50f400d8a2e0032990d2f90cf208ca98cc63125f3178c977c69b0cc52c6e33c866f0c2520ae4158b1a8eef1ddc20b52e9826206d2971c53728c109ee13d8510a5bf014c29c9476841f22c410751e98a320fd48f48372a5a703dc01852d18a5250b295ad2b51c5a145471552b58a3614847565267a4ce50c2959c63724954abe76b849ca54f172c2ca52a581f604c20f2d41f03c94a8632c865723354a6e23a8d90a50b4fcc94246cd8e6a1b320bdc03b02f64a1601d94bc82f315740bc527da8625824363527b861208b2936cba90501498e0e981d503ae3dfc1158fe8892f125c925c56b07c5125624a8824a49319642be5241a036400c32c9018a463438c857865921cd480e7e98fcf0cb23ea28fcc8e708222a828e4c637093d0c3e1878228a2b718bc0b5508b812a13327b9c3f52b313d9e76b83d5014d3cce787828b1df53b260b080309b37478c26f4d699a3e039a4f4c9e91d71021eaf380869a572aa447395e728bd344623b82eb0d320c9c969450d84d61432687d28d07d533f6065824480d301a403281b4939700e44e54cdd8a2e472264cc02902212fe60208bf8888f326466e8f67088e3cca66ec43b087a3cf264cd5011ee5322e05081b498e717e46cd4c6f87be0f742b5849c8487090c9be4c6b8bee11e430c4c418c0204bc69b92f90062347c0b281b4987f14840f340679576129c55f40098012019a617c00926e130060048c00985b00248454831801220c2614c0092b511246004849095e300245784c21801235a2162c0090589307e0049368983700249b54171801205c260bc0092a092fa60048be8982b0024ad345b9801216e2608c0092b612fe600492029753002499e49a380124ec207ec00901f924d60048d10923f002491848b1801249ea457c00919151d9600491f88d17002434541b5801206d22e0c47113450f2649a847708ea2b0212ac00900ce0ea20d0c00f000a02c202bc5030b824c2c17040098012015a05ec4e70791015e0d080bd00ae0954458952917f11d662d192228b3356dc1ba41a18b320684a714599975254342cc41559976055233ac253123d1336965803b197506865d481a1184253742cc93d72a120114294838900ae19d400484cc899f109c1fa87650eb1133626684cf183e30a460a8c17183622bc6084c0b8de2478ca384c058b6e09a25cdc14d28b1262611c822c8ed300dc64e468388222a4a27ac471131106a62d683c6817b02f463581a90b3213d400486d301ee301233ed1e3105916665cd8c4100ae22c40d7c51b22b506a60d48009185906a66058255053630fa05ec769017a343c67e829b04aa31ba05ec76918d633740d78683017a07d416f91b9185e1da46358cdd0b7e0a1c34181af017a07d416f827f0cfa06a42cc4c6b98160a3c620c255187f00245fc4c0b8012302a3b4c2550ed230fc6358769817a0b8c61782e30d0606bc0fa82df0ed23104635c299052a34aa620c769187f326414b8c728ed30b8c8dc876918d60a246394c2f985e30fc14a8c408eb7114c5d5875b27d12efe4b282eb151d042e020810a90070c04401443388660f8a5d5c4530d5d1d7eaf1875e946b00ec9f249cb81ba4e124e3c5250526549249ec9c7144906860d084a31395132eadb8c8483430684265893d177d132e25284cb096212bc51c493d8342132c2598a348343128c0d081a9030d24ce49984af12792e865d084af094a2eaa445c11f111528a67648a2b094e28a25d0cba5094e2e82764c4a909662eaa513ca270962542a513ca29094a289a511c6690702005c27b83a8933f166c2678347133d271e9ed8a0e9387288c4a4831f1295201e18f8c908a1b0bd440388db05ba19bc28649b9a7223b2204bc475081e025a4dbc46f136e103c4e184712be2271a4dbc46f136e11c4af889b8a43f070c259939d273548562f285df0a2148266988c4ea38703dc1558110a38316bc28e86550abe17643e791ed0e2a34d2453c8a727e145fe9818284a2f71b1c9fd515ba67224e28a8cf69234e3cda2d3c6950b4d1f2605c8f6080d712b43e4406780d6019a89fc69525dd44260b4863b24d942960b4863b278a10bc18a508b9a22060a83aceb30305414606880309edb2b242078ab88bcf08942f385109ed7129c5534d4d8b7a357493b47c9829a4b446a687c89ec310540e392a49e9b092c6574f458c5e198a7a1c6ed2b5a355276dc6810ce6184a6a7c29503cd318e0e98c6297c70bac239811f17c60d3a2aac04927b1137e2ab84df0aa930062a0958e8f0b473460086a5045e525a3aec75d1a9d04963c28124803f007c9dc4ed9803e492231bc01f0c6d3b5e00f95f281db007c0764eb3803e4d52755c01f2af93a8e00f95969ca7007cace4e17803e56826cfc01f263135fe00f95b29acf007c9ad4bc9803e2f22623c01f188d317600f8c5c9a3f007c9e14d1b803e4eea2cac01f0b29344600f9372995b007c94d4c8b803e492a626c01f24112f7e00f91c097a3007c8e14031803e00c2288c01f0a2104f623b813c92db047c34c95ec805b00b400e81108d3b))) (q (q (ReplayFast.packedGroup 6 0x2acc20988e8acf32c242078b10acef072c95e526f85220a6c7c6413f827e070c93754c194c625744b68a58905b20b428d94c0a8b3297c2078a6696f32de45c0840f28b159d65c98b57171a2c044d683292a09535ea6b94170b2e21c2ab4c0612ad22daab39c65d2cb12dae6088b6aa3e347c44164fd7944e3f5ab38c2c3115d310662081e108ad59be461840f117d59b62038405275606740d59428acd718c411456699a420bf2b33c56d0ad24d6ab32cc1105f9598e588841512014f162058580a2ff0d149e24e939f9208c4749491d9dae127c053891c87bb0f7c1ee850922fd12ee25d8188a7634ec454e430986125154142528184424a02b30c5f91a35597e28084f90a12343ab2eca8115220c7c55a55938cb205ccac94b5996b22e5c4038b3eaa8f551c2a5933cacb7168c50540cf819e4be2959d3530f4e579c95956598cf219bc3085655acaa32ba88cd4c52bfa32ba73bd12f222639dc20b9118acaf4dcc1f85655abfa53fa9c8c3eb27220fc2539c96914e60ba4549565392c20c7c4b95651950a2a5418f8ac6831b146c0c6564f881e55baaf6c2c3010657b428855a5938626a26c5cd8b28565694765564d88ee2562b25c1df020650241118030946f281c51b831f142928ce519847512a159261c78914ac8f067c0c04fd7a2aa50ac7eb4a2f945e104446c4d45a28e50ac7e64abd9a8a2af420a8d44ac8b2f2420556439566105447454158cf219ec2a5489b807a226a940c2030a21476600d92808f231e448ec9414ac832bd4586896d130558fe14d942aa92b066c0c047598a2a1d62445c4751115470614891c08cb71a4432d413d838604f23a3c62b292917260e0874681db0b0c07640578b92015a9c2c0c301cd06ce02381b28feb06f43fa4ba78b7e2e9a3f4c4130fd149b62e3926ca60f12241f284f907c200a427d8430916307d445852bb836e4aea60ec039270912661b184988c6b057431a44f389e630723a3c5870e8d02660eb8098a57f058495f4c21868a308269bd307189d086628c821889ab0c8c26a46018c0234da6b3c1e11acd31761618c5c9a37495468d563d881234c278cc29b1e3109ee0b0827aac774dcc26485cb284e14426c5cd8b1e693c4678584371e21513ea278f0ea9c353841f556399a42561ab1bc2dd24aa2f7a9f4d3e903ba0b625dfcbbf14b558d62e48d5d0fe1367e92a8d9eac67089c288427b858609ec18b563181fe06d2b17cbd12c2a11b23f9c7f31569016602c896aac5b52f49a39236ac5725044e782eb13a958a61618d1eac47275c555832b151d55d63508612a83b5074b11556daada55d29d8d3b112e555b6ab6832b063a2a32abac9e52aea2752b13c271062158866128f229a2b199c7a284c084f7089413d8314968332bc62d928c927b24f4195831d16812d4eb108d1516a53246b098c90ac4b02841145623966628441928b62ac4350745a9561f93da2bcc1958b06ac3b097cab6561b97a2116c037561581fa2bc2b09c267145712bc2588a2aac2355cc0c4534d96d22d944d08a130d224d325becb7d135558262fb9358ac0b1954702560383760d5ab00cd31077557ce317868aabdf041c0848030abdb01843d355eb861a2fa2af1c1cb01cd574e98093c6ab9b534c01755c99b8650ac6f54219807a0862620c34518814f0e04984cca54b162c2c693c2858b068c95282c5057556fe01d8154ab6f0104ae455b38b161634ad8d2151db522c656f88b0883b0d8c20e55a98b52478461d5209a412115a5f1c1c117c5569e28b92de84e709cc13b82fcab430b0c0c3818900823aca9ded3bd13b956760d180a717bd566675982c4ab2f10bc349526d861a03fc14250fd862e058493683128c7718ec87e5591944e111ca94558f82ce059431e5587868a2f7c01881b501fe0b82abec1310369559e15d92bd050954be4b28aab14de2a8c08e9272938b4c040c149c19382129c4e246dd823a1b72a96cacb08ea25caa94cb5f24660e3aa92c76502194ba648f92e8aa1b12c425789e4a8bb1464a2e550b808a5712a84c5fd0a9524de2fe8936aa0b047c36e5485a90a2a42a80c4c307e153ee1a181b4a99f0b0c76c866284ab00249df82549f7b19dc34485a89473129451c4f7d8ce2533a212cfc31efa3ef428a81d50a720d8c21254ed807e352aa71c61327ae1862434c0c110d153861f1848f07e1028e0518ed707c5537e2938d2c8eef109c1fa877696fb11d45be4763871e2bd22c4ca91155a1624523441787ea52c43b18416a9bb1b64547549d814200c2a4cc96508ea2a92a4bd4e5152151de185935292b3270c4ac54738b722ea415d545f86722d7aa2cc6d916a52b6e56d933b16c9513e75f82991eb94fa69b882dc8e371c6c9f4542d8cf250b25edc96513ae2f6c5514141a6fe050436d87970fea2862a16c57126e1509e1f583f107a6130aa0fc5090a020ed4687431982c206d407d83188263008409853f3982a49c29edc3d10e0531ce3518c7280d301a410341838396060a9e2d3710d154efe9df83baa7871eec7dd921505f9247648e8030a77f0f0423c93c0846717e417b8232a7771a6c60853b9a77222da3f9c9d90fe62a029dcc2e911c14ec61748a7a96d722c41064105820a00c22e0c5c112d611d45b54937873a152a2e0c4770b8124ce49984a5094e24da45ec1c311794e7676c8edaa723) (ReplayFast.packedGroup 6 0x94c17181b5025e27a4038945929810556124816b00fe0394071822d01020b0c5888031014206d417b82c508f2531c228874718ba0294203808f050e084412980d705c64f3c2c4816d186e16ac41588230fe610940aa951b099a3a4c7548e8b2d4a38da415c82b1f5239cc2669124905710940aa84cd1cf639c471896a51cdd208e41192631056055429084cd1d223a7475083630aba321cb05482b9efe3f447ea8fbf1f8e3f4c29c85150caa51fa411c42503a6055429084cd104638e47468eaf1d2a0d8429f865528f5208e2d18d3282ab05547478e3b1d5a47c43574155807608c40aa85252349109641584251f0238ac4118fc2884b168c28a84250a6e15343d587b30f5e1d54367922d0d5e02cc65e8e3290573f147c18e2d10474e2c357474781ca038c116808100fe05ac3a347f3a31a3f342668e988e8f0b0c5888031014206d417b82c508f2531cb25951e8e670fc47b384c28e3f0e3cb27446386562d221dcd4b7115d0e562d18bb882d705ac23183b3072a018c94b91d92b960b0ca8582e303120ee41ce8397045a0844af09667242a21d417e845729fa08742c446d396be2e941948b0a8773182c1dc8257045a4f04110821d26b616e43698c19081248cc55696aa877333342d4439580c6118c94b91d92b960b0c0b5860b0c0a0ecca8582e307721c7c17e9309045a08e4110821d047a53f49ad85b908ae0b840d186d30e661d1c76c865d073231bc1ca47338422590c3f946d387e21b4cb39863c8e3f018ca8583b302d6118c94b83b923b20b0c30582e300e20a1c51d85e30bbe20dc2ca935b045a088410e863d0a220e741cc945b0da628cc43246d387d635dc1f843b98586182c2e682e304ae08b438885a923c20844b338c01299e4a946669215240a48249c882590982297414f871f0e42487439f83b915b24cec5ae44c190462bd44f7832b1625118e0b583b300c6038c072808108c60bf4260812f240a21dc0da80fd1dae5a0a260c06302d6038c07284c10a1f020407687650da5130612484c08a0b2c5c513915082832dcc5bb8141134d1306698846301c603945fc82fd010205ac1d9950b00c60b8c161822d2d46527401480a501420fac260945b072b126c5138b0d13fe54a41ca91a718491306260945b0a09118e0b582c308c60e7490a96670459118e040816b0562018c07280ed054a177c2f1950b14760a1c07183b3271e0924161822d2cce14441cc85072caa0fac91995730a0a3f5a0b5c3b329a2596423182fd0bf224c412b816b2652143c09792050fe21ccc170450f8766534449882572cb205ac9948063252e1eec23182fd277617e4171850f0e675784116450f84ae47641d9950b00e2525417082832b2e140c41592c308120f0c0c484a31182143c1e496aa8a1f128c28784b92a51143e20a8bc1177a2dbc3998b4a82d70ecc231893103a2018ca688257252e4764ae587bb2cb20bf49dd950b0a5e0b8c11682390476088410e8d370a1e0b3c1419597036a140c0b583ad25e62c5a287d50b0a5e0ecc12b822d0472088469b89e90766542c038850f07e24dcc349882a961304440764931849234c4072846305fa0ecc03180811882038c3dd94d12a160b8c03882c3045a5a8ca4e8029014a0fac438893113d259e4b20493181020442231c06305ee118c94b8b08918324c446084752c912c261d994d100c6020c019825723b20a1ca85822d05760874a0482850d2616ac584942b27ca3cf2584cebb23ce3b2a231c0e501c6542c1d9965925f2020417b87bb0a5e534403182e3058608b45888031044e02940508e5307d621c497481b5073a118c28885cb054603b4349826784ce2c22588c76501f60aea584d53528bd27a675a89e88a1f0e2c4808af51622598c2879641072e2c22411c82316c60cb45084823864e208a586c983161a11d43b14a33aab2555478d84371e411b76080955109521b7423a8bb693ff0f248aa4991965a2644597929b164d25464ff8a33142a1b744a84927a0f60d2c883486590ca2e64493841317455ab670781731e6d35de1ea83cd1aed4f062cd93c0a93b0b3c07d949d03695aae8a385611f995aa6ad483ea879f0e641e78510a92b068ca4a56a79e9a08b2550caa91542103ca6e56a58b461ddab37ced7094133b6b37841519d95a8e2fc9586ad43181cac382fcad3f503407d82b8a69b18dc24e4b1784ce54a24c3cd39081e29ca4b6c40f269920ae58b882b15f225b44c3569dacce08a2989c5f905c20bdc98992e4ad371a1433b8610a85b1794aec41f783ee34c295cc68128592ed614192b917d124fe49f841117695a662af924cac6300c407dc0fb2c61117e231845f076d5a5e27c8228ad2b1a1433b861892bf257c1728962ad272b1c23b8972a96f080c3d34c678a3652da50dcc670a12286a6c4c4952c292e364d68b8d08ea59d2538c9671b1229c2a7dc0ff01f653ec13f56918ace0f82432c92717462d7c5cc869710c9227e44f8f52ad1f00bc140568d8d36184ab45c9a1081e269ab44d30b09ee140c458865d0bd15a1e264842f093957ce972852b0c2d4dae34f95f28acf159c9b55393ab2e4e4ab42c8df082a299ab41d2652be15a06562841511d959fe9258c3b182159f65e495e6acf70e3c57c456b8ace15ac9a94489891210b2933c55f24cd35de1db8d77258612346004aad955a)) (q (ReplayFast.packedGroup 6 0x5ac457941908010fa6067808b01c60394124812705fa08841f583f1061204bc0da848f09850c26067847a80d701acb3a422187d659dc657822c824f049c17b80cf2aba0884adb83e9019e0bdc09382212b6e0a1c184936f0992362c5bd4309819e022c09382f7044256dc1298d292aae0b8c18489252a160fc41f596570946130c1e689318d26208e5c88b5710462e12492c5f7298e46d40229656861356dc045824901ca038caae8d2906124ba224bd42729c10c26184822c8443022c143824901ca55746949557045a125c020893502fa00c40d1815d00c601f465783ed26de48cc110449783020c2618482ba86cf53bc5a94127819e55741b3812707d30fa415d43678c0e183c045824901ca038caae8d292aae010449a8c532b6e08b40ae815f26fa58bc23d4127819e049c30782f701160924072955d1a520d9c23782e329090d9eb3b955b06cd049e30782f7019e022c072955d024e542c62983eb07e233d49a9848d09860d9ea399566824f181c067808b0492039407182532aba34a4aab8127008a0e1c01884f709f213ec02f891f06ce167449293532b6e125c0be83ec86cf101c1e6843106cd249617b859d26a649b415d41278c0e033c045824905ee4f3c07280e32aba34a4aab82e314760fac1f892b3024e48ec0be8934824f022c1f883eb124a0f3423d84c3024e0aea492c08b08de094c55048cd871e2d5a460cb5512aa0cac55547f38c1e57ac9a9461facee4c0c261450fa976111c5bd4425924a5604583406b960a2c1c5798b0313da106c035416b8bf204bc9da81b52c6a3624aa682e0824f33e4b3b81a3281211b2067c127019e05ac12982c30c1a181430583b7008a14a404185a9106e4a942df8d2086a344bc3f9912c824f049c040807f01ca038c067816b05c6183430283b70a52230411681df2cce143c1a882fd17f2141ca4e8425036a2f7c05282232bb20f241f684a315fa035c7aa88cd184a27dc1c78af686a308440ef860d076e14a407180d70b9a0b8c14382b10bc6177c152942d242a5914b2a83ed0a62128c26195fd12620d4478f937f141656d419c87932ade487499d8adb08ee25da1a8c4631e5224fc28a85a30a9a1ebc916857b0afa554c30f8350927f446c73d908b1f5d118e50582c5081e10a4231964c9263035c498956d223d24c638f88cd9cee44bc2d1912c8e3f1c7c50548c18492049a3f9c5a3223d049e067816b024e095a1e2cb4316c20c7c5d641278c1a18141db80450a52020c09385df0b7e59a2093c08300c2476406582c30b2a4d6c122856d2bd9033e0b58127019e0bf428383c50d4220f41da8d2511811b4e22386d30fe5230616185a926124764ae58cad045a4df413b8c472bfa10b2432c3eb10c90f16460816b024e095c9d580cf05fa141c17180710aee0f247618abd078a5302460c0cf024e0ed4307816b04ae4eac17e95cb11820f74b3f822d07e208f42468c109183033c0938577076a183c8ec8257045a0fac10e823d14ba2fa44f4463385363d721e2c3c5223d171e8ec893e819f033c09395cb058605ac23c85f7298e46d403e804508bd10a6a078a3687bf16a48f0933484433514110942b1f923f6c7e087e11c5108867db91431d0608548ac40cf8442033c09395cb05764a0c498824b0d420b0c2d4822d0a5e162c65692db045108860b5812704ae4eac11082f705c601c4556923314e22aca1eec3df09f215acaec40cf85ee049c8ec80cf085224c40b5812705ee08841518429085e0f742238aae87bb4764ae594bb099212fc0c0819d241e171c2c083dc8b8f52e498a8633050910a6093825704420bdc8ec8429008a0ed43dd8083019647d403084fb048a08741424429885e05ac09382210852095c9d582a305c601c422388648853095c9d582f723b2572ca5d84bf085e312c14285090b8e0f7c2504221824e476411083e9118255e21f4c2f7019d0886093816b04420a8c21483e9008a0ed404187bb00c2017420594d104ae0624122821d157a55b41e4911e87d308841518429085e111c0b5818905c60edc23783e888530884151812702d610a41da83e512621eec2028abd07923d52214c22105460a1c093816b05c610a41db860f2b960b0c12585a90a5e162c41b8273268510a61db846f2b96095c9d58429045a21d4297941e8853128c03884c3189610a475c942b1e3510a643e838f2ade10a4466493f808a0ed404180cb0f760184122422192da088449883f084430aec4b6828704420ed41f84221824e05ac12b93ab252e017494c82c313420de43dd82450f4e088428885ab127e0f2455e911e927f4a641e489a7136619644db893f1f9a3a6480b803b2a4d24fe2d1893e936f546c7ec8ea92346501c96549b3957a46224d3cabd231926860b583b692db049c4604931876a5342460c2bb250620ae020817f02fa30ba411c40f06711fce5cf89b32a0a2d7a249c0fd09264ba20a0c38f12da05023a3c40f0e8e11dc4df894f25fe26ea3a3cb47261a2ec2283c479189d0b16162840f2aa50b165b284771341025e5dc8097136d055623c807c824f020403f80e501c60b0c116815505fa17e4a4e8425036a2f7c052815505fa020416180e501c601fc11685f9293a10940da812716120b12212c1a305c208e4283930a858b01fc11680e301ca0204161815505fa52745fc816b080e) (q (ReplayFast.packedGroup 6 0x8ac496804303b601fc09f965902021dec76b8f67006203f424e83e5094104060fd813f2a1601ac02b892d21ee0bdc11580430542039403f852d248a03b428782e30ef64dfc07187bb08165964189825300e2130c1f683c304ce17dc235811702163c94080813902ce554209cc34f0e7e1b6c09c410b824e059c0858163058a1622133c4c300e2099c184816712a21b744c84309a256448489a83952265099e09381670216058c2e04167896212bc51c4163a6fe21f41ab87430e72282c0858747067104fe0fd807f01ca01ac12480e300ae08ac496804303b60b8c0b185f905ee4b94a5084f7076e2ebc62096a3075a00a40b383d107b24ddc09f4221a99a2d8a0b5c31b06522d1209fc0ed027d058e0fd807f01ca01ac071825300ae08ac496804303b60b8c17e82a1055a03b40b196590a1e0c4c0b58ed7036a088448e84c9093a117c249422180ae0bf415681fb01c6058c072806b125a01fc0ed804305c6094c150850f04565964189816b1dae06d47b38bd1079205020b5c0ed2a021314513813f1eae0e5c13391d308c650720b1c06b076d04fe58b8c170d25042e505810b0e3e0e3c6bc8195273255ba085c0710e3e0882035c0570a76181c30780572bbe11bc0fd824901ca038c115892d0086076c171807102c60bf40b594a1027e34a4aae95c317be58e448f93130fe64c0c4d193972cea5574085806b060e3cac2e789b116b62f8c5ca430786122d6c1968a0e80d701c4035413f80ae058c97284fb03f60924a5080e301ca0bf430795df02d611bc496804303b60b8c038807f2d424e3c014811101da04fc68a95730da5059e014804303b65674a1a9312827f015c02181fb01ca01fc0b180e303b60924a5096a10052044407692e509f60bf430795df02d64e3c237825304560b8c038873307d60fc47b3939727760f0c251861d0c6204fc12982e31e3e0e3c7938f211e52168c5ba413fa6fe27dc34a838f09b21e4c09f878912960c1c4d2416382c62a7c0fd805702c634a412482f7279e181caef81f12a8e0ab4150846f0456076c17183eb07e24acc251867b0626059c0678f1e82cf094c5ac80cf1e4e168c794416380ae07ec12482f7279e010c30395df03e2551c15682a108de0394071892d03b60b8c03f847901da0504ab98b17088e03f4216803102ce4ba20a0c0570086039407680e304a608ac0ed82e30e660fac1f880310946187c98f84c302c60f3408b814100e23c7c110c38f10fa4c8cad2414185c601c40a041fb80ae022c115892d03f60ed42e394d104ad07ee02b80430106018c0fd83b7011507ee02b80430106017402f80632516476404595cb045624b417180710c1e181c23c81fb05fa4b9408893131a4213e4981842f04420f8420383dd0e224a4c9d784bf2b210f7611582e304ae21941228447272e12fa110c3eb2d520f8c9d5825683f7022c23c86070c1e11bc02b804301060174031928b23b2572c115892d03b60b8c15082ad03e207ec1108711252620dc1ef85cb085a2abc548838f09464c14515422185c6095c11793ab048a0f7433d85950626198c2e58aad085a48fc78f847d283a05b47988221007a0dcc3a986d127f602d404a905684433a443c88e4483f74764ae583eb07e212240fd8257188e1f320fdd3ab048a0fa4953405780ae0d1417e8287035a1f8462f860d0562178c0fd89770442542c03e83c88443069c67c8253035a0d0c0578d3b044248cca158a9f235a320c2318c708443035c1a3822110291f8602b893f045a5a6c02b834505fa0d0c1a387e1008a24923f0ccb3050e02bc4b68a9f28560ecc6418c7919261f8463e496d95be25b45fb49778d1219dc1a3946692db00fca938c22927f015c1a186770d0a0d1c1168cb307d601143088925876a34a4b4b91da902b02bca158bf7113631923e6c37f04ad162623b895913861f344d443b98bf20ee2287c5e32cb24be2282d1a7102a4542214cf351ebe10ec7b44401a3d63dca1dcc59507710fa61f883eb091a492a110c3f107d632bcb2a83cd2cee130a093c429146e520c5b840cf95562a3c18f8a7e80af033c04580e501c65574694955700ae1814093822100820ac420f963905f90c2619483271449088602b80cf27de033caae808b01c6039402b81270c1a182c30282491a52088417e83092d3a08b2184c08b04924824b3b95fd06120fc49198a271ed10c26b4482e1034649dc2614221819e557404580e301ca015c093860d049234a4aab82e30bc6177c11682112cce5a7490a96772bfa130c21883f10a0a57dc2c44127854a2e9ca7e82cf24f606d202bc0cf0116092407280e32aba34a4aab812705fa17e402b804117f2107c5ef89a32c720a0ca2a822c80af033c04582491a52015c34d822d0cc615b4b354057824e0bf4067808b04920394071830904424814097860100ae35740da4221819e0c2409382fd0bf20fa411082e3080248cc58b939314b91006067808b024e0bf42fc83e904425842184c0cf024e0bf42fc83e90442022c12480e501c6183c184812f02d606d422d850e87d3022c07280e32aba34a4aab8045070e00c41fb963909f6247c93d82828443049c17e85f9019e022c124822107d22ebc17180712cae48143498b8c87d3033c04583eb07e2049c17e85f9049203940718d292aae183c69283e9096e59fc23d95f7025e) (ReplayFast.packedGroup 6 0x2ede34d94ce8c7705a431d4bad82ce53522cdc59b07370e6c5c84b0d880e47cc7c5439b87360332517c1a303562c32468ca2f082a23445174717a066434c85790df0e2e41ca0f2c03b03c92bb65768f568f2303cc23642dd8f220b7213fc1371b6903fe140827f01fe49aa4bfc97f16152e9e28185fb25452bd65898af5063e2ba2203cba7080e3ae414b8eca974f3c2478c8eb6824700f40914309861252fc14b82991f51119e1db83c100c64a5a184d4bf06123e62203c29505323caa13dc28104f609fa1cec39d08cd056e91492b70489029e0ad80a687571c0c2038597075503462048d3101a12dd65e4870295f73afc01d8e1295db2dd478f49f395da27cc57d4ba5ac0e46625d1cdfb1f964594b039182973f12bc3c04b99803652ac28194ae972f505428840cd819a102a5caced713652e4601880cd27b52d2e5a5891a971b16bc1498b8497173ea40b98e26970b501c0f34b81983606025bed53727792d765ae818896f332bcb364b7582e6384a5b9ce1717112dc678f828f1df52dbea8693bc96a72d4c78f4b6d821256625b0c2a32bf92d7e0c392692c492d7608880f5030d2d6ea158e2096b32c7c22f4b3795ce2bcc18e89ec93a70c6c4e9440595f22cdc1908a1481a3101c20280d12a552d4e77d82911eb92d36588811117be03dc170430d859e0b4418688250369266e909831b0652266a5a5c40f082a244a5a4cb97081e2e2a5a3d1231bda3ea4b0391109667239c20a8aa88b3b167434540cd819a4142508caf514220c845994a038636280a5a2d1a917010e46319839105a52d0e339854a91a3103c4684b2f87425422524c5870b0a2922596c24f05f92c9e23b898285a727fc9f6423f868a08fc1698b1f82fe05f40da4b1788ae1fc49024b11803232622cec8b10b392c360538bd09613024c60e4b038a4a501c90c4af78e12082c8bf4adb8a72354a186c1b5061a021a56ccbdf05c12a86317951294eb305493c4a71864a295a537cb1d094e2c6251cd58516e20c6c5a649e9811a27a251bc4a5095e2c7a4bfc4a5161d25f64be898d063e25fa2e2d30326360c4c18885c51ab9277ea1989de93c318c461447f1a6364c0c3f849df841201a493688b0824b27444ef89e1024a274a519d2d700ad28ae01e8e2693ff49bca0d49f7a9f60a0217ac2f500ad18ce78f86331d7d270e052830b04511d1e3a3857a937f0824458863103ea2b7c104820700d222c4010802322b526ee144829518d126de52b89cf063a29624d9c63709411b4e36982b8935350ec55749a7a9d601ea4d2c3112ad9268e5488ab513b22abc19592aa934332a45494991989a198a4bbd311152d13fe27f8bea92db12c41c7495f813a322a4acc55d25f5254607b8be8927f28545b684ad16e113fe27f8bd28da710bca99449188ba124230fc93f0d4221f4017819b21d6068c6aa83450c3e1b4c5df493f8c3e21f412885888e6731b41478cda8c3f187c1288732927b0dfc161858b0b1a4e72498c6a1058617742f08cad0b5124961cc83a108f524766af91030cae43ea464c8f511ca0c7c471487d858656cc1bf4865a772239240ac45b26f1201e9fc87bc89ff157c27f47f591ca23d440388e28ebb1d7459547f39192532c4674307860e587a3f0c8e5118a0cac47a409f813e0f823e6d2230e8f48bc1b947338f9a351c129859f0e661d1c47447cd84a6167c3998747071e23923c8c1ab2b391d1e3c8874701ba376c6ab8dc88e8f368c72e80390e8e38ba3c8cde501ba399a3a3c5391cce518472e4733a1ca42f47fb8d571cc51c7e33c854a8dbb00e46a546d38b520eec0048ccc8d2742f4a158f988c3f11bc244461d849634c2303c4d7238e037c9b080b91491176eb29896289ff148427f921888573054215428d8bb60a641468dbe8bb7375c1458dc68bab089428845cb856e50fc15e45c780da367a2c4c2c527c115e6ac990b08a7715e47d944fda18215847cd44e3938625644d4831d13350bce17984fd2431131629b876888cb11949c743a5ab5a0e9224bca1d18e907ee0fd9072892729d454a82e514c112267dd837e88d74c3c3fa43a7a6e20b7a1d2cd55074a0e9c2a282de88c7166c069824488bf005cae8443383360d6a216c5190a3e43fa1efc1f7077d0f7607d8284870f0dec02643678bb6138c2ea434fac7a4ada184c29b215d0b16a20895e84cf12bc4b541fba1d20a4c7cc419f979221c20b1c7091a7a01f2085c10b14b505060cb82071a62082409695aa827f161c96e413992ca11dc551410b92ca0b9c537408781f60a0a035c281031604a202bc057125a01acb4d805700d60d1417e867f25f2067c5f881a703020b8c043846f06862a44a0e8c90820324f4547408780ae577c0358689068a0d1c3e693d10f4e0bf40f882a10cfe4be40cf8bf1034e0604342892d03b6021c03f95892c760fc2043c06b068a0d1c34487cd08de015c17e82a10cfe4be45f895c308f20ed40a0406b80ae0404ae1806300d6017c03e81fb01ca247c02183f72aba34a4129822b125a0b8c3dd808702164c0c0af931305fa07c4287813916fa0d9a09cc15f070e125a085c057008607ec08095c300c601ac49687bb010e017c03e80e5123e5574694825305c6042c5be8b78821724b4085852d070d042e17183f129c20fac25184f908664914498410183f6039403580e300ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6241f88b110b9632341f090d521a610ec31945cb883216f42e593eb2789172e77b93e321a911062f9812b014218fc30990f5218243cc28f96091cca172c0c4935108824384319c51f0b4635b2309c61326964d62309c4bd26b217dc91945f38ce25a322e5c63f02da158c86b8bcd13ee40d22b1c09519824d1c99943a596224a52095c12b264257a42c4412ba6420b0c34d85f90c26178409586310c5a197462683a5040606249218e70874b46dc017412b8d3617e430985dd0bc234149b683452642028416186650d1612f4656859517920f6c1d2944b025634249a7856301de53f4011952a8ac70b5c16182dd045a011ca4a412b868a00bc0d1819b035604ac5c093be874b11e42b18815074908eea4a846881db072c040807f01d9028611d80a10a520b0c6ae8189292a069c3bd91f50cbe19741168019003617cc2e58633044a4e9428888b10bc61834b474633834e062432f822d0be6197416188310b2a4df22e5c0a10476069c0c4865f1aba1dec116852923ea00641618b892bf22f342e584bb0036499402280170cba52541df8c012be20eb22f9c5bf0b724e9411e937c8b9714a4381840917924df42df93a48477028429482c32592012425e94b523b64d2c83691b723864e941f6823b045a15bc6578239070a0ebc2e594ff0be60f3a2e5c5290092476c96484bd191a57fca529350870b102c2a594ff2bfe4a3211dd2430143199cade80a1259e13e4024877b045a523c34e8385035606c485f93a501ee34f411d442b8cce2c7c8d98638870b199c050804902fe0e141a087652b3604421c2d48f0cce56f43bd822d179a1c0c34e80a1259e13ec024817d02fe19c421585cb01ce0e145d745cb8586520412b8765036a4e8410f811117be172a215c17f09460b8c02b80e7155a54f2050c6672b7a1dec1168bcd0ce2523c5c480a10856101c381869d0c662ab402b83688857523c33895bd0ef608b40508b890cce2f34381869d08562ab4b3c836900ae0af2050c69f039a091c05081808857523c5c486672b7a1dec1168bcd0e06069c33888a108562e5c51183af175d10ae34d8baf08562bc423c801b0cd12e5eade877b172e19c431f8baf070a2e8a5cbcc8b172e14848cb4ba397463afc6da803724321bd43e19349174a45b2338c6712c1d08ee11d8e769cff52044154e77a17e44c412b41a7834e591a0c2c55f030939c60c4822d162208a229dc5210a750e961d293b49cdf00eca108cc693ef27dc40d4e3ba7f627de9a39490861b0c344fb492b89f613dc4954e3980864cc20d4c36503510e06aec8380829b053494f413d823a0b9c09e4e37a85639748638215217538ce171953f032e48ca718d53f18ea3886548896705d6297270bc55f043537ee0918e7e9b93048c7354dc7858648526dfc24f00ad362e0e1813b0db61e5c26c80270d2a2b42397c72f19512e162928b849b13301c6368d0b1966422c6804b0d850e2c326bbcfa11c3e3e8c7c98f971f2200f42ae96170161175e29281e70dea1f0c2eb93e70b5a4262571c2e905d62b8a6afd2852ac5110622090c321da10dc87844f1806e13c26aec4bd0311351e6a3901322dd3186a3b828492ef25dc53642d5871e2a6a107c68b05aa083a5a8c1cb030e041c0848d3c95e73c8c9db8f6893c31a6ca4789e125dd28865108c61143d27b64f68af316a22c121b4c1cb06d1355e2a091d49aa7168c96f4adda3422b747544d478a6e14fc80f44e589da13942bf41ff8a7207fa6a2d48f0e3d02de05b85529a7b58a458f4d3789863d9c2644d219e223c4a5dec52125ee558a5d8cfd90b463f6a59bc61726b217a256ecadd1fb12cc6183927714052b76845917c94072cdc5988327140514be161852f132126e613892be904b439c73184cd1f3115b61608a6a861f18c497740a1814220942b6830e8ac7158c90d493f93723de2434cbad095212c456e8bbd176224fc2c3886899b74e0c66d4d1b8a525792687cf9f1cce43fc84590da919b4cb44664cdba58a561a666c263193332648af851d22b9326628a851722c12cc65988a0e99233ccc75f4b098a3e2c22645cb971fba14747ef4b978a36145c28a8fe09007157c40146398cfe198a18ac2c3062a18e45cb4b7196e23afa320c5a10c8122f60e488bc96cf20ac96342218a8a0eb20b5c16b04411c7e331871f1321181e0e3860696972d2c20a8b66917b071c45e4c798b5e41f2637c8df0822297a632c411157d115e340845705c204ac6664683871e1a0a62fd04f0696408a627ca2f00f92d0e3388b42840b081468d4c47a36e11a2082ceb3020924de18894a71d9105060a08936988308a4b12809d2af91e4608893d90f212c4e58584af16252e565ca84c298534274890828f1f9d048e0918cd8893f19ec24f4c2588ee250260dcaed13b126ce4d984c2982f0e64b224c15877634c430f4a5794ae29a418f8a58942f285c1908b3889c7138c23b812694df146ca224a37946e29ba5fcc0492a612dce8b38dff1f9e581c8c848418a1221024ddc2c316e51cce4dd873281eb03d4afa450588de1412436c15f10d917f617b9660873b17f41ce4b2f8b2e2cba4e1c56f13852fc61a0936a97c7078496942558d1209523c2c1d50f09084e33582128217042ca974bd1802e586a5e0c32d243d007e0ef801e9083140468745e79082179a401c28f1005) (ReplayFast.packedGroup 6 0x28a413c8f2284df0b8c051925b1f761624040807f01ca038c0b893bb049217e4137861684f3094c2e0952d06aa1eb439e8f6d0faa11d4310896e84df00c4088826f04464af469b40a381ca0924040807f05c6038c12983b3076a028c2c483450bf205c40188265074a09e434d968d0bba4f542f0865d2c8a08b4ab48223176a0b6a13ccd371b021322137cbf329fa4a8a132c3f11c4106161378ba681470b8c9908479076a0ecc237808100fe0394071818501da028c2ef82bd05725a7c115826f085e00c402c8d37088d028e17193210492028c0f8822b2c8a268c118c25307e234dc26185fd260629cc69c956d081e3c7a051c2e3264208b451d82b52c8a268c42083eb1386028c00f418585c64c8423780e50492038c0c292fd021a48ec2fe8765040e50343d385df0bca490c288822d1082268a0c2c2e326420a1c23780e501c601c412980d702da568408384a30062023c0c285df0bca490c1559645045a3ee4a5380a507d654fc077811704ca09e4118953b1f6909e65748e6c84cb50ac0918e231c5638b471387db1c4906160838031011e0394ad0816d05c60a1c12480e301ae2c6c76d940d2a9634f45b682bf0bf22dac15b8ba7254608ac93c8531124e2e5c131812304ca3a9c13c83e1030a3922132c1a91c8e0d7471e41a986e21c541328e571ca206a472a43718e921edc1b8843f2d323a925cbcb970d8e1edc0598e851d0e5a647204b978e2a317c5cb82790696454a5cbc71504ca422484781a92119249e5cb910f220e3264886907b207a249c1b285ad0abe0764a464b9784c637ec0568e7506ba39325b5c1b304de0b5c1168a3b0f4e58ca574c2531b16176a508c2b7057a54c416b8d3d2b41281634d8d1493df28445748a05063627ba574c31d064e2ba2511c62d26851b1692d8fbb16d5190e96586f70d9e1bbc8fb803b0aba02541e592fb016a11f432140b7816e373c6df80b71b9e415c5118f8720ba416c2d1851520621b145cb950b20a640fc29b854d0f5e48b42be86551dd20acc82f4b97a0ae417482d85a304a60fac55946c5a1ee093c1f58e20816f288c7c380d70d8a3f9c0298b9721ee412c01c905b0a72146405b4b978d8a3f9c5118f871dd20ab481882a7204a0acc82f800d20b51ed636180768d8b415c82e8e432bba414c02a80d72b721b143da8cc520b5288e5118dcf172e3f9c5d18055006e035c03b86c50f6a416c28d947c974757748294b97972e288e82d8a232936412a5cbcdcf20b600dc02980d70a72146c05b4a23a0b6415ca8590531c86339482e48b18a4a00dca2842f585ea49fa10bc2791f1e085c01d8e58842f09e47c790a7042e3fb429c851b0c96428c85385a3215114ee06e94de842f429c13c8f8f172e375c01b8a23047240a4117824b048e24e437790a923da157c10b908511622a6c18f853a972f288c1248061010601047834a23a14e288c45890a89447429c13c8f8f0a3634c472c90951816331a4fbc51b181624e240ac5f92d191c9e17b80ee83d31b3c0f442799cb209e487b9091007a1c9c6eb90a925ca144c8428a2306e51d1e07481128e4f08ac13c8747205200d440a94310da21d4c64290a684f327dc6eb82791cb2428c39386cb81ba493ca7595b884f327dc6eb8e5921521b2c027805500a642547f687091a6208bc851925f2052076c0f881ef043e09e49404b819a26002c60e49f793ee42a472c8b8101ae429c85180e319ee03943b28043045640a43ac87bf0d9e04340b680b29703429c85480430106018c84a822b2052157ca3790a294471d342e5872693ef1b2c15c48b18b46428a450cf7d2ae9206e06e8d52902b03748514747a1ee4242393c22b20511c2e28f87468d9742a485385150d96424411590291cb2157c01e84ef21451b2e87b82ad1e0d18e6ab196190de2139ca2445cb8126472c36585ca8c27024c3d587b30f5e47b436785cba45a4fd405a83252921156e2ad832d065629622adc9cf0652275225dd3f706021c2c39a8334888300f470e43e19d6250e48354219814204ac1f090c71cd200f487f932102da086422087530da21be440d93332076025411590dd1f422f3449c81890aee379a220c12b01420f84863842d06e5086686390ff01ae08621f0c3e10256028486285150be64c8431f816d08823974116902d27aa156c71d444182560f840508e5d218a145431f84bb0de648b4220857c8ab700d46ed44bb814208ac6638f928883168c85e43e1825610b422085f3014218fc0b683e11cce00f42b190db1c7640e45e69511031243e425d87490ea61d343aa86d1245a02d4059857f0016139c2ad85cb07e253122e5c46f191a3414aff93eb0d1a332c1c990ce8977341c1bb843b21de4f8c317883087c304ac21685f3264218fc2e5822d27aa0f846d187271c7d0f8631f803d0fda05b42ac95430246023c92184bb1aba0f822e5c12b085a1104050863f02da184c2bf87b70f7e1d548fb8751190a172c1e185631b460fac73184ef23d2477472f83f3076630cc34e94ee8b9711042f9812b085a028431f8815179a15bc052951120da06241f885cb191a0f82309c12b085a11042f99321014218fc2ac855d0c2620545e6951120da06241f88b110c72172c64648159cc2434c2d192ed19b118e61f883e121b1184e2ae8559088217cc0959321014218fc251951120da)) (q (ReplayFast.packedGroup 6 0x1d94767415981ae056468390391f3e43cc0ef81ad050e307c78a41ad9a0e1334965808f0dde00c43aa80fd175643ba0accce518da3e140ac81df014a00c43b28eb6831f3fdc87290cb0a2a016c0d68f9904ca00ec0c78adb2ac6025499f878c835b43dc1158287215e40cc180855f24ce501478785af248643a20d4c0d71cc6397c73385150b4638bc60387771cc208849118e3f03be029401887651c1503ee043801f01f6399c7318e691c5e39742d194ed1c3e06a49218e0a8353007c04380fb015a392c7318e5d1cce39a42d18e2f29da387c1af853903b2146473585af02e208ac71f41718abe489c9114141a5823e7a07dc01f015a021c03f808102e2039407180fb03be05040478031012a06a43b2800304563adc2168cb6835332cc6804171810e02b400f80fb218a3fc411581671f25050606b81ad218e43147f881a90a2a14e40a080b128921b220a0c03b04563e4a07dc0d701f606b485e90c720de40b486287590f6e47b49fb90aa81f7000c049903320723f8c816903b0a3214e42698372815b021c00f80e501c601fc04080d703c205041d9950b015a089c0b8808f006203ec6038093197d05c60b881a9035a399c73185a31cd106a685e90c7032f168c862417182e21e3c0d482791fee439487090bd032e43a213cc1ad218e40b48628ff1193209be3ac82218a7222920d6c42d270d06a67338e2f1cca397473581978a721114a2e41719f7205c47338e2f1cba53b470f4171a70e05c2056c1412a160ecc043801f01ca038c03f808101ae06a411080ad0d0a06b4a058468815b35540f080fb0062023ca1a8197050a09f451785bf050e08ac0564221803e05041d9950b04420fac9194221a1c2399487990f521ae430428c855d007a13ba0d4c14107663eec4384197832e355411082de832f0f74a0485030b8611a41d641418282021c00f80e501c601fc04080d70352065c73141a981c6039411381a921ca3ff486790ff21b608ac213875f1f3d06a607180e5044e035c0d490d121ce3ffc86e822b084e47c40ac41a981c6039411380d70352434c04a822b04cb3e64118c03b1976558a0d4c0e301ca089c06b822b0351089e0f08cb3014a58c20d4c51502b200ecab18ce50efa43220cbc1e11cce397c6038e691c5e168c07d8777006202947304171a18a3e4ca7a902c82cf146c01d8fb30cfa1bc20a0c087003e039407180d7045a05040b390391ffa433c87f90b503ae0d8429f855f0f1e440407686550a3a1edc35b87550b5a1abc8778451085d059e00f822d01ae038c07280870282059c72f8e3f114639a20b3c01f045a038c072808102ce32fc07d81711dc5059e00f822d01ae038c0728087028202040b38d0b01f63c5c0b8c2a70221059e28a85a30eb21edc3dc91ed23c64fd417f81b30a9e3b3a0a0d0e71fee432c6818e6321ca40cc28a81d50a720d8402d80930abe0504058927d0d8e1d543d086af0b561084228938f21bd050601e90bd1e1e049615390f681db49346679100815b1a4c71b8d76810f021c28182492615021e092808100fe077400f80e501c6094c06b8249279e4c2c698817109ee305c2838031011e02b404394a701da32bc687814110c220940ac95bf1cca0e5473441599f42387c7ca84011f2d050606b8d0f02ea094c8fa88251c6e59e47d08f912642168c1e240ed815a08b2043c0ad0102077403f80e501c609249e7817100624c2c27b8c170a0205d412093d103ea007c12982d7036a257c3ee81651d66021c1198a111a6e563c4188159024e138c0b390f0815b02040ee807f01ca038c12493cf02e200c40478d310a0e4c2c27b8c170a620afc0ba812527a207d400f8253294208ac990944d271e050430b80ad076a06cc16b86d301da1f740938d3702b321a4859414183ea077400f80e300fe020492180ed1a6e05041da877b1ece09920a0c3f12c26556485940ad8456007c07280e30102035c30b82b9076a54940b68927172e098c0568dc9035238fa092c2490102077403f80e501c64f3c0b88031261613dc28185f9050e52840ba824127a2007c59b8111076a0e94203883117e618c432e83f113de3c2200fc24f0586007a051c2532d15007e0728249010201fc17180e301ae028c30b8fbb2d2a065c14394930bbe007c7598159006203b492182ab045a029411385110a62050497482db1a620f2456e8a6f1f923f047148fcd08023f6a00fc12505c6028c30b81970bbe143cb4a8fbb24b60394124808100fe038c26184c91dae06d400f950b07ca59bc9c78465236a313c0a082272429007e171850f09863b5c2648fbb2376496c12483eb003e143c17196952a4a08c2092c0a3032e143c171969501ca0924040807f01c65684a92812507e238cc4d141258102028c1718197292647d41f68fbb01c6542c20580e500fe5684287969524b609bc07e817102524abc02c94ff06320f245798bad024909be04080a305c6065ca4991f507da3eec071950b081601fc07295a10c2e177c287925b049200c4aa583d507ae10c47298511073a18645a181f504cb094c1328af3175a44ac8ce919f2cb64622132c25309c62ee443491352242168c899419785c6028c30b85cd1f76496c0728249010201fc07195f30b1205c40cb93bb182200c4346826f04ca4b44a8592af0816044483a937f045a46c4052961d07da) (ReplayFast.packedGroup 6 0xbd615782ad031e0f1c32a851d054213a417a84eb0b5e15fc7048ef506ef1efc01e942285eb0ab427482af031e0f1c32a851d050e0bd42ec87d70fa61d44916857f0aba38441bb8f2e85eb0ab4157818f078e0a8414382f50c423be217ac2f5055a0abc0c783c70caa1474143880719810bd615682af031e0f1c32a84e90a3a0a847078ef51e5e3cc48eb81d906c6157490083f50d6e1efc79685310d9e504c6d995df05ea3b4c29c8f3889d30abc156818f078e195428e828709d217042e186250aba08ac6d58e070afe1efc36794131dd5189614382af055a063c1e384e90c43170c1158ee88b830abc156818f09d216bc0ec804b078e147415082872b8a08ac2e08e111e9e3ba479f855f27ee0d8429b870e8b8316bc0ec86550a3a0d8c2ae85c30d6e170429b8ee689d308ac15682a1078e3be4157818f0a3a19542ae85c1078e0ab415082af031e147432a857f0f72478c3de87c3050e1884274851d28f23bea310c6550a3a174a2e1c6550a3a157ca4887b70ae347b438a85708b833c0c7a78eed060220ba2b8c5af1a690f1e1568f1f1e4e0abc156818f0a3a0f1c78d8e0d007a0dcc3a6922d0eb215c21e3c3c700860ab4157818f05423bcc2d781d90a3a3c9cae28f1d06c214dc78f85a302e215c61158ee4878f0ab47068db1078e037478f43c7855a38341158ee51b620abc0c782a11de63c9c01a85af0ae23b441e386c728610f1e8f68c7b045e34c478e83610a6e0f1a2b8c0530d963c7a2adc91f2b850e4e1c98ebe8843108459f454184224c0a29fc587046d149e17b802e8a0b313433244f1a60e47d400c801b1435134e2908802850304a49028280895710e4a9140258042009212dc36504b505e62908178829b12ac0a644ad803e535a248c01f19c5009e257802680cb019467f412b85c604aa0b0c1612c4d11a600f938484ab150412a43b9868a0ee216ed25505b907760ee8af688cb00b45a6446189224fca1c8c2870721111e1a190fc804b00945e844418a4a2e32216c5170ba510ae161899088531414214416b82d62bd2213c4b90ff9009e0e18477004d10862078b3c882f063c21e8e1488033b2c21e8ec087ef156c54e8a69064e27921f0c01f01110f5e2588b7a878b094ca9c439d84a6007ca9c439589460fb45144393806e36d21b8c2fb04ad0c361868fd10a323ed2186c51b0a4e452a142d25b1f7615c20c7cf79031e3cf47ae851f061a36f43ce87530da20a147658e1d249e0dc21c2c51917010a160c785611e79063e0c78e1c84f30a14911418f9ef23ddc7ae85a3031e36f413c8ecb069b146c31c4179812a558c0bc855d1cde12b45de418f9ef23ddc70e818f070a3b2a0c7cf771c3a063c1158ef1069a3d242308616869b01543658f5c831f0b8c1c28ecb21ee08ac0c791fd1de20c041a6438592721bc48f182df1eb90dd69a3922286e308ac778430d9c3a09e47658f77061a3d721aec25100ad0d369308f5c863304dc278430d8a36331c37891e31ef20b7e28d85a304fb47ecb0c42799eee3de413c85a31eb909e67bb8f790a2a08ac778827d04f23cf41d88f5d056a3d2213ecf771ef2145413c827c856b1d64142c537114909f6ac48f3c84f308ac77884410f9909be1d094c684cb266c4be426181ba569a05ed1f70eaa01541fa80bd0725097633d8c491875096e0ec9442844f1edc3df91ed0ea2385c001837484434d2ca8888ae835b19e43408830835351d46ca417d97da490c116817d04420fc4020825b0106018cae59299011606b4125822704522d7c1a18e3103520eda113c2c3044d06b60be822107e246dc12d9299248608b412b821d01220b64a9f80410106018c12b93ab07e247649219377050e06b212dc17d0442007c1f88a9e82fb08841619243008205f40bf825b1cfe007caae80891a520fdc8e18111126a017c16c82870682035c1168cb31b120faca9f425b8586490c12995cb10560d1c1a1822d0452089e27c8509106d08860208d1b003e020c02f805d04422c7c7de948084434f5c24480411a36007c041805d25324b242948c550586490c1f68bed04ae08b411e856f1ca60e120d4c01f10560104041805d05860ecc1da81a9248615dc14385e50bbe591416183f1106e06b655686928353007c41583b5039a0104041805d00be11bc03881a9123a42e48598653216d06a61f8842b16c60d344da418fa1ee22cc150821682b347bc9cf40fb8c4a09849c440edabfa587425c818881c70a9ca8b40b7a46e02549fe40ad879a4c52043cde90526374a040cb6d2a49007e6df801e80ff2ea4186405b851e50aa00fc087003e03ec1da805b00fe3c5c921861680ff3ffc73490ff02ce3e8202dc0fb2a160ed40568087003e0394071807f010206a402d907320ee3fac83885a30a2a33941108f89244608ac810405b8352035c0c7805b03b6093c115893701da02dc81790ad1a7e1d6205bc0b702b103b681c90b50abe4fdc8f687b71e2a490c07640b784a6035c2d18515082e089c05b902b2b26088481b857d07ca18fc1e241599ffa228c7f1405b83b2035c0d6836102b2024c02d8ffd1ef6168c28a85372b7e00ec0b8825d24cd016e049836100b6089c7cf803b099a49f412d9266844f168c28a826e835b433c7f98f950b46145429c8ca12ac5056606b815915be3ff47f185a303be105c7fa80a50062))) (q (q (ReplayFast.packedGroup 6 0xf720d6c05b035920ae02d8be48103016c040482580b65492110c05b0441201e02d895e8d8b016c362480380b62d423eec05b13c101fe02d807e8fb7016c630420f80b6083a3e9c05b1a791f3602d8b668f67016c620478d80b629d23bec05b16b1167602d859c8eef016c58f446180b611823bac05b12a11d9602d93f28ebf016c415473d80b65a422b5c05b0ad51cce02d96668acf016c2b3470f80b659c237dc05b2c291b4e02d935a8d9b016c9a9406980b601a2004c05b00111ade02d8c2e8d67016c60046af80b630b2356c05b10611a4e02d8af08d1b016c60f468b80b62fa22dcc05b0b7103f602d80fc8d13016c49a468580b622ba33fc05b0d1506d602d81b487cf0ebc1f3467d8556473a33bc32104f119d6875860d0ccd03fe07f929c8cc734c4a9595e68a8f094ca9d427f84fe3d52102c547040915b6148818e8aaf19d4a77453b836e35ea27fc51b15b513c64c182e5131d0f3e571832e868f513ca008c90868b0f3c5ba4341888a063a001c00304350bd6009892b03e507b614781ec85770aec00982b885db004c97242799e4e3c7c13c8eb905ea36c449c82791e523ae42d185210de61bc491691e3244633142a782ec85bf0b7c99b956285eb383478f82791d720d0c78d83411e52573c6728f1c84f33c9c78f8f2906863c6c13c8db1068a0bd41d78f1d00aa33143d986c32b8e383217acf290b460d0c78d82f51e1209e46d885152672155c3d986c300f6037470642799e5214541a283431e360ec478f822b1e3a168c13c8ee4868b0d0cac48f1a85eb0bd487b43439e523c7c7938e0d2aca1d34916874b23c6168c28f86fa86833c9c1a08db1003e3ca478f85a304a62aa21a0cf291e3e168c28a80d71c1a092401a92df1da234c46b88f1c85db3b4478e95e11dc90a4e29491db29ee0fb2130c01f29a5056629c815883eb3f9492c900a83ab43dc11641a9839a0bf202dc6770d1251a402d81a90d0a19dca7141a980b617640fa81a900b6075468d93ef179507d6038946a835309840d4834103ea015c5f741f59b3a366449c86f123c62b7c29c8cd71ae506a613082ed03ea0a4c33e8be7006e36540d48fb305da075402d86690de648b437b86cf00b615fc3298d8d07ca308c6b594131ab50a4e1a0805704c20d145e38bcb10f62f541498be117d600ec1a183470b46085427f8caf17b90d7eaf284fb27d50d161308adf035f14e40d742618cfa2fdc64b8c8f15be2f3c6498c83006a09820facfbd03e90bb628d8c9a84c3168c13041f580b60114a3141d58d1219dca348fbd003e52020d3c3e509e102be190891080b702bc1af8adf03aa07d402d81a71a4636545f3851f0072014c176822b284a308c6688cef012651942e5816d0d5a315c07480470566044a176c0af15be0bb4647853b1ad5069e05781f500b6069c057945715be06c629c8cf0834f50940d3801327bd069e11581a704560d145eb81b10997035c1c2434595be132c5e98bd9068a2f5202dc1f5015e016c9219425125a15b21a2c301068915b662b822b0a32069c01e8c350ada349c2af84ef1a3115b661c8301187a0d1656f8343068a15b20d3cadf06860d146048c0317fe301c160830114d5016e057805b0ac231c202dc0af03ea34ec1768347068608b4657805b07d6069a02dc3430122198c6498d2700b633ca331c34100ae0d0c048866319f631c466f828b2855198e1a080570686024456f87330cfe198ca3a8c8f1ab6341c97d8e6f058218fc0b68325164519fea158c688cc700f402d8c7d0aba13bc64141f5815e2b7c0fa86b30cc62fdc01f868c8cc719dc33f8663068608ac6048c03184e30aca018bfe8d1b30246118c03184e30ac116829b0a7216bc108841d182507d60578343068e07d4657822b0d1a324c6ce963f1a4d1a36057803d0ac231f46388d2f192d098e737816d2a6107d60fa867d281907d611680af04c619dc33f8663242e1a3401e8343068206c46688d991a46195471d816d2ad906c601e8adf03ea1a240d883411a96167c122468d84c619dc33f866306860d046938cd5012655b40b681228cfb0d0402b41a78682069caac46798816234231cc6972c0505f60be95b6883f018420f801f252d189635093088c432dec4d584772a9d176600990f68b8316fc57245718ae2521a2b2c25312e113a628f882e885b4d1c92743f58b460374b1643c7845641a204dc3010136385a00ac0a900e60052122c257045609120c0c1cd03010ede02b824f01160dde15683b682e316bc0b842af85f6015a156c04300c61dd4150c01f0105004e17d805705ee0bd415782ad031e0a841438f051e523dd46dd85af0a2e0ddc1e3822b1c363bbc01a83010ef6004c2b28f7107ca3d421e3c5370a723d1c3848edc86ef0abc156818f05ea0bec02b8f3b1eea145c6dd822b06ee386a009c65702e6004c366833486ef3bbc04989cb1eb50bd617a82af055a063c1e382a1050e08ac32a83770afa1ef43e183f5085a3bb21fac7bd0f8619542e1842d1e050dde1bb85c31e06168c77d43779dd6168c77642f5855e0ab40c783c70caa147414384eb0afe1ef43e1836709d60abc156818f0a3a0f1c32a82a10b5e38242bf87bf0d9e0bd41bb8ef5009614b4ac483891e023bec22181731dfe334c1da8dac86ef13ac15782ad031e14741e38655054216bc70483770afd) (ReplayFast.packedGroup 6 0x17641d8801f008a020c02f81550792541a32fc045054101f603082a0800b01741d883b5003e0114041805f00c2001414381550792197a002c05d003e0114041806100be47641d883b50c2e01f401793950792001232fcd47225a29bc7d5445994de3ea2160cfbb0f4d0016015911f200a444c896912f1f5641fc22c8cc529860a2c16084eb0f560014a454459a23e444c896946f225d017613c95b7008a5624a8580890042017c02e877701164f1c22c815f11fe197c1164423806a1a9436384228fe301248e147c58a4a0a6464f88b08c97011c325411381f216f408947658a6614d43e2464b80264f62150c2a101110f86021928b00c20f8213fc27f1e1d18760c48da113b115e6017858889fb023415a419183222d3a1fac1212b2900ae0158f9b07ea3784732803b21ea43cc27e876521c2168c2bc87f1011113f60158f9b1cca00ec1fa8de10c9618741d884fc8fe30fd46f080410569192e1fa808b1bc1187687990f500563e6c86694c321c115e60158f9b21e6146c1fa8de100c601846a3864a80570fd46f0802b00864384879822b21ea39940f99035216214542d192230f6e47b49fb885a87eb43cc400876521ea14543f88ff900e243841e083bf0b46399401a80dd07ea435c2bc861d1251200687a90e110023e6c16f8e6490032004ac490c0900343d428a8039190a1d341158e65206a172c85847f1a1c243d473287bf806a145440d457987ca15e4878477d89d62c0a3b2d0f30eca145487a4765803e3784732803521e6035c87083bf049234c487a8d531ff1149ea698526810f021c6e04733811a09e238dc0f705464ea2184c2d30ef20c220b2c1651ec51bee0b28f648d27072c83a4687875e0df233ecffb21f63e74a8c8de28cbf4eac5bc4637a4665212310c6532241180638d834a8b9f0cac43145c7ac1a488a2cac5211cdd0ad615a8f0e86eb51b4a5942b59c16171c78583751b5e3c5c78a85a30a2a165475b822b2a163b8c15a8f0c8b2b3c541ba8daf1e2e171c785950b19ca3c321bacf1510023c5c16f85151d6e08ac2ca83751dc5171e78b85c70b463c522e3ce0b1e2a55946cd874a8b2b08ac705924f1dc513d62e6846f0c2d12f62e7818e893b0a1c4f441e981ba148466386ab0dee002c0f44495a32619548ca4467902a1622230c11f1b25117632e865f0cfd0f6e1c78a58877b278c4ed88c5038e2212089c0470566361c0488112821f12740878bf30c6d0e8e96480490b7e19f415584bd15c90e7e02e805f0ef90b465478139251d0a964b082e914d50a0601085c684eb296c5558329151d07869f7861682070b0c08192110b16078211dd1251f5239cc321911683eb1b1ca0841e188c21d9434991c908ba12520b2c43d031d01364db804d13aa0c8453e404d864e274a019c24f054a17840268033003607cc1164033854a01343f885bf0bc2181417e82cd0c1a2c5c16782bf04761a6c048805705c6078431f94fd05fe18c418b93030cfe19940cc81a502ca2f2425181f50ab20234129822d03e600cc1e09499104648f4a8e87ed1bea09d480741f5979230ec2518b17057e18fcab083bd19b600cca4c83bd011a094c411923d2a3a20bc3db87bf23da1d441b98df503ea09d60ac9156809b0a942df85e105fa0b341248091011a1a6c11d805703c208ac3998511009a09d4a7e86311ace1acc9b34275805209d4114423b854a1a6c30682fd04760b44152852904a60b8c2df81e123b6006ca7e86310cfe2f24a8884a32a8108ee16682d1054a43dc02b823b0cfe08b4aa28926847714a42df81e10cf619743178631189a152c1418399003600a492583ed23a1080e4bf891083f3471caca41a9858632b20c0d1d10036516a097c47709e9035611781f90b290246048860d0431024634d8091274a178c9a084bd0946178406a91b923e64b3c592804102560f0431040d58d36341404893a52636178c2ee8281268212f49a78bcd02ba18c416185e10c7e05b40c08cf904321b4c49380571afe32b4359838107820352048c09104310356a4c812e8123181416185dd0bc2178c34d80d50b2a091c33f868505fa1974101809081ab178c06a9243162208b4399822881ab028406a860d0d36341416185dd0bc218fc0b681891aba19743698d7f195a0f6c0978dbf06d104be556918d1d3245cc2b1914681ab03541e44091831246dc04882e081ab1834302869b1a0a0b0c2ee85e10bc604bc17e81a9074635fc2ca8d8f2a060e7c050824f074a0354233868704750e8e30685dd0d3634143028d8f0bc61784161812f03520bf433f86850cba0e841d1824f048e0e9406a86fb188d04be6c7812f0c0248142ca931b0cfe205c17049278e662eda48fcd7f0da524765f1963692231d8c5938b0a91ff55ec8ed958d07d91d7e87190fb0b4643e2212c42509c20c1a08ac11528210d7e1d7835e8e1b1d7c941453f848e32c21eec2bb057a0bdc1ee42138b0e02e42b98575178a3d8492980350f26487439692570a7e1c349fd805327961b1c04c8212916703bc2c448af8bf2367a452c6530886271a43dc5611b8102f604a80bc90d328e457c8aeb063e2c72381c67b18321c0a430c03528c921061918a84815f233c05788fe9063007c1c346398a7e488431c482f8afe52442ae90588ab7148497b8fb28a974d2c2a5850480b7016c2ad43dd80b6)) (q (ReplayFast.packedGroup 6 0x39c4798247274629422b2c24726890646196873281cf039c1278a9a81cf2b141a485650d3211dc34982e305d634e453380e713c648346dc8a8b0f2e1e4c6d487870f121abc56440e78aca1a4c1758a670692064469c82e308ee070416181cb02562b446cb879f0e8a3aac07392e7003e0c7c23d8da915151a4e35d84af0962129434946bb908a1592357c565023e1a641a48d11241a05348df8a6715162b348848d3883230d242b282e305d634e453385f929b22b440c884af15890646699834900564a3c1758d39063e299c0c88a8a8d272b444f1886d159906ee0dd84a9293d1a36ab18939232d0e7e00b80210402367a042c39f01091a262c2869519951a1e15e85888cd7142413b822889b3176430b44ad895e28c2248c0f727510d162e6861685eb004c17a801717310cbe1a2964485a3094c12782d113c6159454d832f15a20cac9d68ac4865f2a6c4f18ac51a664aac68895212632299a168c24f0946103c19784b7095a12444eb8aa312ca0b4454795711a2218c497c8a5a8923093c00f8261260213642378491156e11dc4b444d984a646b44ed8ab7152625a49588d11071e2a0c52f8d85130d12b634a824f26fe0f2426c87970f261e7c3c387890e8a1a1c256866b156e2aec55c814d12d11a1e4eb8aa7154625940a68aa48cd70324127801f260212b434382c307ae19aa343ca9512c62a640a68a968cd71d9c3358a89150e2a140a689608cd718c49ba8bb6895b27544a0838f05c60bac99089ce865f093c25184c3065e12b433583cd181919ae55f89db156e2a4c4b4832b275912b6b1182d0865f1a54127937f079213643cb879f0f0e1d1425683cd065d12b655f89a113b50cbe127832f15fa22641c584ad0d0219ec98094d3094210bcafe82e12ada4bac4bb44618a7a4e0411a4195882a20840ca8f60829b053433584608cfb49c421792be8c835774ae64611a31e3f3414d911e8bff15b413c45fb995e0fba2f5d19b22f23f542ca8ea08b870a442e145e79fde42d46ec90b70f7e42ba230c47308c1166e20a93a28b1f145ca3e43d789ee0f5a140c01705010206040868c8aaf0b0c38f454d85863512277c51909dd10ee4018cf887af140c60b4381909e166a197c3cd01a107ee1cf86ba83073dbc79c843b1ec503f67d294611f5d03ce1c0832f0aae0f5c0af80fd2bce21c41ec889703960024251882b0306006c079869281fb128c197838107ae057c33d80fd1891060e0e586af173903f60e58557019203f42518b9d03060b0c0fd43d787ae27621c0c557168a163c34e8b83095e2dea197cb7f094a2dea101d32b2a9217fc2fd85e6821f1734347810f0c8107ee69486888303057413587de821f17ac30840eb80922092016c9a92a79007601680eb003a1dec143810f0c2e3eeca4987cb07024b241bf83b12c86035c12783692bba1324b0985272a7e19f2087c687005a0074429810f1db60dfcb2195e72a75043e29485df106e590cb3e953a805b00b4075801d0c2e524c1c092c90762080a016c01d0ef60a1c2378687264226a401684c9097e566ca4b953d2cba4424a9f402d9f9e46442a68d7522cd00763bd80eb005a07ec34383b508f20cbc98085472bce2bf45ce86810ce63b6c29491d10302006400e873d1afe13240874407973a54ea197c32f005a575463f41fb83f63eec1bf832fac8600b20fdc6172592093c71082b4805b03ac01683b5008a4da2016c02d0d4603ac63581fb065e11bc128824f048e23a44b38a5d15622acc52381c72b2a0b9c2c3813f0b6202e43cb87930a2a1b6c90e8237023e056409d432f8c2e4b24101c27f12cd07ee7cc8ddf006e4394351882d2c0e3fdc865806d0d0e1b12016c0eb005a1a1c1da8e2121ca3e6486596071bbd00b60168203259207ec7aa4203a5a258240c041fb83f60cbc902923283f700b496482b4805b101c2aa80490c2e2c6c23793a923e600b407980ef065e07ec3b182030946164a203d44f1306513c075840715f6185c34383b51bee37146ba8e00880f01c413f86871d7e1fe47ac40ebabf203acabd84068f4f155caf38b44880f101c15e8a5c8b33062460d4343852a0d0a278c5190b310f3e0909252865f0cbc1e784f0892f36a424b42a5854a29f23bbc03719d500fe3bb803f00763a023bbca2b1f69165e2fb8479058646d403180308b27312422f92ae8223157465140cd822203342c985972b611d6e04680910c2916a616196448a9b3f3c01d8e9a899f579c1ce43ad8a5216fc0d441b58a6e33c2098d52b0b51027e5dd873d013e04c40da43a9875211e41d641918bf2496c46d40838966064202ecf6b15550016041800500b905c629b8c6680bb1ddc0b88279010601741d883b5008a153473d87a721020f8489b9123222a401c267911b07121d6a3d3c2a725c91d6e8999007222a1d6c3d391288eb710d43ad47a78226185a2a6c04504f2020c2a690b703e6490c153913b210600341f090088a9b011402e83b1010609e43d3854d0b4642bc0f99243054e449c83e800d07c2400a3d3c5370a720f84800454d8a2a011413c9243045615343d7922d246e488c2be9049207e194c1c4904482e309e402e83b1076a0114889912d06a244bc1b085370a2a1e9ca8381e303e608ac6a182a7208641fc0eb81708f4f020c002c52d00090b7695c82dc8eef0014041c05d076a) (q (ReplayFast.packedGroup 6 0xec27585ad0ab6461213ed19b1d4245e44ac8fd48253346c094861682c70a6c570412da5421252094cd1b2cb24bbc2ec8129025a04e4308918f1f9a462432b844114d20a8c84d412da23e449c8908443154504a602491db09f613dc33485d902c6346c09480051bda3ea489181af200504a63dd82c304fa12e45199287050257c491a8129025a2e4213ec71f021a4f74094828082c709f402491db09ee058c50e8d1b083e17645a38281a9320a020b1cd1d2be2058c17b8554850318448c78dfd1f9a463474c80370caa1df45de427d9a36185a134cded1f5242bc893911d0b5a1f120ffc06100da0efa0fec517193e0cda0e9c5151fa5068621c85d682f34f7422f8b9482e3380cb028dec816b19ac2ea828280fb011403e40b1a29a0a148a582c1209a3ed474095630dde4734058822f04721034806853903fa013c7988041054102c679882c1209a44148a680b50caa453c31f80b107d632bc17f83f109460294142803f04fa0c347da94a3228a33ac843830b23720aac5f985f902e2355c35686d3240a52a485e8281123a491c14a8041173a1b1205ac2c1209a02c41f58caf05fe02d40ff816d1e621ba4160904d01620fac657914d050a3ed4740956305fe02d406b86f50e6a441413e9577066102d68a682851f6a3a045de84eb2ac61bdc36786ef0e2a44148a5818d034205b479880b5210e0a3c13440b5850a3ed4046828705562e148a740b1a29a0a147da82c1209a3a04ab186f70d9e1b0c01f914b02f2450488c80b5031a02c40b6800b1e6203dc9d995b91be502d6160904d02f2450465782ff229a0a147da8e812ac61bcc916910503a602d42be84e503fe05cc1e78a4683ff035c8a682851f6a3a04ab186f50e6a441413e9577066502d6160904d02f2450488c8581195e45341428fb51d02558c37b86cf007e441432a8659229e452426389d9016a002c798914d050a3ed4160904d1d02558c37791cd007e452c8dc817f057e07fc806817108063082263d105229a19548a7832d1e620aac52e4179a29a0a147da8e812ac61bbc8fb803f0aba05e404a85950796156c2639148881b0b04206904c84fb0a1401f8fb52296532437891e30b3e3a048a6830d04f910361178239081919e6273855a86033b6cad7878c8583204c142cf312486453c023914d045641342af91051d020a1485e80130582421c0d982ff27ea47b43db924c8583195414883010b5e12eca17816d0e8d0a168a691052486453c32a923f045641342af82850582421c2b8c5af0ae10b0692182e3008e08ac15381b316364ebc8e74285852e453c9218f3082e344f40b8914a825714b4176812b27a6185a095d3d50bc614b402591db003e572c8ec82ed27ae0acc095822b07c22fec3bd81db1f76177c1bf82c10b2e1444122828507a6566c1c48b7d07922bcc33c91888f5f25cc194895c8ecf1144a6d476394c225ac1758a948e3f010422f82a08dd73c6c2b68ef48d8b237c0418a3d106a20cc1e746bb8d7627ac4a282e913cd1aee35d894b05ca251a35dc2eb05ce27f235bc21f19f91abe010801905411a166bf86848d3f2924a8742138d3e0bec351821318d62a8a109c8ed0426020c1238a4b13ba02e419f84150d2a25ac1e4885f10ba2b04aca8ce902960484542469f84262774109808d11da020c34f82471496298413c8321150a217c42e8c4309460f3a34fc213011a2b1c0c58a608d270bec635421391da020cacd8247149629841098ac705aa2aba109c85d10be161c34a816d155e109c56184a7196a0f3c42082128c771bac99d4565802608b227fc2572a561a7225acfa91bda400c891803700a613fa23fc1d303b23e32235cea126aa389a1a0c3411ea910368a5900d0b6637ca1a9c2cd13bd080e46284b311e906961ac81d083170cb413c4149812256f454f409d813a029420641458a560aa4a7941439c4213f2095c1a5033a1ada073c25101072b144b8812b002a299c0418a79023a0b9c939408382562b1400a8a6712e2009c3cf874506a62a6c041832d164a278a041c971025600545338ac5004e1e7c3a2835315362c943994015958a04ac041801513c625c4acd93ad1535020e00a89e30256039c0418a9b063e2a2c0a1818104ad050e095808315362b1469c8d331419020e00a959b13c5005609580e711e625c40df8ac5002a0cac1928a9b1516091c2868d3314a229e4013833f017204743cc879f198611fc8e2814502de0bec3518acd18b61a4cafe8aa92c862af41388c6b079a18ea00ac12b158a12d44b8816d050e039c47981bf10d6219c13c845f25fa34cc013846b0f2e1e5454586db0dc205dc0a194f9010605240a380ab159a04ecafe8073002a2f8c92e8c630ea601247d78c851f4904ae0c58a9b15a204ac4f1820314ce0c9c399420383162a6c568812b13c625c45628d33241a25b454582e3040634e20c5cad103160bec990418b95a215940cd81990256278c56284b11a6625c407388f314ce1ccc1908a8b0c624d5c93b937514a20cfc05c869f14f2062c08e82e720224aecb2192f115991a7e17c93bb005e150c5db456595a204ac4f18ac5096234cc34f897101ce0b0c87582e3111a0be4533873314f20c848088a8b157a18c448f913082572acc09582d58d3e07342b2412b9a6604ac56280e715360b5436c84a515662af49928acc8d27) (ReplayFast.packedGroup 6 0x3a8401b868d0dde1c540408779292647ca040cfd513fe085c6b08ceb069641a417f82bf0b0242fc1cb8080802339cc7d49127223a10e42d68269002228d2094c025009205b49ee808d29ce0a1c0948655064a3f548c38777042d04a67d4912703424472088c5eb0caa39cc88b85951f5100060008171003e1c32000c1250a2a012429483a3071204a408883bf06c214dc0958005003e11fc0b780f9000245c474890971f8e16dc0f686ef0de21e848f1857328e1000623f80011c9e05447c640f9a592012407c85bd186e4f720b7c2870aed00062ae853706c214540008e271d2e32ac61f40018aba14dc1b0851502a23f347e584530b6e4a243d087a3064a1b1c3ab80012821054601d8d74822301242948389074644446fb91631d12424c09581111f7d04a6024852907120e8c1d88ded1baa369c6fc924302223712092d197025204948914129a32e012429483a30712448c74e909f22ea04449218fd0824b19548cc4111851e190a042c38b00e20efa012d11f0caa463a008c77905a5001e058800f00920ed41d78085022205bc29483a30712001c8ba8e9d1c02427c8b48363012a01540ec802505663f442908010804b4ea40748422800f02c40b780490a520e241d1800f024a02141d783b50a2a001c6fb91631d12424c01a802524863efa012ce6f02da0c949ee8ceb22c9001e058800f010a1454024816f0a520e241d18111076a18fc1b08537000e37e46ea855d03b204a41598a6f1b89001e29b83610162003c0428515009205bc29483890c7e00940038037006a389c74882b30aba04a2012c53706c202c400780850a2a01240b7852907120e8c088863f004a425c0ec8d751f8e0acc11581290abe415a012c53706c202c400780850a2a05bc1d181110c7e15740128e4f03b204a41598d751c4d0096058800f010a157429b83610a2a05bc024852907120e8c08883af0c7e0254012837502e605440d6847f101a0ac409441ad82261764115871682e70cec6408ce72512044c6b1415182de02c41d1800f010a14542ae8173024a11bc251815082e714dc1b0947d114e1eac22884550bda4d4484c81d90f4105be058800f010a049432a8111075e0ed40248171233245b428a817307123a848bc8035004a3f54a3e8613078d05462ae809506ea0fec1fc80350ca2192432a87a50fd61dfc3c5844f02de21742ae853706c214540a887a082df00d402a86bd0d8e50f403b9411037e04cc0b7922a82a301541b091f70d4a13cc0a895ba82e702c40078085024a19548cc83af22da0ed40b881110a5a13147ea4125822202141d783b50c7e37b4891911106c214dc0b981250a5a13147d44125a24601241c491170aba06b483e812508b106b689391230a2a07642d78ca282e714dc1b08515009214a41d183891ce641f488b81d90aba04a415980251f5104a629485e90b56328a088c085075e01241438555092204a48919111223a41f428a83610a6e16dc0ec81730a520e24088911682e70124143849102e504a60248287092218fc3288329064604a40b9c3090bb241e2094c049050e12441d785290c1a06b40468b110f222fb4b1b86351642099459c82e7111502168928085050e124485082890522439c306919a810b0ebc8b59197076a01240429177071214b47e98d511ae902161d7916b076a380c8cb863f009204a4289851b0a2e4b3c7e9919b1d3e051404290a082530ebc8b583b51c060124094877b1fa6009474f4129875e45ac1da8e03232e012474f80251fa6021409290a0810b025401a805506c202140b684b928221b1c3aa825b27e21d9c8c24085812a4f740429185064a096c0fa408583b24f74086918501d216dc358402580aa004624c8e6f01d24892007c0b10092346caf2957b2b12144c27c84fb061208ec007812d07ca00948cd8e9f1fa6465c8bb81e7012a39bc37795bf02da0c948f691cd0e2a035c92c808520ce380c0088129214257f424082c08253012438d82630921009609686551faa3a843219178801f02c411d81291a360124ac483092af6579427d8513001e0f9413e802502e6389c7e3855d012a49343db87bd23ee1f0c1e5847d250e4d247e54173816204a468d80492b120c24007957b004a0f9413e95e50a260a0a012cd1b2af656241f2827d2bca13ec2898e9f1fa6465c8bb81e7012a1bbcadf875501ae0214701828106be49e48b5845127e100468cb8011045e08e42d9901a80234bf4114400f8476346c0249589061255ecaf284f90a260fb418680252336464c7e991972bae05cc01d86ef0dea079439a800b001e0044049833520ce0bfc65787850472406a012d5890092346c11d83092bca144c1428fd51f9e2e2c01282ff066a1cd439b87bd0fb215fc27585d2804b04a4ac482c31a360124184823b0cce0a147e78b8b1faa55ecaf283ed09f208b40528caf217e08e41248ac714d2279421e95ef1f9611ec0458024850b346cabd95892bca144c18683ed09f2558c97d803b0dde1bd4276855f0e6a0a148ca919920d205cc0f283350016003c17f8785195e08e480e430d9d42389c74f8283987e1bcc91682830afd0b0694391848477346c02495890612449c7d4823b1ce64494142d2fb050713ac5c2423bab12346c0248309224a449cabd865322420f9411d42639d3e45dc1318fd285032e142d68e97170a))))) (q (q (q (ReplayFast.packedGroup 6 0x2b3c1ab87430ec206ea03dc01f049e534c980822b010202c487b843b00f6490c0048001054e2694003407b803e534c9808081016243dc21d8253010617641158249049e01ec5768f5713aa25044e680b70cce2dba05bc2a90e4e032a03dc01f29a64c0404080b121ee10ec115824f094602dc4b1894100f60aa41888961063a1eb203dc01f010202c42ec90f705720964a699301087602dc4a0824f12c61dec1f2822b01ae36d4990807b12e61af4195872f23da410492c91168197274417485c9215e377c731903310c241ca05bc0810162007c2ec827f075e534c98090f7087608ac1278f5b016e0aa418893212ada09e205bcdb51eb214547098eeb04f2063c7a080350c26163a040c22b010102ce023925d01ee1f4a040c01f010a035c04092430166226c7398e9f1b4e207c75040b3810a035c82090671c8a41a405f803d0caa1d4c3a787ed0da21f0c27580b302da497481382910ba502a606b8e9f2862419a042c51f0a32465a040c01f01ae3d6c7098eeb161236d203bd3b1063e0a92028cb5b1cd9013e34f8082806f05541e4402586de003c01b83af08de00941a482c30002012410c8ac712e6070434c86d909ba11e49d882eb05d21e5c3c98799159617e453486db243a1f1c08f810710fa04ec0668083157e161444285a70a2a056496a8a530492032c1cf88f50062332c10f83c3014d00de012836f001e0004003821902da2b1c4b984770db2185c1758a69055600ac8c5918d1d32426c14484bb20c208ac7e6803b177a139c64e402586de000410c8bed15390046008877b0a5a01240f982a7020e08ac450802518ba09843e9402585862fb404188f512e62b1c54e82570d2e0e0455f858508ee332c36c83c305ba4ec2008c007009204340468973045627940db8ac710e621bc07481612ada2a341278251048e052c5b788f50106294c89f8477032a16c405c8bc50b0e1e4c3cf803500e602a490e8cc30d5208dc37e939e801302c400785f3014228142ec822d06f232240508667291e01241d7871b01ea4bf493b86cd0d364cbc11c8556800f001c89180051bda3ea401b91250cf2319a003c011224a448c28a83af222251f43d887c32486449c0038287054e31e42e94007a24e449489185150a5a1554248911d2692491483c4001801e02c431f8001000e0ed41d780251bda448c88891250012145496484790c1251f49a887ab0eaa52cc1f98b470566361c1f6808d162209742dc40258002001c027800f01620ebc1da846f0c7e04b42e68529004a1244046863517da574c43488bd0d222e7a012c12d050e0acc9018025232e380c262916a809f183409640258cb22dca003c00f000202c400380250cb20024294863f009e0ac48c885550bd246042df909d2486480c61484d314de418c29c8537203257848b3404f801e00040588007004a19648c48009248648c432c92030a42353c37891e3009e37fc1d8919128fa459a027c5211a9e1bd439486f70d860a5432c8137006e0c64ae0943d05de013c80c9167057e15241064025800e002431f80051bda447c68b91210c8e193c0129231026e01dc9018521006e359418c95c11f66014437a87292246319c29985350f4a1fbc39d87252b060bcc178828b059501de890911f1b0e044c88e8b6f086a57fc4e04025800a37b400485290c7e0ac43059123077e18542f485bb004a49147d44025835e07749204009825a18848934007a24a463409680071fa600241588024801304b4294863f0bd200242df828f214100960038fd3224a04b49649193231a18fc9188295001200949f193510b7a2dbc16187e3236e5292012d2c90a52464c16180490bbe2dbc1f6822d20da496c052856f065e164c1f140098a52464c31f85550bd2461421a8a37096657fc4f84007a24a490c09640018162001c00080090023490c26c4009a31a449409280491fa600248bb8389034e14a48c2919b087216b414d81fc801304947e9851b224a3a7c01d800923360e8c8508e6f064a33ac07c91848013146c66386f123c600ec6b7864d0c8a319c3b284de800302c40078007024a012428a80010012173429483a30712004401280771d22389c727803712720a3c37791ed0e2a026c72280f91d2e16dc1a5841d057e14c429c80811c6901de0928515000200242e680490a520e2401283a308fe01dc7e390970d1a0a3c6b086ef0de2415c38a91e301f245c41b285b706960afc04288590aa102162988539202a02060ff838c80ef000401a81250a2a01c41df80090b9a01242948389004a0e8c04280811f1a01dc05b80db022102de04a855d0af602dc3db832d064a1c548fb80f12b763f2c23e93e280ef025401a94bd0d8e1b248fb83832b7601dc23e805327c607dc7bf41119f1a025401a812928221b1c8fb81112b7611f424193e31f9504a67c686510c9201240b6832d064a04a43b5871d01e24f747e540f181e23012094c5a1190202542ae85152b7652c423e8bc327c61dbc7e5866d0a6a4a22088c0d91902025401a91f72b7652c423e8bc327c61dcc7e586e700a2096a040c5151cde0cb432140259ce63ea488b95631cde157404a86ef2c3208c48fb868f01b61b94add40118162003c003924300131364161863f024a000403883bf004a1454024812902220e241f281a709f22eec264817f0012004432a8fd5230e) (ReplayFast.packedGroup 6 0x262ec80b1000600f412582530b3e003c49d892d04a208ac00b80090162004c8328dd120821b747f482f52c0213fc212400f800617640588085007a004c2cf800f04560044834904106e648bc9034011807a54542e3400f80061764058803d0b3e08ac77580098abe1c2a001c0f5001e08ac74f8e450abe39cc73180090022384c9218ea12382195414b83671c9e1f3c3eb81b323da1d4417f800318ed00467398e451d3e00442e280250abe398c0048e9d0a323a8432a82971c2606cc2b88e4e801f003c008864b1c250046004836f004a2272007c22b1c8a39cc00782ff1d3e157c0048e9d0a32009475082272499003e00780251d41003e74f91c11c9e06cc709400d801a0094007801105420104709401180120dbc01f8e271d3a008c030806301d20a1c9bb8e12801b00247508523001e004474c800d1d3e01b471380f71ce619540b140f780120dbc44e8e1300820abc9ec406d80120dbc1768a33000e13ec02b847923b20944938889d0425003674e8ea1001e398c0368e2707c238d40068e4f1c2603dc153937680db002475082990c4d003e07a80091b4e00e41b780251d4201b474f8e130c963a5c44e85ad001e3b7a036c0111d320094709806d008e00241b78aa3113a4f649ee8301054e4c84acd91af019e39ca036cea11cc63a74004836f01f238d402383bb0a9201b438488150bf211e41d4891d069e0f641e884bf17423a6a07cc047001a329c7274025a486384a008c0111d4200947318e1311ae03d67138561001100960088ea11c26490c09b8da71c2600241b7803f1c4e010420f8e9d1c6a13c4a938437050e4f6474b401189ea11bc004836f0022389c01283b71b4d009674f8009088a33243a7874b0f86478c74e800f0fcd0046008829b1ce500460048ce11d3900260048e12801f195473940099d0200047398e9f00121fc4727800f1c4e148414781e70de648b42bf84e701f1003e921800980023a040078e9f1ce6002474c8ea10a3a00447318297004a04ac6d3813701ea174c3ec87d10e56478c17782bf1d3a0efc66e87091c6903d62d785ad1c9e3a5c1538554804b39cc0088e63052e000474f851d1c4e353c5c286f309d65222008c0011d023a7c28e8e7300123a640088e270536079c37a86f30f8648b42558e970aaa0a8c72788a51d36069c4978e90802322b474040099d02384c01280f51c4e14b49228e81004a03d47138e130012003c0008010804b3a04709800f1ce61fc4727860d1cc60a2474e83af1d1214dc1da8da70ed2389c1598025011903d6740810d01ea0a1c2488e1281eb3a7474080f91c2614dc07a800e821b3a840868e970b5a078c2358e1300022e12086cea10a4a3a0474e810d1c260d7ca238e88821b0a1c2aa8e1281f329bc74e40f5875e3a22078cab7082223b2074cc87193903960b584e109810336b2f887481970cb45cd40a9809a12d2044c02900321ada040c11902361ad202dc3c5000d011621f8f52801709e42b68efd0dd5001e02d80070162011406b800b0ac202c41c28e268017001c02d80811fa1001e02d8045000e035c044800b06de003c7e88e9d00e20e4c06586f70d9e52f48ba83e506f9002e02d800b1fa6146c003836f001e011406b8ebf1ab23d04aee935f1da9002e02d804500e2001c1b7800f0726035c75f8e13127208c437b800b0f690226003804500e2093c1b7808905c6003c4e294dd08de2f6a044c04500e2001c1b7800f049e27145768f57056a58ac9908b6e80b7001cac4822b01ae02c4042805b1ce6226c820405b808a08ac127800701ae01c4058808523be0dcc3a9874d0da248b4054805b099639142af9491249a18fc750924306d2588a02dce9d11364192022c05b000e003c6da805b000e003c7ad808900b602c409580d7019a0f940228e9d1fa2357c8ba404580b602c4003800f02560114072824f146601f415080e91f31039602d80b1000e003c095804501ca093c519807d0542398c074c05f0af24c9c15e40e580b6001c00780b10a2a022406683e501ae05ec7a540cd800e016c00780b102563afc003805b001e3d6406b8e1315da0632044c05b0162001c9b7405b819a0dbc0038a3300b6039401f80e900c6022402080f127920d0423d8f0f008257741278d550d0d03c600380e506de00fc07480630112010475f40e98ac23f440da8fbe81cb001c6948a33049e035c1f080430456021406d8e63113640ca06dc8af2559016e06680071466039412780db00b60f843c7924303460b6495682b481b703340038a3302fa158475f40cd819a15846e240cd819a381429180d71b4e08ac01e81711ba24c7470140cda48636d203dd16b1a62406a003c01f01ae0924003807b1eb636d4290935f0d563b5402a8d311e81032e7d9868d256901ee03d80071d7d02062b080b0800f007c03d80071f7202c41249601003e035c2b08dc51a5a3dfa003c07b003e092412794d32602094c1b78001058608b40418007010214a43f880b7050e10ec15880cb044a316c93b851127d225cc54e8a530a624ec40e085871f3229bc1b540cb849e4c84ab640b78a5202343ad8b110c6a08a2040c36f05860004024824f0012020453483f713fe072c07b8d6881030dbc00480010092093ca699301087655b4a7394d3260210ec4f282530106093c54e869712e6070415b95fd05c6)) (q (ReplayFast.packedGroup 6 0xc602280630062094c041800700da00142d18fb12012059c73e406d84a60b8c127801f29a64c0421d8007058601b49ba8511242a28ec187806f2a762a7c8d6863680df0de4b11406daada143c99e95592ae20de46924061900e4cbca1486cc8063011403180310a62007c12794d3260210ec0038253050e0b0c041806100da54e494883c90a1e2ec45b78a6f05a24672036c253010613dc16180c92bee0cbca4c83510a1e588a030c00704a60182018c00704a60b0c0188061aa762a7c06483d68063094c0418531045a007c124824f29a64c0421d8007050e018401880050b4637c43b48fb080c3001c657806c806313dc00382530586088c306860f061e0184460847900620a8c5b083152caa130c1f34031803e0b0c15d883113720c2c68f80310d6601ba030c4f701922f24492840a808b0114031807104a6007c04184f70a020b0ca6983a7049e4c0421d800700c24ab48d593212c450186161932109ee01ec1cc806080f759f40304071845a011428084f7003e092412794d3260210ec003825301ae57742a195e72a7634ac1dd83bf06f654c499086ad00c24fa44e1806d85a20fb2030cb6f04a6020c003953b130e0b443af4045803e0b0c036852700c6092412794d3260210ec116804500e21794030407184a6020c9908007058614445a0819f26ea55b44c391aa808b094c04182871f7228ec02285112cbe54fa036c01f0492534c980843b000e094c06b95dd041246f44478021045a090c99780171a5607fc356953080c32fe415e4045808a0184a15814080c7018c00f930118b613ec28485030492093ca69843b01ae0a1c161822d195e08a48e483ed011e4cf41ca95591cf23eb4266913480c7140c00f82490a124c0462d822d0452534c65784fb08760b0c99e85df25fa0aec90889b280c3001c00f8e5d1bb63fc43df90c4808b0114863405d800e094c2078b7680ab0c5c18882a91635011600f80d71bce34b47ff40438bce396a01fc11d0bde1e942da82c88077190400fc007003e36fc01d8edb099e0ab430b8c53007e4b5c15e8bbe8083094c041403f9b7e00ec30b8007007e007c6df803b1db6133c62980432a662a8a01fcdbf0076001ca858edb099d00ee01f801f007601140208cf500aa0fc40fd86af0c061824356845d0ace16e424683e90c7a59dc92340418076015400f92d72aba010402e81cf2559017600f8a9f003e01541f881fb1b7e001c1298805010500ee003839d007e007caae8055007601060228ad307e100ee00f92d700aa36fc031805d008200ea02ec017003e4b5c0648dbf07560f340308dbf003e0174a4c802a80bb007ca0b85451b7e4d64a4c92ad177e2a3c24b805d019e4a3a031c2a100c601867dd95e680ab007c9f74045a7de0faa021c45b08f500ee00f9205255a34845514025807a0dbc0028c850ea61be449c8fa70a6e03f2002c02504f2011402a9123000a490c1a29138800b14b43bd95e5075e44549219139008600ec0028def1cf6037401a9137249e4c743638653017a44cc1f2911a80ab44dc885851f1cf601542cf8cd90e9a48b4911803a80ab442c89180551cf6147c01c80611c720f8488a900719b21d243aa8b2b07e62482030c05506ee0154891910b0a3e0ecc88a822b208e157c73d803d1136336438584130e921d5459583e1200d0156885803b0a3e448c6f7879d0ea61b4403040459cf6448c13c9137002600e42ec9245221608ac289852b208e44e40498923139644cc3e68dee8087147489b40399cf600e40028def2246010c7d781e9226d010e0218039000a37bc01a80d70456411c4d39430808700e400285d9216a14b46f79123026e09e489695e5075e445402a86cb007500fe00f8a9e8073442c89180d7008a401c0218def0072537c7d7913724a21d4c368803e8087009400f8dbf216a011402186af049e036a022d137008a37bc20f8278808b442c28f91230f3a1d4c3688071008a57848238061a49e39ea022d10b1bde035c88a805515dd00fe73d924f007708ac8234025a24639ec7d79137004a00140f48dee804b0b1c7d740118b12496c608400f838e4d8c3fb4009808a3d72001c48715310006001919700123f442cf856100c200047ac4003801e000c01d859f0699003e0048ebf0012092c01d80110b3e003c000857d0f72478ca38854f1f7e34c47bf400f8012000c0078dc5006a00ec2cf8024807700247e9851b0b3e000c125800f0076380ca6489f7007e1bc2030c0030d4e558a01fcd8300f5003e1ae800e8023146c0e9400f8012092c001859f001e00f400885611fa6009638584e728c100462b08fd0801f167c058801d001e3f448cb96192ac615743799175245a0f948c892490009003e007851b0076532437986f1245a478c2a7855109ce14c42bd930b2035003e7e98515001e1ee48f194712a163efa007cfd30afa48dc7e383e5240500262cf80030022002409580b1007a021405f874d245a488c115812b01621c2c273946120c9002600880090496167c001800f21ee02c430f822b007a34c4385855f20ca4b8c82a40118012092c1289125002221f487b8c15127a09d2008c0091efa003c9ea9574801f21f4004c25100ae000c004822b20ce024c8928711001e4a4c12891970bb202c404280130b3e380c09186dd02da406cb0e82f50625003e00492431eb5) (ReplayFast.packedGroup 6 0x1c4814069800e242a032c007116d018e00388b880bb001c480405b800e23d2028c007121d013600388ce8083001c46c403b800e22d201cc007119500ce00388fa8063001c48b4025800e2352011c0071211007e00388f0802f2464003c025007200c400f8b9d039611a4011800710ea0fac2b58032800f00c400f95d3007200c400b837b004601040e58469003e578c062847929a6013443b860f018e01441a98241041e016c9ec82f9173a128c0038253010600ec6a0405b803e534c01889c509160412028c03906f6007c018804d002e578c0218b88809b008c00b8b2c808300e41bd80230062005c00f93012ba633e41f293d900822cb4021c5f908c9010600f83de8077008c171800704a6025c1c74039808201b4018c031002e093c04683f704f100ce00f83c1004900c6018824f002e01343994031803e4c0401c8022804b094c041805b003e2e749808023049e0b8c34a801700620094507899d16ae12c46a44025803e4c045ce8017004600c417192cd0e861d8401289d9129a00cc5128c95144100ce00f8b9d129a4eb450f402580460b8c00f9301173a005c0188249004a3644019846f0046093c17e9209293100ce01182e3003e2e7400b9301006200940198d9108de18fc1248259007626ac02883cd008617041f5405180460b8c96687430dc6567c4d740438f76226201dc4b300460b8c96687430dc61cfc39086db01ae4e6c5e08193053a0a7c292935f0c722912019c02305c626049708b008063008c1278307166200cc501402580460b8c96687430dc6007c9808025007600c4583803915cd00ee01189b1132a00e693b803380660c3a018cd1129f22e4c5c78c95155d009600f8b9d260200c45838025136100c60a5802305c64b3439d872d0e861ce412782fd057e007c5ce930100622bfc4c08c95241a2c144f684a90c52121435f84750c0100c601182e3259a1d0c371801f173a4c041b689ad004b008c17192cd0e861b8c1b6814b049e001c9cd84a301e6134401888cc802f008c00b85648047093c01280650072007ca6993010492014401d8023056a017411690f701665804072804280bb00940328039003e534c980824900a200ec62e84fc8077001c2c48547116615e48d685f9007601b406886632bce0084339867b2d0e1cf2028c023003e0924a698039004a01442bc81d52c010146011803903aa01741f580510072018c00f81cb06d220fc1d2958d26b9018e01c84fc80a3008c01c806500a10176011822c80a301b40ea9246804700e4032802500a2008c02e806d09f90176012806500720144011801f04560924003825300ba59541f5837b09fa0da405b8b0d28b1017627e801f03960da41d284910199008e00f824929a6162445985790076008c02e806307d612441b44063803e00ec2838249260210bc02e83eb07da17042618b1b09410176283801f195e53fc85283e50775008e01d81df0492032403683d70cc6316401180b506f2491a028c01f0072001c1298407028500e603480390083151c003403980d201740328025003e534c980801700720fc41e083bb08de577421d804309864c0c03740398072005e11580168073009400f930129a601a402e8065007200ac1df925b2bba0c5c21d84e3008500e61bd801f050e035c23783af00c6578c01c80510082399c81c93c31f3d010602080068073007c980800700aa01bc01c90b72056001472d842d0eb101be003825300dd018e00f82492602001c129819d0186018c11681db00aa3aac021806f824e282c207956f12da12b41c7406980ba0194012806d019201bc034406d803e2e72034c2532c2613243af808280bb0194012805d00e20934034803b00d901c602e80c9003e54fc5ce806fa48e0de4161832f0bbe185c76d83af2bcd01b6b3e95e70bca3b6a02ec0070a8e007ca698253130e093401d888f01de0eec01b825904da0dec68f95e300ba2dbcab6928e80bb001c051805d14262da43988b3480bb001c129840f00ba28643988b3a80d309240c24065804a0194990801f04a601a423c8e2129a64c042c4803b116615e42fc9255085e4bc423383bb0bba178487b967d045a3424a7f807080d31a6c38c858880cb4c8410c84fc804b007c0128b9d00b500960328025002e13f2032c025002e2efa012c01f05864c04a698065255a2efc905803b087607c4b3e802480cb007c115930104a6020c0038065043249ac8d593211405019600f822b2602534c1298083000e46ac032810100aa0c1a032c1cb06d210ec0c380b30849018e032820500d1010e00f804280a3007c06b90ff1bce3e8430d90d0802b007c045400580a2370c00285d921ee01b443e8014800b37c40028deb1bda01440318dc280db37b400285a31be1018e6d2803d09de157c1158dcc80a300146f68df10b460d346d240418b460102022c541046900c61e6849f11310096003825312aa05d43938233111e2d5412c8b490e5e108200bc01f29a64c0421d82870492018c0228031002e01b400f95dd058659f41dd822d04a63424aee824f000e00943d383eb2cbe0fc446080a528a50096003801f000a57240f580510b460b7c0128fa4802f011412480312bba08b4031806f003e534c980843b05ee081c96c80170046117c8ed83bf0c1a1f6c15d407188ba0fb2037c031008a0924036c4f7181d))) (q (q (ReplayFast.packedGroup 6 0x70c03885dd0bc206a406a81050b061a0432e84a30b9a1a6c31f84d70f2e1b6c3c1813d089e28fc018859d1a12156402e8ad525ba142c0ca403185f210cc01740258172135c3cc91c50f26487429e80df015606c402740178076008c03585dd0bc200440d480d5020a160c25180710bc602442e68025002e013409282eb0671005e0e1832700de05c405780b3012e1a5426b923901821e5c3c9805107fe1e0c3b6838b08960ff420c83c3262a4ed40188016804b17742f08011020a029401d80910386008c03585e30bba178400881a901aa04142c184a3006602fc19d8321024a010405b806309ae030434a83030f3e0ffc6748cc30716009401c82f90dd900ce01d81c300d617742f080110352035408284a300660172031c1c3024a18ec05b403382360844031863b0065018e10880632676033a031c7130ec235e202ec5dd0bc603fc93582f903320d6a01dc02300d617742f08011035203540828583094601c404885cd0c7e017401d8063014603dc19080c102c606f426b869525ba1e4c3c0921d0eda4cec27483fc80bb01ac2ee85e1002206a406a81050b06128c048816300d2255c4a1894f038e1a543e48bc50b6202e402e4069804601ac2ee85e1002206a406a8105064201a4407881112f2265c1fa89bc80d306e4011832100e217742f08011035204140b1806b0bc6024404680d50b06128c2e6863f017601a44bd84d70f2e1e4c3cc8783243a1db48e2844f26764b541fe80e109d21b747ba40698bba178400880d512b6128c2ee85e1002206a4082816300d6160c05d81b900d1008e03585dd0bc200440d480d5020a160c25185e30122008c4a280d7131625d44c281b90172104c034c69529d21f245e2805da5ba0ffc28a88a88047008c2f18091139d008e03585e30bba178400881a901aa04142c18681094601c42e681b703ca01a403680b5067e0304a2c84d70d2a1e5c3c983ff0f0e1e0c3c4838b0896106402e84b7004647fc0a6811708da036a0f2c5dd0bc200440d48083002201ac2f085dd020a178c0d4945900e203542c184a30b9a06dc26b8695274e06543c9878100ea487451e81b10a7901ae038847700d6178c4ae406b80d607462ee85e1002206a40e8406b80e202440358c24822315a43d9406b8642004423787a90bba178c3408071079201ac0888d4d2bb649da088c47712c103be23884771331004632e85e301221b4c04682b50cba1a6c33f85f7079203bc25b85e301220044046869b0cba09442f0867f0bea1ab460885dd03ca0a2408841e58d5a059c7aa41c588e211dc4a940ef8bc60244046869b0cba19fc2fb85f50d5a30442ee85e101de0a241e4811184f63bfa077d57f0bc602440468071025e298c7af841b14c900462f0865d0d36178c08880ef0cba1a6c33f85f70d5a1b4c03885e3012227cc2388011005506ee2f18091011903be2f0865d0d3619fc2fb86ad0da6304403885e3012203bc18d8327022228244fd82e5005611cc0f240ef8cba1a6c33f85f70bea1ab43698c1100e217742f085e30122044413d8a17011a13f414486bb1dfe0c84239899280e303bc34d80710bc607a43698c110122124c27e407181de1a6c0dd8071010b178c048873280e317742f081a9010603545258105139207a40488071010a209c4148a15145a07140f38697082607d609084da80e307a42ee85e101aa06a40418a4b0bc604144e48091064e224c202889500e22d9420981f48223304433f8447044a04420fac121227d06ee251866481df07a42f181bb15f202444f8863115d60c743178b1901de19ec2548cb906fe020a0f5c1e7080906ee0dd81e984a206b20ddc0910c62178c0dd81e70e6506ee04681ba83cf0c6c1938a0683cb0c6c193894883c749e433e41af8bc206ba0efc00101f9077634d867483b70a1c1a34087851a021a0ecc41503f2037a018c41b0061075620a88812b29074e3f2819326c9074606a80fc822b49d464e8182812b020c1aa87ad0e861d0436b87710f8e045404a805b095e01ea08acabf095e2ada04ad4e50f5a4d843f48849006a5a4c04a84a7022a56ea0e7c33f01721b9a0e5cf371d8a0d0c15a419faa22067a0ddc40504f103c65018732800f001c0784179858605e20dac2c3269906be1618684835b001c10941a5800e06920d3c0070405068600383bc815f001c057419f8586152a0c6c2c32bdd061e1618504830b001c122417f800e0dc20bec2c3044105ee1618ad882eb001c6374173800e1fd20b8c007169505be161839a82d7001c4994167800e598a0b1c00719d905860038b3282b3001c4324155800e47e20a8c0070fc1050e00388c88283001c3f9413b800e31fa096c2c3077104a60039680824f001cb424125800e234208fc0072c85046e0038abc82330b0c41b411385863a8a088c2c31ca504361618d7e820b0b0c5e441018586313207ec00704ad03e600381d081ef001c46140f5800e1ffa079c0070ff503be003890481d3001c47e40e5800e243206dc007120d035e00388ba81a3001c47740cf800e2372066c00711d1032600388de818f001c47040c5800e2312061c00711c902fe00388e2817b0b0c28840b7800e231a05ac00711ed02ce00388f8814b001c47540a3800e22fa04bc0071225022e00388e6810b001c469407b800e23b2038c007122901be003891a80db) (ReplayFast.packedGroup 6 0x2018c98901f900a662580fc803b007401490c5218e3e4c05882df1cb900a600e80b1218e39740188197005100c628a90c4805308ac855902d0abe024c91187b723da086c9fb82ff20de06cc15a401d803a00a41da801480530074015950b03c2197c02f8036803b377c002801d1bc600cc6ed8de7056a01246d18de50a2a168c92487b70f8247b437c80291bd2470c6e993f703da00c2014cde7003a378c2d192490f821be4aeb8dc101c6374c2e18028806300a46e0401d856a00140198ddb003a14a402483891bba0e8c6e98de51b46379c0188dc1051e085200ec2b50066376c0248035003a0a1c8f98086803b00d46e08da30066376c6f382151bba0f9400e4035800a00cc6ed8de700623792019cde706de00cc115887a8067368c6ed803d1b96157c6f284ef1bbd00c6095877b07ca377465e87b723da0ad40718dd3013600a61158dca804b00d40398ec68047161c05c833f038e35f40ea813f0b6207643c9879f00e601d490e92570a7a157c049801b013200648bd401b99861ae49cf80810e01006605c814b028e118200bc55f012600d403c88ab0d7a1b048f687a10b9603ec70b401380ae0f02005c0110d361982004c0092642002400880170d36004c005852f25de523c15782f70d3a0eec0bf8709073202241f4800905f60044a4780170d3a002c15783bb0d36004c29783990cce128c171953b2a79005e00892ef2cb20044a47869d0012004423d869b0026002c297814926320abc17d817f045e262459795392ae212d2005c0092642002400892ef263218ac31680a10026069411690bf01d60f72004c00b0142005c0088671175e002c1d792ef163617640048c7306b21a6c50283790a9a26244df400b8012094400b81ad00224bbc58d835918e6044c55086710c5a199c34d8f450016006404f95bd011a049c44f4019802200641f58a048033002c00895bd14b9002e00b8011001231cc3ee8251035a4bbc58d811315420b8c3388baf08de199c251800b011a56f44b38b29023e3af2004c01125de1c44008801725de2c6c3388baf00ae0bf40898aa10cce523c31f80192b7a02840048d25077608ac27b8ccd02da03f4171846f094648a40ad81850e0624ac11f808f00362d4c37581230045006eb3d8167113d002600c80a1002256f407e801725de2c6c3388baf05fa044c55082e308de199c251862b0c62523c34d842b025a2494a9d80b100121bfc115839114b900263458775003600240f983912cf5006607e8011002e4bbc58d8671175e0bf43158a0500320ebc1bc812c8033004400b92ef1636069407e822f00ae044c3158631291e1a6c1dd801900fe1a2c2e880d32452006cac580308033005c0088671140a4bbc58d808d01fa015c17e948f00320224170817b035606141c34019802e00449778b1b0ce22ebc02b83bb011a044c55082e308de199c25186310c7e57841ed8ccd16a61bac011803d19b21d4c3688019000a36dc0f540238dd64dec70c85ff0c66395a00cc0dd2862063c13c82911dc1005e008801718e61f740a4808d18e6296c00a849d16a614fc399856d1b5a3c0c7828ecd0f7e382200bc01125de052431880f08023004400c80170052008c00c80110bc6005c62187a9280206ec012807101221a6c30295110cca2fc40898033025e29944e784a91ed100ceb1081c50cee03ba011c01900220c1400c80170022008c014d25b0da9008e2ee8023264e006c21885e314b6006430280110bc6005c62187a9280206ec0128931006606bcb10826f2931008e00c80110bc6005c62187a9280206ec01289310bba1784011860502fa00a4b1094991b1e0e84019d53916e100a62f18a5a804706ec00b801100e25824abf8428802f006400885dd0bc2180c011870f03ba067400b89250b51005e01180190c062fc40128033002e00940dd809100e224c430680230bc2180c38780190022046c1c986ad005211e4550853117e218fc01c83e7075e289c0e5811480730e4c5a382b51eb63afc7a58295186100cea7f822c8053008c356862d0c1a0064008860318862fc40dd80251262178ca9c944b1e86076c57f829307e1006600c80251262005c00885e301221a6c3328631005208bc4c48031823602a2014c93101f9006600885e10d36043400c86030d5a06bc3188029124a067c04e8239265d00a600c810d0d5a24c42ee85e101fa034c23188170b510066008869b0cca043401280110bc21a6c3188031003200a4511822f004a24c400b85e3012226240b080a8805304043188399033e26245114019803200a48e8816f264d00c631781bb1262004403880910d3603e407e899f085100962f085e303e61a6c00885e10bba006c0258047030e14c400b80710122199431784310306009430e8c5113b25ab478d40258022012c1f8401780461a7400b93d70022178c048808d07e2047c2cc40238022544200bc0112a2200442f0869b002e542c03e819e802f02442f18017011a1b4c00a801100e2044c5508428802f17842ee80110bc64d2c59b4011810a00ec0358011002e008c2ee85e1035204140488125038601c406a84a30b9a18fc4ed80830c0e068434486950ac61e02011c5dd0bc200440d481050236008c190801103a2005c01d81c300e201ac2ee85e10352035408285830946173401884d70f2e1e0c012844e8063)) (q (ReplayFast.packedGroup 6 0x1244e6803b001602340c580468077033c02489cd006a10540e3803b147e1434520801d008f0024529403b819e01244e684b1006a065434a841503a603640e384db0f2e291423b87230f0e1e7c3c9833d023a330c8ff814b149e0024023803b15ad0126525804914a60b54523404992b6009c3cb86db12b6566c592800b027a28fa023c0cf006a10544e685cf000606fc00e8a41194a1e5c39187870f26292c0238a4f00760644005403babfa09640b48a4b08ee1a8c01a8695019e0bec28692a904e231ac53b8a3f24e2293419e85f126220b2c01d875c808f033c01a84150b9e000c351869501962804005869314990106339823d170e001a01fc089000d00ae01a8851019a008c5234025848e294a00bc41500060ce465c82e30ec6016418f8da91509003620a802280072a4454a8a8f12c6002454e80270f32471401a80c31086211c02084770046290c257803f14fa188c34781bf001a1fdc54992f308120f0c001400d806a030c423884312c600fc53e801702da11dc0048a9d004e009402084d500161e7c3c9802b01b20032015c03500122a74347803f14fa0cec0618963037e330c35c8ce914da04cc54b82f708f200aa012c193029e054c0ec802503a9010606184150069005e01f8a7d00122a74061803513aa12cc00b403f800e312c5478009006a030c20a8a9503be087401f932909c208b42e2814501c62c6c2ec889e807f258c01a80c3082a2a5434a84dd0f261e243cb87871532129423b89d5098605348c48479152d00e61cb8040803b32943ca86e1096621fa00cc15d00aa08b2005c00b14c1005e92987950dc2071c43f400b802e00fc52c800b003200740048047016a039419c87ad063e00e40744047803228f40058035003a00fc52c81c92b6a1e7c3a288571972005c0048a5700730b8c994821d0cde19ec11680391635005e00b89ce807f091c00c8a3c807b0734934818916ba011c02482470bf608b2005c03f094a12bc00b803d13f227d44ec862f001500f601a80091626039451b804d07860f343448b148033005c00c84a3094a00f402786d50c5e2c3c16a89f4809f00f400c84af002e2c4c4fc8427146d00fe23b84af0012263200cc22f000e005c06480350b0e0cfc34a801d038e494c3cb879329d21694391921d0a2a495c29e855f0a72273c5f68b2505c62574027803f14a9005e0048a6900a212c401a80610f9206f434a801d2b6a161c3cc87c70b4e1e4c90e853d0a7231449e691c50b36495c02f80570d460cfc3cb8783002e29c400c40178a72314428a805303ae1cb42378477021e005c1b2844c803312c43e481bd2b6a1e648e2859b01561f1c34a93cd0f26487492b855f0126075c2c387970f060062030c05f096206f401a801d2b6a1e5437080e510fe03a202fc0c905fe12c402880350b0e06f400e95b50f321f1c8e28793243a1a5492b859b0a7a4f342d3805da7ea14e428a91e50e0d0066258887908920d9400c4057837a00d400e95b502da29643d685cf0012050444488870242097a028ca3d0012091c52c81bd006a007425895b50f3e1d146548a68809f154c41988352719013625c815f0312126c2aa83ee8087161c4484041a756077a01ec22f000d00ee34485850786557c3d24031806a10540624001800200c2014c001005100de0008094806b0004041403380020582010c0010251007600081268027000408f40118002046a003c0fd000300241288001006600ec00e83f107d60044aea837f1142130c07c8057091e09541dd400180760074000846f000d0006019803b003a0fc41f5801109860f4c1bf858d1b8e0fdc000800780261222000d5d50002001c008860d09fa58ac9558a930822030a00ec011007600cc00e84c307ca0de41bd8f7d06fe163407c8179006a22849ff86df0bb200cc1bf8625045a57ec0308111059e0bdc0104035806600ec1bf858d003a0dec1f2801106f205e408c84c30bbe0eb4010c0ed04f10076019803b06f20decaea83ed003a0dfc08c85df075a07cc01e401d806600ec1f68379114204642ec801d04e65a9a00ec033114217641f695d500790046020803300761c4401a802106f20dec1b780012baa167c1bf887d11421224008858d03e60eb4968846f075e05d407382c5003a343401b80dd009a05ca020c035006600ec01083790c4a0dfc4508119075a2e9a01ac251006600ec0108379006a014401d80570e22183402783be806b00cc01d871100420de402f803505fa06a402082771a19010601d871100be00d43398021107a0ebc2c5859105fa176400095d502ea010c1668131286e01045fe8bf51106228c49f4043807657540198001000e017c0ba883d0e2200d45d9858d0ce60bf402e8f7d00421764171837906f6167c021806309463114170810302ca100420b834d0df5018e00095d502e612f4632405f806656f401d802106f2046496d85d9045a3d341f684a300ba0b8c00095d50d0605ca02ec46f29a200cc01d805708de0efc388802106f2013c028c5df0231013e01a82fd075a082c22b404d894605ac0af81b4804300cc01d83f109720facaea86a106fe56a401086af277d012e0f781f1040a02f2020c021040208a201ec24b2caa08b201dd5d502aa0002019c6a123c200ca01cc5b90012568a01bc59f1cbe399c4fb8e1e806b1a84b3240338276) (q (ReplayFast.packedGroup 5 0xec0e18001048e013c003400382da00ec0e18001001200d400781a70006007405f8247000e0cfc2c387050b4a005401a85750ae632943c980f501e61a3c196864900161e942868535018e17bc65140038076000c002800f001205b40d380350d1e070c000801100f611dc6dc87970f2a1b6c370887f017e0054196800b0a1a031c29d82e30d4631ac87580d10332066c5008c5b03c602b400f4015806a00ec007800100f600240b681a7038611dc3478db90f2a1b8443f80bf048e001c2c38793243a05dca7c8193008a007a007c035082a00ec0e1800f0001004e1238000801f00d400e803d194a1e643e391c50f26487434785870086166c05c9257279a017411b40058076070c0008035002603344288855194a007412380491501000e01d81c3000600040048033006a022c55589d710962134652801d00a629fa001c0012b362c94004810a8003002401d80010006070401a800f05d60ba4005801502a200143cd92ea802b000c0e080350d2e10545b784db19721e4cab6921d00ae005453d931713a10056135888f03460c42007c003038200d4a7887430ec20134002c05b004e01ea000c005001200ec01a8001079211dc563807b2ca2005c014956a8003000c01d802b0002077c00280090db20b8c175800b1376003c00c80770bf20e7c00a804104720b6c01f802e802b00d411681ef0bfa4bd405383d507861a240338abf008e2a0a007c03b00060bac0058009028606040ac4001800a000c004803b006a1054010805b028612bc23b832902ba0e3c005937518b60b8c0ac944d18ea012c00040058006002401d8035000a105402d93ad00f5001600194e5000a05b4004803b079204e40018039006a070497587430ec21a5c26e803700f6003c55b40058076000c175800b005a04dc1e48279000a041c08486af0b2e0052016d4e5000500ae0018009006a004c02a800b019a2ad401693172a7e2764015965d13521eb2015c03b030252b4919802a80af084410e9257000d00fea4a82d7007e063202ac03b00060bac016c013001200b2015c01310aa00aa028c031007b091c0034031806a031440e88190062008a01dc051006a019420a803b101620240048973007a2504652801d12c2014e12380498242001a01ec0510012566c123800712ce012401e4051800600d4032841510162024028800912e6176c3d79317128225ac2578339079e0b8c0038019843a0062028c009006a019420a80030f5a099c4b9404f96de07d2026cb6f24a501260058973006a019440588090946494c1e7879512c21f5431183230cb625aa023c31f197100ee0e381c300c9001e0038a4b12b6) (ReplayFast.packedGroup 3 0x1d80010006001435182f90bf22fb430c846f00a100160028003000200ec01e800708ee07a2003c03117da0b8c004811d000d002601a80c7107620e40064007a4e607a2002c03b0012000400189e5000a003c02d803524a61e4c90e879f082a21bc43981c300162a3419d8013000e161c05c8bc50f92495c29e8705012601d400d400f806a016c437887300162a340ab8acf084e2ad2005c3cf0079001600484a30006279400087fd159e12945634003801205b45b780090006016c01a92530f3e0014546814b082a21bc439803b038600040128023039e04d43e440058012000c02d8035082a1a54437887302da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31785 : (runProg 6 (evenMask 217) (s31785,get4 s31785 0) p31785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6421 := (m.poolC false [24, 39] [30] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 39] [30] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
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
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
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
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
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
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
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
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h10 h20 h36 h38 h48 h70 h76 h84 h86 h88 h94 h104 h106 h116 h118 h124
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s31785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3984 u20 20) u84 84),(R Z7344 u94 94),(R u1 Z3 1)⟩,⟨Z960,Z5127,Z960,Z960⟩,⟨Z2015,(R Z6044 u70 70),Z2015,Z2015⟩,⟨(R u127 Z3063 127),(R (R Z6866 u104 104) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z180,(R Z4396 u106 106),(R (R Z7585 u94 94) u116 116),Z180⟩,⟨Z1285,(R (R (R Z5249 u20 20) u38 38) u84 84),Z1285,Z1285⟩,⟨Z2312,(R Z6205 u104 104),Z2312,Z2312⟩,⟨(R u127 Z3257 127),(R (R Z6994 u70 70) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4817 u38 38),(R Z7686 u116 116),(R u65 Z450 65)⟩,⟨Z1452,(R (R Z5544 u36 36) u106 106),Z1452,Z1452⟩,⟨(R u113 Z2530 113),Z6462,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3505,(R Z7103 u10 10),Z3505,Z3505⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R (R Z4969 u36 36) u76 76),(R Z7819 u104 104),(R (R Z718 u70 70) u94 94)⟩,⟨(R Z1759 u106 106),(R (R Z5758 u36 36) u38 38),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6674,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3708,(R Z7185 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4136,Z7411,(R u65 Z24 65)⟩,⟨(R u86 Z1053 86),(R Z5152 u36 36),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2099,(R Z6088 u70 70),Z2099,Z2099⟩,⟨(R u63 Z3127 63),(R (R Z6906 u70 70) u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4611 u38 38),(R (R Z7616 u104 104) u118 118),(R u65 Z237 65)⟩,⟨Z1316,(R (R (R Z5269 u20 20) u36 36) u84 84),Z1316,Z1316⟩,⟨Z2347,(R Z6250 u94 94),Z2347,Z2347⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7021 u70 70) u104 104),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4860 u36 36),(R (R Z7714 u94 94) u104 104),(R u15 Z524 15)⟩,⟨Z1506,Z5587,Z1506,Z1506⟩,⟨(R u49 Z2548 49),(R Z6520 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3566,(R (R Z7122 u10 10) u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z746 79),(R Z5004 u76 76),(R (R Z7846 u116 116) u118 118),(R u79 Z746 79)⟩,⟨Z1808,(R (R Z5797 u38 38) u106 106),Z1808,Z1808⟩,⟨Z2860,(R (R Z6713 u10 10) u70 70),Z2860,Z2860⟩,⟨Z3765,(R Z7236 u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4208 u20 20) u84 84),(R (R Z7437 u94 94) u104 104),(R u65 Z63 65)⟩,⟨(R u88 Z1162 88),(R (R Z5210 u20 20) u84 84),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2147,(R (R Z6128 u10 10) u94 94),Z2147,Z2147⟩,⟨Z3182,(R Z6936 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4744 u76 76) u106 106),Z7647,(R u15 Z320 15)⟩,⟨Z1343,(R (R (R Z5292 u20 20) u84 84) u106 106),Z1343,Z1343⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6308 u94 94),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3353,(R Z7047 u10 10),Z3353,Z3353⟩⟩,⟨⟨Z590,(R (R (R Z4904 u20 20) u76 76) u84 84),(R Z7741 u104 104),Z590⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5671 u36 36),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6564 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3617,(R (R Z7138 u10 10) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5037 u76 76) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5851 u106 106),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2952 113),Z6752,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3817,Z7260,Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4228 u20 20) u84 84) u106 106),(R Z7469 u104 104),(R u65 Z117 65)⟩,⟨Z1254,(R (R (R Z5228 u20 20) u84 84) u106 106),Z1254,Z1254⟩,⟨Z2229,(R Z6168 u10 10),Z2229,Z2229⟩,⟨(R Z3224 u118 118),(R Z6974 u70 70),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4771 u20 20) u84 84),(R Z7668 u104 104),(R Z378 u24 24)⟩,⟨Z1393,Z5510,Z1393,Z1393⟩,⟨(R u49 Z2510 49),(R Z6408 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3452,(R Z7069 u10 10),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4925 u20 20) u76 76) u84 84),(R Z7768 u118 118),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5722 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2713 49),Z6628,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3661,(R Z7159 u10 10),Z3661,Z3661⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5068 u20 20) u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1922,(R Z6002 u104 104),Z1922,Z1922⟩,⟨(R u124 Z3002 124),Z6824,(R u124 Z3002 124),(R u124 Z3002 124)⟩,⟨Z3868,(R Z7292 u118 118),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4053 u20 20) u76 76) u84 84),(R (R Z7351 u94 94) u118 118),(R u1 Z7 1)⟩,⟨(R Z965 u84 84),Z5132,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2027 u104 104),(R (R Z6058 u70 70) u94 94),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u124 Z3109 124),(R (R Z6888 u10 10) u70 70),(R u124 Z3109 124),(R u124 Z3109 124)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4419,Z7591,(R (R Z191 u76 76) u84 84)⟩,⟨Z1289,(R (R Z5253 u20 20) u84 84),Z1289,Z1289⟩,⟨Z2326,Z6214,Z2326,Z2326⟩,⟨(R u127 Z3261 127),(R (R Z7002 u70 70) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z502,Z4821,(R Z7692 u94 94),Z502⟩,⟨Z1490,(R Z5551 u38 38),Z1490,Z1490⟩,⟨(R u113 Z2534 113),(R Z6484 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3521,(R (R Z7107 u10 10) u94 94),Z3521,Z3521⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4973 u76 76),(R Z7823 u104 104),(R (R Z722 u70 70) u94 94)⟩,⟨(R Z1763 u106 106),(R Z5765 u36 36),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u63 Z2826 63),(R Z6684 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3733,Z7215,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4163 u106 106),Z7422,(R u65 Z28 65)⟩,⟨Z1075,(R Z5160 u38 38),Z1075,Z1075⟩,⟨Z2108,(R (R Z6096 u70 70) u118 118),Z2108,Z2108⟩,⟨(R u63 Z3140 63),(R Z6912 u70 70),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z249,(R Z4621 u106 106),(R Z7632 u118 118),Z249⟩,⟨Z1323,(R (R (R Z5274 u20 20) u36 36) u84 84),Z1323,Z1323⟩,⟨(R u48 Z2352 48),Z6264,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3319,(R (R Z7028 u70 70) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z551 79),(R Z4873 u38 38),(R (R Z7720 u94 94) u116 116),(R u79 Z551 79)⟩,⟨Z1513,(R Z5619 u38 38),Z1513,Z1513⟩,⟨(R u113 Z2575 113),(R (R Z6528 u94 94) u118 118),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3585,(R (R (R Z7126 u10 10) u94 94) u118 118),Z3585,Z3585⟩⟩,⟨⟨(R u79 Z750 79),(R Z5011 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1814,(R Z5808 u38 38),Z1814,Z1814⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R Z6729 u70 70) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,⟨Z3774,(R (R Z7241 u94 94) u104 104),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4212 u20 20) u84 84),(R Z7443 u94 94),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R Z5214 u20 20) u84 84),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨(R Z2158 u10 10),(R Z6140 u10 10),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3186,(R Z6945 u70 70),Z3186,Z3186⟩⟩,⟨⟨(R u79 Z335 79),Z4754,Z7652,(R u79 Z335 79)⟩,⟨Z1364,(R (R Z5300 u20 20) u84 84),Z1364,Z1364⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z6324 u104 104),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨Z3373,(R (R Z7051 u10 10) u118 118),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z620 15),(R Z4909 u76 76),(R Z7750 u104 104),(R u15 Z620 15)⟩,⟨Z1606,Z5686,Z1606,Z1606⟩,⟨(R u113 Z2636 113),Z6580,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3632,(R Z7144 u10 10),Z3632,Z3632⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5048 u76 76),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R Z1894 u38 38),(R Z5956 u70 70),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2958 113),Z6767,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3830,Z7267,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4242 u20 20) u84 84),(R Z7473 u104 104),(R u65 Z128 65)⟩,⟨Z1260,(R (R Z5234 u20 20) u84 84),Z1260,Z1260⟩,⟨Z2238,Z6182,Z2238,Z2238⟩,⟨(R (R Z3229 u94 94) u118 118),(R (R Z6980 u70 70) u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z406,(R (R (R Z4775 u20 20) u38 38) u84 84),(R Z7672 u104 104),Z406⟩,⟨Z1400,(R Z5523 u38 38),Z1400,Z1400⟩,⟨(R u49 Z2515 49),(R Z6424 u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3462,(R Z7074 u10 10),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4929 u20 20) u76 76) u84 84),(R (R Z7779 u104 104) u116 116),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5731,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6640 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3668,(R Z7163 u10 10),Z3668,Z3668⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5103,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z6020 u116 116),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R Z3016 u106 106),Z6828,(R Z3016 u106 106),(R Z3016 u106 106)⟩,⟨Z3879,(R Z7300 u104 104),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4091 u76 76),(R Z7363 u104 104),(R u1 Z14 1)⟩,⟨Z1023,(R Z5139 u38 38),Z1023,Z1023⟩,⟨(R u48 Z2039 48),(R Z6068 u70 70),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u124 (R Z3118 u116 116) 124),(R (R Z6893 u10 10) u70 70),(R u124 (R Z3118 u116 116) 124),(R u124 (R Z3118 u116 116) 124)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4480 u38 38),Z7596,(R u1 Z199 1)⟩,⟨Z1295,(R (R (R Z5259 u20 20) u38 38) u84 84),Z1295,Z1295⟩,⟨Z2338,(R Z6224 u116 116),Z2338,Z2338⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R Z7009 u70 70) u104 104),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4838,(R (R Z7698 u94 94) u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1494 u94 94),(R Z5556 u38 38),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2540 113),(R Z6494 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3536,(R Z7112 u10 10),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4984 u76 76) u106 106),(R (R Z7827 u104 104) u116 116),(R u15 Z731 15)⟩,⟨Z1785,(R (R Z5771 u36 36) u106 106),Z1785,Z1785⟩,⟨(R u127 Z2841 127),(R Z6696 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3756,(R Z7227 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4196 u20 20) u84 84),Z7426,(R u65 Z34 65)⟩,⟨Z1141,Z5171,Z1141,Z1141⟩,⟨(R Z2134 u106 106),(R Z6106 u10 10),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3154 127),(R (R Z6921 u70 70) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4689,(R Z7638 u94 94),(R (R Z270 u22 22) u38 38)⟩,⟨Z1330,(R (R (R Z5279 u20 20) u38 38) u84 84),Z1330,Z1330⟩,⟨(R u48 Z2361 48),Z6280,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3323,(R (R Z7036 u70 70) u118 118),Z3323,Z3323⟩⟩,⟨⟨(R Z562 u76 76),(R Z4883 u106 106),(R Z7726 u94 94),(R Z562 u76 76)⟩,⟨(R Z1522 u22 22),(R Z5653 u36 36),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2594,Z6540,Z2594,Z2594⟩,⟨Z3595,(R (R Z7130 u10 10) u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5020 u36 36) u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1848,(R Z5818 u106 106),Z1848,Z1848⟩,⟨(R u49 Z2927 49),(R (R Z6737 u10 10) u94 94),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3797,(R (R Z7246 u94 94) u118 118),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4217 u20 20) u38 38) u84 84),Z7448,(R u1 Z90 1)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5219 u20 20) u84 84),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2189,(R Z6150 u10 10),Z2189,Z2189⟩,⟨Z3192,(R Z6965 u70 70),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z344 79),Z4760,(R Z7658 u118 118),(R u79 Z344 79)⟩,⟨Z1371,(R (R Z5311 u20 20) u84 84),Z1371,Z1371⟩,⟨(R u48 Z2465 48),(R Z6338 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3380,(R (R Z7057 u10 10) u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4914 u76 76) u106 106),Z7754,(R u15 Z631 15)⟩,⟨(R Z1628 u24 24),Z5706,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6600,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3639,(R (R Z7150 u10 10) u118 118),Z3639,Z3639⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5060 u20 20) u84 84),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1901,Z5964,Z1901,Z1901⟩,⟨(R Z2986 u60 60),(R Z6786 u104 104),(R Z2986 u60 60),(R Z2986 u60 60)⟩,⟨Z3843,(R (R Z7275 u104 104) u116 116),Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4250 u20 20) u84 84),Z7569,Z141⟩,⟨Z1267,(R (R (R Z5238 u20 20) u38 38) u84 84),Z1267,Z1267⟩,⟨(R u48 Z2243 48),(R Z6190 u94 94),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u127 Z3249 127),(R (R Z6984 u70 70) u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4779 u20 20) u84 84),Z7678,(R u1 Z426 1)⟩,⟨(R (R Z1419 u20 20) u60 60),Z5531,(R (R Z1419 u20 20) u60 60),(R (R Z1419 u20 20) u60 60)⟩,⟨(R u49 Z2521 49),(R Z6440 u116 116),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3489,(R Z7081 u10 10),Z3489,Z3489⟩⟩,⟨⟨Z685,(R (R (R Z4934 u20 20) u76 76) u84 84),(R Z7797 u104 104),Z685⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5737 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R Z2750 u118 118),(R (R Z6648 u104 104) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3686,(R (R Z7168 u10 10) u118 118),Z3686,Z3686⟩⟩,⟨⟨(R u86 Z908 86),(R Z5108 u106 106),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R (R (R Z1976 u70 70) u104 104) u118 118),Z6028,(R (R (R Z1976 u70 70) u104 104) u118 118),(R (R (R Z1976 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z3037 63),(R (R Z6837 u94 94) u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3883,Z7333,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4121 u20 20) u84 84),(R Z7379 u104 104),(R u65 Z20 65)⟩,⟨(R Z1046 u22 22),Z5145,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2083,(R Z6078 u70 70),Z2083,Z2083⟩,⟨(R u124 (R Z3122 u116 116) 124),(R (R (R Z6898 u10 10) u70 70) u116 116),(R u124 (R Z3122 u116 116) 124),(R u124 (R Z3122 u116 116) 124)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4592 u38 38),(R Z7612 u104 104),(R u1 Z211 1)⟩,⟨Z1303,(R (R Z5263 u20 20) u84 84),Z1303,Z1303⟩,⟨Z2342,Z6232,Z2342,Z2342⟩,⟨(R u63 (R u48 Z3274 48) 63),(R (R Z7017 u70 70) u104 104),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4854,(R Z7707 u94 94),(R u15 Z513 15)⟩,⟨Z1499,(R Z5567 u106 106),Z1499,Z1499⟩,⟨(R u49 Z2544 49),(R (R Z6506 u94 94) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3559,(R Z7117 u10 10),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z742 79),(R Z4996 u76 76),(R (R Z7831 u104 104) u116 116),(R u79 Z742 79)⟩,⟨Z1797,(R (R Z5789 u38 38) u106 106),Z1797,Z1797⟩,⟨(R u127 Z2850 127),(R Z6706 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3761,(R Z7231 u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4201 u20 20) u84 84),(R Z7431 u116 116),(R u1 Z39 1)⟩,⟨(R u88 Z1156 88),Z5186,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2139,(R Z6118 u10 10),Z2139,Z2139⟩,⟨(R u127 Z3165 127),(R (R Z6929 u70 70) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4736 u76 76),(R Z7642 u94 94),(R u15 Z308 15)⟩,⟨(R Z1337 u94 94),(R (R Z5286 u20 20) u84 84),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2383,(R Z6288 u118 118),Z2383,Z2383⟩,⟨Z3327,(R (R Z7042 u10 10) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R Z586 u10 10),Z4891,(R (R Z7731 u94 94) u116 116),(R Z586 u10 10)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5657,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z6556,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3613,(R (R Z7134 u10 10) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z760 15),(R Z5030 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1866 u104 104),(R Z5840 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6744 u10 10),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3811,(R Z7254 u116 116),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4222 u20 20) u84 84),Z7463,(R u1 Z103 1)⟩,⟨Z1235,(R (R Z5224 u20 20) u84 84),Z1235,Z1235⟩,⟨(R Z2214 u47 47),(R (R Z6160 u10 10) u116 116),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3197,(R Z6970 u70 70),Z3197,Z3197⟩⟩,⟨⟨Z354,Z4765,Z7663,Z354⟩,⟨Z1388,(R Z5455 u38 38),Z1388,Z1388⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6348,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3432,(R Z7063 u10 10),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z645 79),(R Z4920 u76 76),(R Z7761 u118 118),(R u79 Z645 79)⟩,⟨(R u88 Z1649 88),(R Z5714 u36 36),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨Z2700,Z6616,Z2700,Z2700⟩,⟨Z3645,(R (R (R Z7155 u10 10) u104 104) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5064 u20 20) u38 38) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1912,(R Z5986 u94 94),Z1912,Z1912⟩,⟨Z2990,(R Z6818 u94 94),Z2990,Z2990⟩,⟨Z3849,(R Z7284 u116 116),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4324,Z7577,(R (R Z165 u20 20) u36 36)⟩,⟨Z1277,(R (R Z5244 u20 20) u84 84),Z1277,Z1277⟩,⟨(R u124 Z2276 124),Z6198,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u127 Z3253 127),(R (R Z6988 u70 70) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z441 65),Z4802,(R Z7682 u116 116),(R u65 Z441 65)⟩,⟨(R u124 Z1427 124),(R Z5535 u106 106),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u113 Z2526 113),Z6448,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3496,(R Z7099 u10 10),Z3496,Z3496⟩⟩,⟨⟨(R Z696 u10 10),(R Z4958 u76 76),(R Z7802 u104 104),(R Z696 u10 10)⟩,⟨Z1750,(R (R Z5753 u36 36) u38 38),Z1750,Z1750⟩,⟨(R Z2775 u22 22),Z6660,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3697,(R (R Z7172 u10 10) u118 118),Z3697,Z3697⟩⟩,⟨⟨Z935,Z5114,Z935,Z935⟩,⟨Z1989,(R Z6036 u70 70),Z1989,Z1989⟩,⟨(R u127 (R u124 Z3051 124) 127),(R Z6856 u104 104),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,⟨Z3980,Z7338,Z3980,Z3980⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4018,(R (R Z7346 u94 94) u104 104),(R u1 Z4 1)⟩,⟨Z961,(R Z5128 u36 36),Z961,Z961⟩,⟨Z2016,(R Z6050 u70 70),Z2016,Z2016⟩,⟨(R u124 Z3100 124),(R (R Z6867 u104 104) u118 118),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4400,(R (R Z7586 u94 94) u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨Z1286,(R (R Z5250 u20 20) u84 84),Z1286,Z1286⟩,⟨Z2313,(R Z6206 u104 104),Z2313,Z2313⟩,⟨(R u127 Z3258 127),(R Z6996 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4818,(R Z7687 u118 118),(R u65 Z452 65)⟩,⟨Z1455,(R Z5545 u36 36),Z1455,Z1455⟩,⟨(R u113 Z2531 113),(R Z6466 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3506,(R (R Z7104 u10 10) u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4970 u38 38) u76 76),(R (R Z7820 u104 104) u116 116),(R Z719 u70 70)⟩,⟨(R Z1760 u106 106),(R (R Z5760 u36 36) u38 38),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2806,(R Z6678 u116 116),Z2806,Z2806⟩,⟨Z3710,(R Z7186 u118 118),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4140,Z7413,(R u65 Z25 65)⟩,⟨(R u86 Z1057 86),(R Z5154 u36 36),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2102,(R (R Z6090 u70 70) u116 116),Z2102,Z2102⟩,⟨(R u63 Z3128 63),(R Z6908 u70 70),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4617 u38 38),(R Z7617 u104 104),(R u65 Z238 65)⟩,⟨Z1317,(R (R (R (R Z5270 u20 20) u36 36) u84 84) u106 106),Z1317,Z1317⟩,⟨Z2348,Z6254,Z2348,Z2348⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7022 u70 70),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4863 u36 36),(R (R (R Z7715 u94 94) u104 104) u116 116),(R u15 Z525 15)⟩,⟨Z1507,Z5597,Z1507,Z1507⟩,⟨(R u49 Z2549 49),(R (R Z6522 u94 94) u116 116),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3575,(R (R Z7123 u10 10) u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z747 79),(R Z5006 u76 76),(R Z7847 u116 116),(R u79 Z747 79)⟩,⟨Z1811,(R (R Z5799 u38 38) u106 106),Z1811,Z1811⟩,⟨Z2871,(R Z6719 u70 70),Z2871,Z2871⟩,⟨Z3767,Z7237,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4209 u20 20) u84 84),(R Z7439 u94 94),(R u65 Z64 65)⟩,⟨Z1168,(R (R Z5211 u20 20) u84 84),Z1168,Z1168⟩,⟨Z2148,(R Z6130 u10 10),Z2148,Z2148⟩,⟨Z3183,(R Z6938 u70 70),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z328 79),(R Z4748 u76 76),Z7648,(R u79 Z328 79)⟩,⟨Z1349,(R (R (R Z5293 u20 20) u84 84) u106 106),Z1349,Z1349⟩,⟨(R (R Z2397 u106 106) u112 112),Z6310,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3357,(R Z7048 u10 10),Z3357,Z3357⟩⟩,⟨⟨(R Z591 u10 10),(R Z4906 u76 76),Z7743,(R Z591 u10 10)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5677 u38 38),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2633 113),Z6566,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3618,(R Z7140 u10 10),Z3618,Z3618⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z5039 u76 76) u106 106),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1871,Z5914,Z1871,Z1871⟩,⟨(R u113 Z2953 113),(R Z6753 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3823,(R Z7262 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4232 u20 20) u84 84),(R Z7470 u104 104),(R u65 Z118 65)⟩,⟨Z1256,(R (R Z5229 u20 20) u84 84),Z1256,Z1256⟩,⟨Z2230,Z6170,Z2230,Z2230⟩,⟨(R (R Z3225 u94 94) u118 118),(R (R Z6975 u70 70) u104 104),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4772 u20 20) u84 84),(R Z7669 u104 104),(R u88 Z385 88)⟩,⟨Z1394,(R Z5512 u38 38),Z1394,Z1394⟩,⟨(R u49 Z2511 49),Z6410,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3456,(R Z7070 u10 10),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4926 u20 20) u76 76) u84 84),(R Z7769 u104 104),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5724 u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2718 49),(R Z6629 u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3663,(R (R Z7160 u10 10) u116 116),Z3663,Z3663⟩⟩,⟨⟨Z864,(R (R Z5070 u20 20) u84 84),Z864,Z864⟩,⟨Z1923,(R Z6004 u104 104),Z1923,Z1923⟩,⟨(R u124 Z3004 124),Z6825,(R u124 Z3004 124),(R u124 Z3004 124)⟩,⟨Z3873,Z7295,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4055 u20 20) u76 76) u84 84),Z7354,(R u1 Z8 1)⟩,⟨(R Z966 u84 84),Z5135,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2028 u104 104),(R (R Z6060 u70 70) u94 94),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u124 Z3110 124),(R (R Z6889 u10 10) u70 70),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z4420,Z7592,(R (R Z192 u76 76) u84 84)⟩,⟨Z1290,(R (R Z5255 u20 20) u84 84),Z1290,Z1290⟩,⟨Z2327,Z6216,Z2327,Z2327⟩,⟨(R u127 Z3263 127),(R Z7004 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4823,(R (R Z7694 u94 94) u116 116),(R Z506 u76 76)⟩,⟨Z1491,(R (R Z5552 u38 38) u106 106),Z1491,Z1491⟩,⟨(R u113 Z2535 113),(R Z6486 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3522,(R Z7108 u10 10),Z3522,Z3522⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),(R Z4976 u76 76),(R (R Z7824 u104 104) u116 116),(R (R Z723 u70 70) u94 94)⟩,⟨Z1765,(R Z5767 u36 36),Z1765,Z1765⟩,⟨(R u127 Z2834 127),Z6686,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3735,(R Z7216 u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4164 u106 106),(R Z7423 u94 94),(R u65 Z30 65)⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z5164 u38 38),(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R Z2130 u106 106),(R Z6098 u70 70),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3151 127),(R (R Z6914 u70 70) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z258,(R Z4652 u106 106),(R Z7633 u94 94),Z258⟩,⟨Z1324,(R (R (R Z5276 u20 20) u36 36) u84 84),Z1324,Z1324⟩,⟨Z2355,(R Z6266 u104 104),Z2355,Z2355⟩,⟨Z3320,(R Z7030 u70 70),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z555 79),(R Z4876 u106 106),(R Z7723 u94 94),(R u79 Z555 79)⟩,⟨Z1516,(R Z5625 u106 106),Z1516,Z1516⟩,⟨(R u113 Z2576 113),(R Z6532 u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3587,(R (R Z7127 u10 10) u94 94),Z3587,Z3587⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1815,(R Z5810 u38 38),Z1815,Z1815⟩,⟨Z2912,(R Z6733 u10 10),Z2912,Z2912⟩,⟨Z3793,(R Z7243 u94 94),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4213 u20 20) u36 36) u84 84),Z7445,(R u65 Z71 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R (R (R Z5215 u20 20) u84 84) u106 106),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2159 u10 10),(R (R Z6144 u10 10) u104 104),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3189,(R Z6959 u70 70),Z3189,Z3189⟩⟩,⟨⟨(R u79 Z340 79),Z4755,(R Z7653 u104 104),(R u79 Z340 79)⟩,⟨Z1367,(R (R Z5302 u20 20) u84 84),Z1367,Z1367⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6328,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3375,(R Z7052 u10 10),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z621 15),(R Z4910 u76 76),(R (R Z7751 u104 104) u116 116),(R u15 Z621 15)⟩,⟨Z1618,(R Z5690 u106 106),Z1618,Z1618⟩,⟨(R Z2645 u116 116),Z6588,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3633,(R (R Z7145 u10 10) u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z786 79),(R Z5050 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1896 u38 38),(R Z5958 u10 10),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2961,Z6781,Z2961,Z2961⟩,⟨Z3831,(R Z7272 u104 104),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4243 u20 20) u84 84),(R Z7488 u118 118),(R u65 Z129 65)⟩,⟨Z1262,(R (R Z5235 u20 20) u84 84),Z1262,Z1262⟩,⟨Z2240,Z6184,Z2240,Z2240⟩,⟨(R u63 Z3237 63),(R Z6981 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4776 u20 20) u84 84),Z7673,(R u1 Z420 1)⟩,⟨Z1406,(R Z5525 u106 106),Z1406,Z1406⟩,⟨(R u49 Z2518 49),Z6428,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3465,(R (R Z7075 u10 10) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z669,(R (R (R (R Z4930 u20 20) u76 76) u84 84) u106 106),(R (R Z7780 u104 104) u118 118),Z669⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5732 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),(R (R Z6642 u104 104) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3670,(R (R Z7165 u10 10) u118 118),Z3670,Z3670⟩⟩,⟨⟨(R Z888 u20 20),Z5104,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R (R Z1973 u70 70) u104 104) u118 118),(R Z6022 u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118),(R (R (R Z1973 u70 70) u104 104) u118 118)⟩,⟨Z3018,(R Z6829 u94 94),Z3018,Z3018⟩,⟨Z3880,Z7320,Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4096 u76 76) u106 106),Z7365,(R u1 Z15 1)⟩,⟨Z1038,Z5140,Z1038,Z1038⟩,⟨Z2040,(R Z6070 u70 70),Z2040,Z2040⟩,⟨(R u124 (R Z3119 u116 116) 124),(R (R (R Z6894 u10 10) u70 70) u104 104),(R u124 (R Z3119 u116 116) 124),(R u124 (R Z3119 u116 116) 124)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4525 u106 106),(R Z7598 u104 104),(R u1 Z200 1)⟩,⟨Z1297,(R (R Z5260 u20 20) u84 84),Z1297,Z1297⟩,⟨Z2339,(R Z6226 u118 118),Z2339,Z2339⟩,⟨(R u63 Z3268 63),(R Z7011 u70 70),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4851,(R Z7700 u94 94),(R Z510 u106 106)⟩,⟨(R Z1495 u94 94),(R Z5558 u38 38),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2541,(R Z6496 u94 94),Z2541,Z2541⟩,⟨Z3542,(R Z7113 u10 10),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z732 15),(R Z4991 u76 76),(R (R Z7828 u104 104) u118 118),(R u15 Z732 15)⟩,⟨(R Z1788 u36 36),(R (R Z5773 u36 36) u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2846 127),Z6700,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3758,Z7228,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4197 u20 20) u84 84),(R Z7427 u104 104),Z35⟩,⟨Z1142,(R Z5172 u106 106),Z1142,Z1142⟩,⟨Z2135,(R Z6108 u10 10),Z2135,Z2135⟩,⟨(R u127 Z3162 127),(R Z6924 u70 70),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4705,(R Z7639 u94 94),(R (R Z271 u22 22) u38 38)⟩,⟨Z1334,(R (R (R Z5282 u20 20) u38 38) u84 84),Z1334,Z1334⟩,⟨(R u48 Z2364 48),(R Z6282 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3324,(R Z7038 u10 10),Z3324,Z3324⟩⟩,⟨⟨Z573,(R Z4884 u106 106),(R (R Z7727 u94 94) u116 116),Z573⟩,⟨(R Z1524 u22 22),(R Z5654 u38 38),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u49 Z2595 49),(R Z6544 u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3596,(R Z7131 u10 10),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z755 79),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1853,Z5825,Z1853,Z1853⟩,⟨(R u49 Z2929 49),(R Z6738 u10 10),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3799,(R Z7247 u94 94),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4218 u20 20) u38 38) u84 84),Z7453,(R u1 Z91 1)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R (R Z5221 u20 20) u84 84),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2191,(R Z6152 u10 10),Z2191,Z2191⟩,⟨Z3194,(R Z6966 u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z346 79),(R Z4761 u106 106),(R Z7660 u104 104),(R u79 Z346 79)⟩,⟨Z1375,Z5430,Z1375,Z1375⟩,⟨(R u48 Z2468 48),(R Z6340 u116 116),(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3392,(R Z7058 u10 10),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z632 15),(R Z4915 u76 76),Z7758,(R u15 Z632 15)⟩,⟨Z1629,(R (R Z5708 u36 36) u38 38),Z1629,Z1629⟩,⟨(R (R (R Z2671 u20 20) u36 36) u60 60),(R Z6604 u104 104),(R (R (R Z2671 u20 20) u36 36) u60 60),(R (R (R Z2671 u20 20) u36 36) u60 60)⟩,⟨Z3641,(R (R Z7152 u10 10) u104 104),Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5061 u20 20) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1905,Z5970,Z1905,Z1905⟩,⟨(R Z2987 u60 60),Z6806,(R Z2987 u60 60),(R Z2987 u60 60)⟩,⟨Z3845,(R (R Z7276 u104 104) u118 118),Z3845,Z3845⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4251 u20 20) u84 84),(R Z7571 u104 104),Z146⟩,⟨Z1268,(R (R Z5239 u20 20) u84 84),Z1268,Z1268⟩,⟨Z2246,(R Z6192 u94 94),Z2246,Z2246⟩,⟨(R u127 Z3250 127),(R (R (R Z6985 u70 70) u94 94) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4781 u20 20) u84 84),(R Z7679 u116 116),(R u65 Z434 65)⟩,⟨(R (R Z1420 u20 20) u60 60),(R Z5532 u36 36),(R (R Z1420 u20 20) u60 60),(R (R Z1420 u20 20) u60 60)⟩,⟨(R u49 Z2522 49),(R Z6442 u118 118),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3491,(R (R Z7096 u10 10) u94 94),Z3491,Z3491⟩⟩,⟨⟨Z691,(R (R (R Z4936 u20 20) u76 76) u84 84),(R Z7798 u104 104),Z691⟩,⟨(R (R Z1735 u36 36) u38 38),Z5740,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2755,(R Z6650 u104 104),Z2755,Z2755⟩,⟨Z3688,(R Z7169 u10 10),Z3688,Z3688⟩⟩,⟨⟨(R Z914 u84 84),Z5109,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1977,(R (R Z6030 u10 10) u70 70),Z1977,Z1977⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6841 u104 104),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,⟨Z3884,Z7334,Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4122 u20 20) u84 84),(R (R Z7381 u104 104) u118 118),(R u65 Z21 65)⟩,⟨(R Z1048 u22 22),Z5147,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2084,(R Z6080 u70 70),Z2084,Z2084⟩,⟨(R u124 (R Z3123 u116 116) 124),(R (R (R Z6899 u10 10) u70 70) u118 118),(R u124 (R Z3123 u116 116) 124),(R u124 (R Z3123 u116 116) 124)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4593 u38 38) u106 106),(R Z7613 u104 104),(R u1 Z213 1)⟩,⟨Z1306,(R (R Z5265 u20 20) u84 84),Z1306,Z1306⟩,⟨Z2343,Z6234,Z2343,Z2343⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R Z7018 u70 70) u104 104),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u15 Z517 15),Z4856,(R (R Z7709 u94 94) u116 116),(R u15 Z517 15)⟩,⟨Z1501,(R Z5569 u106 106),Z1501,Z1501⟩,⟨(R u49 Z2545 49),(R (R Z6508 u94 94) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3560,(R (R Z7118 u10 10) u94 94),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z743 79),(R Z5001 u76 76),(R (R Z7832 u104 104) u118 118),(R u79 Z743 79)⟩,⟨Z1798,(R Z5791 u38 38),Z1798,Z1798⟩,⟨(R u127 Z2852 127),(R Z6708 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3762,Z7233,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4203 u20 20) u84 84),(R Z7432 u118 118),(R u1 Z41 1)⟩,⟨(R u88 Z1158 88),Z5191,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2141,(R Z6120 u10 10),Z2141,Z2141⟩,⟨(R u127 Z3166 127),(R (R Z6930 u70 70) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4737 u76 76),Z7644,(R u15 Z309 15)⟩,⟨(R Z1339 u94 94),(R (R Z5287 u20 20) u84 84),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2384,Z6290,Z2384,Z2384⟩,⟨Z3328,(R Z7043 u10 10),Z3328,Z3328⟩⟩,⟨⟨(R Z587 u10 10),Z4895,(R (R Z7732 u94 94) u118 118),(R Z587 u10 10)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5660,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2606 49),(R Z6558 u116 116),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3614,(R (R Z7135 u10 10) u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z761 15),(R Z5031 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5842 u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u113 Z2943 113),(R (R Z6746 u10 10) u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3813,(R Z7255 u118 118),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4224 u20 20) u84 84),(R Z7465 u116 116),(R u1 Z104 1)⟩,⟨Z1241,(R (R (R Z5225 u20 20) u36 36) u84 84),Z1241,Z1241⟩,⟨Z2217,(R (R Z6162 u10 10) u118 118),Z2217,Z2217⟩,⟨Z3200,(R (R Z6971 u70 70) u94 94),Z3200,Z3200⟩⟩,⟨⟨Z364,Z4767,(R Z7664 u116 116),Z364⟩,⟨Z1389,(R Z5457 u106 106),Z1389,Z1389⟩,⟨(R u48 (R Z2478 u47 47) 48),Z6402,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,⟨Z3434,(R Z7064 u10 10),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4922 u20 20) u76 76) u84 84),Z7762,(R u79 Z646 79)⟩,⟨(R Z1655 u94 94),(R Z5716 u36 36),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2701 49),(R Z6618 u116 116),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3647,(R (R (R Z7156 u10 10) u104 104) u118 118),Z3647,Z3647⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5065 u20 20) u84 84),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1918,Z5996,Z1918,Z1918⟩,⟨(R Z2991 u60 60),Z6819,(R Z2991 u60 60),(R Z2991 u60 60)⟩,⟨Z3854,(R Z7285 u118 118),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4372,(R Z7578 u94 94),(R (R Z166 u20 20) u36 36)⟩,⟨Z1280,(R (R Z5246 u20 20) u84 84),Z1280,Z1280⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z6200,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3254 127),(R (R (R Z6989 u70 70) u94 94) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4810,(R Z7683 u118 118),(R u65 Z446 65)⟩,⟨(R u124 Z1433 124),Z5536,(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u113 Z2527 113),(R Z6450 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3498,(R (R Z7100 u10 10) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R Z697 u10 10),(R Z4963 u76 76),Z7803,(R Z697 u10 10)⟩,⟨Z1751,(R (R (R Z5754 u36 36) u38 38) u106 106),Z1751,Z1751⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6664 u116 116),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3703,Z7176,Z3703,Z3703⟩⟩,⟨⟨Z936,Z5115,Z936,Z936⟩,⟨Z1990,(R Z6038 u70 70),Z1990,Z1990⟩,⟨(R u127 Z3057 127),(R Z6863 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨(R (R Z3981 u20 20) u84 84),Z7339,(R (R Z3981 u20 20) u84 84),(R (R Z3981 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4024 u106 106),(R Z7348 u94 94),(R u1 Z5 1)⟩,⟨Z963,(R Z5129 u38 38),Z963,Z963⟩,⟨(R Z2024 u104 104),(R Z6052 u70 70),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u124 Z3101 124),(R Z6868 u104 104),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z189 u76 76),Z4404,(R Z7587 u94 94),(R Z189 u76 76)⟩,⟨Z1287,(R (R (R Z5251 u20 20) u84 84) u106 106),Z1287,Z1287⟩,⟨(R Z2318 u47 47),(R Z6208 u104 104),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R u127 Z3259 127),(R (R Z6999 u70 70) u118 118),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z455,(R Z4819 u106 106),(R (R Z7690 u94 94) u104 104),Z455⟩,⟨Z1470,(R Z5546 u36 36),Z1470,Z1470⟩,⟨(R u113 Z2532 113),Z6474,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3517,(R (R Z7105 u10 10) u118 118),Z3517,Z3517⟩⟩,⟨⟨(R Z720 u94 94),(R Z4971 u76 76),(R (R Z7821 u104 104) u118 118),(R Z720 u94 94)⟩,⟨Z1761,(R (R Z5761 u36 36) u106 106),Z1761,Z1761⟩,⟨(R u63 Z2814 63),(R Z6680 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3718,Z7190,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4156 u38 38),Z7415,(R u65 Z26 65)⟩,⟨(R u86 Z1058 86),(R Z5156 u36 36),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2104,(R (R Z6092 u70 70) u116 116),Z2104,Z2104⟩,⟨(R u63 Z3137 63),(R Z6909 u70 70),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4619 u38 38),Z7623,(R u65 Z239 65)⟩,⟨Z1318,(R (R (R Z5271 u20 20) u36 36) u84 84),Z1318,Z1318⟩,⟨(R u48 Z2349 48),Z6256,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3317,(R (R Z7025 u70 70) u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z531 15),(R Z4865 u36 36),(R (R (R Z7716 u94 94) u104 104) u118 118),(R u15 Z531 15)⟩,⟨Z1510,(R Z5599 u38 38),Z1510,Z1510⟩,⟨(R u49 Z2550 49),(R (R Z6524 u94 94) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3579,(R (R Z7124 u10 10) u94 94),Z3579,Z3579⟩⟩,⟨⟨(R u79 Z748 79),(R Z5007 u76 76),(R (R Z7852 u116 116) u118 118),(R u79 Z748 79)⟩,⟨Z1812,(R (R Z5801 u38 38) u106 106),Z1812,Z1812⟩,⟨(R Z2883 u24 24),(R (R Z6720 u70 70) u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3769,(R Z7238 u94 94),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4210 u20 20) u84 84),(R Z7440 u94 94),(R u65 Z65 65)⟩,⟨Z1181,(R (R (R Z5212 u20 20) u36 36) u84 84),Z1181,Z1181⟩,⟨Z2150,(R Z6132 u10 10),Z2150,Z2150⟩,⟨Z3184,(R (R Z6939 u70 70) u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4751 u20 20) u84 84),(R Z7649 u116 116),(R u79 Z331 79)⟩,⟨Z1350,(R (R (R Z5295 u20 20) u84 84) u106 106),Z1350,Z1350⟩,⟨(R Z2398 u112 112),Z6312,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3359,(R Z7049 u10 10),Z3359,Z3359⟩⟩,⟨⟨Z618,(R Z4907 u76 76),(R Z7748 u104 104),Z618⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5679 u38 38),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z6568,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3619,(R Z7141 u10 10),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5041 u76 76) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1885,(R Z5942 u116 116),Z1885,Z1885⟩,⟨(R u113 Z2955 113),(R Z6757 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3826,(R Z7263 u118 118),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4236 u20 20) u84 84),(R (R Z7471 u104 104) u116 116),(R u65 Z126 65)⟩,⟨Z1257,(R (R Z5230 u20 20) u84 84),Z1257,Z1257⟩,⟨Z2231,Z6174,Z2231,Z2231⟩,⟨(R (R Z3227 u94 94) u118 118),(R Z6977 u70 70),(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4773 u20 20) u84 84),(R (R Z7670 u104 104) u116 116),(R u88 Z396 88)⟩,⟨Z1395,Z5520,Z1395,Z1395⟩,⟨(R u49 Z2512 49),Z6412,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3458,(R (R Z7071 u10 10) u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R (R Z4927 u20 20) u36 36) u76 76) u84 84),(R Z7776 u104 104),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5725 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R Z6632 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3665,(R (R Z7161 u10 10) u118 118),Z3665,Z3665⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R (R Z5072 u20 20) u84 84),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1955,Z6008,Z1955,Z1955⟩,⟨(R u124 Z3006 124),(R Z6826 u116 116),(R u124 Z3006 124),(R u124 Z3006 124)⟩,⟨Z3874,Z7297,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4056 u20 20) u76 76) u84 84),(R Z7355 u104 104),(R u1 Z9 1)⟩,⟨(R Z967 u84 84),Z5137,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2029,(R Z6062 u70 70),Z2029,Z2029⟩,⟨(R u124 Z3113 124),(R (R (R Z6890 u10 10) u70 70) u94 94),(R u124 Z3113 124),(R u124 Z3113 124)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4444 u106 106),(R Z7594 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z1292,(R (R Z5257 u20 20) u84 84),Z1292,Z1292⟩,⟨Z2329,Z6220,Z2329,Z2329⟩,⟨Z3264,(R (R Z7006 u70 70) u116 116),Z3264,Z3264⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4825,(R (R Z7695 u94 94) u118 118),(R (R Z507 u76 76) u106 106)⟩,⟨Z1492,(R Z5553 u38 38),Z1492,Z1492⟩,⟨(R u113 Z2537 113),(R Z6488 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3524,(R Z7109 u10 10),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z726 15),(R Z4978 u76 76),(R (R Z7825 u104 104) u118 118),(R u15 Z726 15)⟩,⟨Z1782,(R (R Z5768 u36 36) u106 106),Z1782,Z1782⟩,⟨(R u127 Z2837 127),(R Z6690 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3739,(R Z7220 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4172,Z7424,(R u65 Z31 65)⟩,⟨(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118),(R Z5165 u106 106),(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118),(R (R (R u86 (R Z1127 u70 70) 86) u94 94) u118 118)⟩,⟨(R Z2131 u106 106),(R Z6100 u70 70),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3152 127),(R (R Z6915 u70 70) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4653 u106 106),(R Z7634 u94 94),(R Z268 u22 22)⟩,⟨Z1328,(R (R (R Z5277 u20 20) u38 38) u84 84),Z1328,Z1328⟩,⟨Z2358,Z6272,Z2358,Z2358⟩,⟨Z3321,(R (R (R Z7034 u70 70) u116 116) u118 118),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z556 79),Z4877,(R (R Z7724 u94 94) u116 116),(R u79 Z556 79)⟩,⟨Z1519,(R Z5632 u106 106),Z1519,Z1519⟩,⟨(R u113 Z2577 113),Z6536,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3589,(R Z7128 u10 10),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,(R Z5815 u38 38),Z1817,Z1817⟩,⟨(R u49 Z2920 49),(R Z6735 u10 10),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3794,(R Z7244 u94 94),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R (R Z4215 u20 20) u36 36) u84 84),(R Z7446 u104 104),(R Z87 u70 70)⟩,⟨(R u88 Z1218 88),(R (R Z5216 u20 20) u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2161 u10 10),(R Z6146 u10 10),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3190,(R (R Z6960 u70 70) u94 94),Z3190,Z3190⟩⟩,⟨⟨(R u79 Z341 79),Z4756,Z7655,(R u79 Z341 79)⟩,⟨Z1369,(R (R Z5304 u20 20) u84 84),Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6330,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3376,(R Z7055 u10 10),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4911 u36 36) u76 76),(R (R Z7752 u104 104) u118 118),(R u15 Z622 15)⟩,⟨Z1619,(R Z5692 u106 106),Z1619,Z1619⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z6592 u116 116),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3635,(R Z7147 u10 10),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z5058 u20 20) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1899,(R Z5960 u10 10),Z1899,Z1899⟩,⟨Z2965,(R Z6782 u94 94),Z2965,Z2965⟩,⟨Z3832,(R Z7273 u104 104),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4244 u20 20) u84 84),(R Z7567 u94 94),(R u65 Z130 65)⟩,⟨Z1264,(R (R Z5236 u20 20) u84 84),Z1264,Z1264⟩,⟨Z2241,Z6186,Z2241,Z2241⟩,⟨(R u63 (R Z3247 u47 47) 63),(R (R Z6982 u70 70) u94 94),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z4777 u20 20) u84 84) u106 106),Z7674,(R u1 Z423 1)⟩,⟨(R (R Z1416 u20 20) u60 60),Z5526,(R (R Z1416 u20 20) u60 60),(R (R Z1416 u20 20) u60 60)⟩,⟨(R u49 Z2519 49),Z6430,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3467,(R (R Z7079 u10 10) u116 116),Z3467,Z3467⟩⟩,⟨⟨Z671,(R (R (R Z4931 u20 20) u76 76) u84 84),(R Z7781 u104 104),Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5733 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),(R (R Z6644 u104 104) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3680,(R Z7166 u10 10),Z3680,Z3680⟩⟩,⟨⟨(R Z889 u22 22),(R Z5105 u36 36),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R (R (R Z1974 u70 70) u104 104) u118 118),(R Z6024 u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118),(R (R (R Z1974 u70 70) u104 104) u118 118)⟩,⟨(R u63 Z3030 63),(R (R Z6832 u94 94) u104 104),(R u63 Z3030 63),(R u63 Z3030 63)⟩,⟨Z3881,Z7331,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4098 u76 76),(R Z7370 u104 104),(R u1 Z18 1)⟩,⟨(R Z1044 u22 22),(R Z5141 u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u48 Z2050 48),(R Z6072 u70 70),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u124 Z3120 124),(R (R Z6895 u10 10) u70 70),(R u124 Z3120 124),(R u124 Z3120 124)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4527 u106 106),Z7604,(R u1 Z201 1)⟩,⟨Z1299,(R (R (R Z5261 u20 20) u84 84) u106 106),Z1299,Z1299⟩,⟨Z2340,(R Z6228 u118 118),Z2340,Z2340⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R Z7013 u70 70) u116 116),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4852 u106 106),(R (R Z7702 u94 94) u116 116),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1496 u94 94),Z5565,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2542 49),(R Z6504 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3553,(R (R Z7115 u10 10) u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4992 u36 36) u76 76),(R Z7829 u104 104),(R u15 Z735 15)⟩,⟨(R Z1789 u36 36),(R Z5778 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2847 127),(R (R Z6702 u116 116) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3759,Z7229,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4199 u20 20) u84 84),Z7429,(R u1 Z36 1)⟩,⟨(R Z1153 u24 24),(R Z5173 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2137,(R Z6110 u10 10),Z2137,Z2137⟩,⟨(R u127 Z3163 127),(R (R Z6925 u70 70) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4733 u76 76),(R (R Z7640 u94 94) u116 116),(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1335 u94 94),(R (R (R Z5284 u20 20) u38 38) u84 84),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2367,(R Z6284 u116 116),Z2367,Z2367⟩,⟨Z3325,(R Z7040 u10 10),Z3325,Z3325⟩⟩,⟨⟨Z574,(R Z4886 u106 106),(R (R Z7728 u94 94) u118 118),Z574⟩,⟨(R Z1525 u22 22),Z5655,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2596 49),Z6546,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3602,(R Z7132 u10 10),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5028 u38 38) u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1859,Z5836,Z1859,Z1859⟩,⟨(R u49 Z2930 49),(R (R Z6741 u10 10) u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3800,(R Z7250 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4219 u20 20) u38 38) u84 84),(R Z7454 u104 104),(R u1 Z92 1)⟩,⟨(R u88 Z1228 88),(R (R Z5222 u20 20) u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2203,(R Z6156 u10 10),Z2203,Z2203⟩,⟨Z3195,(R (R Z6968 u70 70) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z349,Z4762,Z7661,Z349⟩,⟨Z1376,Z5451,Z1376,Z1376⟩,⟨(R u48 (R Z2475 u47 47) 48),(R Z6342 u118 118),(R u48 (R Z2475 u47 47) 48),(R u48 (R Z2475 u47 47) 48)⟩,⟨Z3395,(R (R Z7061 u10 10) u104 104),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z633 15),(R Z4916 u76 76),Z7759,(R u15 Z633 15)⟩,⟨(R Z1630 u24 24),(R Z5709 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R (R Z2672 u20 20) u36 36) u60 60),Z6608,(R (R (R Z2672 u20 20) u36 36) u60 60),(R (R (R Z2672 u20 20) u36 36) u60 60)⟩,⟨Z3642,(R (R Z7153 u10 10) u104 104),Z3642,Z3642⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5062 u20 20) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1906,Z5978,Z1906,Z1906⟩,⟨(R Z2988 u60 60),(R Z6811 u104 104),(R Z2988 u60 60),(R Z2988 u60 60)⟩,⟨Z3847,(R Z7277 u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4252 u20 20) u84 84),Z7573,Z152⟩,⟨Z1273,(R (R (R Z5240 u20 20) u84 84) u106 106),Z1273,Z1273⟩,⟨(R u48 Z2249 48),Z6194,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3251 127),(R (R Z6986 u70 70) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4783 u20 20) u84 84),(R Z7680 u118 118),(R u65 Z437 65)⟩,⟨Z1421,(R Z5533 u38 38),Z1421,Z1421⟩,⟨(R u49 Z2524 49),(R Z6444 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3493,(R Z7097 u10 10),Z3493,Z3493⟩⟩,⟨⟨(R Z693 u10 10),(R Z4952 u76 76),(R (R Z7800 u104 104) u116 116),(R Z693 u10 10)⟩,⟨(R Z1736 u36 36),Z5744,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2764,(R Z6652 u104 104),Z2764,Z2764⟩,⟨Z3690,(R (R (R Z7170 u10 10) u116 116) u118 118),Z3690,Z3690⟩⟩,⟨⟨Z917,Z5110,Z917,Z917⟩,⟨Z1978,(R (R Z6032 u10 10) u70 70),Z1978,Z1978⟩,⟨(R u127 (R u124 Z3049 124) 127),Z6843,(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩,⟨Z3885,Z7335,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4123 u20 20) u84 84),(R Z7382 u104 104),(R u65 Z22 65)⟩,⟨(R u86 Z1051 86),(R Z5149 u36 36),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2095,(R Z6082 u70 70),Z2095,Z2095⟩,⟨Z3124,(R (R Z6900 u10 10) u70 70),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z232 65),(R Z4600 u38 38),(R Z7614 u104 104),(R u65 Z232 65)⟩,⟨(R Z1309 u10 10),(R (R Z5267 u20 20) u84 84),(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨Z2344,Z6242,Z2344,Z2344⟩,⟨(R u127 Z3292 127),(R (R (R Z7019 u70 70) u104 104) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4858,(R (R Z7712 u94 94) u104 104),(R u15 Z518 15)⟩,⟨Z1503,(R Z5571 u106 106),Z1503,Z1503⟩,⟨(R u49 Z2546 49),(R Z6512 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3561,(R (R Z7119 u10 10) u94 94),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z5002 u36 36) u76 76),(R Z7843 u116 116),(R u79 Z744 79)⟩,⟨Z1799,(R Z5793 u38 38),Z1799,Z1799⟩,⟨Z2855,(R Z6710 u118 118),Z2855,Z2855⟩,⟨Z3763,Z7234,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4204 u20 20) u84 84),(R Z7434 u94 94),(R u1 Z42 1)⟩,⟨(R u88 Z1159 88),(R (R Z5208 u20 20) u84 84),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2142,(R Z6122 u10 10),Z2142,Z2142⟩,⟨Z3175,(R Z6933 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z315 15),(R Z4740 u76 76),(R Z7645 u104 104),(R u15 Z315 15)⟩,⟨(R Z1340 u94 94),(R (R Z5289 u20 20) u84 84),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2394,Z6292,Z2394,Z2394⟩,⟨Z3351,(R Z7044 u10 10),Z3351,Z3351⟩⟩,⟨⟨(R Z588 u10 10),Z4897,(R Z7734 u104 104),(R Z588 u10 10)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5664 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2609 49),(R Z6560 u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3615,(R Z7136 u10 10),Z3615,Z3615⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z5033 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R Z1868 u116 116),(R Z5844 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u113 Z2946 113),(R Z6747 u10 10),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3814,Z7257,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4225 u20 20) u84 84) u106 106),(R Z7466 u118 118),(R u65 Z115 65)⟩,⟨Z1242,(R (R (R Z5226 u20 20) u38 38) u84 84),Z1242,Z1242⟩,⟨Z2218,(R (R Z6164 u10 10) u118 118),Z2218,Z2218⟩,⟨Z3209,(R Z6972 u70 70),Z3209,Z3209⟩⟩,⟨⟨Z366,(R (R Z4769 u20 20) u84 84),(R Z7665 u118 118),Z366⟩,⟨Z1390,(R Z5489 u106 106),Z1390,Z1390⟩,⟨(R u48 (R Z2479 u47 47) 48),Z6404,(R u48 (R Z2479 u47 47) 48),(R u48 (R Z2479 u47 47) 48)⟩,⟨Z3437,(R (R Z7066 u10 10) u118 118),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4923 u20 20) u76 76) u84 84),(R (R Z7766 u116 116) u118 118),(R u79 Z647 79)⟩,⟨Z1659,(R Z5717 u38 38),Z1659,Z1659⟩,⟨(R u49 Z2706 49),(R Z6620 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3649,(R (R Z7157 u10 10) u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5066 u20 20) u84 84) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1919,Z5998,Z1919,Z1919⟩,⟨(R u124 Z2992 124),Z6821,(R u124 Z2992 124),(R u124 Z2992 124)⟩,⟨Z3861,(R (R Z7290 u116 116) u118 118),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4376,(R (R Z7581 u94 94) u104 104),(R (R Z167 u20 20) u36 36)⟩,⟨Z1282,(R (R Z5247 u20 20) u84 84),Z1282,Z1282⟩,⟨Z2295,Z6202,Z2295,Z2295⟩,⟨(R u127 Z3255 127),(R (R (R Z6990 u70 70) u94 94) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4814,Z7684,(R u65 Z447 65)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5539,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2528 113),(R Z6452 u94 94),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3500,(R Z7101 u10 10),Z3500,Z3500⟩⟩,⟨⟨Z704,(R Z4967 u76 76),(R Z7809 u116 116),Z704⟩,⟨Z1754,(R (R Z5755 u36 36) u38 38),Z1754,Z1754⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6668 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3704,Z7179,Z3704,Z3704⟩⟩,⟨⟨(R Z940 u20 20),Z5116,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2001 u47 47),(R Z6040 u70 70),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u127 Z3061 127),(R Z6864 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩,⟨(R (R Z3982 u20 20) u84 84),(R Z7340 u116 116),(R (R Z3982 u20 20) u84 84),(R (R Z3982 u20 20) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4032,(R (R Z7350 u94 94) u116 116),(R u1 Z6 1)⟩,⟨(R Z964 u84 84),(R Z5131 u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2025 u104 104),(R Z6054 u70 70),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u124 Z3107 124),(R (R Z6886 u10 10) u70 70),(R u124 Z3107 124),(R u124 Z3107 124)⟩⟩,⟨⟨(R Z190 u84 84),Z4417,(R Z7590 u104 104),(R Z190 u84 84)⟩,⟨Z1288,(R (R Z5252 u20 20) u84 84),Z1288,Z1288⟩,⟨(R Z2319 u47 47),Z6212,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R u127 Z3260 127),(R Z7000 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z491,Z4820,(R Z7691 u94 94),Z491⟩,⟨Z1471,(R Z5550 u36 36),Z1471,Z1471⟩,⟨(R u113 Z2533 113),(R Z6482 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3519,(R Z7106 u10 10),Z3519,Z3519⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R (R Z4972 u76 76) u106 106),(R Z7822 u104 104),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1762 u106 106),(R Z5763 u36 36),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 Z2815 63),(R Z6682 u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3719,Z7194,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4161 u106 106),(R Z7416 u104 104),(R u65 Z27 65)⟩,⟨(R u86 Z1059 86),(R (R Z5158 u38 38) u106 106),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2107,(R (R Z6094 u70 70) u118 118),Z2107,Z2107⟩,⟨(R u63 Z3138 63),(R (R Z6910 u70 70) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4620 u38 38),(R Z7631 u116 116),(R Z244 u70 70)⟩,⟨Z1322,(R (R (R Z5272 u20 20) u36 36) u84 84),Z1322,Z1322⟩,⟨(R u48 Z2351 48),Z6262,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3318,(R Z7026 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4869 u38 38) u106 106),(R (R Z7717 u94 94) u104 104),(R u79 Z550 79)⟩,⟨Z1512,(R Z5601 u106 106),Z1512,Z1512⟩,⟨(R u49 Z2551 49),(R (R Z6526 u94 94) u118 118),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3582,(R (R (R Z7125 u10 10) u94 94) u116 116),Z3582,Z3582⟩⟩,⟨⟨(R u79 Z749 79),(R Z5009 u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1813,(R Z5804 u38 38),Z1813,Z1813⟩,⟨(R Z2884 u24 24),(R (R Z6724 u70 70) u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3773,(R Z7239 u94 94),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4211 u20 20) u84 84),(R (R Z7441 u94 94) u116 116),(R u65 Z69 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R (R Z5213 u20 20) u38 38) u84 84),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2153,(R Z6136 u10 10),Z2153,Z2153⟩,⟨Z3185,(R Z6940 u70 70),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z334 79),Z4753,(R Z7650 u118 118),(R u79 Z334 79)⟩,⟨Z1356,(R (R (R Z5297 u20 20) u84 84) u106 106),Z1356,Z1356⟩,⟨(R Z2399 u106 106),Z6320,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3372,(R (R Z7050 u10 10) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z619 15),(R Z4908 u76 76),(R Z7749 u104 104),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5680 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2635 113),Z6572,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3620,(R (R Z7143 u10 10) u118 118),Z3620,Z3620⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R Z5044 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1886,(R Z5954 u70 70),Z1886,Z1886⟩,⟨(R u113 Z2956 113),Z6763,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3829,(R Z7265 u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4241 u20 20) u84 84),(R (R Z7472 u104 104) u118 118),(R u65 Z127 65)⟩,⟨Z1259,(R (R Z5232 u20 20) u84 84),Z1259,Z1259⟩,⟨Z2236,Z6176,Z2236,Z2236⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z6979 u70 70) u116 116),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R (R Z4774 u20 20) u36 36) u84 84),(R (R Z7671 u104 104) u118 118),(R (R Z401 u70 70) u104 104)⟩,⟨Z1397,(R Z5522 u36 36),Z1397,Z1397⟩,⟨(R u49 Z2514 49),(R Z6421 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3460,(R Z7073 u10 10),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R (R Z4928 u20 20) u38 38) u76 76) u84 84),(R Z7778 u104 104),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5729,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6634 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3666,(R Z7162 u10 10),Z3666,Z3666⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),Z5102,(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6018 u116 116),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨Z3009,(R Z6827 u118 118),Z3009,Z3009⟩,⟨Z3875,Z7299,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4089 u76 76),Z7357,(R u1 Z12 1)⟩,⟨Z969,(R Z5138 u36 36),Z969,Z969⟩,⟨(R u48 Z2038 48),(R Z6064 u70 70),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u124 Z3116 124),(R (R Z6891 u10 10) u70 70),(R u124 Z3116 124),(R u124 Z3116 124)⟩⟩,⟨⟨Z194,Z4468,(R Z7595 u118 118),Z194⟩,⟨Z1293,(R (R (R Z5258 u20 20) u36 36) u84 84),Z1293,Z1293⟩,⟨Z2330,(R Z6222 u116 116),Z2330,Z2330⟩,⟨(R u63 Z3266 63),(R (R Z7007 u70 70) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4827,(R Z7696 u94 94),(R (R Z508 u76 76) u106 106)⟩,⟨Z1493,(R Z5554 u38 38),Z1493,Z1493⟩,⟨(R u113 Z2538 113),Z6492,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3525,(R (R Z7111 u10 10) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4982 u38 38) u76 76),(R Z7826 u104 104),(R u15 Z727 15)⟩,⟨Z1783,(R (R Z5769 u36 36) u106 106),Z1783,Z1783⟩,⟨(R u127 Z2840 127),(R Z6692 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3741,Z7226,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4194 u20 20) u84 84),Z7425,(R u65 Z32 65)⟩,⟨Z1129,Z5169,Z1129,Z1129⟩,⟨(R Z2133 u106 106),(R Z6104 u10 10),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3153 127),(R Z6920 u70 70),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4669 u106 106),(R (R Z7636 u94 94) u104 104),(R Z269 u38 38)⟩,⟨Z1329,(R (R (R (R Z5278 u20 20) u38 38) u84 84) u106 106),Z1329,Z1329⟩,⟨(R u48 Z2360 48),Z6278,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3322,(R (R Z7035 u70 70) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z557 79),Z4878,(R (R Z7725 u94 94) u118 118),(R u79 Z557 79)⟩,⟨(R Z1521 u22 22),(R Z5637 u106 106),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R (R Z2593 u116 116) u118 118),Z6538,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3591,(R Z7129 u10 10),Z3591,Z3591⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5016 u36 36) u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1846,(R Z5817 u106 106),Z1846,Z1846⟩,⟨(R u49 Z2921 49),(R Z6736 u10 10),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3795,(R (R Z7245 u94 94) u116 116),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4216 u20 20) u36 36) u84 84),Z7447,Z88⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R Z5217 u20 20) u84 84),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2162 u10 10),(R Z6148 u10 10),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3191,(R (R Z6964 u70 70) u104 104),Z3191,Z3191⟩⟩,⟨⟨(R u79 Z343 79),Z4757,(R Z7657 u116 116),(R u79 Z343 79)⟩,⟨Z1370,(R (R Z5306 u20 20) u84 84),Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6336,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3378,(R Z7056 u10 10),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z630 15),(R Z4913 u76 76),(R Z7753 u104 104),(R u15 Z630 15)⟩,⟨(R Z1627 u24 24),Z5701,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2669 u20 20) u60 60),(R Z6596 u118 118),(R (R Z2669 u20 20) u60 60),(R (R Z2669 u20 20) u60 60)⟩,⟨Z3637,(R (R Z7149 u10 10) u116 116),Z3637,Z3637⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z5059 u20 20) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1900,Z5962,Z1900,Z1900⟩,⟨Z2984,Z6785,Z2984,Z2984⟩,⟨Z3842,(R Z7274 u104 104),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z139,(R (R Z4249 u20 20) u84 84),Z7568,Z139⟩,⟨Z1265,(R (R (R Z5237 u20 20) u36 36) u84 84),Z1265,Z1265⟩,⟨Z2242,Z6188,Z2242,Z2242⟩,⟨(R u127 Z3248 127),(R (R Z6983 u70 70) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4778 u20 20) u84 84),(R Z7675 u116 116),(R u1 Z424 1)⟩,⟨(R (R Z1418 u20 20) u60 60),Z5529,(R (R Z1418 u20 20) u60 60),(R (R Z1418 u20 20) u60 60)⟩,⟨(R u49 Z2520 49),(R Z6438 u116 116),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3488,(R (R Z7080 u10 10) u118 118),Z3488,Z3488⟩⟩,⟨⟨Z679,(R (R (R Z4932 u20 20) u76 76) u84 84),(R Z7788 u116 116),Z679⟩,⟨Z1712,(R Z5735 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2745 113),(R (R Z6645 u104 104) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3684,(R (R Z7167 u10 10) u116 116),Z3684,Z3684⟩⟩,⟨⟨(R u86 Z907 86),(R Z5106 u38 38),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨(R (R Z1975 u70 70) u118 118),Z6026,(R (R Z1975 u70 70) u118 118),(R (R Z1975 u70 70) u118 118)⟩,⟨(R u63 Z3031 63),(R (R Z6836 u94 94) u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨Z3882,(R Z7332 u94 94),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4100 u76 76),(R Z7378 u104 104),(R u65 Z19 65)⟩,⟨(R Z1045 u22 22),Z5142,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z6076 u70 70) u104 104),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u124 (R Z3121 u116 116) 124),(R (R Z6896 u10 10) u70 70),(R u124 (R Z3121 u116 116) 124),(R u124 (R Z3121 u116 116) 124)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4554 u36 36) u38 38),(R Z7605 u104 104),(R u1 Z207 1)⟩,⟨Z1301,(R (R Z5262 u20 20) u84 84),Z1301,Z1301⟩,⟨Z2341,Z6230,Z2341,Z2341⟩,⟨(R u63 Z3273 63),(R (R Z7016 u70 70) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z512,Z4853,(R (R Z7705 u94 94) u104 104),Z512⟩,⟨(R Z1497 u94 94),(R Z5566 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2543 49),(R (R Z6505 u94 94) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3557,(R (R Z7116 u10 10) u118 118),Z3557,Z3557⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4994 u76 76),(R (R (R Z7830 u104 104) u116 116) u118 118),(R (R u15 Z741 15) u47 47)⟩,⟨Z1796,(R Z5787 u36 36),Z1796,Z1796⟩,⟨(R u127 Z2849 127),(R (R Z6704 u116 116) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3760,Z7230,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4200 u20 20) u84 84),Z7430,(R u1 Z38 1)⟩,⟨(R Z1154 u24 24),(R Z5177 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2138,(R Z6112 u10 10),Z2138,Z2138⟩,⟨(R u127 Z3164 127),(R Z6927 u70 70),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z4734 u20 20) u76 76) u84 84),(R (R Z7641 u94 94) u118 118),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1336 u94 94),(R (R (R Z5285 u20 20) u84 84) u106 106),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2382,(R Z6286 u118 118),Z2382,Z2382⟩,⟨Z3326,(R Z7041 u10 10),Z3326,Z3326⟩⟩,⟨⟨Z585,(R Z4888 u106 106),(R (R (R Z7730 u94 94) u116 116) u118 118),Z585⟩,⟨Z1553,(R Z5656 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2597 49),Z6548,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3604,(R Z7133 u10 10),Z3604,Z3604⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z5029 u76 76) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5838 u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u49 Z2932 49),(R Z6742 u10 10),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3810,Z7252,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4220 u20 20) u38 38) u84 84),(R Z7461 u104 104),(R u1 Z101 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R Z5223 u20 20) u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R Z2212 u47 47),(R (R Z6158 u10 10) u116 116),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3196,(R (R Z6969 u70 70) u118 118),Z3196,Z3196⟩⟩,⟨⟨Z353,Z4763,Z7662,Z353⟩,⟨Z1381,Z5453,Z1381,Z1381⟩,⟨(R u48 (R Z2476 u47 47) 48),(R Z6344 u118 118),(R u48 (R Z2476 u47 47) 48),(R u48 (R Z2476 u47 47) 48)⟩,⟨Z3397,(R Z7062 u10 10),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z634 15),(R Z4918 u76 76),(R Z7760 u116 116),(R u15 Z634 15)⟩,⟨(R Z1631 u24 24),(R (R Z5710 u36 36) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R (R Z2673 u20 20) u36 36) u60 60),Z6610,(R (R (R Z2673 u20 20) u36 36) u60 60),(R (R (R Z2673 u20 20) u36 36) u60 60)⟩,⟨Z3644,(R (R Z7154 u10 10) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R (R Z5063 u20 20) u36 36) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1907,Z5982,Z1907,Z1907⟩,⟨(R Z2989 u60 60),Z6817,(R Z2989 u60 60),(R Z2989 u60 60)⟩,⟨Z3848,Z7283,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4320,(R Z7575 u116 116),(R (R Z164 u20 20) u36 36)⟩,⟨Z1274,(R (R Z5241 u20 20) u84 84),Z1274,Z1274⟩,⟨(R u48 Z2255 48),Z6196,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3252 127),(R (R Z6987 u70 70) u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4799,Z7681,(R u65 Z440 65)⟩,⟨(R u124 Z1424 124),Z5534,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u113 Z2525 113),Z6446,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3495,(R Z7098 u10 10),Z3495,Z3495⟩⟩,⟨⟨(R Z694 u10 10),(R Z4955 u76 76),(R (R Z7801 u104 104) u118 118),(R Z694 u10 10)⟩,⟨(R Z1737 u38 38),Z5751,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2774 u38 38),Z6654,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3691,(R (R Z7171 u10 10) u116 116),Z3691,Z3691⟩⟩,⟨⟨Z934,Z5112,Z934,Z934⟩,⟨Z1983,(R Z6034 u70 70),Z1983,Z1983⟩,⟨(R u127 (R u124 Z3050 124) 127),(R Z6849 u104 104),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,⟨Z3886,(R Z7336 u104 104),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4124 u20 20) u84 84),(R Z7389 u116 116),(R u65 Z23 65)⟩,⟨(R u86 Z1052 86),(R (R Z5150 u36 36) u106 106),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2096,(R Z6084 u70 70),Z2096,Z2096⟩,⟨(R u63 Z3126 63),(R Z6905 u70 70),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4604 u38 38),(R (R Z7615 u104 104) u116 116),(R u65 Z233 65)⟩,⟨(R Z1311 u10 10),(R (R (R (R Z5268 u20 20) u36 36) u38 38) u84 84),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2345,Z6246,Z2345,Z2345⟩,⟨(R u127 Z3294 127),(R (R (R Z7020 u70 70) u104 104) u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4859 u36 36) u38 38),(R (R Z7713 u94 94) u104 104),(R u15 Z519 15)⟩,⟨Z1504,Z5580,Z1504,Z1504⟩,⟨(R u49 Z2547 49),(R Z6514 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3563,(R (R (R Z7121 u10 10) u94 94) u104 104),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z5003 u38 38) u76 76),(R Z7844 u118 118),(R u79 Z745 79)⟩,⟨Z1800,(R (R Z5796 u38 38) u106 106),Z1800,Z1800⟩,⟨Z2859,(R Z6712 u118 118),Z2859,Z2859⟩,⟨Z3764,(R Z7235 u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4206 u20 20) u84 84),(R Z7436 u94 94),(R u1 Z45 1)⟩,⟨(R u88 Z1161 88),(R (R Z5209 u20 20) u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2144,(R Z6124 u10 10),Z2144,Z2144⟩,⟨Z3177,(R Z6934 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z318 15),(R Z4743 u76 76),Z7646,(R u15 Z318 15)⟩,⟨Z1341,(R (R Z5291 u20 20) u84 84),Z1341,Z1341⟩,⟨(R (R Z2395 u106 106) u112 112),Z6302,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3352,(R (R Z7046 u10 10) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R Z589 u10 10),Z4902,Z7736,(R Z589 u10 10)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5669 u36 36),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6562 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3616,(R Z7137 u10 10),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z763 15),(R Z5035 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5846 u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2947 113),Z6751,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3816,(R Z7258 u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4227 u20 20) u84 84) u106 106),Z7467,(R u65 Z116 65)⟩,⟨Z1247,(R (R Z5227 u20 20) u84 84),Z1247,Z1247⟩,⟨Z2219,(R Z6166 u10 10),Z2219,Z2219⟩,⟨Z3215,(R Z6973 u70 70),Z3215,Z3215⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z4770 u20 20) u84 84),(R Z7667 u104 104),(R Z377 u24 24)⟩,⟨Z1392,Z5509,Z1392,Z1392⟩,⟨(R u49 Z2509 49),(R Z6406 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3451,(R Z7067 u10 10),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4924 u20 20) u76 76) u84 84),(R Z7767 u116 116),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5718 u38 38) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),(R Z6624 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3651,(R Z7158 u10 10),Z3651,Z3651⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5067 u20 20) u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1920,Z6000,Z1920,Z1920⟩,⟨(R u124 Z2995 124),(R Z6822 u104 104),(R u124 Z2995 124),(R u124 Z2995 124)⟩,⟨Z3866,(R Z7291 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z174,(R Z4388 u38 38),(R Z7583 u94 94),Z174⟩,⟨Z1283,(R (R (R Z5248 u20 20) u36 36) u84 84),Z1283,Z1283⟩,⟨Z2300,Z6204,Z2300,Z2300⟩,⟨(R u127 Z3256 127),(R (R Z6991 u70 70) u94 94),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4815,(R (R Z7685 u116 116) u118 118),(R u65 Z449 65)⟩,⟨Z1447,(R (R Z5542 u36 36) u38 38),Z1447,Z1447⟩,⟨(R u113 Z2529 113),Z6454,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3501,(R Z7102 u10 10),Z3501,Z3501⟩⟩,⟨⟨Z710,(R Z4968 u76 76),Z7811,Z710⟩,⟨Z1757,(R (R Z5756 u36 36) u38 38),Z1757,Z1757⟩,⟨(R (R Z2778 u22 22) u38 38),Z6672,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3707,(R Z7181 u104 104),Z3707,Z3707⟩⟩,⟨⟨(R Z941 u20 20),(R Z5120 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z2002 u47 47),(R Z6042 u70 70),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u127 Z3062 127),(R Z6865 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩,⟨(R (R Z3983 u20 20) u84 84),(R Z7341 u118 118),(R (R Z3983 u20 20) u84 84),(R (R Z3983 u20 20) u84 84)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31785 ok31785)
