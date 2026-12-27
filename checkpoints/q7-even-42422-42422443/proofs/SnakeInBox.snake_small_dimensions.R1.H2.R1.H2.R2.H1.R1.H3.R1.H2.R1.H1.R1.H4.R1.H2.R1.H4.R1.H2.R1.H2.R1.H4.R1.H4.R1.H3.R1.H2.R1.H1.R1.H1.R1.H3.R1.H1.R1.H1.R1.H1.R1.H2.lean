import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s32766 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309863) (lf 129749620129812) (lf 57349)) (node (lf 88859811084653856798556166) (lf 107214866432052) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687883271) (lf 900822191330246696) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528037642281) (lf 13825409102) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11476770955) (lf 3490127) (lf 1044928579017981988) (lf 11476770955)) (node (lf 129754989961386) (lf 116561655652436) (lf 129754989961386) (lf 129754989961386)) (node (lf 50033618214931) (lf 8265006130714777223212) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040911023) (lf 107758515421204) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004465171) (lf 3424633) (lf 990883183661350950) (lf 29139004465171)) (node (lf 93696104730989123407855638) (lf 9664102416) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1108007568553853078) (lf 12482723892) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 127550328922200) (lf 16577650871) (lf 16577650871))) (node (node (lf 990895282853224602) (lf 10940022812) (lf 129757136912476) (lf 990895282853224602)) (node (lf 68723839311925) (lf 837755300919853084) (lf 68723839311925) (lf 68723839311925)) (node (lf 12987084341976450695200) (lf 131953878499386) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 16375513096) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597575) (lf 3162419) (lf 15838576660) (lf 1597575)) (node (lf 57728185999399) (lf 123156241842228) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490512069) (lf 1008916278968844328) (lf 13490512069) (lf 13490512069)) (node (lf 1049465172316979368) (lf 14630748250) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 95118293049483) (lf 3293529) (lf 990889780730806308) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 16107724912) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 7896161321232462676012) (lf 1744981) (lf 1744981)) (node (lf 17248952553) (lf 115455096930340) (lf 17248952553) (lf 17248952553))) (node (node (lf 1761431) (lf 3408255) (lf 103366038880306) (lf 1761431)) (node (lf 66524279136309) (lf 1008916277358231568) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357895706) (lf 131954818023476) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615723) (lf 101158828015624) (lf 8389615723) (lf 8389615723))) (node (node (lf 1319055) (lf 92363473453096) (lf 9003001997752602951730) (lf 1319055)) (node (lf 105565801250972) (lf 109961632776220) (lf 105565801250972) (lf 105565801250972)) (node (lf 1925351) (lf 117660629778496) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 1062958370958917640) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3440955) (lf 990899676335603732) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 107214598504502) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 981897982089117834) (lf 8265105207707556298792) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15772246187) (lf 1080981566367072342) (lf 15772246187) (lf 15772246187))) (node (node (lf 3154239495) (lf 3514795) (lf 1062964968028782628) (lf 3154239495)) (node (lf 1089973376620322978) (lf 1008926176385433690) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327403610133) (lf 95665833541678) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846315731) (lf 13556768842) (lf 16846315731) (lf 16846315731))) (node (node (lf 6107389979) (lf 774708755769425936) (lf 108864268189756) (lf 6107389979)) (node (lf 33539064422427) (lf 7822176177757792567324) (lf 33539064422427) (lf 33539064422427)) (node (lf 68725987057755) (lf 117656066375732) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329235005) (lf 108856349065224) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6509830161) (lf 981877088682983464) (lf 1098981670956761148) (lf 6509830161)) (node (lf 141300197728441) (lf 1008892086760243228) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852630117) (lf 13826064462) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 747674506507878412) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 1098999263142838292) (lf 13356032135)) (node (lf 24741897609229) (lf 107214866939962) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079631) (lf 954857684640104492) (lf 16175079631) (lf 16175079631)) (node (lf 131957302050988) (lf 127550328922120) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 1224996691971784716) (lf 3285391) (lf 115459861659686) (lf 1224996691971784716)) (node (lf 64325255864341) (lf 756683905725431824) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 123156980039726) (lf 1761367) (lf 1761367)) (node (lf 16443654372) (lf 909835982755938374) (lf 16443654372) (lf 16443654372))) (node (node (lf 33537050976269) (lf 1008913528579162128) (lf 120959567364166) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 819740897712701468) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123160135155924) (lf 12214829110) (lf 123160135155924) (lf 123160135155924)) (node (lf 115457138689183988937637950) (lf 891806189405683720) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 417827) (lf 864785697394393132) (lf 1098987168514900038) (lf 417827)) (node (lf 1459221260487139394) (lf 837761893560385576) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7047274535) (lf 116561655300180) (lf 7047274535) (lf 7047274535)) (node (lf 3473693) (lf 9395961868) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 90119) (lf 3162411) (lf 11408850964) (lf 90119)) (node (lf 127005338443943) (lf 13423370292) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504384708614) (lf 837761897721184296) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13282196226605860044840) (lf 123159530176596) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11476885643) (lf 3227987) (lf 13153894436) (lf 11476885643)) (node (lf 1433647) (lf 13825761358) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 954873083708735532) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 62129856946281) (lf 6376062996) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981046450943836164) (lf 3539321) (lf 107763548586026) (lf 10182981046450943836164)) (node (lf 135802102669491) (lf 6863008529720864587792) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526963769431) (lf 109964048203828) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528440295481) (lf 1062977062656868447) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 270363) (lf 981874339434151964) (lf 134156257230956) (lf 270363)) (node (lf 33538661785629) (lf 7896071240443822080028) (lf 33538661785629) (lf 33538661785629)) (node (lf 1153045214564941984) (lf 981886981401952314) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658034785) (lf 97862440861704) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1335443) (lf 3326259) (lf 97862440861716) (lf 1335443)) (node (lf 57727112224777) (lf 13087244340) (lf 57727112224777) (lf 57727112224777)) (node (lf 127556839325892) (lf 113260972589096) (lf 127556839325892) (lf 127556839325892)) (node (lf 7449976939) (lf 16107110512) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049477) (lf 3490139) (lf 882808885621522468) (lf 95118293049477)) (node (lf 30240126951443) (lf 963883583041880142) (lf 30240126951443) (lf 30240126951443)) (node (lf 48933972369429) (lf 8265105209906579554348) (lf 48933972369429) (lf 48933972369429)) (node (lf 8255348851) (lf 129749620613156) (lf 8255348851) (lf 8255348851))) (node (node (lf 12349341846) (lf 89619861889040) (lf 120958225186866) (lf 12349341846)) (node (lf 35737953542185) (lf 116557896908816) (lf 35737953542185) (lf 35737953542185)) (node (lf 138003542139083) (lf 14362001460) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 111055640625160) (lf 8255135803) (lf 8255135803))) (node (node (lf 1269903) (lf 878304193193394216) (lf 9002956965054864048184) (lf 1269903)) (node (lf 516143) (lf 119857237147676) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 12885884992) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 1098989367538040840) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3350935) (lf 1062958370958917652) (lf 1105927)) (node (lf 96218878664843) (lf 12483584058) (lf 96218878664843) (lf 96218878664843)) (node (lf 12322848423038629232654) (lf 1008898683561574440) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 68726792478765) (lf 131949717815408) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731956871) (lf 3260771) (lf 134148203937828) (lf 9731956871)) (node (lf 31339638579237) (lf 123156242038880) (lf 31339638579237) (lf 31339638579237)) (node (lf 64327135043605) (lf 102266258800686) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 14764728412) (lf 2007157) (lf 2007157))) (node (node (lf 14698127515) (lf 878301992559493136) (lf 120958896275516) (lf 14698127515)) (node (lf 94905178124558541550600218) (lf 756690507627036700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 105565330604086) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 127550328438792) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12953329821) (lf 1080971124227833896) (lf 9003074060844199149628) (lf 12953329821)) (node (lf 1153027620231151776) (lf 7084324435803647606824) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7852564517) (lf 15034024032) (lf 7852564517) (lf 7852564517)) (node (lf 3408145) (lf 6272640659568023879692) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9740061023700435124228) (lf 3227975) (lf 11140382756) (lf 9740061023700435124228)) (node (lf 59926403964941) (lf 12886237248) (lf 59926403964941) (lf 59926403964941)) (node (lf 15101141137) (lf 94566321913900) (lf 15101141137) (lf 15101141137)) (node (lf 7584211023) (lf 765688908842614796) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715085) (lf 3457393) (lf 129753513033766) (lf 10805715085)) (node (lf 64324987297813) (lf 774698304234946576) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254343) (lf 8855401021365870575662) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443539668) (lf 1044943972181205062) (lf 16443539668) (lf 16443539668))) (node (node (lf 85835946946058649289785356) (lf 89619862355984) (lf 120959835799626) (lf 85835946946058649289785356)) (node (lf 35738222026805) (lf 10469408796) (lf 35738222026805) (lf 35738222026805)) (node (lf 123160135106716) (lf 1080963974449463350) (lf 123160135106716) (lf 123160135106716)) (node (lf 2105567) (lf 1044928579017981960) (lf 2105567) (lf 2105567))) (node (node (lf 29140078370853) (lf 963864889196724268) (lf 1099005860212703320) (lf 29140078370853)) (node (lf 11953940565910645915652) (lf 954855485616848936) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577798375) (lf 117661166927958) (lf 16577798375) (lf 16577798375)) (node (lf 3408159) (lf 134149814779916) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 12616957972) (lf 1106053)) (node (lf 8486285992611741450374) (lf 1597492) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113812943986823) (lf 7822284270745919422504) (lf 113812943986823) (lf 113812943986823)) (node (lf 128108608430249) (lf 119861129461846) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1155085) (lf 3424597) (lf 720932) (lf 1155085)) (node (lf 11142328850567594819598) (lf 14228676692) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361361107) (lf 109962706518060) (lf 133605361361107) (lf 133605361361107)) (node (lf 1657395039200723048) (lf 93464864047140) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10182981059645553156100) (lf 3391869) (lf 120957688315946) (lf 10182981059645553156100)) (node (lf 135801968320663) (lf 837748703581650960) (lf 135801968320663) (lf 135801968320663)) (node (lf 1549304248956297302) (lf 963875879145439284) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 66528305946681) (lf 846753699786227720) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 221199) (lf 1080971123422527516) (lf 8707709977384637136946) (lf 221199)) (node (lf 106115557187757) (lf 864776898684125212) (lf 106115557187757) (lf 106115557187757)) (node (lf 942183) (lf 954873085050912832) (lf 942183) (lf 942183)) (node (lf 8657838145) (lf 1098979471933243400) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 872488965) (lf 3408183) (lf 882808885621522452) (lf 872488965)) (node (lf 12349415590) (lf 12215148598) (lf 12349415590) (lf 12349415590)) (node (lf 12175328519692063694914) (lf 123156577386536) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040960235) (lf 954876379022393422) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907479523466) (lf 3293533) (lf 1062952873400696868) (lf 774704907479523466)) (node (lf 63225878470707) (lf 113260637421646) (lf 63225878470707) (lf 63225878470707)) (node (lf 64327135158341) (lf 1008900882853265452) (lf 64327135158341) (lf 64327135158341)) (node (lf 7718199347) (lf 882798991828877354) (lf 7718199347) (lf 7718199347))) (node (node (lf 12349341846) (lf 105564055560256) (lf 103366441533496) (lf 12349341846)) (node (lf 11511308765289750364200) (lf 9664692240) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 138003407790235) (lf 983092) (lf 138003407790235) (lf 138003407790235)) (node (lf 16846250171) (lf 129749619998728) (lf 16846250171) (lf 16846250171))) (node (node (lf 1564823) (lf 11274616867) (lf 8117450201319434911804) (lf 1564823)) (node (lf 1564847) (lf 10469998620) (lf 1564847) (lf 1564847)) (node (lf 1990819) (lf 8265105220901695832128) (lf 1990819) (lf 1990819)) (node (lf 3457287) (lf 1044956066809085960) (lf 3457287) (lf 3457287)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 1098989367538040852) (lf 4764803079)) (node (lf 102816082649227) (lf 954870335869190202) (lf 102816082649227) (lf 102816082649227)) (node (lf 16040714443) (lf 900815594528817196) (lf 16040714443) (lf 16040714443)) (node (lf 13429788193594314408036) (lf 6375637000) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892706443) (lf 3211625) (lf 1099005860212703268) (lf 13892706443)) (node (lf 64325524299827) (lf 131954482577520) (lf 64325524299827) (lf 64325524299827)) (node (lf 134705007206611) (lf 8855301942174068244526) (lf 134705007206611) (lf 134705007206611)) (node (lf 68727597867093) (lf 16375513183) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 14698111115) (lf 10939924496) (lf 111063828348996) (lf 14698111115)) (node (lf 103916399583387) (lf 900814493943431196) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725718556701) (lf 963880283634581558) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056891) (lf 828753594659684360) (lf 1056891) (lf 1056891))) (node (node (lf 1843361) (lf 92369916493864) (lf 9002956971651933814852) (lf 1843361)) (node (lf 581699) (lf 7895981175048344272936) (lf 581699) (lf 581699)) (node (lf 15638241477) (lf 954876384122667086) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 765688908372852748) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138699) (lf 3162443) (lf 990883183660941348) (lf 1138699)) (node (lf 59927477723149) (lf 963875884313002048) (lf 59927477723149) (lf 59927477723149)) (node (lf 123159128375440) (lf 900822191598682156) (lf 123159128375440) (lf 123159128375440)) (node (lf 7449731119) (lf 909804096918732812) (lf 7449731119) (lf 7449731119))) (node (node (lf 5570207763) (lf 3424627) (lf 9002812839971183280166) (lf 5570207763)) (node (lf 1499191) (lf 7895981161854204739600) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 837769590141796404) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 990902975072010314) (lf 8121147447) (lf 8121147447))) (node (node (lf 121506572230797) (lf 774708756574732316) (lf 14093582418) (lf 121506572230797)) (node (lf 33539064504365) (lf 85770228891676) (lf 33539064504365) (lf 33539064504365)) (node (lf 778319) (lf 864793391090106426) (lf 778319) (lf 778319)) (node (lf 2056383) (lf 12348489736) (lf 2056383) (lf 2056383))) (node (node (lf 88255274414891845003001860) (lf 94568939716652) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377182341) (lf 92367298658344) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911015) (lf 123158725066848) (lf 16040911015) (lf 16040911015)) (node (lf 3178789) (lf 1062926485121859596) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 14093533204) (lf 1597573)) (node (lf 31338833174565) (lf 116561319460916) (lf 31338833174565) (lf 31338833174565)) (node (lf 7896134315035445444742) (lf 864783495753891880) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132506789159081) (lf 14362312790) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9887652990688889487364) (lf 3178841) (lf 16375513124) (lf 9887652990688889487364)) (node (lf 131403384938639) (lf 14631329882) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 123156845821996) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194345) (lf 103360468844580) (lf 16175194345) (lf 16175194345))) (node (node (lf 5838921751) (lf 3506557) (lf 8560136020396645777450) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 13422952464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626206978123) (lf 1638452) (lf 67626206978123) (lf 67626206978123)) (node (lf 113643749955258445950812216) (lf 91262015406088) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 778255) (lf 107212853706780) (lf 9002902918560800620594) (lf 778255)) (node (lf 864795044787617948) (lf 963880281889751068) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1925349) (lf 109964048662592) (lf 1925349) (lf 1925349)) (node (lf 141303352131776) (lf 1044938474622779400) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 1409392645) (lf 3522871) (lf 1062952873400696852) (lf 1409392645)) (node (lf 1400875) (lf 1008913531129298998) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 7896161319033439420456) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943819) (lf 1008919574282502222) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973579) (lf 3408225) (lf 1098986069003108388) (lf 1140973579)) (node (lf 92487031319405306755432466) (lf 116561319788628) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672078421) (lf 109962840145966) (lf 64327672078421) (lf 64327672078421)) (node (lf 16443662547) (lf 12617244732) (lf 16443662547) (lf 16443662547))) (node (node (lf 3959660571) (lf 734172510832263184) (lf 127555697705016) (lf 3959660571)) (node (lf 12953526441) (lf 6862945485923151052828) (lf 12953526441) (lf 12953526441)) (node (lf 9224371956933029609626) (lf 1008922871206674484) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084797) (lf 294920) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 2214830097) (lf 927848736896958504) (lf 909830484728037436) (lf 2214830097)) (node (lf 96718788228421268288241696) (lf 8265096193911231774748) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315726437) (lf 8855446067257749012544) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 76968230027276) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 120952453791764) (lf 11208351879)) (node (lf 8633913990596238000266) (lf 981891933633462330) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092016033906830) (lf 837764092583641132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 111057050353672) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7600842263877932630150) (lf 3178861) (lf 97867675353126) (lf 7600842263877932630150)) (node (lf 33538930286629) (lf 7084252365015470014480) (lf 33538930286629) (lf 33538930286629)) (node (lf 120960574963908) (lf 113261375242286) (lf 120960574963908) (lf 120960574963908)) (node (lf 68727329169461) (lf 107758515585092) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 51129237069845) (lf 963859940119330832) (lf 129755526299716) (lf 51129237069845)) (node (lf 138001260109995) (lf 774704906136551452) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890978005) (lf 117659958689846) (lf 123709890978005) (lf 123709890978005)) (node (lf 1007727) (lf 1098969576328445960) (lf 1007727) (lf 1007727))) (node (node (lf 1335331) (lf 819749701120606252) (lf 9003002007648207601732) (lf 1335331)) (node (lf 1630403) (lf 783718697629237288) (lf 1630403) (lf 1630403)) (node (lf 1099008067021611204) (lf 963886881912307796) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3293461) (lf 107761535320076) (lf 3293461) (lf 3293461)))) (node (node (node (lf 2885902347) (lf 3342667) (lf 11408850980) (lf 2885902347)) (node (lf 130304812884139) (lf 105564055994432) (lf 130304812884139) (lf 130304812884139)) (node (lf 131956429357200) (lf 837764096744439852) (lf 131956429357200) (lf 131956429357200)) (node (lf 16175194287) (lf 6375637012) (lf 16175194287) (lf 16175194287))) (node (node (lf 14161207443) (lf 3342709) (lf 8560136018197622521894) (lf 14161207443)) (node (lf 65424767508503) (lf 95667175669776) (lf 65424767508503) (lf 65424767508503)) (node (lf 135804116066455) (lf 954863182198259764) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 990907373118521426) (lf 16577880279) (lf 16577880279))) (node (node (lf 121508719763613) (lf 819744752848519196) (lf 15570108504) (lf 121508719763613)) (node (lf 68723570860077) (lf 102265050841116) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827023) (lf 1008916280176803898) (lf 1827023) (lf 1827023)) (node (lf 1958079) (lf 720904) (lf 1958079) (lf 1958079))) (node (node (lf 56628003282983) (lf 11678277678) (lf 56628003282983) (lf 56628003282983)) (node (lf 1026937276495052932) (lf 7896026211044618059816) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 117661569302606) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309861) (lf 107756703219732) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 90117) (lf 3326247) (lf 134148203511828) (lf 90117)) (node (lf 88859811120682653817520134) (lf 105564055535668) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12027736550504854511682) (lf 102265856147496) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044900) (lf 13825441870) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624254603) (lf 3539279) (lf 11945787428) (lf 13624254603)) (node (lf 129753983303820) (lf 117661167280214) (lf 129753983303820) (lf 129753983303820)) (node (lf 102158438020456222141603906) (lf 864785694508711980) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040714415) (lf 108858027065364) (lf 16040714415) (lf 16040714415))) (node (node (lf 29139004465157) (lf 3449251) (lf 8560280133385698639910) (lf 29139004465157)) (node (lf 93696104730989123407757334) (lf 954842291477315600) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798001593970114710) (lf 927843783054671924) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1112522164304265398) (lf 129749620613208) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 8117414157133615939724) (lf 13087506460) (lf 134155183489116) (lf 8117414157133615939724)) (node (lf 35738221912093) (lf 900825489059872796) (lf 35738221912093) (lf 35738221912093)) (node (lf 12987084341976450662432) (lf 12483231802) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8658067553) (lf 846774590507466760) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1204363) (lf 3227955) (lf 16375513108) (lf 1204363)) (node (lf 57727112241161) (lf 123158389325876) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595147973) (lf 1080973873006903336) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110232232) (lf 131956428636256) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 86321394720901) (lf 3342681) (lf 1044932977064558628) (lf 86321394720901)) (node (lf 8781505959233624260750) (lf 1597560) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076883) (lf 8265096202707324796972) (lf 51133264076883) (lf 51133264076883)) (node (lf 1153054011731837160) (lf 6376063012) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14429642899) (lf 3473791) (lf 107764085456946) (lf 14429642899)) (node (lf 35737953558569) (lf 109960827437072) (lf 35737953558569) (lf 35737953558569)) (node (lf 121510733439179) (lf 13422788660) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615707) (lf 103358119706632) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564833) (lf 107213658423336) (lf 9003056040948131495986) (lf 1564833)) (node (lf 532543) (lf 113260167282716) (lf 532543) (lf 532543)) (node (lf 1990887) (lf 119859653066816) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 1098987168514752520) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630814725) (lf 3473723) (lf 1062957271447273492) (lf 4630814725)) (node (lf 90068884532266470469812234) (lf 100066497888310) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1053955576127045770) (lf 963862687287787560) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9224444023324234301610) (lf 1080981566635507798) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301723143) (lf 3539297) (lf 1098993765584617508) (lf 5301723143)) (node (lf 1089971177395601554) (lf 1080983770423492698) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327672045637) (lf 100067235512366) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846315699) (lf 14093639762) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537361555) (lf 89619861766160) (lf 111063291478076) (lf 10537361555)) (node (lf 67624059232299) (lf 7895963154052764991516) (lf 67624059232299) (lf 67624059232299)) (node (lf 53332555816989) (lf 123153624596532) (lf 53332555816989) (lf 53332555816989)) (node (lf 68726792364093) (lf 111055640756232) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6510092321) (lf 1008898686447255592) (lf 8560280145480326545468) (lf 6510092321)) (node (lf 869299194305118368) (lf 774711498374479912) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7315693637) (lf 14228717652) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 9395535884) (lf 3293453) (lf 3293453)))) (node (node (node (lf 22541129293831) (lf 3342661) (lf 1099005860212703252) (lf 22541129293831)) (node (lf 59926403964965) (lf 102265521143866) (lf 59926403964965) (lf 59926403964965)) (node (lf 15101190289) (lf 963864884029063212) (lf 15101190289) (lf 15101190289)) (node (lf 130307833233580) (lf 129749620613128) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1224996691971784712) (lf 3375473) (lf 11140792358) (lf 1224996691971784712)) (node (lf 33538661720085) (lf 7084306408210998558736) (lf 33538661720085) (lf 33538661720085)) (node (lf 48934106587207) (lf 131953073193006) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443654356) (lf 945864779774967878) (lf 16443654356) (lf 16443654356))) (node (node (lf 51129237020685) (lf 1080953530431176720) (lf 127556637229126) (lf 51129237020685)) (node (lf 9224227824150619963546) (lf 837755296490618908) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1008927827197329564) (lf 8265105215404137693238) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105595) (lf 909820588183601160) (lf 2105595) (lf 2105595))) (node (node (lf 1368227) (lf 11544059948) (lf 1062964968028831826) (lf 1368227)) (node (lf 1459212463387459588) (lf 864783491727261736) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7986798663) (lf 116561655332948) (lf 7986798663) (lf 7986798663)) (node (lf 3490077) (lf 120955675049996) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155655) (lf 3244331) (lf 1062942977795899412) (lf 155655)) (node (lf 100617059360903) (lf 426019) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821735768159698950) (lf 900825489865179176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196226605860028456) (lf 131955623329876) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13624369291) (lf 3277139) (lf 13288128548) (lf 13624369291)) (node (lf 11142112669538808283150) (lf 13826023502) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 120410953392339) (lf 963880282963492908) (lf 120410953392339) (lf 120410953392339)) (node (lf 13577380161132323242088) (lf 120952655151124) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10182981059645553156114) (lf 3187075) (lf 108863060230186) (lf 10182981059645553156114)) (node (lf 101717107859607) (lf 8855256889685120040976) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 12885426228) (lf 66526963769429) (lf 66526963769429)) (node (lf 70926621122649) (lf 76967156219912) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 270359) (lf 981891931620196380) (lf 846774592386596914) (lf 270359)) (node (lf 68723570810925) (lf 8043645193033766928412) (lf 68723570810925) (lf 68723570810925)) (node (lf 843877) (lf 1080966173204283450) (lf 843877) (lf 843877)) (node (lf 8658034753) (lf 1062947375842476040) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597587) (lf 3375413) (lf 1044932977064558612) (lf 1597587)) (node (lf 57728185999369) (lf 837769597188259894) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 116559507521576) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 16107143280) (lf 7315742795) (lf 7315742795))) (node (node (lf 6346382602072256233604) (lf 3178845) (lf 103359999082532) (lf 6346382602072256233604)) (node (lf 32439150206995) (lf 1008919577168183374) (lf 32439150206995) (lf 32439150206995)) (node (lf 51132995625029) (lf 963864886311043116) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852679251) (lf 1044926379995160614) (lf 7852679251) (lf 7852679251))) (node (node (lf 1310870) (lf 94568939282476) (lf 127555295051826) (lf 1310870)) (node (lf 66524816023605) (lf 117657408552976) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733373595) (lf 14630469684) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315739) (lf 5905743880) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564827) (lf 864783498371137576) (lf 9003074058645175894072) (lf 1564827)) (node (lf 1581247) (lf 123155772080156) (lf 1581247) (lf 1581247)) (node (lf 1925315) (lf 12885917760) (lf 1925315) (lf 1925315)) (node (lf 3326211) (lf 120952453791752) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 1098987168514752532) (lf 1006706695)) (node (lf 129204361732267) (lf 13087752250) (lf 129204361732267) (lf 129204361732267)) (node (lf 12322920488879339945998) (lf 1008898683830009896) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 68727060930661) (lf 76972189384712) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11745239183) (lf 3309923) (lf 1044956066809085988) (lf 11745239183)) (node (lf 64325255864371) (lf 123158389522528) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 8264979110216524578862) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329415221) (lf 15570108511) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 12550627475) (lf 837759150552727568) (lf 127555966140476) (lf 12550627475)) (node (lf 103916399648939) (lf 774704901304713244) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057749) (lf 864791192066850870) (lf 68725987057749) (lf 68725987057749)) (node (lf 114852675792889672121417788) (lf 129749620129800) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15100813469) (lf 92369916461096) (lf 945863679793578052) (lf 15100813469)) (node (lf 1153027620231119008) (lf 900814494748737576) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6778560549) (lf 16107765872) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 91268860657676) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1188972292462395396) (lf 3260743) (lf 801731996492808228) (lf 1188972292462395396)) (node (lf 33538124849165) (lf 12885450816) (lf 33538124849165) (lf 33538124849165)) (node (lf 16174882961) (lf 7084369473998944649260) (lf 16174882961) (lf 16174882961)) (node (lf 7584210991) (lf 9395757068) (lf 7584210991) (lf 7584210991))) (node (node (lf 87970662170764) (lf 3482023) (lf 134151559610406) (lf 87970662170764)) (node (lf 93091568025198314593337380) (lf 7084324422609508073488) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1008901982096457774) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 1062958370959122502) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736280084) (lf 107212048400400) (lf 127556905664586) (lf 85837127663781805736280084)) (node (lf 35738222026797) (lf 954848888547082268) (lf 35738222026797) (lf 35738222026797)) (node (lf 794719) (lf 900825491073138746) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 1062942977795899400) (lf 2105535) (lf 2105535))) (node (node (lf 88253503491431971867082756) (lf 981879287706239020) (lf 1099008059235991640) (lf 88253503491431971867082756)) (node (lf 125908377215173) (lf 963862685005807656) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 117661166960726) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 7231970430594467725324) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138821) (lf 3391789) (lf 13153894420) (lf 1138821)) (node (lf 8486322021408760414342) (lf 113260637044788) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023060679) (lf 7896071247040891846696) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388489) (lf 123159664394326) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 15944059559947) (lf 3490133) (lf 14764703780) (lf 15944059559947)) (node (lf 96218744414351) (lf 14362001443) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410819158163) (lf 113261241024556) (lf 120410819158163) (lf 120410819158163)) (node (lf 1657395039200706664) (lf 516132) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1237015) (lf 3416479) (lf 127554758180906) (lf 1237015)) (node (lf 7010591510958326464662) (lf 105562780467216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1549304248956297300) (lf 981890277923356724) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 66527500640313) (lf 882782497342062600) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 778267) (lf 89620667629596) (lf 9002857882564526833714) (lf 778267)) (node (lf 106115557187741) (lf 13423050780) (lf 106115557187741) (lf 106115557187741)) (node (lf 942187) (lf 963880284305670208) (lf 942187) (lf 942187)) (node (lf 17248952545) (lf 882808885621522440) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409359877) (lf 3424567) (lf 103359999082516) (lf 1409359877)) (node (lf 15570641062) (lf 13087719478) (lf 15570641062) (lf 15570641062)) (node (lf 12175256455500754599946) (lf 131952670539816) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846266603) (lf 8043744299713359953998) (lf 16846266603) (lf 16846266603))) (node (node (lf 774704907278172292) (lf 3342685) (lf 1098981670956531748) (lf 774704907278172292)) (node (lf 63225878437907) (lf 113262784905294) (lf 63225878437907) (lf 63225878437907)) (node (lf 46734814781461) (lf 94566322470956) (lf 46734814781461) (lf 46734814781461)) (node (lf 111830139851395719213236274) (lf 891806191083634730) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1507488) (lf 1597475) (lf 107764488110136) (lf 1507488)) (node (lf 106115288719529) (lf 1080943083460100112) (lf 106115288719529) (lf 106115288719529)) (node (lf 9224371956933029675210) (lf 1015860) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846119099) (lf 134148203380744) (lf 16846119099) (lf 16846119099))) (node (node (lf 1826967) (lf 11275624488) (lf 8560172059089269456956) (lf 1826967)) (node (lf 1581121) (lf 7822347314543632957468) (lf 1581121) (lf 1581121)) (node (lf 1597603) (lf 8265123235300205346880) (lf 1597603) (lf 1597603)) (node (lf 3178761) (lf 1062977062656868360) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617434119) (lf 3506497) (lf 115454627168276) (lf 2617434119)) (node (lf 6862972516324592599178) (lf 963872585778118714) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893197967) (lf 95669054717996) (lf 13893197967) (lf 13893197967)) (node (lf 13429734148749317144620) (lf 778248) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11745222791) (lf 3260777) (lf 1099008059235991588) (lf 11745222791)) (node (lf 29140480991253) (lf 10939760760) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470319301) (lf 13423198254) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727597867061) (lf 891820484734795844) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14698373275) (lf 13087408144) (lf 13154058308) (lf 14698373275)) (node (lf 138001394393259) (lf 94568469331996) (lf 138001394393259) (lf 138001394393259)) (node (lf 12839492374438441861204) (lf 1008916279908368438) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056879) (lf 846767993437601800) (lf 1056879) (lf 1056879))) (node (node (lf 12953329809) (lf 92367298781224) (lf 990899676335767620) (lf 12953329809)) (node (lf 614467) (lf 8264916056523206393896) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 963883583377424462) (lf 16443613413) (lf 16443613413)) (node (lf 3195157) (lf 97865930522636) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1812045835) (lf 3244363) (lf 1044926379994693668) (lf 1812045835)) (node (lf 11068316684945203691532) (lf 981890282822516800) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 131955221397648) (lf 102266124582956) (lf 131955221397648) (lf 131955221397648)) (node (lf 16175194347) (lf 945832893937762316) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570256915) (lf 3178869) (lf 6936804525309719674918) (lf 5570256915)) (node (lf 31339772796967) (lf 8264916043329066860560) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215052822) (lf 864791188308672564) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798679) (lf 1044946171204460618) (lf 7986798679) (lf 7986798679))) (node (node (lf 121508719730843) (lf 878296495806578716) (lf 120960372670546) (lf 121508719730843)) (node (lf 33539064504349) (lf 100066027552796) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843423) (lf 864793391358541882) (lf 1843423) (lf 1843423)) (node (lf 2023663) (lf 12616957960) (lf 2023663) (lf 2023663))) (node (node (lf 88255274414894044026257412) (lf 107213927415852) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1026937276696404162) (lf 7084369471799921393704) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781959) (lf 123158725099616) (lf 16577781959) (lf 16577781959)) (node (lf 3195173) (lf 1098955282677694476) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 720916) (lf 1138823)) (node (lf 22542605918217) (lf 117658683621428) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486430125394151096454) (lf 13423149096) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1080992019110461640) (lf 123159932829786) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9887652997285959254020) (lf 3211609) (lf 882803388063301668) (lf 9887652997285959254020)) (node (lf 855780147877691534) (lf 15033720928) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929188018558074372242) (lf 131952938975276) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 141303419347177) (lf 107758515421220) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1237139) (lf 3539325) (lf 8707709972986590625834) (lf 1237139)) (node (lf 1515577) (lf 954873081829687312) (lf 1515577) (lf 1515577)) (node (lf 51133398212635) (lf 116561655005236) (lf 51133398212635) (lf 51133398212635)) (node (lf 113643749955258445145505848) (lf 93461307097096) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 86441664369572614215221262) (lf 774711505823563816) (lf 945853784188928050) (lf 86441664369572614215221262)) (node (lf 105565801365676) (lf 981894680399265820) (lf 105565801365676) (lf 105565801365676)) (node (lf 1990885) (lf 109964048695360) (lf 1990885) (lf 1990885)) (node (lf 3162371) (lf 1062952873400696840) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483134469) (lf 3178809) (lf 1098981670956531732) (lf 2483134469)) (node (lf 32438747504683) (lf 1080963977066709046) (lf 32438747504683) (lf 32438747504683)) (node (lf 129207314800843) (lf 8265096200508301541416) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943787) (lf 8855446078252865290324) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973575) (lf 3440993) (lf 1062958370958917668) (lf 1140973575)) (node (lf 102816619585683) (lf 117660831383638) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133264076821) (lf 11677368366) (lf 51133264076821) (lf 51133264076821)) (node (lf 16443662515) (lf 13153894463) (lf 16443662515) (lf 16443662515))) (node (node (lf 6107144219) (lf 878287698908119056) (lf 129754720993336) (lf 6107144219)) (node (lf 105565532897448) (lf 7084306414808068325404) (lf 105565532897448) (lf 105565532897448)) (node (lf 9224371956382669815962) (lf 1080980466318344244) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732019293) (lf 97859890610184) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 4362346525) (lf 954855490918711336) (lf 945859281747066940) (lf 4362346525)) (node (lf 11806492703664705601568) (lf 8855392004271011168284) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852597349) (lf 1008911877701107776) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 9395404812) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 127550328864788) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 1008908582051905594) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15101190345) (lf 864785690750517292) (lf 15101190345) (lf 15101190345)) (node (lf 131957302051044) (lf 115455096930312) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1187857) (lf 3244397) (lf 103365233573926) (lf 1187857)) (node (lf 64325524332597) (lf 85771570872336) (lf 64325524332597) (lf 64325524332597)) (node (lf 134155184283858) (lf 116559910174766) (lf 134155184283858) (lf 134155184283858)) (node (lf 112434528969722038816768052) (lf 990899676537126980) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 51129237069837) (lf 981874338628845584) (lf 134153572876356) (lf 51129237069837)) (node (lf 138001260044443) (lf 783712100559470620) (lf 138001260044443) (lf 138001260044443)) (node (lf 123709890977949) (lf 123157516910646) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007711) (lf 11408850952) (lf 1007711) (lf 1007711))) (node (node (lf 303139) (lf 878301994438541356) (lf 8707908145663846449220) (lf 303139)) (node (lf 1663171) (lf 7084333443002902364200) (lf 1663171) (lf 1663171)) (node (lf 1892455) (lf 981901280421822548) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 108861046964236) (lf 3326229) (lf 3326229)))) (node (node (node (lf 5033517067) (lf 3359055) (lf 846770192460890148) (lf 5033517067)) (node (lf 130303739125901) (lf 105564056027200) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 900825490133614636) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 93464864047124) (lf 16040943823) (lf 16040943823))) (node (node (lf 12013756563) (lf 3252619) (lf 9002857875967457067046) (lf 12013756563)) (node (lf 65424633159703) (lf 837748699420852240) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108007568553951430) (lf 963870381587218484) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577880247) (lf 1044950569250971730) (lf 16577880247) (lf 16577880247))) (node (node (lf 121508719730829) (lf 878301993364799516) (lf 15838576728) (lf 121508719730829)) (node (lf 68723570860061) (lf 8264979100320919928860) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 109963646042170) (lf 1843297) (lf 1843297)) (node (lf 9445859000902036996286) (lf 14764703752) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 56627600613383) (lf 13087653934) (lf 56627600613383) (lf 56627600613383)) (node (lf 1630279) (lf 8264961092519480180776) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 119860592590926) (lf 1908841) (lf 1908841)) (node (lf 3326245) (lf 108856349065236) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 155653) (lf 3424553) (lf 11140382740) (lf 155653)) (node (lf 100617059377319) (lf 13422198819) (lf 100617059377319) (lf 100617059377319)) (node (lf 12027664488512300269574) (lf 7896044225443127574568) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13282160193960349040680) (lf 117661971955796) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476787339) (lf 3162451) (lf 12348489764) (lf 11476787339)) (node (lf 1062952877763674252) (lf 123158725419104) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102157552558725185994768402) (lf 864785694777147436) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8855513644349823500462) (lf 111057050353684) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 46732801187861) (lf 3473785) (lf 101166478721066) (lf 46732801187861)) (node (lf 101717107957927) (lf 1008885487811067920) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 954865381221548084) (lf 53332287348821) (lf 53332287348821)) (node (lf 66528440393833) (lf 1044956066809110620) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 990895282651873420) (lf 927831143905607708) (lf 129757942218856) (lf 990895282651873420)) (node (lf 68723839311917) (lf 105563585773596) (lf 68723839311917) (lf 68723839311917)) (node (lf 17248821469) (lf 12483264570) (lf 17248821469) (lf 17248821469)) (node (lf 8658067521) (lf 882803388063301640) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1335435) (lf 3277107) (lf 882803388063301652) (lf 1335435)) (node (lf 31338833158153) (lf 131954482479156) (lf 31338833158153) (lf 31338833158153)) (node (lf 15638012103) (lf 109962438049832) (lf 15638012103) (lf 15638012103)) (node (lf 1080992018976014504) (lf 15033368672) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 95117487743109) (lf 3359067) (lf 1098976173398310948) (lf 95117487743109)) (node (lf 1466419) (lf 1335420) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 954857687056285740) (lf 48933972369477) (lf 48933972369477)) (node (lf 1990771) (lf 120952655151140) (lf 1990771) (lf 1990771))) (node (node (lf 14429642887) (lf 3506559) (lf 108863597101106) (lf 14429642887)) (node (lf 66524816023607) (lf 109960827469840) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003542139091) (lf 13825065012) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615675) (lf 107756703088648) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826977) (lf 878301994170105896) (lf 7748515317645549535288) (lf 1826977)) (node (lf 516155) (lf 116558702215196) (lf 516155) (lf 516155)) (node (lf 1892547) (lf 123158187999296) (lf 1892547) (lf 1892547)) (node (lf 3285391) (lf 1044946171204288520) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 1098986069003108372) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 107214598537270) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1053962173196812426) (lf 963862687556223016) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1941613) (lf 1080987063925211232) (lf 1941613) (lf 1941613))) (node (node (lf 5301985295) (lf 3162467) (lf 120952453791780) (lf 5301985295)) (node (lf 1089973376418857106) (lf 119857707188314) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51132995510293) (lf 8264961095818015064110) (lf 51132995510293) (lf 51132995510293)) (node (lf 16309182643) (lf 720959) (lf 16309182643) (lf 16309182643))) (node (node (lf 10537361547) (lf 107212047810576) (lf 115461338054716) (lf 10537361547)) (node (lf 94905178124558541550665770) (lf 8264898035527627112476) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605909) (lf 8855274924974350483510) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792889672658419804) (lf 5905874952) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319069) (lf 1008913530189774888) (lf 9003002003250161090620) (lf 1319069)) (node (lf 1153027620231151800) (lf 6715389554328785485864) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315693605) (lf 14362935382) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 846753699786424332) (lf 3326221) (lf 3326221)))) (node (node (node (lf 22541129293829) (lf 3162439) (lf 1099008059235991572) (lf 22541129293829)) (node (lf 33538124898317) (lf 107214866972730) (lf 33538124898317) (lf 33538124898317)) (node (lf 16174932113) (lf 1008900880973856812) (lf 16174932113) (lf 16174932113)) (node (lf 131957302001836) (lf 76972189450252) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1224996691971768328) (lf 3408241) (lf 120957419880486) (lf 1224996691971768328)) (node (lf 64325524299813) (lf 900812294114836496) (lf 64325524299813) (lf 64325524299813)) (node (lf 65426915254355) (lf 11677925422) (lf 65426915254355) (lf 65426915254355)) (node (lf 134706416615636) (lf 108858027212870) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 51131384569877) (lf 89619862323216) (lf 129755660517446) (lf 51131384569877)) (node (lf 9224227823600260169882) (lf 864776894657495068) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123160135155868) (lf 8855401025763917086774) (lf 123160135155868) (lf 123160135155868)) (node (lf 2105591) (lf 93464394285064) (lf 2105591) (lf 2105591))) (node (node (lf 1400995) (lf 13087637548) (lf 9003002015344788996178) (lf 1400995)) (node (lf 1459221259480481796) (lf 109962437492776) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 6912794663) (lf 981902379933450326) (lf 6912794663) (lf 6912794663)) (node (lf 3522845) (lf 127552744914956) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3260715) (lf 11945787412) (lf 155659)) (node (lf 6715398561535624495238) (lf 1335348) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 118211393167559) (lf 105564391079976) (lf 118211393167559) (lf 118211393167559)) (node (lf 132506789404873) (lf 14228062292) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13624500363) (lf 3293523) (lf 13556596772) (lf 13624500363)) (node (lf 11142328850567594852390) (lf 14227767331) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 133605092925651) (lf 1008916279237279788) (lf 133605092925651) (lf 133605092925651)) (node (lf 1657386792662171752) (lf 127550328922132) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 10182981059645083369476) (lf 3219847) (lf 111062083518506) (lf 10182981059645083369476)) (node (lf 135802102669479) (lf 7896044212248988041232) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691900407449987498068) (lf 927847081589604404) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 66528306077785) (lf 76968229961736) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 778273) (lf 1008895937198424092) (lf 8117414167024857743410) (lf 778273)) (node (lf 68723570810909) (lf 8265006121918684200988) (lf 68723570810909) (lf 68723570810909)) (node (lf 942181) (lf 1080966173472718906) (lf 942181) (lf 942181)) (node (lf 8657969249) (lf 1098976173398310920) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7158066364012550996100) (lf 3424565) (lf 1062947375842476052) (lf 7158066364012550996100)) (node (lf 10920940896786378440740) (lf 878304194132918326) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 58829979639883) (lf 117659019165736) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315742763) (lf 1015928) (lf 7315742763) (lf 7315742763))) (node (node (lf 702640716170477700) (lf 3244381) (lf 990895278289027108) (lf 702640716170477700)) (node (lf 63225878454323) (lf 1080977173353726030) (lf 63225878454323) (lf 63225878454323)) (node (lf 64327672045651) (lf 963864886579478572) (lf 64327672045651) (lf 64327672045651)) (node (lf 7852679219) (lf 12819185706) (lf 7852679219) (lf 7852679219))) (node (node (lf 12349341846) (lf 10939293748) (lf 129754318340146) (lf 12349341846)) (node (lf 66524279119913) (lf 123154966773776) (lf 66524279119913) (lf 66524279119913)) (node (lf 138003542139035) (lf 15033172020) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846315707) (lf 120952453234696) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826971) (lf 109962438402088) (lf 7748515319844572790844) (lf 1826971)) (node (lf 1564859) (lf 131951865233436) (lf 1564859) (lf 1564859)) (node (lf 1925283) (lf 8265096213702441074752) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 129749620555784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 111056580591636) (lf 1543577607)) (node (lf 102815948431499) (lf 927843788759089210) (lf 102815948431499) (lf 102815948431499)) (node (lf 12322920488879339913230) (lf 92367299215400) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 68727060930605) (lf 4228022280) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892722831) (lf 3342691) (lf 1098999263142838308) (lf 13892722831)) (node (lf 33538661834789) (lf 123156242071648) (lf 33538661834789) (lf 33538661834789)) (node (lf 102762974726248130400518164) (lf 105564793733166) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 64329148440629) (lf 15839256684) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 14698111123) (lf 878304191582781456) (lf 129754989428796) (lf 14698111123)) (node (lf 103916399648923) (lf 6862963500321660567580) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332555767837) (lf 13423263798) (lf 53332555767837) (lf 53332555767837)) (node (lf 114852565098911132447113276) (lf 134148203511816) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319057) (lf 107213658980392) (lf 8117513256112264724548) (lf 1319057)) (node (lf 1597507) (lf 94569274638376) (lf 1597507) (lf 1597507)) (node (lf 15906709733) (lf 1638520) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 93467883945996) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1188972292932182022) (lf 3293511) (lf 828753594659684388) (lf 1188972292932182022)) (node (lf 59927477723173) (lf 13087801408) (lf 59927477723173) (lf 59927477723173)) (node (lf 16175079569) (lf 7822239236948668891180) (lf 16175079569) (lf 16175079569)) (node (lf 7449927759) (lf 9396019212) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 3506545) (lf 6936777503711955402790) (lf 1543675923)) (node (lf 93091568025198314593337364) (lf 900814493138124816) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 1008901982364893230) (lf 65426915254295) (lf 65426915254295)) (node (lf 8121147495) (lf 945866978798223434) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663781805736280076) (lf 756694358065217564) (lf 129755928952906) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 1008892084880834588) (lf 35738222026781) (lf 35738222026781)) (node (lf 778331) (lf 105565599039546) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 1098971775351734280) (lf 2056439) (lf 2056439))) (node (node (lf 88255274414894044227608610) (lf 1008900885470511148) (lf 9003074085033454960744) (lf 88255274414894044227608610)) (node (lf 117111478853765) (lf 1008898681950601256) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 1008926176720978010) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 846753701665669132) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204357) (lf 3359023) (lf 13288128532) (lf 1204357)) (node (lf 8486322024707295297670) (lf 113262784528436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127008023109831) (lf 8265006128515753967656) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789388457) (lf 131955757547606) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 15944059559941) (lf 3408215) (lf 15570108452) (lf 15944059559941)) (node (lf 131403384971431) (lf 14362894422) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092909203) (lf 116559775957036) (lf 133605092909203) (lf 133605092909203)) (node (lf 132507192107241) (lf 1564708) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3691175955) (lf 3441021) (lf 129753781469226) (lf 3691175955)) (node (lf 9076653869361651925142) (lf 8265006115321614434320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 1008911876090232884) (lf 1794139) (lf 1794139)) (node (lf 113643749955258445950943320) (lf 990868890009567240) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 188431) (lf 107212853674012) (lf 8707746006181656166450) (lf 188431)) (node (lf 103916399599773) (lf 927851484870721564) (lf 103916399599773) (lf 103916399599773)) (node (lf 106994141370981130044981282) (lf 1008916280579457088) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952513) (lf 909830483788398600) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483101701) (lf 3473719) (lf 990895278289027092) (lf 2483101701)) (node (lf 127555698237606) (lf 981884785264377910) (lf 127555698237606) (lf 127555698237606)) (node (lf 12175328513094792527882) (lf 11275272232) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15906726091) (lf 8265105228598277226574) (lf 15906726091) (lf 15906726091))) (node (node (lf 774704907479523460) (lf 3318163) (lf 1044942872669356068) (lf 774704907479523460)) (node (lf 92484965266054652776169490) (lf 981901280086278228) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 64327135158293) (lf 837765192095268910) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577896691) (lf 11946156082) (lf 16577896691) (lf 16577896691))) (node (node (lf 1269787) (lf 113260637044803) (lf 108863999754296) (lf 1269787)) (node (lf 12953526455) (lf 1080943083728535568) (lf 12953526455) (lf 12953526455)) (node (lf 8191345281055680184474) (lf 954876376337989684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1130536563082215610) (lf 91262015537160) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1564815) (lf 11274838056) (lf 8707746011679214305340) (lf 1564815)) (node (lf 11806208975238779568160) (lf 8265069172313467502620) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8929278100447367282850) (lf 8855419045659984740416) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211529) (lf 1099005860212703240) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4765048839) (lf 3522881) (lf 990907372917112852) (lf 4765048839)) (node (lf 8633913991695816810658) (lf 963877535123947578) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16040714439) (lf 8264925065921484406828) (lf 16040714439) (lf 16040714439)) (node (lf 13429788191944845590572) (lf 107758515421192) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13892706439) (lf 3309929) (lf 6936741474914936373286) (lf 13892706439)) (node (lf 64324987412517) (lf 13087244408) (lf 64324987412517) (lf 64324987412517)) (node (lf 134705007206597) (lf 927851486078681134) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528305913909) (lf 909834883244310596) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8043618171440365453450) (lf 927831143100301328) (lf 120959433146436) (lf 8043618171440365453450)) (node (lf 138001394393243) (lf 8264916049926136627228) (lf 138001394393243) (lf 138001394393243)) (node (lf 12839366271999406669852) (lf 109963377573942) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1056863) (lf 990883183660941320) (lf 1056863) (lf 1056863))) (node (node (lf 15100813457) (lf 107213659013160) (lf 1062957271447437380) (lf 15100813457)) (node (lf 680003) (lf 774711502937882664) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1008919579651211342) (lf 15906676933) (lf 15906676933)) (node (lf 3227925) (lf 101164465455116) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2885787659) (lf 3260747) (lf 1062940778772611108) (lf 2885787659)) (node (lf 11068532865973856059404) (lf 1008911880586788928) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 131956429406352) (lf 7822257251347178405932) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194343) (lf 76972190007308) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570453523) (lf 3277173) (lf 8560118003799113007142) (lf 5570453523)) (node (lf 31339772698647) (lf 774698308798349328) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116164807) (lf 109963377033268) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986798647) (lf 1062960569982378058) (lf 7986798647) (lf 7986798647))) (node (node (lf 103914654638221) (lf 89620667072540) (lf 134154512400466) (lf 103914654638221)) (node (lf 68723570860085) (lf 7084387479601361141788) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827035) (lf 13423296570) (lf 1827035) (lf 1827035)) (node (lf 2023615) (lf 13153894408) (lf 2023615) (lf 2023615))) (node (node (lf 1368103) (lf 94568939749420) (lf 1368103) (lf 1368103)) (node (lf 954873085387358340) (lf 900819992306958376) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781927) (lf 13422788728) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 294932) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 14764703764) (lf 1204359)) (node (lf 57727112241189) (lf 117660831105076) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486466154191170060422) (lf 954873083440300072) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1080992019110461608) (lf 131956025983066) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 86321394720907) (lf 3227993) (lf 891810587452260388) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 15033983072) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206032956583854226) (lf 11543707692) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175177961) (lf 108858027065380) (lf 16175177961) (lf 16175177961))) (node (node (lf 1237127) (lf 3359103) (lf 1062942977796276266) (lf 1237127)) (node (lf 35737953558581) (lf 963880281084444688) (lf 35737953558581) (lf 35737953558581)) (node (lf 104575551798932480008470554) (lf 117661166649396) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2056315) (lf 163848) (lf 2056315) (lf 2056315))) (node (node (lf 1319067) (lf 92362466721827) (lf 990889780731117618) (lf 1319067)) (node (lf 105565801365660) (lf 1008916278163537948) (lf 105565801365660) (lf 105565801365660)) (node (lf 1876163) (lf 113262583201856) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 1098981670956531720) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630618117) (lf 3359035) (lf 945863679390810132) (lf 4630618117)) (node (lf 32438747488267) (lf 1080971125167358006) (lf 32438747488267) (lf 32438747488267)) (node (lf 129206509461643) (lf 954855488033030184) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846250187) (lf 1008922873085821012) (lf 16846250187) (lf 16846250187))) (node (node (lf 3154255887) (lf 3473761) (lf 1098987168514752548) (lf 3154255887)) (node (lf 133603213631667) (lf 117660831416406) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327403610181) (lf 954858784151732270) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577880275) (lf 13154115652) (lf 16577880275) (lf 16577880275))) (node (node (lf 3959644179) (lf 756694357259911184) (lf 134152767569976) (lf 3959644179)) (node (lf 1531963) (lf 900812294920142876) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 116556554731572) (lf 1810525) (lf 1810525)) (node (lf 68727329366109) (lf 101158828146696) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6509830173) (lf 963862690173468712) (lf 9002956967253887303740) (lf 6509830173)) (node (lf 11806492703664705568800) (lf 954848890963263516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258181) (lf 1008911877969543232) (lf 7047258181) (lf 7047258181)) (node (lf 3178765) (lf 76971719688204) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 129749620555796) (lf 11208417415)) (node (lf 1417261) (lf 1080971125435793466) (lf 1417261) (lf 1417261)) (node (lf 16174932169) (lf 109962705928236) (lf 16174932169) (lf 16174932169)) (node (lf 1080994218402152620) (lf 6376062984) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 18143082815497) (lf 3260781) (lf 107763280150566) (lf 18143082815497)) (node (lf 31339638464533) (lf 8264843985735028801552) (lf 31339638464533) (lf 31339638464533)) (node (lf 134154714497220) (lf 117659421818926) (lf 134154714497220) (lf 134154714497220)) (node (lf 112434676543674628493180980) (lf 1044942872669577284) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 18143888187405) (lf 981891930814890000) (lf 111063962566726) (lf 18143888187405)) (node (lf 7010609527555859234970) (lf 95667980976156) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733455517) (lf 131953610063926) (lf 121510733455517) (lf 121510733455517)) (node (lf 974959) (lf 801734195516096520) (lf 974959) (lf 974959))) (node (node (lf 319523) (lf 837764099630121004) (lf 9003056050843736145988) (lf 319523)) (node (lf 1728707) (lf 900815594260381736) (lf 1728707) (lf 1728707)) (node (lf 7449944167) (lf 1008922878186094676) (lf 7449944167) (lf 7449944167)) (node (lf 3375389) (lf 111060070252556) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597722763) (lf 3408207) (lf 909820588183601188) (lf 9597722763)) (node (lf 130304812884109) (lf 1638563) (lf 130304812884109) (lf 130304812884109)) (node (lf 50033618231379) (lf 105564659515436) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040943791) (lf 778260) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161240211) (lf 3375481) (lf 8707755006783841157158) (lf 14161240211)) (node (lf 93694038668630720082395158) (lf 864770297587728400) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 999917328870719638) (lf 864793387331960884) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781975) (lf 1062964968028889170) (lf 16577781975) (lf 16577781975))) (node (node (lf 846764701413228684) (lf 837759151358033948) (lf 16375513176) (lf 846764701413228684)) (node (lf 35738221977645) (lf 8855274910680699322396) (lf 35738221977645) (lf 35738221977645)) (node (lf 12987084341976450695256) (lf 116560715481146) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105473) (lf 15570108424) (lf 2105473) (lf 2105473))) (node (node (lf 56628003266567) (lf 107214597963828) (lf 56628003266567) (lf 56628003266567)) (node (lf 56630687948871) (lf 819747499211669544) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 123159127523406) (lf 66528037642343) (lf 66528037642343)) (node (lf 3162407) (lf 5905874964) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 548869) (lf 3506473) (lf 1062940778772611092) (lf 548869)) (node (lf 96218610196615) (lf 13422321716) (lf 96218610196615) (lf 96218610196615)) (node (lf 12027736546106338197510) (lf 8264979106917989695528) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196222757368004648) (lf 119860995244116) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624270987) (lf 3195219) (lf 12616957988) (lf 13624270987)) (node (lf 129754989961356) (lf 13423108216) (lf 129754989961356) (lf 129754989961356)) (node (lf 102158438002440724053245970) (lf 13423181868) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1974385) (lf 115455096930324) (lf 1974385) (lf 1974385))) (node (node (lf 10182836931262867980292) (lf 3506553) (lf 103365502009386) (lf 10182836931262867980292)) (node (lf 101717107957911) (lf 79173159125008) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426882133) (lf 102262903357492) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440295513) (lf 1062970465587028060) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 990895282853224588) (lf 963877533110681628) (lf 134155988795496) (lf 990895282853224588)) (node (lf 68723839311901) (lf 7822284264148849655836) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101304993) (lf 8855401027962940342330) (lf 15101304993) (lf 15101304993)) (node (lf 8658034801) (lf 909824986230177800) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597579) (lf 3309875) (lf 891810587452260372) (lf 1597579)) (node (lf 57728185999397) (lf 10939760692) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638012101) (lf 109962438082600) (lf 15638012101) (lf 15638012101)) (node (lf 1925227) (lf 15033401440) (lf 1925227) (lf 1925227))) (node (node (lf 95118293082253) (lf 3391835) (lf 1044936275599491108) (lf 95118293082253)) (node (lf 32439284441139) (lf 1597564) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327403610195) (lf 954857687324721196) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986913395) (lf 127550328922148) (lf 7986913395) (lf 7986913395))) (node (node (lf 14429905047) (lf 3539327) (lf 11946098738) (lf 14429905047)) (node (lf 66524279136297) (lf 113259361976336) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439131) (lf 14227767348) (lf 121510733439131) (lf 121510733439131)) (node (lf 8255332411) (lf 108856348934152) (lf 8255332411) (lf 8255332411))) (node (node (lf 1269911) (lf 837761900606865448) (lf 9002893914660080746552) (lf 1269911)) (node (lf 516151) (lf 117658213859356) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 131954281152576) (lf 1892515) (lf 1892515)) (node (lf 3293443) (lf 1062960569982205960) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13154484357) (lf 3522875) (lf 108857557303316) (lf 13154484357)) (node (lf 102816082665643) (lf 864793393975787578) (lf 102816082665643) (lf 102816082665643)) (node (lf 1695823) (lf 8855446054063609479208) (lf 1695823) (lf 1695823)) (node (lf 68727060930667) (lf 1080987064193646688) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731956875) (lf 3228003) (lf 129749620555812) (lf 9731956875)) (node (lf 8929061901273685835922) (lf 1080987068958376032) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672045589) (lf 8855256906177794457646) (lf 64327672045589) (lf 64327672045589)) (node (lf 9224480056519836713138) (lf 778328) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12550643867) (lf 819744752043212816) (lf 12617187388) (lf 12550643867)) (node (lf 94905178124558541550665754) (lf 756690507358601244) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398294557) (lf 900825490804703286) (lf 51133398294557) (lf 51133398294557)) (node (lf 114852675792889672658419772) (lf 120952453365768) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10805813393) (lf 1080956280485314600) (lf 8707908141265799938108) (lf 10805813393)) (node (lf 9445602264933595545760) (lf 6862963506918730334248) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7852564549) (lf 14631370842) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 76971719819276) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1188959098322862084) (lf 3211591) (lf 765703198936973348) (lf 1188959098322862084)) (node (lf 59927477723179) (lf 12885426211) (lf 59927477723179) (lf 59927477723179)) (node (lf 16175079625) (lf 1080958476085526572) (lf 16175079625) (lf 16175079625)) (node (lf 1957999) (lf 76972189581324) (lf 1957999) (lf 1957999))) (node (node (lf 9731956877) (lf 3441009) (lf 127554489745446) (lf 9731956877)) (node (lf 64325524299797) (lf 92368640737296) (lf 64325524299797) (lf 64325524299797)) (node (lf 48934106587159) (lf 11677958190) (lf 48934106587159) (lf 48934106587159)) (node (lf 134706416615636) (lf 990900776048754758) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 51131384569869) (lf 107212048367632) (lf 134153707094086) (lf 51131384569869)) (node (lf 1548349) (lf 109961632186396) (lf 1548349) (lf 1548349)) (node (lf 121510666338460) (lf 1080963974181027894) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105583) (lf 990885382684229640) (lf 2105583) (lf 2105583))) (node (node (lf 1466531) (lf 927836092177694764) (lf 9003074072938827055186) (lf 1466531)) (node (lf 11953940565910645915652) (lf 11274715176) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040927463) (lf 1008923977697722454) (lf 16040927463) (lf 16040927463)) (node (lf 3359007) (lf 129751768203276) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 12348489748) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 548916) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127007486189767) (lf 7600923341861002149928) (lf 127007486189767) (lf 127007486189767)) (node (lf 132506789404841) (lf 14228095060) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7453250302387237781643) (lf 3342675) (lf 14093533220) (lf 7453250302387237781643)) (node (lf 11142328850567594852366) (lf 14227767363) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 118211795902611) (lf 109962706485292) (lf 118211795902611) (lf 118211795902611)) (node (lf 1657395039200723052) (lf 129749620613140) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 83418980840616371454885892) (lf 3375485) (lf 11409227818) (lf 83418980840616371454885892)) (node (lf 100617327796375) (lf 8855274904083629555728) (lf 100617327796375) (lf 100617327796375)) (node (lf 1549291054346977364) (lf 954868679756480564) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 66528306077753) (lf 9395339272) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 221207) (lf 1008913529384468508) (lf 8560136024794692288562) (lf 221207)) (node (lf 68723570745373) (lf 864776898415689756) (lf 68723570745373) (lf 68723570745373)) (node (lf 876647) (lf 13423345728) (lf 876647) (lf 876647)) (node (lf 8657969217) (lf 1044936275599491080) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1089541) (lf 3359031) (lf 1098976173398310932) (lf 1089541)) (node (lf 128105521160359) (lf 864791194952532022) (lf 128105521160359) (lf 128105521160359)) (node (lf 50033081278475) (lf 119858042454056) (lf 50033081278475) (lf 50033081278475)) (node (lf 7181262891) (lf 8265096221399022469198) (lf 7181262891) (lf 7181262891))) (node (node (lf 774698310208405636) (lf 3277149) (lf 1044938474622779428) (lf 774698310208405636)) (node (lf 32439284424723) (lf 113262784872526) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132995624981) (lf 1008900882584829996) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986896979) (lf 11409285162) (lf 7986896979) (lf 7986896979))) (node (node (lf 1507478) (lf 102265520676922) (lf 134152364916786) (lf 1507478)) (node (lf 66524816023593) (lf 9664659472) (lf 66524816023593) (lf 66524816023593)) (node (lf 120410684874907) (lf 16107044916) (lf 120410684874907) (lf 120410684874907)) (node (lf 16846250203) (lf 127550328307720) (lf 16846250203) (lf 16846250203))) (node (node (lf 1237135) (lf 109964250382376) (lf 882808886963765308) (lf 1237135)) (node (lf 1564855) (lf 10469965852) (lf 1564855) (lf 1564855)) (node (lf 1990851) (lf 954868682440998976) (lf 1990851) (lf 1990851)) (node (lf 3408135) (lf 134148203937800) (lf 3408135) (lf 3408135)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 1062960569982205972) (lf 2617319431)) (node (lf 129205167038635) (lf 927848738104918074) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893198023) (lf 783720896652492844) (lf 13893198023) (lf 13893198023)) (node (lf 68726792429613) (lf 6375505928) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11745222795) (lf 3178857) (lf 1062977062656868388) (lf 11745222795)) (node (lf 33538661834773) (lf 131954482544752) (lf 33538661834773) (lf 33538661834773)) (node (lf 121510330785989) (lf 7896071250339426730030) (lf 121510330785989) (lf 121510330785989)) (node (lf 68727597867109) (lf 15838576735) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12550627467) (lf 864780748316999696) (lf 134153036005436) (lf 12550627467)) (node (lf 138001394393267) (lf 7084324429206577840156) (lf 138001394393267) (lf 138001394393267)) (node (lf 68725987057693) (lf 954873084379824182) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 11140382728) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1581217) (lf 92367298560035) (lf 8707809066472044118084) (lf 1581217)) (node (lf 565315) (lf 7822194198753371848744) (lf 565315) (lf 565315)) (node (lf 16443580645) (lf 1638524) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 6936741460621285212172) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1188972292932182020) (lf 3342663) (lf 846767993437601828) (lf 1188972292932182020)) (node (lf 59926403915789) (lf 927847087293972544) (lf 59926403915789) (lf 59926403915789)) (node (lf 131956429406408) (lf 819749698234925100) (lf 131956429406408) (lf 131956429406408)) (node (lf 7449927727) (lf 882782499154460684) (lf 7449927727) (lf 7449927727))) (node (node (lf 3422724115) (lf 3539313) (lf 8707664934791293583398) (lf 3422724115)) (node (lf 93091568025198314593222676) (lf 94567664025616) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 47834326425623) (lf 1080959576134516782) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 111057050468426) (lf 8121147479) (lf 8121147479))) (node (node (lf 103914386186381) (lf 878294296783290396) (lf 134153975529546) (lf 103914386186381)) (node (lf 68723839311931) (lf 1080949679992504348) (lf 68723839311931) (lf 68723839311931)) (node (lf 778327) (lf 8265006138411358617658) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 11945787400) (lf 2056431) (lf 2056431))) (node (node (lf 88255274378863047984037892) (lf 1080958479508570156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907571875973) (lf 1080956277062271016) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040911047) (lf 1080987069293920352) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 8707709956493916209164) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335429) (lf 3408175) (lf 13556596756) (lf 1335429)) (node (lf 1384489) (lf 116559171977268) (lf 1384489) (lf 1384489)) (node (lf 8486466157489772093634) (lf 864783495485456424) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108474212521) (lf 14362280022) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 24740957921293) (lf 3424599) (lf 15838576676) (lf 24740957921293)) (node (lf 131403384971407) (lf 14631067738) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361344659) (lf 117659287601196) (lf 133605361344659) (lf 133605361344659)) (node (lf 16175194349) (lf 778276) (lf 16175194349) (lf 16175194349))) (node (node (lf 5838659591) (lf 3473789) (lf 134151828045866) (lf 5838659591)) (node (lf 9076653869361651826838) (lf 864770301614358544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398278219) (lf 105561438289972) (lf 51133398278219) (lf 51133398278219)) (node (lf 113643749955258445950943288) (lf 2416082952) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 778263) (lf 89620667662364) (lf 9002893911361545863218) (lf 778263)) (node (lf 106115557073053) (lf 954873082634993692) (lf 106115557073053) (lf 106115557073053)) (node (lf 1892581) (lf 1080973874617516096) (lf 1892581) (lf 1892581)) (node (lf 17248821441) (lf 990895278289027080) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630585349) (lf 3506487) (lf 1044938474622779412) (lf 4630585349)) (node (lf 15570763945) (lf 1008906383028650038) (lf 15570763945) (lf 15570763945)) (node (lf 12175328519691862294538) (lf 11275305000) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 15906726059) (lf 8265123242996786741326) (lf 15906726059) (lf 15906726059))) (node (node (lf 1171471) (lf 3375457) (lf 1062957271447273508) (lf 1171471)) (node (lf 92487031301390908245950482) (lf 116561319755860) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 51133264076869) (lf 864786790262145070) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846332147) (lf 12348809272) (lf 16846332147) (lf 16846332147))) (node (node (lf 1946378259) (lf 123156241842243) (lf 12348751928) (lf 1946378259)) (node (lf 12416639145) (lf 756690502795198492) (lf 12416639145) (lf 12416639145)) (node (lf 9224371956933029675162) (lf 963886874261880884) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727732084845) (lf 93461307228168) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8191210140627507527822) (lf 13087604776) (lf 9002893916859104002108) (lf 8191210140627507527822)) (node (lf 11806492703664705601592) (lf 7896161312436369653788) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876069) (lf 981890280205271104) (lf 1876069) (lf 1876069)) (node (lf 3227913) (lf 1099008059235991560) (lf 3227913) (lf 3227913)))) (node (node (node (lf 79187223900077411688054791) (lf 3547567) (lf 1098993765584617492) (lf 79187223900077411688054791)) (node (lf 8633859947400709554314) (lf 981886984287633466) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13893165199) (lf 819749693805723692) (lf 13893165199) (lf 13893165199)) (node (lf 132507057873069) (lf 108858027065352) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13892968591) (lf 3342697) (lf 8707628905994274553894) (lf 13892968591)) (node (lf 64324987412501) (lf 702640710196887568) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364932) (lf 1008916279371497518) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329300533) (lf 945863680263340100) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 1286173) (lf 954852740864573456) (lf 127556503011396) (lf 1286173)) (node (lf 102816351084699) (lf 774704905868115996) (lf 102816351084699) (lf 102816351084699)) (node (lf 105181121531399715726983196) (lf 116560447045686) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 1007735) (lf 1044926379994693640) (lf 1007735) (lf 1007735))) (node (node (lf 15101075617) (lf 94568939159596) (lf 1098986069003272260) (lf 15101075617)) (node (lf 1614019) (lf 774711503206318120) (lf 1614019) (lf 1614019)) (node (lf 16443547845) (lf 113263120416846) (lf 16443547845) (lf 16443547845)) (node (lf 3277077) (lf 103363488743436) (lf 3277077) (lf 3277077)))) (node (node (node (lf 5033271307) (lf 3293515) (lf 1098969576328445988) (lf 5033271307)) (node (lf 103915460059277) (lf 1008911876090257472) (lf 103915460059277) (lf 103915460059277)) (node (lf 1080987069697294480) (lf 8264979109117012951084) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16175194319) (lf 1044912086343999500) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013723795) (lf 3309941) (lf 7231970444888118886438) (lf 12013723795)) (node (lf 65424767508519) (lf 774698309066784784) (lf 65424767508519) (lf 65424767508519)) (node (lf 118211661586583) (lf 12214255668) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 115455096979538) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682637) (lf 107212853116956) (lf 14764703832) (lf 121506840682637)) (node (lf 33539064438813) (lf 900822190524940316) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827031) (lf 954873084648259642) (lf 1827031) (lf 1827031)) (node (lf 1958111) (lf 14093533192) (lf 1958111) (lf 1958111))) (node (node (lf 30239724216359) (lf 107213927448620) (lf 30239724216359) (lf 30239724216359)) (node (lf 1026930679425286276) (lf 100066832859176) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15503777959) (lf 116562057658446) (lf 15503777959) (lf 15503777959)) (node (lf 3260709) (lf 97859890610196) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 15570108436) (lf 1335431)) (node (lf 31338833174537) (lf 119857706909748) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486466157489704943750) (lf 963880282695057448) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8855486620552901755048) (lf 14630715482) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 95117487743115) (lf 3277145) (lf 97862440861732) (lf 95117487743115)) (node (lf 1071961176664260750) (lf 16107462768) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929206034056095482002) (lf 11543740460) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 17248952557) (lf 111057050353700) (lf 17248952557) (lf 17248952557))) (node (node (lf 1499287) (lf 3383707) (lf 101167015591986) (lf 1499287)) (node (lf 31339772813353) (lf 981894679593959440) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825608357357961242) (lf 123158724870196) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615731) (lf 97859890479112) (lf 8389615731) (lf 8389615731))) (node (node (lf 1319063) (lf 92369915904040) (lf 1098976173398622258) (lf 1319063)) (node (lf 103916332482716) (lf 109961632743452) (lf 103916332482716) (lf 103916332482716)) (node (lf 1876131) (lf 116561118134336) (lf 1876131) (lf 1876131)) (node (lf 3195139) (lf 909835981346619400) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483200005) (lf 3391803) (lf 107758045659156) (lf 2483200005)) (node (lf 90068884532267570048622626) (lf 100066497855542) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1053962173398212802) (lf 954855488301465640) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846250155) (lf 8265123247394833252438) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301739535) (lf 3490145) (lf 115454627168292) (lf 5301739535)) (node (lf 837769598262853778) (lf 1008926174237950042) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972254741) (lf 1008901980485484590) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 13288333382) (lf 16577880243) (lf 16577880243))) (node (node (lf 6107127827) (lf 878294295977984016) (lf 107764756545596) (lf 6107127827)) (node (lf 33539064487979) (lf 92369446043676) (lf 33539064487979) (lf 33539064487979)) (node (lf 53332555817045) (lf 1008923970718318644) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727329366077) (lf 103358119837704) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 4362346513) (lf 963877533915988008) (lf 990895278289256508) (lf 4362346513)) (node (lf 106115557171361) (lf 954848891231698972) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047258149) (lf 1080969472007602240) (lf 7047258149) (lf 7047258149)) (node (lf 3195149) (lf 1098955282677137420) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 134148203937812) (lf 13355901063)) (node (lf 33538124898341) (lf 102265521111098) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893181585) (lf 11543150636) (lf 13893181585) (lf 13893181585)) (node (lf 1080994218402152620) (lf 120952655151112) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10035172900632860393480) (lf 3342701) (lf 108862791794726) (lf 10035172900632860393480)) (node (lf 64325255864357) (lf 702640715028725776) (lf 64325255864357) (lf 64325255864357)) (node (lf 134155184283844) (lf 119858445107246) (lf 134155184283844) (lf 134155184283844)) (node (lf 134706416615636) (lf 1062957271447494724) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 51129505521685) (lf 1008895936393117712) (lf 13288276038) (lf 51129505521685)) (node (lf 9224227824150620029098) (lf 783712105391308828) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709890928797) (lf 12214796342) (lf 123709890928797) (lf 123709890928797)) (node (lf 909407) (lf 846770192460890120) (lf 909407) (lf 909407))) (node (node (lf 352291) (lf 878304193461829676) (lf 9003074065242245660740) (lf 352291)) (node (lf 1613893) (lf 95668786282536) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 1080980472224153684) (lf 7047274567) (lf 7047274567)) (node (lf 3391773) (lf 115458116829196) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10403029131) (lf 3457359) (lf 93464394285092) (lf 10403029131)) (node (lf 103365704237196) (lf 1638595) (lf 103365704237196) (lf 103365704237196)) (node (lf 63228026216531) (lf 7896071249239915102252) (lf 63228026216531) (lf 63228026216531)) (node (lf 16040911055) (lf 97862910623764) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161436819) (lf 3408249) (lf 8707773021182350671910) (lf 14161436819)) (node (lf 93696104730989123407855654) (lf 109960826880016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1108007568553951382) (lf 109963645501492) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781943) (lf 120952655151192) (lf 16577781943) (lf 16577781943))) (node (node (lf 990879889489084556) (lf 864780749122306076) (lf 127558113624156) (lf 990879889489084556)) (node (lf 35738221977629) (lf 837755300651417628) (lf 35738221977629) (lf 35738221977629)) (node (lf 106390194929471084095537184) (lf 123157785346106) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067577) (lf 15838576648) (lf 8658067577) (lf 8658067577))) (node (node (lf 56628540137479) (lf 102265520603188) (lf 56628540137479) (lf 56628540137479)) (node (lf 47834057990151) (lf 819747499480105000) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642341) (lf 131955220676686) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211559) (lf 127550328438804) (lf 3211559) (lf 3211559)))))))
set_option maxRecDepth 524288 in
private def p32766 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x184214534d8ef60a640db534b80c217dc20f534981a6033c01643e7879e0f9a9a3c56b0f2215fa8e5d01d229205847f15053a0a6129c26084bd2079414e82984b5096240fa829d0530992472a24dc3dd09354d161d880cb24614cc60909330a68704e40b55341896a473299fc1bd118605ac3f2c8570fc94cf60a0872908fa147a2c1c56b0b053106285850718814cee2f686209e5b19d433985b486270ebc08f83129e2b22ec480c90312013c467888f1502ca059c7854f159e5a058478a53398bda1872788cf231e22058c7cb5337a08a475c25491d0a3cb41848ec84b323c94cd61e78041021a4b9c1f3449b8d8a126a63cc3dd07ae13725abcc79171e2dfc1b58b56a6670514050817ca66315dc37e84130a0146f681d91bd096646da997d15b204612cc8ba4d7183a204b224dc0ff093531e66b88c8306da31e2996c5a50042084a1b0c3ad06c14cae0e88588a65318b403a859504822334408c84910214c9e0e281a703014c962fa85f10ef54c8e123835e856f078415b4d7186ee0e0c6b8532184e23f0a98fc3dd09354c762ef80510c0e4c6e035931991aa1ee645a87b8a62f047c18b522183c617b41074815a442205298ac0bd05210d8e1d68362a62719040468258a6231dfc369874885430ec4150530f875607241e1530d9f9a3f5c1338fe6a6170a74984c6810cfa16d21f1c3cf07c54c1e0ef807504854c162148455083d4c0e58c8b93012e321a1e5c79707954c062de83e6a5ff1e043a452fd824213fa97dc3ad0d6e1aec1b252f9807a0fa297bc19d034e04aa97ac1df00f6090a979c6e30d7213621f4c5c307d1218645a8860a5e3069c09852ef81e200fc17484b52476492a976c8b50fb14bae0f3811d01ee084c2d182c2a5d3174c37052e790c61f6e42487daa5cb16842d18734a5c716642cd87349a9717dc6a552e1820a05aa96fc50b0afd4b761d5879703ae0f1a96dc79703ae0f2296cc66b075202f414752d79222244c47252d58cd6193434752d38f0a0ee2968c56b0f1a1602967c1d307914b361e785c307c94b2e2e2862d03be01d493082412593487c3f852c790421f42962c4c102194b0e03d82409043242c41052c19932193471352bfa57e17242e291dea57f42dc2e090b88267422410d90dc825f04bc0cf813286030e9c18052bd80ce4aee3da885aa5130e8c94452b9806e0f9295bc3d900b6035c20f52b5860a352a959c08308814ac60a4814508814abe42592ad923e2052955cff504364012954c8b9254f244c3ef52a5824204c2951c78d0ad619a422680b58d22488443d40b18162004c05a421183c60842950c0830885352e0f18d4aa53f0eac1e5529d8b9e187294dc19101c14a6609d8520a52f19ac34852958cd607dc148529381061112948c72b092214da947c5cd0c6a197a946c56b03864a242c0928b90a622fe46088bea513070c1de5287823e073c19a8130a50b1ca40a08346a5070eb439886730ef54a062b9855f0b1149fe2ba83ad0e661dea93ec6c501fe0b0a93dc0cb030f074c0754185830a06740c3527985ae1324077810ea4ef16fc0f852758bca01542045273839a04c2938c21b03de01a4937c7f30f6b24343da526d82ae14542b3526b91b61fd2934c22903dd499e39e8654a4cb1e7442c52638e7a131c36e526183b600ec13781f2a4bf18ac329525d83b60b9412f81f2a4b7073c09647d7838a04b23d2c85f0f4a1f5c084525987ca195492bc85d11b723ec46d525585ca494639f86dc9013494440452538f4a23d436e487190e249464858858a49f171c02084c907d1493625a80f1021d492e2e482e903e54926380812709fd491e0de819b0afe1f9c48f88b6a48b0f5435580f10911490e071891112261f22920c10f247f1fdc91ec8e10fad48ee3fb87a50fae043291cc19b114e244c3f4523790e2242c3de5235808a0fda919c1a1033e0a843b98316a46319e4150522b87b648aa917c5ed045e0c2c02e8212a45b18ac32a522b8c82023422152299042242c4795227806a00cc7fa522587620a7a90ec5790d061162401c4212215001e003800324391eb63d6880290032004436c8b510d9488e3b08691123a488648f88e290cb242c438479d8f3a219283ec62d0c5641f290fc90b1011234609081b691171e9444547a18f42234243bc5d110ed20963d2882490cf1e84433521d8c5610d290dc87311f6222290cc8d90ca9485e32a921590e2242c46c47ff921a1ffa43bc3d7084e0fda14dc3b105351ea63d488768ffb242c3fe483b8ffa242c41d480b91f6202a909c5e10c0d1f2e45e866591d61f2a092c123024a00b2330c6650b321982908c11d023600b21e4c3ab0791483e05e80e29a97018410946e9872607241e443bb87460eea371c6e90b361b8a5f9cbf306560c741948bfc97e72fcc6a5831f182d2fce190832d17e548367e6826f2229482e7e1909704d241e2904c26f1fd1481e0e29205823e04c28ffc145029211120f7c1db03dd0b6e0f185a3057a085216cd1ff05b60b6484c52038ed61d8c0a38360a403421c16a9120a3ff4214172913ca3fb1dac3b491fb80b201740db51f9866e047c09751f7808a0fe28fac4a5096e41527dcc3cf097e0f8a786cf0d23ea00c401a8fb8a3eb3c3478b803b1e153c360198039007e3c328f9c27104ce3f328f8c26704da41e28f7c1c30771) (ReplayFast.packedGroup 6 0x8ec47192ad107a4e3414753ad82a61ccc29c46938ee61402346c6930ea61a329d5c1bd0b014ea60dd93a78f1e0eea9d2c7cd10a54e8e0659224a7431e441dd52a9a6964aa40b6539f81964e129cec79107764e6e9458580a73302fc225539791d21a429cac083016523be42a88eea7274e1c2c15391839616229c7c0cb01d54e360c88348a71719a434853898b024e1e45f88eca70b19e491253838d0648929c0c67105214cbe829932ea6ff17441f9537d81c61f3c34847e18cca1f829bdc88b10bd4de6391851ea6ef4b5c3a553758e964dce47888b8a6df4d2c9adc7cb01c54d36111909487970eac1e5533d90221fb299bc8c7116d4ca63d387eaa647173430e53218336232298bc0e10d1e1f3e3e788eea62b171c9ad530b881a1402980c0bf01c54bbe7878f7f04d23d6a975cfe5230a09a488952df91d21a3a96ac67905394b4e42388c2a59703fc36282c4a58b1d242e0874aa5870ec49a652b983be4ca294cc5d30cb5491e2b59246a4b30f3c92c429f83c60a7a946c1e326dd49e61d79316a4ef0ec49855271806a49c2933d053266d498e01992c4a4bb1e2496f52558f024b52925c5c124c548ce2e49254a41f170493351ef87464a327dcc56d2679249e01b9300924b09b4990492387524c52490c3b12645247e08f92ea923b0e8c969491383b64bba1f4c3cf07d1244613792ca921b0f3c95c490b8c5e4b0a481c56d253123ee0d1923291eb00fc92548eb8b924972460c1db24ed0ad6020927883c3078415a41eb83b607aa1dec3a307790a3e1d4828e847f077c11f424383be090a122c1df048909060ef824088730f4c21c48b5837e483a2c0c56b0b01100e1e8840288130f442044303874e0c0a101c1dd040508060ee820085230ea4148428b87520a2a21ac3d308690bfe1d382fe85fb0e9c17e4345874a0d12146c3a9051907c60ed81f083db076c0f641f383b607ca15cc1e1057122a61d191ee87730e8c1dc43b787460eda1dac3a307690f961e783e490af01047dc43e1879e0f82243c3d5090d10161e88404880f0f44203440b87a2102a241c3d5090512161ea84848a3b15b428e45218ada1482225c57108951ec642b87b090ab215c42a484790ae211a41cc8571071207e42b881e8f9f215c3e7419b9182066a449c8c111251f8e46087e2910323044404849918222a23e6c8c10f99003e424800e8ff721243fd47c590921f123ddc8490f7520a642488288f4f22d43d348b1916a22c2450c8b511411f0e45a87c2911b22d444647ab91d61eaa474c8eb11d121fe475887e903723ac40d46b392061aca448c903112120b6481882c912f240c44b48f192262442453c913114d20fe489883e9027244c40948c7923e231a3d7c91f0f5d229648f88a490f7247c43d483d923e20f2417c91f105d238647088f4915f2384457489f91c2227a456c8fb115921ce47d88728f8323ec3e0489b921a226a3f7c90b0fdd1e6e485879a910b242c442476192461d82466c9270ec1232e4908760919324943b048c7923a1d82359c8f10d6516564648594918b231c2ca47ef918a16523f6c8cd0b291fae465859483371fb40cd47e78fd6066a3d8c7ef03351ebe3f3819a80af1ebc02b47ab8f62015a007c7ab001d1e9e3d3800e8f471e8c007479f8f3e003a3cdc79b001d1f7e0de856b0b0222e448987df027205ac48887250e9222dc48f883d05ae0d1e1d2834686930e941a4451f8ada147a278c56f09e113ce2b784f2889315c4224444d8ae21132219c3d3086510de1e9843688630f4c218448987aa12222bfc56b0afd15f62b5857ca3eb12fc8fa535187ae4d429a3c1c3268d0f2e0eb83caa65715cc99551f787ae47da97ec57725f94ad62fb92b4a697070496852f58f224a22959c62f25e94ac61ed92b0a5430f6c959529387b64a4a927c3cf249d49862e29260a503072c9405285874a4a12948c3db254149d61e89274a46b0f5c91a45758aea4a42918c3b124610a761d8829c85470ec415144598af21162129c1e504a5095e0f2825684ab079412a43f787ae0fda299c5750a650fd61eb83f487f30f5c1fc43f387ae0fca220c3db088110fe1ed843e862f0ebc18b4319875e0c621b2c3ad06c90d7e1d6835e86bb0eb41ae421383c6084a107c1e3041d08560f1821484b3079412c42bf83ce0afa161c1e70585127e1ee849e89330f7424c420d83c6083220ec3d90839140e2bb85028a0315dc28044ff8aee13fa18ac3af06291ba61d686e8858f079c16342c183ce0b02162c1e70589096e0f2825a883f0f6420f441b87b2106a20bc3d9082d10661ec841888870f6c221444587b6111224ec3dd093913ee2bb84fa89fb15dc27e43c587560f121e3c3ab078d0f0e1d583c28b1315cc2c4453b8aea14ea29bc5750a6d14d62ba85348a7315d429c51ff87b647fa996c3d926954c4e0f293128b6716cc99652498aee492293ec1e724f921de0228876a45f078c91753718b9e1b8214fc20d042617c414f536f9a96084c2f684288fd31fa40cd536d80820f9a9b5d2e707cd1f6645a87d902194da62e7861d26cf168c3704805920620129b2c121025520ce4818832a45348a415b53638cf21a8a9b0c11f067604ba9afc1c502554d760a3817ca6b71b6c1f3886111ed4d660779334a6af07241e45355839e0f229a9d2ed11ed4d462ea83f8a69f)) (q (ReplayFast.packedGroup 6 0x7cc935922caa73006c056553780ee1fe43e1809aaa6b113c91555338bbe100aa98c523252554be03d862f086d54b603b809aaa571c3426086daaa53175c26a91f6aa4f18d432d55258ba247daa91c81f119954861d683b12a2950161d683b12809547e35d82c09a0f0db46835437a86e026aa8ec0750135546e2e786e4aa331ae4373551796ca2d8c1b78b70aa2b02041295513821a48fc46055118bbe543e0288408aa1300fca84550d8bd61072a85c6b101ea121aa84d23b03e1541e0f986db2a0b23843fb55038d5a1b6aa80c1b1034604c2a7fc1b1034604aaa7ec66b0d1d53ee1c0891ca9f30e9439288c69ad735ac684836f19fd35ae1ba83811ad553de3c793d3837e4f4aa7ad3eb03dd53ce0f281e3053950be361942ea9e31c943a5530b805a4d2498554ef807e07aaa76c5d7246953ae91282a1049608242da54e983a204842c494e78eca1402a72c6370cb550ce06294329ae70e346b954e38eca1dcc351547b8a821c8c3c181bd281e0e34a3d54e1839e0f0aa6fc06b24de07c2a6ec04f006e01aca6dd2bb07c553660a987330a6d51f63c1947ca74b4e941de54d782721c941a354d58f0615042c054d3872e0f22a23c1c1288d534637b81190605533e150867d0ece1ba2a66c8331081532e2a78c3ea993089484a54c78b960f9aa62cf71227208a484254c38de20c0aa60cfe504de4252a5fcfd504de4212960d2c11c4552f6268853aa71718049c554bba12245ec1378fe0a97319343a754b7824e140aa5ac723278152ce84c9209231152c6377871881f303f407c81b6a95f122c27d54ad8022006c05954ab8e46151497f54a9875a051c0db54a7828e0d8a187c2db061d52968438fd704c2441aa37c11928dd528e04094a18c6e095aa4fd2af051d4e860e193a0a78f1ca49e3549d837e4b643c792ad10960ef2a1dc0971f851896463943a8c47188c2cb8624a53706e43e687e32535526e05f81b9281e52663e580e0a92f046437b819b106e0c02a4ac0d304160a823f3c7e701c1524e24584fea90f521c0a682bea923013c10154718d0651c2a43d27d290e0b02a47c7970b11523631f8258a9171c8c3a55465a8ca05aaa44ce250a9e2ebaa43c6c30a6d51fe2a5947e90ff21fc45e5485854e4a12a3cc11928f1520e0938500a903152c392947fa5fe4dcc9a5547d8afe51ee9b98748a8f315bc1d286f7054e0c0441c88cca7831e0c9e05477a6920a82a3ac3dd07b614d2a39c2a7224151c606b82a0a8df1bdc180546d8db2041483053178f0206e43268097262d51ae39287231b1151a6199929f0eca1d9ca3154678fca05b2a32c7e310894b7e326878326964dd445e875925bd1f7e2a787dea617092491247a982424c2a225c44d0896177c3d48436a8c7081415081af062d51862459248a8bf04f41a35409872250229c1c0d7270551763e28862826f040409b545b8f42216aa2cc1f50bf608d29a8c04526a150c61d69430a8af470481984c9235d51562f9841ca8a711ec26e44e7909204ec391819b09ce147aa28d2a702d9513e2cc85a90dc9513645388b8a8970cd496e5449877605b43f18852a88f02fc0705445a7d60f9aa06c1c502f95026a068247079206740d09408a8871dbc9e85441838e03aaa1fc795259d501e09c94068287050c0a2802ca87b0484280540786f6501a0c1c14903050c3e18782c28fcf19943f3487d914e21f2a1dc8e30d1d50e60e292f702f9509633580bd116e22f4956866511d24b64a1280e0a86f1f1446f54358df21deaa19c671089550c63968361285f1afc3bd542d839250ae3ca83c8a85319c41475427838a0602a12c2690d1d508e30394218f421fcaa0fc7f10d5a1fba8ffd1ff08b1507642988bf0b051ea63d487eaa83700f404d54198e620d8aa0bc48b0a6e1db427f5415817a19ac98b53b9870e4ee2a09c79526a91bd60dc940f06f61bd2a08c0bd01c1503e2a787830b01503612387630ece0d8c0d493d0a81722f44748665116e4ab405e866b252e248c11180e2a8134f443b78362a80f1c941a454058c6e0952468c57711a1500e3c2940187761d2c9ffc8f110994ff611d8348a7ef029c9fb53fb8f2e4f2a3dfc09b0c0e1e843df53f983864e729fbc0cb27b14e4e9c9868ea7eb122c97e53758f1a4dd49a553f3808a0fd29f8c1f504654fbe18d812e8cfb0a6c150867d04b14fb60eb8588a7d71fec43153e9817a08ec07092d927cf4ab43e353e5818a11323e7c7cf01c14aa62a792a8a7c71e549e553e18e6614ea9e5c1cf279504de09b816aa55306f404b934b255222f40c8866501c14f7e32c85b4a7bb029404f802ca7b714ec29c848b0ad104a60d081af025113ce37b811909e51bd63928139074a153c3c181bd0ad622dc45c883d254e23c41a4834702d605b43a58749258a01d431686ad01de194c46c921f10421fbc12082b70dea19bc46353d9839a03aa9ebc11f06294e663349398a7ab02f49e9c3bb274a03829e7c66b279d4f461239224a79f4ea49e6c8ef0d1d4f2e19c929e8fcb1f9448d4fd19fa209bc88e53c982da1f8407053c7828214829e2c1a1278706bc09553c1a6ea160294dd29b02d94efe2f68210a77b17541f953bba74a0eea9dcc78507754ede0a48538a76b19a422553b38bee10729d8c13b0a921c8c29052a9837a4aa29d7c1c502fd4e3639292550cd6) (q (ReplayFast.packedGroup 6 0x57b43798f6109c63d92379c6f303b601d4488879b075219bc08b80c103fa10043d58760abdb3dac7d0807508021e6a414d26103e609847b5459580220054017809909420fb479786410c6a168431386ab07aa3c5c7a58f371e7603c42e0826903be01d4462824105123d14aed8487111e222c414800f0b2a0adc0fe82f1042a3cd2aedc4e109c6576a462c5a10c4e0f54407880b111a1e9c462848709c21004aed4f2f9e5e57a6af482d505ae3c5aaf4cf1f05d23cea797c6410c6a16a42d086ab07aa0b14161833d1e5e3c5c7a58f3701e20b840ef80751f3a3cf44078305111a1e9c79a848700aa1384aedc41d1e813cbe32086350b42189c0ed82e90b920b7c7988f1b1e4209bc7ce8305243e202c78c87f1118a07bc2f082170c423cbaab1d307067a0b12936c5930911493634e865b0b42566291ec5eb08353ea61358fa8a0cb49049304f27883a3c9a1f8c3f11e394176aaa8482a0b70b9413581f28a2b0d2c12c43f187e23e0428a8f38a0a31c342864f6785ce05849264f118a2e381a28ac4b50d5603c404c802f03b60ba428a8f11249a1f4491e88850fee122447a825d04c2198c31b86351ece145c7b14f118a2a026402281631e2240047b3904d84c2244a800c63704f2198a28ac2e903b612d4078802f200223d412e8515249a055c04b904d1651413e31b865ea09b198423685688a2b1aac04c83f30fa2221424485150cc2119c2b0500185d212d435580f120013eb62d182129f530b8c0b0924103e53e8e31a844287e302641f9802f08f60fc42118fad1f5e3e8c2548fa89f5b11ec25a904d209e3eb47d48fa0a09f0ba425a80f12475413623d8f451e823ea627195dd1c090fc601783f1096a3ea47a48f450e1a3832805c73d1c1d3ea625a86ab01e20ba47d48fb324c21fc43fc87f7110a4bb44708489249a492c28a81570ace3ec27d4cfa91efd40063f887f9110a4bb4244926d24993efe2d082109f6b19042224fa98b920ba425a95e887e302641f98fb707e23ed27acd42103dd0fc67a681db0b7203c40178015002610847d18faf0bbe138c25483f10806111c7d48f5924753ea61ea86a50b52121c221888b1f5218ac2ca43f18b7203c4437886b0ff6222c93084870d4a3d6204cc0450bae17541f783f10ba2370c0098015005e026425a84a922f9026604c95db20b501ce1ea80f300e61e6a04cc0991e66129c79540998b3616642db8fbf01324004805900320a208a4137844303de111c3f8879d2bce113c825500b8b3216dcaf6900b094e4132824c561029215a2823c5610ad240b60a4853aa017110c114826f03de1fc43ce84472bce129c2279046a0034194800904f2016110c3f884470f3a579c22790488133026483284a720b9402e114900b2ac640b204cc099200657b62538ffc813318ac03b822904de07bc3f887f90fea21943e188db2bbe0264329844701b61a1c2394fbf9f7e129c7de500b83de09ac1309039201657ae1a582c4abd31aac07892610fe21fe43fb888525da2384244924d2a56492c28a81570ace3eaaaf3c5df00a2101aaefc077292318ac21a525185ce49440b088f725da49327cec62d04d24c1a7c8c30504253db62f094908fff177c303479f8ffe1e7a7acc26f05a60b8c7c68f9d1f220b147ac833d06960874aef8f6c9f230b7416183051f215796aaa8484abc70c1416155e1ab8a223aaefc62d03de4b24983523ba4764982aeec12109f9576e25484a720c552de38094b6abb316642cb844f0836485e00d84429e27010c0f9482580ee18ac90b8434901b00ec01a8f12867f00fc19f80ef0486203490f88250fe20ae42c681f2abaf008c05955d5a6f60f9aae9c023015d51260dd9448aba303bc91d55cf81ea1ac424455cd8f161c641de95cb90aa2422ae4c78b0779571e3228280ab8b1f6c08655c38f5a218aae0c01b015d56fe00a8023015956f61f392570ca556ee1d683ab0736029c1ce55998b9a5662adcc023057d494625a86ab24a156de1d683b12aed56d638786daab6716a416055b184de07baad7c62d241d56b628b8436ab5749ac32955a980d2569e98c8604ab4b177c30255a3901e1f0ca8e55a18d724c7aacdc3ad0762566aacfd2bb07cd567601b83e7257601a2acdc28704fe18dc12d55998d3a186aacbc86d0fd54cf6317933d2565202640483e4ab2b1eecabe555faabe2352ac9c5a10cc554fe1d683af07620954a9f8252ab23168432d558f8ba61b7cac6c5a90cb5562ea7e88151245562631a9290ab0f174c36f535989924d62ac2c03f044a537aac1c5a90dc156061d5833aaaff21841f45445a88a07c2ab6d56d03e155f6028806aaaf70b0415f85a32af3007410a55778102096aabac17b050155ce03a8098aae31e84302556f83de55b63fc886107c955ae3ce88591219557e028955ea4df01449375569921a559e43195658f7601aaab1c03505aa2302ab0d26f03dd557e3dc806aaabb1c346e6555b8c5e10d29a9c5a10885498e07782d72a9a4d4c931554d8b760b5caa65559881216442435557890e5556445886aaaa716fca1188c0a4df49bc035531d8b761c3498e55518ae203140cd554f90ce1e7aa89c0ef05a6544aaa6c6ad2a55552e3cd87b300d555263d387f8aa8f0ebc1d895458bee018410a5543807e0b74a895541887e1104a9fc5a12a7b006c10a553b8b8a) (ReplayFast.packedGroup 6 0x58062f385e90ef557fe2e89234a6eb153c9ba54d38392534a16dc50b05b557de2ae95f6abfb1bc418055fb810201f491255f98b0221fc22655f7891657caafac023002a03a40bb80acabe7052429b55f180be1062af7c1a7033e05faa64c5ef08354abe02d81b6a48308aca644449817e11228d1d1a320520b347fe51a385c60b3c84f5199876a4abc4915063838e03240db504b81de4902813d02705aa0b4c8255027a04e0ba48cc502ba0c6468c174902aa0c70b541699062abdb4c948fd8212abd750bc16255638a12558a176c2a705d919ee33d85b4abb702f4a4c934aa3df1e448f755c58c9a1e0434755bd817e19a4226548f83ae523a7aec0431eb956be0408258ab5b19a44655573827655caac9c1c129a955ce0de816caac71e24a58554d9186215497a42b78d5a0adaaa1c517175154ae2a18e10aa1709ec05754f589c6542aa6fc0ef05a64cd261ccc390a1230eaa4fc6b9093d517635d95e2a4db1aec3705241807e49040f841418a2e49b40a0545b80020f9a914c0ef0d5a48a4aa6544583b623d4964890a90db579c43687f8a803175c8fb53b3845216fc16e9543001656129cbc22903e11f4e3da87d2a70f00fc08652f98b52166c33152c780865112944c08104ad4a163dd886e9e2312ac7885271809e537a934c305058149762ea9234a4a70b0c1b25251879e130c7a2925725f148ee182820ca467013c938506590c61f14ab9504d90ca577a7d9c5bf24d13ea62df81ee9f4f18dc12c4fa583861e441de928b268d3e86a2e83e49f3f153c7104f958a2e573a789c5cb1e253e1e43995de9f073c5438d4f698c56145c2184f65a4a6217a7b1c5972b253d866968b690a8634aa7aec3e727d63c4a7a2c2692b5d3d0e2d4849e9e8357144314f3b867a0e72797c6bb05893ca601c80f107aa12cc3d292f88ea711343a985809e4f0d2c1cd4f2386960e62790c04329ea0f9a78fc0c528513c6e46285809e33143c78bc89b10b539363c89289018a19c4a4f41b3a46a03aa0d2c1b3034a04aa549c78f0cd206fc488c8110779232e3c6934b118b4e1c34848298f1e0eda408d39710a11fb60e187910e4615041c094fb0de74ffc3a446ed85d207c236dc635087d19be399815306c516562c583e68a2b09f405844878f0a1c8ca0044018c560fc62e195bc862f01849d942db8ad6152c368925d05733c5438c4245866e0c5a0fec0ef0d5a0b5c08692c7057107eea2d860482bb1c4c110860680af015c79c4117860a0b6c16140c18b7654aa02bcf8107e2030478e805705d21284017923a80af3e0478e8913022e00bc0608f810b920fc42508f1d1f520ba402b8099002609740ae85c90ff2198c41485151f35057625087d8822f00bc0608f8107e23c7402b80990026244c12e826f04c217242508fa905d21aac3ec87f9104e045c33182b910520cf412c41179f063e2c8008f5c81e717b47c8405780ae03060788f1c80af0fc47c080f30b52189c35583ed094200bc00a801107aa015c78b8f2903b6172403b81170fe20304af482e505be0b141618f231e420cf41a583051e363c64130930703de4cf440781fb0f4d045e2d0862707aa22143f7879b090e13842008f26818349840f98f3104c218dc78d405787e23e042d086ab094200bc02b82d70182578408b40c19f020fc402b82d7094200bc91d8f81122609847bf86371eb5015e0fe815d0b920ba402b80c101e6168431386ab07da128404c802f07aa223c3f68487048a177c200859511ea07c413082170c423ecc31b8f688b2b16843f8879b00ee3e9cacc8fa4848b0fb400885a109c210747d08637209a3d820fec02f02ba128417495c482bb015c06080f30b42189c35583ed09420264017801507aa3d2c7a18f3b0c6e01dc79b8117111e22343ed8811001e05743f581fd1e7a0b8408641fd8b52189c16282c3067a0c1412281fd1e6905762dd924d1e91050603b95ac822f0fb42508011090e576c7a240c183b6077c7a586371e6d015e2d485a107da00bc00a801108f6170492880570182076c79b8f3b1e7e0d2c1638f452492576c54940c18b82189c35583d5022e03043f7411780ae00bc2e092510b5200543f880c31e6e3cecaf58f3e818709bc47a40c180ae00bc2e0925101e6168435583ed094200441ea88850912121c270841d0182030c3cd84011e820ba491d40c380ee3e1c7ca8f63069635d2060c56d10ca0e9494287290282211442480c10f3601dc7a1852105d2058c83240c1822e10047a08f9f05d24194aef815d0186066a02bc02f0b82494431386ab09420f540ef82690182015c3f740c184d201d40ef802f0b8216a431386ab07da128400a80110fe223d40608f3a80af01d40ef921f260e015c12040f38b52189c35583ed094200bc00a80110c6a19042ca80f31e2e3d2c79b80f10b8209a40ef807501832314ab1405787aa22143cd8489090e045c06081fd08024a1441f805681e716541528011002a00bc04c84a107da3cbc32086350c4e1aac1ea81db0b921bcc41480f101e61fc43fb8e4f1c9a3cc478d921f0fde2384137923312224c1c36e86db0cde1c943bf86ed11961eae41f83468b2b165437980f501e23c7a379c4a10b92004400a802f01320fb479786ab0c6a190441487f711c21b6c36e877f03b6189c1ea87f10fde22142d08489090e15b42708723083a)))) (q (q (ReplayFast.packedGroup 6 0x1eac4185713833e16221b9c37306ea2e42b88c55b276d5c3e3ed88d6adf31e2cb7c4835903620d2b86c38d02d55b3eb678daaae1708dc1858232ae13572ca5857078c62196a5c5c54117155c160e18582ae0723c43a24f838f121bbc2848f82ae031034a4156ff81fe1272b7ec11f2ddd57e63c195f895bf2b7c1c0838715ad2b7e56f837f160d5bee00b8025015954e60089538adf31dfc6de565f8ef21ddc3b98319036e597cb41c7790eee03dcb415489a91238b2b7bc5ef083d5bd63fe8f6c8927124c29d56f38d760b0ab78c7890f1636e2249c539092615a2b77c05d2db55bb637786f11ac95bae2f78416ac93067cb2456e9adb608ca6dbcb910a8636da5c0c36906fe0e045c054698d7651a26c9c1e5050535561958d549b23364c6cc85071b214c1698285ef08515b9e1b0825a9ac71bc46b15663acc62d826c4c13b0272362267dc6ef19f558ee2e1963a99832d6c1c38cc096bf0dfc1c08b5eadb71de43b787770ece5b6ab72c63908855b8e066846eadc301fc03e81b6869b03ec1a682be80b7016c20d56df8c76095ab6ec089036d5b6e9928214a48f142408c9246adb3136426f86b90dc151a6a3484dcadaf1b4c3688b6aadab07940f38a732cd2291a0b5c7230a9204ec0b556d38a8234aab52c6d30f125a92923c5430276491ab68c63b04a95b3e2a48da2ad9b193469956cba7864f62939c11f066e49cab64c1bb06fe0ee2b63c1e304615b160e085828fcb168c2d4868482d705ac3f29310969b2d345a5836d18b12d361bf836916990af63b78773057a5b1418c448d891a13fab4dc5512d355b160d38364ad8718ec94456a5ad4a15fab60c5e70c395196a6b837b02725192b5fc5e70c3519fe318865e8cf719fc33d56bd8032009c0594b4f871a2d3a645cc8b191e141c64456bb8a1231fab5cc5b507ba0f6427d4127824e0c64924946983ce0f7436285b491f70ccca34820511f55ade4f889f30b695ad61958bc2a13f0b5c84f56b383ca078cb1956b1891a4bf2b57c33704295ab63688748acf30484b3c457d8da61e242be56ab837a2b62b54c12126bd30fe36a86d3187d5a9e2a58c9e8afb15f4b52c8bb1172240447887190eae4c42b51c08504ad5a8698f853aad3f37d46f186d51a455a7671686d51a655a6e3a496998fca05aab4bc6d91a615a5636986d117d15a4e3928344ad231b4c5f2568fa512095c04280eaac9b1e242c1533f8046007406c50a3824e0c62815c7250f0651e2278c11909e119f6b26867c9fff4cfc2c04f4da0563ffc85190d09e673ccc7a650a385ae0ba4851419d833a14dab46c1a706314e6e3c8939b11515a2e47888fead131e342c150278f1a15f27ffd02b1ffd3fee8138ffaad0f20cc18156858bbe554a034c05100d25692b41c0fb036d5a0690f93068297054c0a5849cac97592c0f7556f808655bab25d64b0fe159fe07d965eacfb06ec1c3891c9f1703e424e4f319e620b4c7c555e98276519ca454f8d866a084a799d5e91e660b4c7c6567b807e07ba265c47b099559e61fd8500acef0ba42648f5c8fbf1e0c3ef52b7a65a4adc14d56758836034c14d50bd80020f9284ec05d04253fee85e8ffb05ae4272b39c559291d59c604180aeacdf382c3268e0eacdb19346e7566b9c52142470a566982a60d92b33c0610421595602e9654accb193461b564d819e59327a6d5e91e990ae636982b90b05598e37882daacc3054c0a4839eacbf0d34162565d854e57f2b2dc77f0da61c62637d22f036d31ae6358c6f063a320a835c2d720d5596619c8622acaf0044b2956558616084aa0ec1c32839594e03f816f01655676028959caca30144b1d564f86a20962635c321065631aaab3c04f2acd5936040829aac97487c4855649835e03aaa0ec791283a22a2034d31900d1591e0e9929eac8b1a0c23a564398c2329c3698ca4ac8305ec058563f81f2127a7c1cf830b0509161028244ac7b1bc438d563b806e01a495d890cac733c542c15637828e0d82b1ac90111cd58ce065829aac630204057562f993e31cc1b78c7cac5b1b6436a8cb2ac5706740d480eaac5303dc161445188a24a4298ac04109921ab498a535985ae4d620fdc1fb07c9043e087800d801a026ab13c0ef056d0b1e2cd8597060a3e4400e82c6867f0b3c19f533d87a64cf2985d4f3261553ae98494eaa92f15bca4b52b984d24ae292cc5c324b156d62dd95b4a33306fc8cc5625807a0f9216dc77f05b552d62a094b4aa2700fca89558b8cd6562aac2c2dd2b090c3e02e830eac4753048c254b98f0252e29e7c78f279d4e361bc938ca7ab06fc9ea546d8aa251b23efc3750fbd588625e9606abb70704aed4f5d8b963d72ab9c5432ae54e5e2df9396ab6300ecad8536d8b7a4db2914c2d72451030e0ed80c29ecf00e47b3561f807a0f9a916c5c3245955461d49550a5530e3c954539d83824e7294ac3a9252958662e59618ac1b09a4b06561d8f2a4a7ab0dc38327513ece01a8fb29edb088c7b64245823e0912406c0431019535e1bd94d6a77306ec9dc540f837a503a493c3cf124d242e0ef890a91eb076c47a48a98f2222a2a51c27b2945586602183e4ac2f0e6cb0ac3a12c27051c1b25611802e0064796560f8b7a24329cac0452729583603a960b8c5a0902b04c4bf07cd581e2e383e6ac0b148c22256038cfa094aa41c7012905) (ReplayFast.packedGroup 6 0x4b6cbbd85970b6e174c2ea91872132456c021863704f21e543438c8707ca216c3d085150dd2346412c81e90036569420d91668a2b14549818fe8aef7400496d5779845e4ceabbbc79526c6119c371937f2eeb47b46e153ed8f2a4fb2b84c1bf0f165c241de577383720e3c04b816caee34a4c398864106c55dbe0df838507754e060629380aedb19c40fb8922aed7173430d468f8cd21a3a9d2c1bf27495da61b392daa74b4e9407142a985520c0294ac78d2d8920563008787017a4a5c40a92948e2b1e1cb6288bb117a240447487150eba1a42bb3c0250889125e27b805f083901be24b853a80db01bc000806c8be717cc3bd534da69a188abb0c79729a530fe61f9760aa4735aca915765a2fa0b448935763a5ee05fab75c31705421a0cb7557619a6230f436c8c4caebf078c151575d837e3f22a4fc4df293e1362badc337240d575e0df83baaa47366c1b48d7aa47f15c41d486712a460a420f8d3a501c1041e01f81f1247e041a9a6c2310bda186a8f6d1ed2bae4d32bacd3bb18ba31ec1c08c90a7774eec68483851a454eee1be838b1b3503969dd80e4aeaf168c02d4fc79f8e5d568aa918309924072ba9c5970b421972ba8c267215d5c760f3811b023e5c728b9d15522e612cc80e572983720e3c04b95e8ae2f18f421f47ab8c6619720c5c18b03121eaab7cc84f109620cc41e971706015bc63b787630d455ac608f8318ad1f3c7ca1993cd91022072088c78f279a0eda085c111000a042aaa4cd3b1a1e2c0c5498d3483d755240f5566782c6059c80856258baa196ab10c78d0f0636fab04cfe504c2444aad8c0332c1155b62de9624861f03dc18750cf8b96433aa0fc645283d556e3c496f8891b1be424654c98f0e5bc29f2c67127c94fae01b9620a72f00d49cb53a78b8a56c29c4c6f92d614c162fb966688a318e422844e78ada139a926c0f10fb147ce2e6924ca3cf5ca49824de9a3e6479c6f885051bd1499e853938924ce36a29c4c323065e357a933c3271a91483622a94c88aff1e242bf46518ca2495c1f05065a0ca0f927f7c70f0e221c4c8c3427184e23fba905d20b20f648341308fe6a3cf47cc28591e6a3e737746f085091bb147b69a6911d897a12fc8114271a3e609c27e7c639087d09c61388fc504c63f3a138c26f04e1440e2e6865ea1eb069c29b50d1915a2172297c08b0a5e0552833c5cb008655b27f8cd9f07062e927e0cfc104ca419a7e3cfc72046130c8094fc7898e13148ad4f579f8e3fc241ac1bb10693d1e7a38f570452086c88145f18be2083a865c78d27121a3a41ac8352e61429e61a8c0d064a2fda83fc1cd01d6032cb47507ba416098c9064fd19fa24612138c26904e241ea7e8cf7f0452425a7e3cfd120fe09a47e35073981a47bc6184ff1a23a3fc413090c6990317bc22a868486db0db46405071839a5b2a7e4c835274d23be0e181bd167520d647788349f6301ecaad4f5584d6097c7e44f479eaa3d1c10e8fb0a0a73f0c7fa816321253e3e02a93289eaf432c11190709ea3414c864926720a612948614f498b8e434279ec1cd02553c4e78993eb2c313cd62e49188844316fc8f64219a0da08647a48f3504423cf210ccf51044e08647ab4f519ea23e3a836d06d0456087c1129072a0db43d48368223214d43d6114821b21e9433e2e185bd219d5d3e2df85c50b96476aba6c5f104215d2e8c484c920413d4610e8f508dbb1ab436e574980164cd2ba3d10f04c645eaaebd17d0992406a9a6d15b22a613048094f4fa1ce3df47a78f38a1cf439c9a69068a1cf08a410d90e6a1f33df41138f389e23405c80e90131e2240627ccc0152bad3d3e114821d1e9d3d4e87c8f991e7e08747a950f9a1f242bc111906ea1f3086c11490f8ae8b3dfc79c82631eb55d0e7bc90e32e83086c848573f9ef245e411190e2a3cf141c6f351e3a226452c12f9094a3ab3de4848822922f13c6e3c68f1a983f30946108509183d3f461318fd0a39f478c8ea91df094e473a8f1d1e3094a12f48f351e3a3d612c48f150fd80a2013c87e573d80a2013c86f56ff8d8a5bfab9dc5c503e1507e2e192be990332045c651f1a2f6443c8be91791fc2457ca5d90912036449c2dc81df0c5a00e41e885df283e07ca6b7d1f11add5ce684a911304c64612b9bd08b04c6442a8f8d1f1222a097c84b510784ca47cc88a4d6fa20e4534131908690231e3c40893a8990335bc1bb8c80a237150c70348439086206c78f4fef9fde446c13090b0ae6b03e424c5733802e00940595055a0aa12c482057318f1e0ef26b1c6ef1ac55cbe8a990912adf172cab7572d8de20bfa41ac78f0d1d1c3e89b91790e1e45f2146c303106a0a329c9c78d27255cae0e187910b064a2c9d04b7b8fc605a25aac8e90d150db61b68b7b06d62d5263bc8ef274d0db61c1836d18ed5ca61ec83d708515c9e07f84dcad331c9409c9698ae4b1c8c09d85490a3d5a66b4c874aa5a7503c9699406ae47524c2b24493829a124ab90c4910ad15c7e2e9926cad932154b6456b9ad625ae215cc789057158e636995638f121424b1c9562ae3b0b0c2d79210811f069c0d7808f24211eae3d595fcae370744423c337240920e61d286f106420a9c4668839108e5c66afe9717831e0d1ab8ac6d10a16152ca3e4b17ab96596a57ec1e504fd20c658b838d15f9080e02a82028f57)) (q (ReplayFast.packedGroup 6 0x1d1c01f84bb0b72062c42094d7068e0d140c9813d0c5a098c41c868902121f5446d865283171b4c392877f054e0c84b8c890f0e8e19143a4853d0de223f438b85b90bf620ac176965b09760bac01f96f903162474178883305fe57f4a37821d0bc2044c0cb81151072199c3448629188e3054b8786b30672496a359c1db007e36b46dc8a771b625f7c3b292fd292611ec6d986b30a921fbc3e88108afbf1914351570f83a204aa60acc15291e0cec6b84c478976153c084970f0c0930566238c152fbb1e54351418b86420a9c0c55719905e20f4b8c547d8a9e06f4a3e57db8e8e1d64345528ba52a4a2cb984fb98a8a3ee2453c0bd0fcd22564538894af571ae426986de82a30544bd557d9872e50aabebc149275d5f568688554afa71e7420157d18ae215ac6fe5467a8ce1d22be7c1d307855f369ff83baaba3122c704443b8e5e16d421d8538a9df53bc01f95d0abe71adc35c95f2af97054c3998360af933bf42598edeaf8f572c38b57c58bae0fca44dc89b0a1d5f0e78084c11d195eae0a6802caf535ea4bd557c1a71216d2bddd7bb1e015efe2b58dc8af675ecc76c5767aece16d2708c56f0ada3842bdec56d1b8d5eee25e8edcaf7315ac2b68e1aa7c3054c9f0472f8e561cbc2da5555aaaa1012258c5c709615ede2b7856b1c251be62f486f90b695ed602280830159000e2b8856d00055ece25c8edaaf635a740b18875115e1552bc3d7872f295ebe3fd88a2af5b39742608e4eaf573a2c2608efeaf5312e42638e88af4f223c75197a58ff610cabd1c03d2d3a21c41f257a18ae215b403d862f08715e7e2b8856d0ade15ac71f840d1c6d5636218958d0aa55e763ce95331dc95e6e2b7856b20a110ce1749396800721a43ce887310b210cc00183e4ad3b15c42b6969caf331324174810aaf2f12f42618efeac333b242a9c56d0ad6154a9bdd61910c61fec47a8e7c896312c41f3937b2f2b15b42b786ab09055e4e2538ed8af2315b42b784b10d565e441f445538e7a154abc8d37b09055e3e287805111325e363ce8404af1715bc2b584a90a1e574cbc3c88511315e16aaa95d2af0754cc288969f913e21aa218c5710ada18ac21855338ae215bca99569d80ee10cab48c04109660f8c9bd95d2ad17058c2aa55d38ada15bc0788484ab1b2194455554380a2101203cd21f00f2090c09e879a886f18ac21b548d8a9e0e1c9ce539b83864e6aa29c5d32b1a4ba29efc65727bd4f0e31b86629f6b02347da51fb88ca032c918806180c24f0a84dc0152ba5409600b8025015d3fe68fd8214819f1e549e580ce8ae73fe417482d520490ab60b19542819f19e43ca80cf26c60f2c96d8467055a075c2b983ab2136502413c829d244a06a406983352bda084c972967315714f0e2fb841aa5934b240f9509b87960cd43ca80cf26c619e47b183cb25b6119c15681d70ae60eacbc5909b1e9e4f0a84dc2132caa034c0db922506a23e9a6c4c6fd0a01123e1ee848f2691033e3ca93cb019d0d261a9948c819f0eac2b981d707964b6c233869d291e11b41a496411b12482c06782ad1f1a09641c9909b27873094b488c26a13734640f48b9328762c620fed01303fa448a7fccff905ae426a91ec67924625a2c14e40cf819e02246374f8d8b4216643104d8986920ab464e8c5f0da6327a1a4c79527960d2242dd42f05810d261e581d708ce1e54a699409291e15cc1d583490ba20fcc1fb8559002600540aa8c6f03ae4f0a1a4c79529a619e41e581d708ce118491e948f2f0615cc1d58349245e17b442d85671b123e340db4d898bda48bc293852d09fa1dec186933b0b361c0a42dc3cb245e534ca04948f03ae15cc1d5855910b6092414981b702aa03e426e485b8bda0eac912885b01a64b8c109830d0ef50d2633c879529a64b6ca04948f0a7a5e0c1568367053a08e4a8385591b120d24bc38d2b1a02501c391813b28a536261a486d328d65e1c6c18e1f280e3624a294349976238846c281390e520d24a29c8451092514c28f5507af0a5a5cb4e4ab9ad3e5a5c68d86d31bc12ade2e495069433286455c8ad50daa28a250cd697156e1b4c50c4c6f98de48c2bc5c01b019e084c91856978da25a5abc4c27701615e1e5b486d3175d1af636086bd0ef5140e37c877b0d82140abc2ce0f1a4e1b4c70657838cf215cc3ca83ab0d6a4dc41d587950ae619e435a92e926c55e0613e9640aeff17541fb577d9f4648acbbdc0cf24495dde26793bcad17033c12c4f8d81a63e3291ed23d0bd6016c0309230a7db17b4109485baef20a7228ad68b26210ab63ca8687055a4d8c230846d0a2a16642e885cf22b642648c4804327da5ddc2af8559094210fc8b7840104ba02c490445158f2a4f2c3ca82ad08ce4d8c96d83cb0cf215cc1d597790c42523c14e85a10b465804bbb855906a61cd2156c46725b60f2c33c82890ae61e541d5869d08c211b4bbd829d244a033c7d182ad0a2a1b8435ac6b70d6a1dea28ac2ad230e45bc88b885b22b6145412e827d12163fa440788612ad9216e84c85bf24ba3e047f48f0d04520984b254515a132010c2df8687190e0f9442d86631a321e842d081e900b656948b342ad8f2a165c2db859b0ba619642ea805b230e45bc88b909922b6459c1e9862f03be010c2ef851507ca1ba442c8d191aea49a43f782ad225d5dee34e846d08c2) (q (ReplayFast.packedGroup 6 0x44c96d836702da287452a818b157505b61ec83dd09f900664f28157004e0064055895330a605b4067893b128a2714a1d81e9144525160ab8027003202ac4a289b9287607a450a4945812e526c553493ba7c605b64a9809702ae009c00c80ab0a7a614c2ce85ab0cba25140b68fe70c9a2a9a0b6c09702ae0f6c1ee8aad15a20e3c0b68ac327c224eca4d8ac682db06e409d816d254e22e4ac993fb158d25164a98157004e0064055859d0b56197404b89451f863f9c32689d503d228a24a2c9c9136e28923f0c7e12ae524ee3cb81d72fed240ebec86e9247905ae536898b2d3640bcb4d879526aa25ac4b3969b019e25843ca85af005616741ed83dd06ce25249f086e912ba240c49d894505861b840de86d302d6433416991a092930d9c4a4894d03162512b4dd853291e11d24c5c98b0a8b135c2a24c0f8cc6303ab1ac64d13c9135e2d7859d07ae0f7437084d6956b07049c94545b09e151228bc3d707b60f747e3916f230645d428b8ab4981f4d8c117923c8a8b16bc2ce86df15222a645538aa30a8a1b448c1498b94da009c00c80ad13152b06b1a871694971c9460749b7812e07a47e1498b9582260c4db969b130650245258aa71316523c54e569b93ca50ec0f48a1095832b04b4d93e31b655a6ec298aa10f2a4d8c30c862895832a9cc298ac113ca2a2c4c180bf0cd24c5a560d4091496260c9fd8a9d13171f7c5084903920615242a78ac09207263c2a0898a90fb4ed443e89028db3041436c969aa9e30deca7858538d060f641ed80d708b161461ec83dd2bb9613e0a49474b09b511c9f38f1ea43b035c90e5203a4064d5ac25d3f302fd5ad65e496b517a942960e294a89a0f0e1ca8b4b81aa2e2e04683502f839e1e5419a929ea00715445d54ff79fee0b948174ff7a14a400c1688ff6a14b0b3c17390a4ae475c8c2b4584984f20e82c23d66106aa4b92c22c79327214d761ca935cb0870cd41895841967a1f7c600583f98025f9c6134fff837a150c7ff565b86de53c29e0d3db0ac9303e2a781bd278121fe5ed887f181d10d62238434a8db30ac61b8be728da2cfa43fc87f27c915ce2b9965a8c6318c4319877aab23152c61b505f8b2e5642790c5cb1e41049e3808126a053417c7fe82d5205160f63b2929eb0772fb42858be8b06b51c4b729834ab071664ac1583986920f043bd583783421d9c9125835a4560a72ba7c6b90939433eba790cf216e16e485a5571872e4c3aa2bc7f30b1e55c281dc76509fd40c6a2b9835206212f481d5835897e13048db51a78a16141462151a5a34a129c8d35833a08a12e482058318a461592c17c5690aca60b629184dc8927124c2b257c184f25282209c3d908265f02c15cda50a16367ac14cda50a12368224ac04107c9048e1ec8413024613fc24a85b4b04f16f42f081fab04b0a1c0408280b0470a24982524d89524932963c5cb258d593606582a081330fd404c83f28ea702fc3a9474583825932345c74525ae1a2a9b5c11f21394c369b5810aa20f0d9c883930c924b249484b826b1fcd428e38090a2b04344bc1699022acb7596c85c55a3ab463e72c0fd1891fd209a488b581d8e620d92a66c375054e5214a66946e82bb17840ae421f809e087a60acc152659417682e9510b0370cdcaa25819839a11d210fc21f00d5603e268980e9f7f11142298fbeae2f113c03044539f6a4e0c2204087810e114c2205285a50a55f2aecc5a30b36186a294c5292e2d4d4eaec844f07ee004400993530835605e227841aaaab0144271955509096056213937eb0273ecc114926eb0231e74af3580f8d72464e291849ca05f40bc16982e3232540be81d82cd205d603610282a0b017141c38d58098a9a47ba072c1bf0706025c072580786725382c02c38d0da61d3ac01c13906f605b2af4c5492bd14bce97986e0b00313543715517aa2e2e041b98b74a86b173434e865a856f130cb0f41ff9042077435680ef0fde1e6c0ff82b68aef168c2cd8620868b15dca1a42fd854e22ec45b8833107a0d1c1a2818f04720bf40fa829cafff166c32d57d983925f62bfec4df2c0a1372bfdc4d52ff3175c1fc505b8b92416abfbc39f07915fd625d84b920451b3e367864b0e895fce3c2813b0a925122a26c0bf29ed14862c0944d0a415fc63ab8346afdf0e4496d52478f12491abf6c2d721314c8eba99322afd71e54b234681819658cc91281b70d024272bf4c5970b461b9a96fc38b25bd5f9e1ba818a9f17035c35e8f8aadbb094c04296dcafcb19ac462c78d118a4a52bf1c78d284a4a52bf0d69517e15f7e5368a6900595d7e2d6859f0cc55c662d3859f0c3531ceb8c8c9f06de31cab8cc38506d63612b7cc1e52416278ab33cdb91b25596e2b9919705a641127a4c5bd1e9157f62e694210cb556ae9ff83b6a84316842cc861ca4b716942ce861c9f1f169c2cf861c9b7316b42cf865a9b6716ac2ce865a9b6316842cc861a988f0794baf4c15a492352a3cfcf2d0d4508063cf820094ef1714ad593a6923b178430248418c5a19520b2d6671f7605947eb4839974a383c2a78e0890571a7433047d583ba3e3a3e8c4e32a21122607884b50d561222359c5d52a4d18a623880cf08e50bfe02280ac85db487c12041978b7e08a47d994210ffd062e19082a70de21c943bf86d32e3220ac47e890f05da0bacb2d87170e92) (ReplayFast.packedGroup 6 0x353a4bbcd1f23de3422379c7850de60eda4b9c381176125be7a789ac92d73d3c4d949679e9e306a4b0d201229d25762f287d492a70b5455b416582ca472a4a6c37b1a2d25260de81bb03722c524a2c1e703ca1ccc1b2493f837606e44a7493badf62bf2499c5690a692446488838106fe2efa488cd3d070e2daa486c78f1221240e2e6865a8b5f1e442d7434984ee0d2247dc09704763f3244ac6d506565c223eec0372ad11dde37883250e3116ceb2d9373268d11f623e88951f7112067aa8fc088fb11f427843fd87fa120499445afaa9a5c122d5c39307ad1696882908504c644ea2cec1c12fc515f6c1e92788a2f07049ad402b86f64d0a00cc0190055135eb8188b8803300642d7859d09ae1b9450c92f728ea145a2a2d1f5208212a48e6451f8cd23f2226bc01909ad128e251903c8a27469425e84a52351139e0e292f102f903362378479019a11621edc5131e2e0f8a1e6c28705060e4412d40218f1e1a4200cc5450032147c53f8467154e11a44a98aa107b61e042be8a990e460f342b7853d0b4a2a442af8983037204ec27380208b4b169428f457d8ab215f22d2c50715450f3605f80bd079900661d183a9003115f6551850715211516551851f0a122a7228fd851152913be1d184e710a64ee2276c7230f0a1d2223bc09728910f661ec909087bb5d1c84843d9a21e09847f041ad835a1dea1ebc14706b90ac66838b8080e71a1c2238476805742447bc83d707b2454c8af80510b9600ac89b9585203500ae0398f790562282401582fda24e0b4c80d402b8b5e00ac19b82c2856316744d790912e8208a4871933b22f101ce1eb83d908520ac403982fd07b913962e1890c87bb085c92d42fd88d6254a00cc01913f501ce7bc83d722a600dc1ec915f00a20f748b88ec71d8a10a44999851152a13bc17e846708ba1a7454e8a8b154645ec0e08745017e170c45b88bd121a1ebc332885900e6038217ec2b1042e0f641eb925b08510ac61ec83d708520ac417e86191b662a9c1eb9153212245ec326956e87b719ac33483cd93f6614c5454315a4ca0f9a17ec3d907ae10a4158861915410ac61ec83d70852496c1ec83d708520ac44e682fd205e29b419589a285fb27344d2832113450ac62fd83d907ba496c233846b138a24fc4e681c10f121d147c188bb137e2404a5b963d1349080e2f28202826b191483d40278382432a010c8c909ca13b491c851e803300640138a6d0b5e00ac09a9409058a032c01085a502da0ac4109963305421d9c967827724f50ac606593cb300e4f643b38277274505ae19a816d06960f0a09ad6bd24f5009e00c8a6d0a8a009c05397d90af9009e09a88fb038e032c01080270b561694a67816b274609641c989031f220f0a0b5c1c70ee61d9c3bb876f2c8e4d5c1858173258504d62d7802b004e16ac16193f7120609649d1876726ae05ec93d401994da05ac00c813505620c5450889530a7a0f6c1ee83cd0b661f74a0483972ae2534c18d87630ece40b417e980713a90bf617e97e7300e26a217ecacf15962984a35934b06ea0bf23eec5af05e200ac16187dd13ee27ccbf389df12070e4c90147dd8b66254c29e8aa1153a4b7c55345b38b5e16742af97610dce2a446d98aa10b6658d455345b387ae0f748e743cd80420bc42d2821704260f322bec3971b660a1a18ac2b105e200842d28315042625bc1e6d25b1e9d0c5619c89770a7a26641e5898f07ba073c94f83c30eca26541b383210afa142497e898685630bc4158831527c625ba18ac7950b3a16ac0e497d90dd2587491e8c0f0b650ac63ca80210b56169410b8213120600842d28217042648c44bb80cf131e0684a1583672c3a0c6c0d7853d132a0ac42be899885630f641ee850909fa261a0c5c787031504d600c8a6d026a05aa0c5c0bf0cd218049be413592a614f42ce80270b56062c15883cd02f60e4c1cb8259026a0c52336c30d04250f361e68315066a16bc2ce8a4513fa0e2c19c86e11482269436981e921650f362d7802b28120b141e697612fb21f74336833514791f7619a8a388cdb4d2c45c88f1066a29145168a410e4a0dd498843cd82da27f218ac33513b50ac60e4859d0b565874ab8865d0b5e00ac01385ab261e05ec1c98259058a482c0b689da831716bc01583d907ba25ec4bb81cf296e23ec19a961d130e25bc0c59409058a05b20c5c991133216742d583d907ba25cc32e81e90c9a42ec86084e3218d04d6331920a803329b40b580192812254cc298135017e2acc527818b142a5f9c5574135803250244a9853d026a062e2d7802b058a28cc0b6c1cf066a047cc1e8314826b614c0c59409004216941ed83dd05e20e9c0b68135027604e452c8a65149e14ec38e87630ede280453093cb26aa0e343bf86f126220c843698213122a243c14e8901118e09e438b86690bf64d8c52e418b87b20f742b785712bba2aa20b6d409037205b446182b1022604641e6894512760dec336818b281e288a336d40f15950f361ec83dd09fa2952158c5af0b3a1b841d387af03361f7441b884505622994500838d25c231e452842b1856228a456a83212cb90ac648d83a730a60a241e6872506f6600ca0394d7054e0ac450a8d310efe1bc4a7892c5119a19b495c416d874e50240dc87b1022604644a2816d143a2954bf38aba928b614455e493b8232))))) (q (q (q (ReplayFast.packedGroup 6 0xcc03545ef8bde17ca54ec32b162e53ea00cc01928ed10ee00c843a8e5f006439746f980321be23cfc0190f3d054600c8150828700640a14a9980324f7a047c019011d19ee00c867a952f00649854a95803253aa548c01926112a2e00c93dc950f00647964a83803249da53fc0192421049600c8124805b006401645b5803216d2180c84f109620cc41e830088a748ac2298fcf2ef529b63608525093d2996bf6908292a700fc356895294c3079c0f182e920d529763359198855f0abc3cd4a598a125caa52aca87150a142454141ad835606b22d9c7850b6527f62cd89fc93530cbc4d440218cd60082158c3b3056129461b38ff682d7073c0b54a4f83864a2a522c46b23f50aa608a82a8948719e4c064a418076416a15bc5c7056d28f62e58f48829b06fcb98406f829a01ba51cc7912c410d260408348946b10849a94a3380320a244ef934894470decb4c49fd8b4651a24fcc31b1fdd27ce0ef933c939b0e9ca4b437386d20dca4e0d383256d26fe2d88029263e4cbc54049939f9a097c7e14285850a09740f2975f1add24ee4c9854f1275264e4c48541131924ee2a48abe8de71c7439187252da9120642592ad10a60ea405e81bf12460bec0cd43c78f0a277c9ea8950850b0f1c0f381e509020a144fa893b0de60e1c1ae814712e124ee14285b10b3e275c3708993229d0a16240828503c608c455283c7127626fc4e0838113e5270649d8785063607941408645141a264c4e087252b561d1a4e0c9bf1491264e0f3920092770c6c4e6893b141a079414081e7240259f442688f10f0a19144e08746927727344ba85b10b3e1b8449d8992939b0e041c389749383079c0f2871d0e4a0d7c524448189020f1c5018a7b0b62167c53c86e1127526debf38a0289030f1c4f08afd078e29ec240894f014e25fc1c68a0289030f1c53d84811382291a240c0db15fa26fcb7d4285878e0a142408a7b148e26dc4e0c375140526de1e389b7135512064d98285090226de0f18979a1b627e484346f393fa2782317c1490aba4eba240caa506de292219fd4990b010c8e0a49426850b0a144e88a3d1486079c0f2835d028e265c4ef81f7078e29ec0f190db06fe289a142c1e703ca0d740a383c7050a0c8c4bf838112e90c8e4ef83c703ce07941ae8147050a0c8c51e848103ee25141c389e114e615244bc827f128a078c19f90e50b3e16b432d856508da5bea19fc94503ce078c0f2907521de435c37990ff0c5e01ec19f900692f30f1c1c389e103ca571a379c0190b62167c2d685a72ecd1206517838712f10c8e4d5838712d90a161e389df050a0c8c0fb86f313350a160f381e506ba051c1af871d147a251451789d9146a25e40dd854905090c8e0f1906f03ce43b40f290d506ba051c1af871d147a251419e83c706461bcc240831f067643ca379c1e703ca0d740a38945135627044b6878503762732142d7f3050a500a240c1e703ca0d740a3897503ca079c1af871d078e12043798a690376500a379c9450cbb152454b448183c60f1c19e894503ce07941af871d06ba051c86a90ed20de571c191c9e1133627ac4b883230a9206ecbf986f3090e00ec16a85c925923e721e3c1e703ca12044db98071472266c32e835f0ec60f1a32ec481136e28e44ef865d300e266c0fb81e703c6277451189d7054e43b232ec59f0b5a1204a1f89b70cba28a45194a398b3e16b4240943f136e197451c4a3d83ce078c0f2835f06ba1db4b4649f193ae27c4bf389dc947307946b74a3383ca35bc4ec4481b00e120249dc6d3229d120624089b3127627560f189d4945b04e436c41838392060a142c64501220a12240c59f0b5a078c0f284810cba35bc4cd89d59f1e3d3a240c79509020f1c4cd448189022752514c1e703c6610a240ca2313be079c01281e303ca005c2d5835f06ba02ac3b681a709020c6451489d103ee290a514c9df14520e3c0fb8978878f277c2d881e70b3e078c4fa81cf078e27c437089d7066a1b4c4ec81f721e243ec16690769453079c0f2899b071e0de44d385ab12d927e610d8f7292771e54a69893a93ab09740128017285a02ac4ea49c9812227224efc9f903c60794b1989de944b18043484a239446275c4ff8379144d288e511837507162772511c9f506e2298a50cc1e31e9d2796274895893bf27e44f289df143211d250ec65d241528660f181e525a928563c2976e942302fc9d24a098a9e4fe2500c1e703ca584a4fec36f13b927ee1978601121927de2d8859f0dc127ce5018a2706de27fa28fc1bf0a3d279606b8683188d277e4fc81e303ca5acca7992d50ece27949c88db913be364cb7c49e593f25acc0f181e525aa279223ec6f708f92796b7d8db92cce5be24efc1e52aea40924edc5ad0b3e197c0f29025241527560f294a4939b0794140827f0c8a0244af449c98c8a364a4e2d1c5215a0b548c649bf83ce07941ca83d693731e04326874684333e3c10c49b783ca50fc6dc828086035fc4180494582a625124d4c60113511d3e0e5855f02fd1d363a787510e9926be1b0835d0c7e4a224d4c1c30cd224324d2c6970d3e1ad24d1cc41187126666f98b9d0a9237b24cad0910952423a4c8c5e10b7e0874303498f8b9616f484a47a580821e924c5d01b2fea40724c3c21d2a25260e02080f10f4b1e941f3497b9bb635dc6f18dd9299a) (ReplayFast.packedGroup 6 0x19c42a7940f2bf222dc45c92ad10f64a9ca19813729364e040498095125e277c0ec80550f4e203c9598f1e831307042b589df017a0a141b383a9126229bc5238671128a29cc53d86a70276150ca0787830de60624a5a42ab850a0d9c9fc854f0a86102211dc28506ce25f44a28391132e25fc49d93f8826b04fc09e800f047a277c09a89ed14b6263404b89450372504455f8acd0f9204ec49d92a72ee504d6012800f002e02ac09f813d050a0d9c0f281c1047625c44be89451312265c09a94b4847707044ef823b0556025ca088665117a503c204ca63128a2b12155c9dd128a27aa11dc1c10ad6277c05e828506ce0ea409d85430476279c495867113ea275ca078783296a1c8c0c4d5f928f622dc2908fff0c56231c36b818884770704142836713be025c3f09410827f04f4007823d050a0d9c4ef83a912722554494895f129606f42b880c50ce225144ad813b0a8604fc4a089691286503c3c194b50e4657e4a3d88b70a423ffc3278649118e06263658a61085e040c08085e30fa904fe4a2895b0a8604ec14283670722253c4b489430f224e6ca3d82e11ffd04f6007823d027a24e409f895e827b04f40078a9f004a005c1558481076625d40c48665117a2604a078aa4831307044ef80bd04ba038c204823b03121f7c552440983c61022240c33d001e0e7414244098d3a439a155c23d153508ee4bf93e312d906260ec8a27125a1bd209fc9430fbe25a209ec13d001e08f4142836713be24e44aa895f128206f409c823b2d1e3c7c215881d102e22fc4409551107e4f949fe87510e3a1ca42c0858312b614f42a684eb0a66255c2458958827b003c11e89df027a2aac4f6898d047606e404b8f1f27ce504209ec025001e005c055813d13be07944c288fb13cd04f64f189df0476613404b8980801f2a94142813f07260e5c54f823d004a277c144801f01b20d9c0c4800f155627b452d8a2104763c7c40b883f2d260a9c5148a36801f0a141c9839703920eac0ab81e703c6003c52682ab14a6428c5158409027a1bc452f44098e46295c0a488d085570a141c9839702ae003c52685b1005200942d684e1055604f438e872314ae110c9db902d0aba4c7a155c6ef14bd04f64ef86710f0607042b583a9118e233446488b70f8e207c4409593288e4c04018851a801f2a2439287830ad6277c1d481e703c619c4007881d11923c7c11d813d13d2428c155413d8b62167c2d685a70dde5ada007c9df0ce21c943c181c10ad602f41d488bf0f9a2204ac996c5288e4c04a1993e500620144007813d09d2233440f851a827b49d420485e3247d003e1e98077050a0d9c4ef81d910de21a43e2800f10e6026c09e952f10864ff20c4c28506ce277c1d481e703c625544af89411296250c2b886710f061c9411d8f1f103a205c40d88bf110220fc3b093e52d264ff41538189128e160c85189e4827f2a7c11e828506ce277c09f895512be253c2b886710f225cac9d093f910a6212c29e888128664f9421589690a9615044ab895b0292251429a894b09162794a7c413f890229ec5668ab113be0a141b3879127aa4e8442987cd116a00c442592ad11024fe4b9581570ce250cc9f28f1f270201dc09f85190a3726dc28d413f80a20f4c1428367274221544258791038215ac4ef80bd0752076446684e924ea21bc434800f10e654bc09f87af02264d7a240c9df09022a6c2b587830f4629bc3798a2f0ce21d123d1c78302ae0a141b389df27424fe49ea8853109615043e68881255a22d4544851b806202444ef81e303ca50cc9f28f1f270201eca9788790f5a1f14101809b21ce1a749054481850a0d9c4ef83a90f4629d455587850ae219c49ea95d710a6212c4268881255a23c4a198f1f13b2296c1ca8a01128a27b438e8abf04d2231ca45851b09012766a7c86f115911e8e4ef828506ce1e0c3d193a127f24f54429884b0a821f3444092ad116a00c454489b7a8664f9478f976d2a5e565443c47a383820a141b389df14de1e8c5238395128a278453994d5296a22dc45e92ad0cca3c7c13494468f4726dc53c474593be0ea40f381e3214629c453c85090dde4cdc3a242ab93ea27c44ec423d981e2a7a029c139037215c44ef80bd050a0d9c1d481d901c21f9c3e387c9255a20f443d92a71e3e4e04a6b9433300605a411e80530556152408187a310e654ba4bac0ad1b2507ae07781ea8d4f277c338857112ea06e4513828506ce0ea41d0839d1406097419e89450f0a4ee450f8853109621343918549090e212444092ad118e23c43a485c127624f9478f85e30d4e27ca607c46714f92efe4ef941127d21f3453188ed24a927be4ef89db13de2784335890c970329fc0954b1780be4aba58ac5492e512bf63c693aa95ab1e04369832b0e8e4ffc4144ad1812e4f4a567c14302fd0236046864104ad2b2e1868702958f03540164ac383825c52516c72514592af60e281a702fa2aee04e80a314fd0c8e2ae83228a4304ec0de8520956f07049b74ab38102542a0f6c5c905be089cada950503d92abe0418045015e175431a84650cbd0006000800b0219101eacb8406955b169c2cf862095534f8c6c747698ed21d9ca7f81b723fa047c53f95fb04292a9e94893e083d7076c0f54aa38ab216240cf949295431ae4269931e8c1700dc94295108c13182c2c586088be7)) (q (ReplayFast.packedGroup 6 0x227c286499784de18ac53b47a78f4e34c24c6c3251aa1262645a82c2930b1cbc29c42fd85fa42424c0c2e305ca408a4bfd02905d20b4c8cf497d8a9e15045cd44f989f251524bac5cd2a4d25c626997c4838f071c06587d501d525b61d7811f036d25a6b0a835e92cb073406581b692c70d2c965495f8ab2524c3b285888fc313d429285270ef60694906474d8aa21f8239cc6d10aa21d32362c77f0eae1ce438b405d80ba01640db40ff81fe1b14af1495b84524b1a4acc5bb2425255e2e594de92ab0b5cb1342b589920ad4973960692a307a484a44ad92a212b482b84c3207912b625584ad2089254682a9060926319e41d581d32fd6032c9a28951036e24c4b2a8f632fb925469cf943f0f2a0d440448fa704b23e349b1494f811206da4a5c72506f651f24a3c1c9028e0e4c0be4943990e59b46e54941a132461c1148f80834b069458b45ef834a17ba49fc1a51349216e0d2885a8c630694318493d834a429249dc1a5307124e60d296dc8d0306943404937834a5cd2281c1a50a0524d60d295ea92630694637492f834a5b8235ec1a50d791ad60d286b4925b06947fc492b834a57b2494c1a520c523ee0d29600916b0694a17487d834a52a207cc1a501f1210e0d29430907f06949614829834a4c9240dc1a525051dee0d2877a836f06940db4817a48243e2312c62518791f863bf96ac8fab0694051809d14fe029c0e283b1019606dc8528143040e19f23e9c1a50d7a58fa3e4c083155e3e8a3e3c32f0a163e923dfcf4107c51ebe1c3939a8f5b1c342718e168f4f347c2848d1c8f4717943f747458fe61e84ad247298a16141c69f471d9a72142469b46f58b361872379c5091a611b7601a821b24e11b5e2e393588d971eec2f946af806a531c95d865c8d4f09bcab7465d806a013c10d806a81e708bc079464f80460962324d2bb0be518968d38c488283219444281408bc71f4c9c345ad84c621022bcc06b0fa6042229fc041261914862e482d50db9146e2848dea89e32edc2848bbc89d7070c28486ef153913a661b8541185d13862438e271c3615245d54487890e2ec42a08ba8890f150c7cf4025804a34ca240c4810a9a446a240cba90a7e2e92204c5a90b36197a1e3c7b90be50eee2ea865e86274d7c05842fb802257020ecc05103b10bce05f942885571a0c2bc83b11f1508ee37b84f084334c14a4141d989c603c428788990f3a2214aac413f8b8e130c39e8f6507d104f62e7926c826b49f49f04025ada634b200fc85111d21e04335948d29fa0094348400f941a078c09a800f155a25aa007c01f08ba003a09ac01f03c629f430c8232803f007c09a89d5127904d60f18233003e258c09a831b050a0d9c19c894f10522144474813d13bd04d600f96c703c6086449e401f83ce078c00f8135147e0c4c19b89d5139504d609a800f03ce078c09f90a306260cdc7c78a1903b2116c4d641d9850a0d9c4d589bd14b2270a09fc13513ee007c142836713be078c5178a3b047606fc19583b510a223a4119813d8bf6008209ac01f145228c200fc13513ee277c00f81f7027e04f419c89b2827f007c0f381d8826b27dc178823b03c604fc1198231063617ec4fb813505560374b3389ee8557079c11ecfc31fa60b547f44135826a409211dc33b17e604f20ecc2f3225e0b7c841401f83ce078c00f413f83ce3cca09ec1e7026f44f484282d5223d04d614283672cce024453483c7154903160e080e081571e34348401fa1b241a416a90ea801f007c007857b0d0e11d202ac841242a54ba029c48b09f90096325864d0cd6070405e878d0ad60ea4429884b117e1f3495692950b02038c07092d905221cec018822300ea178446387070f7d007e007802500aa014c4a88029003e005c09a97de80ab003c4f1868713b5014e0078053050a01541cb839313c6277c552938d1491015634380552df6599a02ac6870b3e00942d681e5002e02ac50e897080a7277c007866b00aa014c4aa894b12d21e0406289431452251cbf38964818b04e44ef80c50ae20a141b381e703c624fc4a783bb10a6212caa892ad29f2044c14886eb05f60c644a3405380aa003c0dc8053012e2efa029c05313c504d64ef80bd0cd60a141b3813480a7003c02a8137151206e40298acd27f6274434381e31f1e2b4c873818a80a715c40dc89df0cd60ea40f381e30f0204f409f81390e4a4fec49b8a2100a602446c986452b161a3c31288ed0dd6554408982fb063228da0c4d023201a0b547fa413fa7f6296a09ec68713aa26ca09bc029003e009400b97df050a003c1b389df017a19ac09ad75d139253da02acaa500aa250c02a815713be003c33580bd262e278c14283910d4e284a02ac00f128a277c3358055026a02f498b89e2826b1e04142836713be256c4a087230a9219349bb925480ab003c3c08945067a277c335828506ce0ea412e8391127e01544aa895b129e15c4062813b0e46152424383bb10fa192c429884b1092220495688c726f24f9478f85e3026901564a2865d067a00a400f8025002e0154bef41358d5e27ca02ac9df017a1e04335828506ce0764bae94f72bae191c049809510a6212c3f187cd11024ab409b88b525b20a440279307101e1e9c1e895bd1269003e11e800f027a04fc09a8a9b04ba277c05e828506ce070411d82ab03120e444ff8a4d14c6) (q (ReplayFast.packedGroup 6 0x25b41a893bb15990d461a8839a8837071c12e89310f2a50fc49d964686b70cec1ad8817214d0d6e842913b1ee244d489c94c50b8a264a105c319038e1a84105835b2c8e0cd435083190416279434c825d038e11ac5568d6f08da17b47cc898913e234342b2841a93e30c640e3846b155a082c6b789e50bda09741cf45ed813a028c0b78ac486b7039c074835b25ee25b21adc33b24ce1692105c1c708d63e3434c86a101ce03a412e92892b5e4d142f6820b12da4814336835b035917b62f693ed213a27c2522c0e9013a028c0b78ac3170625bc53f441b933226da092c08103ca039c074846b08ca291409282570022168420d4acda10e452c7b98229159929b6843914b04523dca4f2cead1d9a098c74a49b394da1372494c5e90e050c6623581c704ba068cb15964906aa482c4f285a10c763e34bee8c1329c65104494839b019608441a583191e9e0cec85389b293cb482c12e907e924b09746398d6d06f236aa092c0812a2a04944f241c788d624940e389f4924b085c0e3892504661a1c06d8acd08d62e4268ed01105d2453a5c8c46500c12b36843914b1ee645042df8993806a01a2492c69d132608bc30c8925038e50fc10b93bb01b6436c8a68f73009e58ecaff913e932708dc34e8992943f45ec13690909327249411b8877046218642328061042e036c0e3899313eb50fc9dd4993a10e45348a08f73227e1714b28492584ba5924b1581a3038e09941aa863727b22594b51487d86fa0e241c58b9084cb52944c9826b04ca41e21aac925210e3f5c137914c838f4f8c0e689f5038e097450f823704660cdca7f939f01ce0c3c34f835514a90c3eb788a550ece304c1cd887d061e25a252ad4ff13d2595c5664a1f8c32183cacc861927c607344fa81c704ba11b407395bb07420e6c04e816f0146287c43e8a7f14aa0f724ccc487133127d60e3939f04ba27d49ec80c90d3a08cc11b83371ec608524fac1c724151f562de85b922b108d62ed85e10bbe106c86f41c783ca071c11a94a327c61f54c244235838e097411a431180823fd211ac1cd27b259240658d1c838f079412e8235268a19e4097822f038e304a11ad3e304ba07940e690712a425b0c94495150b4216642d48351046a0cdc4968233039a039c35088d11a7d08d6a8a834b25121684a9081cd0622538c11a93d713e93e8e6e28dcf1a32363c6e684eb1b913e7e70491ef1b3d3cd62e28f34962f363c2d78dc88623183c30a82310d4254fc0f296c32a2a0d4437e80e915860c4458b4f95839e58727c5c6fb27ad3d960d7922f05413d56a478c1e9e930224b274f4186960b042d495ae8c87190c2da4d4f9a9e08c2796c8d1183e0f7278bd7210ac924ee1d580812d8624ea762c8fb253937ae3c3871a9b671e243bf8e469b3715cc6a88d938b8e172ca0f90d28e630d9439687309af3173c35a86e09aef29848304d53810611626a8cffb0ae656747994d4f8bda24b26a3c6b50d7a137269fc7030dfa0e6a69bc5eb1b111bf61d6877b10361bf268fc72d06c93476a508a4d280a031c0db4b8b8a9e2e2a689c0f71311343639996689a0f18c439a4c798ba624fc3734c6f8d6a4ba2623d3650e05310651e8572987b069420f43559ec618cc3318233125a0d54b3092e298731af498f4c17846e08ccc0d842894df35e46a98a6f1a3d06d63698be68347068c0da80ea98275f741d04c0f842a0ccc11b4bf38c4a2efe19c812e976f069420e4625934618925c1c05d04192c5e1a4835115992b4e3b6834f06312b36414892c959355e41614ac594fe2b0e07480e7036d2afe37d877a956301641094aafa8e211d2555d3c505412a966a5842892570ec49a281cd12552a6e235893095132cfc9698c0294fb20a41094a7b898a12b253cc4ad0992479237ec72d0b690d161a286fd0b6929d62a78b6885731bc419082b892ff40a44bf909f219129ce2d4825894e313247f942db83822b0c3ab82da94df5f9c6f84a6999e634346988b651a22344c1d380bf248d2996214845d26591cc639885b494c703e498f4a61897e130425d91d88dff17bc20d46fb8dfe1bec2da463d8c7a1dea52fc74f0741296e19c8236927b49f4aee42518512277c149825112792966381877a94af18dc2da4a538ef60d9445a8702949b0d440448fa69493351c1908d9889f3017c27c40d9810a03623b5c76b0ef21a8a092c1252be1291e04089af04a519b62fa866c947f4cb421449f3947e27cc5c14a3f870a0e0c5d04a298cf257ec5144a3b982e1424609417782ee05c40db4a37a4fe1582518c22f26711b2e25f95b10f4a218c00586ca945f4e0c23a4a2b85ba5422514d25d08d602ba513c4c905d24b1a50fc1c511a128762ea8662927b29fc49e4a1388b211d24f7c5bf13dd02be02280ae9403486c7ca49ff808a58c24fac215125a051ca5649f3871e366a0fdc5bd03f527c643e94ac93df557cad249ed860a55124f5c04f0bc256a24f4c8290429279e49780ae93cb21f405949e3828606da3a1c73d0e86453a4f0c13b0e46519a4eac9d514c927762eb97aa85c30b7417090988faf29fc3eb49db98d6315c62d83251a61043e0b1810f0ff105460a8853693b31cbc299410f80724bb43e1810e93af05540db49d585d260824e4d73722c926de849911104c64602376c5c9007e1bb24d9d4bf227526aeb4f850c934b) (ReplayFast.packedGroup 6 0x9dc7a04d138362344a15ac041056916b62e285ac8eef1e2c3bb4abd850a2af200cd4f3003127f62d489fc952b415454a4a83a0aa2a0a655c6c3195536ce3c38db28e57010ca63406f8e5601ba82ad6b3001d411629184cf0b321114011859b093941064bf91f089df1524277503f8f021a2a100c1dd04011b661c686d88d030ec4340407983be01e281ec787271511de1c184768ea707043a9426984d2568a367c7870d9d40a63bf980494ef09bc53b5025838a5d8a130cff5201209847dd421da2f242448a9821d21c52a1e64c85af18f917e632c805b001e2a6454385f8a00f36a46d586d11b3d287e50f91469fff42248ac826f1fb13fe67fa902104de3eea6bbc4b71aed29867fc8a6130651efe02087be9ff3474c8eb84c7207d3fde809908905a6448a321c05b001e190a7f9d8291b5135de25e8d769fdf454c80d90912cee45f268ac4dd09be157424f4bc1a2b64224174901292a7456c891908912a6404a544ca89186106d661a81b5186d2db65e08d1507020e1c5b642d185ca0b448504fcf9b56153c5c24fa79a323e9c6e44fcd8a7614e426785689b7b36f47e4cfc906560ca461a4fc9981a0cb46d44dbd97ce0ca46854daf8506355412d4a7b895e29ec8e84d5585060d2c143405b9b12016a68acd15071a2e325e0cbc11b7a0dfc6a14a499b5e0e345c349858a76133c4c2431d94920c746aa4fc186560c846a44fb98d7a13fa7d1c0fb036d33ae6d486d31b552a265448c3699971424704405b80b604ba0a7c023029e494a662cbe7070230da625cbe7186e2fdc60197e7186931262a78dce980f0484a1e87750a052fee68c8dcd1aea373cbf38d4c88db2fec6258bed18925f9c603446ba34640cc85582d32315016e235846d00b6372265fcced198a33ac65f97e7199535ce3bf86d30e2d29be5378df28d8f1cbc363494d929a33f21b9c3731ae53e6e1428b809ebf16a431f89290ef53cde1428f5e955b5514119496b891614d202dc05b08d6073419c93650af63e8a321ca870c85031e06593c109bd016e79b896b08d62ab40e6805b1e9607344b5846b1f1a016c9ec938f0d3a031c7cd4fa79b9e35d43ef8b929f370a0c12d839106753e5e377980a9ee33dec872821b2125048e014812292d725ac02d90711ed7027c0528f5f94fe3cf253cd1e514f24d042564ead8af63ab27a5c09f014a2e0279bd43f06753cb626c80f9293d26ce4d984de92d7078c4b54ecd8ad2149426e497b92f6346a756c8390a9615345d844d78f06135c2c04e9598f6323c1958c5c969f0e045eb4345868a1dea566cc69159a316a561cac3169e3212726d683057d25969b581cd00ba2594108405b80b611ac6434c8d991a16bc63d4d89839a34fe08f812a9a0f19e42f84caf865a0ca46414cab869e0b02654c08b0881328e02e82109943184c2da4c73813a028c016406980d23262609c34f126906ae0a481aa972314942b04b5983ee315a194c329065e34c2566c387169506ae0d581ad028e341a562cc91070e2d42561c38106fe2d6254dc4c9096a46b2526c78b076d27d64fa8a4d195e141c6544a4d949a141465549f5994a27d46514a55841e20a6a7f88288de731943798c62949b142c4fac5091941206e2d085a90e06206a10cc2192145194602f812a80d35a9c64a405b80d21a7402d41c78436436a02dca4d00d211ac0e394a313ea4d1402d868701b62e4456641c788d6016ca1f81c70d0e036c9cf91e3277619424fac46b00b627d2328d0871ee62b342df8035260a194486d4a4d80d2097402d82650c6e41fa498d0ad1f2e08a48e1492b90fa2d941c28b708e030ddc5b2454789364cba1b5c36b07062d8a232c54f172d068e16196168197137c26e81730a4e159202dc06904ba016c3ca9647066a3d8c49881c708d62a6c2a3405b84ba01a4baf8931038e1194235846d0d3e1a5c0d183af00b617b41d0405b875e09747b193d90192032c02d821112561c0485194b70ef60d3c965492ba7b2032c12e8f63019208447a780c72f82307c1ec41a380d211ac12e8f631262071c0d18a4d12561dc4561936b12cd2936235806904ba3d8c49881c7149a4e7c2a3492b88d601a434f825d1ec624c40e3892b0a8f083c4b341a388d6073449881c703464f64b1580cb1706259a240c4811c3638242a38baa948b1534a654817902e53124f2cdc513ca3732281c5031b1216d24f8cfe913d74264130911693cb14246e449c9875a06da099c1331ee924c634e806884db24c4136893104c644622d2c5a51e95017e02f8121083d16962d28f6a932703e426e421d8086178410e81fa92bb257479b82671e7d2576131826d1ebd24c6ba890808ca3088c4f545a584be3e6a20dc5c309861cf4328435b8c7e09521a8cd2d1f4a342a18cc3d112b90c3e6068c31185239345ef42bd981616bc610427198625cac606420ba1460184a4141259b92373c5c9854f1b924fe46c740e9a20e09c2034c46d08d611940e386870632082cb78876b024a4e7c15e87952c8e0cd4ba28d6f2e72039c074825d01b629547a78a451e5a52b4b2986ff005e01144e490cf00d10af60929745273e35bc105831901ce03a40e3825d061e25b408f965302de00441cc8c132e9a0af4b2f430f9ade097419d830f0b4a41b485341258416538c18c80e701d211ac0e3825d0d0e036c092841b06b6)))) (q (q (ReplayFast.packedGroup 6 0x579a7e2cfc51e423faa8d0cdcb1b1e2e4c9e78cd2a317023c0954dadad620cea37bd6ed1ace1bdc720406f80de0afa41fc525107d26a66d689a905a136b68d08dac977b28f42e485bf23b92eee41c8930976700747c84931926242b479091b0972f2cfc2a88c36970f348c2a88b6693535d9425b84b9231642e2278cb8717762ef427889a9287a2e5c2068bb286df383c6cf836f1af946868d084b7097246da8d0d1c1098646ba866d24906752b8609084ff0a071d9457045019a9653fc28087650a050d7e33796ff06bd36b68df91c5097a46c267ccd2d0a9a2da21afc35f06ba1b040a5468d8c021a3265ec601252d2fbe0a4853497b32f647044bb99b5a0dfc5dc4bd99c16367c5278b2895c31db43b98344956b0b0c08d812a938b33e469c8cbd17d234ec58181f70f1a562a297d83b0a5d0b4616889c48a5f2fbc5f68ae117b219ac55a40fd81fa14ba453c3a9114d3ee651e961e9af7137493e8a5085a30b4486682cd234132be3b687730eea0d1207dc0fb05851f5e528927d265d049685f81248ca732bcb5a438f9f72194a1bbc377071e35ea273c7d709cd474e61f97e11a61473e6189591185547366c78dcd06563462801c01b2dc9304602785e118213f0675690031c4d3ef68fd8bca97b707443c9858895c72f6ca088ae29087210c9028ac4912b317c64e8aef192e31f444a8c94969f363c6e18b191b9a371444a8d188faf02a405087d6863b0c745a74d539b523f04685494f810a253a5a7cd3119ea0c946844ac59086473a20bc4170832168490b49f393e62b1223eccf71a0234a4695847d1a650df61be8bc3169e2f22638c35923e92d4659f809715cd25765a8837b18e116964ae85a495bf453c8a6873d22912b6603e8d5294e329c47de483195be20c456c43f18c5a0fc27dcd25707c933166628c0c86fb3ee460c837d17e12496492962e9f730e2c1c28be2891b12349b88c3badb247348e94c11a63618125a0c4dd09ee4732522cb41182230ec52291ee9a6f24bc05646f99a6e16d437c8fb8a0d719e48355205849e16d2901cbe718062cfc61b87df186144c668685648e5344c46058be50656309238ecd310e521c720aac01d02a946a62ea91a8a403175c8d4948ea3fb2e9404b8b28a3f72b9404b8b3ca3eb18fc39a51f19052328a8f2cfa30585478e2338660a397479c8e5842889f313e422c51d98bd61162238c05b08e1475e0408a7e97d72fac698850917d9467629e91eea2630ca46cc832d1a1132be1948caf18b50b6616c9131233a453a38ec71d1a61474e0298564a3a3174499c41e181de07828e7d4190b69473626e84df09ea5c8a8e5c77b0bde1c0a0aac01b02aa01720fec1fd22b51efe00587be80cf00dc03349a590be1c344d24b158c9a1e0458a51a590a223a48d2513b8cc244ea8e1c1e90d9546b62eb91a989aa0fca8d3d2491a9613ec27e85f5213926e61c589b92b894696326868c93731d644dc519f8cd64e4a165c2cb2105467616f9086a3373e8c162513185b244c28ccd665186544f693e84da94935cc41de94c91c8924464888a491a1d35de07780f1233531feab18c7e8a8b467482c82d32189128e8fa85450976128a530cd7714c142fe6e78d8f070e2e4a6cbcd990c02365a6dfd13d083936d66df85411b6935ae6b595231a453ff63188902896b42fc7fe84b52191465e6cf8e0f0702349a452c9731a162da41c38d328a3b229428e518b859a465a528ca5112c125ce4b98dab071a2e124b9c37f12e544f697285eea2731e64318451d827614720bec1a702f905ce0bc8173036d44d60c48a16a23f5934a3896f6a2370b843878d30a233165c9b3510f9e42404a173c2e71fe93e8e07b8fa294f7016c3304a7997ea60fc61244ad94f212b42638a7aa20f16fca1181eea20b0a0c85d8286a1ff58142d49192a18f405486391669e87137426f97fd0a463d0a87dc1e7143243e60c4899e93935bcc35d80fb81f603dc4e482c085c30b84842900f05d244f2879cd3117ca180469050f18aca527a877c6390889437e17190de93af0eac1df839113ad43b6845908f29ea420a873d20b06960d5286fc2d32241436684390d79e4244fa80cc4bf094a406286ac6e322f91b9e35d86e6a1a760b426f463d8fca1ad231cc6390c79420612e9080a0ef41d483b42e185c23fd416f9022a18f0ba484542e785ce42627acc9910b7e3d62349c69321294306a72827ea177091c1ce4d1d9a3a421a68bc38f0706345a853cf1709b942866aa82c48d27407c1749186831327540c445038d26140a63dd0a112052b165628c7a8343068422c4abf875e2afa852cf5d1fea420c98a9098a1474e0c989921ca0eb010c83a50a18b42166430f509f8a9a152c5d05081811a482a37ac5a30de941fe13f8637120526564ca8ff4a0f75fd44c584c1230527e68e98f1321891c3e4fc870f22721c3489e50779fb200e48095075807a3f0a836cc1b1b9a18046e5506ba92a2a5a831cbad0c022eba830ca912c990ad615a9082a0b7383461586011c15415e8a8901321124424a22915a96ff16a4bff4b4d8c022dfa4e0d3050bee27022a3c4a10a8d17e680f909505a644aa0cfc305116a17e20bec19f02f924ee13b893a95a30e0c5684a2d86ea28b244ac5071129260e259898295875b3462f436b86d62d3243ec87d15850dae1be836a9e83) (ReplayFast.packedGroup 6 0x18e208825d02ce0214bb092db04fa09e41c893fb03ae1e5c3228063053229e47a781d70756055214cd2db07225d8414c86e31572250214ccae51846309c59e8c01183a1e040dc8a2c80c70eac6918a07140a2bfc6908be519ea2d9c67f87811e9e0a642499075131e19442508f5d07ce3ce47e1908310b2018c04982ae8ca32d9c0dc8d231a362e1c51184c90dc62582208c167010a075c214845b20be194214cd57b10b60a647264155a91e156482f84732706055410a408582ce0eac042827d07220efc1cb83350672104493d962b170627e2208c47902ce0ce419a841114972a947a7441182ce0ce419a8085077e0f041d5825d2e5e10a45bf945308ea103468f84110c4a472c4c989b29467309cc208c20938b0eac199892d04651ea659b8bed17e2292c5f0445788ae2fb238cca330535115e5f48bf12d2a152c8c14187840e00b2042c28502ce115c042809f014a29fc0e9812a810b059c22b8b7f066a074c55a927b259e1d8c13f81872c5618dc04296e688af11e40b38b7f08ae4d543b181cf066a2ad497b836088af059c19a8b7f05824d543b187650756514c0e798070852352c23a9471089e115c3d48bd90e322dfc3228a63205a15842568a5113892f660b3980713f12ab61998aac94bb41a47ae90dc93f33d3c901471993263452278c3332dd10dce3c4871882cf514c1b9827d02ce297423484f113f20326064896693f30cdc4fc823294bb0dcc5ec8cb91996259c82f836714ba083a665cbd919722dfc82f83370466346410a801d05860622662c305031132e65ec837304f24e0c2394bd982ce417c0e88bb98852116c328437386e62ee40b38285014a027c53f970e9773059c1b9962b281a11a42788645217e46821b9cbb906e609747a78cc51ed52ee61b98232923f541c8be437397b2059c0e8825d06e634645dc8a51123e04aa5dcd4ff03a20cdcaa291b720be35ac5dc90be97b32f640b38c8183a2302e69f833a97b308cc0b38bd904f64e0c1b9847297b30cdc0b3827f048e2fec1b9c1d126ca0dca52ec31b03ea0c140c48aff1a42342452e8cb883ab3c8479c40c983aa03ac0648ad293f30754a7f89f89773051c49649f9ac5642aa278c1d5271d12aea38964d08e50ec69c18fb524390d96251917322e212ac8a9416786ca09ec838836504720c6c0b383b113f22ee42788f4e9773302c6118ae5293a2f724fcc167076208cc278c1f50c8a2c646e48dcb1b1e334c3c8958a876327e41b282470762059c31b827920be4a644b39655052a42a419d830d09e12abe55c914e93f30d941198205048e059c5fd477994a234620b3c1670ee61d9c3b78779190259140b3c36502ce54d42144493a112455c1148f7482cf124c0b389f904ba0d9413c8429260a3d3c2508cc521b127e612e849302ce10a49828f4f2e5e10a423a840d0c49059e55784290926352c185830d06ca059c1d88637253213c63cc877b21ee137a0b3caaf0852124c6a592b5061a0d9431b827b04f24a6418d89a9204a059a249c2330852606c1b28233269e13c4a7f827b04f20794124879918de011c26f92f7281a29fc54b90f7092513c61b282330852606c3cc94ff04f609e418d8247040a216c3718475081a26a481284f093534124a06856892c34264789915a81ab035410a44f184ba13c44d4871d19f227e2278cbd9047b38346658e0482cf3f1c5ec8d27148a3f1411e89611772059c27851f5ae0e11628eec0a1015200b27a9d1531e424242571c0a911dd21fe182957a859f0b3c86f908286cb0d9443f8a3984fa0a14517c0a9014223be0e28b8090ff0d9413e8a2f04663d4c1b28a2f1e9e08cc13e8091063610a48ee83fb23ea0ac45b6866f147223bc2438581117a199443f845f23de2b8a43fc8ef10fd47d613e825d28a63dae81890d8945f0d9482f827d050a3daca9c8a2f042a0cdc10851dda70658cc23a4317862e4924aa251b7a10e3dcc01a91b6a383606c11951b7a10e452c7b99813228146ce119833713d142ce37d8dac988331046a84fef9a1e507469c4a83a7060184541975705350d7e48882b106be12b27c9cfc31e423f626dcc2050465347e22b842895a7417c108436584ba0d945698217066e08cc3718f3f2a8a10a455c8999a132456c8f68f2086cb011c13f92f729fe36e418d8ad3066e08cc7c98fef06ca26640e290aa93330e746868d1f13324ba40c4897686cb4f1497b9383244a1dbc1b2839d038a40942ae86db23153fbeb8f927d09b93e4e2148f3f2a892b4e13f825d278a4bdca7f87990676047c9af839d1fde3d3c7c98ad306ca0c246408c1a9fdf0cec1828d1f06ca4ba43b79225260a08647f7818908521e9a855d05f125942a655c8d6b229d41be849956f22a93f16849917f04523dea3bad2fd0eea2b827dcd0db1ee6537489f4f93a78a0a6a79fd38330323cfa640cc8108513cfe9c78a2e9597469c565494da1561c34859480d9f8a2034857906f21523cfc7b695c31f7120364068bbd1f250dce22d8a3e85632534a8b82b106e517c6982820d0be2016422c4f53983642fc7a9487f8b0247bc43f494d85622534a8b51b1871a30628d7c047231503460688458919319ac4644ac79b661e0c3c68e4881a303445634c818c6232043bd50f7a6be3b342b24f9383de3c843f891b321ee5bd47c94feb8a1230b2400cf6d1002)) (q (ReplayFast.packedGroup 6 0x61c068825d001e048c168827b145e0fb430c8233046e02b403e938500fe56fca9c91f9238208542d182c3090f0d7424348318a122caa168c12f063647e406884672872048c30c81870cae196412e800f0d3e1a5c22e8421180e20c4267927d05a2034441891f924fa048c21094390c325f2c4d4c2b104ba46da418d43901a2119c0c384db0aca048c210845d0c32097413f922b0d8f4f84243c2b1236d0b4636382d1090e2db48db46c79ec246dc5b6883123de29a21e1cd0b273634b21afd3c50fa50ab62b28f170d8d061e00780d10cb2195c0c39413055a04bc19d86fb08ce0fe49a880131352566c34f86970d3a1084511819f14a22dd438e9176855b03440c393c525ee003c32c8657025e119c12e869f0d2e1a7422e935508520cec178896d157e07142b482ad04f60d7c8188bba855b15a412e827f16d60f0c60a84ad1e9e2444406418781a24f8c23386570cb2003c34f869708ba2f6419b812326a20fe421092f729fe09fc00a8c07281a48ac4d4898918722944499871d114a0ab2091c00f01a22f6430c8429278a048c13d93852381048e32b86590c3210a4119804714ca061c1e48122830f08cc13f818723812f6630c823696d729442b48b6a88af115c69845b396ea16ca360c6c115312dd66968d270a9634ca2d9c5b31a71036614980d8855b06148df8fed237646e41569032958f40d485682d323192a7e3dc800b00d516ce69e8d050b66343a0ecc4a903b129661e496b894af1d8c52c4a538af62b1a4e3c1e514ad1da6007805b153d0ff6007805b138d0f561ea83fc875b0eb452942d783c61da20ffc2d703fd2b8e0dc93c8880f0f4420349858e5e261231dc63b1ebd27862a489e095ab0e0456a44ef837613ba52cc76f18251eae4ed8ae2878b10243d5879914b10f0e1ac92ca87130f14c1b83c286e30e241b5837116e92dae0b28fc716d52ef6a7f8b9681a303443304b97a5ee10a49b28c3c95c7318462d8c6530122d2a51eca3d21d51c061b58cfd0e02316a548ca91244903460688b97075e0724999800f15c650e25cbc0d1001e139a5a1d81110b10f263b28cae81a30f245a180630baa1acc32d97070c6e09fcadf804501a12d0ea708b42970f2e5c41c4b6790722a0a124c1c12d55061e1248186968f1d94b894b458852116c20f43c983a22d0c3cb83c896870ebc0974ae5840a08c2569cfa3057d2b162138232954b0fcc2af818482231d640884a97ad9e2e12541d035215a0ba48e24a2d8a16141c709498b9a5a1424694480185d23ce2297d07b131645f42639176875f14bc19d811f075e200413c80630baa4bdc09581c503a2196c1ce8a2d06126072503ca0708f12006541852f00c6097454b842708423d3c9e292f7067625b41788a23038a074423a8447186246dc4008beb152a0dfc51d4a978baa49748604a838a5e018c19d811f150609ec92e80452e1e4d7cadf95392f6a11d406893832e992a565a28b470a122d0a2f8cd4b243a17c2297c52f00c608cc1b1c42706c52a0e2ea90c08a5f018c29785d507ee004419b905f16fe08549e28a948a5f018c359822f0a5e018c541827904fa003c1f6808f2e1e4f142ea842123ea11d2541c22f066e003c031825d150609ec9e292f7145e5ed4a9c95bf008a003c2ea8421236e2a5c0e8970720be0ac43b48ac4952f11d406893832db52a0e13f86372c4a018a0f5c3d100a207aa51ed00505d241a2516d1390cb514be03185d50c8a28b451e83af023e5c3c5418a971e9e196c3cc8631061206242978d30952f018c2ea83f900222b4a541ca3d00c6175408f970f26a2430413c8f3e947b28b419d4a3983a24d92516c0630baa0fe40088233066e5c1c32d905f0c6e08549e292249227406c8be891322e1288e210948281a3003c21080d108e9284e509917e840f081c54b4a139ef6424c0cb916090033de48bc90e31002457a503c42114252816859833a93f3578c2d18f90938b2ef451e90b90b7642d24ccc6d7213125d6184834f0ef525868ab8f212129240e8498f2122a91c661d682be8d87092438c465187220b02246d507213110661e0879888230dfc8d84167818e5512069c6f119f5031e9c180c681935bac06980d70831031e54180610b2e59d2031c0c700c61044064848d04fa018c00789030c6e059a246c0c900c6240c3198637294e031cafe9583045e5d8412e848d0abe137a246c1c723da0dba208c46923e5032603180c9120636c423480c68193514c03180c72bfa08bc064827d25b6097445281c68193018cafe821704ba032426f95071331032603180c7019209e400785cd2a4e161c8d742afa13243ac10d8f80818f031c15780a5013e09f479b42af80c60abc1b1cdb112050abe1578a39018d0abe03183630f32018c06395fd066e53fc15789030c6656fc2e697072a4e2dfc212847508b206a40d793db091a127427e4363867257f2063c0632bfa0ce40634135826a0b02157cb7f12523ff214cc2bf0d860d8a0e3d0871ee6071c7b540c7818e57f403140c7a8a641c40634167838a25d48d740c7801e032413c80630b9a549c06381c5235d031e48186330b9a549c5bf8799073a0eb47fe83371252031c2b493ad2a0e12048c140c9a0fe018a042d66b1c45018e0b3808525b6075c13e806324f658ac234905f138a0322031c167066a018a0aaccc51e9d) (q (ReplayFast.packedGroup 6 0x47bc22b4411aa562e9a13fc57b278a073497b896d02564d9425080db04fe0d7c7b093af141a2aea1afd0591f5643146bb85e300d909fe3c48545234609fc454884f120252c43bb8d5884ff047408d8ae106a25f7a042c57b039a4f1497b896d26ca016c37b808504fd0d4604e93ae84ff0dcc48488551a5e15148d188a91b69093e8ac92c7212d0726127828082d72f8c9fc8bec8247262c1a840cb89be119c06585652d52048c33c827f1eca4d7a091c1c509ba117409186990d4253fc6a381c8824701a422e876b1325032e26f84dd0196048c233848b0aba05aa13fc67914ca2aaa0b5c06901620e8418d83551715032e0b580ca83931f4c99f849e82d7137c3ca8123016259049ab40cb824601a400784df0f2a119c0b5856526ae032c19c87950dd20724b5484dd25961e541d5846704fe1a641af427f8f2a0eac34396f12fba4d8cb6891f1043a482c0c486f282d7137424884df0aba434c3ca83ab08ce1044209827f02d6190a209c7950bb21e7a208c39f2825071e93f83092f95048e20984df04ba119c034800f0246186430686130d321a8419d94ff1a8e047c2da90f726be1decc17827f061a093c1ce82b1038d048e034845d0ed6264c20984dd09be14f423384a10aca122c5c7893f08ce0c6c5328f4f152a2fac2088122971f0974532973f1ea5264e0e296a9278a2ef44c985a31a29104e26f84dd2fb2119c2b285250f2a0eac034800f039e0cd432184132fb92e2e64c8c9d192e14245434b899ede3c7436b8f8092f325e47dc4b678f06160a570cb8b1b6d190e34c86130c1a119c26f84dd1a8e60bc2b285b504fe122c31d427f8c1a184c13f85651d9a190a558c4092b0d28fe51f86f8931f263c84485bf22ad28fe6988a3f14771c3451d4a83ac12425251fd095258e455a51dd15b258e426249ed483127928de848906722a50b36166900c90033c744008f80830f06240c34989ae4e0ad2495cd17125520c61178a3e80d301a415647198da25c22360d01121be421a299d38112462c9a15ac719131101a60348619056a1a7c34b845d106224fc19b842900d208ccaa380d125f24ba48f18f630d8228dc3bd84f5208e14cc25696a9074212044888a831a4d28de97c92e90eda4bf407f8b912d520e84489ca5116ea5d54693483181a24be497480690c321a5c34f8429106208cc49f95470ef613d426e483181a24be497484df00d2186421480d11ec624fc3b6845d23c6017c406d35f2e451be68a992c721211b06bbe86352a7a110a0c3c1872112404c8259122830f4b1c0c39098891b316c7d28c64853b4e14558829c88af2e3c5c6850917110df66368ca5194e3184bf38c7482f353fc37c406981a2198406892f925d203440bc84df1ec61a7422e8467056a2ef40e283a100d20df422b903116cd05e60688f630d3a117415a848d074205e45de45b398b61bcca0e8c64891b123417882b501a23d8c34e845d08ce10a45de81c5016215a45a084a114ca3d3c1be880d16a23f5a246c2b50675104e214812b0bde115402f42b581a20ad43304345978e2f5c5e297e717a90ad634e80d11ec6117415a83bf177901a60688068856b504c156c0d10cc1061e96382b51fe901a60c3806903d21232034c0691f89061e5ba8fc481ab035422c40d1825e034403196252b0620c2068c2ad0c32034411b4153a2620e72068d4ff0cae1964007869f0d2e03449988ae10d820d12068c6970d3e0ab430c80d129fe119c19b833902a61b8c32c827904ba191449f83f9278a004400a9385131230e48d9876d147625fc5ba9177146e25fc2d989130969054e00780d1055a196432b84130c3208cca7f8467066e09f413c825d0d3e1a5c6378bbb072a108460381530aca061a0a9c73302a620a41d644138c3210a4209893e9777186411994ff066e0ce41ce935f204a4f1408e855d270a46cc972821496db15ac2b785711c692dae3b99224855b0ab4097418789c2061c8bb42ad855a57f434e82ac9317262c69842ad81a20ab41cb8b2b867629a608f935e855b0ab4a2982ad106128ee0c4871c906303441d783c1039e0cd41d580632c4a2dfc82f8c470c611bee4188b2c855b1bec32b82ac8f534f149c246fb8d2e1a7c23386570cb20c6c0688367001e1ea41ce833b0df61bf493f93310aca13848bb8fc50247048c61847a981a21a7c34b83ab07220cd442d81cf08ce09e41b38645278a04ac9c2811d041a3d3c0c487a88d8f20a410a40d18d8e514c0684a138c1a26a62fb8428927f1864477ca6504651b1e068869b8d3e1a5634b8487a9fe31ba156c00f25d21adc2e9869f0d2e24fc55f958084ff429c2b4419f853e3d3a0c3d18322fe1c345094123a73628ea068c0d1282623bc09180d10cae1964007827f04f654e4adf812f25ee53fc9e29385030e183434d8695277e210c49a8a04830f034432b827f04f6048c32c812f0676047c00786fb29fe4bdc23388ef030e097434f86970ef62cac210819f090d09fe068846711de048c0c386570cb2003c09794ff06761bec13f860d0d361a5454c88b50d7a0ab426d427f84fe048c097833b023e003c06886590cae1beca7f846711de061c34f869708ba2afc9158b2b0842288c0cf8a5104ba1b1c53493ad13511b1e2b284cf0d8d2cae87b96d894d33d847e28beb22ed23bea1c82d1814202a400788ee8247) (ReplayFast.packedGroup 6 0x16c06d8063013e0294545971d03c6167c2d882330dca298cb8c8531265e10946a88a168ae70ce4371857288d71eac4fa846a882350f44fa43579e2a37aa0d6cfb50be1022e22c808b06ae06b215ecdcd19a641b46c78dcb172619ac1978410833f067c15e47019a9e08da37bcde11bbe346c30089508cff5a5cb168c688b670db452885b28b4b4a2452385a901f515ce1b68ab912864722298cd93257d0dc62b98f3306e23fea1bcd5e124890dde3268b4886af14c4222408f808e023a044c08906ae29cc8cd41239f461692042c123010a073402d936520e2028c04e935f1702046c2d385b11a2a0ddc94e8a19135a117c5de4377839a048c83880a3013a2e049af811b010a4d9455e817b293e251409780a706720e6a1b8c05103f9054e8ed91952086544c85b41239b1207348388153050a3d2c091812e86db21f41bc4123810a048c1b69071295a4a347cc846902a6073402d936525ee0ddc9aa83710cc243c43b397cb2c9a291c6b7849114965d0c9b48d7b0de512461a28bc286ef048c19d436d839a4d940a981cd0256046c042805b06e2124496d90f10cc25f2c4a1837722990dae8089087227e255c8904123839a4d9433f9071010a117c41882330c2e11a419c80e70636054c14281cd00b64bdca7f83710cc21bdc09189af06c21cb4830412386da1c040918b5706d65aec23546f79f321bdc878879926e25f2c33e863c8def35ec4d985b306c235bc33e95148cff0ce4248c153010a12840e6805b06e229ec85f8943207242c48c8895723690e7e6998a751a59054e0a9812e80cf00dca6d8066853f018c33041fd80ce00dcacf41e594062884248941c82a707940a983910672073483894ff014a027c02d80e715a62e042cf85b11f1e286437090f882a70cec0e6808520e2079413b80a5013e016c5c0837103c6167c119971908d2054cb6c41e583ca06bc79e41e5a0e20794042864329fe07349b280810046006c1b8829e83cb0734095811d010a41c432194ff0942016c06d837107420f041cf81e506922e0453e802f2c060cf433f845f0dee109476288fb0c3a16dc0fe8b8907ce5cf495e439f839a04ac08e811b010a53fc9b2829f853e19fc234839f1a1a43c237bc12b02364d942148bbd0bde44644d9467f80b6188c4b3464386720e822f1d50d019247021bcc92b15990dde2f1837717420de45bb45e392ba32422d2d1e50fca0ad2295c52b195109c661a82710aeb3fac618449f9686249a1feca3317c90dc6095811f13fa2ad2136c05b04d9048e1b88700810b04bc09181cd20e2028c04e808503ce2e02042c12320e202740518085039a4d940958b8102362af40f285b102f6136c24f8d0d07f912466988a1b0a1228821fec9df03c6029c43b82331e9e0ff44d3899b271a2742246c30524410ee68808fab246643121a8c3ab2c5649ec5c1419f833e16bc6cb43019aaa56cc6d7426dadc603aa0cfcdf10c0237ba091c19f039a04ac08d8123050a04745459648833f41c443b9071039a048c142804517020204048812b0236044c9e292f712da0c6c04284a100b6036c0cf821706720a64528835d1a621c04180866104d90c06528870118ce315c5a58c5918b60d443c3813903760ee44a688530602544c5bd426d8b4a01b43da87f3091a09b48e3448da72e25320cfc05b0cc2048c04281cd25ee4f144b6812b023641c414280451702020414c8a51023a53fc6b7819f17850a6614c8ab4882306ec48641b3a49a1fe2091c1cd0256047408d93c525ee25b49b294ff010a048c1f681b308d20ce41e0845f01d6109c208839115162b4c50c899f137a270c4e5850912fd10469e281cd01d604ac08e92f712da53fc02d80b301020a7c3408f4f0822104e0c48be688232ad43f28d128367048c04281b2878b1bcc24641b3839a04ac08e811b278a03ac21381b308ae0e820d9c3a121f62a2a091c1b306720734095811d02364f149ec81230b3e2a2c1d041b3810a0734a7f93c525ee04ac4b6811b078a047402d80eb036657fc02285970b36167c9b591e517022a2c7a78081031243ccb9c8bc2878b4974b24435f83121e9a042c085025d0d46857918f29de40da13fc67f2ea60f12091d23527b1021604285d7246a41c2042c4d5039a4bdc095811b023a02149d789f718e5021626a92f7010a15d42eb86e0810b135423484e1010a4bdca7f805b02460ce49b4911912ca3d1c618412389aa021423484e1278a073497b896d0256046cb7981231a5902160e6812b023a046c97b84d50bae02149d78c730b621b82042c08509aa15ec9e281cd25ee04aca7f9489039a25b408d96f300b64464698812306724da44b28f471869048e19d845710fa0e8456340858bae134c26a83ed04fe14242bd92f7039a4d94a7f805b0dc244642d8857517020d44270808506724da44b28f47185902162bd92f709aa175c3708575039a0fb42d88b8106a21384269827f26ca0c6c0428411024509fe2bd93c5039a4bdc4b6812b02365bcca7f84a100b6036c13f83390dc244649b485b10aea25945c0973f06a213842a2835e810b4f140e692f712da04ac08d96f306361b243708575010909fe9e281cd25ee25b4095811b2de60c6c36486e1067615d410b827e88231424208841288af047408d93d91516078c56244138a121e242098afd11865b246d044138af6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d162df82290e8a3eca3dfc5bf0e8a59ea3dac5bf0f5b08a4028859e8f5700a406847a794f65e02033c7bf00cd14fe25f853e813701d440587c111b63e7404d837b10811dde8e082368ed71dac1c6838717c51dae59b838116750b9e68e898105cd0a762d086370539127e8c28f7f093e45923abc44f08511d0e01484748e830344143472d8f161c5a380c04f0436167a0c3cfc7030d1bde86883e68dcb00eca9b85a68c9f1e549b144f9835e13e22e6c661025e016c2ea80690ba6173432786810cfa259a340c1891a3119f62cd85971766578a327c05b0baa01a434f86970ba6173433e821727c60cdc34097590c9e2aba340d6a9074119f62e682170baa1a7c34b85d327c60cdc33e864f8942193c51f467d80b617540348b4e8c9f26240c44643a4fa5364a43463b80b6032a31cc69d2205187e2c4879308e511c691a902488df11c42374611a416439c32782be8bdb0afc160802314e5178e6278b59178516ce31682428b6300f47d0941a804331dc01045a5a2b63c8484c451382fe011426c431d8bd61094c0b42d9a49213fc5b59544850b131496341b181f2603a0cec55909162a8c2c4876d033904b63bd830910b5023ea7f808f0c3237a43c986990d7a22d49bf86e3265e062468d408f8c3237a43c981d10b1204b40d8833726fe4f8c02d800f0c2a183c2da8703103604aca7f863b0c720e740bd808e836318646f4879303a2016c00786150c1e0a142da8131034e06bc0d8811f0e0218ec9c242858c3237a43c98699050a540435e42858c3237a49bf87930d324f8c30a805b2a0216a400786b5116a3e2c1428e0d063a144a142cd911b86141c4c68512825b18646f4869d03a21e4c02d800f0c2a183c14285b505b216cca7f812d023e18ea16cc61500b6003c30782850b6a18646f4869d0f260cdc2d994ff0c750a1630c8de90d321a740e887930c2a183c2d482d9066e16c42d995b702564bdc9e28f65050a16922d9c2811ade322a16cc6191bd21e4c371937f0d320b64a7f86bd265e346a2d8c28706aa322a2d3c03b03dd167e01a95608ae74c0c2354563a2563dbc1149082895b3fd480f82291e391206186820e88d73f0c78782291fc9115e8cc8bcc88135d2c8ac43fd8c0242521dcd3e5279a3c7a1b8d50729650d961cb828684a7095c129863f2c6d0d463bd830d13d10a16142863b108655da13fd1ed2122406c8be82e90df1079e2e883f683cb1c3471c41cd8b2e166c56441b78ede3f320cfc5d500c502261838089036d03ae6fe8f1f19c1036e716864d1c51029e3a087432311028e8c0873f230502768a291472282452c3d6914e810b22d4638877a805b17042dc9186805300a40d88f3c805302140169071013a028c01481cd00b65c645c04085825e00b4838809d014607340538f9b005a41c4014809d014602140e6805b02f62e042d381e7253a14bc89a40a7805a41c404e80a3039a3e6c0e6802908be00b483880850146185c1fc8339066e184410b831b014e027402d80db06ce05ec09596a9170211a408d971d00be16c413f931f0dca07942568d9a80530d440169071010a067c9f9809d014607345c093650256078c01482852b4203ac7a7817b06ca26ea1a8c085033e41c49f9802d013a028c0e68b8126ca26fa15ec34b15a5067e0168085039a41c4051809d033e0fe42cf8b80833f41c4016809d0146117c0cf81cd00b610220cfc02d039a04ac55e80eb805a592411981e30bd902ce3ab8716814b141c631402da9fe00b204fc943229900b609781cd013e00b443b96ca805b021404f802d27e641c2016c0eb066a11a4052809f01660734095811d02364bdc9e29365010a4f640cf973326a20114106802d1e9e02045f983dd179903ae05980ea833f0a244ef811f039a4f64340804523ad03ae0e68c0a814b4bdc04f93c5010a07340db93d9023604740528a8b0b3e0fe204fc0b300b603ac31180eb013e02cc042805b0dc647b464486f7183903ae04f80eb0166109422f8469010a073402d80db26ca04ac9e292f7023e592491786f528424c8ca8d8ab514c64a44298932f12660dc42b184811ee22fa2075c1cd0166027c22f8469010a016c9b293c5172e16842d1975314c6433c0e6812b023e04742149365265a4bdc9e2808501b603ac525911f25224a244998563090226dc1dc84a3179d039e38e8fee813f115c05981cd00b6039c04f80a51702169c0f1859f0c3e25ba073c45700b602cc311845701ce067c19a97ef17f5067e0e6845701664e3c02d82bd1835039e0e6938f08ae016c03180b305060a1c073833507220d447a783fc81cf021418d805b0676039c6f4819f22f1115e22f805b01660734838809f014a10265c085a70b3e18745de40e7a492258c10c40b3863602140e69273067241c4073936502564bdc20493f326a2011423483f908ae166c2eb939501662ad453189330102158c24083a1136e16ca204c1cd010a41c4073812b023a4d94939821700b6036c396846b0bc615ccba9840928a65dac55a8a63265e310468d4573810a41c4396846b00b615cc838872d0c8511ae0e6927320e2039c39693650672016c234845f106208cc33081cd010a04ac08d92f726ca0e84235867d1eca1dbc1b096f30a8e24444bc446b8256046c97b93650b4a35bc14c846a8e5b0734095811d02364d940738217010a) (ReplayFast.packedGroup 6 0x1b243fb88e10b7e12040f6900f0cc22dfc4f68029075e5024934420d9fea17541308fbb008a08341c4901104be4022130c09104d60984800901089231f7c1ed44818d9240340c4950288db00a423c4451a08a133c1fc8013002a43fa16ec03f0dda542454f87f8844b0b74112950887ff02b4c1280b087bb00a4a9c43d58b0a15a21d6c7f9007e0ba492641b385d200fc0d988f487571dcc42140d98ee613e202cc05901b10e3e3b88a56871300a4559420d84fa1e9a0f1c2130b46078c2cb8a91041909260e1802904910d161ff83d486674bd452442cf955a08da14ec1e30a010a362fa8aca84b3170c1c74255a46a2a9211ac367059d07f625f85c32e9207f20d5c5592655053eafb8b1e819f19dc23740cb874e1dfc378876081174bdc0e7812b0236022c06597dd0cea19dc02f8235205e4f8c6838f4f019e053c23387e5282606ac1c897d9240506aebee8d071e9e19cc3ca936300b6095437481ab2c463fe4a5d861116a218947e58fc31fa612844c341ab9e9e2f445ea8bd30a1206aa12ad6d1241612420a7c08b01964f8c3f294e30f2a4d8c7ca831b282640bc49d8be700b61e5412a84672fba199c236814f17fa3134621902b1811053e02d879504aa5f7422884670cea003c0a7826d07d61e7c4c2825884db11b42848bf9188a5f9c602425987d61e5402d83dd04b249b4c0092fb0a8a0d14bec84e084b325fc15f82558dd20e44058414f8d0e268c61f86e307ba408c8f091e90f7e4322067c0cb205e4f8c04597dd1a0e08d47a781cf0256538cb78879526c6504c7ca805b001e095449d9235008a166c53f814f019d0956065902f27c6022cbee8d07046a3d3c3f28673282609645f2825d297618440c49201183d08d604580cb2fba19d40e783ab0cee2e5c095805f023a044c3f2902f27c6341c333879526c63e5418d94130d0e0954136825d1e9e2fd46128bdd0de208d411c96c3051a530478698271ffd08d612e97dd0cee016c34382352c823d541ee4235a0ee4bbc975973d00d61f5411a95a684db3d3c12ccbcb0722033a12ad1851efe43f487490210faa088c48e820fa63217ca0d5d09121c63de44b39178819740bca098f950356083c1c897d9019634c42fd831b27c61e541d5805b0d924dc43718d790aee4e2433386790cee119c5b680d304aa2dc46a18b071a8206e47c142558efe1c5c47e92ad29f232d45f08cf115f65db468140cb819606ac68c40cb835634c4a0983671f2a0c6c02d8467084e032c6998b011a5a0b6c693420f8356346421393e3205e09549108467041e3e54a0981ab01161e540e783ab00b61a646bc80cb16ea0dc4b208f7122ee4d945f542559f2a073c33c8f650255083e0d58d3128260d9c7ca831b0f2a0eac02d8c6915d2083c2338c6505b6318412a8679084e35e40654255841e06aca0983671f2a0c6c634805b15d234c42338c6505b64f8c81792210bc6109c52e420f835631720e9c25504b23d944a741ab87561e5434c9413205e073c0d5885b19560d341a588fb26ca0eb20d5c3ab0f2a1a646bc818881171a74045869727c61e54a09902f1f2a0eac02d8c6f03a606ac5f241d38f2a0eac02d806901a2287497c8f630c621f9438141ab984a309c06786d30dd20e440588fbd1fd1033e53c8be481171e5481793e31e9e341ca098d4b1f2a073c1d5805b019e08341078b830902295400d801d00b204742d085a30356611c4eb80d10a5a022ca47846e819f1e5481793e31e9e341c7ca941300b60a740e98a1d00d2033c37480b10ae5033e81793e31e9e352c683829d2826074c50e8f9500b601a406790a308dd074e02d80d104f24e0c314419f8ed630645f8837f1691060e0148b1880c7266c199941303a62c6419986451b96018c96e8dc903821e340cf8183012209eca0a838919a5060e29e92dd1b9209b45c981831b9e15046e3426da5ba31246e4419fa5ba37243c681c125a222e445e88f111d253f466994092ae235d45c994f11b9d018e031819f24ba0ccc86041d38666016c0e98a7b259e1e5cbe78063033e48d4136433380520d9c4cd83970722267c19983cb1f4d0cce1998bfa933f373c6ba87251a322e4c58c86451836267c6e58c7b26ea37241e5945302aa2fea4cfd02f17f5266e6438dcf25f2266c60d8d1903d24ba484c86d31b99266e9f18660932708a42df86068f231e443c4878b1b291e466f887911b3126264c4898d8f1e1e1471549899b4e1e046d5496faa62148c2d48087093a57d407c421f809e170c11187dc82bb057498c821e92cf16fc3804965859244ba09ac44f2b1101be93e813527c201ba4aec0512a9e5442331c0b11fad03567b192f90cc6271c31a8167270603524abcf1f1b8125468c38fe922ce42647c089eb0e890f661ec8a830e1a27c24a6c18516a5251639e85ac814f5afc8ec861a81472b7c05380a2927f436c7b9804f1ee6453489f89338b861f72393c02901610ace39382b328bd126e49e849a9257383c7038d7d1aae533470242d180520b42490c921098a12fc8bb4921a03612dc80e4181838a4bdc0c0491199e651bc68844e989d230c2454c1c50052003c517935c8edb497c03b9436877718d41dd44818eda1d94414848090871d9418482b49063510c490481ba5f2561c9de97748fcb04840e7812a8a07140c27d47d381a2198a3e0c27b0cc1)) (q (ReplayFast.packedGroup 6 0x8cc2c4811b27f6085c0148467055a055c04e802f07da0114371902502fa156c1cd8499014a0d2c8738c950a26127cb169023095245d2052c6e3031211c46988995087a3de4a5d91790f6a457a04ec0d908b65c6c9af811d0466029410a81210b12046c0d781a727f60714014800f170208241fc859b156a4c7c12886e30139094606c935f023a04841198589014a08241fc85992e3608549fd81c50052003c812817d0ab60e6c21f82512315027601481c52c620b5cafd93910ede05ec4b48925013908260d781a7038a4a0416b874e814b03649af811d024208cc2c481a727f65c6c0148467055a071400785970b42168c2fb820922322ad40c48d31014a0fe45c0855f25021d3c04081810ec6585a052c01307da011412b920b20820294630458993522d1229bcd3d1a1e27dc1c28c608a2734c421e849f9eae2252238cd271e6625fc7a68ffb00a24c74811912f01de151221ec5071a510a8e811912f09520b4c86141a38f261a8a0a9c5a3034503660e280d902a60a8cb5492f708e2165c4f142a380520364c22948f087a0a8c2fd8dcf1b1e321c58c8a151b9510f606c83b185a24092151c0d9308a19844a182a320da4612151d75b042e03640e281530b121d8ca4782a3204a07140148959213658c40d38121264e068c2d189e28547071406c85890ec600a430f8153089e5c44c228157002a5aa4a4f86e3138a0ec20a9c1c50052036430f84470b121d9cc22948f29d204bc9af92f7278a409408f811b08b20b4456c86612ce2011415184a11e86144c35c96f326e20cec10b8943093e054a151c0d9204a07142c487670052187c9e2845926be0b44b388045308a1984993811b023e4bdc09794e90ec6523c0ab82a30a6e5684298833b042e0ec63308ab91286408c7db91df0d9647aa151c5890ece187c22c8763291e3ed494985a903450366b5480d8851b4d849af40d981b20ecc2af8029169d036606c8d8f0abe04bc3718339038a156cb54928700524bdc146808b08e6188c1d889d12e7e474c8be428da6be04743cb828c81b3156c39a87972d5204bc06c935f023a0a3637489ec81b30ce40e2855f0ab65aa449b92870f2e4f144bd8ab50b5628cc06c8683243a10f47da828d054510f621e877a81b30ce4230862325ee157c37196a9250e1e5c0e289d126aa0e5c0bd8c8b103603647a791d3303d16ae9e292f700520e4c4a388a90b560d84bb88a470ede1164314497b8abe1b8c18d81c50ab65aa449b92870f2e166c1f9932f0dd225ea49bd3c5126d1cd62af96a91b2110f64f5843d0e6929262af86e2947f116c2128bbc942b469450a4a33811628be0148472944b17ec7a7492b9256349a510c05d13ad286e330917a94330b4ca774a1782720d1a506d397006a49ba501c305195527de5818d3b1a1e513469a496fa9fe25ba0e9d4ff03a50366a7f80d88ae753fc2b94503a9fe140a096d4ff02590226a7f8088836353fc0d84351a9fe0d42091d4ff02450af6a7f82bc810b53fc04249f5a9fe2b4a4bad4ff12e927c6a7f8ca282ef53fc0bb49eda9fe36fa4f5d4ff21dd05cea7f81728c7b53fc31e49e9a9fe3cb24f3d4ff18f1278ea7f8bb693bf53fc6bc46ffa9fe1bfa4ebd4ff14f92746a7f8b828fc353fc3f0405da9fe01720d2d4ff034917bea7f85ee90b753fc42d4631a9fe18c249bd4ff126d24d6a7f8934925f53fc49746bda9fe1af235ad4ff0d6924b6a7f892c91a353fc46848fba9fe23ea45ad4ff116903e6a7f80f88ef753fc3bd49cba926122c87a49c781a24972142d01122921b0489f8285210d1eb67fa9015203e3c743d187ac8fa735bc5e48bc717862f141b494728c6f18dc01487d2937b1ebc64f40198026008c00c46fd937a3892103c013040d1afe32b86590cf2415412393d125aa06a410485b50dfa1afc39849c3837206ec4dfc02916251b0ea7f81c513c5081e01186c28033081c00c49bd9c4e356c6bf97e71a5926ee61b8bf718065f9c5f349b78c5609623d7c54f0f5d26ce7e78da4935b0e44c0349a7a45619ba4d1d5070dc6408a4cfc7930355266e02d861901a2538a4a6c35502ca25324c9cabf129d1f2692e80d10f9126466608cb686bb0ac41ae836c930f42ec1d04959a9fe279a4a7c08b067524eeaa29249265924e638690229013170c404890a919341343f8484380522bba3a3c0b30e8d20c68fe8c948f4f0ea4464435d848e0d740d488308d0b53fc0228d36839353fc3b387731ffa0ac41b3836d0bce0a040e482470d091e8e2e285bf23091e7e05e80c48ee300a4573476b8cf25912067c0cf08f11d86008801b170119d601a821b1eb118962e482dd85d20b72304c5c50db915e6271857886e71bc41b945e38c6a50d2100c0bb040115e6aab950e8a8b00cc2bc4109809e17cc38693190a89003600681088aff469c4e045738d421a646bc454584462562296c44f25211406284857e89f311bc31d847486f303c41bc4481953646f2203cb39169a2df21c4c05b16310d8e1e887a286b718ac203426bad0e206206cc08d12720d6cb6880d90ef509863358290841b1e1c51240b38ea202ca0f6c20d03da407c12fc69d06c507b67fa8f1d0b7e07b481191a908421eb480a41eda0361c3478e8ff5032e40540f684a108424ef20f6cff51e3a08a47d987f30f4218243438991200a264c2c88197202a) (q (ReplayFast.packedGroup 6 0x54cc2dd870d0f3a233c3ff82291d5112661eb8ed10ae215bc24c849f1d7a109c7748e6100a21014435889f1e0215bc2b597c30a1d127e21084251db912661eb849908423af224cced11d8e1c3424c8e9d04de327224ccec70e1a15bc2b5978288fb3a7c75284511d4111c61378fb2887f082496643d79da20b5c1eb813487df061c73143d78ade15ac0f6845b2f72574470941ed8ae215b42b78df91bf6122c6fb41e5826a3b442e397a3007a015c2b8856d084a0f5cb0381ed10be3c2477988af0aa6113c0f28f0487af3b442b8856d097a5e5c7778523089e37ea0f6ced10b8e5e8c01e80570ae215b4b0381ed10be3c0c77788af0aa6113c77f81e58a4637ea09aced1007a12c402b8efd259a21643ce810f1dc6109477d83bb1ded043e0c38e5a80af04d4736810f00ae079431a82a30b9a197a151c5710ad611742338dfc83cb3b440f282a30b8e5e8c76043bb897a07b20f2c057021e3b442b8856b0842109c1f783d7077611742338ecb03ca3b1a1f7c427084217542b7856b07de3b94774870d087e143444c88652f4218dc759443f89823a0a1f7c5710ade0fbca99843d880a014473043ef90d621a43ce889f10e6233cbd08ec71d96177c2dd85d50ade15ac386850d0c061304343904f1cf50f5e2b7856b1de63b84777870d2a6621ac44f850d09823a12151c057021e15c42b785cd0546109472a8ed300a2101443488730d3a413c9478eb12f423b52151ced900ae043c7688edd0e1a478c2b58e248217516c20240579da204d402b810b05463a0473285c7056e0b5e25e8ec68547015c151810f026a3b447388ed5007a3bbc25e81ed07ad042e02b82a3021e04d476882d71cda00e40858ed509923bbc0f6c56f0ad607b2085ced1026a043c15180571cda0b5c2dd810b1d790dc62b6856b2d150b5e16b8e770d3a36c431c42d786e20b5c1ebc82b1de50dc626484c11db10b5e16b85c7056d0b5e4158edc8217132415b4057821e015c330869d1d95015e73e8ed1026a0a8c9de84a10baa043c2b6856b00ae0b5c1b8810b1d3e5ec475243718ada15ac72c97b11cbd042e17484a108661fe497683711de2058c08543718fe22194b4e42d79ce2399c72584330fe22194bd093c31cd1015e768813505464ef4250977f2eee015c7338e751ce60b5c72540578baa3b442b6805706fa12241b8888f2f4a3a7a1bec5bb1d420b7611482dc86e315b4244888f11121f6c3fd88731ece10ccbd08e9920023a4216bc3ad08650a8e31a810f0c723b442e6865f1d963b1c38682a280af015c72d42b7ad3a21c4b0f42a38ae215ac6eb84611be109eebc98ed684d7581c104d2652a6507b64d29606821f00a409a810f1da106ce3fd88b2821f03447368e9704ba043c76481b326f63af20d9d77703da3b1c0d98ec2821f082475e93bd094239f447a82e9021d082615b84c310b23c847ae888505be0b54bca8eb71d6a3b0c8f981f181fe3d3a09aced103e2082413e8eaf1d2e3ae4729803511d61fc43ce88652f423b0409a8251830e3afa104c66103e23b4402d869d1d5e3b2c12880b1013a0822128c9c704fa3a5c75e8eb9008623ac3f8879d10ca5e8476081352a663afa104c56d0ad6386c0f8805b01623b441048eb9285a19bc492420980b602c42b8856d0ad65e047648e7d098e0824ac48b6d1c6e38bc2458bee8413016c73e97811d921a74765845d24ba3af474b84c705d2256c72941f19da21f04014827b010202bc34e8ebd1ca63a5c7658e7d09920ba44ad41a79116574a0c9c03d2599061e2b8856f2a85048ea719722823b1d546d5856d1b4615bc6d0856b1b4a1d6c0c9818d013a07440908b8512be367c36c8d0a823709ac49140fb958634ba04ec0fb005e02741cb828c81f700bc04e8395038a5c6cb54812f25ee4f1418d89f505a21d3c81286e30ab624dca83892b204644bc07d82d3054612d207dcd311a52141c23e40d9838a00a40079333170102960df81f0813b00bc168802f0052036423382ad050d00be07d855f014a027401480d908ce0ab40e2802f0f2e4a7c9aa86e9066a05ec1b891ed06f900be017828c81f7029404e802f01b2119c0e28029291e060426f845b073647b40a3817f01224f1429b896d06760b82052c09d005e036423381c522324da45dc409d805e00a4007809d1492560c2eb926d291e04bc502833b06165c3a04ec02f01b20274a4784271902446a04ec0a5013a03641f785d10b36165c017802908ce0ab40e28171278a0bec0bd963112da03ec10992db1e9e0f5c3e9409d814a1744017809d1656446a04ec0a50ba2166c017802901b2119c15681c50f2e4a7c374833505820272052c55f005e00a406c8467055a07148fb812f2e1e4f1408f833b0f2e1ba421389f5013b06246988be718be25048ea870d2c4500be06c802f084e03640178617013a2924979409d813a024406c845b005e17ec9af812102364fecb8d812f042e00a423382ad02ae14c405281870ab605ec528855f09324cbc29b40a5863607140ab8029156a49f415f85470b5227f45539549087e09fc1738bc102f63c444c186cb1eed027606c845b025e00bc11785fb26be048408d81af034e0c6c9fd971b08ce0714014902502fa1d3c2ad86e30b0a0e6c24c932f2a9206241a5829b024500be06c935f024204741198589084203649af811d0242) (ReplayFast.packedGroup 6 0xde41be8e8b1d1e3a0cac68a351d090df6768979b11461fec44c88650366015c219837d146a3a7c2188ea886fb3b44bcd88a30ff610cc1b88e9c86f33b440d982b7099e0b5c1b88e5703660adc26780571da228d472f8e592b1a398a16bc1b310ee015c7688f091e023c14ac68ef3146a3ba41eb8e60856f06cc43b8ed10ada0adc16b8e8d1df600cc1bc82e91d4d0b5e76882d71d123bdcbd3979485af3b44bcd8899110a5e541be8e86856f396c7689795110a23cc76886ab036621dc7308e5d1c9e03041748e5084f711ec253843c83673b440d9827b2f6609ec0d997971da109ee0d982b705ae00dc76883ef04f6015c76884391dfd0fbe02b8ed11d160fbc74742b7805206cc04c80571da215b42b58e6f1dbe3b6c39e847d0fe222ac2ab815701623a0412e82b688fb02647378ed100ae3b7c0d98edb0e7a00a42b6856b0962155c0ab80b11d0211f412e88f91d361fec47a44b1916223dc23eced10f3a015c76f81b31db6563476a873d05ae15c4740847d1da6113c26f8e3088fb15c42b780510816164492582e91d350b5e72a81b31da25e5c0d982d71cbd10e61f78f0285af015c7318ed105ae0fbe2e386f70aa506ce0d98ebc856f23d474d41e59c9e3a1400181868367079476881b31cba00dc74482b70962493c77b88590a461e749508187089e3b921ddc03705af010472741b39da2394c25e81b2821715c42b7856b0a1e226444f879d10be042a15bc0571da23c0c7448eef0082132413541e581320794737427b899206ce2b7856b036509ae218887107d1079604c8e7501323b442b7856b097a392c0d9cf1927d504d64368432818715ac0f6845b1c11026676881e5013200f4bc88ec31da2079413d8099007a17041f3885f115e154c44f81351da2079413d809901861cfc01e85c107ce217c4578553056e3b042b6856b0a4607b470d844f08c238740d983bb04d63b920d9c75f0eb615b43aa869111ca23c470f93111a55030e01e85c107ce217c4578553113e15b406181350a46388209ac56f0ad6143c77f40c38b820adc760409981323af416b827b03ca04d476883ef018639e4745873d0aa622cc45788b10ff6237447b8a411e8a14848088e7b12c639fa061ced103ca09ec16b8ebd026a02641f781b308f610e423e80c30fe21e7451a8ee70ae215bcaa18e5e887309ec0f28ed10ade1cf42a988b3115e1fec46e80c31e8a3a4425c8fb483673a7c7788e850aa606cc06143ef88f615bc2b5853d08a2133c23e8e8526fe030c77987f9114241441f7409985ae09ec0f28ed101323bb4bca888f0ff63a140618e9e81333af416b827b03ca04d4768856f0ad628d426184c7013210e4aee8e12887328d4288850c813315bc9bf80991df610e472d4511a95e1d940ce450d826a15bc6e244c79c2228d4aee44c390de21ac3fd888b115e5e542a9847d01863a1a25cce0f0916386225ac4991c110b5e13d8ed103ca04d416b8ebc893315b42b7856b1c26122c70d42d78ae2577c43a888b2f2a227c43c87fb0b8215bc2b582d7093209bc0619261104a3a24369850c89333a842678dc285af15c4aef8875115e586213dced12f52079409a8ed104f6128416b83ef098215c4740981508a239e4be18e8504de5eb44648fb287df15c476c84511d463a2477788c9018509ee1f7827b007a12f4bc88ef687df128404c83ef09823bda21cd5111dc50fbe04c8e8683cb015c781805703ca398a1b8c56f0ad61c344d5953283cb015c1b881e51dd60f5e2b8856f0ad65e3a1b8c0571da2130474741e580ae079476f8a351dea398c02b81e51dbe04d403b80571da215c42b6856f0ad60dc42db85d11e123aa438682290a1a226444f886511a610e42c7860686e3015c2b7856b07ae3bf4747850f113a22b41b88f07099e0fca1ebc0572f163a3a0f2c057007a3c0c76884bd0ade15ac78c9606826b015c1eb825d026a126476f803d03ca3bac78180571da212f4b0388590f3a0fba24cc0571da210842138eeb1e123c0c731870d032e3aa209ac3d704ba3b442b8856f0ad604d421084271d8e12e421e84990e1a143444c889d0f3a219445695332bbe154c25a44998ae215bc7748e6100a21014437886b10d21fec45788732bbe154c24c443d8ae215bc261886b098e10f477444c78ade15ac38695330a1a5e1c77144c38ade15ac445889f2f2a14343868efa8973129c25c8ee31cb63bec38681971d4112e62b884b90a22130c26395df10e62272288c5711cae398472f953308a221a47c38e58898f12e42e085710ade15ac26188250da21442261c5710ade12643f8879d2a8612d677084511dcd126624c8f0508e23a9224cc4511de611c474f41359da215c42b78499084a04d476c8e551da60144202886b113e127c2608e80893f15bc2b5850e826b12642128ed10b8215b42b5803d026a4b34bd1885f115e127c7728ee1097a07b42a9845b1dce148c70d449f807a4b3442e88db10b21e7476885c12f4604d41eb825d0ae215bc2028403030e00242c78e591cba16c490784bd02ae397c0f6845b3061126676885c107ae09742b8856d0ade15ac24c8edd007a04d40f292cd2f463ba442c885d1de61e7446d84030b1e483c78297bb0a4607b422d8e1a89333b4475e803d03ca4b341dd979d10b10f5e1eb80571da212647818edf0842109c7758f091cc6)))) (q (q (ReplayFast.packedGroup 6 0x113c08e4161813206741bd802f06b615c42b782091b863a0c0d0844f1ba502661ad811d08c2118c04c411d86f6005c1ef85711bee07b426c4099833a0d6c0178473089e53a40ce809906b6523c08e856f1c2238540e58161174d06761bd802f06b615c42b7845b1bee07b41fa8df881330dec017835b002e015c2b8837107ca18d41f784391e0a0264773844f082e1b6c0ce8dd088730d6c02b802f0c6a0fbc9c8837b1cda15b42b78163174a2ea40d08ba687cb0dec7368017007a15b42b58f071e1210f4bea827a86e30dec01780170ada15ac2f18f071e0610f41b8437b802e0dec1f28415898a3bfa1f2c37b1d11082600b85bd1cda00f410483e486f70f8c00b402f802e00bc763837b07c712fc25b8e8a86f739b41bd969d10ca216400b803d07c50dee763802f002e39b42b6856b1de23a141bd816306e31554457885f10ad00be763835b005e156429e80171cda0dc4b4e886510b255b420a84bf1cf91056736801706b600f402b86c90ebe1d6c2b8826b1bee383c81f84611c150dc61ad802f0ab215c41bd82519bee116c6e1402f805e0d6c2b8856d1c0e37ec22d82c2805f0d6c7368017007a15b41b8837b04a209740178ba886f7005c21d8e8486e3055c250856686b75ee42b8856b1bfa15bc709843f06b614f41b880570d921d6c3aa8439082a115422f93e1249235fc6ad8e2706f61d24487883d142e0a9c696445f89a2149427a83d50ef510561ad837100ae10542688568887315ac2b88dfd06b6148c21c444180522b7221fc56b06e22eaa1adc3711cda15ac5d58e7d02c63b220b0ce6d0ebe058c0b08ee706b6204221ece6d1d1e058c78343718ada15ac1b897d71c350dc62b6856b1c36015c1b8855d13ce563a1b8d7bf06e25e7c2b5856d0ade38fc02b856109a257721b8d7d108ba14f40ab80171cda015c364875f0eb615bc2b5843d1c26388c713840d06e23bd481f85bd2f450dc67368017007a15c42b785c3259a1934bd188590b620dc4770443d8aba5f4422e853d02ae39b400b803d0ae215bc2b5844f0a4610f42e192cd2582216412e879d0b6200242028e832d223b8a21ec01707be015c364875f0eb61d542b58e8f1dd65f2404c8e3b0d1638f221dc4bf1ddd10e62278415abba5eda1fac5710ada0fd42278dfb034306743b281a087eb13ec5a384fc87df174c34f865a86e30024bc6435b9cda005c01e843e83431d8c4e540179cda005c74081a106e20d6c1f783f508be117420a8ed902ae00e42b6856b1c36388c2ae8e27055a382476f84a90c9a3b5c12885231da9105600b837103420fd420683ef1cda0d6c740856b1db657bc76c84fd097612d21fad7d107df39b400b81a106e20d6c2b8856d08b6072c6fd435b9d0215c42b683ef08b62e8c6fd81631db615646fb810506b50fbe2b8856d0ad60fbc71b8bb502c63b6c2b48ed909165e2c76b43ef80ae1b243ad856d031a06643aa856b08be10347698b2d1c362eac0b181611db615a471384a109161d240d3924286e30684bdb85710ade116c6fc41cb8ab605240e5817e8343005c7408e6d03420dc476d816317250dc60d080172f7e0b0c6e18e811726041468c42c38ada15646e341a18ad604d604e8dc8802f015c2b8856d0ade15ac2eb8135002e14f41b883ef058637b46ea8de7150a57cc0a4843b0cf605fc20a81a0858714f4af7805708420b0a1f7c1352bde15c42b6856f039605fc0a483ef0842116c9c894e71c650fbe02b85d70ada15bc6f283f312e240ec9404371826a14f4af780570ada15bc51a8371039605fc958814908b637944b884fc86e304d451a853d2bde015c161c5d72f6e5eac27e4017826a015c2eb8ec909aa46b4bfd84210026005c161837106fa5edc22d855b08810df6a27850286e3015c2b8856d0ade1b7ca2786b70a06411c81683708587277402b4251ad3a48dca96413580ae39b41618421084e04d425084d304a2393c72b8e5b2f0a0b5a128c251034e3b94151d78b1dc5069e0c383d710d6069c77b425180ae175c2b6856f1d063a34743905d0d4a1b8209ace6d0586109c2108f0d04a2393c7418e8d026a39e2128ce6d1ca6108402b85d70ad6094474e8ea303b25464750425188420a8c43782508547015cbfc80150022109c210856b0f760a8c7748f0107ae076402884bb1df617cc32e8f052e9e2a8429282171d560f5451189d685471fec3dd822908e23ecc12e82a32afa3baa151c05705462ac21bcc4bb07ad0dc622d8e328587015c2eb856d0ade46b41f983f712e2128400a801706e20de47278e871d120df473f86bb1e5e0b0ca6c92491bc90df62b8856d01ea573caaa88891d0621cc51a969d1d090de60b18eff2f163be21b8c057235a175c2b8856d0ade15ac5ca8b9d17322e6c2888415146a27621adc5711a490b5ea9981871cc10ade2c597d3113109ee2de83e683b716f4aea95d2836716f478c83e6826b08a49429532813308249b64057813239b40d980571da215c40228877056e12841fa83f9084216dcbd497ad2f8604d413d870d09823a3c7438e791d0625bc0ed803504525a142ef80511d0a1b341ad42b7836621dc0228ed1056e0fd4210813506f20b5c73083711cad0de674683711d050b5e1eb8ee91d3a5e6cbd78432826b15c47448f011cba3a8c09a8ee4856f3b1c0d982b7099e0b5c02b8ed106e2) (ReplayFast.packedGroup 6 0x1ea403494e32a720c6c8e093051e9e017c0918b87148a45dc3718a608247016c210845d08ce04bc0f6953900d21094a71805900be02c413b87a923824c147a7825d09f2560c1ce852d275a1384837405f8aca15a427c93f52232107a02cc42100b604bc034842503da56fc058846708ba0a0409382170466284c99680592382290c123864f057e0ac402f81230509049e97b805b03da02c4210812f00d20a04a9a84252de254e4233845d024e3d3c509932d1f224c14b2a864f02464f6c270835d2291049e02d81ed016210840978069050208e4a9c846708ba0b5c2d1841f024e091c54441278b3616a42d19305024e253a16bc08b084a1084233812f03da016c03480b1304a02b416b82812a6a5bc4a71825d2b7e54e422e86e10b2e107c18a92fd09ee12740918538862b12840cf93db09c2159449842d780b601a418d863b0bb215a4b088fc72fba291215bc08b1b5907b6210842501165aa4477828c811f335c0f68b20800b185434e821727c6001404784a1056e454c8488f21258e0974ba394bb143e0bf4791817b2db10ade00288771fc21a748bd86990d42023c25086150c1e016c0078687042e406c84894bb14ee286431382b7224d023e00286e3123d00169f186150c32023c16b800506230714095812113c90016002808f146a1a6435086190c2a4f8c16b860f00b6003c1f983f723f204bc97b8985002a0ad418d88a50ae613840c483c2800b4f14097869d0c3218549f1808f05ae183c02d800f062221dca1e87730eca11bc00284588623186430a93e3011e279416bc05b08c202740e883f326ca0c42047c2d703a24d9416b809d08c24f8c30c805b011e0c464cf8d8f1b9e2c646e28b931b8e370405f84ee85af18644f281210256071416b860f0c2a016c0078a592b0630ea16bd3e30c321a7410b8de9024204ac0e2812f045e1b8c16b91ed04ba2ae42d242d787420db449f41e79eea1c0486e411da7c60492002c33703ce005415a801325ee28d416b80050b52190408e870305061cc49af84fd073211444a64005879200141af42d78ef61cbc4f542cdaab61c6a161d18904c6445a0a0c1410f7a54b215dc97512690ade45a85b4854712f4a59408981122722011c0230576096a135c829042108d6ab7909684131f2c94a41ed817a02920f2cbcd192a327463e87c71931076e896909705a64082001c0030f4d032e00180ca8367000c45341b180064c820d3c0032445067600194f88337000c3f3419980061fa20c6c0030335061e00187b082c3000c46641498006231a08ec337024224a438185f50465043e02183112111010e021803f2025042e3608235059a3fd2061c189060a0b8204cc05d0425021e08f86c280af00a4579404995a2064423b4041808237cc5ce85511bb9010684f84651bc500be0a493b70a761574ad04017894a4512002c5cf0d6a16d2001cec7010e00147538057000617ac2e780051cfa005c25f80410ade15ac72884252b321884017850f042e0124ab288a2800b39f400b84bf0009021e73e8017097e01042b7856b036500be0018e7d002e12fc0208ea9063a09ac74f400380063afa00bce7d0006005c02b802f1da60114bfc84d3054500be75e801700ae175c2109234800b15bc2b58f190e55000e2b78005005e021c0018e5b1df6182c1148ea08007015c35c80870216030c29e9587021e026408e80031e05043e08580c3005e021c74685bd02c1030e04383bb005e0b5c3ce8859018616f41f383e3082a3a22061c02f0185042e04383bb005e0b5c3ce885900ae128426883e70b7a030e7808e8d1cc20de47824099810e15c42b7856b097e143c15b810a805f02648f9802f1d9d02660178ecf0f5620aa017c5fb005e030c25080991db20f5c72a4099894200142e1809907c221643ce810f0932116c0f640c3810e06640028003030e396c72e818d096e030a0c3c5c32ad6061a0ccc5fb0131063600b8e5b1cbe25bc72c4161802e25bc0f2411d802e3bfc4b78eee8133005c048875f0ae206340cc87550ad637246e0846108c6372c58c87cf0d21000e2b8856f0b8610c40018865080a216485e40879d7a00be02b85d7000a005c8fb84a109a6067477b4005802e015c23d802f000a54a477f8e89095e069c72e4005805e001476c402f800a021c25084a9005d021e2b7856b010e226c44340878ae215b42b784850906002c2c8840b10d6227c24f402f802e015ca008e80800b15c42b6856f0362129401784850906001404c402f8ae215bc443888b10ce217c20184050b16516a00bc01702c20474017808703633a2425995d3110e219c0c38e5c810f00bc0b0811d1cda005c01e85710ada15bc2528087090a120c04cc00b0b1a0c542024087802e058408e802f094a39b401e85710ade221c445886710be1654201402f82c2047402b802f01320d6c2c38087002e3a1c77b84bf033b0f5c72d4161805e02641ad85870b0a005c1ef844f0a5614a40d285ef147e1bfa08ec057005e02641ad8587010e39b400b803d1d063b9408e8ee3097e076c77440878a46021c0d8411d802e3a0c25f835b00ae173c08e845b2f1607b4771411d86b602642b6811d0586376a08ec35b013200bc02b856f0ab2148c540837d1bb1026604c819d2f79026604c8e8906f600bc00b81611d1a178c74785c3023a042c741411d805e)) (q (ReplayFast.packedGroup 6 0x13f20e5c3b3066506d688e8a70835b036c64e4185a70606b4a3840cd88fe0d12034c0cd00d1050e1c1809704e903460e2975b1259033e56c847480c73f0441c4011825e175406682ad07ee004491a802100c60ab411980cf0d0e1a5c34f8461090e01846e68dcf1a320b9c369900112a1033e014823308e65394a29866120be4e0c60783ae80c703341568063190103360688021019a0aac0c2812f0d3e1a5c34384210baa18dc24380cf12a23d3c0da40d180420334155805b01a2061409786870ed2175432280b10f9201148fb82fb1ec6033c0a18f4f130a06d41e64185819a0aac1e380210466033e06682ab00b6034434f92f9143a3d8c3198631061a1c0c06782fb14521b1a067c0cd084224f4155869f0d2e121c2ea863700b6034401081891a620f6462f40cd8baa48d41fb8011030a25c406787650ece1a7c82f86b308f203340e5841c819f061401480cf090d061623685d507ee00541f986970d3e018c6c78dc9025e0c6c8f78d190a7a062417382bb227905960b283de819705940c280ca87bf061407a43d78df62cba1e6cae7186230dc2748c2f03821c8c26b42df85124efa0eac1d51ee90b2e84c918922b63fa44a086a6826f04dc16f82cb21310f260148740878f001411b43c38c1a32821ddc1bf06f90e6633c8677267d0e3e25097f90a5d0e2e82a80132bf62b3a1bec7852f9a13b21bac725054e0dd41a3437b8cfe590a1bcc2d31e390dc6aec937086b7030c51e4277898209da1a6c4532a810c7633e9338856f012c026819a84bf047cb144257849225245c6425580b210a20d0c559034108662d0859904310086010812e8397592427f40a78042109c1a6402184be109c2e883f700260fcc43b85fb04325de42d085a30bce0adc25586e1005211e4239825506ce029c12b83cd1b5e072c0c48ad716ca2d6c5b781bf0041072e15b84270ba221dc12f82190b42168c2f3977909561b8401483f70026095412b8daf079a0d9c2fd8189160206e41ad40a7843216840e5874f088a06a4053425790ee109c2e883f307ee005410c85a30bce17a415b825f0b425de425586e1005211e412a801304ae0c74905818918bd0c7618e967f0782297a12ac2b7084e174443b825f0432168c370802908f20a1c12a92db06da453417380fa856f15cc15b435f850e253215bc42704be21dc15b828706aa0d7a15bc5d1084e086435088fb07ee00541c780050ba208642f49779056d0d7e1738c5c86b734bc685802119750d362e8934c84d709ac7a7431d8ef60d3c49a40c9819255da16fc2df12c90ab6233846905590aae01482ac84331884002861a815b011405880ad138e60920b1c2890eed00363e192ed02c60032105d48324921f84b7f82190556082a18ac38714110bbe2e2826f0dc9050601c816302810b762b296f11f99002ea8487f900160f1a103c2073069027e1d089f3013e016c9818662813f198404f40d58b9a0352142ccab069a288211dc2e72a3e042a0ccd451033103d618a8ba701ea2eac11d8b85175e0d7c5d8423b8116032a07ac285019703d459f82dd062a2e9c5d78bad20c608ec2848b93175600a456d8bb101962e14549845b174508ee5d780f5167e418c5d682dd062a2e9c3778deb120e241445f88e900522b6c1b88bab1726116c81e8ba281eb0c745c28baf062a2e9c37780f5175609242848b69153a2ec207ac28505ba0c745c28baf0f1600a456d81bf077a2144474884d11e2213c4808833105a085c18a8ba70dde2eb45c9971b16e6534407a850717622da445286d31ae60aa42ff823b08b60d6a11dc04f0a8a0bbc4dc859e81eb0c545d382dd175e1e2c0148adb037e0ef4427883328de53444808bad1726214447488531102225c37795cd0e3613cc11d86ad0b7603d422d8ba306b602fc9cc868f014a18ac03b803106310b7616e8b85175e0c7459f832d16d10c565c987e506290d6e56d8bad0f1e28445d1431d863a2ebc9f18339039e4a945d386ef175a1e1c1bc802915b60704284835b16a62ec45b494e127960ae41c887650ece2dcc5bc94630e4a000c5ae435ba7c60d6c5d84379a7c62ebc19c81cf254a2e9c5d6802915b622fc1b883cb17550dc6284929486bf13ac5b4435d8f020d7448087470e2e245c3ae8b5486bb1e0447389152fb5032e5d786871726116c5d1866916d24fec59f9063065a40f447388e906ba24041b386c52896032c5b9435d8f2e2ebc5c9845b265614f45d1866916d21b4c1ae8b5311da239444088f12b7a4e6497f83fb08561c943918b7917520e442ac97cb09364f821aed5c507164b5ca5c435b975a193412e8a1a863b4fec5d542dd85ba2eba18acbaf170a0b7418a878b00522b6c0df83bd10a622fc51c8bab02420d6c2858ba500a60c745d684e126950d6e51c85af17550c762338bab024204bc09592f70636073c5c291ef1d5a119c090853d282e138218acbaf0f1600a456d81bf077a214c44088bf14722eac1fd840d17465b1422487530a1610ac29e8ba525ee25ac27042dd86562da216bc8a52bad0a162338b92847b08f45168e170a0a389213bc5bb05b907b62ef85788213088c08440c18e1a00fc17486ed2aa61fdc2c888e10181078e2128622824f0014119412383c63d3a02cc08b00b1017e49090130976454a02cc42508421174233812f03da016c058805904ee) (q (ReplayFast.packedGroup 6 0x31f2011c02321410a6e84b9189230a030481040ad805202b213ec7f10c5a0bb20a8c72f02a109e601497b484c344141d04253800a095210cc0bd156d010e02181f2801f00a400741c9831a207413041c78de2084209ec279039215cc2e782192d82094c37184d526e24e2409e8339066e085c014831b0d9217ec1b3853d038e3fcc1eb939d037e38946b1821084f315cc2e782192d82094c37192f709aa128409e83390ede0d841b5892501520ac20e4c5730b9e0864b6082530dc64f1426a84a12b0604f419c85e70ece096c5188029001e116c04e833303920a6c4c3836a8433094c10c858513bd096e2b9837084a715cc1b886e326e21ae421384d884a3443c7fa423d8ae64da210cc57326d2277c19c879884231cb4ae595c883f731fc64141c785fa28da0bcc66902f106a605f80b58cd202d49da41919e4a0b4c7c2417f8cd605e63c38690828303c40a04177805256fa0b5d26b03e505a60e0833e82971d443ac8690825709744a98189214901a6034829e813f3fd4114901e80d3027c156806900520aac23c4069813e00a403440e7806a304206bc9550ac502e609580b901ce465c06b83952a0e1b8c8a740d79afa383c693812f01ae3834bf383371aad039e4d1812f063604ac6cf80e7037e349c07a837f076a213c41988531102052c06b812f066e355c073831b0172370c152927d28de381497e95dd13360fec2068e0b2b7a37da0a5cd270dc62752095cbbf01ad0396a2c8922817300a40958e0b192a052c07a816b27de035c59480b1106202e46cf83391fa902e670481bd0f1a035c10b8a8d151e586c1c18ad101ca214c0c880b90176489caa587e302d20404693416b82564fbc06b83e30cc205ac6cf86e32a0e0ce48d5416b829603d40958e0b07c64fbc6e188350cd2116c6fb414b813a052c6cf93ef1c1216bcb54823c829704ac9f780d706720f8c89d412ba7de325406b812b27c6367c02d8b291b86119c22e8e0f1f3e37dc3c283850a7a02fc9e98091204904ae02d8b2927de32546e180f5106206e40958d9f1fe20ed442987cd01c202fc22e8df682574f8c06b40fd83ea2892073c0291651035e6e180d708ce38240458d9f01ce47bc07e85ae81af00a409580d71b3d04ae0148b290256382c82d80e715260942095ce0d1c161e1c6158e0900522ca40e0812b1b3e039c8f7814d07c22144474900b0d1904ae01480d781ae383a07ec23d2d52018a06bcb291856382c70680d719b620541b180bd1aae238c956826103ea073c19a857c81af416c7068e0b01ae0f2c96d831b066a0d9ca838d2706ba355cbf383e3281235f206bd05b1652382c704847501ae51c40e7812b047a469c1e6829d024223440a585f126be03f2095ce0d2a0e1c52051c46f013e068c3c9936303a2022c09596fd024e320204fc69d013e05dc051808b183642fc536409f8d3e028c04f83670cb2195c0bb808b0052003c0bc867708c20e744c98733069e159427091291f8a424c80e82d302d505e6051808b190211ba04fc1770116027a0bbc0a301ab022c14640a3a5ee028c0bb809d0d36022c18d94270a7a0b9c4bb40a382ee02742378697066e028c13e80d4814705dc04e846f0d2e1a6c0e2833701160c6c051935d01ab035409340a3813a11bc34b869f038a00141cd80a30cae09e40c493830eee05e40bf853d12ed05e60d491fe82ef1a7c34a8697000a0cdc10b808b0d0e00a400790bf0d02216c93e82b5116a005400e977f265e05dc35f8a992b7e176c0bc834f06a2049a0bcd077229607ec89f41778742453c7b990110c4a421a02fc92100be4552005c5c500165cea051c0a310b5039e615832f1c1903266cc8387173d028e15f834513e90216042869d08ce0322042c0e7000a253c040869d050e0c24002857704320204c128281010a02743c9805b0d321decadf83590589021618480a304b61a8434c81c70109039e002857726e21de2064c60d01020a1c051800500b615cc43b863b015215a4031953904223dc4a3640a38cf23d949af80e708de020433c8f650146039c10c869d050e0a0443b80c9048e0014a3885692ef20b1c48940c9848e137c26e953108de035c90e817716820322073c6a10d3a028c33c8f6501020c6c02d800f0c26117421384f90502092c12383c302f2022c45a86bd265e29441b780e6814719e435089de81031a740518081190d028e21382530d3a02042b9863b0146119c2b44253a85a4d7c08f8005067502061aa8d6f04ba020494486791eca016c18940819ade0d5412e86730c7e094c040800500b61a843bd82fb0cd9094e6b7863f0ce60d5412e805b0d421dec84d83aa810309741aa8d6f0102016c1f9825301610fce9e29230853f004414f4017a28e005c89f426d986a09b45f542218b8a08821f7c44714023da21f2d119168908ae115822306050f8eb378c94833304e40cc43e1865e18044fd83bd0eba5f1a14ec59b0b52168c84e829c87bf0c6c2734123842e048a1ecc09d1b490f468bd974308ad0f3623a970108f10ebe28494b11e2a14021cbc029001e1d820bec10b027a0b9a06cc3970153071409580d9015205f21ccd1cf20e504fe20d8593027d028e0518c9e86c71e1c65e41dd83ba0d8a1a2c05b07310cce31e85b4861b0974308415582aa205a16cc4f1046d099e1e8895c8137099c04d42bb85b2) (ReplayFast.packedGroup 6 0x48c2bf945d05e20c2c3d683830ac600fc1df82d303e61fc44108f3b03c105660348f3501ea057c7bd8f7f1e3a200401f815882bf01a479a8229006a086c0ea815f2042056480e415f9e6a07c40ac91111f8a3dc48b4815f230507c68c491151fa245b4874815f85be51120acc1f30fe221940ac873d0a92445ca97916e82b307cc3fa88db2a762104886405580d2425c8498f3920f23fd4846907d03be00cc1e980f50172057c0ac81f12132170439e80550caa146446c921f10ca03b42d982411f62111caa88671103a21141ca81ff068d07c6019907903be424409e84d31e9e42542bf908f211603c4271826682a301a402f810f02a207c484b909120f2422431680f5017249641f884df0a9e04f41fe83da83e3017c0f88493027a0c2626f80b883e3017c0f891d52e863d7409e80c327d907c615b8f1d1eba0c2416988011ede04f40f842b784523d740ea813d1e9e51742fc41d581621a4c079818882a3017c8aa90931ef63f147b886af027a4fb41ad8f5c81d31c9c12e809101d2017c481805f04a203d4615877103aa06e40ac84df09b204f44c78be702a20f0c84482b70fb90f0e09e898f1e421c047fb80ff21b9054675d8f211d2503a6393825d062201a413c82ff008a01fc1c7815101ea30ac07484d30a6a30bc2a48c3681d303a484b8f3921323fd483e85c10e7a00cc1e1921881d33cd41e688011f023dfc7ad8f1d0e7a00fc07443cd9e6a00d40f787f10fea236c1e190212046251480443c38ee206e44d889b500fa01c4048815901da06cc5ef93832bf64e143a1876726550546022838f0e4e09740bb83dd00d2407484991811ef6171450c912913f21c04872400f801e0542014c02907fd0bfe01482fe877b003c1ef40cf8052033a1d5c02907990e56014853284af00a412b4389801e4772043c00f010d0e16014876a870700a4342437d8052281a1b8c00f0ee90dbe014895885f700a417d40af805202ba1b5c02913fd0d86014963086b3003c5c04351805225221a7c00f091d0c46014978885df00a484d42ed80522c12163c02915ed0b160148ae8856300a4575429180522bd2145c029161d09d60148b0884e700a4588426b80522c32131c02915f1089e0148b26841700a459741a380522bc20cac029160105ae0148ad6829f00a4599414780522c2a09ac0291669049e0148b30823b446449640e984c605ac2d640e7874a0ac2070d4bd0a71005e00b90d8819316fc1138a2a816f016c6e540b1855e200417492aa811f0ad4b78826a811b24bcc25923508de136c2cb849715b101060458d8f00522c6405880410766023c85f831b005237346e78d190da602dc0e8879300b62f6c105808c816f06fc3c9932b133e14f41be8dc6808301046e440b1808204d2047c041011e11846e4408f823e35c4237404194d2373c18a857b0766016c39480c923de16bc284804112fa51845cc408d9b9e373458c8dc51b86141c38c405b95520ecc15a808d03621e4c09282b5011a06c43c98aa90766473402d8df51be616bcb54851a80b7373415a808d03621e4c3b1877d15520ecc8e6805b011e06fc1de884f106602c405b81952462290c0fa94c31a9902c655482b5011a06c43be83b3239a1e4c00280a5012236e40588311056a02340d8879315520ecc8e68c8d0b5e0a1c1ca8a6e81630c44a5d408f96422bfc36984eb05da1fb40a78b1c811b023404e8aa90766473458b8311011b0ad4046808f01620a0c1b3811d08c2016c55483b3239a0bbc42592ad0472037e4ab8cd281632aa41d983a0811f016c058809100b62aa41d991cd011a0d9c17788530f9a001404782ff071206fc07082c50eee19dc56c408f80b654e412e8005042e1a1c09383c7011e043c16385db2d5d023e02d95392b7e128415a800515520ecc8e68127078e0cdcb6d82150346168cbf4804112ee578c0c4408d811e00148a5808d210e097410b868720221efc3bb9140811f0ad4046828701222aa41d991cd00b6037c85f814707660274a138791233a023a06fcaa9076635aa046caa901d20ad41488d6f00b62aa41d991cd05de21344098291000a452c0468091047209d413985b9163208e402d8aa907664734177884b255a214c3e680052296024410b8687037e334c05e80df01ce0a2a177ca4d076a06fc5914291811a0244554805b15da323c628878b27a903a61d99758811b2aa41d997591552016c15a808d01d22bb40df83b3239a323cae4884b255a314405e8005042e1a1c8a590870b7e3f5c2d387f30f42181448e85dd0521023655483b3000a085c343808d13e6452c84385bf1fae0d3c9d394570d0e29da046c15715520eccbac908715520eccbac808d042e3f5c1a782ef22850d3e15a914c868b0ad4a71433f828e1d3a0aec03102b90cce25480b8865f172c8e1853e819336640648df086270ad4b11430989b2128c05c40ed809a03b43cd4301899e549217ac5d724d90bb65918aff16422c9458d83810386142c2a596a4836300149b140c9819228245cf4161817a05840d8881f05ea248a163c98f12c2181446a88d710c21fec1f38fa921110b1605e80bf19a90ad6034812e84431724110424d86020a0c12695b8856304e40c640738052577c039925e855b12048084007a42a001a01ec03d20c90aae36894aa853f2d7c4c8411195aa0e04088429d937a))))) (q (q (q (ReplayFast.packedGroup 6 0x11b203dc177001600d403d95ff246a08cc2cd95e329da1a0203dc72704ba01a403f80d700f6425c8c28f7f0f6a459203dc00b066e01fc00580c100f603b411983dd018f446410a40c1801601fc119817707ba030407680c680f7002c393807f042e062403d40d7806a002c03f823306220cdc0b3407f80161c9c034813d0a6208bc10b825d01ad00d600582170e4e09740348035027a08bc03f853101af035c09e8ff52112426479c9069249e013c32440d7a3da027e79081e680ff008401a407b84ba47b413f8961147604aa038c29b22f500d600582170e4e0974188817707ba01a403d827905fe0114038807f0466031c01a912d2042425c8bd8a19053654a41c7403587ba05dc1888727001609e417f807100fe08cc0638045042e09740348035013e035c83c90951e724234848908303be00cc1e980ef24c6552c84c80512a525004269908b071e424c84783ef1275035e3d1967a813f085c04f87f90f723ce42f980510219027e393825d05fe01c410b80450842045c04f80d71edd045e01f87f90f7204cc08b957d22c504ce01f82fd224e07ac8af4117807e1fe43dc804504ee55f48b3912501af54a41c78a18806b3fd406b8f1d0ff200d43dc84212afa405206bc72704ba3fd480f8fb31e3901fe10b825d00d20a2403f80d71fea3c74804901f04fa3eca06bc0d720f23ce4b058033101e1ee4abe810d8842422a06bc7a3007e07bc3f887f9243e1ee4b058f5b2afa200a03fd1152042425c8b687a3007e592a03dc00b042e0c44034807b05124e0c11980d701da45640ed807e81db0a2418893830e4e002c11980d7021e085c12e80ed021a41e47fa90831012423494885990b521b844cc410d86221c9c12e800b042e55bc076c98f021e42248848f7503de18b43f8921f048200242cf40d78e4e043c005821704ba0c440bb80c12bc603fca2e85a9265e4a4482b8f2120f2202484640c7822e21fa060c2170e4e09740bb806922b2425c790840928ba08ca03fd021049e12fc8bd407b982e002a03cc23522b101560459658808701a422e846700fe10a2005c72704ba05dc0218079001601ec02a80690f46043c0f787f910c2030406b842928ba2cf43d68be5020a1cac7fb405580861c9c12e806900f2002c3d1807b021e07bc3fc886100aa0c440bb83dd01da19b44e085f7260a352cb2a80c7018215fc12a84d12e9e149c1d583d50b0e20fa076c25d01af01a43d181e701ae03a678e900512ce407a06bcf21097e3de438090e2818309fc8f689610e563dd4809827722b501ee021807b0842306a04fcf811efa03047bc407f85fe01fc13c82dd0e8501ee0058055008a5fec03c80430e4e097403d8be510021a4c3da90c680f70bfc03f827900160154034807b08ce0b7203dc2ff00fe01f413c805500f60df40db856480f70bfc02a80452ff6010c39381770b0e24bc640839108260c1c15f400b8042010c393825d00f201a409e8f35021e07bc3fc886100f647b43958f75027a09740348f35021e07bc3fc886123da1cac5e0800b22b101ee0348f1d20421394809407980860f747fa8079027a4264010908900f641a407986d7210501ee8448f39009e04f484c8649249d01e63938f391fea00cc188907900860154048909500f20114bfd909121320424931931d20d2420c95a908a80f33ce48448079097e424203cd08900d2425c84a85b90c5a3a4c29e825d06ce249c84888630f76216490f86cb0be601b4004804b009a06e40cc824280870154393825d062205dc1ee80690086425c79c90791fea00cc03c9099027a54a44c78f4f212a424484489f92b6212fc841885910ba03bc90f888511b64cd43d2807b211a603c2bf90ec80f71004959922d0c02124203cc0431fea0c440bb83dd00f23d3c03d82ff21121b5c4fc908280f742547a7807d02460bc418290832452424203cc72700d2010c84b85c10d923ce47fa8033062241e4316805504ba0f7404f906900f601c4041908d00f2423c06b80f10d5657fc2118319211501e61e98f3920d2013c7fa80330c5a077c393825d01220c04844810d00f101ee39380431e720f7412e8055062241e47fa809f20d2013c364803300d2425c31681df02ee024417f9089021a0f3c06b80e9211a01ec03cc3e901ea2164076879b212204040fe81b900f206cc40440e9aa6216a47c694210c76464a06bd089079e1b2479c810d20d201a484b85c10c5a077c7fa825d211e1aac06b880f0fd607e4485908d040e137466d40d7a1123ce4019957e813f17ec03490970c5a14f418d81f5277e03cc9f6822d0512420c178880712aa21244138823111a202c4858241047e42349e380711f7e1224291908e80870154393825d062205dc1ee80e900860bfc0a880d71e3a4aac099809e82a3250409982ae81af01f412e88f50fe2208406b830102665d0c1d690e104363dda099c045277e4fb483591d081af3d3c09182f1060a035a021c3dd02ee1c9c12e805501d2010a086d2ab026613241574043a3da010c7ba88011eb9010e8f6815100d23cd411481d500861fe4976810f056e124c099810d01e603bc89141519e3a0adc80940e9827a54a48ea8f4f092651742b180e9097e12b2074c2b706f23d7202ac72704ba0c440bb83dd06ce01a4074815104f20bfc022807100fa0e3c02a8159027a50042698f4f0f46) (ReplayFast.packedGroup 6 0xe8419f839a81671dfc30080b30eba1d6428a871680df2f344dd8c2f072201ba059c77f0d22239c472890111e202ca080ce2b1c5a380c61b8d610f0e180481e86f1158103365f381951a4a34c43348787207a06a447388ed0c5620144198901110256f40668cf702021bac377943d1ab104066b98d60819b1e1c1d386f1034e1c5c39b86a90caa236446f81dd0ff65cb411682d524c10316026804f298502d67bf90970cba43a200acd2f032a0ce419a8be719ee28bc40a81851975004e2cb85a10b460fe4009801525ee110cb5040659b1e03146d08da900ca02e4803850721a901960608c0d00ea119c6d38da90c0203146d086ef131236ac4df80650ab2116c6ce80bf0cd202d481e842b11c64eb40ce8d6c80cb01d422d8dab1b461c8c03a809d152e030460684671b4e36a4300898901ea270c0628da114ce26fc6ce80bf031619a405a820d00ca10b421788ed11ca212444088f12e4a113436780cc8183363c060846700e9030603a857b01820f6407a40c19b1e03046d480c51b4202e46d5855102ae1dfc03a971b1a92354c0bd81768183270c0ab8da71b5236ac3bf80c51b421bbc10b807514d626fc68588a519d65c6c6a48d53074e0464bf38d6d022e368c54b813b0e465c344f081050e960404081809306ba245448c891b0bfa20cc0c680c10402530a08bc5590c8634349d6845b245504163bf87230a921d2448a890f12020524344871681af1e4c0a840c5947201d60978075051a03d46de8da51b5230344df81c1018a3684c148f830bf64752062c075018a253c06b8d0b1b4a51840b440d780ea36f46858da51b5226fc0e080b930561b5408b95631176368444896a9226e03d4866854d020a132a03acda900ea03146d28d8f305660a40908d0b26be03d406b81699b5633aca3d8da280eb045c0628005137e36940e08075199a36a41a28dab048a05a203acd8f018a085c22e8d9d137e36940e08a6714d622ec45b88bd10664ab443d86651e3e4e049f29301288e01d402785e50062552c03587b3025e1e743fe831b2a1e080c6d48d0b0dde0aa2062cda9025e061c6d289bf1b4e1e340e080c50b0622ec480831b066e35246858ceb06e5061e0628da7137e36940e08c0d0c0236f40ba40c59b1e03146668da51b4e1e344df81c11b523fccc1581212d5203d43a1840d1366577490e80530b0211ec2158da30a3a22da0b4cd490572342a08bc9bf1b4a07045b38daa818b369c33589bf017a36943c681c114ce29ac0b49689022e16748cf97e5018a069445b41699b4e19ac4df80bd1b4a1e340e08a6714d6061c0cc89b30b0205a44658027116e50940d2d40b0b724ab441e809ba5b2248c2f0804f01350666b548ff2830f369c4df8da5043214f44d9902502e6060208ac1152a95026e3168075006201acaa587b30f6e487c3f7809b056616ca0bdc5070942401c6d580f52962241c47e88ff114a342c3718893105e23c439c81051f5e133410f94d082ef12848038da908ce26246d389bf08b636740bc88e711da24044408f970e2e56f46d086eb2cf105d646296890eba0d5a0b9c02f025d05be3ae890c82cf1e241d7415f856a0d920acc2b52fb9054e15a936282a30ad40d840d3856a5bc201cc2232acd003601c800c814f08a4506407f80fe029c250809d2d520a3410b802113161be2053c07f027a06249af828d04be001405389fc80ff01fc213813d01a606248f68d2681a7034c19b828c81a70a9409e85fb06360274b54815105ce34c438e80d3059a23f4484882f10aa2444ae492f5037e0bb20a8c09d056a0cec1178151000a1e640e2815306f600bc9ae80cf8506033c1264153856a09741cd802f21cd054609e8f81231243ac84c85c50e02182490482c31e8205f203fc07f0267022c02d828c82570ea417b82f90391031610480c481070d44124808304ad048e42389da822f145c94a410d81ea327404b820a81f30ad4327403ba1323fa48c493a700761a9c3fc915b0f7210848b3957d1f0103b606c80ac80df01bcbe540e18da6241c48c80b381664c4206bc121056a4fd4029842529c5035615f82c1003a3eb2067c9f5052e216a060c3a9017a061a050c1cf06724a92046c26102e64092041c1bf088101ee63295db189d00be041802f00f6017412a407b805e01063438041016e253a017c07b00fe020c02e807b02de05ec0ba8069011a136426f80a10852069406087431a3e103c20689e901f200bc9d6838906920e6c9c182cf13e20f447a7896d04d903069b283e4814301ec0bd84df0eae560c948408d80f605ec02e805f80be02e2041c07b00ba04f40bd8fc706110176010807b02f60ec403d809d00b901c680f893920350176038807b02ea01141b7970b015e08cc046842100f605d41b7836105de05bc02e817b00d2020c06797dd07165bc40a9821481070e14b774071811a01ec0b7817b00d2035406b80c101da108404180a1015e115c067807123021dbc07084e8814301ec022817501420d62076c07b02de05ec0ba8f4f00ba0ec47a78045015e0d841b7807d0616048a06bc07b013a0234210807b02f601141c7940123ee165c06a816f02ea01a43a180d7010701140ba808306b1035e90e89f11e9e01c41d883e281ab035403d408d808a01ec0b7817b02ea53b4060846d08de19dc04683588183027403d407f813a)) (q (ReplayFast.packedGroup 6 0x2c8b740458bc2013c1078606805b1c3c15a82e700ba00147f494b32046426401f9187000200b401d8dcb145e180422381ef0fe21e7443295df22de28d48b395e71f0100ee4a0803a8087030c0c482e706760f041424041860a035201bc00508d9006e0028d80801701dc21a4001825e002c8c29097000204f4204918922b23dfc810801b1fce493c43187db2cee0ba403380972f31006e097800b230a425c7bf90210002456409e9189144e086c874967704ba0ba4298917b0a7e1b5c0ab912d295a03ca005c0010faa45648108f7f092a218c3fd800b231210cc84b400b8bf63f4484b80010faa4564810849510c61fec0978f7f006655bc460825d03b61aec005801b28ba3e640ab832f22f5006e81080010faa456424a88630f7602d2005c001025e3dfc873800b24d243a200cd0e724d10006810909700020ba40ed82f52311000684b80191fa246148108f7f0066029c46091650ff24bb43dc801b231245ec2f980010976460421091ac8037425c7bf90210032461413b917a80330014810812f027a46241748f350ba23dfc36e8a3121d1002e02787d50fba4562002c03700160ad400c879500360d54002828d0741006e01b8005179a00140978037008200643ca894f023e4d7c1d0836d14d9006600d80410032010c2108467068a04bc00280370636002c045943d179a2a1c64c817b192e11ac284810c803701040218467068a034c3bd867702a604bc00280370636002c15a920b04725b7c00d808f01160c3a021c041068a034c3bd8677014604ba020c0210033001401b86870082006422e8467008a1dc45e68c35185230c405f878900860874045857500ca5aa456880f4808701140208005003210a4233812f06364c1402180f9073101160208005003210a42338345025e3d3c5328d4b0616010c406805e8087010400282b500160064214930501f2117460a812f1a960c2c532863b09a20594023834f0119010601b812f027a02041b38041008a022c0998042808b00dc00582b52976321a021c037190e0ad4002800b01ea270c097831b00ca0ed4426881320ee1a1c9058fff296608e460d81831b9a50ec0a1870b03d204fc0244041825e001409e82b5001618ec05c8fc70a7a022c23381e529760a8c7ff40378116001401b828d01e900de097831b00160ad41438367011601944e183b510964ab40ab82830472441401b814508ba060a01bc12f06360d9c03289c3076a212c9568157006e010406f846102490106097831b06ce01944e183b510964ab422e84670f5e03aa01bcce705e6373c22e8e02805302ec071400b825e00bc042812f000a022c15a828d00320954022800b00510066020812e802709743934005878e016c00c802f006e001410b846700b2004c0318727015a010c12e906e80270064017818108ce11740028233003200bc01b80d30ac205c4b54935f035e0954054801306d64e140684037825e006401b802f015a01d400c802f030101d601b84cf00ea157c02d8019005e01d4a1695290a7a0c6c0028345056a016427d82e700f20dac6b783c480f3006401780a900eb006401780ac806f016c129801980b6006422e8087000a03e406b82b500ea00dc9159385241606bc64c8c9f26be0c5407a4037800a021c07c8019046600dc15a807906aa0e84b548a6480f3001404380f901ae01d400c845d078e0c6c01b9077056a433c0a8877d042e1a1c6498843193201e464f80bf014a0c54057876d2119006622e803720ee021c33c8217056a1a1c12e80190506092c2218079015e42244db908c815f55bc7ec899722a100de0ac805b006e02bc2dc80870512085c343845d02ee02dc0b48f0e82ef3f6c845826f274e1fc43fa921f11b6583492f910b245645720b4c5b9042e0144ad288d50f7217cc7dd80b78bbe05a2057c037042e0ad43438f7f1fce459484b803113dd021e01b8217056a1a1c04380af1efe3f9c018815922ca27bc84b40af815e021c01b80b70bbe05dc0ac8fda82ef00dc2ef82170d0e05648ae899721150566210805a816f00dc2dc8087042e1a1c05b8605084223543dc815902d3085c2dc860511ae1fec46a87b9274e422c79c80510be63fd20accf0f1fb601442f98fba815f1a1c00280b708ba056415a80870d0e001451a80b708ba48ac141908104660f1c0578345006e05a42088337287a0d34379862f10fa0e8403e90870e8a4502043c0050d0e1ddc0434169a4560f1c18d80af000a0ad48408283150e05660ac900305b1045e64286d303f502be233805a80fb0e841b68f72806f045c12e805b08ba001415a8687230a02bc03e915704b200dc7be407d80b60f1c210807d02d102be31680ae82d30ad4002805b08ba3f948c282170d0e05dc915816882ef045c15a8282822f045c02d83c700b201f208bc11700b60f1c18d8177011605ee0328467193247bc29e902482ef0014189411781ea045c0028217056a1a1c8c28fe502d345ac3158a772129045e02d846708ba0f1c18d8005085648ac08b8c93193205a4a198c5301f20a720b4c88310aa4bd404580c0828b098c78f8226822f001454140af8c56444c915916a810f10a405b407d81220014017842900fa02a4056407d800a10a4002811706d602bc39382ef05f600bc022814500fa50b48a59385038a021c14c89af1249045e0028fe48207) (q (ReplayFast.packedGroup 6 0x20f44d0899d013501ee06c807a8057017406d866b000634b43c68b3700562074476892301fa1a4206dc0891975000e0018d30816b19ac40e88ed12465164348400380f6017406c980706720e44001866b00562074476892328b205fa015c05d1a5a22fc1cf934a80070224696800300ba2d6c65a854f005500960628024811302240128089073e02d4062c62f02e60c8a05acb7501130174696934b118621540448d0b27de053204cc0031a4d0226699807b01b203d403d94091a5a017414480031a0200ae9a588b911e24a9c45b883d03821e34c0194f100564b4ca6b809501de58343ec880e80f703ac01640038022000c03d8bc31a5a0b14250805d1a62142c300837b0e2901ee0088003058a02645a9807b09420174696808906ce4e74685839318d20deca408c5881130224c038d0a811334b403d805d0022000c162934b1186215404c8b530766053418d920713b5000e6968003016a342c03d91ef01124fe2001c099016a342c696807b00ba05ac0018b5b03864b444618855029a0c6c6988329064a2cdc5728b60816b000c04c84a100ba34b406c816b16b60704a048b631a622dc4b6b872528fe0d9ca70831b066a598a001c00300f712845ba400380ba026469680c51a16070c8f793f900f6000c0b5808986ce0ef2001d2d1116e4ab445f866b21963c6c3c695db0432502c96c8923006209a41a0834300060224384833110763db203dcd2d00ba342c0e192d1116e4ab4335828921963c6c2dc91ef06360044162865300f60864491815d01690316696805d0f1a34c42859027117a23a406280eb29f9031602e8d311a5a142c81388bd11d20d8c45b92ad01320ad406c816b166e4b6411c80b505020c6c1b382db16e1026604c8d30816b19ac07297e48163091c14040998942055c2b48d2d0a9a34b42859176811319ac05e83a902560582021c66b0a9e232a009c0fb002300440b982b504ba35bc0218001025e4f1400981c50112042c0754013856a004c1aa404384ba0ad417380eb0001004615a800101b6040404c80431ffe0044a5994bb00021c44a5f8339066a02dc18680c50dae3fe204cc011296652ec00094c10e1a036a021c011296652ec0008101039e0264a60812f0e1a0ce46988c3500863d3a04cc101039e0044a59920b2976000404c825d0ba2043438894bf06720f0405a80b70162074c1a988fa821b040494381cf0022482c04c8d31021a109c02a410d82520af409b41018132097408083a100fe04ba080c0112966482ca5d800101320974a60870d1a623c9c0c44099856a0d52008c25d00220d5413285d32785004615a812f027a3fe4000809904de004204cd20b04ba560c7a486e322323fe40008fc3021a02649d7980109a204047ff4099827a09741d08339039e0cd404c8f4f06ee0422086d119027a09740ab809707420ce40e783350132049c7a7864d02110406794908e818b420c1378fd28047008c1414029818a00a2003c62b245a001c92c4005800a040200ac005002904260028c32820f00140d640fb800a326a07cc0051319036e00280da81e700140f140eb800a03ea06fc005080d0376002845681af001420c40d5800a294a069c00503950346002906c8197001487940c9800a1bd205dc0051b6502de0029420816b0014b6040b1800a1872057c0050c4502a6002828a814f00146c540a5800a3342051c00519d1027e0028d86811f00146b2408d800a33ba045c005029d021e0028146810b001409a4081800a357203cc0051a8901de0028e4080eb0014663406d800a3912033c0051acd018e0028ce280bf0014714405d800a34ba02dc0051bfd01660028e42809b0014715404b800a391a024c0051ad101160028d8c807f0014724401980d2433c7a7809e80233f847f28f0f002200647e5805902121eec7f48863124e3f6402489dd1fbd0046008804b025d00467f284bf1fb2004400085b909763f8c2608fe91e1e3d3c02c80450f66141c3ce9511007e46b2025cfe5097e3f6400880010b7212a47ef84bb1fc611447ee8f0f1cd603fc7e1846b1fa603bc1699397020e1fc43fc88650f7217cc0368009009601340dc84370276066a00ccfe51e1e00647ef8fc308d64ecca898fd501fe3f4a00cc0f11fc23f947878fc308d6032413b95131faa3fa415a8fd300921aec00c8f9280b33d3c7e5804f0be501260248059084e3f9202cc0591fc612bc0248f0f1fc203c481280f508423f6c27181d90fa2150caf2404980b23f8c25780f11e1e00440008fc30b8a08947ea813d00923f9202cc4d506663f82022cf0f008a3f2a024c5fb000a53b4008812f08da032ca478c810466409497b833703a2098408e403d800a04bc01780ad007a01a400080a901f5011e174800a807f10847ed403d805e0b9a01dc19310ba236c43187c510b2487c2e09251007a3e74a8e884101ba5192016c2b50001002e005802d05c201a484c82e70312456c8f68f810596250479086af007500b6005915b05ce0b8484c802d042e01a400086a7005e3fa2016c2e100d2426417381890016456c8f68f81005a1abca59803b85860d6c7a0402d800a002c8f6909905c206248ad8f21063a02c2005c02105ce0b84034805d00763e04170806905ce461c02e8fe9296600b48119099007e08a47d981970cea1fc488390c7147a21942c78a3500c2) (ReplayFast.packedGroup 6 0x4410b8003004e3c8401482e3202500a600890d6804f009c097813d002200a493686e30cfa128400c4029804e04bc09e86bb046603fca2e830524d2007407b834b24da07349c193c52e1e0aec91291e708dd009e0b9810f025e01a40148011004e085c008800300d20a940008047001620047dd803b255640241a58040804f009c79040299782000a013c1b50d4e102200fc10f178247b41f3401b8d4e3eea00ac015051a00540cf87710212001400a80650f1e575c42592ad25b208e405e80130f564f4c0488282802700540098011000a006c01396a9038a02740018123003e32141638cb1196632b42848a4e803f5aa404e801f0562015c14884eb0345007e04e805f2d5200a41c0809d2bae007c64c402987b2320c0e08116804f005400d801116a601f41b683a1004e0304002801300224ee442592ad0cd60ad4000864b0052248c42140298e02421a013c011193d006e15a8054802b0ad400a8bbf00a9005600a8005004e006c4d692870df9006e9438003014226b406c80f5037a006c01480bd00a600fc0228059009204e415383211399014e0de8053014e01dc033813906ea0464073884480a7153c0de86d300a6027c03c832102cd014e36997e71296142404740298116021c04297e70151006e06c89ad039e03d494393cb0efa000c05083390052049c0de801b04e609ac13a83212c7100a60de83a9017a02d445f87cd26961e7c0ad813102260632013c0d901ea00540298c31000a30d43b88029021219ac12e80bd186e153ca07801b004e576c10c88b70c8e0254027806b255a1eccb40828e805306f4084866b0ee202f44918819103a4ab441988bf0f9a238c94a940f0f3e038c05587130e0e274c4e78bff0126025418180290229014e19a80d929c20e4490140158f2e4cac22d853d013a03d49fd8c35186e1dc400a83ca800b00145ef805b27f6333402980f50376339c031878f00a60ecc02d829f0006339419583b7109e20cc0028bdf0da65c6c66181c70bf628e466e93f129a1016e02d8ce080a70274029805b19d9014e0e2809d002200145ef805318aa211c4548cbe80b7339c029c26319ca01ec029812f0102070418d80030da6558c02d96a9199d016e36981c10f060e8cae48a4f23de044402d884b0e761c1c03a4081814a000c27596a9014501ee040805380a603d203ac6890291014e029800517be523406040538006014c3ef8cc9000a2f7c95489ad18a5014e2a781c1011a1b4c0028bdf0142028c0b38321250e01d2002c2170009010e3eb8002800b001401b8bdf04c6022407a81b9000a3384672809719b6018c30080431f063374090805319b25c0403d409780c61804131850b008605d203dc06317be3394300807b039e00146708263011203d40dc8cc3064e3e0c9b28cdc80a7098c03180bf2b5a4a8c2a183fb00a6337a002c263011203d40dc806300f62f7c6728cd308b633640c592871986000c18f8004811301ec040c01101b2314a03dccd300ca01ec673808101ea4ee442888e900c62f7c044845b19b1022681e8ce48103027403dc06504c6339c670948d01ea4fbc8f7854b0a82336c0628cde80df000c0c4865105cd017e05d80f901aa36ea02ec22103dd016e0b7821080ab0374000404d85a63e22021c32d000500ae083860101b900967a889810559006e3ef8002802b0ce4084833500062fdc61480bf0cd24c5cbf38bcd066a0ce4001810917ee1bc41d386d3071a0c6c12e801518060e445ef801b020a30bc4d3806e80371e1c81492d729f90056a048c02800b5da4001948f0a7a009400d8003002a1e5c70180051ac240f4a83881511da238c0d58ce7253620f47108097290a327ca048d848037523c29e80250102013402d97e70de202fc00d802b012e03eca04806303ee19c408d81132e1d00ae378929b15c620dc070818f04550096716805f03ae1e047008d5f017e19a498b8c9d004a5fbc6c140258e4a51e49b28e16802b1b4c059400380ba000c0128d0b1a6234cc3bf801508b600aca4785591a4a34ac334872300f634041d2805517ce18040d386f1008501ee00181951a6601ec01580251a16523c2ac8d2b162a5fbc62f407b8056000c0128d0b0f2e4a0407a402b805602e200ac02b0172000c0128d0b2ce6000c0128d0b1a6200541e54055800600949fd8d0a80874a1c67b402b800600ac22d82b500ba009468584a10dc634c400892db07960004017831b27f60cd45f386011a665a5c32591871fd203cc066402b8006009468583cb09421b8c55c93fb00aa032c8c340259a620174699802b004a03d468c819500060e1c9dc8853109a214444088f111d202e45058a0f0aa21d34155873908b64a6c69287590e3e1c840a5864b012602fc225402b80560174699878b004a34641d183b3032a000c69488a501ea116c0d093a91a4a34ac42586690e4615241dd88110e0a0522015cd33004a03d40018d1900ba1bbc3c583a3032a0e1c9dc8853109621445058a0f110223a422d8d25017e19a428f944d02f20524325864701261c7c391844a804b0274001c1950006342c6968025291a34ca012c0250112000c6858d2d00ba1e345ad8b71003e0b5a012d3ef0132000c6858d2d004a47ba001cd33000634b40e0805d0f1a004415a80010c96036c335807b0056153ca0780432bb6086445b940b255a)))) (q (q (ReplayFast.packedGroup 5 0x3ce2021c00d210900fe0069098807b00347e1403b801a4312014c00d20d1009e006908a804b0034846401d840a001200dc00d211d006600682ea802f0da41bf80de801b0ad4097800d003a000a006c0030002003406e801b001a005c00c839102da312a00cc025005e0062012c00d02120c6c032802f050608e43b8949d000a005c0c49801204a441200ec029027a005c00e856304520de200cc0190039003610b8003001a08dc0108025002255ba012c01722460b24899400d8006003400ec017031204f42fc40198022043c7d487f910c216fc00b8ff700021a9c00c8f0e801b0ce400680030037005c085400d805e004410b800d021e3ea43fc886100d2000c00d8027004a007413d86a7097e3c2a00dc011042e00340878fa90ff2218400185bf00d2006600b8ff700020bf4ad8801a801b00bc01d8217000600a40088f0d1f521fc43fc87f510ca236c00682d30bf601a400885bf00021eb47dd8421146a00640399016801b005cc00800c807700bc001802900d20a0c01d8247300240941ce403b800600a401d82d3000600a44ee85fb046617ec03480110f5a108418b403bb002004410b8f0d1f521fe400b800d8022449c7e9900d225212ec0064029802e0622013c0170321009600b8f30803b005c0268f2a8033040cbe24017825e005c17a8019003a00941df83c10006004400b802110021a4c7d987f9066a1ee4142865d1479007600c80170042296a00cc01905ea005a00cc0030032005c01088010d26011c11480711869006600c8017004208dc119802700525174177945d003a0c14a8f80690162031a014c03d002d009e00c8017004208dc03480270bae1b9c26a835e804f009400cc017004208dc17a802f002e008411b800304660c14034821700223c3402e87f1243e00a41cd8019067a009a014c017004208dc119830500d23554501824d05060a540968293057a074406b40278002011c8048f9d1f7500661a585ec802f009c0088003025e01a401d813d002e085c7a78a6d256a0b8c3d64017825e01a401d813d219e000c0088027002e00640148bcb256a10a200cc017025e01a401d813d219e000c00c8027016201040144017825e00ec09e80030032009c6dc927d0022005c171901b20264064128403b804e009617380028033009c0978003003204f41734019800604bc03480010b8a009c00c80250053004401482e301d100a60088f730e02436a00cc029000604bc0138019027a1234008897905ca456c1578f20803300440148003025e009c173801924760074a2e4029825e009c0148025046604f419b8042804b128400180ff060a073437380248053) (q (ReplayFast.packedGroup 4 0x1a4403686d30095001609780050672003c00180070dc60b9a007c003000e00141c886e30016062461f80411e9d001e0038005066a0ce40e78397278a1f9400a4007800a001c01780ec800f0fb41f58003000a1eac14383c1077e0e440af833506720e5c067818913ba600488c958306e24cac109800f09c23d3c136803a800b00140018fc9063608da002c043000a001c10b81570f560b4478680178002016402a804500a616e4365801700ad001e021828d000b001c0018031066e1eac01780ad0852058c002823a8063001c3d5821700b200f40228031002e10a40b18066802f01542108027263a55f401f87b313ba0bd4442805d00bd001e01c800300ca1eac12e802f050202b411c842900020164023805707f654d400b8381004a00141dc800680730f241b380031902012421483c90f560a0c83b800100b200f402b8045032600e4014982300c5012619d842114460cec0138271008a014c02a80591e9e055418289dd0092017400d80ef0d6207b200ad1e7251a016c7a78014800b02c4002401585120052009c2890025008e144802280cf4414002400d801a414a031c9870009017e00690ec80bb00344ca405b8542001202cc00d2129015e006908880ab00348484053801a3fd2026c00d212501260069082808f00348434045801a) (ReplayFast.packedGroup 3 0x16415a8001001e0114119800900ae27748d694ed00360174026803d001a03c40a08545004a0144b8b8026801316e4002960f0fba2164004805110ca009c0309717088e5244012400f80b20014001800b2aba0152003c2b50002008402b85c3042e0b84117800e800b04bc0028007067204f4064833500dd001e002807f000a008409e8007042e08bc3d585310006003e0878045003e559c0144007800600140be8005027a1eac001833b023e5c3c04180c9016e06240618007006a008a003c367054a0c6c03280d3109e20b400c885111d204f401091ed278a016c33380b906ce04f418d80210bf6137c29e80f92736))) (q (ReplayFast.packedGroup 2 0x3e001800d801e25cc02340058022000c10b80430462003400e8015000a004a00dc0050055006600280fa802b001474a400f800a0e82006c00518d500260028c9e800f3274002c005000e02bc0688058800301a4117805700520004022804f1265001e004800504b6002400380028013085c002825d00a6) (q (ReplayFast.packedGroup 1 0x162000cbbf0001001600880188003000c000828d00190006000809d001d000610b8005002600840004013856a085c0228037001e055c0298033002d) (ReplayFast.packedGroup 0 0x100220022000c011005a00140008003000e006c369800b047a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32766 : (runProg 6 (evenMask 217) (s32766,get4 s32766 0) p32766).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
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
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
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
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h68 h74 h76 h82 h88 h90 h102 h104 h108 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32766 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3505,(R (R Z7051 u74 74) u82 82),(R u1 Z3 1)⟩,⟨Z940,(R Z4376 u90 90),Z940,Z940⟩,⟨Z1785,(R Z5248 u36 36),Z1785,Z1785⟩,⟨Z2665,(R (R (R Z5794 u38 38) u102 102) u124 124),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z226 65),Z3686,(R Z7199 u82 82),(R u65 Z226 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z4562 u36 36),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2096,Z5369,Z2096,Z2096⟩,⟨(R u127 Z2850 127),(R Z6131 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z465,Z3860,(R Z7388 u108 108),Z465⟩,⟨Z1364,(R (R (R Z4817 u38 38) u90 90) u102 102),Z1364,Z1364⟩,⟨(R Z2240 u108 108),(R (R (R Z5523 u38 38) u90 90) u102 102),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3063 127),(R Z6679 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z720 u74 74),(R (R Z4154 u38 38) u102 102),(R (R Z7562 u24 24) u88 88),(R Z720 u74 74)⟩,⟨Z1513,(R Z5137 u126 126),Z1513,Z1513⟩,⟨(R Z2478 u40 40),(R (R Z5677 u38 38) u102 102),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3266 63),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3553,(R (R (R Z7093 u24 24) u74 74) u88 88),(R u65 Z27 65)⟩,⟨Z979,(R Z4406 u90 90),Z979,Z979⟩,⟨(R u104 Z1845 104),(R Z5273 u36 36),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2697 u124 124),(R (R (R Z5810 u38 38) u102 102) u126 126),(R Z2697 u124 124),(R Z2697 u124 124)⟩⟩,⟨⟨Z281,Z3730,(R Z7223 u82 82),Z281⟩,⟨(R Z1180 u88 88),(R (R Z4612 u38 38) u102 102),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2136,Z5397,Z2136,Z2136⟩,⟨(R u104 Z2902 104),(R Z6211 u82 82),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3882,(R (R Z7490 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1398,(R Z4864 u36 36),Z1398,Z1398⟩,⟨Z2319,(R (R Z5548 u36 36) u90 90),Z2319,Z2319⟩,⟨(R u63 Z3126 63),(R (R Z6736 u68 68) u74 74),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4199 u90 90),Z7629,(R u79 Z744 79)⟩,⟨(R (R Z1552 u90 90) u126 126),(R (R Z5156 u36 36) u126 126),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u113 Z2530 113),(R (R Z5719 u38 38) u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3320,(R Z6854 u68 68),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3593,(R Z7133 u74 74),(R u1 Z44 1)⟩,⟨Z1046,(R Z4464 u124 124),Z1046,Z1046⟩,⟨(R Z1919 u102 102),Z5299,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2745 113),(R Z5860 u124 124),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3763,(R Z7281 u82 82),(R u15 Z317 15)⟩,⟨(R Z1283 u90 90),Z4696,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2152,(R (R Z5430 u90 90) u126 126),Z2152,Z2152⟩,⟨(R u113 Z2955 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z634 15),Z3986,(R (R Z7513 u24 24) u88 88),(R u15 Z634 15)⟩,⟨Z1455,Z5066,Z1455,Z1455⟩,⟨Z2351,(R (R Z5576 u90 90) u126 126),Z2351,Z2351⟩,⟨Z3196,(R (R Z6755 u68 68) u82 82),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z767 15),Z4234,(R Z7726 u108 108),(R u15 Z767 15)⟩,⟨Z1645,(R Z5189 u126 126),Z1645,Z1645⟩,⟨(R u49 Z2546 49),(R (R (R Z5753 u36 36) u38 38) u102 102),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3375,(R Z6901 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R Z7169 u74 74),(R u65 Z130 65)⟩,⟨Z1082,(R Z4508 u124 124),Z1082,Z1082⟩,⟨(R u104 Z2064 104),(R Z5333 u90 90),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2803 u102 102) u126 126),(R Z6019 u68 68),(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3823,(R (R Z7314 u24 24) u88 88),(R (R Z377 u24 24) u40 40)⟩,⟨Z1304,(R Z4770 u90 90),Z1304,Z1304⟩,⟨Z2189,(R (R Z5477 u38 38) u102 102),Z2189,Z2189⟩,⟨(R (R (R Z3013 u90 90) u124 124) u126 126),Z6571,(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R (R Z3013 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z688,Z4036,(R (R Z7535 u24 24) u88 88),Z688⟩,⟨Z1496,(R Z5102 u90 90),Z1496,Z1496⟩,⟨(R (R Z2395 u102 102) u126 126),(R (R (R Z5624 u38 38) u102 102) u126 126),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u63 Z3247 63),(R Z6784 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4270,(R Z7790 u108 108),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5223 u90 90),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2598 49),(R (R Z5772 u36 36) u124 124),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3455,(R (R (R Z6954 u24 24) u88 88) u108 108),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3517,(R (R (R Z7068 u24 24) u74 74) u88 88),(R u1 Z8 1)⟩,⟨Z950,(R (R Z4384 u36 36) u90 90),Z950,Z950⟩,⟨(R Z1789 u36 36),(R Z5256 u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2672 u36 36),(R (R Z5798 u38 38) u102 102),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z237 65),Z3701,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u65 Z237 65)⟩,⟨Z1129,(R (R Z4590 u38 38) u102 102),Z1129,Z1129⟩,⟨Z2108,(R Z5375 u36 36),Z2108,Z2108⟩,⟨Z2860,(R (R Z6151 u74 74) u108 108),Z2860,Z2860⟩⟩,⟨⟨(R Z481 u12 12),Z3864,(R (R Z7401 u24 24) u88 88),(R Z481 u12 12)⟩,⟨Z1371,Z4826,Z1371,Z1371⟩,⟨Z2248,(R (R Z5532 u36 36) u90 90),Z2248,Z2248⟩,⟨Z3080,Z6703,Z3080,Z3080⟩⟩,⟨⟨(R u15 Z726 15),Z4170,(R (R Z7566 u24 24) u88 88),(R u15 Z726 15)⟩,⟨Z1517,Z5142,Z1517,Z1517⟩,⟨(R Z2503 u108 108),(R Z5700 u124 124),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3270 63),(R (R Z6813 u68 68) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3561,(R (R Z7102 u74 74) u108 108),(R u65 Z31 65)⟩,⟨Z986,(R (R Z4420 u90 90) u126 126),Z986,Z986⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5277 u38 38) u102 102),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u49 Z2701 49),(R (R (R Z5814 u38 38) u102 102) u124 124),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z290,Z3739,(R Z7238 u82 82),Z290⟩,⟨Z1238,Z4628,Z1238,Z1238⟩,⟨Z2140,Z5404,Z2140,Z2140⟩,⟨(R u49 Z2917 49),(R Z6227 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u76 (R (R Z612 u68 68) u74 74) 76),Z3895,(R (R Z7497 u24 24) u88 88),(R u76 (R (R Z612 u68 68) u74 74) 76)⟩,⟨Z1405,(R (R Z4869 u38 38) u102 102),Z1405,Z1405⟩,⟨Z2329,(R (R (R Z5553 u38 38) u90 90) u102 102),Z2329,Z2329⟩,⟨(R u63 Z3140 63),(R (R Z6740 u68 68) u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4208,Z7677,(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5160 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R (R (R Z5723 u38 38) u102 102) u124 124),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3326,(R Z6862 u68 68),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3613,(R Z7143 u74 74),Z88⟩,⟨Z1052,(R (R Z4478 u38 38) u102 102),Z1052,Z1052⟩,⟨(R Z1999 u40 40),(R Z5308 u124 124),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2762,(R (R Z5872 u124 124) u126 126),Z2762,Z2762⟩⟩,⟨⟨(R u79 Z331 79),Z3771,(R (R Z7286 u82 82) u108 108),(R u79 Z331 79)⟩,⟨Z1290,(R Z4714 u124 124),Z1290,Z1290⟩,⟨Z2156,(R (R Z5445 u38 38) u102 102),Z2156,Z2156⟩,⟨Z2965,(R (R Z6387 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z648 79),Z4000,(R (R Z7518 u24 24) u88 88),(R u79 Z648 79)⟩,⟨Z1471,(R Z5072 u126 126),Z1471,Z1471⟩,⟨Z2358,(R (R Z5599 u38 38) u102 102),Z2358,Z2358⟩,⟨Z3200,(R (R Z6761 u68 68) u82 82),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z787 79),Z4244,Z7732,(R u79 Z787 79)⟩,⟨(R Z1656 u88 88),Z5197,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2550 49),(R (R (R Z5757 u36 36) u38 38) u102 102),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3393,Z6917,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3645,(R (R (R Z7174 u24 24) u82 82) u88 88),(R Z164 u36 36)⟩,⟨Z1086,(R (R Z4518 u38 38) u102 102),Z1086,Z1086⟩,⟨(R u104 Z2074 104),(R (R Z5339 u90 90) u126 126),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u63 Z2814 63),Z6043,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u104 Z394 104),Z3829,(R (R Z7318 u24 24) u88 88),(R u104 Z394 104)⟩,⟨Z1308,(R Z4785 u90 90),Z1308,Z1308⟩,⟨Z2197,Z5496,Z2197,Z2197⟩,⟨(R (R (R Z3017 u90 90) u124 124) u126 126),Z6591,(R (R (R Z3017 u90 90) u124 124) u126 126),(R (R (R Z3017 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z692,(R Z4046 u126 126),(R (R Z7542 u24 24) u88 88),Z692⟩,⟨Z1501,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1501,Z1501⟩,⟨(R (R Z2400 u102 102) u126 126),(R Z5651 u126 126),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨(R u127 Z3251 127),(R Z6790 u68 68),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z875,Z4290,(R Z7847 u108 108),Z875⟩,⟨(R Z1737 u38 38),(R Z5228 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2622 113),(R (R Z5777 u36 36) u124 124),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3462,(R (R Z6958 u24 24) u88 88),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,(R (R (R Z7084 u24 24) u74 74) u88 88),(R u65 Z19 65)⟩,⟨Z966,(R (R (R Z4388 u38 38) u90 90) u102 102),Z966,Z966⟩,⟨Z1798,Z5261,Z1798,Z1798⟩,⟨Z2683,(R (R Z5802 u38 38) u102 102),Z2683,Z2683⟩⟩,⟨⟨Z247,Z3710,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),Z247⟩,⟨(R Z1154 u24 24),(R (R Z4596 u38 38) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2115,(R (R Z5381 u36 36) u126 126),Z2115,Z2115⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6175 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z485 u12 12),Z3874,(R (R Z7407 u24 24) u88 88),(R Z485 u12 12)⟩,⟨Z1387,(R Z4847 u124 124),Z1387,Z1387⟩,⟨(R (R Z2267 u12 12) u36 36),(R Z5536 u90 90),(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3087,(R Z6720 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z732 15),Z4180,Z7586,(R u15 Z732 15)⟩,⟨Z1528,(R Z5147 u126 126),Z1528,Z1528⟩,⟨(R u49 Z2515 49),(R Z5710 u36 36),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3274 63),(R Z6828 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3574,(R Z7118 u74 74),(R u1 Z36 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z4434 u38 38) u102 102),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨(R Z1892 u38 38),(R (R Z5281 u38 38) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2727 113),(R Z5822 u126 126),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3747,(R Z7246 u82 82),(R Z297 u102 102)⟩,⟨Z1248,(R Z4646 u126 126),Z1248,Z1248⟩,⟨Z2144,(R Z5414 u126 126),Z2144,Z2144⟩,⟨(R u49 Z2932 49),Z6311,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z3931,(R (R Z7501 u24 24) u88 88),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R Z1418 u12 12),(R (R (R Z4875 u38 38) u102 102) u126 126),(R Z1418 u12 12),(R Z1418 u12 12)⟩,⟨Z2341,(R (R (R (R Z5557 u38 38) u90 90) u102 102) u124 124),Z2341,Z2341⟩,⟨(R u127 Z3165 127),(R (R Z6746 u68 68) u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4217 u38 38) u102 102),Z7693,(R u79 Z752 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5164 u38 38) u102 102) u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2538 113),Z5739,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3345,(R Z6878 u68 68),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,(R Z7151 u74 74),(R u1 Z92 1)⟩,⟨Z1063,Z4488,Z1063,Z1063⟩,⟨(R u104 Z2006 104),(R Z5317 u36 36),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z2774 u38 38),(R (R Z5963 u68 68) u82 82),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3794,(R Z7291 u82 82),(R u79 Z341 79)⟩,⟨Z1295,(R Z4728 u126 126),Z1295,Z1295⟩,⟨Z2168,Z5461,Z2168,Z2168⟩,⟨Z2977,(R (R Z6399 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4014 u38 38) u102 102),(R (R Z7523 u24 24) u88 88),(R u79 Z659 79)⟩,⟨Z1481,(R Z5078 u36 36),Z1481,Z1481⟩,⟨Z2367,(R Z5611 u36 36),Z2367,Z2367⟩,⟨(R u63 Z3232 63),(R Z6767 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4250 u126 126),Z7758,(R u79 (R u76 Z791 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5202,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2570 113),(R Z5761 u36 36),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3412,(R Z6941 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z194,Z3661,(R Z7184 u82 82),Z194⟩,⟨Z1096,Z4530,Z1096,Z1096⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5353 u36 36),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u63 Z2826 63),Z6071,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3837,Z7331,(R u1 Z415 1)⟩,⟨Z1341,Z4793,Z1341,Z1341⟩,⟨Z2212,(R Z5509 u90 90),Z2212,Z2212⟩,⟨(R u63 Z3025 63),Z6615,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z706,Z4126,(R (R (R Z7552 u24 24) u88 88) u108 108),Z706⟩,⟨Z1505,(R (R Z5114 u90 90) u126 126),Z1505,Z1505⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5661 u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3256 127),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z888,(R Z4306 u124 124),Z888,Z888⟩,⟨Z1758,(R (R Z5234 u90 90) u126 126),Z1758,Z1758⟩,⟨(R u113 Z2633 113),(R (R Z5784 u36 36) u124 124),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3488,(R Z7029 u108 108),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,(R (R (R Z7089 u24 24) u74 74) u88 88),(R u65 Z23 65)⟩,⟨Z972,(R Z4396 u90 90),Z972,Z972⟩,⟨Z1813,(R Z5267 u126 126),Z1813,Z1813⟩,⟨Z2692,(R (R (R Z5806 u38 38) u102 102) u126 126),Z2692,Z2692⟩⟩,⟨⟨(R Z270 u38 38),Z3725,(R (R (R Z7214 u24 24) u82 82) u88 88),(R Z270 u38 38)⟩,⟨Z1174,(R (R Z4604 u38 38) u102 102),Z1174,Z1174⟩,⟨Z2131,(R (R Z5386 u38 38) u102 102),Z2131,Z2131⟩,⟨(R u104 Z2891 104),(R Z6191 u82 82),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u15 Z531 15),Z3878,Z7441,(R u15 Z531 15)⟩,⟨Z1393,(R (R (R Z4859 u36 36) u38 38) u102 102),Z1393,Z1393⟩,⟨Z2303,(R (R (R (R Z5542 u36 36) u38 38) u90 90) u102 102),Z2303,Z2303⟩,⟨Z3094,(R (R Z6732 u68 68) u74 74),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z739 15),(R Z4188 u126 126),Z7604,(R u15 Z739 15)⟩,⟨(R Z1547 u90 90),(R Z5151 u36 36),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2526 113),(R (R Z5715 u36 36) u124 124),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R (R Z3316 u124 124) u126 126),(R Z6836 u68 68),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3579,(R Z7126 u74 74),(R u1 Z40 1)⟩,⟨Z1023,Z4456,Z1023,Z1023⟩,⟨Z1897,Z5292,Z1897,Z1897⟩,⟨(R u113 Z2738 113),(R Z5833 u124 124),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3759,(R Z7256 u82 82),(R u15 Z302 15)⟩,⟨Z1260,(R Z4672 u126 126),Z1260,Z1260⟩,⟨Z2148,(R (R Z5421 u36 36) u90 90),Z2148,Z2148⟩,⟨(R u113 Z2946 113),(R (R Z6359 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z621 15),Z3978,(R (R Z7509 u24 24) u88 88),(R u15 Z621 15)⟩,⟨(R u76 Z1437 76),Z5061,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2345,(R Z5568 u90 90),Z2345,Z2345⟩,⟨Z3184,(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),Z3184,Z3184⟩⟩,⟨⟨(R u15 Z760 15),Z4224,(R Z7707 u108 108),(R u15 Z760 15)⟩,⟨Z1629,Z5174,Z1629,Z1629⟩,⟨(R u49 Z2542 49),Z5747,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,(R (R Z6884 u74 74) u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R (R Z7163 u74 74) u108 108),(R u65 Z126 65)⟩,⟨Z1074,Z4496,Z1074,Z1074⟩,⟨Z2029,(R Z5328 u90 90),Z2029,Z2029⟩,⟨Z2792,(R Z5999 u68 68),Z2792,Z2792⟩⟩,⟨⟨Z349,Z3810,(R (R Z7307 u24 24) u88 88),Z349⟩,⟨Z1299,Z4757,Z1299,Z1299⟩,⟨(R (R Z2184 u74 74) u108 108),(R (R Z5473 u38 38) u102 102),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2984,(R Z6551 u108 108),Z2984,Z2984⟩⟩,⟨⟨Z678,Z4026,(R (R Z7529 u24 24) u88 88),Z678⟩,⟨Z1491,(R Z5087 u126 126),Z1491,Z1491⟩,⟨Z2375,(R (R Z5619 u38 38) u102 102),Z2375,Z2375⟩,⟨(R u63 Z3238 63),(R Z6778 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z811,Z4262,Z7765,Z811⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5208 u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2593 u82 82),(R Z5768 u36 36),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3418,(R (R Z6949 u24 24) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3670,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u1 Z211 1)⟩,⟨Z1111,(R Z4546 u124 124),Z1111,Z1111⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5361 u124 124),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u127 Z2841 127),(R (R Z6103 u74 74) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3849,Z7350,(R u65 Z447 65)⟩,⟨Z1351,(R (R Z4804 u38 38) u102 102),Z1351,Z1351⟩,⟨Z2235,(R Z5514 u90 90),Z2235,Z2235⟩,⟨(R u127 Z3056 127),Z6659,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z713,Z4138,(R (R (R Z7558 u24 24) u88 88) u108 108),Z713⟩,⟨Z1509,(R (R Z5129 u38 38) u102 102),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5668 u36 36),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3261 127),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z924,(R (R Z4334 u38 38) u102 102),Z924,Z924⟩,⟨(R Z1763 u102 102),Z5241,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2645,(R (R Z5790 u38 38) u102 102),Z2645,Z2645⟩,⟨Z3495,(R (R Z7043 u74 74) u82 82),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3506,(R (R Z7052 u74 74) u82 82),(R u1 Z4 1)⟩,⟨Z941,(R Z4378 u90 90),Z941,Z941⟩,⟨(R Z1786 u36 36),(R (R Z5249 u38 38) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2668 u36 36),(R (R (R Z5795 u38 38) u102 102) u126 126),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3688,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u65 Z227 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z4566 u36 36),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2104,(R Z5371 u124 124),Z2104,Z2104⟩,⟨(R u127 Z2852 127),(R Z6135 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z476,Z3861,Z7392,Z476⟩,⟨Z1366,(R Z4819 u90 90),Z1366,Z1366⟩,⟨Z2241,(R Z5524 u90 90),Z2241,Z2241⟩,⟨(R Z3068 u124 124),(R Z6683 u108 108),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z721,(R (R Z4156 u38 38) u102 102),(R (R Z7563 u24 24) u88 88),Z721⟩,⟨Z1514,(R Z5138 u36 36),Z1514,Z1514⟩,⟨(R Z2479 u40 40),(R (R (R Z5678 u38 38) u102 102) u124 124),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3267 63),(R Z6807 u68 68),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3557,(R (R (R Z7094 u24 24) u74 74) u88 88),(R u65 Z28 65)⟩,⟨Z980,(R Z4408 u90 90),Z980,Z980⟩,⟨Z1847,(R Z5274 u36 36),Z1847,Z1847⟩,⟨(R Z2698 u124 124),(R (R Z5811 u38 38) u102 102),(R Z2698 u124 124),(R Z2698 u124 124)⟩⟩,⟨⟨Z284,Z3732,(R Z7224 u82 82),Z284⟩,⟨Z1181,(R (R (R Z4616 u38 38) u102 102) u124 124),Z1181,Z1181⟩,⟨Z2137,Z5399,Z2137,Z2137⟩,⟨(R Z2907 u88 88),(R (R Z6215 u82 82) u108 108),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z551 79),Z3884,(R (R Z7491 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1399,(R (R Z4866 u36 36) u124 124),Z1399,Z1399⟩,⟨Z2326,(R (R (R Z5550 u36 36) u90 90) u126 126),Z2326,Z2326⟩,⟨(R u63 Z3127 63),(R (R Z6737 u68 68) u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4200 u90 90),Z7631,(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5157 u38 38) u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2531 113),(R (R Z5720 u38 38) u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3321,(R Z6855 u68 68),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3594,(R Z7135 u74 74),(R u1 Z45 1)⟩,⟨Z1048,(R Z4466 u126 126),Z1048,Z1048⟩,⟨(R Z1920 u102 102),(R Z5301 u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2750,(R Z5861 u126 126),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z318 15),Z3764,(R Z7282 u82 82),(R u15 Z318 15)⟩,⟨(R Z1285 u90 90),Z4700,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2153,(R (R Z5434 u38 38) u102 102),Z2153,Z2153⟩,⟨(R u113 Z2956 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z645 79),(R Z3994 u90 90),(R (R Z7514 u24 24) u88 88),(R u79 Z645 79)⟩,⟨Z1456,Z5067,Z1456,Z1456⟩,⟨Z2352,(R (R Z5583 u90 90) u126 126),Z2352,Z2352⟩,⟨Z3197,(R (R Z6756 u68 68) u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z768 15),Z4238,Z7727,(R u15 Z768 15)⟩,⟨(R Z1653 u88 88),(R Z5194 u90 90),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2547 49),(R (R (R Z5754 u36 36) u38 38) u102 102),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3378,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z147,Z3641,(R Z7171 u74 74),Z147⟩,⟨Z1083,(R Z4510 u126 126),Z1083,Z1083⟩,⟨(R u104 Z2065 104),(R Z5334 u90 90),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z2804 u102 102) u126 126),(R Z6023 u68 68),(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3826,(R (R (R Z7315 u24 24) u88 88) u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1305,Z4773,Z1305,Z1305⟩,⟨Z2191,(R (R Z5478 u38 38) u102 102),Z2191,Z2191⟩,⟨(R (R (R Z3014 u90 90) u124 124) u126 126),Z6579,(R (R (R Z3014 u90 90) u124 124) u126 126),(R (R (R Z3014 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z689,Z4038,(R (R Z7536 u24 24) u88 88),Z689⟩,⟨Z1497,(R Z5103 u90 90),Z1497,Z1497⟩,⟨(R Z2396 u102 102),Z5639,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3248 127),(R Z6785 u68 68),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4278 u38 38) u102 102),(R Z7835 u108 108),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5224 u90 90),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2608 49),(R (R Z5773 u36 36) u126 126),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3456,(R (R Z6955 u24 24) u88 88),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3521,(R Z7080 u74 74),(R u1 Z9 1)⟩,⟨Z960,(R (R (R Z4385 u38 38) u90 90) u102 102),Z960,Z960⟩,⟨Z1791,(R Z5258 u36 36),Z1791,Z1791⟩,⟨(R Z2673 u36 36),(R (R Z5799 u38 38) u102 102),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z238 65),Z3703,(R (R (R Z7206 u24 24) u82 82) u88 88),(R u65 Z238 65)⟩,⟨(R Z1150 u24 24),(R (R Z4592 u38 38) u102 102),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2110,(R Z5376 u36 36),Z2110,Z2110⟩,⟨(R Z2881 u24 24),(R Z6155 u74 74),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z482 u12 12),Z3866,(R (R Z7402 u24 24) u88 88),(R Z482 u12 12)⟩,⟨Z1375,Z4835,Z1375,Z1375⟩,⟨Z2254,(R (R (R Z5533 u38 38) u90 90) u102 102),Z2254,Z2254⟩,⟨Z3083,(R (R Z6713 u68 68) u74 74),Z3083,Z3083⟩⟩,⟨⟨(R u15 Z727 15),Z4172,(R Z7583 u108 108),(R u15 Z727 15)⟩,⟨Z1518,Z5143,Z1518,Z1518⟩,⟨(R u49 Z2509 49),(R Z5705 u124 124),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3271 63),(R Z6816 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3563,(R Z7104 u74 74),(R u65 Z32 65)⟩,⟨Z990,Z4422,Z990,Z990⟩,⟨Z1871,(R (R Z5278 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R (R (R Z5815 u38 38) u102 102) u126 126),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z294,Z3742,(R (R Z7243 u82 82) u108 108),Z294⟩,⟨Z1241,Z4634,Z1241,Z1241⟩,⟨Z2141,(R Z5406 u124 124),Z2141,Z2141⟩,⟨(R u49 Z2920 49),Z6283,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108),Z3911,(R (R Z7498 u24 24) u88 88),(R (R u76 (R (R Z613 u68 68) u74 74) 76) u108 108)⟩,⟨Z1407,(R (R Z4870 u38 38) u102 102),Z1407,Z1407⟩,⟨Z2330,(R (R (R Z5554 u38 38) u90 90) u102 102),Z2330,Z2330⟩,⟨(R u127 Z3162 127),(R (R (R Z6743 u68 68) u74 74) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4210,Z7687,(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5161 u38 38) u102 102),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2535 113),(R (R (R Z5724 u38 38) u102 102) u126 126),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3327,(R (R Z6874 u68 68) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R Z7144 u74 74),(R u1 Z89 1)⟩,⟨Z1053,(R (R Z4480 u38 38) u102 102),Z1053,Z1053⟩,⟨(R Z2001 u40 40),(R Z5309 u126 126),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2764,(R Z5955 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u79 Z334 79),Z3773,(R Z7287 u82 82),(R u79 Z334 79)⟩,⟨Z1292,(R Z4716 u124 124),Z1292,Z1292⟩,⟨Z2159,Z5450,Z2159,Z2159⟩,⟨Z2972,(R (R Z6391 u24 24) u88 88),Z2972,Z2972⟩⟩,⟨⟨(R u79 Z656 79),Z4002,(R (R Z7519 u24 24) u88 88),(R u79 Z656 79)⟩,⟨Z1478,(R Z5074 u90 90),Z1478,Z1478⟩,⟨Z2360,(R Z5606 u124 124),Z2360,Z2360⟩,⟨Z3201,(R (R Z6762 u68 68) u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z788 79),(R Z4246 u124 124),(R Z7754 u108 108),(R u79 Z788 79)⟩,⟨(R Z1657 u88 88),(R Z5198 u36 36),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2551 49),(R (R (R Z5758 u36 36) u38 38) u102 102),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,(R (R Z6918 u24 24) u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3647,(R Z7175 u82 82),(R (R Z165 u12 12) u36 36)⟩,⟨Z1093,(R (R Z4519 u38 38) u102 102),Z1093,Z1093⟩,⟨(R u104 Z2075 104),Z5341,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u63 Z2815 63),(R (R Z6045 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3830,(R (R Z7319 u24 24) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1310,Z4788,Z1310,Z1310⟩,⟨Z2198,(R Z5504 u124 124),Z2198,Z2198⟩,⟨Z3018,Z6595,Z3018,Z3018⟩⟩,⟨⟨Z694,(R Z4048 u126 126),(R (R Z7543 u24 24) u88 88),Z694⟩,⟨Z1502,(R Z5108 u90 90),Z1502,Z1502⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5653 u36 36),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6791 u68 68),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z885,Z4294,(R Z7848 u108 108),Z885⟩,⟨Z1752,(R Z5229 u90 90),Z1752,Z1752⟩,⟨(R u113 Z2623 113),(R (R Z5778 u36 36) u126 126),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3464,Z6982,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3528,(R (R (R Z7085 u24 24) u74 74) u88 88),(R u65 Z20 65)⟩,⟨Z967,(R Z4390 u90 90),Z967,Z967⟩,⟨Z1799,Z5262,Z1799,Z1799⟩,⟨Z2685,(R (R Z5803 u38 38) u102 102),Z2685,Z2685⟩⟩,⟨⟨Z249,Z3713,(R (R (R Z7211 u24 24) u82 82) u88 88),Z249⟩,⟨Z1167,(R (R Z4597 u38 38) u102 102),Z1167,Z1167⟩,⟨Z2116,(R (R Z5382 u38 38) u102 102),Z2116,Z2116⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R (R Z6177 u24 24) u82 82) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z512,Z3875,(R (R Z7408 u24 24) u88 88),Z512⟩,⟨Z1388,(R (R Z4850 u38 38) u102 102),Z1388,Z1388⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5537 u90 90),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3091,(R Z6721 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z734 15),(R Z4182 u124 124),Z7587,(R u15 Z734 15)⟩,⟨Z1529,(R (R (R Z5148 u36 36) u38 38) u102 102),Z1529,Z1529⟩,⟨(R u49 Z2518 49),(R Z5711 u36 36),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3298 127),(R Z6829 u68 68),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3575,(R (R Z7123 u74 74) u108 108),(R u1 Z37 1)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R Z4436 u38 38) u102 102),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨(R Z1893 u38 38),(R (R Z5282 u38 38) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2731 113),Z5823,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3749,(R Z7247 u82 82),(R Z298 u102 102)⟩,⟨Z1254,(R Z4648 u126 126),Z1254,Z1254⟩,⟨Z2145,(R (R Z5417 u124 124) u126 126),Z2145,Z2145⟩,⟨Z2935,Z6315,Z2935,Z2935⟩⟩,⟨⟨(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108),(R (R Z3938 u38 38) u102 102),(R (R Z7502 u24 24) u88 88),(R (R u76 (R (R Z617 u68 68) u74 74) 76) u108 108)⟩,⟨Z1425,(R Z4901 u124 124),Z1425,Z1425⟩,⟨Z2342,(R (R (R (R Z5558 u38 38) u90 90) u102 102) u126 126),Z2342,Z2342⟩,⟨(R u127 Z3166 127),(R (R Z6747 u68 68) u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4218 u38 38) u102 102),Z7694,(R u79 Z753 79)⟩,⟨Z1606,Z5165,Z1606,Z1606⟩,⟨(R u113 Z2539 113),Z5743,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3351,(R Z6881 u68 68),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3618,(R (R Z7158 u74 74) u108 108),(R u1 Z102 1)⟩,⟨Z1070,Z4490,Z1070,Z1070⟩,⟨(R u104 Z2007 104),(R (R Z5318 u38 38) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z2776 u38 38),(R (R (R Z5975 u24 24) u68 68) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z343 79),Z3797,(R Z7292 u82 82),(R u79 Z343 79)⟩,⟨Z1296,(R (R Z4730 u124 124) u126 126),Z1296,Z1296⟩,⟨Z2170,(R (R (R Z5464 u36 36) u38 38) u102 102),Z2170,Z2170⟩,⟨Z2978,Z6535,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4016 u38 38) u102 102),(R (R (R Z7526 u24 24) u88 88) u108 108),(R u79 Z660 79)⟩,⟨Z1482,(R (R Z5079 u38 38) u102 102),Z1482,Z1482⟩,⟨(R Z2369 u38 38),(R Z5613 u36 36),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3234 63),(R Z6768 u68 68),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z792 79),(R Z4251 u126 126),(R Z7759 u108 108),(R u79 Z792 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5204,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),(R Z5762 u36 36),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3413,(R (R Z6946 u24 24) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3665,(R Z7185 u82 82),(R u1 Z199 1)⟩,⟨(R Z1097 u24 24),Z4534,(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5354 u38 38) u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u127 Z2834 127),Z6079,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z424 1),Z3842,Z7332,(R u1 Z424 1)⟩,⟨Z1343,Z4795,Z1343,Z1343⟩,⟨Z2214,(R Z5510 u90 90),Z2214,Z2214⟩,⟨(R u63 Z3035 63),Z6619,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z707,Z4128,(R (R Z7553 u24 24) u88 88),Z707⟩,⟨Z1506,(R (R Z5118 u38 38) u102 102),Z1506,Z1506⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5662 u126 126),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3257 127),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z889,(R Z4308 u124 124),Z889,Z889⟩,⟨(R Z1759 u102 102),Z5236,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2634 113),(R (R Z5785 u36 36) u126 126),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3489,(R Z7030 u108 108),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,(R (R (R (R Z7090 u24 24) u74 74) u88 88) u108 108),(R u65 Z24 65)⟩,⟨Z973,(R Z4398 u90 90),Z973,Z973⟩,⟨Z1814,(R (R (R Z5268 u36 36) u38 38) u102 102),Z1814,Z1814⟩,⟨(R Z2694 u124 124),(R (R Z5807 u38 38) u102 102),(R Z2694 u124 124),(R Z2694 u124 124)⟩⟩,⟨⟨(R Z272 u38 38),Z3726,(R Z7217 u82 82),(R Z272 u38 38)⟩,⟨(R Z1176 u88 88),(R (R Z4606 u38 38) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2133,(R (R Z5387 u38 38) u102 102),Z2133,Z2133⟩,⟨Z2896,(R Z6195 u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3879,Z7442,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1394,(R Z4861 u36 36),Z1394,Z1394⟩,⟨Z2304,(R (R Z5544 u36 36) u90 90),Z2304,Z2304⟩,⟨Z3096,(R (R Z6733 u68 68) u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z741 15),Z4190,(R Z7618 u108 108),(R u15 Z741 15)⟩,⟨(R (R Z1548 u90 90) u126 126),(R Z5152 u36 36),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u113 Z2527 113),(R (R Z5716 u36 36) u126 126),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3317,(R Z6837 u68 68),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3581,(R Z7127 u74 74),(R u1 Z41 1)⟩,⟨Z1025,Z4458,Z1025,Z1025⟩,⟨Z1911,Z5294,Z1911,Z1911⟩,⟨(R u113 Z2739 113),Z5847,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3760,(R Z7263 u82 82),(R u15 Z305 15)⟩,⟨Z1273,(R Z4688 u124 124),Z1273,Z1273⟩,⟨Z2149,(R (R (R Z5422 u38 38) u90 90) u102 102),Z2149,Z2149⟩,⟨(R u113 Z2947 113),(R (R Z6361 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z622 15),Z3980,(R (R Z7510 u24 24) u88 88),(R u15 Z622 15)⟩,⟨(R (R Z1442 u90 90) u124 124),Z5062,(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2347,(R Z5569 u90 90),Z2347,Z2347⟩,⟨Z3185,(R (R Z6751 u68 68) u82 82),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z761 15),Z4226,(R Z7718 u108 108),(R u15 Z761 15)⟩,⟨(R Z1630 u24 24),Z5175,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2543 49),(R Z5748 u124 124),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,(R (R (R Z6887 u24 24) u74 74) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R (R Z7164 u74 74) u108 108),(R u65 Z127 65)⟩,⟨Z1075,Z4498,Z1075,Z1075⟩,⟨(R u104 Z2061 104),(R Z5329 u90 90),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z6007 u68 68),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨Z353,Z3813,(R (R Z7309 u24 24) u88 88),Z353⟩,⟨Z1301,(R (R Z4759 u38 38) u102 102),Z1301,Z1301⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R Z5474 u38 38) u102 102),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨Z2989,Z6555,Z2989,Z2989⟩⟩,⟨⟨Z680,Z4030,(R (R Z7530 u24 24) u88 88),Z680⟩,⟨Z1493,(R Z5088 u90 90),Z1493,Z1493⟩,⟨Z2378,(R (R Z5621 u38 38) u102 102),Z2378,Z2378⟩,⟨(R u63 Z3239 63),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4264,Z7766,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5211,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2594,(R Z5769 u36 36),Z2594,Z2594⟩,⟨Z3420,(R (R Z6950 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3680,(R Z7191 u82 82),(R u1 Z213 1)⟩,⟨Z1112,(R Z4550 u126 126),Z1112,Z1112⟩,⟨Z2083,(R Z5363 u36 36),Z2083,Z2083⟩,⟨(R u127 Z2846 127),(R Z6111 u74 74),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z449 65),Z3854,Z7352,(R u65 Z449 65)⟩,⟨Z1361,(R Z4814 u90 90),Z1361,Z1361⟩,⟨(R Z2236 u108 108),(R Z5515 u90 90),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3057 127),Z6663,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z717,Z4140,(R (R (R Z7559 u24 24) u88 88) u108 108),Z717⟩,⟨Z1510,Z5134,Z1510,Z1510⟩,⟨Z2454,(R (R Z5671 u36 36) u126 126),Z2454,Z2454⟩,⟨(R u127 Z3263 127),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z927,(R (R Z4336 u38 38) u102 102),Z927,Z927⟩,⟨Z1765,Z5243,Z1765,Z1765⟩,⟨Z2647,(R (R Z5791 u38 38) u102 102),Z2647,Z2647⟩,⟨Z3496,(R (R Z7044 u74 74) u82 82),Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3510,(R (R (R Z7054 u24 24) u74 74) u88 88),(R u1 Z5 1)⟩,⟨Z948,(R (R Z4381 u36 36) u90 90),Z948,Z948⟩,⟨(R Z1787 u36 36),Z5252,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2670 u36 36),(R (R Z5796 u38 38) u102 102),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3697,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u65 Z232 65)⟩,⟨(R Z1127 u82 82),(R Z4574 u36 36),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2105,(R Z5372 u126 126),Z2105,Z2105⟩,⟨Z2855,(R Z6139 u74 74),Z2855,Z2855⟩⟩,⟨⟨Z478,Z3862,(R (R Z7399 u24 24) u88 88),Z478⟩,⟨Z1369,(R Z4822 u90 90),Z1369,Z1369⟩,⟨Z2243,(R Z5525 u90 90),Z2243,Z2243⟩,⟨Z3073,Z6691,Z3073,Z3073⟩⟩,⟨⟨(R Z722 u74 74),Z4158,(R (R Z7564 u24 24) u88 88),(R Z722 u74 74)⟩,⟨Z1515,(R (R Z5139 u38 38) u102 102),Z1515,Z1515⟩,⟨(R u104 Z2494 104),(R (R (R Z5679 u38 38) u102 102) u126 126),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3268 63),(R Z6808 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3559,(R Z7097 u74 74),(R u65 Z29 65)⟩,⟨Z984,(R Z4412 u90 90),Z984,Z984⟩,⟨(R u104 Z1850 104),(R (R Z5275 u36 36) u124 124),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2699 u124 124),(R (R (R Z5812 u38 38) u102 102) u124 124),(R Z2699 u124 124),(R Z2699 u124 124)⟩⟩,⟨⟨Z285,Z3733,(R Z7226 u82 82),Z285⟩,⟨Z1235,(R (R (R Z4618 u38 38) u102 102) u126 126),Z1235,Z1235⟩,⟨Z2138,(R Z5401 u124 124),Z2138,Z2138⟩,⟨Z2912,(R Z6219 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z556 79),Z3885,(R (R Z7492 u24 24) u88 88),(R u79 Z556 79)⟩,⟨Z1401,(R (R Z4867 u36 36) u126 126),Z1401,Z1401⟩,⟨Z2327,(R (R (R Z5551 u38 38) u90 90) u102 102),Z2327,Z2327⟩,⟨(R u63 Z3128 63),(R (R Z6738 u68 68) u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4204,Z7646,(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5158 u38 38) u102 102),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2532 113),(R (R Z5721 u38 38) u102 102),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3324,(R Z6860 u68 68),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R Z7136 u74 74),(R u65 Z68 65)⟩,⟨Z1049,(R Z4468 u126 126),Z1049,Z1049⟩,⟨(R Z1922 u102 102),(R Z5302 u126 126),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2753,(R Z5869 u124 124),Z2753,Z2753⟩⟩,⟨⟨(R u15 Z320 15),Z3765,(R (R Z7283 u82 82) u108 108),(R u15 Z320 15)⟩,⟨(R Z1286 u90 90),(R Z4706 u126 126),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2154,Z5439,Z2154,Z2154⟩,⟨(R u113 Z2958 113),(R (R (R Z6381 u24 24) u88 88) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z646 79),(R Z3996 u90 90),(R (R Z7516 u24 24) u88 88),(R u79 Z646 79)⟩,⟨Z1469,Z5069,Z1469,Z1469⟩,⟨Z2354,Z5595,Z2354,Z2354⟩,⟨Z3198,(R (R (R Z6759 u68 68) u82 82) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4240,Z7729,(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1654 u88 88),Z5195,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2548 49),(R (R (R Z5755 u36 36) u38 38) u102 102),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3380,(R Z6906 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z153,Z3642,(R Z7172 u74 74),Z153⟩,⟨Z1084,(R Z4512 u126 126),Z1084,Z1084⟩,⟨(R u104 Z2066 104),(R Z5336 u90 90),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2805 u102 102) u126 126),(R Z6031 u74 74),(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3827,(R (R Z7316 u24 24) u88 88),(R (R Z379 u24 24) u40 40)⟩,⟨Z1306,(R Z4774 u36 36),Z1306,Z1306⟩,⟨Z2192,(R (R (R Z5479 u38 38) u102 102) u124 124),Z2192,Z2192⟩,⟨(R (R Z3015 u90 90) u124 124),(R Z6583 u108 108),(R (R Z3015 u90 90) u124 124),(R (R Z3015 u90 90) u124 124)⟩⟩,⟨⟨Z690,(R Z4042 u124 124),(R (R Z7537 u24 24) u88 88),Z690⟩,⟨Z1499,(R Z5104 u90 90),Z1499,Z1499⟩,⟨(R (R Z2398 u102 102) u126 126),Z5640,(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u127 Z3249 127),(R (R Z6788 u68 68) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4280 u38 38) u102 102),Z7839,(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5225 u36 36) u90 90),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2610 49),(R Z5774 u36 36),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3458,(R (R Z6956 u24 24) u88 88),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3522,(R (R (R Z7082 u24 24) u74 74) u88 88),(R u1 Z12 1)⟩,⟨Z964,(R (R (R Z4386 u38 38) u90 90) u102 102),Z964,Z964⟩,⟨Z1796,(R (R Z5259 u38 38) u102 102),Z1796,Z1796⟩,⟨Z2679,(R (R (R Z5800 u38 38) u102 102) u124 124),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z239 65),Z3704,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u65 Z239 65)⟩,⟨(R Z1151 u24 24),(R (R Z4593 u38 38) u102 102),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2112,(R Z5378 u36 36),Z2112,Z2112⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6159 u74 74),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z483 u12 12),Z3868,(R (R Z7403 u24 24) u88 88),(R Z483 u12 12)⟩,⟨Z1376,Z4843,Z1376,Z1376⟩,⟨(R Z2263 u36 36),(R Z5534 u90 90),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3085,(R (R Z6714 u68 68) u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z730 15),Z4174,Z7584,(R u15 Z730 15)⟩,⟨Z1519,Z5144,Z1519,Z1519⟩,⟨(R u49 Z2511 49),(R Z5706 u126 126),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3272 63),(R Z6817 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3566,(R Z7105 u74 74),(R u65 Z34 65)⟩,⟨(R Z992 u24 24),Z4424,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨Z1885,(R (R Z5279 u38 38) u102 102),Z1885,Z1885⟩,⟨(R u49 Z2707 49),(R (R (R (R Z5816 u38 38) u102 102) u124 124) u126 126),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3745,(R Z7244 u82 82),(R Z295 u102 102)⟩,⟨Z1242,Z4640,Z1242,Z1242⟩,⟨Z2142,(R Z5407 u126 126),Z2142,Z2142⟩,⟨(R u49 Z2921 49),(R (R Z6294 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R Z3919 u90 90),(R (R Z7499 u24 24) u88 88),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1409,(R (R Z4872 u38 38) u102 102),Z1409,Z1409⟩,⟨Z2331,(R (R (R Z5555 u38 38) u90 90) u102 102),Z2331,Z2331⟩,⟨(R u127 Z3163 127),(R (R Z6744 u68 68) u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4214 u36 36),Z7691,(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5162 u38 38) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2536 113),Z5734,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3328,(R (R Z6876 u68 68) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,(R (R Z7147 u74 74) u108 108),(R u1 Z90 1)⟩,⟨Z1057,Z4482,Z1057,Z1057⟩,⟨(R Z2002 u40 40),(R (R Z5312 u124 124) u126 126),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2768,(R (R Z5957 u68 68) u74 74),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z335 79),Z3774,(R Z7289 u82 82),(R u79 Z335 79)⟩,⟨Z1293,(R Z4718 u126 126),Z1293,Z1293⟩,⟨Z2162,(R (R Z5455 u38 38) u102 102),Z2162,Z2162⟩,⟨Z2975,(R (R Z6394 u24 24) u88 88),Z2975,Z2975⟩⟩,⟨⟨(R u79 Z657 79),Z4004,(R (R Z7520 u24 24) u88 88),(R u79 Z657 79)⟩,⟨Z1479,Z5076,Z1479,Z1479⟩,⟨Z2361,(R (R (R Z5608 u36 36) u38 38) u102 102),Z2361,Z2361⟩,⟨Z3202,(R (R Z6763 u68 68) u82 82),Z3202,Z3202⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z4248 u124 124),Z7755,(R u79 (R u76 Z789 76) 79)⟩,⟨Z1659,(R (R Z5199 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2568 113),(R (R (R (R Z5759 u36 36) u38 38) u102 102) u124 124),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3397,(R (R Z6932 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3649,(R Z7176 u82 82),(R (R Z166 u12 12) u36 36)⟩,⟨Z1094,(R (R Z4520 u38 38) u102 102),Z1094,Z1094⟩,⟨(R u104 Z2076 104),Z5345,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 Z2823 63),(R (R Z6047 u24 24) u88 88),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z408 1),Z3831,Z7321,(R u1 Z408 1)⟩,⟨Z1311,(R Z4789 u36 36),Z1311,Z1311⟩,⟨Z2199,(R Z5505 u126 126),Z2199,Z2199⟩,⟨(R u63 Z3023 63),Z6607,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z695,Z4122,(R (R Z7544 u24 24) u88 88),Z695⟩,⟨Z1503,(R Z5111 u90 90),Z1503,Z1503⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5654 u38 38) u102 102),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R Z6792 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z886,Z4298,Z7852,Z886⟩,⟨Z1753,(R Z5231 u90 90),Z1753,Z1753⟩,⟨(R u113 Z2624 113),(R Z5779 u36 36),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,(R Z6987 u108 108),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3536,(R (R (R Z7086 u24 24) u74 74) u88 88),(R u65 Z21 65)⟩,⟨Z969,(R Z4392 u90 90),Z969,Z969⟩,⟨Z1808,Z5264,Z1808,Z1808⟩,⟨Z2686,(R (R Z5804 u38 38) u102 102),Z2686,Z2686⟩⟩,⟨⟨Z258,Z3718,(R (R (R Z7212 u24 24) u82 82) u88 88),Z258⟩,⟨Z1168,(R (R Z4600 u38 38) u102 102),Z1168,Z1168⟩,⟨Z2125,(R (R Z5383 u38 38) u102 102),Z2125,Z2125⟩,⟨Z2886,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z524 15),Z3876,(R (R Z7409 u24 24) u88 88),(R u15 Z524 15)⟩,⟨Z1390,Z4855,Z1390,Z1390⟩,⟨Z2295,(R Z5538 u90 90),Z2295,Z2295⟩,⟨Z3092,(R Z6727 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z735 15),(R Z4184 u124 124),Z7595,(R u15 Z735 15)⟩,⟨Z1534,(R Z5149 u36 36),Z1534,Z1534⟩,⟨(R u49 Z2524 49),(R Z5713 u36 36),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3299 127),(R Z6831 u68 68),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3577,(R Z7124 u74 74),(R u1 Z38 1)⟩,⟨(R (R Z1021 u68 68) u88 88),Z4450,(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z1894 u38 38),(R (R (R Z5283 u38 38) u102 102) u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2732 113),Z5824,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3756,(R Z7254 u82 82),(R Z299 u102 102)⟩,⟨Z1256,Z4656,Z1256,Z1256⟩,⟨Z2146,(R Z5419 u90 90),Z2146,Z2146⟩,⟨(R u113 Z2940 113),(R (R Z6351 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z618,Z3943,(R (R Z7503 u24 24) u88 88),Z618⟩,⟨(R u76 Z1426 76),(R Z4902 u126 126),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2343,(R Z5559 u90 90),Z2343,Z2343⟩,⟨(R Z3175 u126 126),(R (R Z6748 u68 68) u82 82),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4219 u38 38) u102 102),Z7695,(R u79 Z754 79)⟩,⟨(R Z1627 u24 24),Z5168,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2540 113),Z5744,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3352,(R Z6882 u68 68),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R Z7159 u74 74),(R u1 Z104 1)⟩,⟨Z1071,Z4492,Z1071,Z1071⟩,⟨(R u104 Z2009 104),Z5323,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R Z2778 u38 38),(R Z5991 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z344 79),Z3799,Z7296,(R u79 Z344 79)⟩,⟨Z1297,(R (R Z4732 u124 124) u126 126),Z1297,Z1297⟩,⟨Z2179,(R Z5465 u36 36),Z2179,Z2179⟩,⟨Z2981,Z6539,Z2981,Z2981⟩⟩,⟨⟨Z669,Z4018,(R (R Z7527 u24 24) u88 88),Z669⟩,⟨Z1483,Z5084,Z1483,Z1483⟩,⟨(R Z2370 u38 38),(R (R Z5615 u36 36) u124 124),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3235 63),(R Z6775 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4252 u126 126),(R Z7761 u108 108),(R u79 Z793 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5206 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),(R Z5764 u36 36),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3415,(R (R Z6947 u24 24) u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3666,(R Z7186 u82 82),(R u1 Z200 1)⟩,⟨(R Z1100 u24 24),Z4538,(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5356,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z2837 127),(R Z6083 u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3847,Z7340,(R u1 Z426 1)⟩,⟨Z1349,(R Z4797 u124 124),Z1349,Z1349⟩,⟨Z2229,(R (R Z5511 u36 36) u90 90),Z2229,Z2229⟩,⟨(R u63 Z3036 63),Z6623,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z711,(R Z4134 u90 90),(R (R Z7556 u24 24) u88 88),Z711⟩,⟨Z1507,Z5127,Z1507,Z1507⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5663 u36 36) u38 38) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3259 127),(R (R (R Z6796 u24 24) u68 68) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z917,(R Z4310 u126 126),Z917,Z917⟩,⟨(R Z1760 u102 102),(R Z5237 u36 36),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2635 113),(R (R (R Z5788 u36 36) u124 124) u126 126),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,(R (R (R Z7091 u24 24) u74 74) u88 88),(R u65 Z25 65)⟩,⟨Z974,(R Z4400 u90 90),Z974,Z974⟩,⟨Z1815,(R Z5270 u36 36),Z1815,Z1815⟩,⟨(R Z2695 u124 124),(R (R Z5808 u38 38) u102 102),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨Z275,Z3727,(R Z7218 u82 82),Z275⟩,⟨(R Z1177 u88 88),(R (R Z4608 u38 38) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2134,(R (R (R Z5388 u38 38) u102 102) u124 124),Z2134,Z2134⟩,⟨(R u104 Z2897 104),(R Z6199 u82 82),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3880,(R Z7481 u108 108),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1395,(R Z4862 u36 36),Z1395,Z1395⟩,⟨Z2317,(R (R Z5545 u36 36) u90 90),Z2317,Z2317⟩,⟨Z3124,(R (R (R (R Z6734 u24 24) u68 68) u74 74) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z742 79),(R Z4197 u90 90),(R Z7623 u108 108),(R u79 Z742 79)⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z5153 u36 36),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u113 Z2528 113),(R (R Z5717 u38 38) u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3318,(R Z6838 u68 68),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R Z7131 u74 74),(R u1 Z42 1)⟩,⟨Z1037,Z4460,Z1037,Z1037⟩,⟨Z1913,(R Z5296 u124 124),Z1913,Z1913⟩,⟨(R u113 Z2743 113),(R Z5849 u126 126),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3761,(R Z7264 u82 82),(R u15 Z308 15)⟩,⟨Z1274,(R Z4692 u126 126),Z1274,Z1274⟩,⟨Z2150,(R Z5424 u90 90),Z2150,Z2150⟩,⟨(R u113 Z2952 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z630 15),Z3982,(R (R Z7511 u24 24) u88 88),(R u15 Z630 15)⟩,⟨Z1447,(R Z5063 u36 36),Z1447,Z1447⟩,⟨Z2348,(R (R Z5571 u90 90) u126 126),Z2348,Z2348⟩,⟨Z3194,(R (R Z6752 u68 68) u82 82),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z762 15),Z4230,Z7722,(R u15 Z762 15)⟩,⟨(R Z1631 u24 24),(R Z5176 u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2544 49),(R Z5749 u126 126),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3372,(R (R Z6896 u74 74) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R (R Z7165 u74 74) u108 108),(R u65 Z128 65)⟩,⟨Z1076,Z4504,Z1076,Z1076⟩,⟨(R u104 Z2062 104),(R (R Z5330 u36 36) u90 90),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R Z2801 u126 126),(R (R Z6011 u68 68) u108 108),(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨Z364,Z3814,(R (R Z7310 u24 24) u88 88),Z364⟩,⟨Z1302,Z4764,Z1302,Z1302⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z5475 u38 38) u102 102),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2990,Z6559,Z2990,Z2990⟩⟩,⟨⟨Z682,Z4032,(R (R Z7531 u24 24) u88 88),Z682⟩,⟨Z1494,(R (R Z5093 u38 38) u102 102),Z1494,Z1494⟩,⟨Z2381,(R (R Z5622 u38 38) u102 102),Z2381,Z2381⟩,⟨(R u63 Z3241 63),(R Z6780 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4266,Z7767,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5212 u36 36),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2595 49),(R Z5770 u36 36),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3451,(R (R Z6951 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3682,(R Z7194 u82 82),(R u65 Z221 65)⟩,⟨Z1122,(R (R (R Z4554 u36 36) u38 38) u102 102),Z1122,Z1122⟩,⟨Z2084,(R (R Z5364 u38 38) u102 102),Z2084,Z2084⟩,⟨(R u127 Z2847 127),(R (R (R Z6115 u24 24) u74 74) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3858,Z7368,(R u65 Z450 65)⟩,⟨Z1362,(R Z4815 u90 90),Z1362,Z1362⟩,⟨(R Z2237 u108 108),(R Z5521 u90 90),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3061 127),Z6667,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z718 u74 74),Z4142,(R (R (R Z7560 u24 24) u88 88) u108 108),(R Z718 u74 74)⟩,⟨Z1511,Z5135,Z1511,Z1511⟩,⟨(R Z2475 u40 40),(R (R Z5673 u38 38) u102 102),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3264,(R (R (R Z6803 u24 24) u68 68) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z936,(R Z4372 u90 90),Z936,Z936⟩,⟨Z1782,(R Z5245 u124 124),Z1782,Z1782⟩,⟨Z2652,(R (R Z5792 u38 38) u102 102),Z2652,Z2652⟩,⟨Z3498,(R (R (R Z7048 u74 74) u82 82) u108 108),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3514,(R Z7066 u74 74),(R u1 Z7 1)⟩,⟨Z949,(R (R Z4383 u36 36) u90 90),Z949,Z949⟩,⟨(R Z1788 u36 36),Z5254,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2671 u36 36),(R (R Z5797 u38 38) u102 102),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3699,(R (R (R Z7204 u24 24) u82 82) u88 88),(R u65 Z233 65)⟩,⟨(R (R Z1128 u82 82) u88 88),(R (R Z4582 u36 36) u124 124),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2107,(R (R (R Z5373 u36 36) u38 38) u102 102),Z2107,Z2107⟩,⟨Z2859,(R Z6147 u74 74),Z2859,Z2859⟩⟩,⟨⟨(R Z480 u12 12),Z3863,(R (R Z7400 u24 24) u88 88),(R Z480 u12 12)⟩,⟨Z1370,(R (R Z4825 u90 90) u126 126),Z1370,Z1370⟩,⟨Z2245,(R (R Z5531 u90 90) u126 126),Z2245,Z2245⟩,⟨Z3079,Z6695,Z3079,Z3079⟩⟩,⟨⟨(R Z723 u74 74),Z4168,(R (R Z7565 u24 24) u88 88),(R Z723 u74 74)⟩,⟨Z1516,Z5141,Z1516,Z1516⟩,⟨(R u104 Z2495 104),Z5695,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3269 63),(R Z6810 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3560,(R Z7098 u74 74),(R u65 Z30 65)⟩,⟨Z985,(R (R Z4418 u90 90) u126 126),Z985,Z985⟩,⟨(R u104 Z1856 104),(R (R Z5276 u36 36) u126 126),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2700,(R (R (R Z5813 u38 38) u102 102) u126 126),Z2700,Z2700⟩⟩,⟨⟨Z287,Z3735,(R Z7235 u82 82),Z287⟩,⟨Z1236,(R (R (R Z4620 u38 38) u102 102) u126 126),Z1236,Z1236⟩,⟨Z2139,(R Z5402 u126 126),Z2139,Z2139⟩,⟨(R u49 Z2914 49),(R Z6223 u82 82),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u79 Z557 79),Z3886,(R (R (R Z7496 u24 24) u88 88) u108 108),(R u79 Z557 79)⟩,⟨Z1403,(R (R Z4868 u38 38) u102 102),Z1403,Z1403⟩,⟨Z2328,(R (R (R Z5552 u38 38) u90 90) u102 102),Z2328,Z2328⟩,⟨(R u63 Z3137 63),(R (R Z6739 u68 68) u74 74),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4206,Z7651,(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5159 u38 38) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),(R (R Z5722 u38 38) u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3325,(R Z6861 u68 68),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u74 74) u82 82),Z3596,(R (R Z7140 u74 74) u108 108),(R (R (R Z87 u68 68) u74 74) u82 82)⟩,⟨Z1051,Z4470,Z1051,Z1051⟩,⟨Z1977,Z5307,Z1977,Z1977⟩,⟨Z2755,(R Z5870 u126 126),Z2755,Z2755⟩⟩,⟨⟨(R u79 Z328 79),Z3769,(R (R Z7285 u82 82) u108 108),(R u79 Z328 79)⟩,⟨Z1287,Z4712,Z1287,Z1287⟩,⟨Z2155,Z5440,Z2155,Z2155⟩,⟨Z2961,(R (R (R Z6383 u24 24) u88 88) u108 108),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z647 79),Z3998,(R (R (R Z7517 u24 24) u88 88) u108 108),(R u79 Z647 79)⟩,⟨Z1470,(R Z5071 u124 124),Z1470,Z1470⟩,⟨Z2355,(R Z5598 u36 36),Z2355,Z2355⟩,⟨Z3199,(R (R Z6760 u68 68) u82 82),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z786 79),Z4242,Z7730,(R u79 Z786 79)⟩,⟨Z1655,Z5196,Z1655,Z1655⟩,⟨(R u49 Z2549 49),(R (R (R Z5756 u36 36) u38 38) u102 102),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,(R (R Z6912 u82 82) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3644,(R Z7173 u82 82),(R (R Z163 u12 12) u36 36)⟩,⟨Z1085,(R (R Z4517 u38 38) u102 102),Z1085,Z1085⟩,⟨(R u104 Z2073 104),(R Z5337 u90 90),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z2806,(R Z6035 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u104 Z383 104),Z3828,(R (R Z7317 u24 24) u88 88),(R u104 Z383 104)⟩,⟨Z1307,(R (R Z4775 u38 38) u102 102),Z1307,Z1307⟩,⟨Z2193,(R (R (R Z5480 u38 38) u102 102) u126 126),Z2193,Z2193⟩,⟨(R (R Z3016 u90 90) u126 126),Z6587,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨Z691,(R Z4044 u124 124),(R (R Z7538 u24 24) u88 88),Z691⟩,⟨Z1500,(R (R Z5105 u36 36) u90 90),Z1500,Z1500⟩,⟨(R (R Z2399 u102 102) u126 126),(R Z5650 u124 124),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u127 Z3250 127),(R Z6789 u68 68),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4282,Z7842,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1736 u36 36),(R (R (R Z5226 u38 38) u90 90) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2621 113),(R Z5775 u36 36),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3460,(R (R Z6957 u24 24) u88 88),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R (R (R Z7083 u24 24) u74 74) u88 88),(R u1 Z18 1)⟩,⟨Z965,(R (R (R Z4387 u38 38) u90 90) u102 102),Z965,Z965⟩,⟨Z1797,Z5260,Z1797,Z1797⟩,⟨Z2680,(R (R (R Z5801 u38 38) u102 102) u126 126),Z2680,Z2680⟩⟩,⟨⟨Z244,Z3706,(R (R (R Z7209 u24 24) u82 82) u88 88),Z244⟩,⟨(R Z1153 u24 24),(R (R Z4595 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2113,(R (R Z5380 u36 36) u124 124),Z2113,Z2113⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6163 u74 74),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z484,Z3873,(R (R (R Z7406 u24 24) u88 88) u108 108),Z484⟩,⟨Z1381,Z4846,Z1381,Z1381⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5535 u90 90),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3086,(R (R (R Z6717 u24 24) u68 68) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z731 15),Z4176,Z7585,(R u15 Z731 15)⟩,⟨Z1520,(R Z5146 u124 124),Z1520,Z1520⟩,⟨(R u49 Z2514 49),(R (R (R Z5708 u36 36) u38 38) u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3273 63),(R Z6826 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z35,Z3572,(R Z7106 u74 74),Z35⟩,⟨Z1005,Z4426,Z1005,Z1005⟩,⟨Z1886,(R (R Z5280 u38 38) u102 102),Z1886,Z1886⟩,⟨(R u49 Z2719 49),Z5819,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3746,(R Z7245 u82 82),(R Z296 u102 102)⟩,⟨Z1247,(R Z4644 u124 124),Z1247,Z1247⟩,⟨Z2143,(R Z5413 u124 124),Z2143,Z2143⟩,⟨(R u49 Z2926 49),(R (R Z6295 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108),Z3927,(R (R Z7500 u24 24) u88 88),(R (R u76 (R (R Z615 u68 68) u74 74) 76) u108 108)⟩,⟨Z1412,(R (R (R Z4874 u38 38) u102 102) u124 124),Z1412,Z1412⟩,⟨Z2339,(R (R (R Z5556 u38 38) u90 90) u102 102),Z2339,Z2339⟩,⟨(R u127 Z3164 127),(R (R Z6745 u68 68) u74 74),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4216 u36 36),(R Z7692 u108 108),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2537 113),(R Z5737 u126 126),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3342,(R (R Z6877 u68 68) u108 108),Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,(R Z7150 u74 74),(R u1 Z91 1)⟩,⟨Z1058,Z4484,Z1058,Z1058⟩,⟨(R u104 Z2004 104),(R Z5313 u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2771,(R (R Z5959 u68 68) u74 74),Z2771,Z2771⟩⟩,⟨⟨(R u79 Z340 79),Z3793,(R Z7290 u82 82),(R u79 Z340 79)⟩,⟨Z1294,(R Z4724 u124 124),Z1294,Z1294⟩,⟨Z2167,Z5458,Z2167,Z2167⟩,⟨Z2976,(R (R Z6395 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z658 79),Z4006,(R (R Z7521 u24 24) u88 88),(R u79 Z658 79)⟩,⟨Z1480,Z5077,Z1480,Z1480⟩,⟨Z2364,(R Z5610 u36 36),Z2364,Z2364⟩,⟨Z3203,(R (R (R Z6765 u24 24) u68 68) u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4249 u126 126),Z7757,(R u79 (R u76 Z790 76) 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5201,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2569 113),(R (R (R (R Z5760 u36 36) u38 38) u102 102) u126 126),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,Z6935,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3651,(R Z7177 u82 82),(R (R Z167 u12 12) u36 36)⟩,⟨Z1095,Z4522,Z1095,Z1095⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5350 u124 124),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u63 Z2824 63),Z6063,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u1 Z414 1),Z3832,Z7330,(R u1 Z414 1)⟩,⟨Z1314,(R (R Z4790 u38 38) u102 102),Z1314,Z1314⟩,⟨Z2204,(R Z5506 u124 124),Z2204,Z2204⟩,⟨(R u63 Z3024 63),(R Z6611 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z705,Z4124,(R (R Z7545 u24 24) u88 88),Z705⟩,⟨Z1504,(R Z5112 u90 90),Z1504,Z1504⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5659,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z887,Z4302,Z887,Z887⟩,⟨Z1754,(R Z5232 u90 90),Z1754,Z1754⟩,⟨(R u113 Z2632 113),(R Z5783 u36 36),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,Z6990,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3538,(R (R (R Z7087 u24 24) u74 74) u88 88),(R u65 Z22 65)⟩,⟨Z970,(R Z4394 u90 90),Z970,Z970⟩,⟨Z1812,(R Z5266 u124 124),Z1812,Z1812⟩,⟨Z2689,(R (R (R Z5805 u38 38) u102 102) u124 124),Z2689,Z2689⟩⟩,⟨⟨Z261,Z3719,(R (R (R Z7213 u24 24) u82 82) u88 88),Z261⟩,⟨Z1171,(R (R Z4602 u38 38) u102 102),Z1171,Z1171⟩,⟨Z2128,(R (R Z5384 u38 38) u102 102),Z2128,Z2128⟩,⟨(R u104 Z2888 104),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z530 15),Z3877,(R (R Z7410 u24 24) u88 88),(R u15 Z530 15)⟩,⟨Z1392,(R Z4858 u126 126),Z1392,Z1392⟩,⟨Z2300,(R (R Z5541 u90 90) u126 126),Z2300,Z2300⟩,⟨Z3093,(R (R (R Z6731 u68 68) u74 74) u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z737 15),(R Z4186 u126 126),Z7596,(R u15 Z737 15)⟩,⟨Z1540,(R Z5150 u36 36),Z1540,Z1540⟩,⟨(R u113 Z2525 113),(R Z5714 u36 36),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3300 127),(R Z6835 u68 68),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3578,(R Z7125 u74 74),(R u1 Z39 1)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),Z4454,(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R Z1896 u38 38),(R (R (R Z5284 u38 38) u102 102) u126 126),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2733 113),Z5828,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z300,Z3758,(R Z7255 u82 82),Z300⟩,⟨Z1259,(R Z4668 u124 124),Z1259,Z1259⟩,⟨Z2147,(R Z5420 u90 90),Z2147,Z2147⟩,⟨(R u113 Z2943 113),(R (R Z6355 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z619 15),Z3959,(R (R (R Z7507 u24 24) u88 88) u108 108),(R u15 Z619 15)⟩,⟨(R u76 Z1428 76),(R Z5059 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2344,(R Z5566 u90 90),Z2344,Z2344⟩,⟨Z3182,(R (R Z6749 u68 68) u82 82),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4220 u38 38) u102 102),Z7696,(R u79 Z757 79)⟩,⟨(R Z1628 u24 24),Z5172,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2541,(R Z5746 u126 126),Z2541,Z2541⟩,⟨Z3353,(R Z6883 u68 68),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z113,Z3620,(R Z7162 u74 74),Z113⟩,⟨Z1072,Z4494,Z1072,Z1072⟩,⟨(R u104 Z2010 104),(R Z5327 u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2783,(R Z5995 u68 68),Z2783,Z2783⟩⟩,⟨⟨(R u79 Z346 79),Z3800,Z7305,(R u79 Z346 79)⟩,⟨Z1298,(R Z4754 u90 90),Z1298,Z1298⟩,⟨(R Z2183 u108 108),(R Z5469 u36 36),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2983,Z6547,Z2983,Z2983⟩⟩,⟨⟨Z671,Z4022,(R (R Z7528 u24 24) u88 88),Z671⟩,⟨Z1490,(R Z5086 u124 124),Z1490,Z1490⟩,⟨Z2371,(R (R Z5618 u38 38) u102 102),Z2371,Z2371⟩,⟨(R u63 Z3237 63),(R Z6776 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z794 79),(R Z4258 u90 90),(R Z7762 u108 108),(R u79 Z794 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5207 u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2575 113),(R (R Z5766 u36 36) u124 124),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3417,(R (R Z6948 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3668,(R Z7187 u82 82),(R u1 Z201 1)⟩,⟨Z1110,Z4539,Z1110,Z1110⟩,⟨(R u104 Z2081 104),Z5359,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z2840 127),Z6091,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3848,Z7343,(R u65 Z446 65)⟩,⟨Z1350,(R Z4798 u126 126),Z1350,Z1350⟩,⟨Z2230,(R (R (R Z5512 u38 38) u90 90) u102 102),Z2230,Z2230⟩,⟨(R u63 Z3037 63),(R Z6655 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z712,(R Z4136 u90 90),(R (R (R Z7557 u24 24) u88 88) u108 108),Z712⟩,⟨Z1508,(R Z5128 u36 36),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5665 u36 36),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3260 127),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z922,(R Z4312 u126 126),Z922,Z922⟩,⟨(R Z1761 u102 102),(R (R Z5238 u38 38) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2636 113),(R (R Z5789 u38 38) u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3493,(R (R Z7040 u74 74) u82 82),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,(R (R (R Z7092 u24 24) u74 74) u88 88),(R u65 Z26 65)⟩,⟨Z978,(R Z4402 u90 90),Z978,Z978⟩,⟨Z1817,(R Z5271 u36 36),Z1817,Z1817⟩,⟨Z2696,(R (R (R Z5809 u38 38) u102 102) u124 124),Z2696,Z2696⟩⟩,⟨⟨Z276,Z3729,(R (R Z7222 u82 82) u108 108),Z276⟩,⟨(R Z1179 u88 88),(R (R Z4610 u38 38) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2135,(R (R (R Z5389 u38 38) u102 102) u126 126),Z2135,Z2135⟩,⟨(R u104 Z2899 104),(R Z6203 u82 82),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3881,(R (R Z7489 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1396,(R Z4863 u36 36),Z1396,Z1396⟩,⟨Z2318,(R (R Z5547 u36 36) u90 90),Z2318,Z2318⟩,⟨(R u63 Z3125 63),(R (R Z6735 u68 68) u74 74),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4198 u90 90),(R Z7626 u108 108),(R u79 Z743 79)⟩,⟨(R (R Z1551 u90 90) u126 126),(R (R Z5155 u36 36) u124 124),(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u113 Z2529 113),(R (R Z5718 u38 38) u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3319,(R Z6848 u68 68),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R (R Z7132 u74 74) u108 108),(R u1 Z43 1)⟩,⟨Z1045,(R Z4462 u124 124),Z1045,Z1045⟩,⟨(R Z1918 u102 102),(R Z5297 u126 126),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2744 113),Z5853,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3762,(R (R Z7278 u82 82) u108 108),(R u15 Z309 15)⟩,⟨(R Z1282 u90 90),Z4694,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2151,(R Z5427 u90 90),Z2151,Z2151⟩,⟨(R u113 Z2953 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z631 15),Z3984,(R (R Z7512 u24 24) u88 88),(R u15 Z631 15)⟩,⟨Z1452,(R (R Z5064 u38 38) u102 102),Z1452,Z1452⟩,⟨Z2349,(R Z5573 u90 90),Z2349,Z2349⟩,⟨Z3195,(R (R Z6753 u68 68) u82 82),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z766 15),Z4232,(R Z7723 u108 108),(R u15 Z766 15)⟩,⟨Z1644,(R Z5177 u126 126),Z1644,Z1644⟩,⟨(R u49 Z2545 49),(R Z5751 u126 126),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3373,(R Z6900 u74 74),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R (R Z7166 u74 74) u108 108),(R u65 Z129 65)⟩,⟨Z1081,(R Z4506 u124 124),Z1081,Z1081⟩,⟨(R u104 Z2063 104),(R (R (R Z5331 u38 38) u90 90) u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2802 u102 102),(R Z6015 u68 68),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R Z374 u24 24),Z3817,(R (R Z7311 u24 24) u88 88),(R Z374 u24 24)⟩,⟨Z1303,(R Z4767 u126 126),Z1303,Z1303⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R Z5476 u38 38) u102 102),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨(R (R Z3012 u124 124) u126 126),Z6563,(R (R Z3012 u124 124) u126 126),(R (R Z3012 u124 124) u126 126)⟩⟩,⟨⟨Z684,Z4034,(R (R (R Z7534 u24 24) u88 88) u108 108),Z684⟩,⟨Z1495,(R Z5101 u126 126),Z1495,Z1495⟩,⟨Z2387,(R (R (R Z5623 u38 38) u102 102) u124 124),Z2387,Z2387⟩,⟨(R u63 Z3244 63),(R Z6782 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4268,Z7768,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1712,(R (R Z5213 u38 38) u102 102),Z1712,Z1712⟩,⟨(R u49 Z2597 49),(R Z5771 u36 36),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3452,(R (R Z6953 u24 24) u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3684,(R (R Z7197 u82 82) u108 108),(R u65 Z225 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R (R Z4556 u36 36) u38 38) u102 102),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2095,Z5367,Z2095,Z2095⟩,⟨(R u127 Z2849 127),(R Z6119 u74 74),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3859,Z7375,(R u65 Z452 65)⟩,⟨Z1363,(R (R Z4816 u36 36) u90 90),Z1363,Z1363⟩,⟨(R Z2238 u108 108),(R (R Z5522 u36 36) u90 90),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3062 127),(R Z6675 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z719 u74 74),Z4146,(R (R Z7561 u24 24) u88 88),(R Z719 u74 74)⟩,⟨Z1512,(R Z5136 u124 124),Z1512,Z1512⟩,⟨Z2477,(R (R Z5676 u38 38) u102 102),Z2477,Z2477⟩,⟨(R u63 Z3265 63),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z937,(R Z4374 u90 90),Z937,Z937⟩,⟨Z1783,(R Z5246 u126 126),Z1783,Z1783⟩,⟨Z2658,(R (R Z5793 u38 38) u102 102),Z2658,Z2658⟩,⟨Z3500,(R (R Z7050 u74 74) u82 82),Z3500,Z3500⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32766 ok32766)
