import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s22337 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349106503696) (lf 57349) (lf 57349)) (node (lf 1564827) (lf 891817739512496148) (lf 1564827) (lf 1564827)) (node (lf 1053962173196812426) (lf 8117450174931155845132) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2039929)) (node (node (lf 7379382255801213173892) (lf 864786791604420654) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11142328850567594852366) (lf 860288695306485802) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 16711868617) (lf 945857082320945188) (lf 16711868617) (lf 16711868617)) (lf 2105535)) (node (node (lf 1204243) (lf 117661166649416) (lf 1204243) (lf 1204243)) (node (lf 66524816023605) (lf 127558315638888) (lf 66524816023605) (lf 66524816023605)) (node (lf 876579) (lf 1098981675520393272) (lf 876579) (lf 876579)) (lf 3326247)) (node (node (lf 10268876937) (lf 1004413776705437704) (lf 10268876937) (lf 10268876937)) (node (lf 97926090784102505085681668) (lf 666607514057605128) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040943819) (lf 3309923))) (node (node (node (lf 1409392645) (lf 7084369463003828371480) (lf 1409392645) (lf 1409392645)) (node (lf 12953329821) (lf 122606686879780) (lf 12953329821) (lf 12953329821)) (node (lf 16040714383) (lf 1044916484390027284) (lf 16040714383) (lf 16040714383)) (lf 16712114409)) (node (node (lf 13624500363) (lf 105558753935412) (lf 13624500363) (lf 13624500363)) (node (lf 32439284424723) (lf 1004403883919212594) (lf 32439284424723) (lf 32439284424723)) (node (lf 67626072694811) (lf 1044943972181000228) (lf 67626072694811) (lf 67626072694811)) (lf 8658034753)) (node (node (lf 46732801122323) (lf 13825114190) (lf 46732801122323) (lf 46732801122323)) (node (lf 32439015923739) (lf 1044942878508122180) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 8560199085085080240196) (lf 1876069) (lf 1876069)) (lf 3359035)) (node (node (lf 14698111115) (lf 122604942032908) (lf 14698111115) (lf 14698111115)) (node (lf 98531217821732469624815622) (lf 8560054936911655288840) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040911055) (lf 3342709))) (node (node (node (lf 2617319431) (lf 9298140881439586730008) (lf 2617319431) (lf 2617319431)) (node (lf 10847144907794593103878) (lf 115461539381284) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102158438002440724053245970) (lf 7748461254658811691028) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16846315739)) (node (node (lf 1140973575) (lf 16643981364) (lf 1140973575) (lf 1140973575)) (node (lf 64324987412517) (lf 105015978426424) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133398294605) (lf 7231952432688632627242) (lf 51133398294605) (lf 51133398294605)) (lf 3227913)) (node (node (lf 85771907383428) (lf 122606687084582) (lf 85771907383428) (lf 85771907383428)) (node (lf 105565801365660) (lf 1098987168514957382) (lf 105565801365660) (lf 105565801365660)) (lf 7047274567) (lf 3342661)) (node (node (lf 103914654638229) (lf 891817738975625228) (lf 103914654638229) (lf 103914654638229)) (node (lf 13490512069) (lf 9002677717688710758412) (lf 13490512069) (lf 13490512069)) (lf 16577880275) (lf 3539327))) (node (node (node (lf 13745036271623) (lf 109961632350236) (lf 13745036271623) (lf 13745036271623)) (node (lf 1400875) (lf 122608164323366) (lf 1400875) (lf 1400875)) (node (lf 64327135043605) (lf 9003056024455457079316) (lf 64327135043605) (lf 64327135043605)) (lf 17249050813)) (node (node (lf 9346855575561) (lf 105558754033728) (lf 9346855575561) (lf 9346855575561)) (node (lf 100617327796375) (lf 1099000916973879352) (lf 100617327796375) (lf 100617327796375)) (node (lf 138553297944732) (lf 8117513241818613563434) (lf 138553297944732) (lf 138553297944732)) (lf 3522841)) (node (node (lf 13745439023113) (lf 1004393985495842824) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441222253865320504) (lf 1098993770618060882) (lf 1441222253865320504) (lf 1441222253865320504)) (lf 13282160193960349040712) (lf 3195219)) (node (node (lf 270351) (lf 1098955282677751820) (lf 270351) (lf 270351)) (node (lf 1663051) (lf 9002812825677532119052) (lf 1663051) (lf 1663051)) (lf 1135043461982863588) (lf 819734300642934800)))) (node (node (node (node (lf 1106053) (lf 702645110390882328) (lf 1106053) (lf 1106053)) (node (lf 1826967) (lf 1004413777510744084) (lf 1826967) (lf 1826967)) (node (lf 51132458688525) (lf 9002902897670079692812) (lf 51132458688525) (lf 51132458688525)) (lf 70926621024313)) (node (node (lf 5033271307) (lf 11677630510) (lf 5033271307) (lf 5033271307)) (node (lf 16040452267) (lf 882798991828877354) (lf 16040452267) (lf 16040452267)) (node (lf 16644751560) (lf 107764756545572) (lf 16644751560) (lf 16644751560)) (lf 2056383)) (node (node (lf 5570453523) (lf 981897974504865868) (lf 5570453523) (lf 5570453523)) (node (lf 11511308765289750364184) (lf 891820491177246788) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1990885) (lf 9002893914660080746552) (lf 1990885) (lf 1990885)) (lf 3408175)) (node (node (lf 12416393353) (lf 1004423672310235144) (lf 12416393353) (lf 12416393353)) (node (lf 125357748953282) (lf 7748299118475156291592) (lf 125357748953282) (lf 125357748953282)) (lf 16913350884) (lf 3309929))) (node (node (node (lf 4630683653) (lf 105563317338136) (lf 4630683653) (lf 4630683653)) (node (lf 864779649611399312) (lf 122607492284452) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1687752) (lf 9002758786880050085908) (lf 1687752) (lf 1687752)) (lf 141303956185273)) (node (node (lf 42333143965709) (lf 1116998268757737524) (lf 42333143965709) (lf 42333143965709)) (node (lf 92487031319405306755432466) (lf 882803389875388466) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139091) (lf 1098993765584617508) (lf 138003542139091) (lf 138003542139091)) (lf 17249018049)) (node (node (lf 46732801187861) (lf 14630469716) (lf 46732801187861) (lf 46732801187861)) (node (lf 103916399583387) (lf 1098986069003329604) (lf 103916399583387) (lf 103916399583387)) (node (lf 7852564549) (lf 8560280149878373056580) (lf 7852564549) (lf 7852564549)) (lf 3375425)) (node (node (lf 51129237069837) (lf 765688908842614796) (lf 51129237069837) (lf 51129237069837)) (node (lf 118211393151111) (lf 1044938476770623496) (lf 118211393151111) (lf 118211393151111)) (lf 202318730371182) (lf 3506553))) (node (node (node (lf 4765048839) (lf 864776894657495068) (lf 4765048839) (lf 4765048839)) (node (lf 15503581351) (lf 122610311200804) (lf 15503581351) (lf 15503581351)) (node (lf 1089988771729391762) (lf 990895282047385620) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 68727732084829)) (node (node (lf 5301723143) (lf 109963377180726) (lf 5301723143) (lf 5301723143)) (node (lf 64325255864341) (lf 1004410481391730744) (lf 64325255864341) (lf 64325255864341)) (node (lf 68725718605853) (lf 8117396148228301717546) (lf 68725718605853) (lf 68725718605853)) (lf 3326221)) (node (node (lf 5838659603) (lf 122608834625599) (lf 5838659603) (lf 5838659603)) (node (lf 138551351550108) (lf 990902981514461258) (lf 138551351550108) (lf 138551351550108)) (lf 16577798375) (lf 3293511)) (node (node (lf 121508719763613) (lf 909804096918732812) (lf 121508719763613) (lf 121508719763613)) (node (lf 13490512009) (lf 882782497342259212) (lf 13490512009) (lf 13490512009)) (lf 16309182643) (lf 1335380))) (node (node (node (lf 9740205143286557491204) (lf 113260167282716) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 58827026554891) (lf 891817740720455718) (lf 58827026554891) (lf 58827026554891)) (node (lf 47834326425623) (lf 945849385739436068) (lf 47834326425623) (lf 47834326425623)) (lf 139104664395965)) (node (node (lf 79724190736521) (lf 12885590080) (lf 79724190736521) (lf 79724190736521)) (node (lf 9076653869361651925158) (lf 108864470483014) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778327) (lf 882808893003563058) (lf 778327) (lf 778327)) (lf 3440927)) (node (node (lf 31337759285257) (lf 860288693024784392) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559201) (lf 1098999268176199772) (lf 12953559201) (lf 12953559201)) (lf 16712016101) (lf 3424599)) (node (node (lf 188431) (lf 860278798225293332) (lf 188431) (lf 188431)) (node (lf 58829979639883) (lf 7453313345080875483148) (lf 58829979639883) (lf 58829979639883)) (lf 138555110105316) (lf 9664102416)))) (node (node (node (node (lf 1204359) (lf 783709901536215064) (lf 1204359) (lf 1204359)) (node (lf 2214830105) (lf 990873288258060308) (lf 2214830105) (lf 2214830105)) (node (lf 1695823) (lf 8560280119092047478796) (lf 1695823) (lf 1695823)) (lf 16712130805)) (node (node (lf 9597722763) (lf 100061195714612) (lf 9597722763) (lf 9597722763)) (node (lf 131403384971407) (lf 945860936517435434) (lf 131403384971407) (lf 131403384971407)) (node (lf 136353804779672) (lf 134153036005412) (lf 136353804779672) (lf 136353804779672)) (lf 1958111)) (node (node (lf 14161191059) (lf 688204) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 909834883244310596) (lf 136902151184567) (lf 136902151184567)) (node (lf 1990887) (lf 9003002001051137835064) (lf 1990887) (lf 1990887)) (lf 3195187)) (node (node (lf 6107389979) (lf 1098983321566609416) (lf 6107389979) (lf 6107389979)) (node (lf 125357547602052) (lf 882780298319003656) (lf 125357547602052) (lf 125357547602052)) (lf 16913350884) (lf 3375473))) (node (node (node (lf 13221568645) (lf 83568521478168) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 14966816804) (lf 1368227) (lf 1368227)) (node (lf 1638544) (lf 846774596413046804) (lf 1638544) (lf 1638544)) (lf 8389615707)) (node (node (lf 86321394720907) (lf 113255335444532) (lf 86321394720907) (lf 86321394720907)) (node (lf 1089973376620322978) (lf 1004413779524010034) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120410684874907) (lf 9002812839971183280166) (lf 120410684874907) (lf 120410684874907)) (lf 3219847)) (node (node (lf 83418980840616371454885892) (lf 119861129461846) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 9224227824150620029098) (lf 945864786217418822) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443580645) (lf 8560280153176907939914) (lf 16443580645) (lf 16443580645)) (lf 3506497)) (node (node (lf 10478164982626875817996) (lf 828739303625916428) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8486466154191170060422) (lf 8117513223126915891208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7986896947) (lf 3375485))) (node (node (node (lf 13355786375) (lf 7084369465202851627036) (lf 13355786375) (lf 13355786375)) (node (lf 1368201) (lf 134148203995172) (lf 1368201) (lf 1368201)) (node (lf 64327672045651) (lf 8560172037099036901396) (lf 64327672045651) (lf 64327672045651)) (lf 16980599029)) (node (node (lf 11745239183) (lf 12214501430) (lf 11745239183) (lf 11745239183)) (node (lf 31339772796967) (lf 1004418177973239864) (lf 31339772796967) (lf 31339772796967)) (node (lf 12839352759550854397980) (lf 891816091721449514) (lf 12839352759550854397980) (lf 12839352759550854397980)) (lf 3490065)) (node (node (lf 12282175639) (lf 630578720997998600) (lf 12282175639) (lf 12282175639)) (node (lf 516151) (lf 1044957722653294666) (lf 516151) (lf 516151)) (lf 16040911015) (lf 3244363)) (node (node (lf 121508719730829) (lf 1004418175020449804) (lf 121508719730829) (lf 121508719730829)) (node (lf 15638012101) (lf 1098955282677268492) (lf 15638012101) (lf 15638012101)) (lf 112434676557187077582389300) (lf 83572547584016))) (node (node (node (lf 10268778631) (lf 117658213859356) (lf 10268778631) (lf 10268778631)) (node (lf 1053937981793255562) (lf 1004418176765280294) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14430134471) (lf 882803388063301668) (lf 14430134471) (lf 14430134471)) (lf 1007711)) (node (node (lf 88520417976457) (lf 136352327729216) (lf 88520417976457) (lf 88520417976457)) (node (lf 1515577) (lf 115461540249682) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 9002893911361545863218) (lf 1827023) (lf 1827023)) (lf 3178789)) (node (node (lf 10330428900450345598984) (lf 882810539452432392) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 581699) (lf 1099005860212703327) (lf 581699) (lf 581699)) (lf 7449960523) (lf 3440987)) (node (node (lf 86441664369572614215221262) (lf 860288693830090772) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99739700883462732043010058) (lf 9002839847275296391180) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16712130803) (lf 9150449830861283524624)))) (node (node (node (node (lf 872488965) (lf 83568521281560) (lf 872488965) (lf 872488965)) (node (lf 4362346521) (lf 1044957719029415956) (lf 4362346521) (lf 4362346521)) (node (lf 13893198023) (lf 103364025417748) (lf 13893198023) (lf 13893198023)) (lf 16712130745)) (node (node (lf 11476787339) (lf 900822184887795764) (lf 11476787339) (lf 11476787339)) (node (lf 1581201) (lf 1044940128319766570) (lf 1581201) (lf 1581201)) (node (lf 67626206978131) (lf 990899676335603748) (lf 67626206978131) (lf 67626206978131)) (lf 2105473)) (node (node (lf 14161240211) (lf 14630469708) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 1004418178778546244) (lf 16711688377) (lf 16711688377)) (node (lf 1925283) (lf 1044943977818423366) (lf 1925283) (lf 1925283)) (lf 3359031)) (node (node (lf 14698127515) (lf 666609717040283660) (lf 14698127515) (lf 14698127515)) (node (lf 47834057990151) (lf 6789167505832317108232) (lf 47834057990151) (lf 47834057990151)) (lf 7584210991) (lf 3178869))) (node (node (node (lf 882786900221427845) (lf 9298086838244058185752) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1368103) (lf 108864469516324) (lf 1368103) (lf 1368103)) (node (lf 63228026216531) (lf 8560090972305744085012) (lf 63228026216531) (lf 63228026216531)) (lf 16980599027)) (node (node (lf 79174300680324) (lf 7516880948) (lf 79174300680324) (lf 79174300680324)) (node (lf 31339638579237) (lf 1044932977064927282) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956933029675162) (lf 6789203553321033809962) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3326211)) (node (node (lf 702645114753925252) (lf 16643981424) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115557187741) (lf 1004423676470984774) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443547845) (lf 9003056064037875679324) (lf 16443547845) (lf 16443547845)) (lf 3195205)) (node (node (lf 103914386186381) (lf 122608164110348) (lf 103914386186381) (lf 103914386186381)) (node (lf 40136939708425) (lf 6789068428839538032652) (lf 40136939708425) (lf 40136939708425)) (lf 16577896691) (lf 3383707))) (node (node (node (lf 13355901063) (lf 864776895999770652) (lf 13355901063) (lf 13355901063)) (node (lf 1515657) (lf 1004400584578973734) (lf 1515657) (lf 1515657)) (node (lf 64327135158293) (lf 8117513229723985657876) (lf 64327135158293) (lf 64327135158293)) (lf 139105067049149)) (node (node (lf 11745222791) (lf 981886979388637242) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 1044940129259290680) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053766813) (lf 7305793452179133595690) (lf 139103053766813) (lf 139103053766813)) (lf 3293461)) (node (node (lf 14429642887) (lf 1004384089891045384) (lf 14429642887) (lf 14429642887)) (node (lf 1564855) (lf 990907373118521426) (lf 1564855) (lf 1564855)) (lf 1908841) (lf 3359055)) (node (node (lf 8117414157133615939724) (lf 1044940126306500620) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1908937) (lf 6789167508031340363788) (lf 1908937) (lf 1908937)) (lf 112434676557187076642734132) (lf 6862891436130552741904))) (node (node (node (lf 13490004101) (lf 819750793317351470) (lf 13490004101) (lf 13490004101)) (node (lf 20133003276) (lf 1044957720237375526) (lf 20133003276) (lf 20133003276)) (node (lf 14430036119) (lf 103366441500708) (lf 14430036119) (lf 14430036119)) (lf 2105595)) (node (node (lf 1187981) (lf 109958679593032) (lf 1187981) (lf 1187981)) (node (lf 35737953558553) (lf 120958896300124) (lf 35737953558553) (lf 35737953558553)) (node (lf 942183) (lf 9002956961756329164850) (lf 942183) (lf 942183)) (lf 3326245)) (node (node (lf 10268893321) (lf 891787499385962504) (lf 10268893321) (lf 10268893321)) (node (lf 1630403) (lf 6789032397843495747592) (lf 1630403) (lf 1630403)) (lf 1958123) (lf 3277149)) (node (node (lf 1564833) (lf 122608164175892) (lf 1564833) (lf 1564833)) (node (lf 129207314800843) (lf 1044938477039058956) (lf 129207314800843) (lf 129207314800843)) (lf 16577880247) (lf 9664299024))))) (node (node (node (node (node (lf 155655) (lf 6715317487938654404632) (lf 155655) (lf 155655)) (node (lf 1826971) (lf 891794096455729172) (lf 1826971) (lf 1826971)) (node (lf 8634058124478159274122) (lf 8560172032700990390284) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 66528440393833)) (node (node (lf 1138699) (lf 95663149383726) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594819598) (lf 1004403883382341674) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430052505) (lf 990893079265738788) (lf 14430052505) (lf 14430052505)) (lf 2056439)) (node (node (lf 3422724115) (lf 119860189937736) (lf 3422724115) (lf 3422724115)) (node (lf 66524279119897) (lf 134153237921908) (lf 66524279119897) (lf 66524279119897)) (node (lf 106994141370981130044981282) (lf 7453367412465659838520) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391789)) (node (node (lf 12416393365) (lf 945860934235734024) (lf 12416393365) (lf 12416393365)) (node (lf 97926681079912863791333380) (lf 6567707497755597504520) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040943787) (lf 3342691))) (node (node (node (lf 2483134469) (lf 100065759117336) (lf 2483134469) (lf 2483134469)) (node (lf 10805780625) (lf 105014769303588) (lf 10805780625) (lf 10805780625)) (node (lf 131405532717199) (lf 1098959680723779604) (lf 131405532717199) (lf 131405532717199)) (lf 136905641238713)) (node (node (lf 7453250302387237781643) (lf 963875879145439284) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 63225878470707) (lf 105015978377266) (lf 63225878470707) (lf 63225878470707)) (node (lf 104576584825608357357961242) (lf 1098987168514752548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8657969217)) (node (node (lf 29139004497941) (lf 117661569302606) (lf 29139004497941) (lf 29139004497941)) (node (lf 11585104751532957843482) (lf 1044942872669577284) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7852597349) (lf 8117513256112264724548) (lf 7852597349) (lf 7852597349)) (lf 3391803)) (node (node (lf 14698373275) (lf 860278797688422412) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821735768159698950) (lf 9002812823478508863496) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16040911023) (lf 3252619))) (node (node (node (lf 4764803079) (lf 136349643374616) (lf 4764803079) (lf 4764803079)) (node (lf 10847144912192639614982) (lf 115455096930340) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 102158438020455122562727954) (lf 8117396136133673811988) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16846250203)) (node (node (lf 3154255887) (lf 864791189650931766) (lf 3154255887) (lf 3154255887)) (node (lf 64324987412501) (lf 122608164470840) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605909) (lf 7305739408983605051434) (lf 68725718605909) (lf 68725718605909)) (lf 3293449)) (node (node (lf 85772108734596) (lf 105014501302310) (lf 85772108734596) (lf 85772108734596)) (node (lf 138551351550138) (lf 1099000917913403462) (lf 138551351550138) (lf 138551351550138)) (lf 7047274535) (lf 3162439)) (node (node (lf 121506840682645) (lf 891789698409218060) (lf 121506840682645) (lf 121506840682645)) (node (lf 110514274869385) (lf 801717702841630732) (lf 110514274869385) (lf 110514274869385)) (lf 16577880243) (lf 11678277678))) (node (node (node (lf 40133852274697) (lf 85767544733724) (lf 40133852274697) (lf 40133852274697)) (node (lf 3959808043) (lf 882810541465698342) (lf 3959808043) (lf 3959808043)) (node (lf 12544308438262509879364) (lf 103365233393700) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 141304224522429)) (node (node (lf 18143082815497) (lf 12885524544) (lf 18143082815497) (lf 18143082815497)) (node (lf 135801968418983) (lf 107764958855236) (lf 135801968418983) (lf 135801968418983)) (node (lf 16913244316) (lf 9003001993354556440618) (lf 16913244316) (lf 16913244316)) (lf 3490077)) (node (node (lf 31337759301653) (lf 860280996443275272) (lf 31337759301653) (lf 31337759301653)) (node (lf 11806492703664705568800) (lf 1099000918718709842) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 13282196222757368004680) (lf 3277139)) (node (node (lf 778273) (lf 1099000914021089292) (lf 778273) (lf 778273)) (node (lf 50033081294923) (lf 846777894411108364) (lf 50033081294923) (lf 50033081294923)) (lf 138555110105330) (lf 864770297587728400)))) (node (node (node (node (lf 1138821) (lf 85772107743256) (lf 1138821) (lf 1138821)) (node (lf 1564815) (lf 945860935041040404) (lf 1564815) (lf 1564815)) (node (lf 51132458639373) (lf 8560199054298754662412) (lf 51132458639373) (lf 51132458639373)) (lf 13872528070710259515448)) (node (node (lf 2885804043) (lf 837769590141796404) (lf 2885804043) (lf 2885804043)) (node (lf 11745419407) (lf 1004410480452206634) (lf 11745419407) (lf 11745419407)) (node (lf 14362935448) (lf 111063291478052) (lf 14362935448) (lf 14362935448)) (lf 2023663)) (node (node (lf 10134659219) (lf 13825065036) (lf 10134659219) (lf 10134659219)) (node (lf 11511308769138242387992) (lf 891820484734795844) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 1876163) (lf 8117477220718175928376) (lf 1876163) (lf 1876163)) (lf 3440943)) (node (node (lf 6789122479188201341064) (lf 1044940126038065160) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 109964384813188) (lf 9002677715489687502856) (lf 109964384813188) (lf 109964384813188)) (lf 16913350884) (lf 3342697))) (node (node (node (lf 4630814725) (lf 9150449835259330035736) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 105015708942372) (lf 303139) (lf 303139)) (node (lf 13826064528) (lf 6789167512429386874900) (lf 13826064528) (lf 13826064528)) (lf 17249018041)) (node (node (lf 5167521805) (lf 13422362676) (lf 5167521805) (lf 5167521805)) (node (lf 102816619585683) (lf 1004410480989077554) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439131) (lf 1098999263142838308) (lf 121510733439131) (lf 121510733439131)) (lf 141304157634752)) (node (node (lf 83417800140907063963435012) (lf 1117012562409111636) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138001394393259) (lf 1099000917779185732) (lf 138001394393259) (lf 138001394393259)) (node (lf 7852564517) (lf 9003002007648207601732) (lf 7852564517) (lf 7852564517)) (lf 3408193)) (node (node (lf 51129505521677) (lf 860285394758287372) (lf 51129505521677) (lf 51129505521677)) (node (lf 8486466157489772093634) (lf 7748515291257270468616) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 1990771) (lf 3539321))) (node (node (node (lf 9597689991) (lf 85767544537116) (lf 9597689991) (lf 9597689991)) (node (lf 12282290311) (lf 127556167467044) (lf 12282290311) (lf 12282290311)) (node (lf 1089990970752647314) (lf 1098981673104474132) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 70926889558109)) (node (node (lf 5301985295) (lf 100061195894838) (lf 5301985295) (lf 5301985295)) (node (lf 64324987297813) (lf 891817741928415288) (lf 64324987297813) (lf 64324987297813)) (node (lf 51132995575837) (lf 8560118005998136262698) (lf 51132995575837) (lf 51132995575837)) (lf 3375377)) (node (node (lf 5838921751) (lf 122609640030271) (lf 5838921751) (lf 5838921751)) (node (lf 1564735) (lf 990902975072010314) (lf 1564735) (lf 1564735)) (lf 15638257863) (lf 3342663)) (node (node (lf 103914386137229) (lf 1004413776973873164) (lf 103914386137229) (lf 103914386137229)) (node (lf 15638012103) (lf 909804095509135372) (lf 15638012103) (lf 15638012103)) (lf 2007157) (lf 684626311687372816))) (node (node (node (lf 9740205143287027277830) (lf 981870486714220572) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 102816082649227) (lf 1004411579695415334) (lf 102816082649227) (lf 102816082649227)) (node (lf 12618104422856248672326) (lf 1098971775351734308) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 16980353213)) (node (node (lf 9731956877) (lf 117660629778496) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 122608835592262) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778319) (lf 909830490767835186) (lf 778319) (lf 778319)) (lf 3473695)) (node (node (lf 31338296188937) (lf 828737104602660872) (lf 31338296188937) (lf 31338296188937)) (node (lf 17248559293) (lf 1098999263142862940) (lf 17248559293) (lf 17248559293)) (lf 16712016073) (lf 3490135)) (node (node (lf 778263) (lf 1004393986301149204) (lf 778263) (lf 778263)) (node (lf 50033081278475) (lf 7748461250260765179916) (lf 50033081278475) (lf 50033081278475)) (lf 8121147479) (lf 7084369458605781860368)))) (node (node (node (node (lf 1204363) (lf 819738698689445912) (lf 1204363) (lf 1204363)) (node (lf 2214830097) (lf 1004423673115541524) (lf 2214830097) (lf 2214830097)) (node (lf 61028197556295) (lf 9003001976861882023948) (lf 61028197556295) (lf 61028197556295)) (lf 136905775554745)) (node (node (lf 10403029131) (lf 12214255668) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 1004418177033715754) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16644636824) (lf 891820483057057828) (lf 16644636824) (lf 16644636824)) (lf 1958079)) (node (node (lf 12013723795) (lf 7516880972) (lf 12013723795) (lf 12013723795)) (node (lf 12416639129) (lf 1004413780731969604) (lf 12416639129) (lf 12416639129)) (node (lf 1892515) (lf 891820490975920196) (lf 1892515) (lf 1892515)) (lf 3277107)) (node (node (lf 10537361555) (lf 1098953083654496264) (lf 10537361555) (lf 10537361555)) (node (lf 1630279) (lf 891787497707962376) (lf 1630279) (lf 1630279)) (lf 2064612) (lf 3457393))) (node (node (node (lf 10000375941) (lf 10201169944) (lf 10000375941) (lf 10000375941)) (node (lf 1400995) (lf 107764957872164) (lf 1400995) (lf 1400995)) (node (lf 1728595) (lf 7231925398996240449556) (lf 1728595) (lf 1728595)) (lf 8389615675)) (node (node (lf 86321394720901) (lf 13825065012) (lf 86321394720901) (lf 86321394720901)) (node (lf 1089971177395601554) (lf 1004418177570586674) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 138003407855771) (lf 7748515307749944885286) (lf 138003407855771) (lf 138003407855771)) (lf 3260675)) (node (node (lf 83418980840616371656237060) (lf 14362214486) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9224227824150620029082) (lf 945864779774967878) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638241477) (lf 8560280157574954451026) (lf 15638241477) (lf 15638241477)) (lf 3522881)) (node (node (lf 86322065875085) (lf 1004403881369075724) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 9002956938666584981512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 8255332435) (lf 3416479))) (node (node (node (lf 11208351879) (lf 819740899725983772) (lf 11208351879) (lf 11208351879)) (node (lf 1908903) (lf 134155384815652) (lf 1908903) (lf 1908903)) (node (lf 51132995624981) (lf 9002893894868871446548) (lf 51132995624981) (lf 51132995624981)) (lf 139105067245789)) (node (node (lf 13892722831) (lf 136351656640566) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796951) (lf 990896933730746424) (lf 31339772796951) (lf 31339772796951)) (node (lf 12839492372788973043740) (lf 990895283523780650) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3522833)) (node (node (lf 14429659287) (lf 1004379691844468744) (lf 14429659287) (lf 14429659287)) (node (lf 516143) (lf 1098989372571549770) (lf 516143) (lf 516143)) (lf 16577781959) (lf 3260747)) (node (node (lf 6936696433977169445004) (lf 990896930777956364) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13490495625) (lf 6789149493632830849036) (lf 13490495625) (lf 13490495625)) (lf 112434676557187077582258228) (lf 9150269686876188377104))) (node (node (node (lf 13490004103) (lf 119857237147676) (lf 13490004103) (lf 13490004103)) (node (lf 1053944578863022218) (lf 990896932522786854) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16577650899) (lf 891810587452260388) (lf 16577650899) (lf 16577650899)) (lf 974959)) (node (node (lf 9731940489) (lf 109956800544840) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558581) (lf 115461338161234) (lf 35737953558581) (lf 35737953558581)) (node (lf 843877) (lf 8117459203021131530290) (lf 843877) (lf 843877)) (lf 3195173)) (node (node (lf 84122774184073) (lf 882780300131205128) (lf 84122774184073) (lf 84122774184073)) (node (lf 614467) (lf 1099005867393450088) (lf 614467) (lf 614467)) (lf 8255266891) (lf 3490139)) (node (node (lf 1319067) (lf 1004403881905946644) (lf 1319067) (lf 1319067)) (node (lf 99740291179273090748661770) (lf 882808890453426188) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16712130791) (lf 900799095412162576)))) (node (node (node (node (lf 1409359877) (lf 10200973336) (lf 1409359877) (lf 1409359877)) (node (lf 4362346513) (lf 1098983322371915796) (lf 4362346513) (lf 4362346513)) (node (lf 16040714443) (lf 882786895388770324) (lf 16040714443) (lf 16040714443)) (lf 141303956283625)) (node (node (lf 13624270987) (lf 102260219002932) (lf 13624270987) (lf 13624270987)) (node (lf 12886327440) (lf 1098983323848310826) (lf 12886327440) (lf 12886327440)) (node (lf 67626206978123) (lf 1044942872669356068) (lf 67626206978123) (lf 67626206978123)) (lf 8658067577)) (node (node (lf 14161436819) (lf 917580) (lf 14161436819) (lf 14161436819)) (node (lf 16711622809) (lf 990899682979577924) (lf 16711622809) (lf 16711622809)) (node (lf 1990851) (lf 1098989372370223178) (lf 1990851) (lf 1990851)) (lf 3424567)) (node (node (lf 12550627475) (lf 1004384090159480844) (lf 12550627475) (lf 12550627475)) (node (lf 98531217821735768226848834) (lf 846770197561163784) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 7449960527) (lf 3195253))) (node (node (node (lf 1105927) (lf 10201235480) (lf 1105927) (lf 1105927)) (node (lf 30239724199943) (lf 122608834625572) (lf 30239724199943) (lf 30239724199943)) (node (lf 50033618214931) (lf 9002812830075578630164) (lf 50033618214931) (lf 50033618214931)) (lf 16980599019)) (node (node (lf 85771571798154) (lf 14362001460) (lf 85771571798154) (lf 85771571798154)) (node (lf 31339638579221) (lf 1044957721042681906) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956933029609626) (lf 8117369126630537445418) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3350935)) (node (node (lf 702645114753925252) (lf 105012756471820) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 139101174472891) (lf 1044943978019749958) (lf 139101174472891) (lf 139101174472891)) (lf 1892455) (lf 3227973)) (node (node (lf 121506572230797) (lf 882810539720867852) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259986953) (lf 7231790286609372577804) (lf 57729259986953) (lf 57729259986953)) (lf 16846332147) (lf 3441023))) (node (node (node (lf 13356032135) (lf 105563585773596) (lf 13356032135) (lf 13356032135)) (node (lf 1908921) (lf 860288695038050342) (lf 1908921) (lf 1908921)) (node (lf 64327672045637) (lf 8560235087493820203028) (lf 64327672045637) (lf 64327672045637)) (lf 17249050869)) (node (node (lf 13892706439) (lf 12482936890) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957911) (lf 1044957721445335096) (lf 101717107957911) (lf 101717107957911)) (node (lf 16913244378) (lf 8117450191423830261802) (lf 16913244378) (lf 16913244378)) (lf 3326229)) (node (node (lf 14429905047) (lf 105012487553032) (lf 14429905047) (lf 14429905047)) (node (lf 1564847) (lf 1004423677276291154) (lf 1564847) (lf 1564847)) (lf 66527500755017) (lf 3408207)) (node (node (lf 8117414155484147122316) (lf 1044912086343999500) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1646729) (lf 6789203536828359393292) (lf 1646729) (lf 1646729)) (lf 139104933028083) (lf 7379400270195359711248))) (node (node (node (lf 10268844169) (lf 864786790262145070) (lf 10268844169) (lf 10268844169)) (node (lf 20132954124) (lf 1098983323579875366) (lf 20132954124) (lf 20132954124)) (node (lf 16577650839) (lf 882806686598234148) (lf 16577650839) (lf 16577650839)) (lf 2105591)) (node (node (lf 10805715081) (lf 927851480038883400) (lf 10805715081) (lf 10805715081)) (node (lf 66524816023607) (lf 122610311987292) (lf 66524816023607) (lf 66524816023607)) (node (lf 843843) (lf 9003001997752602951730) (lf 843843) (lf 843843)) (lf 3162407)) (node (node (lf 12416393367) (lf 1004411577682149384) (lf 12416393367) (lf 12416393367)) (node (lf 1663171) (lf 7231754255613330292744) (lf 1663171) (lf 1663171)) (lf 2056427) (lf 3318163)) (node (node (lf 1826977) (lf 882810540257738772) (lf 1826977) (lf 1826977)) (node (lf 1053962173398212802) (lf 1098981672567603212) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16577781943) (lf 9664364560))))) (node (node (node (node (node (lf 286739) (lf 7084252369413516525592) (lf 286739) (lf 286739)) (node (lf 1237135) (lf 1004411578487455764) (lf 1237135) (lf 1237135)) (node (lf 51132458688581) (lf 9002893890470824935436) (lf 51132458688581) (lf 51132458688581)) (lf 70926621122665)) (node (node (lf 1812045835) (lf 11677564974) (lf 1812045835) (lf 1812045835)) (node (lf 11745452199) (lf 105015978311722) (lf 11745452199) (lf 11745452199)) (node (lf 16711868569) (lf 1044936275599491108) (lf 16711868569) (lf 16711868569)) (lf 2056431)) (node (node (lf 5570207763) (lf 13422690376) (lf 5570207763) (lf 5570207763)) (node (lf 66524816023577) (lf 134153036005471) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892581) (lf 7748515317645549535288) (lf 1892581) (lf 1892581)) (lf 3457325)) (node (node (lf 10805780617) (lf 1004418174752014344) (lf 10805780617) (lf 10805780617)) (node (lf 97926681115941660810297348) (lf 6789068426640514777096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16846250155) (lf 3178857))) (node (node (node (lf 4630618117) (lf 9150404799263056248856) (lf 4630618117) (lf 4630618117)) (node (lf 12953329817) (lf 122606955348004) (lf 12953329817) (lf 12953329817)) (node (lf 8781650092016033906830) (lf 7231871355800711905300) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712114361)) (node (node (lf 1155085) (lf 981890277923356724) (lf 1155085) (lf 1155085)) (node (lf 92484965266054652776169490) (lf 122608164421682) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 104576584825608357357895706) (lf 990902974870536228) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17249050873)) (node (node (lf 46731190542357) (lf 119860592590926) (lf 46731190542357) (lf 46731190542357)) (node (lf 103916399648939) (lf 1044957722250641476) (lf 103916399648939) (lf 103916399648939)) (node (lf 7047258181) (lf 8560235113882099269700) (lf 7047258181) (lf 7047258181)) (lf 3522875)) (node (node (lf 8043618171440365453450) (lf 1004393985764278284) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 118211393167559) (lf 882808890184990728) (lf 118211393167559) (lf 118211393167559)) (lf 16040714415) (lf 3375481))) (node (node (node (lf 2617368583) (lf 138548666662936) (lf 2617368583) (lf 2617368583)) (node (lf 12282355879) (lf 122609640030244) (lf 12282355879) (lf 12282355879)) (node (lf 1089990970954113218) (lf 8560117993903508357140) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16846119099)) (node (node (lf 5301739535) (lf 105565330604086) (lf 5301739535) (lf 5301739535)) (node (lf 31339638464533) (lf 882810542673657912) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398294557) (lf 7453313361573549899818) (lf 51133398294557) (lf 51133398294557)) (lf 3326217)) (node (node (lf 3691192343) (lf 122608700391487) (lf 3691192343) (lf 3691192343)) (node (lf 1135012671898730652) (lf 945866978798223434) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 6912794663) (lf 3211591)) (node (node (lf 103914654638221) (lf 1004411577950584844) (lf 103914654638221) (lf 103914654638221)) (node (lf 1646791) (lf 828739301008506892) (lf 1646791) (lf 1646791)) (lf 16846315731) (lf 1335372))) (node (node (node (lf 9739988966106397196292) (lf 981870486714155036) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 32438747488267) (lf 882796792805621798) (lf 32438747488267) (lf 32438747488267)) (node (lf 1761367) (lf 828755793682972708) (lf 1761367) (lf 1761367)) (lf 16980549853)) (node (node (lf 1224996691971784716) (lf 927847081992372288) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135801968418967) (lf 107764756766788) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826911) (lf 846777896961245234) (lf 1826911) (lf 1826911)) (lf 3522845)) (node (node (lf 18143619751945) (lf 801715506838388744) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441222253865320480) (lf 1044956066809110620) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 13282196226605860028488) (lf 3490133)) (node (node (lf 221199) (lf 105013292859412) (lf 221199) (lf 221199)) (node (lf 58829174317131) (lf 7231952416195958210572) (lf 58829174317131) (lf 58829174317131)) (lf 136355885498596) (lf 79169937899536)))) (node (node (node (node (lf 1204357) (lf 702645112269930520) (lf 1204357) (lf 1204357)) (node (lf 8191210140627507527822) (lf 945837291984273428) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1495237412451287052) (lf 8117513225325939146764) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 13872528070710259417144)) (node (node (lf 5033287691) (lf 864791188308672564) (lf 5033287691) (lf 5033287691)) (node (lf 16040452263) (lf 891817740988891178) (lf 16040452263) (lf 16040452263)) (node (lf 16644751512) (lf 120958896275492) (lf 16644751512) (lf 16644751512)) (lf 2023647)) (node (node (lf 10403094675) (lf 117653516222540) (lf 10403094675) (lf 10403094675)) (node (lf 12953526455) (lf 1004411581708681284) (lf 12953526455) (lf 12953526455)) (node (lf 1876131) (lf 8117513249515194957880) (lf 1876131) (lf 1876131)) (lf 3506479)) (node (node (lf 3959660571) (lf 1044909887320743944) (lf 3959660571) (lf 3959660571)) (node (lf 1026930679425286276) (lf 801715503818375176) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1917156) (lf 3506539))) (node (node (node (lf 9463472261) (lf 900803493458673688) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 122607894986788) (lf 319523) (lf 319523)) (node (lf 1687696) (lf 9002776801278559600660) (lf 1687696) (lf 1687696)) (lf 16712016057)) (node (node (lf 5167620109) (lf 5637767220) (lf 5167620109) (lf 5167620109)) (node (lf 133603213631667) (lf 891817741525762098) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510733373595) (lf 1099005860212703268) (lf 121510733373595) (lf 121510733373595)) (lf 3162371)) (node (node (lf 83418980732527781374738436) (lf 917588) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 102816351084699) (lf 909835982755938374) (lf 102816351084699) (lf 102816351084699)) (node (lf 6778560549) (lf 9003056050843736145988) (lf 6778560549) (lf 6778560549)) (lf 3440961)) (node (node (lf 51129237020685) (lf 801717705861644300) (lf 51129237020685) (lf 51129237020685)) (node (lf 7896134315035445444742) (lf 8117450172732132589576) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7852679251) (lf 3187075))) (node (node (node (lf 10134560903) (lf 10469408796) (lf 10134560903) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 127558314950692) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8929206034056095482002) (lf 7748515297854340235284) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 14020102025499227619420)) (node (node (lf 9731956875) (lf 12214435894) (lf 9731956875) (lf 9731956875)) (node (lf 11363716797751741530132) (lf 1004411580903374904) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 68725718556701) (lf 9002839863767970807850) (lf 68725718556701) (lf 68725718556701)) (lf 3440913)) (node (node (lf 10268893331) (lf 127558314950719) (lf 10268893331) (lf 10268893331)) (node (lf 532543) (lf 1004423676739420234) (lf 532543) (lf 532543)) (lf 15638257831) (lf 3162443)) (node (node (lf 121506572181645) (lf 945860934504169484) (lf 121506572181645) (lf 121506572181645)) (node (lf 13490512009) (lf 990868890009763852) (lf 13490512009) (lf 13490512009)) (lf 66528305913909) (lf 6715299469142098378768))) (node (node (node (lf 9740205143287027277828) (lf 10469670940) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 837765199679471754) (lf 1004413778718703654) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12618104422856248672278) (lf 828760191729549348) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 9445872513900345000124)) (node (node (lf 9731956873) (lf 119859653066816) (lf 9731956873) (lf 9731956873)) (node (lf 9076653869361651826838) (lf 111063291650122) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827035) (lf 990895284060651570) (lf 1827035) (lf 1827035)) (lf 3490079)) (node (node (lf 10330320810210796666888) (lf 1004403881100640264) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9445602264933595545760) (lf 1099000919389798492) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1117020816129425608) (lf 3539287)) (node (node (lf 516111) (lf 1004396185324437524) (lf 516111) (lf 516111)) (node (lf 58829174300683) (lf 8117396131735627300876) (lf 58829174300683) (lf 58829174300683)) (lf 8121147447) (lf 9150404794865009737744)))) (node (node (node (node (lf 7158066364012550996100) (lf 837753097467363352) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 1044940126843371540) (lf 4362346525) (lf 4362346525)) (node (lf 43435743043599) (lf 801722100888141844) (lf 43435743043599) (lf 43435743043599)) (lf 16712130793)) (node (node (lf 11476770955) (lf 1116992771199516724) (lf 11476770955) (lf 11476770955)) (node (lf 1581231) (lf 990896932791222314) (lf 1581231) (lf 1581231)) (node (lf 1794139) (lf 909834881834975268) (lf 1794139) (lf 1794139)) (lf 1827007)) (node (node (lf 14161207443) (lf 981902372551442508) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 945863686705791044) (lf 16711622839) (lf 16711622839)) (node (lf 1990891) (lf 1044942878306795588) (lf 1990891) (lf 1990891)) (lf 3309875)) (node (node (lf 10537361547) (lf 1099000913752653832) (lf 10537361547) (lf 10537361547)) (node (lf 47834058006599) (lf 1044909887320260616) (lf 47834058006599) (lf 47834058006599)) (lf 1957999) (lf 3482023))) (node (node (node (lf 13221601413) (lf 1134990677303197720) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 107758515421220) (lf 1466531) (lf 1466531)) (node (lf 50033618231379) (lf 7305712375291212873748) (lf 50033618231379) (lf 50033618231379)) (lf 8255332411)) (node (node (lf 702640716170477700) (lf 119852807913524) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1089973376418857106) (lf 1004423675128807474) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 9224371956933029675210) (lf 9002893904764476096550) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3285391)) (node (node (lf 86321931657363) (lf 14630649946) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227824150619963546) (lf 1004418178912763974) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2007269) (lf 9003002015344788996178) (lf 2007269) (lf 2007269)) (lf 3547567)) (node (node (lf 103914386186389) (lf 105015978065932) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646665) (lf 9003001974662858768392) (lf 1646665) (lf 1646665)) (lf 8255332403) (lf 3539325))) (node (node (node (lf 13355835527) (lf 100066027552796) (lf 13355835527) (lf 13355835527)) (node (lf 12416508041) (lf 1004396186532397094) (lf 12416508041) (lf 12416508041)) (node (lf 64327135158341) (lf 9002902902068126203924) (lf 64327135158341) (lf 64327135158341)) (lf 16980599005)) (node (node (lf 11745222795) (lf 864793388674187322) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 990893079467360312) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12839492372788972978204) (lf 1044938479052324906) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 3178773)) (node (node (lf 12282159251) (lf 860268901815189512) (lf 12282159251) (lf 12282159251)) (node (lf 1581247) (lf 1098989367538212938) (lf 1581247) (lf 1581247)) (lf 16577781927) (lf 3293515)) (node (node (lf 8117288054694580748428) (lf 990868890211549196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15638012101) (lf 846767998806310924) (lf 15638012101) (lf 15638012101)) (lf 112434528969722038816768052) (lf 6420169578360718196752))) (node (node (node (lf 84122371432581) (lf 10469900316) (lf 84122371432581) (lf 84122371432581)) (node (lf 8633913991695749628042) (lf 1004423674323501094) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430134423) (lf 1044932977064558628) (lf 14430134423) (lf 14430134423)) (lf 909407)) (node (node (lf 9731940489) (lf 981894675969966152) (lf 9731940489) (lf 9731940489)) (node (lf 31339772813337) (lf 122609640898642) (lf 31339772813337) (lf 31339772813337)) (node (lf 942181) (lf 9002902918560800620594) (lf 942181) (lf 942181)) (lf 3260709)) (node (node (lf 101715094462613) (lf 1004410478170505224) (lf 101715094462613) (lf 101715094462613)) (node (lf 680003) (lf 5460866824533992112136) (lf 680003) (lf 680003)) (lf 7181262891) (lf 3539291)) (node (node (lf 1319063) (lf 105015978131476) (lf 1319063) (lf 1319063)) (node (lf 99740291233316286277107722) (lf 945859285236727820) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 16712130775) (lf 109960827043856)))) (node (node (node (node (lf 2483101701) (lf 83570400329752) (lf 2483101701) (lf 2483101701)) (node (lf 10805813401) (lf 1099000914557960212) (lf 10805813401) (lf 10805813401)) (node (lf 13893197967) (lf 891794094777729044) (lf 13893197967) (lf 13893197967)) (lf 17249018101)) (node (node (lf 11476885643) (lf 12482723892) (lf 11476885643) (lf 11476885643)) (node (lf 1466419) (lf 1098971775352168490) (lf 1466419) (lf 1466419)) (node (lf 51133398212635) (lf 1098986069003108388) (lf 51133398212635) (lf 51133398212635)) (lf 8658067569)) (node (node (lf 1220629) (lf 16643981388) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780440) (lf 990899676537126980) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1990819) (lf 1098999267974873180) (lf 1990819) (lf 1990819)) (lf 3522871)) (node (node (lf 14698111123) (lf 105012755988492) (lf 14698111123) (lf 14698111123)) (node (lf 98530627489893313900199942) (lf 7231889363602151653384) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7449731119) (lf 3277173))) (node (node (node (lf 1006706695) (lf 83570400591896) (lf 1006706695) (lf 1006706695)) (node (lf 56628540203047) (lf 111063492804644) (lf 56628540203047) (lf 56628540203047)) (node (lf 102158438020456222141603906) (lf 846777894947979284) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 16980599003)) (node (node (lf 85771571798148) (lf 14630469684) (lf 85771571798148) (lf 85771571798148)) (node (lf 64325255864371) (lf 1098983324385181746) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956382669815962) (lf 9002812842170206535722) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178761)) (node (node (lf 85772108734610) (lf 122605479125012) (lf 85772108734610) (lf 85772108734610)) (node (lf 139100906021021) (lf 1044957722384859206) (lf 139100906021021) (lf 139100906021021)) (lf 7449944167) (lf 3260741)) (node (node (lf 121508719730843) (lf 882782499154460684) (lf 121508719730843) (lf 121508719730843)) (node (lf 57729259970569) (lf 7748299120674179547148) (lf 57729259970569) (lf 57729259970569)) (lf 16443662547) (lf 3473791))) (node (node (node (lf 7305658333200028598407) (lf 9150449837458353291292) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1908873) (lf 1004403883113906214) (lf 1908873) (lf 1908873)) (node (lf 51132995510293) (lf 9002956945263654748180) (lf 51132995510293) (lf 51132995510293)) (lf 141304224719069)) (node (node (lf 13892968591) (lf 900825483691229248) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669491) (lf 1098983324787834936) (lf 135802102669491) (lf 135802102669491)) (node (lf 14832844956) (lf 8560172049193664806954) (lf 14832844956) (lf 14832844956)) (lf 3424537)) (node (node (lf 7896026202252887867526) (lf 122604673597448) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1581121) (lf 1044950569250971730) (lf 1581121) (lf 1581121)) (lf 66528037642313) (lf 3490127)) (node (node (lf 8117414157133615890572) (lf 1044957718492545036) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15638012041) (lf 846774595876175884) (lf 15638012041) (lf 15638012041)) (lf 139104933028069) (lf 702640712344371216))) (node (node (node (lf 13490069641) (lf 95663149187118) (lf 13490069641) (lf 13490069641)) (node (lf 1433647) (lf 1099000915765919782) (lf 1433647) (lf 1433647)) (node (lf 118211661586583) (lf 891813885987192868) (lf 118211661586583) (lf 118211661586583)) (lf 2105583)) (node (node (lf 1187977) (lf 981894675970031688) (lf 1187977) (lf 1187977)) (node (lf 66524279136281) (lf 127556168155240) (lf 66524279136281) (lf 66524279136281)) (node (lf 843811) (lf 9003056040948131495986) (lf 843811) (lf 843811)) (lf 3211559)) (node (node (lf 88520954912905) (lf 909832137216704520) (lf 88520954912905) (lf 88520954912905)) (node (lf 1728707) (lf 7305541231908302716936) (lf 1728707) (lf 1728707)) (lf 1925323) (lf 3514795)) (node (node (lf 1269911) (lf 882786897200971796) (lf 1269911) (lf 1269911)) (node (lf 981897982089117834) (lf 7305793435686459179020) (lf 981897982089117834) (lf 981897982089117834)) (lf 16577650871) (lf 117657408552976))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7379400274593406222360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1564823) (lf 909808494965243924) (lf 1564823) (lf 1564823)) (node (lf 42336231399437) (lf 8560181039900245147660) (lf 42336231399437) (lf 42336231399437)) (lf 66528306077753)) (node (node (lf 2885787659) (lf 981880382318870574) (lf 2885787659) (lf 2885787659)) (node (lf 11745452175) (lf 882810541734133802) (lf 11745452175) (lf 11745452175)) (node (lf 16711753881) (lf 1098979471933243428) (lf 16711753881) (lf 16711753881)) (lf 2056415)) (node (node (lf 5570256915) (lf 113255335444556) (lf 5570256915) (lf 5570256915)) (node (lf 11511056563710617616408) (lf 134155385405556) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1925349) (lf 8117450199120411656248) (lf 1925349) (lf 1925349)) (lf 3359023)) (node (node (lf 12416458905) (lf 990866691188293640) (lf 12416458905) (lf 12416458905)) (node (lf 97926681115943859833552900) (lf 7231790284410349322248) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15772246187) (lf 3211625))) (node (node (node (lf 2483200005) (lf 864774696976515096) (lf 2483200005) (lf 2483200005)) (node (lf 12953329809) (lf 105015306240036) (lf 12953329809) (lf 12953329809)) (node (lf 13893181585) (lf 7748380189865518874644) (lf 13893181585) (lf 13893181585)) (lf 17249018089)) (node (node (lf 1946296333) (lf 12885426228) (lf 1946296333) (lf 1946296333)) (node (lf 92487031301390908245950482) (lf 882810542271004722) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733439179) (lf 990907372917112868) (lf 121510733439179) (lf 121510733439179)) (lf 17249050817)) (node (node (lf 46732801155093) (lf 14362001492) (lf 46732801155093) (lf 46732801155093)) (node (lf 103916399648923) (lf 1098986074036666436) (lf 103916399648923) (lf 103916399648923)) (node (lf 7047258149) (lf 9002956971651933814852) (lf 7047258149) (lf 7047258149)) (lf 3350935)) (node (node (lf 1286173) (lf 860280996711710732) (lf 1286173) (lf 1286173)) (node (lf 113812943986823) (lf 891816089439748104) (lf 113812943986823) (lf 113812943986823)) (lf 1076488969238724782) (lf 3449251))) (node (node (node (lf 4764917767) (lf 783712102706954268) (lf 4764917767) (lf 4764917767)) (node (lf 11745419399) (lf 120959097602084) (lf 11745419399) (lf 11745419399)) (node (lf 981902380672499858) (lf 9002839851673342902292) (lf 981902380672499858) (lf 981902380672499858)) (lf 2072701)) (node (node (lf 5301723147) (lf 9150449851752004452406) (lf 5301723147) (lf 5301723147)) (node (lf 64325255864357) (lf 882806688410271800) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398229021) (lf 7748461266753439596586) (lf 51133398229021) (lf 51133398229021)) (lf 3244301)) (node (node (lf 5838675991) (lf 107764958093380) (lf 5838675991) (lf 5838675991)) (node (lf 1135012671898730652) (lf 1004418179181199434) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16040927463) (lf 3227975)) (node (node (lf 121506840682637) (lf 909832137485139980) (lf 121506840682637) (lf 121506840682637)) (node (lf 15638012103) (lf 103363488546828) (lf 15638012103) (lf 15638012103)) (lf 16846315699) (lf 688163))) (node (node (node (lf 9740205138888510980100) (lf 10469605404) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 58827831894059) (lf 1004410480183771174) (lf 58827831894059) (lf 58827831894059)) (node (lf 65426781003847) (lf 882798990016725028) (lf 65426781003847) (lf 65426781003847)) (lf 16980549821)) (node (node (lf 1224996691971784712) (lf 981890277923520576) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135801968320663) (lf 122608701374532) (lf 135801968320663) (lf 135801968320663)) (node (lf 778331) (lf 9002839868166017318962) (lf 778331) (lf 778331)) (lf 3359007)) (node (node (lf 31338296188949) (lf 1004400582565707784) (lf 31338296188949) (lf 31338296188949)) (node (lf 12953559225) (lf 1044957723861254236) (lf 12953559225) (lf 12953559225)) (lf 16712016103) (lf 3408215)) (node (node (lf 778267) (lf 122605478903828) (lf 778267) (lf 778267)) (node (lf 58829979623499) (lf 7305739392490930634764) (lf 58829979623499) (lf 58829979623499)) (lf 138554908754148) (lf 79170474770448)))) (node (node (node (node (lf 1138823) (lf 9150287705672744402968) (lf 1138823) (lf 1138823)) (node (lf 1318945) (lf 1004418175557320724) (lf 1318945) (lf 1318945)) (node (lf 1495245658989871116) (lf 9002956940865608237068) (lf 1495245658989871116) (lf 1495245658989871116)) (lf 136905775554793)) (node (node (lf 5033517067) (lf 900819985864507444) (lf 5033517067) (lf 5033517067)) (node (lf 131403384971431) (lf 1004411579963850794) (lf 131403384971431) (lf 131403384971431)) (node (lf 136353804779672) (lf 127555966140452) (lf 136353804779672) (lf 136353804779672)) (lf 2023615)) (node (node (lf 12013707411) (lf 119852807913548) (lf 12013707411) (lf 12013707411)) (node (lf 106115288719513) (lf 909834889686761540) (lf 106115288719513) (lf 106115288719513)) (node (lf 1925351) (lf 9002956965054864048184) (lf 1925351) (lf 1925351)) (lf 3162419)) (node (node (lf 6107144219) (lf 1044957718224109576) (lf 6107144219) (lf 6107144219)) (node (lf 1026930679425286276) (lf 828737101985251336) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2064618) (lf 3285391))) (node (node (node (lf 10000343173) (lf 109961363914776) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 12819333156) (lf 417827) (lf 417827)) (node (lf 13826064528) (lf 6789203541226405904404) (lf 13826064528) (lf 13826064528)) (lf 9445854497302812360888)) (node (node (lf 81000833945388945089052676) (lf 622644) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 837769598262853778) (lf 1004411580500721714) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 138003407855819) (lf 846770199574429734) (lf 138003407855819) (lf 138003407855819)) (lf 3187075)) (node (node (lf 83418980840614172431630340) (lf 16912449620) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001260109995) (lf 1004413780866187334) (lf 138001260109995) (lf 138001260109995)) (node (lf 1908965) (lf 9003002008747719229510) (lf 1908965) (lf 1908965)) (lf 3473729)) (node (node (lf 10478164982626875818004) (lf 860288693293219852) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 8486430125394151096454) (lf 9002893888271801679880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7852679219) (lf 3219847))) (node (node (node (lf 11208302727) (lf 85769423585308) (lf 11208302727) (lf 11208302727)) (node (lf 1515687) (lf 134153237332004) (lf 1515687) (lf 1515687)) (node (lf 51132995625029) (lf 8117450179329202356244) (lf 51132995625029) (lf 51132995625029)) (lf 1711438235534573660)) (node (node (lf 9731956871) (lf 981884780365381686) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 945860937456959544) (lf 1499191) (lf 1499191)) (node (lf 12839492372788973043788) (lf 882808892466692138) (lf 12839492372788973043788) (lf 12839492372788973043788)) (lf 3457297)) (node (node (lf 10268893319) (lf 860264503768612872) (lf 10268893319) (lf 10268893319)) (node (lf 516155) (lf 1044946171204460618) (lf 516155) (lf 516155)) (lf 16040911047) (lf 3195211)) (node (node (lf 121508719730837) (lf 945832893937762316) (lf 121508719730837) (lf 121508719730837)) (node (lf 1646789) (lf 1044912086343516172) (lf 1646789) (lf 1646789)) (lf 112434676557187077582389332) (lf 7084234350616960499728))) (node (node (node (lf 84122371432583) (lf 85769423847452) (lf 84122371432583) (lf 84122371432583)) (node (lf 1053944579064422562) (lf 945860936248999974) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12618104422856248573974) (lf 103366038798372) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 1056863)) (node (node (lf 1187983) (lf 12885819456) (lf 1187983) (lf 1187983)) (node (lf 9076653868811560468630) (lf 122609104027722) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 1098981675117740082) (lf 1827031) (lf 1827031)) (lf 3522847)) (node (node (lf 10330428900450345598996) (lf 122608164077576) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 565315) (lf 1099005865245966440) (lf 565315) (lf 565315)) (lf 1925227) (lf 3391835)) (node (node (lf 778255) (lf 1004400583371014164) (lf 778255) (lf 778255)) (node (lf 99740291233317385855918146) (lf 8560117989505461846028) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (lf 7986667575) (lf 105562780467216)))) (node (node (node (node (lf 1089541) (lf 864774695634239512) (lf 1089541) (lf 1089541)) (node (lf 2214797329) (lf 1044916484390510612) (lf 2214797329) (lf 2214797329)) (node (lf 12322920488879339945998) (lf 828743699055018004) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 136905775456441)) (node (node (lf 13624254603) (lf 864793387331960884) (lf 13624254603) (lf 13624254603)) (node (lf 1433745) (lf 1004423674591936554) (lf 1433745) (lf 1433745)) (node (lf 51133398278219) (lf 945863679390810148) (lf 51133398278219) (lf 51133398278219)) (lf 9445859000902036996286)) (node (node (lf 12013756563) (lf 14362001484) (lf 12013756563) (lf 12013756563)) (node (lf 12953526425) (lf 945863680263340100) (lf 12953526425) (lf 12953526425)) (node (lf 1925315) (lf 1098986073835339844) (lf 1925315) (lf 1925315)) (lf 3424565)) (node (node (lf 12550643867) (lf 860268902083624972) (lf 12550643867) (lf 12550643867)) (node (lf 56630687948871) (lf 1098953083654012936) (lf 56630687948871) (lf 56630687948871)) (lf 7584211023) (lf 3539313))) (node (node (node (lf 13221666949) (lf 113259898847256) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927598900822020) (lf 122608700391460) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 63227757764691) (lf 7748434233061047418900) (lf 63227757764691) (lf 63227757764691)) (lf 8255135803)) (node (node (lf 702640716170477700) (lf 688180) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061901273685835922) (lf 1044940128856637490) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191345281055680184474) (lf 9002956955159259398182) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3318163)) (node (node (lf 86321931657349) (lf 136354072559706) (lf 86321931657349) (lf 86321931657349)) (node (lf 9224227823600260169882) (lf 990900776048754758) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876165) (lf 9003056058540317540434) (lf 1876165) (lf 1876165)) (lf 3178821)) (node (node (lf 121506572230805) (lf 103363489030156) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259987013) (lf 666609713080860684) (lf 57729259987013) (lf 57729259987013)) (lf 7718199347) (lf 3359103))) (node (node (node (lf 11208417415) (lf 9150404801462079504412) (lf 11208417415) (lf 11208417415)) (node (lf 15637733513) (lf 860285396503117862) (lf 15637733513) (lf 15637733513)) (node (lf 46734814781461) (lf 9002920916466635718676) (lf 46734814781461) (lf 46734814781461)) (lf 16980598973)) (node (node (lf 13892706443) (lf 12482871354) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 1004423675531460664) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 105181121517887267174711324) (lf 1098981674580869162) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 3277077)) (node (node (lf 12282159239) (lf 666607518017028104) (lf 12282159239) (lf 12282159239)) (node (lf 1564859) (lf 1099000918181838922) (lf 1564859) (lf 1564859)) (lf 15503777959) (lf 3490125)) (node (node (lf 8117414157133615939732) (lf 1004423672578670604) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13490495625) (lf 9002758782482003574796) (lf 13490495625) (lf 13490495625)) (lf 112434676543674628493180980) (lf 702640710196887568))) (node (node (node (lf 10268778629) (lf 136349911810076) (lf 10268778629) (lf 10268778629)) (node (lf 2885984269) (lf 1044940128051331110) (lf 2885984269) (lf 2885984269)) (node (lf 16577650887) (lf 1098976173398310948) (lf 16577650887) (lf 16577650887)) (lf 115457138689183988937637950)) (node (node (lf 10805715085) (lf 13422395464) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136309) (lf 120959098388572) (lf 66524279136309) (lf 66524279136309)) (node (lf 876647) (lf 9002920932959310135346) (lf 876647) (lf 876647)) (lf 3309861)) (node (node (lf 10268893333) (lf 891817738707189768) (lf 10268893333) (lf 10268893333)) (node (lf 1614019) (lf 630578717038575624) (lf 1614019) (lf 1614019)) (lf 13355992209000575352874) (lf 3244381)) (node (node (lf 1319055) (lf 103364025901076) (lf 1319055) (lf 1319055)) (node (lf 99740291233317385788735498) (lf 990895281510514700) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16712130743) (lf 79170474967056)))) (node (node (node (node (lf 4630585349) (lf 1116976278525083672) (lf 4630585349) (lf 4630585349)) (node (lf 10805813393) (lf 105014500835364) (lf 10805813393) (lf 10805813393)) (node (lf 16040714439) (lf 945837291111481364) (lf 16040714439) (lf 16040714439)) (lf 141303956283577)) (node (node (lf 13624369291) (lf 900825483422728244) (lf 13624369291) (lf 13624369291)) (node (lf 32439284441139) (lf 860288695843356722) (lf 32439284441139) (lf 32439284441139)) (node (lf 50033349713947) (lf 990900775847247908) (lf 50033349713947) (lf 50033349713947)) (lf 8658034801)) (node (node (lf 29138736029715) (lf 16912449612) (lf 29138736029715) (lf 29138736029715)) (node (lf 1531963) (lf 1004423676336767044) (lf 1531963) (lf 1531963)) (node (lf 8929278100447367282850) (lf 9002902928456405270596) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3277113)) (node (node (lf 12550627467) (lf 76972189581324) (lf 12550627467) (lf 12550627467)) (node (lf 98531217785703672605851654) (lf 7305676339897124077576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040943823) (lf 3309941))) (node (node (node (lf 1543577607) (lf 119856968712216) (lf 1543577607) (lf 1543577607)) (node (lf 10847144912193109418018) (lf 122609103093796) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 102157552558725185994768402) (lf 7231952420594004721684) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16980598971)) (node (node (lf 1140973579) (lf 917556) (lf 1140973579) (lf 1140973579)) (node (lf 29140480991253) (lf 1099000916571226162) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810525) (lf 846777896424374314) (lf 1810525) (lf 1810525)) (lf 3211529)) (node (node (lf 83572884127876) (lf 14965792804) (lf 83572884127876) (lf 83572884127876)) (node (lf 139101174472861) (lf 1098987173548294214) (lf 139101174472861) (lf 139101174472861)) (lf 7986815079) (lf 3293509)) (node (node (lf 88521223348365) (lf 1004410478438940684) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490512069) (lf 8117234002149041668108) (lf 13490512069) (lf 13490512069)) (lf 16443662515) (lf 3506559))) (node (node (node (lf 1122313) (lf 900805692481929244) (lf 1122313) (lf 1122313)) (node (lf 127555698213000) (lf 105015978278950) (lf 127555698213000) (lf 127555698213000)) (node (lf 64327672045589) (lf 9003001981259928535060) (lf 64327672045589) (lf 64327672045589)) (lf 17249050845)) (node (node (lf 1187857) (lf 109964048269376) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 1098979471933562936) (lf 135802102669463) (lf 135802102669463)) (node (lf 138553297944732) (lf 8560181056392919564330) (lf 138553297944732) (lf 138553297944732)) (lf 3490073)) (node (node (lf 1253401) (lf 860278797419986952) (lf 1253401) (lf 1253401)) (node (lf 1441187619047669792) (lf 1044957723190165586) (lf 1441187619047669792) (lf 1441187619047669792)) (lf 13282196226605860044900) (lf 3162451)) (node (node (lf 270363) (lf 1098983321835044876) (lf 270363) (lf 270363)) (node (lf 15638012041) (lf 8117369110137863028748) (lf 15638012041) (lf 15638012041)) (lf 1135043461982863588) (lf 85771570872336))) (node (node (node (lf 13490135177) (lf 11677368366) (lf 13490135177) (lf 13490135177)) (node (lf 11142112669538808283150) (lf 828755794152849450) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9076798001593970114710) (lf 909828284765110308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105567)) (node (node (lf 1319057) (lf 13422461000) (lf 1319057) (lf 1319057)) (node (lf 35737953542169) (lf 127555966140511) (lf 35737953542169) (lf 35737953542169)) (node (lf 942187) (lf 882808893406216248) (lf 942187) (lf 942187)) (lf 3309863)) (node (node (lf 10805780629) (lf 909801897895477256) (lf 10805780629) (lf 10805780629)) (node (lf 1613893) (lf 8559919828922833928200) (lf 1613893) (lf 1613893)) (lf 1925291) (lf 3162467)) (node (node (lf 1269903) (lf 1004410478975811604) (lf 1269903) (lf 1269903)) (node (lf 1053955576127045770) (lf 7748515293456293724172) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 9150697582724241866934) (lf 119856431841296))))))
set_option maxRecDepth 524288 in
private def p22337 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c5a3b4c7a70ed11dbe3d9876e8e471ecc39147038f661c0a3bfc7b90efd1ae63dc86b88e431ee439047198f721c623c7c78f0f391de63c787788e3f1e3c38f47778f461dda3a8c7a30ea11b1e3d186c68a071eb428146ad8f5a1ab23afc7ad0ebd19de3de86768f1b1f0433b47838f7e19da3c0c7bb0ced1dfe3db86768aef1e342bb45038efe140a377c7830a051bb63c0850283e31bb40f846eb8dd607c2374c6ef03e11b9e37481f08d731b9c0f840078d72001a359c6b3000d1ab635680069ba300dc6a64323869e0c8a251c4e7094511ae274846a88db13a4236446f89d211ba1f8c37307e10fd61b983f487df0dcc1f7444386ea110a1d9c2331ba10e3e27683b286630d5c198437786ee0e3a0a1c4ed028536b61aa8dac9b5f0d5c6d74dbb86fa36ea6cac5c91b2936361bd8d8c8a370dbc28d4d9186f636426bfc3711afd0e361bb838c9bbf00d46a6482589b220926eec03707150a4e1ad8292884b13c4212426d846609b2138c23304e109be119826e896b13b425a438986ee0e22201c37b08050ff61bd83fc87f70dec1fd45e9846a17a2174c35905d10bb61ac82ec85df0d64177444586fa111219bc357066d0936118824c84e708cc13942af846a0aba159c235056511361be844c888f0df422343b186f20ec223fc4ef08fd0bae1ac82ea856f08d415b42b1846a0ac215ac235056909d61198274875f0de41d743ab86f20eaa1d6c37907590ffe1bd83fe88030dec200444b86fa112a1b6c35506d912f627684bc897313b425c44b789da12da25dc4ed097503661bc80d89b6f0df46db4895846622526c2c2351b091d361ac874c8eab00dc3aa46dd8f4e1b726edc1b50419376601483848ed71df43b5471b8f4e1c6a6ebc053041937562ea8dd3870a1cfc3cf4cb78206370a612cc25196d3746143809904e1373e36c879e996715542a6862e876706840a140d980b6155c1d940d581b2035400a438586de0e12613c63d09b219b2224c37d089130966128c2708c232ca612c45908aa3092691c4591a45373623084591a49372e0d080cd04191b9639a86e49b93064431b84350945371e111818a866318fc198438f80620e3a6e2c4ef091134d6142826e9a57317c69584571a69370e1b78029025e2ec41c244498b92112265bcc29196e115c65a4dc1943a2d8c22b8b2a8893046c224433386ae0cca6dfc1f303fa062a6dec1fb0412062a6ddc111089536e6277848c9b6f13b427784449b6b15542a88696854f08bc1534db3843a062a6d8c37d022211226d7c63f066536b6353836c9b570df42244da98a82010c2b180690ef71e24361c77b0d850a0e0618282866b0d5c19a4da786ae18fc19a48a9832e076244ac587014209ca42fc5250ac50e061b783808fe71fcc053885e90430ef42928384903f208440f88a9111a0c1444a48a985f20bf4454481f9042207c40982fb102d1cfe3bd873e8db31dec36c4da58a6a199c2f04da38cd2178a5dac36f081606b428d8d8317631d0436dc7270db52eb65d88bb508aa2eb26d0c59906a6030c1404d9f8b3216a26cec63b0d4a1a5a6cdc37909e213bc1d94d998c2e18a434b470f8f5a1c3a6cbc51f0bb616226cac11b08990b561a882d49b271afc39c4d5d803e0e0a383c7b90e0d1d666ae87588c7718ec31c851e817b16042d340bb8176002c05e4d91812e0ffa6c7c18f0949363604b84009b1714bc6c4c57d0b19361e27683570c8a1a5a1c6c037071936162e4811b056507762dc851f0be617920edc1db03e607726c1c2c308c2040c0984d818a4e08da6bfc54500920e826bec0670f5f1bcc35fc7af0d7d35ee07a80b69af3043c6bbc033039605026bac04302be01a26b9c22b0de21cdc3c28237070a17342b14d718d5e1cda6b7c66b0b1d35b601680f301711ad635a879d0bad1d362fe815b05d505f63a687ad0e6d05ce0be81730419146e294802908c20e1a1c8c51b0a120e426b5c459020a04c26b4c6f50daf1e3c36b4d67828e17ac0b8860d0dbe1df43d441438c7a12e209ec143001a04f26b2c0950169358e1ec856d1ac3185431386969abf0254142827082170434085820c9a8713c42d284248e0308d46a146bb8d761c023a4c77b0e910e2e1bb838a9abb1ee43c847438f5a1d32357c6af0e85356e3a187ad0f0935663a2874e87170f3c1c54d5782a608323b1c6b50ec535562a0839e8f0f158c358c6b10f0d354e2b184f90b9d1c4e35a87128e8b1ac43a24d5186ee0e2a6a7c377071d35361bb83908dfb1ebc37e4d4b8a660ddc1e8838c8eab0ddc29c83908d6f1adc3aa4d4986ce0d026a3c183027135161bb83c5071d1bee3d686fa918f150c2b146cf822205022c9c7950d9d163e2c985070b1d05560ab8155002920ae0a7814d0029209631e8199097107b60f681e50c660c8c32787210f721ec21b2c34d06c917a608782b28bc717a428485e290432094415830305ee2082415c825118e0bd4415482586020bcc17f88249a87043c2df82b29a1707d40fe81d89a07340c68384071a15340e204840b1a0535060fb81ff03b134fe22d844f1a1d34f616c831c9a7734f469d4bdd97ba2f1c1608bfa9a7b34f464882b919dd34f615e82c718dd34ee63c8ce5058234025dbc05300ae08325bbc03302812dd65bb8b75003200745db4b7596ee2e040118b7496ef006c010802716ed) (q (ReplayFast.packedGroup 6 0xd5c1aa85b7071214e453d85d50ba21164228864714be27a41a28a72806b29dc13f815f063606244af801d0e6a1bc437b86af0db2204c53d85390bc617946a785bd006e00d453789e91346041409581ad14be19a4539481394ee0c6c0c4895f02be060c4f48e3b025e116453784890c6b11942388a6906ef0eec2a0804306a109fe52d827f0c6a298c40988c1111629dc12f860700fe29ec29c837691170f5440a487b825e21e66b482369027204c2b588158a66081c0fc8e3890271a04347862f1023157c12f463584fe081c0fc8635031601fc03d84308fc70edc2a0885e8f970d6c1aa829a8c6b00ac29682370de21c3c13f8a5b1c7a295c1aa8e150c6a29ec3108531118217942d585bd14de042415382fb1142113c5398da314bd18d613f8e3d14ae14b401582370de21bdc39f818112be3854361870f02be296c31a83b5077229a42a587cb090a0ec401d80650fc3037c21847cb8a9623042b685090b5e0d543658a6f0212115415382fb11411b2e2388db08c6b00ac29683851c6e115401d804314de29a423883cb0b63152c1d8427f94b60d641aa881f1c86188413f4593805e044409f427f86b20d5452d881f1c86391c3008e3d14ae29dc12f85270e6a1bc437b86f30e1e1b643588e4504fe27a22afc53906430f5c1bb427f9c76017c1ac8355103e18044a1835706960d6c07e827f102e204c40a88110f9604ac16980c30436039c0c6859284ff0d5c1a5835906b6058c0b3827f05f2222c43c82a70fc213e431a85b10186039c2af86cb0b321a8c3bf427f86ae0d2c1ad835510f6225c3f180c301ce1b2c38386b9064209fa722c02f027e00447228a631c92392e07e80809c930ed41e6885f0a8229a2722c02f1c89391e00b801d0056257c5318e458a720f5c6a74e4386b20d5452d881f0d021a3c3178e43002e00ac6a58a629c87296c53d835906aa207c71e8a570b5e14ac30082370dea1e3c2e8864706ae0d541a18a5e9c7b0d5c1ac835505620abc6c282d50b7e040453789e914f6116416580270a5608dc37b86f50db21e3c0978e3d02be180418e881f14b539062ea878f0de938fe33383429c7b0d5c1ac82b10b5616fc2ea8a7a9c770d5c1ac810102060abc52b4345839e0d1271ccd4f1c7200dc0c54e398a660dda38cc5bd1b75171e38c87288b87171c2e14e37803a14ac1638e3580d21ebc11b4e338082007c0348d930701064e0d18645097101d606680cf002901be0ca819300ea01bc00a4e31828e17ac2364e2f8a5a0e1216bc2fd028a17b416b4e2d82b611fa715c5eb0c15045608c811504190f4e212842880630f4c0184e2986ae065c1064e27832e0cd2712c1c10215388e16a8d3a9c4300dc09f4e1f86460d94391872a9c3b025470d47058e0a09e270dc57f04e137c619e8df09c33065c6d74e178b7e179270ac1830302097a709c1ff07660cd23c6c3b108491c760208242853f052c14f42d5821e0aba14fc4e9069e17bc14f82d50e3a1e326fac2171be907b613181ec9c2316fc6d24e0f802204e2706c69d0426029c3694e0b8dba1b9a704c1830279381e372864c9c0b158c701c6b10e71380601a838a809700bc0258014806300c46a84dff8dba1cb41a64dfd830204f26fdc5070a2a17926fcc5310bc906c61b281b10dc61cc26fbcdc9070937d62cb80c50da537ce0c9819500291bae2de8db08b27164c375475b8ede1d6a6f8c1971b4d16761f1859d082d170e2e186969bdf158c35886f29bdb030c2cc86d29bd7063431983229bd315fc1374de78a72353a6abc4ef1aad1cbe10d80ab0e5d379609b813500291e063c0876908dd378e03180e69bc300d46a846cd8dba1b326e5c2371b931be43a04da98186098c0728da10e0e1b2a6cfc2050315365e31b83e30949357632284bc8f6f00cc05b472f86ca1cbc07247b58f2e16a2372c6e50f691ec629b83888f23066425d47218aae0ec2327c6330f6e166413187910e0e1c846ae828083db18cc32781ed0f621c1c1404d8f8346191425d4d83824a06ba370c6e10ee9360635183648e5f1b44398427b86ca09ec382c7050e5d35ce0c681b08f2f1ccc3cb4d5f8d5a1cda36fc6df0e6135760f283229aab1d8c39e404d801a36aa025c04b009a08326a9c1f10f051b4e07285a90da61e5a69ac5291ba92ed608d88218b920ad23e0c009002205023dfc5291ae51ef629a8d968f77148c6a947b9877636a23dbc69d1b3d1ece2768dca8f5b139c6e447a7803e20823d1c2311a690a0e1a982828f3b0dbc6ae479580522ed23bec4e71b1d1dce1b88d548e6b08ac6c043f78052360a1f9c2331abd0a9611782a485030d4c14043a186e60fda1cdc37107350d461b883a085af0d4416b4243845a090a11fc22d047d0906116824084ff0d4c13f436386e60fca11bc22b046d0aa611782a8869b0d341b14361869a0d821afc34d06bd0e0e1b78382870f0dbc1c3444186ea11021cec37107390e7e1b8839e87470dc41d1443d86ea10f221fc375087d129627384a4882f13ac20b46e98e6a1ba2399c7350e651c9639a87248e3b1cd438e46e18e6a1b82369c7350da507c63be81f08ecb1df43b246e38efa1b8a3abc77d0ead1d763be875c8e4f1df43b946d18efa1b4236fc77d0dbd001e39380068df31c9c37c46c98e4e1b22362c7270d891e4e3ca87928e0b1e5438247178f4e) (ReplayFast.packedGroup 6 0x1454013845904ea1cd454386f10ebe140c2218575092a35cc5874cb786b60d54079829a96df125c1fa4b3f87762ba259dc9bb04ee2a1a590c9a71c9e271a56cc5410ac12b2e2de8daa809f08dc6e48382806b00d4129804e9583364c1c24ab7803e0e146c98066955b007c3a087390d8a1ac403482fd10bd013e722804f142b2854293852514652856590852d1495013e722804f00692806287858893170ef442f49778a0a143c2c64969805e06041ed8080928715f46c8468f8a2a1642027c04f128628cc34789690c0238dc1288a391466292c1db854112b6007c02187e30f0a1e2435786c3073e019c20880df085925a62f18667145d1a3e71b8a3914960edc72f8a2706b20d545278cb71182181c515831d02be060c57e89e4809f250c71b868106b21a3c1ad804f12d22cec5848b3f06de00ac4c586010c5e09544bb83bd046e1bdc379873f0d621e9c42f845508c214ec5988a01049a04440c18009027d262e71b8e5f155a0d641aa88c10c0e2b2c12a831d030625dc0af8a01077a2bf24b4ce5f158225a45b78ab7196e2b640af802b046e1bdc36c86c30e7e39541dc898b030228542308103025d39560af838508c228540c08ae913152b661ac8355103e0c7456c4cb78d021a3c127862e95fb118465b496992d2095457e860116d300ac732823695fb0edc015835906aa0c740af82370dee1b0c39f838515d22644230818312a92ba6021806892d30edc2a0802b0d021a3c31788c104a225a402182370de21bdc35786c306a201a42328ad382be12324b4c9910c0e25a2560c6810d1e2c845938b6912e20954562862f12fb181c46043e5804e05a471a404f9286396c02783e512fa2b7457e497d8772010c015836f0a6a0d641aa8ac1046e395433286f70de61e9c36186b100d21f8c0af8601063a179440f85bd15a6113c56743e59c6e2b74574404f9c6e0f940278e5687cb09444c5404f9cb60edc72c802b06de14d4115868904020d641ad82370de21bdc37986af0e7e1ac41c187e30c02178c2f286650a2216ac28a85bd049a140c25c803b001e013c1cf840107ca25f272dce3716122c8472d8b698a820d641aa801d0776010c11b86f70de61b0c35880690ac6057c300881f063a2b12560c5410a6a0eec11b86f30d62158c3008589153f14542f049439cbe250c5198aa71cce0afc15c8b2715c627ec56285350cce39b24a1ce5f1c6e0d641aa8a9f149628e451383b7158228ac12a895b003e010c5b48a4f0b5e28bc4a186470cd6291c22d83850e821cf4362878f00d2173c734c15f0c692da654f8a2f15bb199c4a14ac186ae0d5415e8a4f1c7e28ba54fca9f1cd20afc15c8add16d2250c5604e6d86b20d6c2f385e30a22093418d8e4d8012004409f4b698cce2b06560827f13e92b760158e37167e2dbc5818a1b15ba15041db82551322010c72683831c12073c0e58b690816277a735c6670bcd39a672f8abd06ae0d5471f8aa2953f397c16082c7049e2a7a733ca3305822a9a732c6f30d621f8a731cdf7046d3986021816900d1397e1ab835906b60ac415785110022093272ec35706b22c9c4478aa69cb709444b84e599c6e0d641ad853b0a82093402789769caf09444bb4e55803a0eec021835b06aa1d04362806701be0a6a729c15f1ca318042464e4f86ae0d6c2c380a104e939361ac83550e821ce436286f90d6201a439a856302be0c0c300831d15b939263b587829c8b0f3c7224e47803a0b0439a4e45806a29ec1ad83590a0a09340048d509c8700246a74e418aea0d8a71ec00d1a9938ee3568e398de208da432c49710c937be2938def0e691f3e3d780688f9b1f3417d87ce9027040c15f88129c6f0d641ad855700b6093270ac027058a05a44094d738afa36326a5c35b06aa03e414d4b778df208da1cdc541073529ee1e7838894ef023c2ba83f494e716ac2214a6f8cd6298e0e8834694bf19a41a34a5b8a72377a52bc6f50f1e1742073c70d0da2039a50fc5bd0bbd14ce1ea8533071127a61ab83590236172415b49a38afa16224afc0371a95222e1ab835b1115227e1ab835b1bd11c562d78103113e0a9c38a870f0db21e6409783050ba9227e17d82f9025e373c2ea489983960d02447c5bf05611b8e1ab8355068100d650f8e3d14ae00d415f89e90572296c1608a7b04ff0d641aa81830c4a0c7201ac27f04b600d22c9ce41046d0a8633385e2806b09fc71e8a5706b20d5453b8527006a298c01587350dee1bd437986d90d861cfc3c786b113460a841de895f03120c74300862514f616bc2ea846108aa27a42c98a6e85430d5c1ac8355070a0e0c44f888f11320a843718a7b08c2116c4f48a731c12073c52f46e385e20d641aa85cb0c4a230418e86a10bda057c0c481830c16257c4f487a900da04ac22e86e3043602a46b94a69839a2dda4d1ca6306b20d541da8a69063a057c03f895f00d2010c4d14a6994ee18043f189a3878a29a21a2c5bd0cca179a01ac27f068a00d41da8a770a4e09fc1ac8355003a1cd437b86f30d861ac44d18601063a057c70a49a3876a158c2a089a29c2b01a402189a3877e29a24a1c35706aa0d0a445c09504d9204e0978d690e6918d6300831c806b09fc01a834584b2257a01ac27f06aa0d6401a831d14ee149c71e8a57003a1cd437886f50d5e1e3c300834514de29dc31a848a868b))) (q (ReplayFast.packedGroup 6 0xffa045c9ab01160ae4133427f9aaa0e1a11dc2a3046d022e4da84a513a614b4015803501162c8411d89cd0b7a09fc36589af13820b442a28049046e090c37e86f28477113c084823a8117274c344820107c212ec38c89cd089e022a252c35706aa073c52f426784fe26ba11fc52d005608da11ec045011a099c11e8aa7137627ec01382bf020608fc35c8b27094a1bc411b8a150c420a82252c0350df61c3c15384f90b5616dc1218b15008201244b88b09005a03cc23884a51b551ae629585af046e0a9c151c70f0de108fe022823f13760234553803505a22b141518b270c4a0a82151c45f0dc62c6a11fc08d154e0afc4dd823f011a2a9c15f835b10f908fe4458a8706ae098c44d423d84ce01140468035005614b46a589ab132e0afc081823f134e08f44d782d1046e1bc437d870f054e13e42d585b70486273401d80410092253c4e0835706b60f3423883b11b56143c0098274847b08f422e846113a609944ef423d811a26ac11f89a702060afc296802b06de0d5c1ac835b1122226c43e82a3046e1bc437c823c847f040c15f823f04750a9635c8728847700d41ab835906b6224444d823b10f908fe08182bf0a5a00ac22b845d08c227344e989df0b7a08fc4d782658c4a368a11fc03505a208dc37886fb0e1e1d0c15382a509fe13e411f824304ca00ec0208049129e27041e68471075a11142088495094e0e844e346e383a21b8a0d8c21503611cce07c80ba84770994296802b06de08b411d8e3a8e4f21e40984345821216dc2214267808a023457189b5005614b455189f5057e08dc378836f11162a14133845708ba11845788af7068a2c0a35dc5350bcd099e01a822d06ae0d641ad8891113621f41518266847b00d4116835706b608f411d86ef0d5a15bc04182748d3714d44d143458a6a0d1234ac6250bc501160228a2e868f1a8430587ab0e660d32022c08d144e28cc1a38a2b008a29044ce869b06ae1a541aa83430682072c0e8882513ca291c3338d73149e28f4161808b892e22d2022c99d0e4e267434d808b0f3e2b7452785af05860112045c35706aa1b640458e3f149d022e1ab835507ee069c1a040458a52175c323858e800f08b40458045000d1a6e46c845708aa279413f8a4e868f267435d8a2f111e0d5c1aa834713ca117434d434786ae0d540e58346911f28bc44788d994820d5c1aa88d914de291a46cc45d0e4f27940198726911f11542278a4f0cd2291a443c507153d1c9e0e586ce8d77267435d89e506ae0d5444c8a2e8d77289c01a82d106b20aec44842d58d761d02046c08d05aa267234dca63148d0b564f4835706b20d6c1aa82af05aa0ac4009851504ea288c5178343148228cc4f2845706ae1a541ad8355068207444128a471ae628f424b88d904c6221a318c169077a370a046c29d011a14b42958e5c811b02343e544a5802602e21a5c1a7017502de00980b682e3004c00680b8811b282c04680f9132d023601a808d01be0d2c015817113d20b1411b86f70dea1b64361878f159e1294318869b08ae03cc4c1469b806a00ac06f82c5046e1bdc3618acf0db20b1401580f313d20d5c1ac8983132204142df8131056e069c722463193d211840798983020a16b409785d506b20d5417e83051185129601a802b01be0b1411b86f70d862b3c4ec825d129d02361a5802b141605c44f480f9127627344cb808d094a277a046c2cb01191836297856c894b0d5c1ac888e8697282c0b889e9053a251c58a89fb004e2a443e58b31161e023611b85ad08b204141ba8035045a0d2c37886f70dea1d7c36c878f0882110c6b5812f0baa175c2f581470c6213240c782110d3618346b387a900821c9c0f886ad011a1292587c0df004e26ec587803496630a7472e4b0f846e1bdc3618acf01e625c2567c04102d20192548c2cb1cb9282e1ab835905a9099e11e82670a051e865bb87a08d1f142434749f1806a08e412f4955808201a20b8c35706b20b540b8477d842e1a7c6f646e188aa0f9e30385d482e32c3c4f4835706b205c450589970dc211541f346e180560dbc01a854306b20d5465b895500820ef43d387370e821ce437d86c50df21ac412180690e6a217c17b815f0c020c744f843e7911e286a0b8cb0f00560dbc01a854313d208b41ab83591c6e1cd437886f70dea1b6439f878f1522118428d87a7070a0ed41db8b5302e2260c598802d01ea0144040815f031204bc56781010c0e0adc2d585d482e31d7c08285ad1ad604bc2818441088617542eb8211028e0f9c31884c70efa181c370817096a71d7c01a822d139a253c4e081050b5a01442818441088611941f383ad0832271a548c02b0e6a1bdc39f86d906de27a41ab8359152227344ef810508ae16fc3d38385025e0adc4a783b502be00340088e4a952300ac39a86f70e7e1b645a9888b06de27a41ab835915222a6c08284570b7e04c43d382b7034e258c00680131af52d4e015873513d20d5c1ac8b53111e2d825a9c6f70db200d42a1835706b2041422b8131034e2d4c15b8e45801a004c07c80b696a716ac2df8b529c6f0d5c1ac82cb056216fc6a589de96a70dbc01a822d0de21d7c28184430aea12546b98b52961f0a741ab8359161e0b5472e82cb13f52c3e4f48b1506ea26ec01a8543053a08b41ab835906b60abc16a82b11cba040400989fb0b56) (q (ReplayFast.packedGroup 6 0x199c577486b8abe21ac25148fd9412284c5908a0f092e1024276891890cb125c1a2479f8a76366c59c4771821e0ad23b4c57f0d8f14d4333858a89c313b433284e08d831b04033413394b607ec10184ed0eaa2c6a003c771000e2c845af84ed02661b1c2278a1916ce2c043348a8682671da45c181328ed314b452641338ed20e140998736872f01242a2839e8267001c277813302be12343128adb16422d7c1ba82090d1a13b42788929124e24843e3843b08720e5c59e80d905da234417a88b6872f13b42788399072e1ab4281808307d615bc2018b508eeb13bc24547698266057c1f1c4ef076a122a003c4ef09da2dcc0038769164a2bc42948b51080a101c5b389dd0f3e137426d81a7039a191c50c802907c61dd45af837d1b2a36dc55d85ab10c91dd62d68cb71ad5001e0038771964a1da6099815f09451c9627883cf0e3703e421546b38ec61aca251c4ef094516d627784ed088e36dc00885111b35128e1e7848a800f2dcc3cf8b830266057c6bd8b73000e16b44678529070e1cf43c785cf0946191c41a8b668947125c5bb4007919e2dcc29483870e7a1e3c39b870f0e8204cc4a684ef09ca13b45af837d1b2a2aec6fa85af0db614a41b782c307ee040c2eb85d50422063c2da82a9054e132425181450ee21dd438d87250dd20b5c0038dea8dcf1da437348cf89da243a43cc0511b351e7e23084550f3e28621c8c4ef09da111c6db800d072121ae6de8625079e37121e1c4ef09e20f0a35ac6b50e790f8e1658a4c826704cc4ee84ef09da0f8c5af837d1b2a2c3c2238db716422aec50c800d0202004428885ab0a122dcc1618d9b167a21945b3845f15e22d445c084f11a9a2c9429484051b860e544834865858613b4700887909b613745928647034e14a42eb8dcf07ed0f8e1f18b67158a2c021f1c86b16e62bc45a884ed092e1144432853707c521ae71f8b670a6a2bc45a8849710ca114c2278a190eaa2c92432c13313ba2bc45a884ed1bbe0f8e4878405164904ce5788b5107c60824277868d09da13c409985351c7e2d9c2048865164a00945908b5f092e21ac2278a190306060456d898f11fa0ee459e80d914f20bb438088cf05a22aea47ecb2116be13b41c088fd0e6e121c3af8e17068a2aea1e1c05107860eb2432ce3f0a6a2bc44328b5090d702940fd820309da04740d681d5092e114c435486596ce102405284ef03f6080c2768d4d0eaa003450c81d5088e06b44328b5e9c7f199441a413387c62dcc0998b671c76393c71f818315b5393e5878b5f1bba2c9422a8af116a2293429580231c9e394620383869c9f14ac5878b5f0b5a13b439e878f0bae191c5438b009c7f0b1c5264e3b814a38de0fd820309da137456281d290f313bc276846108b22c945af838b001a111a099c133004221e450c413396e621e40994e2d86ce0d2243ccaf116e62c3c5af845116a21a1c4d34133943206b422f8a4d0a560b2c43c81329beb2c3c50c4b8d89de13b427883fd07f6004c28a844c908b13b427880a10b0e100a420c10f0b7e0ad241fc66909bd20e627684dc882b11a423384150826354a3cfcb0f16bd0f8e1f186470f3e20d627684da819313b427883fd07f6002c2838d4c818f031c06486ac87c713b42788af116a220fc420883907c620d241fc79f0cd62c023cfc79f16ce13b45c6883e8f3f21143cf8a4c9af718046dc479f8f3e28645b3881b057e2aec4108b5f08a620ea410c4ef09da2a9a3cfc13d149a1e7c55d8b0110360b043338b728f3f2c040e589dd067a191c5b3810f056a20842d585bf16be2dcc2288a4d0a56008c6dc86010b9e1e7c39f8d671c422c926b3c40b070d32de6e785d6971b130c41d43cd879a2a7a5c1c02b14992e0627784ed09e2248c498891707c62dde5788b5096df073405d46c788c2115c5b98b2116bd1b0636386c096c30eb41d58b53801214146a74b098e821b145848ae89663044422649e393ba278c4dc4b0f89de13b45874b2782be36e2590c5bd1b6d2c6e0e984dc961f04442234af789de39446ea4aa786fa3652548c66b150f073c26f49e3950e2bdc553852507061d0439c86f90d622a443008b0f13360a844f189a1162b0b2c11b4b0f954e2bdc29283830e721ac454886010e821b142778b0f09192c2639c86b10e821b1439b86af0a821b8c02185611bea019a4e2cb0913892c3e27784f102be06044a98ae900d227140208b0981b2269257bc02b13412a1e5788a87158a275a578c4ed09e22b3e2be83fa958b13b433584da954f13bc27883b5077a0edc4a989c5153f01441d64a918a4a13bc27887e3138a03644d285430ac60ed41de83ad00a2254a543c4050816272a319c64503460cd22dac5b50c660aa2390c05b0e4129be18982ec94c703ec2174a5f9c061582515c1151b55289e0248240941702242048b6e93f727ec16082c3170127ee5c182cb171927d627f844293d31104001835093cb0d9c1a149a7886612fc4d349c18c7a12d24d3c4b5092e102448749978afe16424c8c57f0b19260e1428e1a92e315f41ff423b84760aa2042c375020e02143564947830e05ec106493b89b6066427148d989b6138c448c1990979223e24985f50915222e2a1804104811c6632384da8dc715041dd8043073d1ae62a1871c894b15041dd8562854717f471642678a0e141420c83af001e) (ReplayFast.packedGroup 6 0x1e7e4f3802b143a1e042768d731412149c3cd8383080a284c56289f88f3713b46b98a0906e6149c115849d0e6e140c2ba899113d91e1e2ba89ed012a09cc11b82c10f0e27ba3ccc0050e4a266a3c9c4ed09e2025c2014787864a27e23c1c0f908591e0627784ed0b5a16bc5078aa713dd1dae0e688388ddb0acc19b46e185fe37fc0b746c18eaa26fa002caf100091ace701885e8c97004c09c4047808e0edc5024605877a1e72301c0df076a10aa29ec1cf09da20fa24dc3bd155908be5488a30800b08bc0028ddd0936008c301449b89da2a445188e3f0c96001c6ee8605161e13b424d853d15222c1a29ec73d0f1e001c29e86b30d6f073c3358e2c8d671ce435884ef09e21acc3f18aeb01b229842a1898b0c9225ba359c601035114f60038ddd0c0a2c3c33b8af50a7a2b0a33bc4ed1521192e6ee84ed15222b9a302c5270a4a28da301c025146d14062bf82728937001c24d8501168e11545ab45018cfe13bc34684070a020e0c31783b50306122a24dc4f11ca20e1424d843b876a10ea2b9c5430a8215c651080d9147514f62d682c70dc114062038383076a371224dcb47162626045ab837508aa1e9a235c4ef082f0f6c0c48490826713b4099866909b50fa629b83bf072b13bc27883919c860eb2117ce3b0009011e27784f1076a0ef41d6805112b100160038417000a284c5048391143a284c4ff8047143a284c4ff845b0812233a023c49d08b6148c0128d670e7a1e3c39b86af06e624f427784e509da125c24d8a0f06fa36544f7822f0b5e0e5430186050a0615c41f487830ed61404235846d076e011c1cf450189de13c4491449d89de13c42a1854113d6036450243958b5e175416089e68723102427784ed09e20e445078497079e1274502891512120e5447a449d89de13c45b0439996a60eb20d5c67f09de1a346e2879f0915001620b88fd000906a60c18db8800b0e6420b8007161e00141b78525004a102c0d481ab168e2d5c22785ad070e1cdc1b18503045628fa1b1c4ef09e2150c2a08a6d01b22cba0d5c40b004a001c292836f161e13bc27284f1011214f44a58b630a02116c1de87a70d661cdc3a087390d5e1bec3a186c50d921ac41fa83630356126c2b98b3501b229c42a180410d72090471985630ac217b42cc81450c0a12722b9c5410086104c35b453d881600942278a0b02fa0e1a280c0070a4a2c3c2778b63130a116c0c08649070e2cd439c86b107b6124427bc6010fc506a61cc8417000a102c01280070a4a0dbc58784f70cee2d1c5b180890ae215cc22d83870e6e1cf43bc81a9130a192459a83b70a0201243258a708a032c3c3248b350d5e2d1c04485010d5a1dcc08083e90a7906a620580250a4a116c1c387390d621d0436287370d5e2c3c4a584e509e20ef40d480df085e0f1459a80430d6f0d442b180690c0618147248e308353102c22d86b3004a14941c387410d9206ac1de87390d62252c27280af0352262c55b86030c0a00fc6a946b3877a149401e80e1156d06ae20580250356038c0574677882e0e64002840b089e2442325c3db030219fc277868d09220954317464989de13c41e6453d805e060409c81a709a1041e0c18a2c800b2c3c00384ef16262cac58c85230b5a114429e86010c0e2b240c1849107b610540028107146d001624b837314161d4c35b87630dda0014221441589de13c42a185410293299c06c8b0c820f13944a28571000e180c30285730cee1e4c27b8023076a11442d6852312ea041c3b086b10b521582083c57109ca15cc3c1876b076a125c204808909da13c421e844300060524083846f0c92105449246498356038c36080ae8a7b2cac5878b1908a216b40038523128a13943598799155628dc115853d09ee15d454586490f0e1e6a324c5cf0baa191c1638ae715920c944f2453d88a2125c2d6852306e6282c3a986b70f1e1d8c37685cf087a110c29e853f0a82192432581490f011e6622885ad10ca1d7c3cc85d5058228da359cb2b161e2c642288497000e022433f868d076a241c317890f161a0eec4ba825514ce08b4024892b15561acc0118a36925700bc0c180a503f6080c087813903b224ac18a82ae92570c945458277146d243e5878b19011213bc27880d907560eb4533851100760144116897500321acc55583150bd11ace1b9886502121aca483c4ed1255127624e849b1aa51d7627784f114fa03645a14399882e0e6221dc0fd085d0f0e4c483c316710e661cc802314910e665b68b0f16b616b40038523169a02243ae8ddd163e115420384ef09da13c4486890f120e0e1c21d83e907321cda47ec67f0d1a0f3c2518dc50f3f060c317475d8456292224cc4ef09e2150c2a08a7501b22ce220bc00711fa1d5420b84988b37199c57d43998e860dcc1b186ad0a0600ec1cc879e8933292413b8a970ed22bea20bc4170d0e166c3ae84988f8f13b4262891889332c8424c475d889e269a2cdc409164213b458c8497123115de277818107b6122a24cc535148a09dc57a8a930873199c4cb441796422d1c5a68b130a4a00942278d670e6e1d7c29a8417068a2ac42df894d0bcd105e5a68b21168e113c01285251ace1cdc1ba84ef09e2126449389210f8e10e421d80c7131e2cbc2a083990a061ab42cd8087082e1d742bb498f89de13c41e283ad11fe01441de8980929b)))) (q (q (ReplayFast.packedGroup 6 0x13cc23083850e6e1d7c27c811f088605942a085430616105424e875d0182118408f803d08560584272853f09f20ef400f84f3070a1cdc3af82c3017e2084152844108de1db4374849f15e20d8a05fc4ef09e2031a01ec3bd003e13cc1c2873709f613f401e86ad017e2ada24ec5410a860f9c388849d0c4a0c2c20a83bd003e10ac29f84f309f213bc2728b21091a0a940af8457020a0e1439b87410ebe1b6c36285658882110c096818f00da01a4109803f007a1b9c23743e78a82150c060820909de1a3427885590d0e0f9c3ae8565008e15cc15c849901b20bb42c9c70114b115962a085430d0e017c08e8dbd02d215042a183e70eba0c2c20a8b21054a115c41d430b8a82150c29d83d706161a1c1f3875d0932156e08e886a893303042a085430ab2001402388f50ae60ae45578d7915d50f9e06082c70ae50c2e2ac830b008e0f3c38881aa861714ec1eb80c10a82150c185875d0c4a14e42f285bf155e0afc2b9430b81820b2c2b940c18a82150c29d830b082a0f5c535824f01810f5e27784f107820eaa185c5410a860f9c1eb846108ae0c2c3ae43d787ce00a427980c10a82150c1eb875d0c4a12641c287410df208dc2b944998a82150c06083bd08d6241a1ebc3e700520f5c2b9442b89de13c44a480d912810f5e27983d687cf15042a180c109e615640238573161e1c4401582a50eba11541ebce6309e613e42ad859286172c8415242d384aa29aa0e6caeb01b229820b1c1cd09b9031e55780d914b103062a185410d0e13cc0608821018e241c0b1811d1b7a0a9416984a308290b4e08284570c610a9627784f114e2036459a416382c6059e2ac878082c7150c2a08687018e241c060882109e614ec2ac875d02c6001402388f50ae6126400e815f046e1bdc37a86c30f1e380448483d7082a115459a41638cfe1a342ac862f018e04be277811d1b7a1232063c12f01821504169849d0a861a1c2ac8365082a20842a08649166a0c2c1528105129214fc27984f909f613f42728775076a0e146e187370e82059c0b1875f0db6110c220813108de063c3b686e9018e13c4458412f818220842a08649166a0b4c24e830b054a041427984f10ab2057c09786d70e7a0d9420a8385076a01ec21543d789e613e41f3436587ae19fc346855f0c5e3712185c5410a86115c22c84150abe1d72169c18109310306392849d01820a960138572818315cc392849d0a86150434384f30a7613bc27882370dee1b0c06080d90c9225840b489088183150c2a0868709e608dc37986b10dea1c7c37b86c30db21bc438787251026127427c84ef09ca2524557810305520a9c1698915120e05a40958db90916063430083b50aca0c2c03683e50d46085406082a506c924562a18541121f09445354813893a1a342a0867f0ab2057c6de8649155e01fc2b988131b8a18bc590855f166a115c20a47258a8615042798559023a00142b988f50932057c0c08907003a08dc37b86c3121e24541de8724922b13c403680df085d243e2a185410a76156408e857302be0604483801d1212001447a83b500da037c57581cb0175242627784f10756366c1da803b00d1241e27784f112f603644b044998ab204742b984ef120e122c1da84988e4b1c9420a49078ab219fc277868d11fb18bc246479f808e043c00288f5058e1a1c377824f14d51bbe27784f101b235dc530468789de13c456680d914b904262768d73008e04243cf87810dde15fc04a8271052e1a1a377c0070eba23f4003875d0a4628845368a6b14b2295411583730b5e15d437786f91c8e19244b048fd8a4613bc27880d914762cbc5578a8f04560dcc2d785750dde1be4723825512f504263cf8781008e001400384ed0a7613f427d85430a8215cc3ae88f51ae60d8c47e8a6b14b2366c01d800f00a2258400e8e470de21bdc361806701be1a1c52a808f0d5a04245878a708d0f00cc34382030afe09cc6b281cb066523f600384ef09e203643c385410d0e080c19b8aeb0396352247ac4ef09e227123cfc04703061e7a467c6fb0d791e7e023810f000a1e7c4f18e21137d1e7e0878033027d1e6e0158e628ae713bc27885728f0f15fc1f94781800a1e04389c7830f0d1c4631281a88dfb13bc2788a9e8d832b0c15c8aa48b6f1b143a54499808e001424c87830d8112662db8601000a001c27689e31ae600ac29382370dee1bcc39f86b10706158c1b18e3f080a12622dbc4ef0b6e1e6c1e284888b6f1e7c02380070eaa149c58782090d1a105458c8a6703520bb45648701155616dc08482d1054e1c4438986fd0dea090c0008236907300740208e348f3f13c427780d90f36011c002879f0f0226fa3cfc755161a001c6dc818112ea007429384f1046e1bdc361842d01ea36e46ba89748f37001c2938047161e0014276802b13c608dc6b986f70d861cfc1c183851c7e1e6c2278b391b72057c0c08ae913111e6e5ad8405168d1e1e4f189be8f031d54023c005000e266c4f380470f0e1e023ccc5350bc91e1e29380471c0227fc01587870e721ac429a849d0f3616ac42f86011b4a27e23c1c4f10f051e1e2768d7314120e0c2028e3f1425011e1da80471bc227fa3c0ca1d0f0213b4002899b1ae628241b9800713ce149c115849d0f3227fc015879f0a0e142441c83850e6e1d0428186f90f0d20e622a8db7141d) (q (ReplayFast.packedGroup 6 0x12842d98442839b00f42b18601164e2ba20b3c149164204044e881cd0ab2001401080bf076e149406483850e821be40108362829302fc1db8525164205240b380c900520e143a086f905420d8e5228321858a08da150c14902022c840e6c24f15a105262ac8781005202fc1db852501920e1439c86b10e821be436d87370ebe0294080803d0ac61584300869f02920a8451882c516122b0c12a896e829313b46b98105026208dc0d38a3f09c22924518849714e6369208fcaa5057e28c2080c559023e001402389a5161e29c4080878114fa11547008a668203156408f8047000a26945108149161e29c429380bf064229f40e685ad02be380453383b702022bda190c559023e011c00289a51442052429380bf0642299c1db81011cc50c862ac811f008e1c4440841cd8ab2047c0238005134a28840a48527017e29f40e68a5d0c0e2da4533836504bd07360c18818829300cc0a48a7d05820b1c52c8a6114ba043c0e58d4682930824346871114ba0bb415c8592823f02fc064811f039a299c29283b702020e143a086c5029229f41908dc314420b1452e813306e10c8606480bf039a299c1db81010a4a0e1439c86b102be13dc6dc4149819202fc0e68a67076e040429283850e7a1e3c0a48a71023e16b4190836286e32ba44b043639b8617540af8d7a86430b2c510430b892e27d450541cd823a21ac33f84ef0d1a156425183cf09120c6c3174149829207341e78a66839b05241da84ef09da0df46ca8a59023e03242928101164236dc53e85ab058637547298dc28293032405f814914ce149408083b70292299c27784ed06fa365452c8489164236dc3008a7d0b560b0c6ea414989de13b46db84470a1204860068d4e823f13bc2768105020629c45538a58820300ac51040c9817e03240908101023e0b1409381cd159204cc0a441cd9642117422b8b5b15ea099456841499642009c2938b1912ea2b9c22987b9163e18046d1411f82022c8409080c9017e052408f8b1908a638fc58f416395a62ba208fcb21004e149c2778457076e261408f82370c4a1bdc24686c31ae9052609080270a4e08dc0b186010291058e37986b10a4e00f4278843b0ac50526277848d00fe1222099c4ef0c4a105a080c121004e032405f803d09de13b4278814914ce2cac16584591632111c6db8101002616ac28a8403162604cc4ba8255165619fc34685590c5e25f456441498242009c29380c9023a02fc01e84ef09da13c42308dc106fa36542238db7157e040400985ab0a2a0afc2018b5716d218042468489026601fc4ca41338a4e08ac1b88043046e1bc435786ad0a060fb437141218192048451b846114a504860908b211489047e568811d130a36f408f41218192115c51b411f9b7205a430087b8819314dc19080bf09de13b40998ddf023e0474064898508b221ac4ca40c9823a2dd4064837f0242291422c886b14a5048602183bb097e0dc401e822b0a4e052457487b90d7a1b1435f86010d5e1e2c37986e306a2158411b85eb0d3e0b2c16281210c161ab43d4876508c610dc28183ed16ae368c57741498a4e00f40af8127046e1bcc3588d7b0ac504ce08e813310d605245b6845916b5052622f845316c504ce27784ed023f38f422341098cfe13bc3468dbd11f902fe05f80c789de13c42b840bf8ab2047c02380bf161e0a9205fc559023e001447a8363120e0074293822b007a0dd40b1875d0b5a042453580c70a061bc411b8e470f3e02fa063c56f0f26031c597410982c61d742d68375023e04cc2ac8047000a23d4293822b06c6241c01e84ef09da13c406c8d7314da0424281856f0aea295404a8273039a1bdc39f87a71bba05220e6c363120e391c05f8325039904260998559000a23d41b18907003a149c3788737046e1e9c16381490d0e14dc08483b50729058e08f8166829313bc27881488267156400288f5008e13bc27684f1161e0a9409980d906162c34227816316710c2e2ac800511ea011c58782a509e213bc09980d90eaa1d7422a8e01161904ce2ac8047161e0a9453581330eba115453383c1035504ce2ac8047161e0a9400288f5006613b40998a67089e058c53a413394d614e46a2411f89de13c408f830b054a116422b84530eba04cc06c8a67078214e41c84133961a04cc59c430b89de13b459084471b6e1d7400680110a2211846cd838b1619047e1858363120e0f9c70a811f049e1a1a185c10502060c2c15285c9017d047e535837906c6241c00e8527046e1bcc35886f50f1e1bdc39f84ef1c2a21ec343815f07e60ed424886010c4a1d7408f85d487e700f427783850ac6299c30083c109210f9e16582c5057e1d7434380bf0b7e18946d281cd89de13c40e643638c92243a185c4ef09da0404082844d05490b4e0e587b6823f13bc27685ad0b5e0a946ca80be818f15d41f98a8e8183009c58a403d8a76150c2a0803d120e21e406080c709321a1a063c87905a503062a18541007a241c0608a6b0ae60b1412a8686807b03042a085430ab20f9c24e875d007a001402388f50ae6060c01982c1017e043c09c81cb0dde2baa01ec5410a8612743ae830b082a0ef400f80c1085614fc27984f909ca118416183850e6e1d043af86db0d8a02fc41082a5007a04142b2403d8a86150424e875d01820b0c05f8821054a0c2c20a83bd003e) (ReplayFast.packedGroup 6 0xde24becc8f17f209dc66a44b98d0a1a2c23f81fd09711dde267873b8eee1cea4bdc4c71251013e296802b009d259e22c8bfe92c334dc22b8c60925724ac5e3487992c221e4611496188aa118460f494d8a5200a42308dd30bb11e5e3cb8818851f1544147494b8a9e107c2d349498f2e36023d5c7ab0e91251622d838692832df41db8b7e8f2f1e5c2d4493f811e390249ecc6b18ce1154634492b9912101c645438f871e25c248ac45b089e2eca487c5370e9124264158dc6920f14a465648fd987e311c22a8c4091eb041422b8dc291db115469a48cf803e34d2458c8b108c2115c68748b19a121164682487b90f62e1c5c48455171521ee43d846108ae2eca43dcbaf08b22eaa43cc457195121ae2d785d690af16b42eb484f992e306c22c8c9c82a7124c244815308fd2126020883f803a35f411b47b38052118469a411b8b92046a10ac2150f65209e1ec825e9007062c0a984888fa71f4c18288029023316422a8c4e8ae714b42b9480f8772301a3f8c23104bd1fb62a18dee8edb0cc43b68dae8b531a8c2d447eb91ae098c44242158432085440547d390ae0be440743fb8b02106c1fd4371976a0a8a1b2c4cd1b0502d62b88365016a0dc42c946918d261a444088dd70499046e08d844a8bd701242f54081805a02023e6c7d30f9a0c1417e87ea8fa71fc43e982f90fd920961d4805c874f0e9c02e464d8d0a1a2c3264803900a0bec40145ed880a102c60545658d261a4434582ef041a15943498691022617b240cc6a30699205e088813a902716fc15946a18d4223ba067c0cf00b9204602b87a48f8f033c0ab805c8f5714143d547bf9a0230f41618ce48f6720a4108885a8a8f14bc2a347ab8a0e169a3d2c6930d0a1a4433e87a48f53045c19382ae8f4f027410647a59b6a09323cfc51d08951e4e11a82ee8a7f153c29f47818c6613723bfc5110a2a169a3bdce1705d51db60cf8270835f13340d747658af2162a3adc231046a0ba22a3c5470ad91d262bc858c84ab168412a4727806604ea392cca10772326a38dc19908951c5604c82708dcb36ac25e443b88761d6c065464d897a07f423f41af8c9a1b940d746ef82b61eca2dbc4d90f2111b60ad82ee86e30d9405a83bb0ae1052e0a5846c824b04941b8884e824b048c09288b886e3049c4374311862218ba1b2c36506e21bbc656459380860ddc2db80668ae3164c2b846ef85860b2c63a45b386760ad22adc55b0b651ba610f8362896b12ec25a819d1b551b7e36f82a08dcf1304476437186ca308205ac37101691b6e1de83bb19251b5e1de8b9a8d0f00ac1c3463182160572305c6930d221a2c1778605865a08320b7ce0b02dd17b608b820c8bd715141d145e18346066c22545d582b60bb22e3c011010116ce2a28a268b3b045c2b2459393f62e2c15f8ba2816b328c60e82c318e5024e04980b48aef068c19b4573808213ca2b8c9fb172d0b5e350821905ad159619382b4828b17b40a28d52816b06e405a40b7806602da2adc6ff0e9235fa29fc41f00b60eba26fc00b09bd0b5e16b85c7069913f60e880ba89f71dec03340b7839602dc09c44f7848a0bb2215c245085513ce00f80671b261e72272c73f07d90a3e14785a689c3025405c44df801e0202256c01f077a010444588cf00cd128610f81d2893f106c6c8449d80a20eba24cca5f070511be1b787be88cf2c84515446385921c52045c08d01150f9616283e48643009c190444d804a3942099c5250265111e1ed8a62888300946b340cb8196167221dc1911b2d100e2968402886f132c3e3442b82a229ba20bc36f0f4d105627688248203040453c440380560e0a1f9c3430692065c19b43ed8a4a18121f3c4a708010eb60858140872b00bc0c0813e8723151c2a48696871701641d6437d83fa07d40ea43798a9e0eba02ac055041909062a1824086e30dc416082bf18a90dc661a82cb19e90d961b28cfd059630e21b2c2c1057e3182045c08b13750d8e27880d304190a8610c816e84e709cc15088a10246209a150c129024a205a139c8051092049c42c42558b3e147a0e6c09f095a10020b3c09504e50586110836c82930b2c1618a2882670edc6ec412d89e21c6a064c5590f0204cc0968535146e149c5908b19019204143c189bf15ce199c0a48161058a0afc5648aab0c4a05962df85e082c3009c393414989da069c0d684df163d04ce2ad85390ab23744023412d825a04cc0a4855902c200144dc4161817e0edc29280c900520e143a086f9064228c2096c133029215640e6816504aa04cc0b38149017e0edc292803d019200a408283850e821ce436d86f90d620c842b18161025909562bb8046839b15643c0801f017e0edc29280c9158239820b2c0bf076e14942ac895312ba00140108321019237da096c12d060604c20b0c4ed034e20fc4d081ad149104ce0a4813302c226cc56182770ed22a0a0b0c133005602fc1db8525020215643128711008e03241c287410df208dc15f816104aa25bc708896682c304cc0158525017e0edc2ac8711008e03240b04133829204cc4d04161870a1d0439c86c50d620732099ca2d017e0edc01e85250ab2001401080c9070a1ce435885630ac21a7c3a086c50e6e1d7c3578167020a172c272893f0266257402186e315d20d4455b859702c205942338e2b018a1e943d586e90efe))) (q (ReplayFast.packedGroup 6 0xc3e18789068323149c19040d58a1609f40c880d488df00ac23747c386ba1f4a2c9c3bb0b25119e2de84668d23132c4bd45518aa21a421d3c0db074d0b5e17c82d68f5b02ac369469f8a1a14642c642e9846a08c418a82e8844b08946d641918f860a5c3e18191085917ce2f98340869f165c3cb42a988da123a0c8c0dd0b4a0aa20a2c34f0c6e064410b869f02891d9e3b387ac9563347464682c119d92abe13b8be0955b184430e8696953f12f425b863d09c52a5e54b8ba50776345254bc3b9076e2ea2549c529070917be1db8be68b530604725414b8bde052a065c599019616a2548c9eb09152a3e126825e95171a143364a87877a337a541c5f705d9058619c816094fb15ac2454a799a062fb253ac6830cd929ce6948c03081234820d8c18f098e06c252fca5f19e11ede34f87b6829710d40a54a719802303422a8c1294df356c2524a6d99760b046714a6781a61092531c4071a3521966438ccd04ee2fc224dc2030d2d09fe015852d080a09fc43242e98bee0ba21f6c49b07d9226622a879a8a2f125c53b450b8a16145c2c648459132211252dc221067e36b2392c7251825292606e8d4294670a541384a13843a38a24ebc5350b1912be34b84af11f926ee32f86550d2d20762058407169120362bc857b0d2d181617086048253049440681291039176e2ed85dd0a3d175e6e985d6819b034c06683fe931316f41bd479b8a5a1e6a4a4c6650b11059e2bf816681eb16bc15e80f488db17f423646b3877a1acc1f64907844a1ca205ec41b0179161e2ab824f0e9a0932050c0a10b0e09c247ec5c1089522c604d841d07f9226616082cb1861211662582bf19dd1ede10980a91bd91e9e17c879686e30dc43a6479f8a0e14542f3475988b61102387c5c3056d06c605681b08dfb056c2fe824505dd0506085813f028205dc6ed4631864e0ada2cdc3c5084903960f480e481971d64065426d833216dc26c81d7012e076204cc26d01321e9a073c0c30b32039c141450f916223f221cc11b054510be2be8400879b159c2b4851e8117022c4ce43c38c6208321b9c1190f3e37ca1b7c525120d0c7e28785070ad90aa61198948854f37cc0e9423b854e08ec11e42a786ae0d5411d8ae3113226ea11dca33014a227c59d40f58a860b442b187850df61c3c1218003054d0126524822b04760c7c58f836f005614b41e18049131203d45a6878313ae0dcc0028089080e298c3ce8d5f008203241298a7481eb08ec2cd869a809313c40248b3909de0f32024c2a9047603d40648049000e00f41e1831f163e14b42178403009e1cdc39c86fb0d62090c2b182f704b22b5a217c845169a101c4eb8095812a35b207ac3dd09e20dcc4eb80f5085d0dce11d853106e50f0e18f8b1f076a0f0c4c486fd16720edc12e800687870ed427784f1077a0ee400381a116710c7e11d8539063e275c1b9c277152e10e457d431f94b608ee11d82a9952e09dc536423b96da14ac4228b4d15f61edc01382cb0476275c04482a9163e11846e5844c855315fc165802714c6299c295822b1c7221145a683730e1e1ab415487a314ea012402083c285530c7c19282a9156908ee04a8afb04762ad4192850084771edc5b68a6314ce0b2c013852b0a020c7c11d47b795f61edc00388578a5e26423d0c52b0f42215a3dbca130ab200144eb8095039603e43db4a6d8f06275a535c52f0b15298e082810314c5299e2d785ad14c72ad44108b5a94c3041422c85ad0885297e52f8c3b08aa30da52fc46108ae33e252cc06302d91dbe19d8dae8ecf1dbc3b345a386b6168c34b41a18a960eaa0cec1a1033927de57c8ae508ba27da2c4c5350b110fe6320851f07f212ea266c1a30c8a0cca1b2c4cd1c0e0d921c4c53907110dee1bd853514b106760ce801488ff081423f464383463572320c6410c86147a513c529144d192e005864a94bb1de42684a598afa147a52ac025141205f41c14a4d89d6139c04785750741025e04b8033017128ae04b80b8941313ac2738a08944f11541c28d551433139c27485ad087915161d1854504a629921cdc4eb09d20e6a504c08907e128060d684d093f7139c2748105087d27d6021839c8e3b004412582ae80330064033449b8a86010439b849b0df61c724f6c3590bee1a5a1d7c05b075d27ae2fa862e93cb2edc12649dd93ba0b2c1608c3293c7336466e83bb17391c965e682c117bd1b6e4f186db0e490ebe2ab83ae93c72e545c883b71725277660d82c318e117162e182b08b8317142e0869693a3114464b49c588aa329a39dc40b07d916ee2dd85b90d2d188e3118da28be718fc19b45f18be617c428f429f843e128433581d480db0bcc14f406b80da000403544d788be146c39d84d687ef14a41fb85af196d269e2a98696934b0e442b6499b889e116c69b4961826e04d41ad80d5041a06546f2494984620a4a3dac8950525078612781e08437086c4a4472982a2062a095c027046e35a4095472384ba096c0c547098a6215b42888df88e0f14442b6458392c234b2191c29305350a062828a0083cb15ec2c541e184a2062a0efc2630d4616640ef828103c2079470f41df8e121c1c39187290646077c6c040c98192001a1b0c6a30f6a0d82147c583051d1a8634f86a08bab007439a45b78c7a16da2c0c5fd0ba9127e2c0849e931f0cf470c4379883e) (q (ReplayFast.packedGroup 6 0x20c4ba8d351329020e083814900da012435b86770292272c06380d914a6279c041862d000e2bac0b1822d89e210a20b1c60102c60f3c51b416388b21e0c036804909da04cc39e878f0e32173a041c14908d603644ae8163076a279c33b89cb14a611643c180c7029213bc1278a2101062b4c1174083845a006c021810506ea13b427886bd0d5e1d7c35683970886020c1f583fd147d08be06380d913ce257400d8043076a01a20b1c0c7072608bc346815281b303640a482cb04b6011a06cc0c7072608bc33b814909de1a3450e802701b204040038aeb02c6054c245860102be06243dc86c082c70f3c06c410189de18b41ea848881b319dc50e8027018e0e4c117814909de1aec6e0852d01b218b41ef86c10ef60e143a086c502c5036633b86bb000e031c50e822f1b8204cc3a086c50e721ac406c8995076e00f40a4885f0c0211aa06cc0c7076e00f433b8a1d004e13bc4c58e5315d1031e1178677020e052427784f1018e20d406c83cb0c92040400380470d8200f416583e90d76370420b83bd0c461cdc39c815f0df61ac435c898b06ce0b3c31a40c78cee272c1ba84ef09e2294c3c18a3b018e279c1e5864908b20414003895d15d602fc00d82410e6e105c51b83d707820e62120c22d0d5a020c01e822d0df6140c356824104d209f470d8a24906b19dc50282cb16851b0633b89950596256235dc67716560b2c4ff4623803a188c7174677820e052403682650091188e6c9862288671ebc311410782920964083411f8c0238141c2410792de19dc21980c9000e052441a811f086608bc0a4810709de2bd43128dc5091a1b041da815f0a72188c35d8ae6906b001c21980bf045e052408384ef1452291408f801b0c4a37142468e17076a057c29c8069146e1aee36284570e82105a219cb07086619de12d81488c4700744aa4433820e2a9451882cb13f2043c0368049000a29a44dc422f88662c8458789ca829308bc561822f02922b8451682cb0cee27ca0a4c22f020e2a84036804904121a340a480c904720bb43808a0f0cd21aea0a4c531045e041c55086211c2d047e3888046820f0a74083811f020e052411782c315c201b4024866910690526083811d053a01b402482650291041e14e822f00da0124466810713e6011c3118148820f01b40248af1039e041a57bc0091c1d2bc6160806d009214f40e7822f1c122b82083c22f020e04f2466caf1119a28c2578c22f15861c444fc477b932a2cac1dc8b428d8301b40248da30bca16fc552422f80da012427686c115f208bc3608af115f119de036867700911b0657b82f104121a3406485310c4210dc3bd86c095ef2bdc1788a0f00da012457c86691b46188402382c5057628a435dc5bf0d752be657c8a530592279a57cc2c5058e287257bc06d00920bc4346820904720bb43608af10cee28c2578c06d00920b1c33b8b068d830bc403680490e0214f43608a3095df0b0c57e430b8e861d7c1854abf803a1e82559cab30052007c4ac4ab393fe006c4ba4a0f946227e41628ac293df0bd446248cd919a2c1a1c0c02902622ec41c048cd85822a921efc3df031223324e5c4ed09de052455389cb141d2336277862d09210f2e27784f107960682435c52b058221aa3c1c5ad0b5e29144108a2887ef0b0c1fb47138a4a00a41c34637876e1e6a2cbc23f0a5a372434340378abe14e410484ef03f6353c244848b006e18940c544c3804e37ba21bc20903f618846dc8dc507be062a21ac5ab0b5a16bc6db8ab2885718841afc3d91b89080e17c88cc820f041c4f341df823a0012036c06d0e2613b4261891880db10dc10189ef0e26246c471806d115e20cc10c84ef122e0d7c488406d8d4613c4485859709da246427789170d1a2c3c48888af086a2bd419e88d70c6e01b40ef88cd08562212101c71309da246410184c3923e130c4884203897e07ec101833f0f0607624f7c4bf040607ec3c181d5086d272e5b182cb148905260a48a1d13ce0b044f7414982922afc15f8a52937f1454284858c8e271c4c57889ca8e2713c4214840508121c4c3c189be8e270f4457889cb08122bbc3894a7b8a6e29ea4e5caef1626102c3c189ca95df13c41e78428817f010402180be95d7148c2938a52955716b42d78b1910422aaa21bc4ed086e21b443384c110e510de27684370d222442571ccaf17aa09dc6314a6f94de0dda2ebc52d005611542eb4333834619143198333014236143214adb978a2fc41608bda95af0b2c6174ac588da0c72560c3db04bd01662b18e6900d1015602c8054957725ec0ea4ab7843a36fc0e94ab599220b0c6374a5581b600524d3c0b101661f4a3e7ca5b05351d9e29b8d888a9b00ac3e7823e8887041422145138a2615342a5805d00291b7e06780148bb71a2c33e862e86bf049c17f81470dbe0d7a2a7c54f134d052e3b3814a8a17142c2ed43738a160dca1e6c50b07990fe628583f88c83142c320419d8a160672153c50b054d25ee2858df28be3142c2f849618a162582484c50b12110956285825480df142c03740758a1601d2483c50b1bc9012e285804a9057142c6ce47bd8a161ef20eec50b03b918ee285863a82ab142c0aa47d38a1620aa00ac50b0029147e285851e8937080424d427f889e09fa2c3c05b0b0d1d662038a548c63045c318436f8a521d62190c52d06dd) (ReplayFast.packedGroup 6 0xf229ec5fd0481145e23d855505ce0574281c4870bfd13c60ae803c89df34641de8ba689db08746ab44c39a020b2c61e44b38be201b2097c65b025d12be212842c893314dc2c641858a4a12620bcc179030a00f2251c2c9192111ae05f824c88872f3c3038bd0886f25ec01e443581ee03ac01e443385ee2312215c11302b9030629580c08803041c15943fd8966126a185c6410975041608281ad00420c2c36a813087d72ed46c78aa687d32f1464181ad182d0f8e04f840086e706641b943df8676028431943d783ee367a1eac35902a200f21e5c21f01910de64228ab518310016023800506f10f0e296868680a7015c029803c87830ef43cd401b80860eec00d43ad8a46231a00dc169003601a21ccc013027d045608a81b300790e5e202851687272c0c1608aa287230e441c98c5d08b631321c9c44f08a2314a1c8c81118bd0dd631f833b0cd90c462fb831086bf14d43cf858a80ab1c1c2ef4005800a0152184c0050a9d0a960028aac84d300142e24241800a2032117c005095d08b600288fc841b00145094209800a26ea0fdc0050c09077e00283c2828300140a041d1800a35820d5c005128d02660028098835300143874173800a168a0b1c0051349054e0028960829300142e0412f800a16ea096c00513c9047e00289ec822b00141d6410b800a05ca084c0050721041e00285c281b3001471240c9800a38a2063c0050229012e002804a817f00146da4083800a3662036c005105501960028d62809300140854047800a1a5a01ec005041900de18b8a5a800f008c0108c16800b00141ed822c800b032408380c9000e25d400280d9017e020c027879b080e047c5c68980800f001c064806505e213bc70084891b72254c1ea81df1b79001606c80c9008e04742158004800f0364064806d0092001c023853d12dd001e003860101b2032403282f1010619fc34689950c5e0f544ba8037161e20844ac84350f6500de064899501b2261408f85ad045d001e277848b0c02036406480bf00ca0bc46de8b0f130a001c310895f132a25d408f85ad018d001e30080d9019202fc03282f1010619fc34680070c5e00f401b8def005625d2002c005020f04b44a940d9876a08b2064c0d9076a032403280bf003a0bc4041867f09de1a34244848b0c0218bc0af8dbd0796257c3bd852b046e1bd43c7871f06120b3c05f852b00ca0bc46de808300da012427684db09ba191c09a85d10b560acc21a40d98192019417880d90a66377408440d98192019405f801d05e2020c083823f0dee1b0c097814902be2ba406c41498cfe1a340a4412f8106019405f879b09da01b402484db0c8e0324178867f0d1a0404230812f02be05266dc81490c5d04be041823f0dee1b0c296801d10722ba41528b0f0b6a2812083c4ed00da012426d86470192019405f801d010613bc5958aab0a5608dc37b86f50d861e3c2e886010c0e1234003815f07962ba458641018b5a175a023c1fb04120194178818b017e020c21b8db9000e011c300803d098503260368e3f009102fe4ae806505e208240fd80c9017e04740b4818b094618040418a3702c6001c1e586211476294c1dc87830f6502fe064860112ba020c4f38107017e001c1e5862112be28ec5298a370f0611541dc88ce81931a340648007079604044f38b0f07b2054a080c06505e204ba064c06505e2082427781fb017e062c24640bf8ab2047400280bf134101960d580c9035228dc0808065134209a400241a980ca06ac4d0895d0192020c0d486010c5a1894003800514a60ef43c18461119d06a60d5895d019206a41af8006835306a44f3837f09de2b4c0b141ab819207440d583750482001a1bac35f003a020c300862d000e00f41de8dee8357074400e80c901060dd41cb8007008e00f438881831b720e4c0d543978c5a04040d489fe86eb019413441d180ca0744134c11d00da38dc02441d180ca254c0648959000a060c134406580ca04b6036804909da13740e8896e80cb03240968007007a380404184ef00ca02fc559804706ea122c2468393876a18046f74375946e0ef4041806d009213bc276848d09b618043128647129a294a05fc06d0ed60122032c007017e032404184f102be060c559804702c6175437b86c300d2180c0324163810628dc29283bd11ea2914590882114a6058c514412d87b204b2120c52d010602fc1de883f01be0902134c62d1b710906278842c845f25744ba80c78056031a083ca45161e279a06cc0830eba2cac2968838819308240fd80c9023a062c1f181fb0412032408e818b0eea07ec10480c9023a062c04184ef09da0f3c56480d9086e2b846dc8601020d036608e800701b20422064ca2d12da007427789f3045e122424683b502be09a4564824115c203241e58acd15d2020c35f86f3047d03260418007019210cc2ea426993e6257c7008005136509065878ad1076a020c44c422f93e62c3c568801d0106180411786210796257c5708acd159216b41dc88ec845f00740418007000a00f44d98def1c020ef456441638a522bba0a4c4ef14f9047e4ca898508aa25d2083c7b30b5616b42228ad081b307ec104818b007a2c8427780290a4a03644c28457091612341da811e81b300a40fd8209031600f427780bf077a1234300885f0f121b0c39f8069082e05a422b8ad0818f))))) (q (q (q (ReplayFast.packedGroup 6 0x35e06b8a5491ab09044a5804690c719f454541a98daa06a2318c8bf10c621fa2fdc67b14e90e3e1c78ace888b11146d58631096907360e685fa9103298c5fd41c3838606dc01e439990f6160c35c8c248017002c1cc45a7817e169a2a4c549041110ee473888111aa10ec47248e19a3e156c65a48d3939a11544ef48cf90723092465cc8919d20b0468b47a7914e224c43f881b0f4e22fa454c3210a56149c69647df91521f7c4654269855e09a415886d508421dfa466c1491b6123264cd88c89197274464e48c99a4a114469648a99956271464c48739a7234a422a8d32900b24545d58451175d1a4640288ae898b1a4426246e78dce238a431c5990f2d21766948c11080e34c2260c4c50982132c43944b7833212da428c13b0859209668587f705dd201626088bc8fe71fcc08d47f783b622a43b847f38c662ed23efc45b089e32a2390c2b10efe09a21f1c57d07c51b5e39082b28cc7241c6d94433886623da2c1c5831b9a316c22a8c5088671fac21986d719a9115e331845712ce30123e1c135026e06dc06a817e88671fac66742fb8ff2029c43342f385e6230445382fb11250c0618082c9057a30c2180cc4b057633ba179c43305e60c0446947b58e2a180a2bbc5770142190a2e0c5c10fe508be239822e8bf7107401e42039b56143a0acc20311c5036e0ac80db10490c1631a8c3f0bf6311a17ec0a70f86214440282fd10b9028e10280a28137026c01e42ff860a0bfc3da882885ff0c0c17f88f08fbb02ac05687de8fa3160424643059182229c182881a8f6b0c04421479f84261f421f9c0a107e501760ff805c8dff052422240538cca163a008c01100a50ebe1d780ad01561f721d7c863014e1fda176c3af05d9176636a82b28ba719a427145538d3e269a272c6a505010e2e2d28a4901ba1ed2063c0c700790bb62c083ab0716154c17644ad93221d2414941a5911612b437f80ab09c904ee2d280dd0525014e00781a500a503de07c843081d7072c019879f027603ac07b804889eb176427a85d2918f14d44df85e4866b045c19a44c3898631e243cc6d50569206640c834d0d4224e2427c879109d1a46348886c8a2f0b6c193803c8393140414941c583fa145a0dec1c9037a00f20dcc1c5037200f2410c43909191b560898820872322642c740fb81f60e4422f86d490a7340c53c8853080a2fa22c5c535048219442c542a38bc20a8a063c3fd018d231640985bf0e43045c08987210561221e4a48665110d21be352862e90231a9c40848598d3e01b2429cd0317c9211e352866c8bf30d642fc480990a62164404886f0f4e211a441c4d903b509d60cb82749063220c48988e111961e9c41848998a6a196c422c2410b1920fe41f8845193210245e44845880a101c5e6483f979632542058ca48a2f07d40e9405780ae145a41ec2c7157d1e9e10c87a6854f1a7c1534153843a054a1fbc46107ed0dd6353837490471a7c00a40bf847202fa1b2c21106c91e9e2cc87a68dc3086437041fb86b207ea0aac2eb0eb6055236ac4530daa349a2f0c5c90bc22ed235fc6bf107a206c1798822907b0be417f88928407080c419483585f22342415c8c9105e0be446f4821822e00f2376c69f00e91b06009819f0dd909d604e827481f734ac3608d230721031e063822c81db03ec076803c87970d241e58342902318f402345f38be60d2205fc035017d04162298104814707f405181548fa7227c3e9480f97c631e413b8cbe847b334c5fb82771919022e045823c8c8b1914372480d86b2055400a803d022e0bba3edcbf317f62fd40808bc68fa728bc4da8277150918c6009897087e70acc1f9442b8c6210aa3dcce010479131648c8911098a219a3aeccc117ca09dc63d472186ae00f238cc5fd091916162c283590e320ca43ae458586b209bc04c85850e41079632b81e48f67085c3ef479f8c960b4a3c4c1f9040e062a316c52f0f05058e297858c81e314bc30682810cc2195c0b140e98a5a13ca037c0e901e200b403780b10c59180e30180988f0709042c5477b996618bc2fb824c8e33161438c45778c8a15da3bac15b00790cde0cd803d02260cda0aec00f02b91dae23b84908ebb00f4390c2df008d1c66195826e825305246d54125824a04a441e43118d520c421e9c72107a51c4610f81d48cb302fc09646498cb21922387c4b5088917e62fc80468587321c63682c3182d1c1e3838941077a203a383cbfd18060eec5bd46d588ba0e42360c39108c234aa35fc8a713de20a235dc81b05fa224a219c43311e11ade54884928d5b142c2ed46978c0e29ba346c48b0d4a27aa343cc050c0e300a22bc45708c2303a33fc1490cef031c6d5466397762f0422a8bbc8c93198c02346358c6a117422f8d088c6b341c2308d108bf7116c62145f98bf617e428f462d8fa600f230fc63f0bad184e309861f008d18ae63d8c85076e31f2311c0130a010576009815c8c3331542ad8c2889e303640e081b509e11816194809d0a01180e194803c8bbf195c33080468baf186431580468b771834032857b0b7510ae215803c8ba308740e945c5996e04c22e1c9e30b862a1c5cf45c3876e0ee45d045c1815a02ac3ed417f82ee05fc01e44ef952e13bc68940f58c0e148c07a409f813e25c22ddc4b30b1516d623885a3953e13722a7c6830cf218ba0ddc1c70376) (q (ReplayFast.packedGroup 6 0x32603c8073027901e61e780790906050c03981bb062e061c03f815f076a03244df829b04b6093c1ad8321037e19dc1438850837f213c467887a828701e42c78225037e01e403f87891b7e0f5c03981bb09060ed44df89770bfe163c34f829b038e097c142828d1b4e0824072863d028611141fc8537038a03220e3c52f04a612b20e2c25f051a08241798635187906fe03c807f07ae0c3c14d824504be14bc25641bb937e128c18b8313030e0a6c1ad8379085a03742ec41b38afe37a438a85d90ed901e60d9807900e606ea08bc2b30562045c6d341bb852a1eda0d9c079137e163c1bc84a3061a0acc1588013022e369c2bf8a3280f30f3c03c419784be02e6122829a80f301cc05c8078819302ec42587e7117222841d782130d4609ec3cd8bf28137212c45c88ad114222d435181b080f308a445b809b103e0c743db850f06b6123423a8471085a0374524803d096201e204dc8b7045226fc2c78359013617ec07d829b048a032437e82ef040a19da064c3590fe611242f082870ee9026e10a809b01920bc4261824511e903263a6848c813708a42c789bf0192026c3e8417581561f5a064c2450f6d02e60398379094634f418e84a306f20b6c4df858f0452026c064857f0172188c15a40b986b202e2064c379137e163c3f980c9056a045c48988a28193163c4318da703fe0c8a04dc2dd05b60d6426e865f0412225c04d87f30c660ad443c8013022e2a7c21183fe817318fc1968e130079026e1ac809b0c1621e204dc2910e2901e61f1809b085d01ce4df858f00e601e40198a2b09c216dc6f880c91c02120c0d981bf006602e404883d501ca1dc401980b9012206fc052819702ea04541c98044819301cc03c803302e204fa03cc07302e226fc2c78079043a01fc24180c901aa0acc4c78dab082a0396072814b8d2222da072c8b7113a22f445d814b11250356189872881930de42518313056501e60398171014a26fc2c78079131e0de446080c914b61a9c14a825b049e09646138e01076a112c06a883b11361f9c45c887d042e36a206ac321109e21ec2c18c25003a08dc2a1883910921bc437986fb0d62222c3be8560819301cc700807300f20de414d858f131e059c0b889bf116e032406a844b09b206640eb40d5891a1bf418e881f0a1d032646088b70d42083c0fb81c710c60a4c1278245103e22bc31a80e480f301cc0b880a5137e163c15982b506b237c431f8e1d132213843c3857f05120a1c14a85370a5e01e412f82f105b60b7406481bb008e083c34c80d5118222bc45b80fb023616dc1f088a7117e20643cb87310ce61d5c1a3840d08b6103a06ac27d04c202941da848d08ca074c20a847101aa07240f085cd038a20a4093861883c307a4093884281ab0354395834d11d1074e6c6859a8393238c0e2c70510310356381827880e701cc0e28135026e08744df858f0d3e00dc14d80d503a6263c0f08d0b10c607640a98195048e07220f0c073038a0d6c3e141d38ee217a40a8820c838b239c03981c5041a17440ca8501043a163c01b81e1028b214414d40738b1e01cc1108a5b061a0a54136825b049e163c4df81d30bd2263c6f48ddd001610bc12488c110fe227445e889310361fa40a288be849312342328321076a10b41e2841115c622045ee88a5119600941c187370d5e1d0c6bf893f19a10516061859909ce0512039c29b04fa074c08e81a70b1e191c4df869f04920bc418e824f074e350468588630bf612b414982ef0a4214dc1308771021e1fdc31f826b041e19b434c842d00e6005400b829d115e0396453834d10361fa4396873101561b7436880e505410a76177829d076a123441083c508ca12541668911123a173447083830e7a1de426a8d1c859b07a416687ef11d202ac2e6855a859b0d34396872b0e2e1c0c16682790b9a02ac3fd41e991e2210c40086e103d21cba1d3c35b074e070c06e842c874f0c7416bc2db11d9092614d81d3137e163c1248d411a16218c2fd84f70bd2207c4c78d3b115e23041d38239114e206c16b8892874f0a4c25688950a6e214a124c1d30b1e1364005842f091a10b41d28a4883a7163c44188e70c62092418e822103a6093c12c83e3074e14dc3a484ae874f071401c884d074e10b2124c6310b1e076c4738a5b0946207c14d88b7049212b42978ac084930d6c4df858f04920a3410485ff100a14dc2c6857d095d2016239850e8c6318c418683590b1e076c14d824f10a20a2410482dd11d918c62c78a5b053609143e843ad8c0e0eb20cbc21d0d3e34ec2518771021e17a409b819707aa035c21644c38c62229a251c4c3100a128c60c4821891a0e94410487790ee131c49b4157879e2f92039c0730496055c1d34805858a0b1c62547bf900a2eb2180c3010f7d22a636a82ae914b33ac68d82c11915156e5eb855b1811228e6248c8d0596347244bc35905ba09023c0ce270f0112be2578430911b225c452888d0296228a257c3bf095d171e00685c6864322a41908c9d0a46326a063c47508e6031a48ac357055d244e0a184c0920f116c2cb484d84420a9a3dbc8c110fe213445f88af0f6e1fa2262c5e501f5130626084c491fb034c21448f586260c54476cac50919166e2cd842c85ab0b5435c48e783fe07dc0e948e59b921102440c92b17ba232c2038881058233aa2d3c5a7008d) (ReplayFast.packedGroup 6 0x8e40dd825f102a191c44f823b04160c844df8d8b0d960264429883f103a253c4e689df11a620f204cc35706b624443f58a9508b62a6a03ac04900de080403a80990ba101d603a806f013302943dc4075809201bc1008d6f0e2101be0248223019e02cc04c80750092033c05880b30d3e01bc484407584b601d2067c07501a6033c072c6210e11033e0678075028215a42b380e5062e163a067c0cf01de0454024414181ca034c067807501de012403d811500921a7c09a813704460714685800f0a26183208ac17703850396111804901de033c09b814081ab0b1c48340d387b201d2067c07500f6012412d8dbf0e2235bc55b407580f601d204cc13501a901d607c80e5030601d406787f1118e083c214407581ca05dc0c18049026e033c111811500ea10a40698363041a05040ca81990d3e198c1d4837104460a5c04c8205029608f208ac8fd038501d607281770306012409a8137019e088c3f8807503860504244854f108e163a072c0e5009205ec14c811504460a5c0248dbf0e221ca41eb80e5090a0534233866909b623142bb8342829b0454072854f04460a5c0c5814f029a1ca41eb825f037e1dec0e485110d4a0fca0bdc31b156d045618d80e5819e088c40180cf0092088c072824f091210a406d82a70f6200e2072c0cf0f62088c077804902f606f401e824f0072012406784290912036c4bd83730a1a147426287c8819f121c06740d58aa61bb408a40cf8446033c241804901de035412f8231026e05040bb817f041a06644bd824b0e3a03941438d3a81ab033c14b829901f2088c0248dbf01aa2adc38881bb037e15442aa86490d56136c6c38342819f01241e283cf030605ec07c80ef049e06ac06780390d3e25ea107c61d0c2209043de820f0b42194415242d190ba17b4539404980f6012215bc4390e99012607c804885471974329849a84db033c19a41d38a720e320cdc661033901260cd88570091066e0cd80ef00920a5c12f8223130625dc007809d07aa09320e4c485090e176c1e941bf847200d43948dbf0259067611c80350482045e33086570bbe0a342d340498092045c24388c6822f012414b819b0d3e045c29a835f0f82196c328819d0c42097c05f86110472142c01a8240833b122470b85e50e9a0ada08bc53504461e24401861d0c222112080c66706bd012614b829901de066c0df81010b1e191c4bb89bf0906121c1ec83cf076a088c06f811702ee36c43e081bb0472093401a8049033a19543c082b51a7623043ed880f12fa181c0e9419d8bf60bac1368878822f057c3948dbf0f12045c096867703920c0445b41018b1e191c4df8483084e0f3c1da8d6f0cae037425a8445033a06ec11c803502fe167426082a30fbe29c413b8ce319b629b40808ce08547130404d83130e49067611187291b7e06720e4cc250a1e21ec2c1806b0d7a1b1437d878b07320eb41688a5e837f03bc0df81c9054612143e085b1064314bc2148d8b0e92109218bc69f0c76211a189c911015a21b2151c1c90336097c0df82970f821dec352858e839307244bb860c839306fc0bb80ef0446066c12f8239006a00f424487b1052e0a643e08313062e0c3c15182b7039222aa151c2a30e990c5e11c80350b0e14fc23b89bf0b1e1dc4104826d8c6609b2189c239006a0d241a083270cc2195c3a6846a837f066c111818b029e200c3c48dbf0e520a5c0df852f0c2a189c42241bf84be1dec272812c833b088c1a385f28337093c14b818302f6088c391831b0626057c0778a7b0336067426e8333110e26fc6f483210dae0de446088bf12fa1f4c2ae81ab095606fa0cec19b030605ec1118723052e03bc53d8039049e0c6c1898317078a120c067858f137e1b5c0648331033a1e641bc419d8d3e03943e9819d03550c5e4638183062e0de41a3c9bf0dad0c5e24488ab116e03ec23884ee83370c5c1a080ef06ae06ac0cd819f02f6060c53d8039049e0c6c1a383c5019e208a1a3c4890852036c41143238daa0c8a19ac79310190cb60648996864717643bf827a861f1b6c2e182770e0d0bce29486b4850f178c4df8286859b1a0c33c858a856f1444284856d151d0a866798c9f058234ba14ec5370b1a1d244bb8d510afa00243c641b190c2237c0d8890284f309e448d42918a6e2642144c4c7126909e649c88ef126a21d435081b0842308443cf40dd888a0e3a03fc07f0c4a231c03fc0dd0b1e0c6414d87cb078a10b42d2861f00fd037613c8073085a0f1414d87cb049e01fc09d80dd064a18140d588ec850f25dc2ff889884f724542004139836a04e213cc36700e509b6260823c84d719ac039405d80720df40ea805d1575098627484eb124505ce28585f102e5092605f824c844b23244394213827a03ea083c205039234ec1ab8106841f178c2c4861d0c220902102ce23094507a61aa8810822b00cc08a40558a6201520d1c1a30c89078637388e8837f06fc45b41d797f6074e66b82771921072625185e91a75071e5df8c1308b230320e2c97b03b106ee1ed8826832f093c09d829a830f0acc19a82b0828734fc68440a381460baa064c57f0eda37a203fc29b049e0e2a03cc171017637c415b40738b1e03240c380c900e6060c03c40738286032403f807301760f6412f829b050a0bcc4074143819201fc0a14187862e08920a1c3d9032d))) (q (ReplayFast.packedGroup 6 0x1044623816b0a8202944a18c57080a104c35981850c121b4a0c4c0430a82149435e86c50d5e1d041cf873b0f3a10445e084051286315a0a2c00500fd050e2be84a707ce0fec009844b045a142432f89a28273193444884250d0611fa098c52f0a8e15b42a48280825704ac0a18d10825704ac68684551a0d04ae69f84511a0900a622e802902622ec41c340b78a5e0a0405b856c821b121c06c410b850a097a05bc6270c2a18b2049c10d02710246353822706d902062cc81ec80d71bbc15b406180060184095405b832205a43d7806a80b30a6c1b3825e80a329ec02d805117c203e4399858f00d210c4216807f02761f3a028ccf118ee014413b8cbc80a3016437b873f10ae33f40288cfb1ade33ba028cc770a5a102c220873b080611745d183b7032a014467a405980b233f463b808117c214bc13b89911979020602d8cef01f21ccc2c78069067e051202cc05b18ee15640cf8cf1047e06c45f0808101222e8c677825f01f213f41b3805919f6101467b894300d2065a048c0f904b200b463b8abd19ce34ec0c88093187602dc16980910215020607c8c77076a0edc1de8cf5174601440408195031206d20d8c19f19e231dc0d883b7077a33d45d1805104b206540dac19119cd06c60cf8cf118ee33bc6b78cfb081606c411f802b00b632c42a1852707061cdc39c86fb0d62217c02c8ba304b2339c0c882f71876090c01d896880b331dc015852707061ce435887410d8a1cdc37d805b1962150c02083ed0d72339c167836700b106c602d8cb118ee037c07e8ba3077a15ca0d5c07f0375067e63b8e0117c209dc1488cbc82a300bc0c0881680d3059c05d898f0b1d006602183b90031016e02d825319f9016e02d8285197a31dc557805b052e093c6738251174601a461d81b119dd01a663b8169058a0d2c034405b833e054461d825319fa31dc127805b19cd05460d58be118ee09dc65e898300162af40d58be1036a31dc6778277197a15fc4c1815100920a6a0a8c32b06520ce41b4836b0c961ed40a88658836b31dc13b8de9197906ae0d58cee836717dc437406998ee009c29385d502561bdc00186c300d20ed41de8de119e106ae0d581b183961cca0d5c24f19ce09445d1825319fa31dc61d805b83221bdc361801b19ea155c02d8587078a0ec20cfc2511745065661d818b81fa25a20c3c047054a37ec0ee417b8b3610c20aec0fd0861053e1e78388829b0a6c145825e816302c401e40e5905a039446e414b8d161a4c44c886282830a6c18c8a5a827f14ac1638a57046d04d626c863d0d4e0cfc33640eb84ee332a06dc073086103660248430816716bc08185c480ab15f44eb40158c420f6402a4005802a033c0a680d901f202cc10f8297062a0a64024858f137e1a9461385e9036603bc6ee80db000a109c3d58acf01d606dc1048e4d0bea077a075c8cb00922ac4440883108b6075a002c58f0d4a309c4df85e9043e06cc6ee80db009203ac0db86550016393421781df0bea0014277888111ed03ae2c7898f0d4a309c10f81d907c6220421940d9802a033c0a6831505320bc402480df01d602cc2c789bf1ade087c0da8657067a19842f482971bd203bc06c803d1bba052c214814108ca17d42ef8005027e02c42ca841b09720c3c00b813511ee241447f82d106c21efc2c981e10541050600a80cf00920c540a080b2829701240a5414d8ad2185c314884481cb039447c414b8902393427841419c9a03bc27841358092130c08ac81b0432229a067c299002a26fc2c780f900920c7406780b3043e093c077811505ae070a08ac5fb1049033e024831d002a163c077829701fe02cc0da803d02b60b7c2ef87ab016b109c24840b3802a0266024813c802b096c00a405d880a165a00ac05d002a026418a82d905b60b7407780f901fe00f401c869f137e21e40cf880d016609b204cc01501de03fc1a3401580ba0054178804906f202641868315049e0a5c07c80ff0072130c10a8115054d026600a83790131017600a85370932163c4df89910af615f405a8187061a0c5444b86990cbe03bc07c80ff03b621e46c783cf047a01744be40b5802a01241bc8099062a093c23683cf0921026614c829701b5017602e80cf10ee15740d8405d91ee24742ae8278802b03fc077824f053203e414b8d6f0b1e1a7c3308657016a0c5404c84270f56177c2c282df007a0f3c00a8341078a017200ac039066e067c00a811581661f1a04cc58f0cae19844df8d6f009210a408a8135053e0df402e859d0aca0264177413580920d0428b82a8822b126429e829c816b163c32b869f01fe03bc127829901f20a5c024831d016a109c08a40b58092163c32b866116ea35bc3d88039016a04d402e40b58b1e198402489bf0cae0bc405a8135911e235205ac049042a1b5c06f81351c36180c0ae8465016a130a09ac3410dae17cc19b86c103fa1b7a08ac7ab0bad039635186e081b701243d340d38092124a067c28910e902ce02483c50852036c24840b188ea19da04cc5d70ed501ee10484dd08e62a7a03ac4fb0ac5012603d804900df0f6407240498132012403a813500de1a2434080b114d219b42c740b181321f4c037407b80f601d403780350472060c12f409980de01d403d80350472060c12f81bb01ca01bc03a81830092073c10581cb040e0d541e5807b006a) (q (ReplayFast.packedGroup 6 0x29441da84e90046081c5948031077e0f444c98b4116e20e6c2c987470ea202ac50442078a5a1d62102c67509ce078c0f7866f12321ffc3d6893482db13ac274804307720e72046c063011a1b340b6408b8b1e06c4437407780921afa038cdbf0d3e01dc038808a83d307a415b4201852e22220fdc6ad033907e641a883a83db0a3414d41e18bf209ea0efc2b9058e01420eec2fd0f99076663f8c81092e320a0ebc2c303ae00fc15f805083af0b0456b40c990ca0b2c6158277177100d601a80c8828700d40a140b7806a02da033c03500cd04c601a8130830f00d40c3407b806a01ea08bc035022d074601a820e839b00d419141cb806a22a2063c035018d072601a88cc838700d40e141a9806a06a20e3c03504d101ae01a806a838b00d437f4129806a04a20dec03510f1004601a8010837300d416641b7806a06e20dac03510b106c601a8390835700d42ef41a5806a10aa0bfc03502fd05e601a817881e300d407841a3806a184a0d0c0350bad04be01a812e833f00d4276419d806a12ca0cbc0350869065601a8308832300d41524189806a09020c2c035045905ce01a820882d700d40e84149806a0522096c0350259055601a8362821300d4084404b806a012a041c035010501b601a806c80cb00d40324047806a011a01ec0350079044e01a867e816300d405840f589b2211c03940f3858e00fa046c2171bc5022e01a821d086d003600682ab02a901d600580ba80bf00d4297861b0c1e159c120850b0f05017601a85ba80b314d44c84005806a0012022c5c10092201c056882c806b00d43d883cf006901060c08040806b016402280350226081c0fc835b04b2256c079827712c5016602280351a9609644a7404582d601d2020ce4d12d100d611d801f00ba00d41ac8355142a0104046808b008a352c4ec89df13560ef416080f510721fb473489ae8083017401a823b00be08e41ac835502e6016406f80490082180418e825e80b30174089805f006a08e41ad805882e7292c13b889f153105ae07e87ca828b0f6c2e3407580ba27c2020c041003e14942a183bd00e9022e6a5808a80bb0174089cd4b0fa503562de86ca80bb352c11d820703f20d6c12e87cb01be01744ce895b0a5e03cc6b78d891446291c51e883f01aa2b7452740d58aea00d4020852906de13cc39b83b507721d0c51c8a0b127e290420884710341017612e8d4b0f96037c12d823b040e07e41ad852f01e635bc6c480d50116277c4d789d3138e116c163805c81ab00d413b881d12c62a0454a8573076a0ee4546854b0c1a188406a8a9a81cb0f1408983c50852107c072847108f211dc0a285a302d61ba4218416b8d12199446c4145854624ea089c489021a122a076c0e515d9033e1798a9281930abc3d4872102260d8a034c00b00d1013e1e4804e817f002c27040b58afe0eca051c75b014501ae1178128801f071c007803f08a6303a007c45108be2ef2005c2970b1e03f42bf800b016a033c03581631bd202fc31f88470afe09c4007889f0191033e05a80bf0afe09c4007889f01a60f644bb824d019e097a064c63f0cc211ac12f40b5817e215c024806b03661c6405f8de90afe09c404e806b10ae06cc12f8715016a03fc0fd40b5809236bc3a68661016a0672035c0bf113e0012005c0bf0afe19ac0a2835904e2032404e80ed000a15fc0a282710cd6032404e8de9055a004c0508359001605ac07f806b034613720b5c65509ba16d437240ed86b2012412e807d01da09640ad82e510de123a0a2c57f04e2004c33580c9137e0aca005c0490afe163c14b8e1d04ea09c4005829e81e715fc44f87b4817f1da429a857f046602fc535889f0ca2196c084851f0b7e0a5c06440bf852e1da429a8997017e385c19640bf846614d4352857f0ca205cc28580bf01fa0cb4138801310260c5412f40eb80a609aa040c69d010103a60758c84805b00b40798a2a81cb0f1405ec4190851019e31d8064809f106424e403f9846019c07c8bc114f6314c07e8b8b032231841de81890a0e25dc2c78185028a05ac07f803f080e065462b828d017900fe02480df01d2013c14c803f01c90656178804914f6314c50d84070816315c62f866b085208240e6809105ce20aa0c8c16b143614bc34f89770e9216ea0b5c3d900ce26fc2c7842701f22f0407e8b8b01fe03bc6118a1b18c2051413b8c2d189618144c1828f0bbe00f4009805680cf308c53d8c5302d62e2c0c882f1032a2f04399858f086226fc52d83b507b20a6c0a68c61018a0914142828d078a01e40bd8c5500a235cc02182b909b2019c2a64195984606542978188832b308c0b58b8b18c205142c7819504ee06246168c4b0a0e0cec3d1419582d62e2c611814505360a1413b8c2c832305ac5c58c4704b60614630416b82d610c20c4c277132230b20c2cc47049e0514611416b84a201f40d541459852156402f814502d62f0413b8c4b185a15fc24c8c53077a06942b9827d01be01620b5c55900be03120a2c55900be03145e08277189630b46b7829118be102c62940c581f210c403f825e80cf314c2928c5f003e017c1da8a1b0a82010c0a28c470312019c06f816b178205c4062839f0d5e1cdc3c2879d070a1f8c20280fb0c02315c039858f137e127c330822f1b5505ae20586b30606013c61140c58086007c0c48067018a) (ReplayFast.packedGroup 6 0x179c30e863f032a270a034c0010a6a01a44e4806100de194432d838f0d3e106c0c3406f8d360002034c001080a014c4ea404d8786267a010c001004201bc4ed402180c2275401089c300ba26f422e8068804301844ea8001078a0084229845d139e26f42de8471009a379a010c02112a20f1403089d5000201d41c489bc80eb0ef403a402180c2275400084e90abe26f422e80210e261cdc3af89fb139e11c448640218002157c4de84eb080a008203ac4eb11e623ec2028419139101a61db80790265008601089c880c3014c000405d829e0002019c4eb09d227d2010c4191241007e2748916802f13ac27485ea800300cc00b8021076a018402e852900d200040128759144e2d146c58b5d14860f14599854107361abc2374001876a13ac27489cf08aa289c50c8001003e1d844a8874507920e744e140698066005c010806100ba01a429484e9137e01d403f89b107b20f141ed89db13861a5c4a8407589d6139c21389251242116c07f80ef13aa12ac058406980660084030805d002e14a427584e700ea15f44df858f0c8e02fc041800b084e0334492890b013e129c0568921016208f443481c100d1020e2be83db078a058c274807f040a129c5b28b37130e1a5c56a40758066018402e852900420ed43ac858f0c8e02fc5a5866b15d901861e7802080bb008401984e907b20f141ed8b23161625cc2918697158e001403f4023829207246dd84730952011a010c7b1010600cc0118075002e26f401089fd02622c742048a090ea61d3c3b187790e8a025402e8b1708a2286202ec11100c22c2c02e852f01660e6c591405d80c22c2c27584e900ba0e6c1ce8d7f1646010c04bca6504ae25ca04ac233151209dc51a405d80c22c2c58e8097012a0172059c52f16460eec1ca897280bb044422580611616147c32085790f2201740a88b23077625ca04ac4eb09d214ec1d1803b008602544b9409789ce025c4b98151034e1354323868e812f13ac27483bb0086151459140618d9611c403085110a2a142428e83ab083e0674244408380ea00cc29480ed01661d6422a845b012e01a45ac869f010626fc5b286cb076e2cda04bc0330a5201d407680b308aa1d64203802109d2025c50687c5122e020c2388a17076e280a04bc07501da101c2738919012e35bc2c78431184e0262076c065002e00cc010899901da11544e781110a5213a44ed839512a20ef4480847113861a5c2188005136103b63e488ff0106276c1de843101fa254204bc65f0b1d025601785a880eb008c019801713921ec45888021140e01d45a5809715d9020e297858f12ee1d24033407589ce0dbc205845b0e6e1cf4357875f0ef228642688b45034e01d4596816d02a225fa03ac0bf08b60dbc39b875f14322d1432380618d1e1b2a010c7b10046005c01984e70106018401080751622118404a8b2d01da2d2c1b7840b026903b66b780ec80eb00cc00b80230f620184041852301ea01d422f8b1d1ade00cc00b80230f62020c291806101ea2b9203ac0830a46018407a80750ea62824204813a80eb0184041852301ea1de403a813b963a04c66b78ae480eb139c2048a0080c326f44e480750ea6293403089a880eb1de4230858f0c8e01d44ea8d6f136d020e041806513b5020e098808300ca2d3a09ac1350e790196297816312ee1d242bd80648263118422f8b23163a14bc09880b70c2a25dc3a481b48107020c29480b2810702240418b22826b06b452e40838a5e13ac273858f02c61d24323856f0af60c7c1d0860101061d4c563878f059213d207ac4610165008e2be80170066058c6c485370b1e191c01189db164602fc5b28d6f15fd02fe273836f0816116c3bb40238066005c6c4853704ce142427480bf137a28d4585802302ba25ca011c0230fc2164a05fc0bf01ea116c22a8b591ade2bca07ac135138603d44cf4135804a02545998a27077a05744bc40bf828602fc4e189d5133e116c07ac02b012902fe0a1858f0c8e139c01280bf012a2cdc1b7840b0eed02fe0a1857d00d236ec2588431019a03fc05840b3880e28240be844c812f19ac50381cf09c502561db8a9300f335c41cd401781f2005a03ac4e7080a133a00bc01700b70294399858f0cea139c0f181ef0cde16dc49a86d30ffd005e02d80330afa1d9c4a18d73005a025c5158d8b0b1a005c2c789bf0176148432384d9026a069c14d813b048a093c03c8075163a27744fe8aa908be02ca03ac03300d2025403a8a1707ee2ae204ac0330ae225ac4ab896508c6229a03ac4e7077a105c39e87390f1e1de435884d30f76181c56a406988b61184508405b82ce002c05d806100d2163c1028325065e03d2019c03300b603dc4f04061801610c202dca5104ee2a740058431006700cc1ed8992806700cc1e28b40806700cc5b88a51003a149c1da867503c607bc33784e90736164c3a586af01be1b1437c8785167e17542528ad90c020c0c3d6879700e62b7c1b388e2806700cc6c58b5480670824594803316e20f741e3852f13262d040b687470ea226445268a9c8067081c4f083b50066264c1e4809516822a741cd8d59149900ce1048b2914a20ed40198a9d149a1d0c39b8403080a2c146b78b6a806729441048b290a5a081c4f083b5001601d405f807f034e00cc56f803f058a0f94030805a8413081c70089e0840f)))) (q (q (ReplayFast.packedGroup 6 0x26fc05d8e4500f636ac22584ab08ea065a03dc66b0cca02ec0248e450e4e380428780bb009239143938079894622da022c07b086100f601e866b0cca025c32f8069008a27ac03c80a900f7012435b403d8cd6199404b865f00d201144f580790152024402484dd042a026403a8427007a09f410083cf0a1e050c255807b0b2a02743cb8124807b01e4332866b012e197c034804513d602a40488099001619543c08049042a1eac0b984730bfa11ec04185a30afa033407f803c810707cc0ff81a90602130a03cc6650cbe01a402289eb014a26fc33584bf14b6136403c804900161adc6f88297010603bc21381c30f5611ec0b9408389420f3c213808d0a1e020a03cc66b0cca036a022c0a1021a01140348665014206cc2ed807909b2296c335865f0cca12fc08388af116e045405587e9001637c4446842711660d3c45f404580d2199405081b30bb6025c335865f0c8e0114083813d00ea180405280b10522203a022c15f090e0112058cd01129a33fa054c0730b8102863358665091212340248072813f05d4433409d827a09cc03a406987b2197c32a81090a5e01a42b64097876a10c40248493076a025c1da865500d301a40b540978cca21bc086888e812b04ac0ef87de811b046438d40839222080421d8921125a032c494408181d6163a03ac075177203e404084fd187902060408bb900eb01d460b4081937e163c0418c4501022e147008c3f01f21ccc02c8171182e00cc6f88305056a075c1e0408387b203da040c3db02b901de241850280eb09dc02c8c2a80db06cc35f401b80ea006c178806d0366020a036c06d0ad601d2036c08100ea159c2b480770bee0ba4034806c80ef10c41788a5b00ed020e52d86be810301d400d86a505e22a4203cc01b0d19007e00f85fa80eb0bc452d82fe80e3096400240418b02361201cc039008204f202cc0710b1e386c04e800b053615fc13786a70ede002c02c829b00e30a1400581bb08610166192863f0afe02d4005823300b219b4218816312ee09ac356817b052a0282037cce3182609dc655406b8cfa1a2c0c4816280d310a42cf816280c3047c0d0824904bd017e0908060804f009c02f406180d604a40c2830b08e60ff202fc0c10dee1b64378875f05961e8453084c91ad5017616280f280b7091c0a9404d8a522512023c0ff02a901060bf8179007100ce32d86510a6a007c0234023883e0eaa00fc5b90a6a179400dc6a50ca2006c34f85dd030d006e2ee8748800300040b74017800207c2001c21d03aa0df40ff80708003000c00080f90a6a362402d400380c2008c4888003003e0bec024883310ce006c00b837f0002172c33881e70cde27dc1b28667123d008e00080550081007e00d806103b6000427385350cce16440f2857d0f22010448c401b802e000c000804d0036101c020866509c6073c576401b8002007c019804d003616dc2de8db1027a012424184308037244408e80010b9619c40f381e30cde247c02e8001003e16f400d87c509d6242c0888db10066013408e81e303d607bc3c8819900be1a14419802314ce1fe42f1808d090223da011c00101aa007a00dc4eb1216000400f80330952008c0348421003501a6000801f0b7a36c4275890b0066008c27181cf123e12fc02681c308fa056c5248701110a133448d808111ad017e0cf813701ad008e00f8033095613ac4858001009a19742db8023084205fc09e401f8066013408e800109d6007c485891100be01a432984bd03fe0394326842480d3047402680331222017c275890b003e000427180e50271017e00085cb0ce2079c0f1866f138212dc48f805d835e219a019c4e7009a00cc48c4041802e000c203840b169500ce00b80030002101c20580531695006e0c885e2802f006c0008017076a0e22010c6c70a32017c18f401b80020d7c3338ae4802f0174019804100d20e945858427002e27f41ed83d912e62c8c010874b0d8a006c03f8ac680d310b4001801700ba010403484e709d624940cc89fd0002012403e8711094220dc4b9816904ca2b1a034c9fd000213ac034806f10d101a6000806910ce01be0d68b1d0ba62b92034c4270fb900ce020800309d200cc4388261084e245c05487fc806700cc27384e9126213642c740338082017400b8033163901062748901002e01744fe800311ee23fc0208493009202ac3fa4041890a20bc09388aa806712fc33a84e709d224c41308199084e075449987fd0442086c47540178006000400b8033146a000413b8ae50ed22a22019c3bf03a5005e00080170eaa2c2a00bc001008201bc298801700d22c442be89a31292194432d869f021226241bd838f083604ba00bc0170066025a037c04116460e6c000853500d23624588406980021d1c3a884eb09ce022450483a1081215bc4a48b1c809b015400040418eaa0002010c39b00662632001c0010042266400187551379005607e8040800700844cc80010a6a000c00a86650ca2196c4ea844f139e1bac23980478e92011a00ac35f0001000e00085350042266427580030dd616f423980150ca2196c023869f04aa248200ac0211332000437584711386005450f89db09020edc47f4003800214d4010899909d6139c27489cf00d2013439b86af0e861d7c21e8345087e13fc27c85ab135a000c1f782351c2e21041d189c906f6) (q (ReplayFast.packedGroup 6 0x1a414d40038026000c00d402d90aa0be440540298b1e019401480050d4a10a434f8005001e01240e886b68053001406940138026006a006c2990019005e02c8000802b005402e400d821a00b441d80290ff600bc09e883b0d5224b443688b702460c6403a82f511a20a544448599018600341418da104722a0c0fa836d04c6236c19d8e0d125d003645b813d10da20ec091831900ea0bd446882951112030c1a985f7124e051c385870d0dba005c0c6818f11b624a400680310ad60c4456581930c860f7c2714031924e051c52c88fe805f00b4086813d0ff620ec014892d10da22dc091831900ea0bd446884810b020a5447f82391112018c073402d925a1aa418c829502c2296c44488db0c9e24ba007c00f086200b4038402984221eca007c07f000b0014005c0330b1d00162c78005008a26fc1ec800b00621a942ed89eb0a9e06cc007857d0e1e0a640178029006a00da014c58f0d4a0f6403e804915ee00a201ac005008a0f3c07d402f8b1e26fc00783d9000a00c42a780450d4a27ac2be870f0c5e17ec0d9807d0016012400d821f1be200d4017854f0bb6012410088b704fa00947268060806f012447480f903f20002014c29700c1003e4bb83d90b1e001434f803103f614dc02286a50a9e27ac4df842701ba11140078049003603e4429812b1221003e1ec858f0d3e00c4352800513d601142a789bf084e037425a844512ee07ec29b81b3009204f407d802904fa0a6407780f901fe2024488809b039a02b40074031800a002c14c804901f20bfc000402f879e04aa002c07d000a00b634a86510cce19940a581a3118d008601e866c8033027c00c8020804f0da414d402583ae009416380268027060c00980370b1d004e0c08013009205dc12f829b0d3e016a009c3d901b10036009800c8057031c089402981f60802013c2bd05923052012c03f00a20aec0eb402386ce003e56d81df001e2f42010c0a70fc90066056809e802b1dc40ef400f857a2f0a003c943005a362c2c789bf01ee03e439980c5093e10740b881b700ae06aa000c80f000204044324001800e37743ae800f004e008413b8cc906de1cdc3578743005203a4000856f0a2a15f46628a0b0056331a000c36f0e7a1e3c3a086c50e6e1d7c357845b04ee005400c85110a12147434786391b12191c3308cc510d632e408785c903c2331c0008497198610f41e28465004500663a186af081609dc0158cc70002330c1e280bd198a022424b827f07e232e420882ed0bd100063af86af04ee29fc1158025023a0edc2a089e908d200c43b98085082200bc5cc801901c22ba40718000805f03f40c0802f088e0f6c0a284df0d3e024c02540318076010c0c58b98805736c4365846519860edc2a0837706a22e6401d818a802b16ac2d68cc71b621b2c2328cc3002a0ddc5cc402986de1cf43c7845b0a5a0f6405b80f10c8e198430086150b9e06242d5869f079900860138c83001e001c6ee875d081631942c789bf0cce219422d836f0e6e1abc3a180210a5e03a4014802b18fe29dc24a8dbb03b100ae29780271906003c6ee875d0816099c31588f28053320c1ed83c5171e31f43718377082211946d88c81071e0e5c63f40218b1e26fc6c4874918fe06ac53b849503b211cc5984007804e003c00380310a661d9c487858f137e199c33081ab0042320c1f48c7f0812219c19e88af03ae0ac4171825e8043003c4bb869f0a6e243c3b38075004e09dc0648cc9198a041466383cf00bd001e03a8027001e1d74003852d04ee332422e84410e821be401080c110c9008603a8277199211740d6853500f232e408182bf0041001e08080068043102c01483810a4a0ed401080e8800f1d7400780271906102c632808707d200ac003807510ca01343ca87370e8231b43a186c9015e037c0208d89008d01062848040808f31fc53b849502360762020c58f10ce0cfc19e80b9056100ae3ae8075004e003c0158d891b16148429a858f01d2219418286470082319464183e90816135c4338495067a0fec45882930fd5010600380c904ee1cd44728cc880571d740078075004e340c08088650a361cdc3a087430df203046328c8318fe0e5c3ca8c8118da01041f5400f801e009e01e858e801f003c5f2802717e22fb422d80531b12362c2be85050a12163c5f78bc50c8e2f8c015804701920f045bc804f0c6e2f9a015cbc500562fc456d8bdb078216bc5bc80cf009e17ba023c10f0bd216742d982cf056a0cf40238bd300da37f45bc404785c602e41708047022d014e5f68bf117ca2f645f4885300a601d45e28575011e116c1e187370e7a1d0c3c783f5072e12545f581110236112c5ed868f0c8e21aa029cbe517e2214c28d87410df203045e24027978a14d46c48be900a6003c5f681b917ca2f8c33387650322059450f8bdb04fe2faa007c90f0b1e1a7c4bb803d17c619843338bc517da14dc5f883cf1bba017c03a800f004e2faa01ac03501a2072a03cc5bf1cd501b616a841680d30a642164045809200f433580910016195433283c507b21e040368049007a19ac048848d06e2207a01ec0690cbe19940228079007a19ac07c8be280f301ec26c803d137e01a4335865f0cca01cc2ed81b313d6071404181711c022dbc1018078810701cc2ed8bf117d6041c45b845502ad01ee335803d17c6) (ReplayFast.packedGroup 4 0x140038009001e097c013804d06ea004c01188c1078a29ec4bb89bf0d0e110c11f86f50e3e005403b8028802b0d74167802d15a60c1a009c67b05c6071a008c00f005e013401f858f000e002433d800512ee26fc0088013004e00642c7803706ea37a453d8007000a26fc0078001002a00f441f80ab015a1074018803304c600ac49e83128023097c14a810b048a01dc02580008013003c04581b1035600fa003c58f005e01ac2bc868b036225dc007803b007e001c026890f0d0a00144df825f00920a340cd837506d21e8c20d8421037a004425d89c103fa0bac12680090d9e06fc012800100531aec460401188421a2c008802905d6028c0fe8038800f003c52d8006800b163c007873314b6001403580078092097a002c02f0b1e1ccc027825300a215f40038d8d09b20012028c58f001e1ccc52d8037009e0a2c021404f805e003c0dd40298b4a1e92009c0290025009e0148026803300a400c404d80520202025c02903b9012601481ec808f1a7c033404580520532021c02902f501060148140807f00a4039403d80520bea01dc69f0d5900de014829a806b00a4114403380521f52018c0290fb100b62fe81e8803f00b442d401d83f220ec46182f51141002e00e8def09f204fa002c00f000a002c00f886f00e500be01484308027))) (q (ReplayFast.packedGroup 3 0x4f419982b10602006422b81430085004633580270056084a005c00f036607fc0fb812d04bd000e14a858f001e00040d9802f090e001c00486830cf6011412f810b048e000c35f80208007001c2c7802f001219ec0008487000a120400781b3000600d401589bf0cd6069400b801d0b1e191c01783b5000a29ec0008601090e003c0d9801702b21f7c04a82250f7e002c00f84cb00dd000e007801b002d00062c7802f000a003c026801114b6000c01b810b00010046017858f000e00240028977137e003c12f8011052a042c1228077103e0002008c00f005e01342c78005006e0dd46f480010b1e00bc01f80370022) (q (ReplayFast.packedGroup 1 0x112001c001000e015402140018b1e00bc00380090d0619ec4bb800f14f6000424381b3000600dc020800d0016004433684dd14f6001c00289bf001e) (ReplayFast.packedGroup 0 0xbc1ed858f12ee001c000852f008d00062c780010cce003c00181f71b5a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22337 : (runProg 6 (evenMask 217) (s22337,get4 s22337 0) p22337).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h22 h30 h44 h48 h82 h84 h86 h88 h90 h102 h104 h106 h108 h112 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u120 := (R u118 (R u104 (R u88 Z2901 88) 104) 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22337 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4899 u48 48) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z749 79),Z6134,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1922 u102 102),Z6997,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z3071⟩,⟨⟨Z189,(R Z5457 u106 106),Z189,Z189⟩,⟨(R Z1153 u24 24),Z6302,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 Z2276 108),(R Z7232 u82 82),(R u108 Z2276 108),(R u108 Z2276 108)⟩,(R u127 Z3252 127)⟩,⟨⟨Z406,(R (R Z5775 u48 48) u112 112),Z406,Z406⟩,⟨Z1407,(R Z6524 u30 30),Z1407,Z1407⟩,⟨(R u49 Z2520 49),(R Z7642 u30 30),(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3506⟩,⟨⟨(R u108 Z606 108),Z6000,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1734,(R Z6731 u82 82),Z1734,Z1734⟩,(R u113 Z2738 113),Z3773⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4980,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u79 Z787 79),(R Z6172 u82 82),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2013 104),(R Z7050 u82 82),(R u104 Z2013 104),(R u104 Z2013 104)⟩,(R u108 Z3111 108)⟩,⟨⟨(R u65 Z239 65),(R (R Z5535 u90 90) u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1247,Z6404,Z1247,Z1247⟩,⟨Z2314,(R Z7262 u82 82),Z2314,Z2314⟩,(R u63 Z3271 63)⟩,⟨⟨Z469,(R (R (R Z5819 u48 48) u106 106) u112 112),Z469,Z469⟩,⟨Z1464,Z6558,Z1464,Z1464⟩,⟨Z2541,Z7745,Z2541,Z2541⟩,Z3589⟩,⟨⟨(R u79 Z659 79),(R Z6036 u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1789,Z6790,Z1789,Z1789⟩,(R u127 Z2849 127),Z3849⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5050,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z940 u20 20),(R Z6210 u82 82),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2107,Z7112,Z2107,Z2107⟩,(R u127 Z3162 127)⟩,⟨⟨(R u15 Z305 15),(R (R (R Z5582 u48 48) u90 90) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1297,(R Z6450 u30 30),Z1297,Z1297⟩,⟨Z2353,Z7424,Z2353,Z2353⟩,Z3353⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z5890,(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1547 u86 86) u90 90),Z6599,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R u49 Z2597 49),Z3641⟩,⟨⟨Z709,Z6066,Z709,Z709⟩,⟨(R u108 Z1846 108),Z6900,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u113 Z2952 113),Z3886⟩⟩,⟨⟨⟨Z146,(R (R Z5153 u48 48) u112 112),Z146,Z146⟩,⟨Z1023,(R Z6252 u30 30),Z1023,Z1023⟩,⟨Z2156,Z7171,Z2156,Z2156⟩,(R u118 Z3218 118)⟩,⟨⟨Z354,(R (R Z5718 u102 102) u106 106),Z354,Z354⟩,⟨Z1381,Z6492,Z1381,Z1381⟩,⟨(R (R Z2398 u102 102) u112 112),Z7475,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,Z3439⟩,⟨⟨Z567,Z5968,Z567,Z567⟩,⟨(R (R Z1628 u24 24) u30 30),Z6670,(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,(R Z2670 u20 20),Z3699⟩,⟨⟨(R u15 Z728 15),Z6099,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1871,Z6970,Z1871,Z1871⟩,(R Z3013 u90 90),(R Z4813 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4914 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z753 79),Z6140,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1933,Z7008,Z1933,Z1933⟩,Z3089⟩,⟨⟨(R u1 Z201 1),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 Z1159 88),Z6311,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R Z7238 u30 30) u82 82),(R (R u108 (R Z2289 u106 106) 108) u112 112),(R (R u108 (R Z2289 u106 106) 108) u112 112)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u1 Z426 1),(R Z5791 u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1418 u20 20),Z6534,(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u113 Z2527 113),Z7651,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3538⟩,⟨⟨(R u108 Z611 108),Z6016,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6742,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R (R u118 (R Z2800 u102 102) 118) u120 120),Z3799⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5008 u48 48) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z810 u112 112),(R Z6184 u82 82),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),Z7067,(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2077 u102 102) 104) u112 112) u120 120)⟩,Z3115⟩,⟨⟨Z262,(R Z5540 u90 90),Z262,Z262⟩,⟨Z1260,Z6411,Z1260,Z1260⟩,⟨Z2327,(R Z7282 u82 82),Z2327,Z2327⟩,(R u127 Z3297 127)⟩,⟨⟨Z478,(R (R (R Z5843 u48 48) u106 106) u112 112),Z478,Z478⟩,⟨Z1481,Z6567,Z1481,Z1481⟩,⟨(R u49 Z2549 49),Z7763,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3614⟩,⟨⟨Z680,Z6043,Z680,Z680⟩,⟨Z1809,(R Z6836 u30 30),Z1809,Z1809⟩,(R (R (R Z2883 u24 24) u40 40) u54 54),Z3863⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5104 u90 90),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z950 84),(R Z6220 u82 82),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z2133 u106 106),(R Z7124 u30 30),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3183⟩,⟨⟨(R u15 Z318 15),(R (R Z5613 u48 48) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1304,Z6456,Z1304,Z1304⟩,⟨Z2358,Z7430,Z2358,Z2358⟩,Z3380⟩,⟨⟨(R u15 Z525 15),Z5918,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R (R Z1552 u86 86) u90 90),Z6614,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,(R u113 Z2622 113),Z3649⟩,⟨⟨Z713,Z6071,Z713,Z713⟩,⟨(R u104 Z1851 104),(R Z6907 u82 82),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u113 Z2958 113),(R (R (R Z4658 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5168 u48 48) u112 112),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1039,Z6258,Z1039,Z1039⟩,⟨Z2204,(R Z7196 u82 82),Z2204,Z2204⟩,Z3222⟩,⟨⟨Z380,(R (R (R Z5734 u48 48) u106 106) u112 112),Z380,Z380⟩,⟨Z1389,(R Z6498 u30 30),Z1389,Z1389⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7578 u30 30),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3463⟩,⟨⟨Z579,Z5982,Z579,Z579⟩,⟨(R u88 Z1646 88),Z6698,(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R u84 Z2688 84),Z3719⟩,⟨⟨(R u15 Z735 15),Z6106,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1885,Z6974,Z1885,Z1885⟩,(R (R Z3017 u90 90) u106 106),(R (R (R Z4822 u48 48) u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4952 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u15 Z759 15),Z6155,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1977,Z7031,Z1977,Z1977⟩,(R u108 Z3100 108)⟩,⟨⟨(R u65 Z221 65),(R (R Z5514 u90 90) u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1171,Z6326,Z1171,Z1171⟩,⟨(R (R u108 Z2293 108) u112 112),(R (R Z7247 u30 30) u82 82),(R (R u108 Z2293 108) u112 112),(R (R u108 Z2293 108) u112 112)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5798 u48 48) u102 102) u106 106) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1427,Z6539,Z1427,Z1427⟩,⟨(R u113 Z2531 113),Z7684,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3555⟩,⟨⟨(R u15 Z634 15),Z6026,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z6754 u82 82),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u118 (R (R Z2804 u86 86) u102 102) 118),Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5022 u102 102) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z6192 u30 30) u82 82),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120),(R Z7096 u30 30),(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2082 u102 102) 104) u112 112) u120 120)⟩,(R u63 Z3127 63)⟩,⟨⟨Z275,(R (R Z5559 u90 90) u106 106),Z275,Z275⟩,⟨(R Z1283 u90 90),Z6420,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2339,Z7331,Z2339,Z2339⟩,Z3320⟩,⟨⟨Z484,(R (R Z5853 u48 48) u112 112),Z484,Z484⟩,⟨Z1495,Z6578,Z1495,Z1495⟩,⟨(R u113 Z2569 113),Z7812,(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3618⟩,⟨⟨(R Z695 u30 30),Z6055,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1815,Z6870,Z1815,Z1815⟩,(R u49 Z2927 49),Z3873⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5116,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z6231 u82 82),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2142,Z7134,Z2142,Z2142⟩,(R u118 Z3208 118)⟩,⟨⟨(R u79 Z334 79),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1343,Z6472,Z1343,Z1343⟩,⟨(R Z2370 u48 48),(R Z7435 u30 30),(R Z2370 u48 48),(R Z2370 u48 48)⟩,Z3397⟩,⟨⟨(R u79 Z544 79),Z5955,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6620,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u113 Z2633 113),Z3665⟩,⟨⟨Z717,Z6080,Z717,Z717⟩,⟨(R u104 Z1856 104),(R Z6916 u82 82),(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2987,(R (R Z4747 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5179 u48 48) u112 112),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1072 u86 86),Z6272,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 Z2217 108),(R Z7217 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,(R u63 Z3239 63)⟩,⟨⟨Z390,(R (R Z5748 u48 48) u112 112),Z390,Z390⟩,⟨Z1394,(R Z6510 u30 30),Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7596,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3488⟩,⟨⟨(R Z590 u44 44),Z5990,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6707,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2712 49),Z3737⟩,⟨⟨(R u15 Z741 15),Z6122,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1893,Z6981,Z1893,Z1893⟩,(R u127 Z3045 127),Z4857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4972 u90 90) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u15 Z764 15),Z6160,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2004 104),(R (R Z7042 u30 30) u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u65 Z232 65),(R Z5522 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z6338,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2301,(R Z7253 u82 82),Z2301,Z2301⟩,Z3264⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5807 u48 48) u102 102) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u84 Z1438 84),Z6548,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u113 Z2536 113),(R Z7702 u30 30),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3572⟩,⟨⟨(R u79 Z648 79),Z6031,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1783,Z6781,Z1783,Z1783⟩,(R u63 Z2815 63),Z3842⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5035,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z917,(R Z6198 u82 82),Z917,Z917⟩,⟨Z2095,Z7104,Z2095,Z2095⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R (R Z5569 u90 90) u106 106) u120 120),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨Z1290,Z6439,Z1290,Z1290⟩,⟨Z2344,Z7411,Z2344,Z2344⟩,Z3327⟩,⟨⟨(R Z506 u90 90),(R (R (R Z5869 u48 48) u112 112) u120 120),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1529,Z6588,Z1529,Z1529⟩,⟨(R u113 Z2575 113),Z7850,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3633⟩,⟨⟨Z705,(R Z6060 u30 30),Z705,Z705⟩,⟨Z1822,Z6889,Z1822,Z1822⟩,(R u113 Z2940 113),Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5141 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z6244,(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2146,Z7159,Z2146,Z2146⟩,Z3213⟩,⟨⟨(R u79 Z343 79),(R Z5688 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1369,Z6482,Z1369,Z1369⟩,⟨Z2384,Z7444,Z2384,Z2384⟩,Z3418⟩,⟨⟨(R u79 Z556 79),Z5960,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6659,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2647,Z3680⟩,⟨⟨Z721,Z6090,Z721,Z721⟩,⟨(R u108 (R u104 Z1861 104) 108),Z6934,(R u108 (R u104 Z1861 104) 108),(R u108 (R u104 Z1861 104) 108)⟩,Z2991,Z4756⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z5418 u90 90),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54),Z6284,(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1100 22) u24 24) u30 30) u54 54)⟩,⟨(R u108 Z2224 108),(R (R Z7227 u30 30) u82 82),(R u108 Z2224 108),(R u108 Z2224 108)⟩,(R u127 Z3248 127)⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z5758 u102 102) u120 120),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1400,(R Z6519 u30 30),Z1400,Z1400⟩,⟨(R u49 Z2515 49),Z7622,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3496⟩,⟨⟨(R u108 Z600 108),Z5995,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6719,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u118 (R u113 Z2727 113) 118),Z3746⟩,⟨⟨(R u79 Z745 79),(R Z6128 u30 30),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1911,(R Z6989 u30 30),Z1911,Z1911⟩,(R u127 Z3057 127),(R (R (R Z4872 u48 48) u102 102) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4908,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z750 79),Z6135,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1923,Z6998,Z1923,Z1923⟩,Z3073⟩,⟨⟨Z194,(R (R Z5474 u102 102) u106 106),Z194,Z194⟩,⟨(R Z1154 u24 24),Z6304,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u108 Z2277 108),(R Z7234 u82 82),(R u108 Z2277 108),(R u108 Z2277 108)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5779 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1410,(R Z6530 u30 30),Z1410,Z1410⟩,⟨(R u49 Z2524 49),Z7644,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3528⟩,⟨⟨(R u108 Z607 108),Z6006,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1735,Z6735,Z1735,Z1735⟩,(R u113 Z2739 113),Z3774⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4987 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u79 Z789 79),(R Z6174 u82 82),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2019,(R Z7052 u82 82),Z2019,Z2019⟩,Z3112⟩,⟨⟨Z244,(R Z5536 u90 90),Z244,Z244⟩,⟨Z1248,(R Z6406 u30 30),Z1248,Z1248⟩,⟨Z2318,(R Z7264 u82 82),Z2318,Z2318⟩,(R u63 Z3273 63)⟩,⟨⟨Z471,(R (R Z5824 u48 48) u112 112),Z471,Z471⟩,⟨(R Z1471 u30 30),Z6559,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2543 49),Z7755,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3591⟩,⟨⟨(R u79 Z660 79),Z6038,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1791,Z6817,Z1791,Z1791⟩,(R u127 Z2850 127),Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5052 u48 48) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z941 u20 20),(R Z6211 u82 82),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2108,Z7114,Z2108,Z2108⟩,(R u127 Z3164 127)⟩,⟨⟨(R u15 Z308 15),(R Z5601 u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1298,(R Z6452 u30 30),Z1298,Z1298⟩,⟨Z2354,Z7425,Z2354,Z2354⟩,Z3357⟩,⟨⟨(R (R Z511 u90 90) u106 106),Z5891,(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R (R Z1548 u86 86) u90 90),Z6600,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,(R u49 Z2598 49),Z3642⟩,⟨⟨Z710,Z6067,Z710,Z710⟩,⟨Z1848,(R Z6904 u82 82),Z1848,Z1848⟩,(R u113 Z2953 113),(R (R Z4354 u48 48) u112 112)⟩⟩,⟨⟨⟨Z159,(R (R Z5158 u102 102) u106 106),Z159,Z159⟩,⟨(R u22 Z1025 22),Z6254,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2157 u44 44),(R (R Z7177 u30 30) u82 82),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3219⟩,⟨⟨Z364,(R (R (R Z5721 u48 48) u102 102) u112 112),Z364,Z364⟩,⟨Z1382,(R Z6494 u30 30),Z1382,Z1382⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z7485,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,Z3456⟩,⟨⟨Z568,Z5970,Z568,Z568⟩,⟨(R Z1629 u30 30),Z6672,(R Z1629 u30 30),(R Z1629 u30 30)⟩,(R Z2671 u20 20),Z3703⟩,⟨⟨(R u15 Z730 15),Z6100,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1873,(R Z6971 u30 30),Z1873,Z1873⟩,(R (R Z3014 u90 90) u106 106),(R Z4815 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4917 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z754 79),Z6146,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1942,Z7013,Z1942,Z1942⟩,(R Z3094 u44 44)⟩,⟨⟨(R u1 Z206 1),(R Z5509 u90 90),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1161 88),Z6312,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R u108 (R Z2290 u106 106) 108) u112 112),(R (R Z7240 u30 30) u82 82),(R (R u108 (R Z2290 u106 106) 108) u112 112),(R (R u108 (R Z2290 u106 106) 108) u112 112)⟩,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5792 u48 48) u102 102) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1420 u20 20),Z6535,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u113 Z2528 113),Z7663,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3539⟩,⟨⟨Z612,Z6018,Z612,Z612⟩,⟨(R (R Z1760 u102 102) u106 106),Z6747,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,(R (R u118 (R Z2801 u86 86) 118) u120 120),Z3800⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5010,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z6186 u82 82),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),Z7070,(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u22 Z263 22),(R (R (R Z5547 u48 48) u90 90) u112 112),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1273,Z6412,Z1273,Z1273⟩,⟨Z2328,(R Z7289 u82 82),Z2328,Z2328⟩,(R (R Z3316 u112 112) u120 120)⟩,⟨⟨Z480,(R Z5845 u106 106),Z480,Z480⟩,⟨Z1482,Z6568,Z1482,Z1482⟩,⟨(R u49 Z2550 49),Z7765,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3615⟩,⟨⟨Z686,Z6050,Z686,Z686⟩,⟨Z1812,Z6842,Z1812,Z1812⟩,Z2912,Z3864⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5108 u90 90) u106 106),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z951 84),(R Z6222 u82 82),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2134 u106 106),(R Z7127 u30 30),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3189⟩,⟨⟨(R u15 Z320 15),(R (R Z5618 u102 102) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1308,Z6458,Z1308,Z1308⟩,⟨Z2366,Z7431,Z2366,Z2366⟩,Z3392⟩,⟨⟨(R u15 Z531 15),Z5930,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1553,Z6615,Z1553,Z1553⟩,(R u113 Z2623 113),Z3651⟩,⟨⟨Z714,Z6072,Z714,Z714⟩,⟨(R u108 Z1852 108),(R Z6909 u82 82),(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2965,(R Z4737 u90 90)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5173 u106 106),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1063,Z6260,Z1063,Z1063⟩,⟨(R Z2210 u44 44),(R Z7201 u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u118 Z3223 118)⟩,⟨⟨(R u88 Z382 88),(R (R Z5739 u48 48) u112 112),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1390,(R Z6500 u30 30),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7580 u30 30),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3464⟩,⟨⟨Z582,Z5983,Z582,Z582⟩,⟨(R u88 Z1647 88),Z6699,(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u84 Z2693 84),Z3722⟩,⟨⟨(R u15 Z737 15),Z6108,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1886,Z6976,Z1886,Z1886⟩,(R u63 Z3024 63),Z4827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4966 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u15 Z760 15),Z6156,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1989,Z7033,Z1989,Z1989⟩,Z3101⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5517 u48 48) u90 90) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1181,Z6328,Z1181,Z1181⟩,⟨(R (R u108 (R Z2294 u106 106) 108) u112 112),(R Z7248 u82 82),(R (R u108 (R Z2294 u106 106) 108) u112 112),(R (R u108 (R Z2294 u106 106) 108) u112 112)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5799 u102 102) u106 106) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1428 84),Z6540,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2533 113),(R Z7688 u30 30),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3559⟩,⟨⟨(R u79 Z645 79),Z6027,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1765,(R Z6755 u82 82),Z1765,Z1765⟩,(R (R u118 (R (R Z2805 u86 86) u102 102) 118) u120 120),Z3829⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5025 u48 48) u102 102) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z6194 u82 82),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2083,Z7097,Z2083,Z2083⟩,(R u63 Z3128 63)⟩,⟨⟨Z284,(R (R (R Z5562 u48 48) u90 90) u112 112),Z284,Z284⟩,⟨(R Z1285 u90 90),Z6428,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2340,Z7356,Z2340,Z2340⟩,Z3323⟩,⟨⟨Z485,(R (R (R Z5857 u48 48) u112 112) u120 120),Z485,Z485⟩,⟨Z1496,Z6579,Z1496,Z1496⟩,⟨(R u113 Z2570 113),Z7837,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3619⟩,⟨⟨Z702,Z6056,Z702,Z702⟩,⟨Z1817,Z6873,Z1817,Z1817⟩,(R u49 Z2929 49),Z3875⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5120 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z6232 u82 82),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2143,Z7136,Z2143,Z2143⟩,Z3209⟩,⟨⟨(R u79 Z335 79),(R (R Z5648 u48 48) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1344,Z6478,Z1344,Z1344⟩,⟨(R Z2371 u48 48),(R Z7440 u30 30),(R Z2371 u48 48),(R Z2371 u48 48)⟩,Z3399⟩,⟨⟨(R u79 Z545 79),Z5956,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6626,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2634 113),Z3666⟩,⟨⟨Z718,Z6086,Z718,Z718⟩,⟨(R u104 Z1857 104),Z6920,(R u104 Z1857 104),(R u104 Z1857 104)⟩,Z2988,Z4749⟩⟩,⟨⟨⟨(R u84 Z177 84),(R (R Z5183 u48 48) u112 112),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1074 u86 86),Z6278,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 Z2218 108),(R Z7218 u82 82),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u88 Z391 88),(R (R Z5754 u102 102) u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1395,(R Z6511 u30 30),Z1395,Z1395⟩,⟨(R u49 Z2509 49),Z7601,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3489⟩,⟨⟨Z593,Z5991,Z593,Z593⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6708,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2717 49),Z3739⟩,⟨⟨(R u79 Z742 79),Z6124,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1894,(R Z6982 u30 30),Z1894,Z1894⟩,(R u127 Z3049 127),(R Z4859 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z4975 u48 48) u90 90) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u15 Z766 15),Z6166,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2006 104),(R Z7043 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,Z3108⟩,⟨⟨(R u65 Z233 65),(R (R Z5525 u90 90) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),Z6346,(R (R u88 (R Z1232 u86 86) 88) u120 120),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨Z2303,(R Z7254 u82 82),Z2303,Z2303⟩,(R u63 Z3265 63)⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z5811 u48 48) u102 102) u112 112) u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u84 Z1440 84),Z6554,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2537 113),(R Z7711 u30 30),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3575⟩,⟨⟨(R u79 Z656 79),Z6032,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1786,(R Z6782 u30 30),Z1786,Z1786⟩,(R u63 Z2820 63),Z3843⟩⟩,⟨⟨⟨Z88,(R (R (R Z5038 u48 48) u106 106) u112 112),Z88,Z88⟩,⟨Z934,(R Z6200 u82 82),Z934,Z934⟩,⟨Z2096,Z7106,Z2096,Z2096⟩,(R u127 Z3152 127)⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R (R Z5573 u48 48) u90 90) u112 112),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨Z1291,Z6440,Z1291,Z1291⟩,⟨Z2345,Z7419,Z2345,Z2345⟩,Z3328⟩,⟨⟨(R Z507 u106 106),Z5879,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1530,Z6590,Z1530,Z1530⟩,Z2594,Z3635⟩,⟨⟨Z706,Z6062,Z706,Z706⟩,⟨Z1828,Z6891,Z1828,Z1828⟩,(R u113 Z2943 113),Z3883⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5144 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z6246,(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2153,Z7160,Z2153,Z2153⟩,(R u118 Z3214 118)⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1370,Z6484,Z1370,Z1370⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z7449,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,Z3420⟩,⟨⟨(R u79 Z557 79),(R Z5962 u82 82),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6660,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2655,Z3682⟩,⟨⟨Z722,Z6091,Z722,Z722⟩,⟨(R u108 (R u104 Z1862 104) 108),Z6959,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,Z2992,Z4758⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z5420 u90 90),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54),Z6290,(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54),(R (R (R (R u22 Z1102 22) u24 24) u30 30) u54 54)⟩,⟨(R u108 Z2225 108),(R Z7228 u82 82),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u127 Z3249 127)⟩,⟨⟨(R u104 Z397 104),(R Z5761 u106 106),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1401,(R Z6520 u30 30),Z1401,Z1401⟩,⟨(R u49 Z2516 49),Z7629,(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3498⟩,⟨⟨(R u108 Z601 108),Z5996,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6721,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u118 (R u113 Z2731 113) 118),Z3756⟩,⟨⟨(R u79 Z746 79),Z6130,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1918 u102 102),(R Z6991 u30 30),(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u127 Z3062 127),(R (R (R Z4885 u48 48) u106 106) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4910,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u79 Z751 79),Z6136,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1929,Z7000,Z1929,Z1929⟩,Z3082⟩,⟨⟨(R u1 Z199 1),(R (R (R Z5477 u48 48) u102 102) u112 112),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u88 Z1156 88),(R Z6306 u30 30),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u108 Z2278 108),(R Z7235 u82 82),(R u108 Z2278 108),(R u108 Z2278 108)⟩,(R u127 Z3254 127)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5783 u48 48) u112 112) u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1413,(R Z6531 u30 30),Z1413,Z1413⟩,⟨(R u113 Z2525 113),Z7646,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3531⟩,⟨⟨(R u108 Z609 108),Z6008,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1736,Z6736,Z1736,Z1736⟩,(R u113 Z2744 113),Z3793⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4989,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u79 Z790 79),(R Z6176 u82 82),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2029,Z7058,Z2029,Z2029⟩,(R u108 Z3113 108)⟩,⟨⟨Z247,(R Z5537 u90 90),Z247,Z247⟩,⟨Z1256,(R Z6408 u30 30),Z1256,Z1256⟩,⟨Z2319,(R Z7268 u82 82),Z2319,Z2319⟩,(R u127 Z3291 127)⟩,⟨⟨Z472,(R (R Z5828 u48 48) u112 112),Z472,Z472⟩,⟨Z1478,Z6560,Z1478,Z1478⟩,⟨(R u49 Z2544 49),Z7756,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3596⟩,⟨⟨Z669,Z6040,Z669,Z669⟩,⟨Z1796,(R Z6829 u30 30),Z1796,Z1796⟩,(R u127 Z2852 127),Z3858⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5053 u48 48) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z948 84),(R Z6212 u82 82),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2130 u106 106),Z7115,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z309 15),(R (R Z5604 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1302,Z6454,Z1302,Z1302⟩,⟨Z2355,Z7426,Z2355,Z2355⟩,Z3359⟩,⟨⟨(R u15 Z518 15),Z5914,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1549 u90 90),Z6607,(R Z1549 u90 90),(R Z1549 u90 90)⟩,(R u49 Z2610 49),Z3644⟩,⟨⟨Z711,Z6068,Z711,Z711⟩,⟨(R u108 (R u104 Z1849 104) 108),(R Z6905 u82 82),(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,(R u113 Z2955 113),(R (R (R Z4606 u48 48) u102 102) u112 112)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5160 u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1037,Z6255,Z1037,Z1037⟩,⟨Z2189,(R Z7190 u82 82),Z2189,Z2189⟩,(R u118 Z3220 118)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5725 u106 106),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1383,(R Z6495 u30 30),Z1383,Z1383⟩,⟨Z2401,(R Z7567 u30 30),Z2401,Z2401⟩,Z3458⟩,⟨⟨Z576,Z5979,Z576,Z576⟩,⟨(R (R Z1630 u24 24) u30 30),Z6691,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,(R Z2673 u20 20),Z3713⟩,⟨⟨(R u15 Z732 15),(R Z6102 u82 82),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1874,Z6972,Z1874,Z1874⟩,(R (R Z3015 u90 90) u106 106),(R (R Z4817 u90 90) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4918 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z757 79),Z6147,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1947 u40 40) u54 54),Z7023,(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,(R Z3096 u44 44)⟩,⟨⟨(R u1 Z207 1),(R Z5510 u90 90),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u88 Z1162 88),Z6314,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R Z7244 u30 30) u82 82),(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,(R u127 Z3258 127)⟩,⟨⟨(R u65 Z437 65),(R (R Z5796 u102 102) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u84 Z1425 84),Z6536,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u113 Z2529 113),Z7674,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3542⟩,⟨⟨(R u15 Z621 15),Z6019,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1761 u102 102),(R Z6751 u82 82),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R (R u118 (R (R Z2802 u86 86) u102 102) 118) u120 120),Z3808⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5012 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z6188 u82 82),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),Z7081,(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120),(R (R (R u104 (R Z2080 u102 102) 104) u112 112) u120 120)⟩,(R u108 Z3117 108)⟩,⟨⟨(R u22 Z267 22),(R (R (R Z5552 u90 90) u102 102) u106 106),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1274,Z6414,Z1274,Z1274⟩,⟨Z2330,(R Z7291 u82 82),Z2330,Z2330⟩,Z3317⟩,⟨⟨Z481,(R (R (R (R Z5847 u48 48) u106 106) u112 112) u120 120),Z481,Z481⟩,⟨Z1490,Z6571,Z1490,Z1490⟩,⟨(R u49 Z2551 49),Z7767,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3616⟩,⟨⟨Z689,Z6051,Z689,Z689⟩,⟨Z1813,Z6844,Z1813,Z1813⟩,(R u49 Z2920 49),Z3866⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5111 u48 48) u90 90) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z969,(R Z6224 u82 82),Z969,Z969⟩,⟨Z2135,Z7131,Z2135,Z2135⟩,(R Z3200 u30 30)⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5621 u48 48) u102 102) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1311 u30 30),Z6460,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2367,Z7433,Z2367,Z2367⟩,Z3394⟩,⟨⟨(R u79 Z539 79),Z5942,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6616,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u113 Z2624 113),Z3661⟩,⟨⟨Z715,Z6078,Z715,Z715⟩,⟨(R u108 Z1853 108),(R Z6913 u82 82),(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2981,Z4738⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R (R Z5174 u48 48) u106 106) u112 112),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R Z1070 u86 86),Z6264,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2212 u44 44),(R Z7215 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3226⟩,⟨⟨(R u104 Z386 104),(R (R Z5743 u48 48) u112 112),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1392,(R Z6503 u30 30),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7584 u30 30),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3465⟩,⟨⟨(R Z587 u44 44),Z5984,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1655,Z6700,Z1655,Z1655⟩,(R Z2694 u120 120),Z3724⟩,⟨⟨(R u15 Z738 15),Z6112,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1887,Z6978,Z1887,Z1887⟩,(R u63 Z3025 63),Z4836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4967 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u15 Z761 15),Z6158,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1990,(R Z7040 u82 82),Z1990,Z1990⟩,(R u108 Z3105 108)⟩,⟨⟨(R u65 Z226 65),(R Z5519 u90 90),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z6334,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2295,(R Z7249 u82 82),Z2295,Z2295⟩,(R u127 Z3262 127)⟩,⟨⟨(R u65 Z447 65),(R Z5802 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u84 Z1429 84),Z6546,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2534 113),(R Z7694 u30 30),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3560⟩,⟨⟨(R u79 Z646 79),Z6028,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1770,(R Z6761 u82 82),Z1770,Z1770⟩,Z2806,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5028 u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z6195 u82 82),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2084,Z7098,Z2084,Z2084⟩,(R u63 Z3137 63)⟩,⟨⟨(R Z294 u86 86),(R (R Z5567 u90 90) u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1286 u90 90),Z6436,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2342,Z7361,Z2342,Z2342⟩,Z3324⟩,⟨⟨Z486,(R (R (R Z5863 u48 48) u112 112) u120 120),Z486,Z486⟩,⟨Z1497,Z6580,Z1497,Z1497⟩,⟨(R u118 (R u113 Z2572 113) 118),Z7839,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,Z3620⟩,⟨⟨Z703,(R Z6058 u30 30),Z703,Z703⟩,⟨Z1818,Z6880,Z1818,Z1818⟩,(R u49 Z2930 49),Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5123 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u84 Z1004 84),Z6236,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2144,Z7144,Z2144,Z2144⟩,(R u118 Z3211 118)⟩,⟨⟨(R u79 Z340 79),(R Z5656 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1364,Z6479,Z1364,Z1364⟩,⟨(R Z2372 u48 48),(R Z7441 u30 30),(R Z2372 u48 48),(R Z2372 u48 48)⟩,Z3412⟩,⟨⟨(R u79 Z550 79),Z5958,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6627,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2635 113),Z3668⟩,⟨⟨Z719,Z6087,Z719,Z719⟩,⟨(R u108 Z1858 108),(R Z6921 u30 30),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2989,Z4753⟩⟩,⟨⟨⟨Z178,(R (R (R Z5187 u48 48) u112 112) u120 120),Z178,Z178⟩,⟨Z1075,Z6280,Z1075,Z1075⟩,⟨(R u108 Z2219 108),(R Z7224 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u63 Z3244 63)⟩,⟨⟨(R u104 Z392 104),(R Z5756 u102 102),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1397,(R Z6512 u30 30),Z1397,Z1397⟩,⟨(R u49 Z2511 49),Z7604,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3493⟩,⟨⟨Z594,Z5992,Z594,Z594⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6713,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2719 49),Z3741⟩,⟨⟨(R u79 Z743 79),(R Z6126 u30 30),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1896,(R Z6986 u30 30),Z1896,Z1896⟩,(R u127 Z3050 127),(R (R Z4864 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4976 u90 90) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z785 79),Z6168,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 Z2007 104),(R Z7044 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,(R u108 Z3109 108)⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5528 u48 48) u90 90) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1235,Z6347,Z1235,Z1235⟩,⟨Z2304,(R Z7256 u82 82),Z2304,Z2304⟩,(R u63 Z3266 63)⟩,⟨⟨Z459,(R (R (R Z5812 u48 48) u102 102) u112 112),Z459,Z459⟩,⟨(R Z1443 u90 90),Z6555,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u113 Z2538 113),(R Z7729 u30 30),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3579⟩,⟨⟨(R u79 Z657 79),(R Z6034 u82 82),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1787,Z6783,Z1787,Z1787⟩,(R u63 Z2826 63),Z3847⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5039 u106 106) u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z935,(R Z6202 u82 82),Z935,Z935⟩,⟨Z2104,(R Z7107 u30 30),Z2104,Z2104⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R (R Z5577 u48 48) u90 90) u112 112),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1292,Z6446,Z1292,Z1292⟩,⟨Z2347,Z7422,Z2347,Z2347⟩,Z3351⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z5882,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1536,Z6592,Z1536,Z1536⟩,(R u49 Z2595 49),Z3637⟩,⟨⟨Z707,Z6063,Z707,Z707⟩,⟨Z1834,Z6895,Z1834,Z1834⟩,(R u113 Z2946 113),Z3884⟩⟩,⟨⟨⟨Z139,Z5146,Z139,Z139⟩,⟨(R u88 (R u84 Z1015 84) 88),Z6248,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z2154,Z7162,Z2154,Z2154⟩,Z3215⟩,⟨⟨(R u79 Z346 79),(R Z5708 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1371,Z6490,Z1371,Z1371⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z7450,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,Z3434⟩,⟨⟨Z562,(R Z5964 u82 82),Z562,Z562⟩,⟨Z1606,Z6663,Z1606,Z1606⟩,Z2664,Z3686⟩,⟨⟨Z723,Z6092,Z723,Z723⟩,⟨(R u104 Z1863 104),(R Z6960 u30 30),(R u104 Z1863 104),(R u104 Z1863 104)⟩,Z3002,(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5424 u90 90) u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1129,Z6292,Z1129,Z1129⟩,⟨Z2230,(R Z7229 u82 82),Z2230,Z2230⟩,(R u127 Z3250 127)⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z5769 u106 106),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1404,(R Z6522 u30 30),Z1404,Z1404⟩,⟨(R u49 Z2517 49),Z7631,(R u49 Z2517 49),(R u49 Z2517 49)⟩,Z3500⟩,⟨⟨Z602,Z5998,Z602,Z602⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6722,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u118 (R u113 Z2732 113) 118),Z3763⟩,⟨⟨(R u79 Z747 79),Z6131,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1919 u102 102),Z6992,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u127 Z3063 127),(R (R Z4890 u48 48) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4911,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z752 79),Z6139,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1931,Z7006,Z1931,Z1931⟩,Z3086⟩,⟨⟨(R u1 Z200 1),(R Z5489 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1158 88),Z6310,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u108 Z2288 108),(R Z7237 u82 82),(R u108 Z2288 108),(R u108 Z2288 108)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u1 Z424 1),(R (R Z5789 u102 102) u106 106),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1415 u20 20),(R Z6532 u30 30),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨(R u113 Z2526 113),Z7648,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3536⟩,⟨⟨(R u108 Z610 108),Z6015,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1737,Z6738,Z1737,Z1737⟩,(R u113 Z2745 113),Z3794⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5005 u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u79 Z792 79),(R Z6182 u82 82),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2063 104),Z7062,(R u104 Z2063 104),(R u104 Z2063 104)⟩,(R u108 Z3114 108)⟩,⟨⟨(R u22 Z261 22),(R (R (R Z5538 u48 48) u90 90) u112 112),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1259,Z6410,Z1259,Z1259⟩,⟨Z2326,(R Z7279 u82 82),Z2326,Z2326⟩,(R u127 Z3294 127)⟩,⟨⟨Z475,(R (R (R Z5839 u48 48) u106 106) u112 112),Z475,Z475⟩,⟨Z1479,Z6566,Z1479,Z1479⟩,⟨(R u49 Z2545 49),Z7758,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3613⟩,⟨⟨Z671,Z6042,Z671,Z671⟩,⟨Z1798,(R Z6830 u30 30),Z1798,Z1798⟩,(R Z2855 u120 120),Z3861⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5095 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z949 84),(R Z6218 u82 82),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2131 u106 106),Z7117,(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3177⟩,⟨⟨(R u15 Z315 15),Z5606,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1303,Z6455,Z1303,Z1303⟩,⟨Z2357,Z7428,Z2357,Z2357⟩,Z3375⟩,⟨⟨(R u15 Z519 15),Z5915,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1550 u86 86),Z6608,(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u113 Z2621 113),Z3645⟩,⟨⟨Z712,Z6070,Z712,Z712⟩,⟨(R u104 Z1850 104),(R (R Z6906 u30 30) u82 82),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u113 Z2956 113),(R (R (R Z4657 u48 48) u106 106) u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5161 u48 48) u102 102) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1038,Z6256,Z1038,Z1038⟩,⟨Z2203,(R Z7192 u82 82),Z2203,Z2203⟩,(R u118 Z3221 118)⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z5733 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1387,(R Z6496 u30 30),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7577,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3460⟩,⟨⟨Z577,Z5980,Z577,Z577⟩,⟨(R u88 Z1643 88),Z6692,(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u84 Z2682 84),Z3718⟩,⟨⟨(R u15 Z734 15),(R Z6104 u82 82),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1879,Z6973,Z1879,Z1879⟩,(R (R Z3016 u90 90) u106 106),(R (R Z4819 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4919,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z758,Z6148,Z758,Z758⟩,⟨(R (R Z1948 u40 40) u54 54),Z7026,(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,Z3099⟩,⟨⟨(R u1 Z213 1),(R Z5511 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1168,Z6316,Z1168,Z1168⟩,⟨(R u108 (R Z2292 u106 106) 108),(R (R Z7245 u30 30) u82 82),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u65 Z440 65),(R (R Z5797 u102 102) u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1426,Z6538,Z1426,Z1426⟩,⟨(R u113 Z2530 113),Z7677,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3553⟩,⟨⟨(R u15 Z622 15),Z6020,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1762 u106 106),(R Z6752 u82 82),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R (R u118 (R (R Z2803 u86 86) u102 102) 118) u120 120),Z3823⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5017 u48 48) u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z6190 u30 30) u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u104 Z2081 104) u112 112) u120 120),Z7095,(R (R (R u104 Z2081 104) u112 112) u120 120),(R (R (R u104 Z2081 104) u112 112) u120 120)⟩,Z3119⟩,⟨⟨Z269,(R (R (R (R Z5555 u48 48) u90 90) u102 102) u112 112),Z269,Z269⟩,⟨(R Z1282 u90 90),Z6416,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2338,(R Z7296 u30 30),Z2338,Z2338⟩,Z3318⟩,⟨⟨Z483,(R (R (R Z5849 u48 48) u106 106) u112 112),Z483,Z483⟩,⟨Z1491,Z6572,Z1491,Z1491⟩,⟨(R u118 (R u113 Z2568 113) 118),Z7793,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,Z3617⟩,⟨⟨(R Z694 u30 30),Z6054,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1814,Z6847,Z1814,Z1814⟩,(R u49 Z2921 49),Z3868⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5112 u90 90) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z6230 u82 82),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2141,Z7133,Z2141,Z2141⟩,(R (R Z3201 u30 30) u54 54)⟩,⟨⟨(R u79 Z331 79),(R Z5633 u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,Z6470,Z1341,Z1341⟩,⟨(R Z2369 u48 48),(R Z7434 u30 30),(R Z2369 u48 48),(R Z2369 u48 48)⟩,Z3395⟩,⟨⟨(R u79 Z543 79),Z5954,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6619,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u113 Z2632 113),Z3663⟩,⟨⟨Z716,Z6079,Z716,Z716⟩,⟨(R u108 (R u104 Z1855 104) 108),(R Z6914 u82 82),(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,Z2986,Z4740⟩⟩,⟨⟨⟨Z172,(R (R Z5175 u106 106) u120 120),Z172,Z172⟩,⟨(R Z1071 u86 86),Z6270,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2214 u44 44),(R (R Z7216 u30 30) u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R (R Z5747 u48 48) u112 112) u120 120),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1393,(R Z6504 u30 30),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7587 u30 30),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3467⟩,⟨⟨(R Z588 u44 44),(R Z5988 u30 30),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6706,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2700,Z3735⟩,⟨⟨(R u15 Z739 15),Z6120,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1892,Z6979,Z1892,Z1892⟩,(R u63 Z3037 63),(R (R Z4855 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4968 u90 90),Z35,Z35⟩,⟨(R u15 Z763 15),Z6159,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2001 u40 40),(R Z7041 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3106⟩,⟨⟨(R u65 Z227 65),(R Z5521 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z6336,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2300,(R Z7251 u82 82),Z2300,Z2300⟩,(R u127 Z3263 127)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5803 u48 48) u102 102) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1437 84),Z6547,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u113 Z2535 113),(R Z7696 u30 30),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3566⟩,⟨⟨(R u79 Z647 79),Z6030,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1782,(R Z6763 u82 82),Z1782,Z1782⟩,(R u63 Z2814 63),Z3832⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5032 u48 48) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z888 u20 20),(R Z6196 u82 82),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2086,Z7101,Z2086,Z2086⟩,(R u63 Z3140 63)⟩,⟨⟨(R Z295 u102 102),(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1287,Z6438,Z1287,Z1287⟩,⟨Z2343,Z7387,Z2343,Z2343⟩,Z3326⟩,⟨⟨Z496,(R (R Z5864 u48 48) u112 112),Z496,Z496⟩,⟨Z1499,Z6587,Z1499,Z1499⟩,⟨(R u118 (R u113 Z2573 113) 118),Z7841,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,Z3632⟩,⟨⟨Z704,(R Z6059 u30 30),Z704,Z704⟩,⟨Z1821,(R Z6884 u82 82),Z1821,Z1821⟩,(R u49 Z2932 49),Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5125,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1006 84),Z6242,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2145,Z7151,Z2145,Z2145⟩,(R u118 Z3212 118)⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5676 u48 48) u102 102) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1366,Z6480,Z1366,Z1366⟩,⟨Z2373,(R Z7443 u30 30),Z2373,Z2373⟩,Z3417⟩,⟨⟨(R u79 Z555 79),Z5959,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6628,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2636 113),Z3677⟩,⟨⟨Z720,Z6088,Z720,Z720⟩,⟨(R u108 Z1859 108),Z6931,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2990,(R Z4754 u90 90)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5188 u48 48) u112 112),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u22 Z1082 22),Z6282,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 Z2223 108),(R Z7226 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u63 Z3247 63)⟩,⟨⟨(R u88 Z393 88),(R (R (R Z5757 u48 48) u102 102) u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1398,(R Z6518 u30 30),Z1398,Z1398⟩,⟨(R u49 Z2514 49),Z7611,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3495⟩,⟨⟨(R u108 Z595 108),Z5994,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6714 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2724 u54 54),Z3745⟩,⟨⟨(R u79 Z744 79),(R Z6127 u30 30),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1897,(R Z6988 u30 30),Z1897,Z1897⟩,(R u127 Z3051 127),(R (R Z4869 u102 102) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4977 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u79 Z786 79),(R Z6170 u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2009 104),(R Z7047 u82 82),(R u104 Z2009 104),(R u104 Z2009 104)⟩,Z3110⟩,⟨⟨(R u65 Z238 65),(R Z5532 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1236,Z6402,Z1236,Z1236⟩,⟨Z2313,(R Z7261 u82 82),Z2313,Z2313⟩,(R u63 Z3269 63)⟩,⟨⟨Z462,(R (R (R Z5813 u48 48) u102 102) u112 112),Z462,Z462⟩,⟨Z1447,Z6556,Z1447,Z1447⟩,⟨(R u113 Z2540 113),Z7740,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3585⟩,⟨⟨(R u79 Z658 79),(R Z6035 u82 82),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1788,Z6784,Z1788,Z1788⟩,(R u127 Z2846 127),Z3848⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5047 u48 48) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z939 u20 20),(R Z6204 u82 82),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z2105,Z7108,Z2105,Z2105⟩,(R u127 Z3154 127)⟩,⟨⟨(R u15 Z302 15),(R (R (R (R Z5581 u48 48) u90 90) u112 112) u120 120),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1296,Z6448,Z1296,Z1296⟩,⟨Z2348,(R Z7423 u30 30),Z2348,Z2348⟩,Z3352⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z5886 u82 82),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1542,Z6598,Z1542,Z1542⟩,(R u49 Z2596 49),Z3639⟩,⟨⟨Z708,Z6064,Z708,Z708⟩,⟨(R u104 Z1845 104),Z6897,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u113 Z2947 113),Z3885⟩⟩,⟨⟨⟨Z141,(R Z5148 u102 102),Z141,Z141⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z6250 u30 30),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2155,Z7169,Z2155,Z2155⟩,(R u118 Z3217 118)⟩,⟨⟨Z353,(R (R Z5713 u48 48) u112 112),Z353,Z353⟩,⟨Z1377,Z6491,Z1377,Z1377⟩,⟨(R (R Z2397 u106 106) u112 112),Z7458,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3437⟩,⟨⟨Z565,Z5966,Z565,Z565⟩,⟨(R (R Z1627 u24 24) u30 30),Z6664,(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,(R Z2669 u20 20),Z3697⟩,⟨⟨(R u15 Z726 15),Z6098,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u108 Z1864 108),Z6967,(R u108 Z1864 108),(R u108 Z1864 108)⟩,(R Z3012 u106 106),(R (R Z4764 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R (R Z5427 u48 48) u90 90) u112 112),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1150 u24 24),Z6301,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2241,(R Z7230 u82 82),Z2241,Z2241⟩,(R u127 Z3251 127)⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1406,(R Z6523 u30 30),Z1406,Z1406⟩,⟨(R u49 Z2518 49),(R Z7633 u30 30),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3505⟩,⟨⟨(R u108 Z604 108),Z5999,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1712,Z6728,Z1712,Z1712⟩,(R u118 (R u113 Z2733 113) 118),Z3765⟩,⟨⟨(R u79 Z748 79),Z6132,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1920 u102 102),Z6995,(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z3068,(R (R Z4894 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22337 ok22337)
